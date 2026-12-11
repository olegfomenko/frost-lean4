import Frost.DKG.Execution

/-!
  # KeyGen correctness (P1)

  When nobody is corrupted, every participant finishes, the secret shares are the evaluations of
  the summed polynomial `F = ∑ₗ fₗ`, the group key is `F(0) • g`, the verification shares are
  `sⱼ • g`, and any `t` shares reconstruct the group secret `F(0) = ∑ₗ aₗ₀`.

  Checked claims:

  * `output_of_no_corruption`: the exact output of every participant in an all-honest run.
  * `reconstruct_of_no_corruption`: any `t` or more participants' secret shares reconstruct
    `∑ₗ aₗ₀`, the discrete logarithm of the group key.
-/

namespace Frost.DKG

open Finset

variable {F G Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]
  [DecidableEq G]

namespace Execution

variable (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (coins : HonestCoins n t F)
  (A : Adversary n t F G)

/-- **Correctness.** If no participant is corrupted, participant `i` finishes with secret share
`F(pt i)`, group key `(∑ₗ aₗ₀) • g` and verification shares `F(pt j) • g`, where
`F = ∑ₗ fₗ`. -/
theorem output_of_no_corruption (hA : A.corrupt = ∅) (i : Fin n) :
    output S H coins A i = .ok
      { secretShare := evalCoeffs (∑ l, coins.coeffs l) (S.pt i)
        groupKey := (∑ l, coins.coeffs l 0) • S.g
        verificationShares := fun j => evalCoeffs (∑ l, coins.coeffs l) (S.pt j) • S.g } := by
  have hnm : ∀ l, l ∉ A.corrupt := by simp [hA]
  rw [output, run_eq_ok_iff]
  refine ⟨fun l _ => round1Ok_of_not_mem S H coins A (hnm l),
    fun l _ => round2Ok_of_not_mem S H coins A (hnm l) i, ?_⟩
  have hb : broadcast S H coins A = honestMsg S H coins :=
    funext fun l => broadcast_of_not_mem S H coins A (hnm l)
  simp only [finalize, hb, delivered_of_not_mem S H coins A (hnm _)]
  congr 1
  · simp [honestShare, round2Share, evalCoeffs_sum]
  · simp [groupKey, honestMsg, round1, commit, Finset.sum_smul]
  · funext j
    simp [verificationShare, honestMsg, round1, evalExp_commit, evalCoeffs_sum, Finset.sum_smul]

omit [DecidableEq G] in
/-- **Reconstruction.** In an all-honest run (`output_of_no_corruption`), any set `P` of at
least `t` participants reconstructs the group secret `∑ₗ aₗ₀` from their secret shares by
Lagrange interpolation at `0`. -/
theorem reconstruct_of_no_corruption (P : Finset (Fin n))
    (hP : t ≤ P.card) :
    ∑ i ∈ P, lagrangeAtZero P S.pt i * evalCoeffs (∑ l, coins.coeffs l) (S.pt i) =
      ∑ l, coins.coeffs l 0 := by
  rw [sum_lagrangeAtZero_mul_evalCoeffs (S.pt_injective.injOn) hP, evalCoeffs_zero,
    Finset.sum_apply]

end Execution

end Frost.DKG
