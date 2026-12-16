import Frost.Fig5.Game

/-!
  # FROST-Interactive, exact Fig. 5: the honest flow passes every check

  Sanity results for the game `realGame5` (they rule out a game whose honest oracles never
  answer, which would make `frostFig5_omdl` say less than it seems):

  * `recomp_honest`: an honest round-2 message `(L, J)` recomputes to the honest round-1 batch
    entry, so the batch check of `prep3` passes;
  * `rowOk_honest`: the list of the row's `(D, E)` for any signing set containing the signer passes
    the row check of `sign1`;
  * `vrf5_honest`: honest binding factors `ρₗ = aₗ + bₗ H_ρ(m, B)` pass the check of `sign2`;
  * `sign1G_some`, `sign2G_some`: when these checks pass, `sign1` and `sign2` answer;
  * `aggregate5_valid`: the honest responses `zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of a signing set of at
    least `t` participants with Shamir shares of `f` sum to a valid Schnorr signature for
    `Y = f(0) • g`.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)

omit [DecidableEq F] [DecidableEq G] in
/-- An honest round-2 message recomputes to the honest round-1 batch entry. -/
theorem recomp_honest (s : Sec F) (c : F) :
    recomp S (pub5 S s.1) (s.2.1 + s.1.2.2.1 * c, s.2.2 + s.1.2.2.2 * c) c =
      ktOf S (pub5 S s.1) s.2 := by
  simp [recomp, ktOf, pub5, add_smul, mul_smul, smul_comm c]

/-- The row's `(D, E)` of the members of `T`. -/
def rowList (sl : Slot5 n F G) (T : Finset (Fin n)) : CL n G :=
  fun l => if l ∈ T then some ((sl.row l).1, (sl.row l).2.1) else none

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] in
/-- The row's list for a signing set containing the signer passes the row check. -/
theorem rowOk_honest (i : Fin n) (sl : Slot5 n F G) (T : Finset (Fin n)) (hi : i ∈ T) :
    RowOk i sl (rowList sl T) := by
  refine ⟨by simp [rowList, hi], fun l => ?_⟩
  by_cases hl : l ∈ T <;> simp [rowList, hl]

omit [DecidableEq F] [DecidableEq G] in
/-- Honest binding factors pass the VRF check when the row holds the true public tuples. -/
theorem vrf5_honest (i : Fin n) (sec : Fin n → F × F × F × F) (B : CL n G) (hρ : F) :
    Vrf5 S i (fun l => pub5 S (sec l)) B hρ (fun l => (sec l).2.2.1 + (sec l).2.2.2 * hρ) := by
  intro l _ _
  simp [pub5, add_smul, mul_smul, smul_comm hρ]

variable (e : Fin d ↪ Fin n)

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
/-- `sign1` answers when the signer is honest, has its next tuple and the row check passes. -/
theorem sign1G_some (i : Fin n) (m : M) (B : CL n G) (st : St5 n π F G M) (sl : Slot5 n F G)
    (hi : i ∉ corrSet e) (hsl : (st.slots i)[st.next i]? = some sl) (hrow : RowOk i sl B) :
    ∀ x ∈ support (sign1G e (π := π) i m B st), x.1.isSome := by
  intro x hx
  simp only [sign1G, hi, ite_false, hsl, hrow, ite_true] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq M] in
/-- `sign2` answers on an open session whose binding factors pass the VRF check. -/
theorem sign2G_some (sh : Fin n → F) (Y : G) (i : Fin n) (j : ℕ) (ρs : Fin n → F)
    (st : St5 n π F G M) (m : M) (B : CL n G) (hρ : F) (sl : Slot5 n F G)
    (hs : st.sess i j = some (m, B, hρ)) (hsl : (st.slots i)[j]? = some sl)
    (hv : Vrf5 S i sl.row B hρ ρs) :
    ∀ x ∈ support (sign2G S sh Y i j ρs st), x.1.isSome := by
  intro x hx
  simp only [sign2G, hs, hsl, hv, ite_true] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq G] in
/-- **The honest responses aggregate to a valid signature.** For a signing set `T` of at least
`t = d + 1` participants listed by `B`, Shamir shares `sₗ = f(pt l)`, honest nonces `(dₗ, eₗ)`
committed in `B` and any binding factors `ρs` and challenge `c`, the responses
`zₗ = dₗ + eₗ ρₗ + λₗ,T sₗ c` of `sign2` satisfy `(∑ zₗ) • g = R + c • Y` with `R = gR5 B ρs` and
`Y = f(0) • g`. -/
theorem aggregate5_valid (f : Fin (d + 1) → F) (sec : Fin n → F × F × F × F) (T : Finset (Fin n))
    (hT : d + 1 ≤ T.card) (ρs : Fin n → F) (c : F) :
    let B : CL n G := fun l => if l ∈ T then some ((sec l).1 • S.g, (sec l).2.1 • S.g) else none
    (∑ l ∈ T, ((sec l).1 + (sec l).2.1 * ρs l +
        lam5 S B l * evalCoeffs f (S.pt l) * c)) • S.g =
      gR5 B ρs + c • (evalCoeffs f 0 • S.g) := by
  intro B
  have hset : sset5 B = T := by
    ext l; by_cases hl : l ∈ T <;> simp [sset5, B, hl]
  have hlag : ∑ l ∈ T, lam5 S B l * evalCoeffs f (S.pt l) = evalCoeffs f 0 := by
    simp only [lam5, hset]
    exact sum_lagrangeAtZero_mul_evalCoeffs (S.pt_injective.injOn) hT f
  have hR : gR5 B ρs = ∑ l ∈ T, ((sec l).1 + (sec l).2.1 * ρs l) • S.g := by
    rw [gR5, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    have h0 : ∑ l ∈ Finset.univ.filter (fun l => l ∉ T),
        (B l).elim 0 (fun p => p.1 + ρs l • p.2) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        simp only [Finset.mem_filter] at hl; simp [B, hl.2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [B, hl, add_smul, mul_smul, smul_comm (ρs l)]
  rw [hR, Finset.sum_smul, ← hlag, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul, mul_comm (lam5 S B l * evalCoeffs f (S.pt l)) c, mul_smul]

end Frost.Fig5
