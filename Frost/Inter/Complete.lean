import Frost.Inter.Game

/-!
  # FROST-Interactive (Phase 5 variant): the honest flow passes every check

  Sanity results for the game `realGameI` (they rule out a game whose honest oracles never
  answer, which would make `frostInter_omdl` say less than it seems):

  * `recompI_honest`: an honest round-2 message recomputes to the honest round-1 batch entry, so
    the batch check of `prep3` passes;
  * `findSlot_isSome`: a usable, unused tuple of the signer listed in `B` is found;
  * `vrfOk_honest`: honest binding factors `ρₗ = aₗ + bₗ H_ρ(m, B)` pass the check of `sign2`;
  * `sign1I_some`, `sign2I_some`: when these checks pass, `sign1` and `sign2` answer;
  * `aggregateI_valid`: the honest responses `zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of a signing set of at
    least `t` participants with Shamir shares of `f` sum to a valid Schnorr signature for
    `Y = f(0) • g`.
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  (S : Setup n F G Ctx)

/-- An honest round-2 message recomputes to the honest round-1 batch entry. -/
theorem recompI_honest (s : F × F × F × F) (k : F × F) (c : F) :
    recomp S (pubOf S s) (k.1 + s.2.2.1 * c, k.2 + s.2.2.2 * c) c = ktOf S (pubOf S s) k := by
  simp [recomp, ktOf, pubOf, add_smul, mul_smul, smul_comm c]

variable [DecidableEq F] [DecidableEq G] [DecidableEq M]

omit [DecidableEq F] in
/-- Honest binding factors pass the VRF check when `B` lists the true `(Aₗ, Bₗ)`. -/
theorem vrfOk_honest (i : Fin n) (B : CLI n G) (hρ : F) (ab : Fin n → F × F)
    (hB : ∀ l p, B l = some p → p.2.2.1 = (ab l).1 • S.g ∧ p.2.2.2 = (ab l).2 • S.g) :
    VrfOk S i B hρ (fun l => (ab l).1 + (ab l).2 * hρ) := by
  intro l _
  cases h : B l with
  | none => simp
  | some p =>
    obtain ⟨h1, h2⟩ := hB l p h
    simp [h1, h2, add_smul, mul_smul, smul_comm hρ]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
/-- A usable, unused tuple of the signer listed in `B` is found. -/
theorem findSlot_isSome (cp : Fin n → ℕ → PT G) (st : ISt n F G M) (i : Fin n) (B : CLI n G)
    (j : ℕ) (hj : j ∈ st.slots i) (hu : (i, j) ∉ st.used) (hB : B i = some (cp i j)) :
    (findSlot cp st i B).isSome := by
  unfold findSlot
  rw [List.find?_isSome]
  exact ⟨j, hj, by simp [hu, hB]⟩

variable (e : Fin d ↪ Fin n)

omit [DecidableEq F] [DecidableEq M] in
/-- `sign1` answers when the signer is honest, a tuple is found and the list check passes. -/
theorem sign1I_some (ns : Fin n → Fin K → F × F × F × F) (i : Fin n) (m : M) (B : CLI n G)
    (st : ISt n F G M) (j : ℕ) (hi : i ∉ corrSet e)
    (hj : findSlot (fun i j => pubOf S (tsec ns i j)) st i B = some j) (hnz : NZL i B) :
    ∀ x ∈ support (sign1I S e (π := π) ns i m B st), x.1.isSome := by
  intro x hx
  simp only [sign1I, hi, ite_false, hj, hnz, ite_true] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq M] in
/-- `sign2` answers on an open session whose binding factors pass the VRF check. -/
theorem sign2I_some (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F) (i : Fin n)
    (j : ℕ) (ρs : Fin n → F) (st : ISt n F G M) (m : M) (B : CLI n G) (hρ : F)
    (hs : st.sess i j = some (m, B, hρ)) (hv : VrfOk S i B hρ ρs) :
    ∀ x ∈ support (sign2I S (π := π) sh Y ns i j ρs st), x.1.isSome := by
  intro x hx
  simp only [sign2I, hs, hv, ite_true] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq G] in
/-- **The honest responses aggregate to a valid signature.** For a signing set `T` of at least
`t = d + 1` participants listed by `B` with their honest tuples, Shamir shares
`sₗ = f(pt l)`, any binding factors `ρs` and challenge `c`, the responses
`zₗ = dₗ + eₗ ρₗ + λₗ,T sₗ c` of `sign2` satisfy `(∑ zₗ) • g = R + c • Y` with `R = gR B ρs` and
`Y = f(0) • g`. -/
theorem aggregateI_valid (f : Fin (d + 1) → F) (sec : Fin n → F × F × F × F)
    (T : Finset (Fin n)) (hT : d + 1 ≤ T.card) (ρs : Fin n → F) (c : F) :
    let B : CLI n G := fun l => if l ∈ T then some (pubOf S (sec l)) else none
    (∑ l ∈ T, ((sec l).1 + (sec l).2.1 * ρs l +
        lamI S B l * evalCoeffs f (S.pt l) * c)) • S.g =
      gR B ρs + c • (evalCoeffs f 0 • S.g) := by
  intro B
  have hset : ssetI B = T := by
    ext l; by_cases hl : l ∈ T <;> simp [ssetI, B, hl]
  have hlag : ∑ l ∈ T, lamI S B l * evalCoeffs f (S.pt l) = evalCoeffs f 0 := by
    simp only [lamI, hset]
    exact sum_lagrangeAtZero_mul_evalCoeffs (S.pt_injective.injOn) hT f
  have hR : gR B ρs = ∑ l ∈ T, ((sec l).1 + (sec l).2.1 * ρs l) • S.g := by
    rw [gR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    have h0 : ∑ l ∈ Finset.univ.filter (fun l => l ∉ T),
        (B l).elim 0 (fun p => p.1 + ρs l • p.2.1) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        simp only [Finset.mem_filter] at hl; simp [B, hl.2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [B, hl, pubOf, add_smul, mul_smul, smul_comm (ρs l)]
  rw [hR, Finset.sum_smul, ← hlag, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul, mul_comm (lamI S B l * evalCoeffs f (S.pt l)) c, mul_smul]

end Frost.Inter
