import Frost.ROM.Interactive

/-!
  # FROST-Interactive, Phase 3 model: the honest flow passes every check

  Sanity results for the game `realGame` of `theorem1` (they rule out a game whose honest oracles
  never answer, which would make `theorem1` say less than it seems):

  * `recompute_honest`: an honest round-2 message recomputes to the honest round-1 batch entry,
    so the batch check of `prep3` passes;
  * `rhoOk_honest`: honest binding factors `ρₗ = aₗ + bₗ H_ρ(m, B)` pass the check of `sign2`;
  * `sign1Prog_some`, `sign2Prog_some`: `sign1` answers while a tuple is available, and `sign2`
    answers on an open session whose binding factors pass the check;
  * `aggregateR_valid`: the honest responses `zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of all `n = t`
    participants with Shamir shares of `f` sum to a valid Schnorr signature for `Y = f(0) • g`.
-/

open OracleComp OracleSpec

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}

/-- An honest round-2 message recomputes to the honest round-1 batch entry. -/
theorem recompute_honest (g : G) (s : NonceSecrets F) (k : F × F) (c : F) :
    recompute g (s.pub g) (k.1 + s.a * c, k.2 + s.b * c) c = ⟨s.pub g, k.1 • g, k.2 • g⟩ := by
  simp [recompute, NonceSecrets.pub, add_smul, mul_smul, smul_comm c]

/-- Honest binding factors pass the VRF check. -/
theorem rhoOk_honest (g : G) (s : NonceSecrets F) (hρ : F) :
    RhoOk g (s.pub g) hρ (s.a + s.b * hρ) := by
  simp [RhoOk, NonceSecrets.pub, add_smul, mul_smul, smul_comm hρ]

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1))

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- `sign1` answers while a tuple is available. -/
theorem sign1Prog_some (m : M) (s : HState d π F G M) (sl : Slot d F G)
    (hsl : s.slots[s.next]? = some sl) :
    ∀ x ∈ support (sign1Prog (Ctx := Ctx) m s), x.1.isSome := by
  intro x hx
  simp only [sign1Prog, hsl] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq M] [SampleableType F] in
/-- `sign2` answers on an open session whose binding factors pass the VRF check. -/
theorem sign2Prog_some (sid : ℕ) (ρ : Fin (d + 1) → F) (s : HState d π F G M)
    (ss : Session F M) (sl : Slot d F G) (hss : sessionSlot s sid = some (ss, sl))
    (ho : ss.isOpen = true) (hv : ∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)) :
    ∀ x ∈ support (sign2Prog (Ctx := Ctx) S h sid ρ s), x.1.isSome := by
  intro x hx
  simp only [sign2Prog, hss, ho, ite_true, decide_eq_true hv] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
/-- **The honest responses aggregate to a valid signature.** With Shamir shares `sₗ = f(pt l)`,
nonces `(dₗ, eₗ)`, any binding factors `ρ` and challenge `c`, the responses
`zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of all participants satisfy `(∑ zₗ) • g = R + c • Y` with
`R = groupCommit pub ρ` and `Y = f(0) • g`. -/
theorem aggregateR_valid (f : Fin (d + 1) → F) (sec : Fin (d + 1) → NonceSecrets F)
    (ρ : Fin (d + 1) → F) (c : F) :
    (∑ l, ((sec l).d + (sec l).e * ρ l + lam S l * evalCoeffs f (S.pt l) * c)) • S.g =
      groupCommit (fun l => (sec l).pub S.g) ρ + c • (evalCoeffs f 0 • S.g) := by
  have hlag : ∑ l, lam S l * evalCoeffs f (S.pt l) = evalCoeffs f 0 :=
    sum_lagrangeAtZero_mul_evalCoeffs (S.pt_injective.injOn) (by simp) f
  rw [groupCommit, ← hlag, Finset.sum_smul, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [NonceSecrets.pub, add_smul, mul_smul]
  rw [smul_comm (ρ l) ((sec l).e), smul_comm c (lam S l), smul_comm c (evalCoeffs f (S.pt l))]

end Frost.ROM.Interactive
