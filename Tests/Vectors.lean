import Frost.DKG.Correctness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
  # Executable KeyGen run

  A 2-of-3 KeyGen over the toy group `G = F = ZMod 101` with generator `1`, evaluated by the
  kernel. The group is far too small to be secure; this checks the protocol arithmetic, not
  security. Identifiers are `pt i = i + 1`, and the hash is an arbitrary fixed function, which
  is all completeness needs.
-/

namespace Tests.Vectors

open Frost Frost.DKG

/-- The toy scalar field. -/
abbrev F := ZMod 101

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- Public parameters: generator `1`, points `1, 2, 3`, context `0`. -/
def setup : Setup 3 F F ℕ where
  g := 1
  pt i := (i : F) + 1
  pt_injective := by decide
  pt_ne_zero := by decide
  ctx := 0

/-- A fixed stand-in for the hash. -/
def hash : ChallengeFn (Fin 3) ℕ F F := fun i Φ φ R => (i : F) + Φ + 3 * φ + 7 * R

/-- Coefficients `f₀ = 5 + 2x`, `f₁ = 11 + 4x`, `f₂ = 20 + 9x`, and nonces `13, 17, 19`. -/
def coins : HonestCoins 3 2 F where
  coeffs := ![![5, 2], ![11, 4], ![20, 9]]
  nonce := ![13, 17, 19]

/-- No corruption. -/
def nobody : Adversary 3 2 F F where
  corrupt := ∅
  round1 _ _ := ⟨0, ⟨0, 0⟩⟩
  round2 _ _ _ _ := 0

/-- The summed polynomial is `36 + 15x`: participant `i` gets `36 + 15 (i + 1)`. -/
def expectedShare (i : Fin 3) : F := 36 + 15 * ((i : F) + 1)

/-- Every participant finishes with share `36 + 15 · pt i` and group key `36 • 1`. -/
example : ∀ i : Fin 3, (Execution.output setup hash coins nobody i).toOption.map
    (fun o => (o.secretShare, o.groupKey)) = some (expectedShare i, 36) := by
  decide

/-- Participants `1` and `3` reconstruct the secret `5 + 11 + 20 = 36` (by the reconstruction
theorem; `ZMod` inverses do not reduce in the kernel, so this is proved rather than evaluated). -/
example : ∑ i ∈ ({0, 2} : Finset (Fin 3)), lagrangeAtZero {0, 2} setup.pt i *
    evalCoeffs (∑ l, coins.coeffs l) (setup.pt i) = 36 := by
  rw [Execution.reconstruct_of_no_corruption setup coins _ (by decide)]
  decide

/-- A corrupted participant 2 that sends participant 0 a wrong share is blamed in Round 2. -/
def cheater : Adversary 3 2 F F where
  corrupt := {2}
  round1 _ _ := round1 setup hash 2 ![20, 9] 19
  round2 _ _ _ i := if i = 0 then 0 else evalCoeffs ![(20 : F), 9] (setup.pt i)

example : (match Execution.output setup hash coins cheater 0 with
    | .error b => decide (b = ⟨2, .two⟩)
    | .ok _ => false) = true := by
  decide

example : (Execution.output setup hash coins cheater 1).toOption.isSome := by
  decide

/-- The toy setup satisfies the group hypothesis of the security theorems: `x ↦ x • 1` is a
bijection of `ZMod 101` (a prime-order group with generator `1`). -/
example : IsGenerator F setup.g := by
  change Function.Bijective fun x : F => x • (1 : F)
  simp only [smul_eq_mul, mul_one]
  exact Function.bijective_id

end Tests.Vectors
