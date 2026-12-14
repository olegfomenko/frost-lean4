import Tests.Vectors
import Frost.Sign.Protocol

/-!
  # Executable KeyGen → Sign → Verify run

  The 2-of-3 KeyGen of `Tests/Vectors.lean` over `ZMod 101` (generator `1`), followed by signing
  with participants `0` and `2`. Signing uses Lagrange coefficients, i.e. field inverses, which
  do not reduce in Lean's kernel. So these checks use `#guard`, which runs the compiled code (not
  a kernel proof); it adds no declarations and no axioms. The general theorems are in
  `Frost/Sign/`.
-/

namespace Tests.SignVectors

open Frost Frost.DKG Frost.Sign Tests.Vectors

set_option linter.hashCommand false

/-- Participant `i`'s KeyGen output in the all-honest run. -/
def keyShare (i : Fin 3) : KeyShare 3 F F :=
  match Execution.output setup hash coins nobody i with
  | .ok o => o
  | .error _ => ⟨0, 0, 0⟩

/-- Signers `0` and `2` with commitments `(D, E) = (3, 4)` and `(5, 6)` (generator `1`). -/
def B : CommitmentList 3 F := [⟨0, 3, 4⟩, ⟨2, 5, 6⟩]

/-- A stand-in binding hash `H₁` that depends on every entry of `B`. -/
def H₁ : BindingHash 3 F F ℕ := fun i m B =>
  (i : F) + m + (B.map fun e => (e.id : F) + 3 * e.D + 5 * e.E).sum

/-- A stand-in challenge hash `H₂`. -/
def H₂ : ChallengeHash F F ℕ := fun R Y m => R + 2 * Y + m

/-- Unused nonce pairs: `(3, 4)` for participant `0`, `(5, 6)` for participant `2`. -/
def nonces : Fin 3 → List (NoncePair F) := ![[⟨3, 4⟩], [], [⟨5, 6⟩]]

/-- Every message is acceptable. -/
def anyMsg : ℕ → Prop := fun _ => True

instance : DecidablePred anyMsg := fun _ => isTrue trivial

/-- The signers' responses to `(m, B) = (7, B)`. -/
def shares : Fin 3 → F := fun i =>
  match signShare setup H₁ H₂ anyMsg (keyShare i).groupKey i (keyShare i).secretShare (nonces i)
    7 B with
  | .ok (z, _) => z
  | .error _ => 0

-- KeyGen produced the expected non-degenerate keys (group key `36`, shares `36 + 15 (i + 1)`),
-- so the checks below are not passing on zero keys.
#guard (keyShare 0).groupKey == 36 && (keyShare 0).secretShare == 51 &&
  (keyShare 2).secretShare == 81 && (keyShare 0).verificationShares 2 == 81

-- The aggregated signature verifies under the group key.
#guard
  match aggregate setup H₁ H₂ (keyShare 0).groupKey (keyShare 0).verificationShares 7 B shares with
  | .ok σ => decide (SchnorrValid setup.g H₂ (keyShare 0).groupKey 7 σ)
  | .error _ => false

-- A signer who sends a wrong share is blamed.
#guard
  match aggregate setup H₁ H₂ (keyShare 0).groupKey (keyShare 0).verificationShares 7 B
      (Function.update shares 2 (shares 2 + 1)) with
  | .error i => i == 2
  | .ok _ => false

-- Message dependence: shares made for message `7` do not aggregate for message `8` with the same
-- `B`. (Both the binding factor and the challenge hash `m`, so this does not isolate `ρ`.)
#guard
  match aggregate setup H₁ H₂ (keyShare 0).groupKey (keyShare 0).verificationShares 8 B shares with
  | .error _ => true
  | .ok _ => false

/-- Participant `0`'s state after answering `(7, B)`, as returned by `signShare`. -/
def stateAfterFirst : List (NoncePair F) :=
  match signShare setup H₁ H₂ anyMsg (keyShare 0).groupKey 0 (keyShare 0).secretShare
      (nonces 0) 7 B with
  | .ok (_, st') => st'
  | .error _ => nonces 0

-- Signing deletes the used pair: the returned state is empty ...
#guard stateAfterFirst.isEmpty

-- ... so the same request, sent again to that returned state, is refused.
#guard
  match signShare setup H₁ H₂ anyMsg (keyShare 0).groupKey 0 (keyShare 0).secretShare
      stateAfterFirst 7 B with
  | .error .unknownCommitment => true
  | _ => false

-- A participant not in `B` refuses.
#guard
  match signShare setup H₁ H₂ anyMsg (keyShare 1).groupKey 1 (keyShare 1).secretShare
      [⟨3, 4⟩] 7 B with
  | .error .notSigner => true
  | _ => false

-- A list with an identity commitment is refused.
#guard
  match signShare setup H₁ H₂ anyMsg (keyShare 0).groupKey 0 (keyShare 0).secretShare
      (nonces 0) 7 [⟨0, 3, 4⟩, ⟨2, 0, 6⟩] with
  | .error .malformedList => true
  | _ => false

end Tests.SignVectors
