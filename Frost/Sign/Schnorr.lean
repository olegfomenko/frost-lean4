import Frost.PoK.Schnorr

/-!
  # Schnorr signatures (KG20 §2.3)

  FROST outputs standard Schnorr signatures: `σ = (R, z)` on `m` under `Y`, checked by deriving
  `c = H₂(R, Y, m)` and testing `R = g^z · Y^{-c}`. Additively the test is `z • g = R + c • Y`,
  which is the Σ-protocol transcript check `TranscriptValid` of `Frost.PoK` with statement `Y`.
  So two valid signatures with the same `R` and distinct challenges give `dlog Y`
  (`Frost.DKG.dlog_groupKey_of_forgeries`).

  Checked claims:

  * `schnorrValid_iff` (definitional): signature validity is the transcript check with
    `c = H₂(R, Y, m)`.
  * `schnorrSign_valid`: the single-signer Schnorr signature verifies.
-/

namespace Frost.Sign

variable {F G M : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- The challenge hash `H₂(R, Y, m)`. -/
abbrev ChallengeHash (F G M : Type*) := G → G → M → F

/-- A Schnorr signature `σ = (R, z)`. -/
structure Signature (F G : Type*) where
  /-- The commitment `R`. -/
  R : G
  /-- The response `z`. -/
  z : F

/-- Schnorr verification (§2.3): with `c = H₂(R, Y, m)`, accept iff `z • g = R + c • Y`
(multiplicatively `R = g^z · Y^{-c}`). -/
def SchnorrValid (g : G) (H₂ : ChallengeHash F G M) (Y : G) (m : M) (σ : Signature F G) :
    Prop :=
  σ.z • g = σ.R + H₂ σ.R Y m • Y

instance instDecidableSchnorrValid [DecidableEq G] (g : G) (H₂ : ChallengeHash F G M) (Y : G)
    (m : M) (σ : Signature F G) : Decidable (SchnorrValid g H₂ Y m σ) :=
  inferInstanceAs (Decidable (_ = _))

/-- Schnorr validity is the transcript check `TranscriptValid` with challenge `H₂(R, Y, m)`. -/
theorem schnorrValid_iff (g : G) (H₂ : ChallengeHash F G M) (Y : G) (m : M)
    (σ : Signature F G) :
    SchnorrValid g H₂ Y m σ ↔ TranscriptValid g Y σ.R (H₂ σ.R Y m) σ.z :=
  Iff.rfl

/-- Single-signer Schnorr signing (§2.3) with secret `s` and nonce `k`. -/
def schnorrSign (g : G) (H₂ : ChallengeHash F G M) (s k : F) (m : M) : Signature F G :=
  ⟨k • g, k + s * H₂ (k • g) (s • g) m⟩

/-- A single-signer Schnorr signature verifies under `Y = s • g`. -/
theorem schnorrSign_valid (g : G) (H₂ : ChallengeHash F G M) (s k : F) (m : M) :
    SchnorrValid g H₂ (s • g) m (schnorrSign g H₂ s k m) := by
  simp only [SchnorrValid, schnorrSign]
  rw [add_smul, smul_smul, mul_comm]

end Frost.Sign
