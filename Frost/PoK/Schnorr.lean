import Frost.Group.PrimeOrder
import Mathlib.Data.Fintype.Card

/-!
  # The KeyGen proof of knowledge of `aᵢ₀`

  KG20 Fig. 1, Round 1 step 2: participant `Pᵢ` proves knowledge of `aᵢ₀` with a Schnorr
  signature `σᵢ = (Rᵢ, μᵢ)` where `k ←$ ℤ_q`, `Rᵢ = g^k`, `cᵢ = H(i, Φ, g^{aᵢ₀}, Rᵢ)`,
  `μᵢ = k + aᵢ₀ · cᵢ`; step 5 accepts `σₗ` when `Rₗ = g^{μₗ} · φₗ₀^{-cₗ}`. Additively the check is
  `μ • g = R + c • φ`. §5.1: the proof is there "to protect against rogue-key attacks", and the
  context string `Φ` is there "to prevent replay attacks".

  The hash `H` is a parameter. In the pure layer it is an arbitrary function; the
  probabilistic layer models it as a random oracle.

  Checked claims:

  * `pokVerify_pokProve` (completeness): an honest proof verifies, for every hash function.
  * `pokVerify_iff`: verification against the hash is the Schnorr transcript check with
    challenge `H i Φ φ R`.
  * `pok_specialSound` (special soundness): two accepting transcripts with the same `R` and
    statement and different challenges reveal the witness `(μ₁ - μ₂) / (c₁ - c₂)`.
  * `card_accepting_challenges_le_one`: for a fixed first message, response and statement
    `φ ≠ 0`, at most one challenge value is accepted. This is the combinatorial core of the
    single-shot bound `Frost.PoK.replay_prob_le` (`Frost/PoK/VCVio.lean`).

  KG20 §2.4 lets `H` map into `ℤ_q^*`; here challenges range over all of `F`, as in VCVio's
  Schnorr Σ-protocol. With `0` allowed, a challenge-`0` transcript proves nothing, which
  changes probabilities by at most `1/|F|`.
-/

namespace Frost

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- A KeyGen proof of knowledge `σ = (R, μ)`. -/
structure PoK (F G : Type*) where
  /-- The prover's first message `R = k • g`. -/
  commitment : G
  /-- The response `μ = k + a₀ · c`. -/
  response : F

/-- The challenge function `H(i, Φ, φ, R)`: participant index, context string, statement
`φ = a₀ • g` and first message `R`. -/
abbrev ChallengeFn (ι Ctx F G : Type*) := ι → Ctx → G → G → F

variable {ι Ctx : Type*}

/-- The honest prover of Round 1 step 2: with nonce `k`,
`σ = (k • g, k + a₀ · H(i, Φ, a₀ • g, k • g))`. -/
def pokProve (g : G) (H : ChallengeFn ι Ctx F G) (i : ι) (Φ : Ctx) (a₀ k : F) : PoK F G :=
  ⟨k • g, k + a₀ * H i Φ (a₀ • g) (k • g)⟩

/-- The Schnorr transcript check `μ • g = R + c • φ`. -/
def TranscriptValid (g : G) (φ R : G) (c μ : F) : Prop :=
  μ • g = R + c • φ

/-- The verifier of Round 1 step 5: `σ` proves knowledge of `dlog φ` for `(i, Φ)` when the
transcript `(R, H(i, Φ, φ, R), μ)` is valid. -/
def PokVerify (g : G) (H : ChallengeFn ι Ctx F G) (i : ι) (Φ : Ctx) (φ : G) (σ : PoK F G) :
    Prop :=
  TranscriptValid g φ σ.commitment (H i Φ φ σ.commitment) σ.response

instance instDecidableTranscriptValid [DecidableEq G] (g φ R : G) (c μ : F) :
    Decidable (TranscriptValid g φ R c μ) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidablePokVerify [DecidableEq G] (g : G) (H : ChallengeFn ι Ctx F G) (i : ι)
    (Φ : Ctx) (φ : G) (σ : PoK F G) : Decidable (PokVerify g H i Φ φ σ) :=
  inferInstanceAs (Decidable (TranscriptValid _ _ _ _ _))

/-- Verification of `σ` is the transcript check with the hashed challenge. -/
theorem pokVerify_iff (g : G) (H : ChallengeFn ι Ctx F G) (i : ι) (Φ : Ctx) (φ : G)
    (σ : PoK F G) :
    PokVerify g H i Φ φ σ ↔ σ.response • g = σ.commitment + H i Φ φ σ.commitment • φ :=
  Iff.rfl

/-- **Completeness.** For every hash function, the honest proof for secret `a₀` verifies
against the statement `a₀ • g` under the same index and context. -/
theorem pokVerify_pokProve (g : G) (H : ChallengeFn ι Ctx F G) (i : ι) (Φ : Ctx) (a₀ k : F) :
    PokVerify g H i Φ (a₀ • g) (pokProve g H i Φ a₀ k) := by
  simp only [PokVerify, TranscriptValid, pokProve]
  rw [add_smul, mul_comm, mul_smul]

/-- **Special soundness.** Two valid transcripts with the same first message `R` and
statement `φ` but distinct challenges determine the witness: `((μ₁ - μ₂) / (c₁ - c₂)) • g = φ`. -/
theorem pok_specialSound {g φ R : G} {c₁ c₂ μ₁ μ₂ : F} (h₁ : TranscriptValid g φ R c₁ μ₁)
    (h₂ : TranscriptValid g φ R c₂ μ₂) (hc : c₁ ≠ c₂) :
    ((μ₁ - μ₂) / (c₁ - c₂)) • g = φ := by
  unfold TranscriptValid at h₁ h₂
  have hsub : (μ₁ - μ₂) • g = (c₁ - c₂) • φ := by
    rw [sub_smul, sub_smul, h₁, h₂, add_sub_add_left_eq_sub]
  have hne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  rw [div_eq_inv_mul, mul_smul, hsub, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- For a fixed first message `R`, response `μ` and statement `φ ≠ 0`, two accepted challenges
are equal. -/
theorem challenge_unique {g φ R : G} {c₁ c₂ μ : F} (hφ : φ ≠ 0)
    (h₁ : TranscriptValid g φ R c₁ μ) (h₂ : TranscriptValid g φ R c₂ μ) : c₁ = c₂ := by
  unfold TranscriptValid at h₁ h₂
  have h : (c₁ - c₂) • φ = 0 := by
    rw [sub_smul, sub_eq_zero]; rw [h₁] at h₂; exact add_left_cancel h₂
  by_contra hne
  have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  apply hφ
  calc φ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • φ) := by rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
    _ = 0 := by rw [h, smul_zero]

/-- **Replay protection, combinatorial core.** For a fixed first message, response and
statement `φ ≠ 0`, at most one challenge is accepted. -/
theorem card_accepting_challenges_le_one [Fintype F] [DecidableEq G] (g φ R : G) (μ : F)
    (hφ : φ ≠ 0) :
    (Finset.univ.filter fun c : F => TranscriptValid g φ R c μ).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb =>
    challenge_unique hφ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

end Frost
