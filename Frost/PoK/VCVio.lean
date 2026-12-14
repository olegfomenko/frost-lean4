import Frost.PoK.Schnorr
import VCVio.Schemes.Schnorr.SigmaProtocol
import VCVio.CryptoFoundations.FiatShamir.Sigma.KnowledgeExtraction
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # The KeyGen proof of knowledge as VCVio's Schnorr Σ-protocol

  The KeyGen proof (KG20 Fig. 1, Round 1 step 2) is the Fiat–Shamir transform of the Schnorr
  Σ-protocol, hashing `(i, Φ, φ, R)`. VCVio formalizes that Σ-protocol as `Schnorr.sigma F G g`
  with verifier `z • g = R + c • pk`, which is our `TranscriptValid`. This module identifies the
  two, so VCVio's completeness, special-soundness and HVZK proofs, and its Fiat–Shamir knowledge
  extractor, apply to the FROST proof unchanged.

  The Fiat–Shamir layer hashes `(msg, R)`. Taking `msg = (i, Φ, φ)` reproduces FROST's
  `H(i, Φ, φ, R)`: the index and context string are the domain separation of §5.1, and putting
  the statement `φ` in the hash is FROST's choice (it is fixed in the extraction game below).

  Checked claims:

  * `sigma_verify_iff`: VCVio's Schnorr verifier is `TranscriptValid`.
  * `sigma_complete`, `sigma_speciallySound`, `sigma_hvzk`: completeness, special soundness and
    perfect honest-verifier zero knowledge of the KeyGen proof (VCVio's proofs).
  * `replay_prob_le`: a *fixed* transcript `(R, μ)` for a statement `φ ≠ 0` passes against a
    fresh uniform challenge with probability at most `1/|F|`. This is the single-shot core of
    domain separation: re-targeting a proof to another index, context or statement means
    facing a new oracle value. It is not a bound against an adversary that searches over
    many candidates (about `Q/|F|` for `Q` attempts), and it is not a multi-session
    statement; this model has one session.
  * `pok_knowledgeExtraction`: for a fixed statement `φ` and hash prefix `(i, Φ, φ)`, any prover
    that makes the proof verify with probability `acc` in the random-oracle model yields, by
    forking, a witness `w` with `w • g = φ` with probability at least
    `acc · (acc / (Q + 1) - 1/|F|)` (`Q` = random-oracle queries). This covers a statement
    fixed **before** the prover runs. A KeyGen adversary chooses its `φ_{ℓ0}` itself, after
    seeing the honest broadcasts, so this theorem does **not** by itself give the extractor
    KG20 App. A.1 uses. Adaptive single-proof extraction is `Frost.PoK.adaptiveExtract_success`
    (`Frost/PoK/Adaptive.lean`); joint multi-party extraction is proved in the query-model games
    by rerunning KeyGen round 1 (`Frost.ROM.Interactive.kgExtract_fail_le`, and the PedPoP
    reductions' `prEvent_extFail_le`), not from this theorem.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.PoK

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]
  [SampleableType G] [DecidableEq G]

/-- VCVio's Schnorr verifier accepts `(R, c, μ)` for statement `φ` iff the FROST transcript
check `μ • g = R + c • φ` holds. -/
theorem sigma_verify_iff (g φ R : G) (c μ : F) :
    (Schnorr.sigma F G g).verify φ R c μ = true ↔ TranscriptValid g φ R c μ := by
  simp [Schnorr.sigma, TranscriptValid]

/-- The KeyGen proof's Σ-protocol is perfectly complete. -/
theorem sigma_complete (g : G) : (Schnorr.sigma F G g).PerfectlyComplete :=
  Schnorr.sigma_complete F G g

/-- The KeyGen proof's Σ-protocol is specially sound. -/
theorem sigma_speciallySound (g : G) : SigmaProtocol.SpeciallySound (Schnorr.sigma F G g) :=
  Schnorr.sigma_speciallySound F G g

/-- The KeyGen proof's Σ-protocol is perfect honest-verifier zero knowledge, with the
simulator `c, z ←$ F; R = z • g - c • φ` that KG20 App. A.1 uses for the embedded party. -/
theorem sigma_hvzk (g : G) :
    (Schnorr.sigma F G g).PerfectHVZK (Schnorr.simTranscript F G g) :=
  Schnorr.sigma_hvzk F G g

omit [SampleableType G] [DecidableEq G] in
/-- **Single-shot replay bound.** Fix a first message `R`, response `μ` and statement `φ ≠ 0`
in advance. Against a fresh uniform challenge (for example, the oracle's answer at a hash input
`(i, Φ, φ, R)` other than the one the proof was made for), the transcript verifies with
probability at most `1 / |F|`. This says nothing about adversaries that choose `(φ, R, μ)` after
querying the oracle. -/
theorem replay_prob_le [Fintype F] (g φ R : G) (μ : F) (hφ : φ ≠ 0) :
    Pr{let c ← $ᵗ F}[TranscriptValid g φ R c μ] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
  calc ((Finset.univ.filter fun c : F => TranscriptValid g φ R c μ).card : ℝ≥0∞) *
        (Fintype.card F : ℝ≥0∞)⁻¹
      ≤ 1 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast card_accepting_challenges_le_one g φ R μ hφ
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ := one_mul _

/-- The key relation `sk • g = pk` with its honest generator (uniform `sk`). VCVio's extractor
uses the generator only as a fallback when forking fails. -/
def keyRelation (g : G) : GenerableRelation G F (fun pk sk => decide (sk • g = pk)) where
  gen := do
    let x ← $ᵗ F
    return (x • g, x)
  gen_sound x w h := by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    obtain ⟨y, _, rfl, rfl⟩ := h
    simp

variable (M : Type) [DecidableEq M]

/-- **Per-statement knowledge extraction for the KeyGen proof (ROM, forking).** For a fixed
statement `φ` and hash prefix `msg` (FROST: `msg = (i, Φ, φ)`), a prover that makes at most `Q`
random-oracle queries and is accepted with probability `acc` yields, via VCVio's replay-forking
extractor, a witness `w` with `w • g = φ` with probability at least
`acc · (acc / (Q + 1) - 1/|F|)`. -/
theorem pok_knowledgeExtraction [Fintype F] [Inhabited F] [DecidableEq F] (g : G)
    (prover : FiatShamir.KnowledgeProver G G F F M) (φ : G) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover φ msg) Q) :
    let acc := FiatShamir.knowledgeAcceptance (Schnorr.sigma F G g) (keyRelation g) M prover
      φ msg
    acc * (acc / (Q + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let w ← (FiatShamir.knowledgeExtractor (Schnorr.sigma F G g) (keyRelation g) M prover
        msg Q φ)}[decide (w • g = φ) = true] :=
  FiatShamir.knowledgeExtractor_success (Schnorr.sigma F G g) (keyRelation g) M
    (Schnorr.sigma_speciallySound F G g) prover φ msg Q hQ

end Frost.PoK
