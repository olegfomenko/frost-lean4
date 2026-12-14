import Frost.Sign.Protocol
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # The binding factor (G6, KG20 §5.2)

  FROST "binds" each response to `(m, B)` through `ρᵢ = H₁(i, m, B)`. The paper's intent is
  that a signer's commitment share `Rᵢ = Dᵢ + ρᵢ • Eᵢ` (additively) cannot be predicted before
  `(m, B)` is fixed, and that a share made for one session does not verify in another. What is
  proved here is narrower; see the caveats below. In the random-oracle
  model, `ρᵢ` for a new `(m, B)` is a fresh uniform value. These are **single-shot** bounds for
  one fresh `ρ`. They do not bound an adversary that tries many `(m, B)` (about `Q/|F|` for `Q`
  attempts), and they are not the generalized-birthday analysis of KG20 §6.2, which the paper
  itself gives only heuristically.

  Checked claims:

  * `smul_hit_prob_le`: for `E ≠ 0` and any target `X`, `Pr[ρ • E = X] ≤ 1/|F|`.
  * `entryCommitment_unpredictable`: the same, stated for the protocol's `entryCommitment` with
    `H₁` answering the signer's query `(i, m, B)` with a fresh uniform value.
  * `commitment_unpredictable`: for `Eᵢ ≠ 0` (guaranteed by the `G*` check), a signer's
    commitment share `Dᵢ + ρ • Eᵢ` for a fresh `ρ` hits any fixed target with probability at
    most `1/|F|`.
  * `crossSession_prob_le`: a fixed response `z` passes the aggregator's check
    `z • g = Dᵢ + ρ′ • Eᵢ + w` for a fresh `ρ′` (and any fixed `w = (c′λᵢ) • Yᵢ`) with probability
    at most `1/|F|`. So a share cannot be replayed into another session, for a challenge fixed in
    advance. If `w` may depend on `ρ′`, as `c′ = H₂(R′, …)` does in the protocol, the bound fails:
    `w(ρ′) = z • g - Dᵢ - ρ′ • Eᵢ` makes the event certain. These lemmas are generic statements
    about `ρ • E`; they connect to the protocol through `entryCommitment e = e.D + ρ • e.E`.
-/

open OracleComp
open scoped ENNReal

namespace Frost.Sign

variable {F G : Type} [Field F] [Fintype F] [SampleableType F] [AddCommGroup G] [Module F G]

omit [SampleableType F] in
/-- For `E ≠ 0` at most one `ρ` satisfies `ρ • E = X`. -/
theorem card_smul_hit_le_one [DecidableEq G] (E X : G) (hE : E ≠ 0) :
    (Finset.univ.filter fun ρ : F => ρ • E = X).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have h : (a - b) • E = 0 := by
    rw [sub_smul, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2, sub_self]
  by_contra hab
  apply hE
  calc E = (a - b)⁻¹ • ((a - b) • E) := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hab), one_smul]
    _ = 0 := by rw [h, smul_zero]

/-- **A fresh scalar hits a target with probability at most `1/|F|`.** For `E ≠ 0` and any `X`,
`Pr_{ρ ←$ F}[ρ • E = X] ≤ 1/|F|`. -/
theorem smul_hit_prob_le (E X : G) (hE : E ≠ 0) :
    Pr{let ρ ← $ᵗ F}[ρ • E = X] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
  calc ((Finset.univ.filter fun ρ : F => ρ • E = X).card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹
      ≤ 1 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast card_smul_hit_le_one (F := F) E X hE
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ := one_mul _

/-- **Commitment shares are unpredictable.** For `Eᵢ ≠ 0` and any fixed target `T`, a fresh
binding factor makes `Dᵢ + ρ • Eᵢ = T` with probability at most `1/|F|`. -/
theorem commitment_unpredictable (D E T : G) (hE : E ≠ 0) :
    Pr{let ρ ← $ᵗ F}[D + ρ • E = T] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have h : ∀ ρ : F, (D + ρ • E = T) ↔ (ρ • E = T - D) := fun ρ => by
    constructor <;> intro h' <;> [rw [← h']; rw [h']] <;> abel
  simp only [h]
  exact smul_hit_prob_le E (T - D) hE

/-- **Shares do not transfer between sessions.** A fixed response `z` passes the check
`z • g = Dᵢ + ρ′ • Eᵢ + w` for a fresh binding factor `ρ′` (with `w = (c′λᵢ) • Yᵢ` fixed in
advance) with probability at most `1/|F|`. -/
theorem crossSession_prob_le (g D E w : G) (hE : E ≠ 0) (z : F) :
    Pr{let ρ ← $ᵗ F}[z • g = D + ρ • E + w] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have h : ∀ ρ : F, (z • g = D + ρ • E + w) ↔ (ρ • E = z • g - D - w) := fun ρ => by
    constructor <;> intro h' <;> [rw [h']; rw [h']] <;> abel
  simp only [h]
  exact smul_hit_prob_le E _ hE

/-- **Protocol form: a fresh binding factor makes `Rᵢ` unpredictable.** Fix the binding hash `H₁`
everywhere except at signer `e.id`'s query `(e.id, m, B)`, whose answer `ρ` is fresh and uniform,
as in the random-oracle model. Then for `Eᵢ ≠ 0` the signer's commitment share
`entryCommitment H₁ m B e` hits any fixed target with probability at most `1/|F|`. -/
theorem entryCommitment_unpredictable {n : ℕ} {M : Type} [DecidableEq M] [DecidableEq G]
    (H₁ : BindingHash n F G M) (m : M) (B : CommitmentList n G) (e : Entry n G) (hE : e.E ≠ 0)
    (T : G) :
    Pr{let ρ ← $ᵗ F}[entryCommitment
        (fun i' m' B' => if i' = e.id ∧ m' = m ∧ B' = B then ρ else H₁ i' m' B') m B e = T] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simp only [entryCommitment, bindingFactor, and_self, ↓reduceIte]
  exact commitment_unpredictable e.D e.E T hE

end Frost.Sign
