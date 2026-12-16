import Frost.Sign.Protocol
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Tactic.Ring

/-!
  # Simulating an honest signer from its public key share (G7, KG20 App. A.2)

  In the proof of KG20 Theorem 1, the simulator answers signing queries for the honest participant
  `P_t` without knowing `s_t`. In preprocessing it publishes `D = g^{z̄} · Y_t^{-c̄}` for a random
  `z̄` and a challenge value `c̄` it fixes in advance, together with an honest `E = g^e`. When the
  adversary later picks `(m, B)`, and with it `ρ`, the simulator answers `z = z̄ + e ρ`. It must
  then make the challenge come out right by programming `H₂(R, Y, m)` (here: `c = c̄ / λ`).

  This module proves the **oracle-free core** of that step, adaptively in `ρ`. The honest signer's
  `(D, E)` and its response as a function of `ρ`, `ρ ↦ d + e ρ + s c̄` (where `c̄ = λ c` is the
  effective challenge), are distributed exactly as the simulator's `(z̄ • g - c̄ • Yᵢ, e • g)` and
  `ρ ↦ z̄ + e ρ`. The simulator uses only `Yᵢ`, and its `D` does not depend on `ρ`.

  KG20's Algorithm 4 programs `H₂(R, Y, m) := c̄` directly, which is consistent only when the
  honest signer's `λ = 1`. Here `c̄ = λ c` is the effective challenge and the challenge to
  program is `c̄ / λ`; `λ ≠ 0` holds because identifiers are nonzero and distinct
  (`Setup.pt_ne_zero`, `Setup.pt_injective`; not stated as a lemma here).

  **One honest signer only.** The trick fixes one effective challenge `c̄ⱼ = λⱼ c` per simulated
  signer in advance. KG20's proof takes `n = t`, so a session has a single honest signer. With
  `n > t`, Phase 1's simulator does not know the other honest participants' secret shares, so
  they would also have to be simulated. A session containing two simulated signers needs one
  `c` with `c̄ⱼ / λⱼ` equal for both, which independently fixed `c̄ⱼ` satisfy only with
  probability about `1/|F|`. So this core does **not** extend to `n > t` as is, and assembling
  Theorem 1 for general `n` needs a different simulation strategy.

  What this does **not** give: the protocol's challenge is `H₂(R, Y, m)`, which depends on `D`
  through `R`. The simulation is consistent only if the simulator can program `H₂` so that
  `λ · H₂(R, Y, m) = c̄`. That needs a query-based random-oracle model (and, for KG20's proof,
  forking): this file does not do it; `Frost.ROM.Interactive.realGame_le_sim` (Phase 3) does. Nonces
  are uniform in `F`; Fig. 2 samples
  them from `ℤ_q*`, a difference of at most `2/|F|` in statistical distance.

  Checked claims:

  * `realSigner_evalDistEq_simSigner`: perfect simulation of an honest signer's commitments and
    of its response for **every** binding factor `ρ`, from `Yᵢ = sᵢ • g` alone, for a fixed
    effective challenge `c̄ = λ c`.
  * `realSigner_share`: the real response is the protocol's `shareValue`.
-/

open OracleComp

namespace Frost.Sign

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]

/-- An honest signer's preprocessing commitments, with its response as a function of the binding
factor: nonces `(d, e)` uniform, output `(d • g, e • g, ρ ↦ d + e ρ + s c̄)`, where `c̄ = λ c` is
the effective challenge. -/
noncomputable def realSigner (g : G) (s cbar : F) : ProbComp (G × G × (F → F)) :=
  (fun q : F × F => (q.1 • g, q.2 • g, fun ρ => q.1 + q.2 * ρ + s * cbar)) <$> ($ᵗ (F × F))

/-- The simulator from `Yᵢ` alone (KG20 App. A.2): `z̄, e` uniform, output
`(z̄ • g - c̄ • Yᵢ, e • g, ρ ↦ z̄ + e ρ)`. Its `D` does not depend on `ρ`. -/
noncomputable def simSigner (g Yi : G) (cbar : F) : ProbComp (G × G × (F → F)) :=
  (fun q : F × F => (q.1 • g - cbar • Yi, q.2 • g, fun ρ => q.1 + q.2 * ρ)) <$> ($ᵗ (F × F))

/-- **Perfect signer simulation, adaptive in `ρ` (oracle-free core of App. A.2).** If
`Yᵢ = s • g`, the honest signer's commitments together with its response function `ρ ↦ zᵢ(ρ)`
are equal in distribution to the simulator's, for every fixed effective challenge `c̄`. -/
theorem realSigner_evalDistEq_simSigner (g Yi : G) (s cbar : F) (hY : Yi = s • g) :
    realSigner g s cbar =ᵈ simSigner g Yi cbar := by
  let e : F × F → F × F := fun q => (q.1 + s * cbar, q.2)
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun q => (q.1 - s * cbar, q.2), fun q => Prod.ext (by simp [e]) rfl,
        fun q => Prod.ext (by simp [e]) rfl⟩
  have hcomp : (fun q : F × F => ((q.1 • g, q.2 • g, fun ρ => q.1 + q.2 * ρ + s * cbar) :
        G × G × (F → F))) =
      (fun q : F × F => ((q.1 • g - cbar • Yi, q.2 • g, fun ρ => q.1 + q.2 * ρ) :
        G × G × (F → F))) ∘ e := by
    funext q
    simp only [Function.comp, e, hY, Prod.mk.injEq]
    exact ⟨by module, trivial, funext fun ρ => by ring⟩
  unfold realSigner simSigner
  rw [hcomp, comp_map]
  exact EvalDistEq.map_congr _ (SampleableType.map_uniformSample_evalDistEq_of_bijective he)

omit [SampleableType F] in
/-- The real response is the protocol's `shareValue`: for the nonce pair `(d, e)`, `shareValue` is
`d + e ρ + (λ c) s`, i.e. `realSigner`'s response at `ρ = H₁(i, m, B)` with effective challenge
`c̄ = λ c`. -/
theorem realSigner_share {M Ctx : Type} {n : ℕ} (S : Frost.DKG.Setup n F G Ctx)
    (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M) (Y : G) (i : Fin n) (s d e : F) (m : M)
    (B : CommitmentList n G) :
    shareValue S H₁ H₂ Y i s ⟨d, e⟩ m B =
      d + e * bindingFactor H₁ m B i + s * (lam S B i * challenge H₂ H₁ Y m B) := by
  simp only [shareValue]; ring

end Frost.Sign
