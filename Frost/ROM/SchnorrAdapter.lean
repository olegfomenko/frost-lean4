import Frost.ROM.Couple
import VCVio.Schemes.Schnorr.Signature

/-!
  # A Schnorr adversary from a computation over the external oracles (R6)

  `advX g body`: the Schnorr EUF-CMA adversary that runs `body pk` over the uniform and hash
  oracles and makes no signing query. Its experiment is `expX` (`unforgeableExperiment_advX`),
  its advantage is the probability that `expX` outputs `true` under a lazy random oracle started
  empty (`advantage_advX`), and VCVio's `Schnorr.signature_euf_cma` (with no signing query) turns
  it into a discrete-logarithm solver (`advX_dlog`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {F G D : Type} [Field F] [DecidableEq F] [SampleableType F] [AddCommGroup G]
  [Module F G] [DecidableEq G] [SampleableType G] [DecidableEq D] (g : G)

/-- Embed the external oracles into the signing game's oracles. -/
def embedX : QueryImpl (XSpec (D × G) F) (OracleComp (XSpec (D × G) F + (D →ₒ G × F))) :=
  fun q => liftM ((XSpec (D × G) F + (D →ₒ G × F)).query (.inl q))

/-- The adversary running `body` with no signing query. -/
def advX (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) :
    SignatureAlg.UnforgeableAdversary (Schnorr.signature F G g D) where
  main pk := simulateQ embedX (body pk)

/-- The experiment of `advX`, unfolded. -/
def expX (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) :
    OracleComp (XSpec (D × G) F) Bool := do
  let x ← liftComp ($ᵗ F) (XSpec (D × G) F)
  let out ← body (x • g)
  let c ← xq (R := F) (out.1, out.2.1)
  pure (decide (out.2.2 • g = out.2.1 + c • (x • g)))

omit [DecidableEq F] [DecidableEq D] in
theorem simulateQ_signing_embedX {α : Type} (pk : G) (sk : F)
    (oa : OracleComp (XSpec (D × G) F) α) :
    simulateQ ((XSpec (D × G) F).passthrough +
        (Schnorr.signature F G g D).signingOracle pk sk) (simulateQ embedX oa) =
      (liftM oa : WriterT (QueryLog (D →ₒ G × F)) (OracleComp (XSpec (D × G) F)) α) := by
  rw [QueryImpl.passthrough_add, ← QueryImpl.simulateQ_compose]
  have : ((QueryImpl.id' (XSpec (D × G) F)).liftTarget
        (WriterT (QueryLog (D →ₒ G × F)) (OracleComp (XSpec (D × G) F))) +
        (Schnorr.signature F G g D).signingOracle pk sk) ∘ₛ
      (embedX (F := F) (G := G) (D := D)) =
      (QueryImpl.id' (XSpec (D × G) F)).liftTarget
        (WriterT (QueryLog (D →ₒ G × F)) (OracleComp (XSpec (D × G) F))) := by
    funext q
    simp [QueryImpl.compose, embedX]
  rw [this]
  apply WriterT.ext
  rw [writerT_run_simulateQ_liftTarget, simulateQ_id', WriterT.run_monadLift']

omit [DecidableEq F] [DecidableEq D] in
theorem unforgeableExperiment_advX (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) :
    SignatureAlg.unforgeableExperiment (advX g body) = expX g body := by
  classical
  simp only [SignatureAlg.unforgeableExperiment, SignatureAlg.runWithSigningOracle_def, advX,
    simulateQ_signing_embedX]
  simp only [Schnorr.signature, FiatShamir, Schnorr.sigma, DiffieHellman.dlogGenerable, expX, xq]
  simp
  rfl

omit [DecidableEq F] in
theorem advantage_advX (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) :
    SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F) D)
      (advX g body) = Pr{let z ← runX (expX g body) ∅}[z.1 = true] := by
  classical
  unfold SignatureAlg.unforgeableAdvantage
  rw [unforgeableExperiment_advX, FiatShamir.runtime_eq_runtimeWithCache_empty,
    FiatShamir.runtimeWithCache_evalDist, ← prEvent_eq_evalDist_singleton, StateT.run'_eq,
    prEvent_map]
  unfold runX
  congr!

omit [DecidableEq F] [DecidableEq D] in
/-- With no signing query, `advX` makes at most `qH` hash queries when `body` does. -/
theorem advX_queryBound (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) {qH : ℕ}
    (hb : ∀ pk, (body pk).IsQueryBoundP (fun t => t.isRight) qH) (pk : G) :
    FiatShamir.signHashQueryBound (M := D) (Commit := G) (Chal := F) (S' := G × F)
      (oa := (advX g body).main pk) 0 qH := by
  constructor
  · simp only [advX]
    generalize body pk = oa
    induction oa using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [embedX]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => ih u⟩
  · simp only [advX]
    have := hb pk
    generalize body pk = oa at this
    clear hb
    induction oa using OracleComp.inductionOn generalizing qH with
    | pure a => simp
    | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at this
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [embedX]
      rw [isQueryBoundP_query_bind_iff]
      rcases t with n | x
      · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at this
        exact ⟨Or.inl (by simp), fun u => ih u (this.2 u)⟩
      · simp only [Sum.isRight_inr, ite_true] at this
        refine ⟨Or.inr (this.1.resolve_left (by simp)), fun u => ?_⟩
        simpa using ih u (this.2 u)

/-- **The discrete-logarithm bound for `advX`** (VCVio's Schnorr theorem with no signing query). -/
theorem advX_dlog [Fintype F] (hg : Function.Bijective (· • g : F → G))
    (body : G → OracleComp (XSpec (D × G) F) (D × (G × F))) {qH : ℕ}
    (hb : ∀ pk, (body pk).IsQueryBoundP (fun t => t.isRight) qH) :
    let eps := Pr{let z ← runX (expX g body) ∅}[z.1 = true]
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment g
        (Schnorr.dlogReduction F G g D (advX g body) qH))}[x = true] := by
  have key := Schnorr.signature_euf_cma F G g hg D (advX g body) 0 qH
    (advX_queryBound g body hb)
  simp only [Nat.cast_zero, zero_mul, tsub_zero, advantage_advX] at key
  exact key

end Frost.ROM
