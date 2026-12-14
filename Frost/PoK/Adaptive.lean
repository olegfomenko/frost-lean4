import Frost.PoK.VCVio

/-!
  # Adaptive extraction for the KeyGen proof of knowledge

  In KeyGen a corrupted participant chooses its statement `φ = φₗ₀` itself, after seeing the
  honest broadcasts and making any random-oracle queries. VCVio's `knowledgeExtractor_success`
  (used by `Frost.PoK.pok_knowledgeExtraction`) handles only a statement fixed in advance. This
  module proves extraction for an **adaptively chosen** statement, using the fact that FROST
  hashes the statement into the challenge, `c = H(i, Φ, φ, R)`. Forking at that query replays the
  same `φ` and `R` with a fresh challenge.

  **Construction.** `adaptiveSigma g` is the Schnorr Σ-protocol with the statement moved into the
  transcript. Its commitment is `(φ, R)`, its response `(φ, z)`, and it accepts when both carry
  the same `φ` and `z • g = R + c • φ`. Its Fiat–Shamir transform over messages `(i, Φ)` hashes
  `((i, Φ), (φ, R))`, which encodes FROST's `H(i, Φ, φ, R)`. This correspondence is by
  construction; `adaptiveSigma_verify_iff` relates acceptance for an explicit challenge to
  `TranscriptValid`. Its `sim` field is an unused placeholder: no HVZK claim is made for
  `adaptiveSigma`.

  **Why a new extraction statement.** VCVio's extractor guarantee "the witness satisfies the
  relation" is vacuous here, since `(a • g, a)` satisfies `a • g = φ` for any `a`. So we prove a
  stronger event (`adaptiveExtract_success`): the extractor returns a trace `x` that the prover's
  own wrapped run can produce, whose proof is accepted at a usable fork point, together with `a`
  such that `a • g = φ` for **the statement `φ` in that accepted transcript**.

  **Scope.** This is single-proof extraction for a **standalone** prover in VCVio's query-based
  oracle model.
  * The success event is possibilistic: the returned trace is a possible accepted run, namely
    the first fork branch conditioned on the fork succeeding, so it is not distributed like a
    plain run.
  * The trace records the forgery and caches, not the prover's state, so a reduction cannot
    resume the adversary from it.
  * Nothing connects this theorem to the whole-table KeyGen model (`Frost.DKG.Execution` and
    `Frost.DKG.Secrecy` use a whole-function oracle) or to `Frost.DKG.Secrecy.reduction_success`.
    So it does not discharge the extractor of that model.
  * Joint extraction of the `t - 1` corrupted participants' proofs from one KeyGen execution is
    not proved here. It is proved elsewhere in the query-model games, by rerunning KeyGen round 1
    (not nested forking): `Frost.ROM.Interactive.kgExtract_correct` / `kgExtract_fail_le`
    (Phase 3) and the PedPoP reductions' `prEvent_extFail_le` (Phases 4–6).
  * The bounds use truncated subtraction and are vacuous when `acc / (Q + 1) ≤ 1/|F|`.

  Checked claims:

  * `adaptiveSigma_verify_iff`: acceptance is FROST's proof check with the hashed challenge.
  * `adaptiveSigma_speciallySound`: two accepting transcripts on one commitment `(φ, R)` with
    distinct challenges give `a` with `a • g = φ`.
  * `adaptiveExtract_success`: with `acc` the probability that the prover's proof is accepted
    at a fork point, the extractor succeeds, in the strong sense above, with probability at
    least `acc · (acc / (Q + 1) - 1/|F|)`.
  * `adaptiveExtract_success_of_acceptance`: the same bound with `acc` the actual acceptance
    probability of the Fiat–Shamir verifier, for a prover making at most `Q` hash queries.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.PoK

variable {F G : Type} [Field F] [SampleableType F] [AddCommGroup G] [Module F G]
  [SampleableType G] [DecidableEq G]

/-- The relation `a • g = φ` on pairs `(φ, a)`; the statement type is `Unit` because the prover
chooses `φ`. -/
def adaptiveRel (g : G) : Unit → G × F → Bool :=
  fun _ w => decide (w.2 • g = w.1)

/-- The Schnorr Σ-protocol with the statement carried in the commitment `(φ, R)` and the response
`(φ, z)`. -/
def adaptiveSigma (g : G) : SigmaProtocol Unit (G × F) (G × G) F F (G × F) (adaptiveRel g) where
  commit _ w := do
    let r ← $ᵗ F
    return ((w.1, r • g), r)
  respond _ w r c := pure (w.1, r + c * w.2)
  verify _ pc c p := decide (p.1 = pc.1 ∧ p.2 • g = pc.2 + c • pc.1)
  sim _ := do
    let r ← $ᵗ F
    return (r • g, r • g)
  extract c₁ p₁ c₂ p₂ := pure (p₁.1, (p₁.2 - p₂.2) / (c₁ - c₂))

/-- The generator of statement–witness pairs: `a` uniform, `φ = a • g`. -/
def adaptiveRelation (g : G) : GenerableRelation Unit (G × F) (adaptiveRel g) where
  gen := do
    let a ← $ᵗ F
    return ((), (a • g, a))
  gen_sound x w h := by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    obtain ⟨a, _, -, rfl⟩ := h
    simp [adaptiveRel]

omit [SampleableType G] in
/-- Acceptance of `adaptiveSigma` on commitment `(φ, R)`, challenge `c`, response `(φ', z)` is:
`φ' = φ` and the FROST transcript check `TranscriptValid g φ R c z`. -/
theorem adaptiveSigma_verify_iff (g φ R φ' : G) (c z : F) :
    (adaptiveSigma g).verify () (φ, R) c (φ', z) = true ↔ φ' = φ ∧ TranscriptValid g φ R c z := by
  simp [adaptiveSigma, TranscriptValid]

omit [SampleableType G] in
/-- `adaptiveSigma` is specially sound: from two accepting transcripts on the same `(φ, R)` with
distinct challenges, the extractor outputs `(φ, a)` with `a • g = φ`. -/
theorem adaptiveSigma_speciallySound (g : G) :
    SigmaProtocol.SpeciallySound (adaptiveSigma (F := F) g) := by
  rintro ⟨⟩ ⟨φ, R⟩ c₁ c₂ ⟨φ₁, z₁⟩ ⟨φ₂, z₂⟩ hc h₁ h₂ w hw
  rw [adaptiveSigma_verify_iff] at h₁ h₂
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  simp only [adaptiveSigma, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  simp only [adaptiveRel, decide_eq_true_eq]
  exact pok_specialSound h₁ h₂ hc

section Extraction

variable [Fintype F] [Inhabited F] [DecidableEq F] (g : G) (M : Type) [DecidableEq M]

/-- The singleton replay challenge oracle answers uniformly. A global instance, so downstream
code can state the probabilities in these theorems. -/
noncomputable instance instUniformReplay : UniformAnswerMeasure (Unit →ₒ F) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- The forkable wrapped run of a prover for `adaptiveSigma`: VCVio's `runTrace` of the prover
with its final verifier query appended. -/
noncomputable abbrev wrappedRun (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M)
    (msg : M) : OracleComp (FiatShamir.Fork.wrappedSpec F) (FiatShamir.Fork.Trace (G × G) F
      (G × F) M) :=
  FiatShamir.Fork.runTrace (adaptiveSigma g) (adaptiveRelation g) M
    (FiatShamir.proverWithFinalQuery (adaptiveSigma g) (adaptiveRelation g) M prover msg) ()

/-- Read a witness off a pair of forked traces: if both have cached challenges `ω₁ ≠ ω₂` at
their targets, return the first trace and `(z₁ - z₂) / (ω₁ - ω₂)`. -/
def extractBranch :
    Option (FiatShamir.Fork.Trace (G × G) F (G × F) M ×
      FiatShamir.Fork.Trace (G × G) F (G × F) M) →
      Option (FiatShamir.Fork.Trace (G × G) F (G × F) M × F)
  | none => none
  | some (x₁, x₂) =>
    match x₁.roCache x₁.target, x₂.roCache x₂.target with
    | some ω₁, some ω₂ =>
      if ω₁ ≠ ω₂ then some (x₁, (x₁.forgery.2.2.2 - x₂.forgery.2.2.2) / (ω₁ - ω₂)) else none
    | _, _ => none

/-- **The adaptive extractor.** Fork the prover's wrapped run at the query of its final proof and
read the witness off the two transcripts. -/
noncomputable def adaptiveExtract (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M)
    (msg : M) (Q : ℕ) :
    OracleComp (FiatShamir.Fork.wrappedSpec F)
      (Option (FiatShamir.Fork.Trace (G × G) F (G × F) M × F)) :=
  extractBranch M <$>
    contextFork (wrappedRun g M prover msg)
      (fun j : ℕ ⊕ Unit => match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
      (FiatShamir.Fork.forkPoint (G × G) F (G × F) M Q)

/-- Success of the adaptive extractor: it returns a trace `x` that the prover's wrapped run can
produce, whose proof is accepted at a usable fork point, and `a` with `a • g = φ` for the
statement `φ` in that accepted transcript. -/
def ExtractSuccess (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M) (msg : M)
    (Q : ℕ) (o : Option (FiatShamir.Fork.Trace (G × G) F (G × F) M × F)) : Prop :=
  ∃ x a, o = some (x, a) ∧ x ∈ support (wrappedRun g M prover msg) ∧
    (FiatShamir.Fork.forkPoint (G × G) F (G × F) M Q x).isSome ∧ a • g = x.forgery.2.1.1

/-- The per-run invariant: at a selected fork point, the trace's cached challenge at its target
equals the outer log's answer there, and the forgery verifies under it. -/
def forkInv (Q : ℕ) (x : FiatShamir.Fork.Trace (G × G) F (G × F) M)
    (log : QueryLog (unifSpec + (Unit →ₒ F))) : Prop :=
  ∀ s : Fin (Q + 1), FiatShamir.Fork.forkPoint (G × G) F (G × F) M Q x = some s →
    ∃ ω : F, QueryLog.getQueryValue? log (Sum.inr ()) (↑s : ℕ) = some ω ∧
      x.roCache x.target = some ω ∧
      (adaptiveSigma g).verify () x.target.2 ω x.forgery.2.2 = true

omit [Inhabited F] [SampleableType G] [Fintype F] [DecidableEq F] in
theorem forkInv_of_mem (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M) (msg : M)
    (Q : ℕ) {x : FiatShamir.Fork.Trace (G × G) F (G × F) M}
    {log : QueryLog (unifSpec + (Unit →ₒ F))}
    (h : (x, log) ∈ support (replayFirstRun (wrappedRun g M prover msg))) :
    forkInv g M Q x log := by
  classical
  intro s hs
  have htarget : x.queryLog[(↑s : ℕ)]? = some x.target :=
    FiatShamir.Fork.forkPoint_getElem?_eq_some_target (M := M) (Commit := G × G)
      (Resp := G × F) (Chal := F) hs
  have hverified : x.verified = true :=
    FiatShamir.Fork.verified_of_forkPoint_eq_some (M := M) (Commit := G × G) (Resp := G × F)
      (Chal := F) hs
  obtain ⟨hslt, htgt_eq⟩ := List.getElem?_eq_some_iff.1 htarget
  obtain ⟨ω, hcache_idx, hlog⟩ :=
    FiatShamir.Fork.runTrace_cache_outer_lockstep (adaptiveSigma g) (adaptiveRelation g) M _ ()
      h (↑s : ℕ) hslt
  rw [htgt_eq] at hcache_idx
  obtain ⟨ω', hcache', hverify⟩ :=
    FiatShamir.Fork.exists_cached_verify_of_runTrace_verified (adaptiveSigma g)
      (adaptiveRelation g) M _ () h hverified
  refine ⟨ω, hlog, hcache_idx, ?_⟩
  rwa [Option.some.inj (hcache'.symm.trans hcache_idx)] at hverify

omit [Fintype F] [Inhabited F] [DecidableEq F] [SampleableType G] in
/-- A trace from the logged first run is a possible output of the run itself. -/
theorem mem_support_of_mem_replayFirstRun {ι α : Type} {spec : OracleSpec ι}
    (main : OracleComp spec α) {x : α} {log : QueryLog spec}
    (h : (x, log) ∈ support (replayFirstRun main)) : x ∈ support main := by
  have hmap : Prod.fst <$> replayFirstRun main = main := by
    simp only [replayFirstRun, withQueryLog]
    rw [QueryImpl.fst_map_run_withLogging, simulateQ_ofLift_eq_self]
  rw [← hmap, support_map]
  exact ⟨(x, log), h, rfl⟩

omit [SampleableType G] in
/-- **Adaptive extraction (forking).** Let `acc` be the probability that the prover's proof is
accepted at a usable fork point. The adaptive extractor returns an accepted trace of the prover
together with the discrete logarithm of **that trace's** statement with probability at least
`acc · (acc / (Q + 1) - 1/|F|)`. -/
theorem adaptiveExtract_success (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M)
    (msg : M) (Q : ℕ) :
    let acc := Pr{let x ← wrappedRun g M prover msg}[
      (FiatShamir.Fork.forkPoint (G × G) F (G × F) M Q x).isSome]
    acc * (acc / (Q + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let o ← adaptiveExtract g M prover msg Q}[ExtractSuccess g M prover msg Q o] := by
  classical
  intro acc
  let main := wrappedRun g M prover msg
  let cf := FiatShamir.Fork.forkPoint (G × G) F (G × F) M Q
  let qb : ℕ ⊕ Unit → ℕ := fun j => match j with | .inl _ => 0 | .inr () => Q
  let P : FiatShamir.Fork.Trace (G × G) F (G × F) M → QueryLog (unifSpec + (Unit →ₒ F)) →
      Prop := fun x log => (x, log) ∈ support (replayFirstRun main) ∧ forkInv g M Q x log
  have hbound := FiatShamir.Fork.replayForkingBound (σ := adaptiveSigma g)
    (hr := adaptiveRelation g) (M := M)
    (FiatShamir.proverWithFinalQuery (adaptiveSigma g) (adaptiveRelation g) M prover msg) Q ()
    (P_out := P) (hP := fun h => ⟨h, forkInv_of_mem g M prover msg Q h⟩)
    (hreach := FiatShamir.Fork.runTrace_forkPoint_CfReachable (σ := adaptiveSigma g)
      (hr := adaptiveRelation g) (M := M) _ Q ())
  refine hbound.trans ?_
  unfold adaptiveExtract
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun r hr hE => ?_
  obtain ⟨x₁, x₂, s, log₁, log₂, rfl, hcf₁, hcf₂, hneq, ⟨hmem₁, hinv₁⟩, ⟨_, hinv₂⟩⟩ := hE
  obtain ⟨ω₁, hlog₁, hcache₁, hverify₁⟩ := hinv₁ s hcf₁
  obtain ⟨ω₂, hlog₂, hcache₂, hverify₂⟩ := hinv₂ s hcf₂
  have hω : ω₁ ≠ ω₂ := fun heq => hneq (by rw [hlog₁, hlog₂, heq])
  have htgt : x₁.target = x₂.target :=
    FiatShamir.Fork.runTrace_target_eq_of_mem_contextFork (adaptiveSigma g) (adaptiveRelation g)
      M _ Q () x₁ x₂ s hr hcf₁ hcf₂
  rw [htgt] at hverify₁
  have hφ : x₁.forgery.2.1 = x₂.target.2 := congrArg Prod.snd htgt
  rcases hT : x₂.target.2 with ⟨φ, R⟩
  rcases hp₁ : x₁.forgery.2.2 with ⟨φ₁, z₁⟩
  rcases hp₂ : x₂.forgery.2.2 with ⟨φ₂, z₂⟩
  rw [hT, hp₁, adaptiveSigma_verify_iff] at hverify₁
  rw [hT, hp₂, adaptiveSigma_verify_iff] at hverify₂
  refine ⟨x₁, (z₁ - z₂) / (ω₁ - ω₂), ?_, mem_support_of_mem_replayFirstRun main hmem₁,
    by simp [hcf₁], ?_⟩
  · simp only [extractBranch, hcache₁, hcache₂, ne_eq, hω, not_false_eq_true, ↓reduceIte,
      hp₁, hp₂]
  · rw [hφ, hT]
    exact pok_specialSound hverify₁.2 hverify₂.2 hω

omit [SampleableType G] in
/-- **Adaptive extraction from actual acceptance.** For a prover making at most `Q` hash queries
whose proof the Fiat–Shamir verifier accepts with probability `acc`, the adaptive extractor
returns one of its accepted traces together with the discrete log of that trace's statement
with probability at least `acc · (acc / (Q + 1) - 1/|F|)`. -/
theorem adaptiveExtract_success_of_acceptance
    (prover : FiatShamir.KnowledgeProver Unit (G × G) F (G × F) M) (msg : M) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := M) (oa := prover () msg) Q) :
    let acc := FiatShamir.knowledgeAcceptance (adaptiveSigma g) (adaptiveRelation g) M prover
      () msg
    acc * (acc / (Q + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let o ← adaptiveExtract g M prover msg Q}[ExtractSuccess g M prover msg Q o] := by
  intro acc
  have h := adaptiveExtract_success g M prover msg Q
  have hacc := FiatShamir.forkable_acceptance_eq_verification (adaptiveSigma g)
    (adaptiveRelation g) M prover () msg Q hQ
  simp only at h
  rw [show acc = _ from hacc.symm]
  exact h

end Extraction

end Frost.PoK
