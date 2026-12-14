import Frost.ROM.KeyGen
import Frost.PoK.Adaptive

/-!
  # Extracting a corrupted participant's KeyGen secret in the query model (PLAN-ROM.md, R3)

  KeyGen Round 1, run against a query-based adversary, is a **Fiat–Shamir prover** for the
  corrupted participant `c`'s proof of knowledge. It samples the honest coins, makes the honest
  provers' oracle queries, runs the adversary's Round-1 stage, and outputs `c`'s broadcast
  `(φ_{c0}, (R_c, μ_c))`. The adaptive extractor of `Frost.PoK.Adaptive` applies to it directly:
  FROST hashes `(c, Φ, φ_{c0}, R_c)`, and `φ_{c0}` is chosen by the adversary.

  The oracle domains differ only in bracketing: KeyGen's queries `(i, Φ, φ, R)` are VCVio's
  Fiat–Shamir points `((i, Φ), (φ, R))` (`toFS`). The honest participants' coins are sampled
  inside the prover with uniform-selection queries.

  Checked claims:

  * `eval_round1Comp`: against a table `O`, the Round-1 computation returns the broadcasts of
    `Frost.DKG.Execution` with hash `hashOf O`.
  * `round1Ok_iff_adaptiveSigma`: an honest verifier's Round-1 check of a broadcast is
    `adaptiveSigma`'s verification of the broadcast's proof at the hashed challenge.
  * `keyGen_extraction`: for any query-based KeyGen adversary (deterministic: its coins are
    fixed) and any participant `c`, the adaptive extractor run on the KeyGen prover outputs,
    with probability at least `acc · (acc / (Q + 1) - 1/|F|)`, a trace in the support of the
    KeyGen prover's run whose transcript for `c` is accepted, together with `a` such that
    `a • g = φ_{c0}`. Here `acc` is the probability that `c`'s broadcast proof is accepted, and
    `Q` bounds the prover's hash queries. The trace holds `c`'s transcript, the oracle caches
    and the query log, not the other broadcasts or the adversary's state. `Q` is a hypothesis:
    `round1Comp` queries the challenges of all `n` participants, so `Q ≥ n + q_A` is needed,
    where `q_A` bounds the adversary's Round-1 queries.

  **Scope.**
  * One corrupted participant at a time. Joint extraction of all corrupted participants from
    one execution is `kgExtract_correct` / `kgExtract_fail_le` (`KGExtract.lean`, by rerunning
    KeyGen round 1, not nested forking), which `theorem1` uses; this lemma is not used there.
  * The honest participants run honestly. The extractor is not combined with
    `keyGenSimulator`, whose programmed oracle is a whole table, so this does not yet give the
    reduction of KG20 App. A.1.
  * The returned run is the first fork branch conditioned on success, and it cannot be
    resumed (see `Frost/PoK/Adaptive.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

open Frost.DKG Frost.DKG.Secrecy Frost.PoK

variable {F G Ctx : Type} [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx]
  {n d : ℕ}

/-- KeyGen Round 1 as an oracle computation: honest proofs by oracle query, then the adversary's
rushing broadcasts. Returns all broadcasts. -/
def round1Comp {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : HonestCoins n (d + 1) F) : OracleComp (ROSpec n F G Ctx) (Fin n → Round1Msg (d + 1) F G) :=
  do
  let chs ← queryAll (R := F) fun l => (l, S.ctx, c.coeffs l 0 • S.g, c.nonce l • S.g)
  let msg : Fin n → Round1Msg (d + 1) F G := fun l =>
    ⟨commit S.g (c.coeffs l), ⟨c.nonce l • S.g, c.nonce l + c.coeffs l 0 * chs l⟩⟩
  let adv ← A.round1 fun l => if l ∈ A.corrupt then none else some (msg l)
  pure fun l => if l ∈ A.corrupt then adv l else msg l

omit [Fintype F] [SampleableType F] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx] in
/-- Against a table `O`, Round 1 returns `Execution.broadcast` with hash `hashOf O`. -/
theorem eval_round1Comp {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : HonestCoins n (d + 1) F) (O : Oracle n F G Ctx) :
    evalWithAnswerFn (QueryImpl.ofFn O) (round1Comp S A c) =
      Execution.broadcast S (hashOf O) c (A.eval O) := by
  simp only [round1Comp, evalWithAnswerFn_bind, eval_queryAll, evalWithAnswerFn_pure]
  rfl

omit [Fintype F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- The honest Round-1 check of `ℓ`'s broadcast `m` is `adaptiveSigma`'s verification of
`m`'s proof, with commitment `(φ, R) = (m.commitment 0, m.proof.commitment)`, response
`(φ, μ)`, and the hashed challenge `H(ℓ, Φ, φ, R)`. -/
theorem round1Ok_iff_adaptiveSigma (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G)
    (l : Fin n) (m : Round1Msg (d + 1) F G) :
    Round1Ok S H l m ↔
      (adaptiveSigma S.g).verify () (m.commitment 0, m.proof.commitment)
        (H l S.ctx (m.commitment 0) m.proof.commitment) (m.commitment 0, m.proof.response) =
        true := by
  rw [adaptiveSigma_verify_iff]
  simp [Round1Ok, PokVerify]

/-- KeyGen queries `(i, Φ, φ, R)` as VCVio Fiat–Shamir points `((i, Φ), (φ, R))`. -/
def toFS (q : Query n G Ctx) : (Fin n × Ctx) × (G × G) :=
  ((q.1, q.2.1), (q.2.2.1, q.2.2.2))

/-- Answer KeyGen oracle queries through the Fiat–Shamir hash oracle. -/
def fsImpl : QueryImpl (ROSpec n F G Ctx)
    (OracleComp (unifSpec + ((Fin n × Ctx) × (G × G) →ₒ F))) :=
  fun q => HasQuery.query (spec := (Fin n × Ctx) × (G × G) →ₒ F) (toFS q)

/-- **KeyGen Round 1 as a Fiat–Shamir prover for participant `c`'s proof.** Sample the honest
coins, run Round 1 with every hash answered by the Fiat–Shamir oracle, and output `c`'s
broadcast as the transcript `((φ, R), (φ, μ))` of `adaptiveSigma`. -/
noncomputable def keyGenProver {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : Fin n) :
    FiatShamir.KnowledgeProver Unit (G × G) F (G × F) (Fin n × Ctx) :=
  fun _ _ => do
    let coins ← liftComp ($ᵗ (Coins n d F)) (unifSpec + ((Fin n × Ctx) × (G × G) →ₒ F))
    let bc ← simulateQ fsImpl (round1Comp S A (ofCoins coins))
    pure ((( bc c).commitment 0, (bc c).proof.commitment),
      ((bc c).commitment 0, (bc c).proof.response))

variable [Inhabited F] [DecidableEq F]

omit [Fintype G] [Fintype Ctx] in
/-- **Extraction of a corrupted participant's KeyGen secret (single participant).** For any
query-based KeyGen adversary `A` (deterministic) and participant `c`, let `acc` be the
probability that `c`'s Round-1 proof is accepted, the Fiat–Shamir verifier sharing the oracle
with the run, and let `Q` bound the KeyGen prover's hash queries. The adaptive extractor
returns, with probability at least `acc · (acc / (Q + 1) - 1/|F|)`, a trace in the support of
the KeyGen prover's run whose transcript for `c` is accepted, together with the discrete
logarithm `a` of `c`'s broadcast `φ_{c0}` in that trace: `a • g = φ_{c0}`. -/
theorem keyGen_extraction {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : Fin n) (Q : ℕ)
    (hQ : FiatShamir.nmaHashQueryBound (M := Fin n × Ctx)
      (oa := keyGenProver S A c () (c, S.ctx)) Q) :
    let acc := FiatShamir.knowledgeAcceptance (adaptiveSigma S.g) (adaptiveRelation S.g)
      (Fin n × Ctx) (keyGenProver S A c) () (c, S.ctx)
    acc * (acc / (Q + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let o ← adaptiveExtract S.g (Fin n × Ctx) (keyGenProver S A c) (c, S.ctx) Q}[
        ExtractSuccess S.g (Fin n × Ctx) (keyGenProver S A c) (c, S.ctx) Q o] :=
  adaptiveExtract_success_of_acceptance S.g (Fin n × Ctx) (keyGenProver S A c) (c, S.ctx) Q hQ

end Frost.ROM
