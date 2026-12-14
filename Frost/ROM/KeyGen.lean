import Frost.DKG.Secrecy
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
  # The KeyGen adversary-view game in the query-based random-oracle model (PLAN-ROM.md, R1–R2)

  The part of the KeyGen execution of `Frost.DKG.Execution` that produces the **adversary's
  view**, as a VCVio oracle computation. The adversary, the honest provers and the honest
  verifiers all access the hash `H(i, Φ, φ, R)` only through **queries** to a random oracle,
  which the game implements by lazy sampling (`OracleSpec.randomOracle`, empty initial cache).
  This is the model in which forking — and so KG20's extractor and Theorem 1 — can be expressed.

  **Scope of the game.** `gameComp` runs Round 1 (honest proofs by oracle query, the adversary's
  rushing broadcasts, verification of every proof by oracle query) and releases the honest
  shares addressed to corrupted participants exactly when `view2Of` does. It then hands the view
  to the adversary's final stage. It does not run the corrupted participants' Round-2 shares or
  compute the honest outputs, because the adversary's view does not depend on them (and honest
  outcomes are a function of the view, `Frost.DKG.Secrecy.outcome_eq_publicOutcome`). R3 and R5
  will need an extended game that also returns the broadcasts, shares and keys.

  **Query order.** All honest challenges are queried before the adversary's first stage, also at
  dummy points for corrupted indices (never used). The adversary has no pre-protocol stage. For
  output distributions of deterministic adversaries nothing is lost. But the "adversary queried
  `(h, Φ, ω, R)` first" bad event of KG20's simulation cannot occur in this game, and these extra
  `2n` game-made queries will count once queries are bounded.

  **Adversary.** `ROAdversary` is static (fixed `corrupt`), rushing, deterministic, and makes
  oracle queries in its Round-1 stage and in its final stage. Being stateless between stages
  is harmless for a deterministic adversary, which can recompute earlier stages from its view,
  but recomputation repeats queries. Randomized adversaries are covered only by the informal
  mixture argument. No query bound is imposed yet.

  **Bridge.** Evaluating the game against a fixed table `O` gives the adversary's final stage on
  the whole-function `Execution` views with hash `hashOf O` (`eval_gameComp`). With VCVio's
  lazy-equals-eager theorem, statements about the adversary's output transfer from
  `Frost.DKG.Secrecy`. Results that are joint with honest coins or honest outputs do not transfer
  through this game.

  **What ROM secrecy is and is not.** `keyGen_secrecy_ROM` compares the real lazy-ROM game with
  the **whole-table** simulator `keyGenSimulator`. That simulator samples and programs a table of
  size `|F|^|Query|`, so it is not efficient, and the result is a corollary of `keyGen_secrecy`
  (no stronger than Phase 1). No query-level `SimKeyGen` and no bad-event bound are proved here.

  Checked claims:

  * `eval_queryAll`: answering a block of queries from a table returns the table's values.
  * `eval_gameComp`: the game evaluated against `O` is the adversary's final stage on the
    `Execution` views with `hashOf O`.
  * `realROGame_evalDistEq_eager`: the lazy-oracle game equals the game against a uniformly
    sampled table.
  * `keyGen_secrecy_ROM`: for every query-based static adversary corrupting fewer than `t`
    participants, its output in the real lazy-ROM KeyGen, with honest participant `h` holding
    secret `x`, is distributed exactly as its output against KG20's `SimKeyGen` run on
    `ω = x • g` (the explicit, whole-table `keyGenSimulator`).
-/

open OracleComp OracleSpec

namespace Frost.ROM

open Frost.DKG Frost.DKG.Secrecy

section QueryAll

variable {D R : Type}

/-- Ask the queries `qs 0, …, qs (m-1)` in order and return the answers. -/
def queryAll : {m : ℕ} → (Fin m → D) → OracleComp (D →ₒ R) (Fin m → R)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
    let r ← (liftM ((D →ₒ R).query (qs 0)) : OracleComp (D →ₒ R) R)
    let rs ← queryAll (Fin.tail qs)
    pure (Fin.cons r rs)

/-- Answering a block of queries from a table `O` returns `O` on each query. -/
theorem eval_queryAll (O : D → R) :
    ∀ {m : ℕ} (qs : Fin m → D),
      evalWithAnswerFn (QueryImpl.ofFn O) (queryAll (R := R) qs) = O ∘ qs
  | 0, qs => funext fun i => i.elim0
  | m + 1, qs => by
    simp only [queryAll, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_queryAll O,
      evalWithAnswerFn_liftM_query]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [QueryImpl.ofFn, Fin.tail]

end QueryAll

variable {F G Ctx : Type} [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx]
  {n d : ℕ}

/-- The random oracle: queries `(i, Φ, φ, R)`, answers in `F`. -/
abbrev ROSpec (n : ℕ) (F G Ctx : Type) := Query n G Ctx →ₒ F

/-- A static, rushing, deterministic KeyGen adversary with random-oracle access in every stage,
producing a final output of type `β`. -/
structure ROAdversary (n d : ℕ) (F G Ctx β : Type) [Field F] [AddCommGroup G] [Module F G] where
  /-- The corrupted participants, fixed in advance. -/
  corrupt : Finset (Fin n)
  /-- Round-1 broadcasts of the corrupted participants, from the honest broadcasts. -/
  round1 : (Fin n → Option (Round1Msg (d + 1) F G)) →
    OracleComp (ROSpec n F G Ctx) (Fin n → Round1Msg (d + 1) F G)
  /-- The adversary's output, from its whole view. -/
  final : (Fin n → Option (Round1Msg (d + 1) F G)) → (Fin n → Fin n → Option F) →
    OracleComp (ROSpec n F G Ctx) β

/-- The query-based adversary evaluated against a fixed oracle table: a whole-function
`Adversary` for `Frost.DKG.Secrecy`. Its Round-2 shares are a placeholder: they do not affect the
adversary's view, the only thing this game produces. -/
def ROAdversary.eval {β : Type} (A : ROAdversary n d F G Ctx β) (O : Oracle n F G Ctx) :
    Adversary n (d + 1) F G where
  corrupt := A.corrupt
  round1 v := evalWithAnswerFn (QueryImpl.ofFn O) (A.round1 v)
  round2 _ _ _ _ := 0

/-- **The query-based KeyGen adversary-view game** for honest coins `c`. Honest participants
query the oracle for their proof challenges; the adversary broadcasts; every Round-1 proof is
verified with oracle queries; honest participants that pass release their shares to the
corrupted ones; the adversary outputs. -/
def gameComp {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : HonestCoins n (d + 1) F) : OracleComp (ROSpec n F G Ctx) β := do
  let chs ← queryAll (R := F) fun l => (l, S.ctx, c.coeffs l 0 • S.g, c.nonce l • S.g)
  let msg : Fin n → Round1Msg (d + 1) F G := fun l =>
    ⟨commit S.g (c.coeffs l), ⟨c.nonce l • S.g, c.nonce l + c.coeffs l 0 * chs l⟩⟩
  let v1 : Fin n → Option (Round1Msg (d + 1) F G) := fun l =>
    if l ∈ A.corrupt then none else some (msg l)
  let adv ← A.round1 v1
  let bc : Fin n → Round1Msg (d + 1) F G := fun l => if l ∈ A.corrupt then adv l else msg l
  let vch ← queryAll (R := F) fun l =>
    (l, S.ctx, (bc l).commitment 0, (bc l).proof.commitment)
  let v2 : Fin n → Fin n → Option F := fun l j =>
    if j ∈ A.corrupt ∧ l ∉ A.corrupt ∧
        (∀ m, m ≠ l → (bc m).proof.response • S.g =
          (bc m).proof.commitment + vch m • (bc m).commitment 0) then
      some (evalCoeffs (c.coeffs l) (S.pt j))
    else none
  A.final v1 v2

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- **Evaluation lemma.** Evaluated against a table `O`, the query game is the adversary's final
stage on the whole-function `Execution` views, with hash `hashOf O` and the adversary evaluated
against `O`. -/
theorem eval_gameComp {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (c : HonestCoins n (d + 1) F) (O : Oracle n F G Ctx) :
    evalWithAnswerFn (QueryImpl.ofFn O) (gameComp S A c) =
      evalWithAnswerFn (QueryImpl.ofFn O)
        (A.final (Execution.advView1 S (hashOf O) c (A.eval O))
          (Execution.advView2 S (hashOf O) c (A.eval O))) := by
  simp only [gameComp, evalWithAnswerFn_bind, eval_queryAll]
  congr 2

/-- The final output of the adversary, computed from a whole-function view: its `final` stage
evaluated against the view's oracle table. -/
def finalEval {β : Type} (A : ROAdversary n d F G Ctx β) (v : AdvView n d F G Ctx) : β :=
  evalWithAnswerFn (QueryImpl.ofFn v.1) (A.final v.2.1 v.2.2)

/-- **The real KeyGen in the lazy random-oracle model.** Honest participant `h` holds secret `x`
(higher coefficients and proof nonce uniform), the other honest participants' coins are uniform,
and the oracle is sampled lazily from the empty cache. The result is the adversary's output. -/
noncomputable def realROGame {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (h : Fin n) (x : F) : ProbComp β := do
  let r ← $ᵗ ((Fin d → F) × F)
  let coins ← $ᵗ (Coins n d F)
  (simulateQ randomOracle (gameComp S A (withSecret coins h x r.1 r.2))).run' ∅

omit [Fintype F] in
/-- **Lazy equals eager for the KeyGen game.** The lazy-oracle game has the distribution of the
adversary's final output on the whole-function real game `Frost.DKG.Secrecy.realGame`. -/
theorem realROGame_evalDistEq_eager {β : Type} (S : Setup n F G Ctx)
    (A : ROAdversary n d F G Ctx β) (h : Fin n) (x : F) :
    realROGame S A h x =ᵈ finalEval A <$> realGame S A.eval h x := by
  have hlazy : ∀ c : HonestCoins n (d + 1) F,
      (simulateQ randomOracle (gameComp S A c)).run' ∅ =ᵈ
        (do let O ← $ᵗ (Oracle n F G Ctx)
            pure (evalWithAnswerFn (QueryImpl.ofFn O) (gameComp S A c))) := fun c => by
    let : MeasurableSpace β := ⊤
    exact EvalDistEq.of_evalDist_eq
      (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable (gameComp S A c))
  let body : Oracle n F G Ctx → ((Fin d → F) × F) → Coins n d F → β := fun O r coins =>
    evalWithAnswerFn (QueryImpl.ofFn O) (gameComp S A (withSecret coins h x r.1 r.2))
  have h1 : realROGame S A h x =ᵈ
      (do let r ← $ᵗ ((Fin d → F) × F)
          let coins ← $ᵗ (Coins n d F)
          let O ← $ᵗ (Oracle n F G Ctx)
          pure (body O r coins)) :=
    EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun coins => hlazy _
  have h2 : (do let r ← $ᵗ ((Fin d → F) × F)
                let coins ← $ᵗ (Coins n d F)
                let O ← $ᵗ (Oracle n F G Ctx)
                pure (body O r coins)) =ᵈ
      (do let r ← $ᵗ ((Fin d → F) × F)
          let O ← $ᵗ (Oracle n F G Ctx)
          let coins ← $ᵗ (Coins n d F)
          pure (body O r coins)) :=
    EvalDistEq.bind_right _ fun r => EvalDistEq.bind_bind_swap _ _ _
  have h3 : (do let r ← $ᵗ ((Fin d → F) × F)
                let O ← $ᵗ (Oracle n F G Ctx)
                let coins ← $ᵗ (Coins n d F)
                pure (body O r coins)) =ᵈ
      (do let O ← $ᵗ (Oracle n F G Ctx)
          let r ← $ᵗ ((Fin d → F) × F)
          let coins ← $ᵗ (Coins n d F)
          pure (body O r coins)) :=
    EvalDistEq.bind_bind_swap _ _ _
  have h4 : (do let O ← $ᵗ (Oracle n F G Ctx)
                let r ← $ᵗ ((Fin d → F) × F)
                let coins ← $ᵗ (Coins n d F)
                pure (body O r coins)) =ᵈ
      (($ᵗ (Oracle n F G Ctx × (Fin d → F) × F)) >>= fun r' => do
          let coins ← $ᵗ (Coins n d F)
          pure (body r'.1 r'.2 coins)) := by
    have hpair := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (α := Oracle n F G Ctx) (β := (Fin d → F) × F) (f := Prod.mk)
      Function.bijective_id).symm
    have := EvalDistEq.bind_left hpair fun r' : Oracle n F G Ctx × (Fin d → F) × F => do
      let coins ← $ᵗ (Coins n d F)
      pure (body r'.1 r'.2 coins)
    simpa only [bind_assoc, pure_bind] using this.symm
  have h5 : (($ᵗ (Oracle n F G Ctx × (Fin d → F) × F)) >>= fun r' => do
          let coins ← $ᵗ (Coins n d F)
          pure (body r'.1 r'.2 coins)) = finalEval A <$> realGame S A.eval h x := by
    simp only [realGame, map_bind, map_pure, finalEval, body, eval_gameComp]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5 ▸ EvalDistEq.refl _))))

/-- **KeyGen secrecy in the lazy random-oracle model.** Let `A` be any query-based, static,
deterministic adversary corrupting a fixed set of fewer than `t` participants. For every
participant `h` and every secret `x` of `h`, the adversary's output in the real lazy-ROM KeyGen is
distributed exactly as its output against the explicit simulator `keyGenSimulator` (KG20's
`SimKeyGen`, which programs the oracle at `(h, Φ, ω, R)`) run on `ω = x • g`. (Requires
`t ≤ |F|`.) -/
theorem keyGen_secrecy_ROM {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    {T : Finset (Fin n)} (hT : A.corrupt = T) (hcard : T.card < d + 1)
    (hF : d + 1 ≤ Fintype.card F) (h : Fin n) (x : F) :
    realROGame S A h x =ᵈ
      finalEval A <$> keyGenSimulator S A.eval T (by omega) hF h (x • S.g) :=
  (realROGame_evalDistEq_eager S A h x).trans
    (EvalDistEq.map_congr _ (keyGen_secrecy S A.eval (fun _ => hT) hcard hF h x))

end Frost.ROM
