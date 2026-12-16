import Frost.ROM.KeyGen

/-!
  # The efficient KeyGen simulator in the lazy random-oracle model (PLAN-ROM.md, R3, second half)

  `Frost.ROM.keyGen_secrecy_ROM` compares the real lazy-ROM KeyGen with Phase 1's
  `keyGenSimulator`, which samples and programs a **whole** oracle table. This module gives the
  simulator KG20 actually describes (App. A.1, `SimKeyGen`): it samples `x̄, c, z`, sets
  `R = z • g - c • ω`, and **programs the lazy random oracle at the single point**
  `(h, Φ, ω, R)` to `c` before the game starts. Every other answer is sampled lazily, on demand.

  **No bad event.** KG20's simulation fails if the adversary queried `(h, Φ, ω, R)` before the
  simulator programs it. In this game the adversary has no stage before the honest Round-1
  broadcast, so the cache is empty when the simulator programs it and the simulation is
  **exact**. (`gameComp` makes its own honest challenge queries first; in the simulated game it
  still queries participant `h`'s unused real-coin point, which is harmless.) An adversary stage
  before KeyGen is not part of KG20's model: Algorithm 2 runs `SimKeyGen` before the forger is
  started.

  Checked claims:

  * `eval_gameCompWith`: evaluated against a table, the game with participant `h`'s messages
    supplied is Phase 1's `assemble`d view, read by the adversary's final stage.
  * `simROGame_evalDistEq`: the lazily programmed simulator has the distribution of the adversary's
    output on Phase 1's (whole-table) `simGame`.
  * `keyGen_secrecy_ROM_lazy`: for every query-based static adversary and every coalition
    embedding, the real lazy-ROM KeyGen with honest secret `x` is distributed exactly as the
    efficient simulator `simROGame` run on `ω = x • g`.
-/

open OracleComp OracleSpec

namespace Frost.ROM

open Frost.DKG Frost.DKG.Secrecy

variable {F G Ctx : Type} [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx]
  {n d : ℕ}

/-- The KeyGen adversary-view game of `gameComp`, with participant `h`'s Round-1 message `mh` and
its shares `shh` supplied from outside; the other honest participants use `coins`. -/
def gameCompWith {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    (coins : Coins n d F) (h : Fin n) (mh : Round1Msg (d + 1) F G) (shh : Fin n → F) :
    OracleComp (ROSpec n F G Ctx) β := do
  let chs ← queryAll (R := F) fun l => (l, S.ctx, coins.1 l 0 • S.g, coins.2 l • S.g)
  let msg : Fin n → Round1Msg (d + 1) F G := Function.update (fun l =>
    ⟨commit S.g (coins.1 l), ⟨coins.2 l • S.g, coins.2 l + coins.1 l 0 * chs l⟩⟩) h mh
  let v1 : Fin n → Option (Round1Msg (d + 1) F G) := fun l =>
    if l ∈ A.corrupt then none else some (msg l)
  let adv ← A.round1 v1
  let bc : Fin n → Round1Msg (d + 1) F G := fun l => if l ∈ A.corrupt then adv l else msg l
  let vch ← queryAll (R := F) fun l =>
    (l, S.ctx, (bc l).commitment 0, (bc l).proof.commitment)
  let sh : Fin n → Fin n → F :=
    Function.update (fun l j => evalCoeffs (coins.1 l) (S.pt j)) h shh
  let v2 : Fin n → Fin n → Option F := fun l j =>
    if j ∈ A.corrupt ∧ l ∉ A.corrupt ∧
        (∀ m, m ≠ l → (bc m).proof.response • S.g =
          (bc m).proof.commitment + vch m • (bc m).commitment 0) then
      some (sh l j)
    else none
  A.final v1 v2

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- **Evaluation lemma.** Against a table `O`, the game with `h`'s simulated messages taken from
a view `v` is the adversary's final output on Phase 1's assembled view. -/
theorem eval_gameCompWith {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    {P : Sim.Points d F} (emb : CoalitionEmbedding S A.corrupt P) (h : Fin n)
    (O : Oracle n F G Ctx) (v : Sim.View d F G) (coins : Coins n d F) :
    evalWithAnswerFn (QueryImpl.ofFn O)
        (gameCompWith S A coins h ⟨v.1, ⟨v.2.2.1, v.2.2.2.2⟩⟩ (padShares emb v.2.1)) =
      finalEval A (assemble S A.eval emb h (O, v) coins) := by
  simp only [gameCompWith, evalWithAnswerFn_bind, eval_queryAll]
  rfl

/-- **The efficient `SimKeyGen` in the lazy ROM.** From `ω` only: sample `x̄, c, z` and the other
honest participants' coins, set `R = z • g - c • ω`, program the empty cache at `(h, Φ, ω, R)` to
`c`, and run the game with `h`'s simulated commitment `simCommit ω x̄`, proof `(R, z)` and shares
`x̄`, all other answers sampled lazily. -/
noncomputable def simROGame {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    {P : Sim.Points d F} (emb : CoalitionEmbedding S A.corrupt P) (h : Fin n) (ω : G) :
    ProbComp β := do
  let q ← $ᵗ ((Fin d → F) × F × F)
  let coins ← $ᵗ (Coins n d F)
  let R := q.2.2 • S.g - q.2.1 • ω
  (simulateQ randomOracle
      (gameCompWith S A coins h ⟨Sim.simCommit S.g P ω q.1, ⟨R, q.2.2⟩⟩ (padShares emb q.1))).run'
    ((∅ : (ROSpec n F G Ctx).QueryCache).cacheQuery (h, S.ctx, ω, R) q.2.1)

/-- The lazily programmed simulator has the distribution of the adversary's output on Phase 1's
whole-table simulator `simGame`. -/
theorem simROGame_evalDistEq {β : Type} (S : Setup n F G Ctx) (A : ROAdversary n d F G Ctx β)
    {P : Sim.Points d F} (emb : CoalitionEmbedding S A.corrupt P) (h : Fin n) (ω : G) :
    simROGame S A emb h ω =ᵈ finalEval A <$> simGame S A.eval emb h ω := by
  let : MeasurableSpace β := ⊤
  -- the answer of the simulated game against a table, as a function of all the coins
  let body : Oracle n F G Ctx → (Fin d → F) × F × F → Coins n d F → β := fun O q coins =>
    finalEval A (assemble S A.eval emb h
      (Function.update O (h, S.ctx, ω, q.2.2 • S.g - q.2.1 • ω) q.2.1,
        (Sim.simCommit S.g P ω q.1, q.1, q.2.2 • S.g - q.2.1 • ω, q.2.1, q.2.2)) coins)
  have hlazy : ∀ (q : (Fin d → F) × F × F) (coins : Coins n d F),
      (simulateQ randomOracle
          (gameCompWith S A coins h
            ⟨Sim.simCommit S.g P ω q.1, ⟨q.2.2 • S.g - q.2.1 • ω, q.2.2⟩⟩
            (padShares emb q.1))).run'
          ((∅ : (ROSpec n F G Ctx).QueryCache).cacheQuery
            (h, S.ctx, ω, q.2.2 • S.g - q.2.1 • ω) q.2.1) =ᵈ
        (do let O ← $ᵗ (Oracle n F G Ctx); pure (body O q coins)) := fun q coins => by
    refine EvalDistEq.of_evalDist_eq ?_
    rw [evalDist_simulateQ_randomOracle_run'_eq_tableExtending]
    congr 1
    refine bind_congr fun O => ?_
    congr 1
    have htab : tableExtending ((∅ : (ROSpec n F G Ctx).QueryCache).cacheQuery
        (h, S.ctx, ω, q.2.2 • S.g - q.2.1 • ω) q.2.1) O =
        Function.update O (h, S.ctx, ω, q.2.2 • S.g - q.2.1 • ω) q.2.1 := by
      funext t
      by_cases ht : t = (h, S.ctx, ω, q.2.2 • S.g - q.2.1 • ω)
      · subst ht; simp [tableExtending]
      · simp [tableExtending, ht]
    rw [htab]
    exact eval_gameCompWith S A emb h _ (Sim.simCommit S.g P ω q.1, q.1,
      q.2.2 • S.g - q.2.1 • ω, q.2.1, q.2.2) coins
  have h1 : simROGame S A emb h ω =ᵈ
      (do let q ← $ᵗ ((Fin d → F) × F × F)
          let coins ← $ᵗ (Coins n d F)
          let O ← $ᵗ (Oracle n F G Ctx)
          pure (body O q coins)) :=
    EvalDistEq.bind_right _ fun q => EvalDistEq.bind_right _ fun coins => hlazy q coins
  have h2 : (do let q ← $ᵗ ((Fin d → F) × F × F)
                let coins ← $ᵗ (Coins n d F)
                let O ← $ᵗ (Oracle n F G Ctx)
                pure (body O q coins)) =ᵈ
      (do let q ← $ᵗ ((Fin d → F) × F × F)
          let O ← $ᵗ (Oracle n F G Ctx)
          let coins ← $ᵗ (Coins n d F)
          pure (body O q coins)) :=
    EvalDistEq.bind_right _ fun q => EvalDistEq.bind_bind_swap _ _ _
  have h3 : (do let q ← $ᵗ ((Fin d → F) × F × F)
                let O ← $ᵗ (Oracle n F G Ctx)
                let coins ← $ᵗ (Coins n d F)
                pure (body O q coins)) =ᵈ
      (do let O ← $ᵗ (Oracle n F G Ctx)
          let q ← $ᵗ ((Fin d → F) × F × F)
          let coins ← $ᵗ (Coins n d F)
          pure (body O q coins)) :=
    EvalDistEq.bind_bind_swap _ _ _
  have h4 : (do let O ← $ᵗ (Oracle n F G Ctx)
                let q ← $ᵗ ((Fin d → F) × F × F)
                let coins ← $ᵗ (Coins n d F)
                pure (body O q coins)) =ᵈ
      (($ᵗ (Oracle n F G Ctx × (Fin d → F) × F × F)) >>= fun r => do
          let coins ← $ᵗ (Coins n d F)
          pure (body r.1 r.2 coins)) := by
    have hpair := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (α := Oracle n F G Ctx) (β := (Fin d → F) × F × F) (f := Prod.mk)
      Function.bijective_id).symm
    have := EvalDistEq.bind_left hpair fun r : Oracle n F G Ctx × (Fin d → F) × F × F => do
      let coins ← $ᵗ (Coins n d F)
      pure (body r.1 r.2 coins)
    simpa only [bind_assoc, pure_bind] using this.symm
  have h5 : (($ᵗ (Oracle n F G Ctx × (Fin d → F) × F × F)) >>= fun r => do
          let coins ← $ᵗ (Coins n d F)
          pure (body r.1 r.2 coins)) = finalEval A <$> simGame S A.eval emb h ω := by
    simp only [simGame, simPart, map_bind, map_pure, bind_map_left, body]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5 ▸ EvalDistEq.refl _))))

omit [Fintype G] [Fintype Ctx] in
/-- **KeyGen secrecy with the efficient simulator (KG20 App. A.1, lazy ROM).** Let `A` be any
query-based, static, deterministic KeyGen adversary, and `emb` any embedding of its coalition
into `t - 1` simulator points (one exists when `|corrupt| < t ≤ |F|`,
`CoalitionEmbedding.exists_of_card_le`). For every participant `h` and secret `x`, the
adversary's output in the real lazy-ROM KeyGen equals in distribution its output against the
efficient simulator `simROGame`, which uses only `ω = x • g` and programs the lazy random oracle
at the single point `(h, Φ, ω, R)`. -/
theorem keyGen_secrecy_ROM_lazy [Finite Ctx] [Finite G] {β : Type} (S : Setup n F G Ctx)
    (A : ROAdversary n d F G Ctx β)
    {P : Sim.Points d F} (emb : CoalitionEmbedding S A.corrupt P) (h : Fin n) (x : F) :
    realROGame S A h x =ᵈ simROGame S A emb h (x • S.g) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Ctx
  exact (realROGame_evalDistEq_eager S A h x).trans
      ((EvalDistEq.map_congr _ (realGame_evalDistEq_simGame S A.eval (fun _ => rfl) emb h x)).trans
        (simROGame_evalDistEq S A emb h (x • S.g)).symm)

end Frost.ROM
