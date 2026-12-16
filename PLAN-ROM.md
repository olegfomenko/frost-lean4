# FROST in Lean 4 — Phase 3 plan: the query-based random-oracle model

Status (2026-12-14): **all of R1–R6 done**; Theorem 1 is proved as a corrected variant with a
CDH term (`Frost.ROM.Interactive.theorem1`, `theorem1_dlogFree`). The README is the current
description of what is proved. The sections below are the working notes written while the phase
was in progress, kept for the design rationale; where they say "in progress", "open" or "next",
read them as history (the DL reduction, the statistics and the CDH reduction they plan are all
done).
Builds on Phase 1 (`PLAN.md`) and Phase 2 (`PLAN-Signing.md`).

## Why

KG20 Theorem 1 and the KeyGen extractor (App. A.1) are proved by **forking**: rewinding the
adversary at one of its random-oracle queries. Forking needs the adversary to *query* a lazily
sampled oracle.

Phase 1's executions instead hand the adversary the whole oracle as a function (`Secrecy`). That
model is information-theoretic: it has no queries and no efficiency, and it cannot express
forking. The PoK modules (`Frost/PoK/VCVio.lean`, `Frost/PoK/Adaptive.lean`) already use VCVio's
query-based model, but only for a standalone prover. Phase 3 rebuilds the KeyGen execution, and
later signing, as VCVio `OracleComp` games, so the two models compose.

## Bridge

VCVio proves that running a computation against the lazily sampled random oracle
(`randomOracle`, from the empty cache) has the same output distribution as sampling a full
table uniformly and evaluating against it
(`evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable`). Statements about the
adversary's output therefore transfer from Phase 1 to query-based adversaries. Statements joint
with honest coins or honest outputs need an extended game.

## Milestones

| | Deliverable | Status |
|---|---|---|
| R1 | Query-based KeyGen **adversary-view** game: `ROAdversary` (static, rushing, deterministic, with oracle access); honest parties' and verifiers' hash calls made as oracle queries; `gameComp`. It does not run corrupted Round-2 shares or honest outputs | **done** |
| R2 | **Evaluation lemma** `eval_gameComp`: evaluating `gameComp` against a fixed table `O` is the whole-function `Execution` with `hashOf O`. **ROM secrecy** `keyGen_secrecy_ROM`: for every query-based adversary with `|corrupt| < t`, its output in the real lazy-ROM KeyGen equals its output against the paper's simulator. The simulator is still the whole-table `keyGenSimulator` (inefficient), so this is a corollary of `keyGen_secrecy`; no query-level simulator or bad event is proved | **done** |
| R3 | (Second half done: `keyGen_secrecy_ROM_lazy`, the honest participant simulated by lazy programming; exact, since no adversary stage precedes KeyGen.) Extraction inside KeyGen for one corrupted participant: `keyGenProver` (KeyGen Round 1 as a Fiat–Shamir prover for participant `c`'s proof, with the oracle domain re-bracketed by `toFS` and the honest coins sampled by uniform queries) and `keyGen_extraction` (`adaptiveExtract_success_of_acceptance` applied to it), with `eval_round1Comp` and `round1Ok_iff_adaptiveSigma` tying it to `Execution`. **Open half:** the same with the honest participant simulated (programmed oracle) and its bad event. `gameComp` queries every honest challenge before the adversary's first stage, so the "queried first" bad event cannot arise in it; a faithful analysis needs a variant with an adversary pre-stage | **done** |
| K | **Key-only unforgeability, end to end** (`Frost/ROM/KeyOnly.lean`), a special case of Theorem 1 (the adversary class restricted; the KeyGen proofs play no role): no corruptions, no signing queries, every participant runs KeyGen Round 1 honestly, one random oracle for KeyGen proofs and signature challenges. `keyOnly_eq_schnorr`: the key-only advantage **equals** the EUF-CMA advantage of the named `reduction` against Schnorr (one signing query, which yields the honest participant's KeyGen proof). `reduction_queryBound` and `keyOnly_dlog`: down to discrete log through VCVio's `Schnorr.signature_euf_cma` (generalized forking) for the named solver `dlogSolver`. Stated for each `h`, which fixes the sampling order; no running time claimed | **done** |
| R4 | Joint extraction of `t - 1` proofs from one execution, by rewinding with retries (not nested forking): KeyGen secrets done (`kgExtract_correct`, `kgExtract_fail_le`); preprocessing VRF keys (`PrepExtract*.lean`, with `H₃` binding) | **done** |
| R5 | Signing oracle in the query game (FROST-Interactive, KG20 Figs. 4–5), the signing simulator with `H₂` programming: `realGame_le_sim`. The collision term is explicit and bounded by CDH (`bad_le_cdh`; KG20 gap) | **done** |
| R6 | KG20 Theorem 1 (EUF-CMA of FROST-Interactive from DL): forger → generalized forking at the `H₂` query → `dlog Y` → `ExtractDLog`: `theorem1` (`Theorem1Final.lean`), with an extra CDH term | **done** |

Each milestone ends with a green build, axiom-audit entries, and README/PaperMap updates.

## Fixed decisions

- Same trust assumptions as KG20.
- The adversary is a deterministic oracle algorithm; randomness is given to it as an input
  tape when needed.
- `n = t` (one honest party) is allowed wherever the paper's proof assumes it. Every place this
  is used is recorded.

## Theorem 1 design (R3b, R5, R4, R6) — working notes, 2026-12-11

Source: KG20 App. A (Theorem A.2, Algorithm 4, Figs. 4–5). Read from the paper's text.

**Finding (proof gap in KG20).** In Algorithm 4 the simulator programs `H₂(R, Y, m) := c̄ⱼ` at
signing round 1. KG20 says this always succeeds "because A can always compute R before F can".
That is not true information-theoretically, and not provable from DL alone: after querying
`h = H_ρ(m, B)` the forger knows every term of `R = ∑ₗ (Dₗ + ρₗ Eₗ)` except `ρₜ Eₜ`, and
`ρₜ Eₜ = (aₜ + bₜ h) eₜ • g` is a CDH value of the public `Aₜ, Bₜ, Eₜ`. So the programming
collision splits into an information-theoretic part (the forger queried `H₂(R, Y, m)` before
`h` was sampled: at most `q_ρ q₂ / |F|`) and a CDH part (it queried it after `h` was sampled and
before round 1). The formal statement keeps the collision probability as an explicit term, and
bounds it separately.

**Model** (choices recorded; all are KG20's own simplifications unless marked):
- `n = t = d + 1`; honest participant `h`; the other `d` are corrupted (KG20: "without loss of
  generality F controls t − 1 participants", "for simplicity we let n = t"). The signing set is
  everyone.
- FROST-Interactive, Figs. 4–5, batch size `π`; `ρᵢ = aᵢⱼ + bᵢⱼ · H_ρ(m, B)`.
- One random oracle on a tagged domain for `H` (KeyGen PoK), `H_ρ`, `H₂`, `H₃` on nonce
  commitments, `H₃` on round-1 values, `H₄`. (The paper's `H₃` is used on two input shapes;
  they are tagged apart.)
- Adversary: deterministic and stage-structured, with explicit state: `kg1`, `kg2` (KeyGen
  rounds, rushing), `next` (chooses preprocess / sign round 1 / sign round 2 / forge), `prep1`,
  `prep2` (preprocessing rounds, rushing; serial as KG20 requires). Stages make random-oracle
  queries. At most `q` main steps. Signing round 1 uses the next available commitments of every
  participant (any other `B` makes the honest participant abort, which changes nothing).
- Game = `simulateQ (roImpl + honestImpl) F.toComp`; `toComp` passes every game interaction as a
  query to a game oracle, so hybrids are handler changes (VCVio `IntertwinesOn`,
  `AgreeUntilBad`).

**Proof chain.**
1. R3b: the honest KeyGen participant simulated with a *lazily programmed* challenge (efficient
   `SimKeyGen`): exact, since the point is fresh (nothing is queried before KeyGen).
2. R5: real signing → analysis simulator (`D = z̄g − c̄Yₜ`, `H₂(R, Y, m) := c̄/λ` at round 1,
   `z = z̄ + eρ`) by one intertwining (`fill` samples `c̄` for unused tuples and the early `H₂`
   values), then the efficient simulator agrees until the programming collision `bad`. The
   simulator computes corrupted `ρₗ` from the corrupted VRF keys, which at this stage are their
   discrete logarithms (`IsGenerator.dlog`).
3. R4: replace those discrete logarithms by extraction: a retry-fork lemma (rewind a stage at the
   fork query up to `N` times; failure `≤ (q+1)/(N+1) + N/|F|`) applied to KeyGen round 1 (each
   corrupted PoK) and to preprocessing (the `H₃(K₁, …, Kₙ)` query).
4. R6: the efficient simulator's forgery under `Y` is a Schnorr forgery under `X = φₕ₀` on
   message `(Y, m)` after subtracting `c · ∑ aₗ₀` (as in K); VCVio's `Schnorr.signature_euf_cma`
   gives DL. The collision term is bounded separately (information-theoretic part + CDH).

**Progress (2026-12-11).**
- R3b done: `Frost/ROM/SimKeyGen.lean` (`keyGen_secrecy_ROM_lazy`, exact).
- R5 game + hybrids defined: `Frost/ROM/Interactive.lean` (protocol, honest programs, `realGame`),
  `Frost/ROM/SignSim.lean` (ghost/early/cbar/sim handlers).
- Hops proved: (a) `real_eq_ghost`, (b) `ghost_early_evalDist` (`Frost/ROM/SignHops.lean`),
  (c) `early_cbar_evalDist` (`Frost/ROM/SignHopsC.lean`), using `Frost/ROM/Commute.lean`.
- Next: hop (d) `cbarImpl` ≤ `simImpl` until `bad` (DominatedUntilBad via the map
  `d := z̄ - c̄ sₕ`, `z̄ := 0`; invariant: `Yₕ = sₕ • g`, programmed points hold `c̄/λ`), then the
  R5 theorem `realGame ≤ sim win + sim bad`.
- R5 done (2026-12-11): `realGame_le_sim` (`Frost/ROM/SignHopsD.lean`): Pr[real win] ≤
  Pr[sim win ∨ collision], sim = `simImpl` (no secret share in signing; real KeyGen; corrupted VRF
  keys as discrete logarithms).
- Remaining plan:
  1. R4 core: retry-fork lemma (rerun a stage from the first query of a target point, up to N
     times; Pr[main accepted ∧ all reruns fail] ≤ (Q+1)/(N+1)), via VCVio seeds.
  2. KeyGen simulation inside the EUF-CMA game (SimKeyGen with ω, programming the honest PoK).
  3. The reduction as a custom interpreter of the stage-structured forger: KeyGen extraction
     (rerun `kg1`, fork at each corrupted proof point), preprocessing extraction (rerun the block,
     fork at `H₃(K₁,…,Kₙ)`), H₂ forwarded to the Schnorr oracle except programmed points.
  4. Relate the reduction to `simImpl` up to extraction failure; bound the failure.
  5. Schnorr conversion and `Schnorr.signature_euf_cma` → DL. Bound the collision term
     (information-theoretic part + CDH part) or keep it explicit.
- R4 progress: `RetryFork.lean` (retry bounds), `SeedRO.lean` (`seedRO`, `prEvent_seedRetry_le`:
  the reduction's rerun procedure fails with probability ≤ 1/(N+1) per fork position),
  `Blocks.lean` (block form of the run, `simulateQ_toCompB`). Next: express KeyGen round 1 and
  a preprocessing batch, after the honest first step, as pure random-oracle computations; define the
  extraction game on the block form; compare with `simImpl` until extraction failure.
- R4: `Extract.lean`: generic rewinding extractor `extractOne` with failure bound
  `prEvent_extractOne_fail_le` (≤ Q(1/(N+1) + N/|F|)) and `tgt_eq_of_pos` (a good rerun proves
  the same target). Next: apply to KeyGen round 1 (target `H(ℓ, Φ, φₗ₀, Rₗ)`, special soundness) and
  to preprocessing (target `H₃(K₁,…,Kₙ)`; also needs an `H₃` collision bound).
- R4: `KGExtract.lean` done: `kgExtract_correct` (extracted secrets are the discrete logs of the
  corrupted `φₗ₀`), `kgExtract_fail_le` (≤ d Q (1/(N+1) + N/|F|)). Remaining in R4: preprocessing
  extraction (needs an `H₃` collision bound), the extraction game and its comparison with `simImpl`.

## Completion plan (2026-12-12): Theorem 1 with DL + CDH

User request: finish everything, assuming CDH where needed. Chain (each step a theorem):

1. `realGame_le_sim` (done): Pr[real win] ≤ Pr[sim win] + Pr[sim bad₂] (bad₂ = programming
   collision of `H₂`).
2. Seeded RO with programming (`SeedRO`, `Extract`, `KGExtract` generalized to the spec
   `(D →ₒ F) + (D × F →ₒ Unit)`; a `prog x v` query fills `x` if it is uncached).
3. Blocks v2: the KeyGen block also contains the honest round-1 verification (`kg2`); the prep
   block contains prep1–prep3. Factoring: in `simImpl`, a block = honest sampling, a lazy run of a
   pure random-oracle computation (`kgComp`, `prepComp`), a deterministic honest update.
4. Block-local PoK programming: the honest batch PoK is simulated (`Kₕ` uniform, `μ` uniform,
   `H₃(batch(μ g - c A)) := Kₕ` programmed at prep2). Real block ≈ programmed block until the
   batch point is cached before prep2 (≤ (|cache| + Q)/|F|). Game-level hybrid with a per-block
   slack and a cache-size invariant.
5. Extraction game `G_ext` (blocks: seeded main run + rewinding; KeyGen: fork at each corrupted
   KeyGen proof point; prep: fork at each `H₄(ℓ, Φ)`), main thread ≡ the programmed sim game.
   `bad_ext` = extraction failure ∨ an `H₃`-collision (three/phi tags) in the cache; bounded by
   VCVio's hazard lemma (`prEvent_simulateQ_run_le_sum_of_isQueryBoundP`). Binding: a good rerun
   uses the same batch unless a post-fork fresh answer hits one of the `d + 2` committed values.
6. `G_ext'`: the simulator uses the extracted `aₗ, bₗ` (not `dlog`): agrees with `G_ext` until
   `bad_ext`.
7. DL: KeyGen of the honest participant simulated from `ω` and the corrupted shares
   (interpolation in the exponent), its proof from one Schnorr signing query (as in `KeyOnly`);
   `H₂` (and the honest KeyGen point) forwarded to the Schnorr oracle in the main thread only;
   the forgery converted with the extracted `∑ aₗ₀`; `Schnorr.signature_euf_cma` gives DL.
8. CDH: Pr[bad₂] ≤ ∑ⱼ Pr[first bad₂ at session j]; the reduction `B_j` embeds `(U, V)` as the honest
   `(A, E)` of slot `j` (possible because the PoK is programmed and `a, e` are otherwise unused
   before session `j`'s round 1), stops at session `j`'s round 1, and outputs
   `R' - R_known` for a uniformly chosen logged `H₂` point `R'`: Pr ≥ Pr[first bad at j] / L.
9. Assembly: Pr[real win] ≤ DL-bound⁻¹ + q L Adv_CDH + statistical terms.
- Progress (completion plan): step 2 done (`SeedRO.lean` with programming queries `PSpec`,
  `seedRO`, `lazyP`; `Extract.lean`/`KGExtract.lean` ported; `kgComp` = forger round 1 + the
  honest verification `kgVerify`; validity reads the whole observation). Step 3: `Blocks.lean`
  v2 (KeyGen block includes `kg2`), `PrepBlock.lean` (`prepCompR`, `prepCompP`,
  `simImpl_prepSeg_run`: the simulator's batch = sampling + lazy run of `prepCompR` + update).
  Step 4 (per batch): `Fill.lean` (`lazyP_fill_le`), `PoKSim.lean` (`prepCompP_le_R`: the
  programmed batch on successful programming is dominated by the real batch).
  Next: game `simPImpl` on the block form (state `XState × Aux`), domination
  `blockImpl simImpl ≤ simPImpl` until `badP`, and the bound on `badP` (cache-size invariant).
- `SimP.lean`: `simPImpl` (block form, honest batch proofs programmed), `sim_le_simP`
  (Pr_sim[E] ≤ Pr_simP[E ∨ badP]).
- **Finding (copying forger).** A (computationally unbounded) forger can copy the honest batch
  as a corrupted participant's batch, adjusting the responses with the honest key. If the
  honest challenge `H₄(h, Φ)` is answered after the fork point, the rerun's honest batch point
  differs and the standard special-soundness formula is wrong. Fix: the extractor checks each
  candidate `a • g = A` and falls back to the copy-adjusted formula
  `(μ - μ') / ((c - c') - (cₕ - cₕ'))`; recorded keys are correct by construction, and only the
  failure probability is bounded (no collision among three/phi/four points in the main cache,
  no post-fork fresh answer hitting `{Φ, cₕ, K₁..Kₙ}`, earlier fresh answers, or
  `u'₀ - c + cₕ`).
- Prep extraction done: `PrepExtract.lean` (checked extractor, `prepSecrets_spec`),
  `PrepBinding.lean` (`prepKeys_isSome`: binding under ¬CollTP, ¬BadRerun, fresh),
  `PrepExtractFail.lean` (`rerun_hit_le`, `prepExtract_fail_le` ≤ d (Q(1/(N+1)+N/|F|) +
  N Q (d+4)/|F|)). `SeedFacts.lean` (provenance, log length). `Extract.lean` gained
  `extractOne_run`, `prEvent_extractOne_some_le`.
  Next: KeyGen block factoring (`simImpl` on `kgSeg` = honest kg1 + lazy `kgComp` + kg2 update),
  then the extraction game `G_ext` on `simPImpl`'s state, its projection equality, the hazard
  bound for `badP ∨ CollTP ∨ fail` (cache-size invariant via `QueryCache.enncard`).
- Step 5/6 done: `KGBlock.lean` (`simImpl_kgSeg_run`), `GExt.lean` (`extImpl`, `ext_run_proj`:
  the extraction game projects exactly onto `simPImpl`; standalone honest steps mark `fail`),
  `SlotFacts.lean`, `GExt2.lean` (`extImplK`: round 1 from extracted keys; `ext_le_extK`:
  Pr_ext[E] ≤ Pr_extK[E] + Pr_ext[fail]).
  Next: bound Pr_ext[fail] (+ badP + CollTP) by a hazard argument (cache size via
  `QueryCache.enncard`, forger query bounds); then the DL reduction from `extImplK`.
- `Extract0.lean`: `kgExtract_eq0`, `prepExtract_eq0` (original run against an empty seed,
  rewinding seeded by `logVals`), via `extractOne_logVals` (Extract.lean).
- **DL reduction design (in progress).** `B` is a Schnorr EUF-CMA adversary with **no signing
  queries** (VCVio `signature_euf_cma` with `qS = 0`, loss term 0). Message type: `HDom`; the
  RO point `x` of the game is sent as the Schnorr point `emb x` (`two R Y m ↦ (two 0 Y m, R)`,
  others `↦ (x, 0)`; injective). B runs `mainB`, a computation over `unifSpec + HSpec` that keeps a
  **mirror** of every random-oracle answer it has seen; on a miss it queries the external oracle.
  Blocks: original run = `seedRO`-style run with empty seed whose fresh answers come from the
  external oracle; rewinding uses the mirror (`c₀`) and `logVals`, own randomness. Honest KeyGen
  from `ω` (DL challenge `pk`): uniform shares `y_l`, commitments by interpolation in the
  exponent, PoK by programming `(h, Φ, pk, R) := c` (first step, cache empty). Forgery converted
  with the extracted `∑ aₗ₀`. Proof chain: `extImplK` ≡ empty-seed form; `simulateQ lazyRO mainB`
  ≈ empty-seed `extImplK` (projection forgetting `coeffs/share`, external cache ⊆ mirror);
  Schnorr RO via `emb` = lazy RO on `HDom`.
- `DLGame.lean` (`extImplK0`, `extK_eq_extK0`), `DLKeyGen.lean` (`extImplW`: honest KeyGen
  from `ω` via Phase 1's `simView`; `extK0_eq_W`: same runs after forgetting the honest
  polynomial/share; first step from the empty cache, the rest never reads the polynomial).
  Next: the Schnorr adversary `B` (mirror of `extImplW` with the main thread's RO misses sent to
  the Schnorr oracle via `emb`), its coupling with `extImplW`, the forgery conversion, its query
  bound, and `signature_euf_cma` with `qS = 0`.
- **DL reduction done (modulo the reduction's hash-query budget).** `Mirror.lean` (mirrored
  oracles; `MInv` = "every external answer has a mirror entry", weak form so programming may
  overwrite), `Couple.lean` (coupling calculus: `Couple mB mA pre post`, rules `pure'/bind/lift/
  map/mono/and_support/mem_support`, `Couple.run` for whole runs, `Couple.mirror`, `Couple.seed`
  with the reverse invariant `RevInv` (mirror entries outside `P` are external answers),
  `Couple.prEvent_le` to move event bounds), `DLRed.lean` (mirrored simulator `simImplB`,
  mirrored blocks `extKGB`/`extPrep0B`, the reduction's game `extImplWB pk`, the `pk`-game
  `extImplWP pk`, `extImplWB_couple`: every step coupled under `JE` = `JInv embS (SignedOK
  signed)`; `progWith_frame`: honest programs only grow `signed` and keep `KInv`/`bcast`),
  `DLForge.lean` (`toCompF`: the run up to the forgery request, `toCompB_eq_F`),
  `SchnorrAdapter.lean` (`advX`: Schnorr adversary with no signing query, `expX`,
  `advantage_advX`, `advX_queryBound`, `advX_dlog`), `DLFinal.lean` (`InvF`: KeyGen relation,
  `runF_invF`; `convB`/`bodyB`; `conv_le`, `WP_le_B`, `W_eq_WP`, `W_le_B`, **`W_dlog`**:
  Pr_W[win ∧ ¬fail] = ε ⇒ ε(ε/(qH+1) − 1/|F|) ≤ Pr[DL solver]). Remaining hypothesis of
  `W_dlog`: `∀ pk, (bodyB pk).IsQueryBoundP isRight qH` — to be derived from forger stage
  query bounds (generic weighted simulateQ bound + per-handler bounds).
  Next: query budget; hazard bounds for fail/badP; CDH for bad₂; assembly.
- Query budget done (`QueryCount.lean`, `DLQuery.lean`: `Forger.Bounded qA`, `W_dlog_bounded`).
  Chain done (`Chain.lean`, `real_le_chain`: Pr[real] ≤ Pr_W[win ∧ ¬fail] + Pr_W[bad₂ ∧ ¬fail]
  + Pr_simP[badP] + 2 Pr_ext[fail]). Statistics: `Hazard2.lean` (size-indexed hazard with free
  queries), `CacheStats.lean` (csize, CollP, lazy collision/hit bounds), `UnifFacts.lean`,
  `PrepStats.lean` (`extPrep_bad_le`: one batch creates fail ∨ badP ∨ CollTP with prob ≤
  `prepBadW`; needs `0 < π`, `2qA+2d+4 ≤ Q`). Next: KG block bound, whole-run hazard
  (`Pr_ext[fail ∨ badP ∨ CollTP]`), CDH reduction for bad₂, final assembly.
- Statistics done: `KGStats.lean` (`extKG_bad_le`), `ExtStats.lean` (`ext_step_bad`,
  `ext_bad_le`: Pr_ext[fail ∨ badP ∨ CollTP] ≤ `statW`). `Theorem1.lean`: `real_le`,
  **`theorem1_dl`** (DL form; the remaining unreduced term is Pr_W[bad₂], the programming collision
  in the ω-game).
- **CDH design (next).** bad₂ ⇔ ∃ k, ghost.ses[k].prog = false (session k collided); union over
  k < q. For each k, reduction `B_k(U, V)` runs the ω-game with the honest tuple that becomes slot
  k (every ready batch with |slots| ≤ k < |slots| + π, tuple j = k − |slots|) re-randomised as
  A = U + a'•g, E = V + e'•g (fresh a', e'; secrets a, e unknown/dummy), stops at session k's
  sign1 (output dummy, freeze), and records candidates R' (cached two-points and ghost points)
  turned into CDH guesses `R' − Σ_{i≠h}(D_i + ρ_i E_i) − D_h − e'•U − (a' + b hρ)•E_h`
  (ρ_i = rhoK with recorded keys). Proof: (a) W ≡ E_{u,v} W'(u,v) (reparametrised sampling);
  (b) generic "agree until stop, event frozen" lemma with projections erasing slot-k secrets
  (W' and G_k agree before stop; outputs only matter before stop); (c) correct candidate among
  ≤ Lcap ⇒ random pick wins w.p. ≥ 1/Lcap (needs cache-size bound in W).
- CDH in progress: `StopCouple.lean` (`prEvent_eq_until_stop`: games related by a state map agree
  until a stop flag, then the event is frozen), `CDHGame.lean` (shift `subK/subX/subE` of slot k's
  `(a, e)` by `(u, v)`; commutation: `progStep_comm`, `comm_kg3/final/sign2`, `sign1K_comm`,
  `kgSeg_comm`, `prepSeg_comm`, `extKGW_comm`; embedding `embIdx/embedR/embedAt/simPubU`,
  `subE_prepFinish`). Plan: games A(u,v) (ω-game with slot k's secrets = shift + offsets, records
  guesses at session k's round 1 from the post-H_ρ cache) and B(U,V) (fake secrets), map
  p = (subE, id), stop = rec.isSome, Ev = uv•g ∈ rec; invariants for A: no session on slot k
  before recording, |ses| = next, honest pub matches secrets.
- CDH progress: `CDHGame.lean` now has games `implA u v k` / `implB U V k`, `W_comm` (every
  safe ω-game step commutes with the shift), `extPrepF_comm`, `sign1K_post`, frames
  (`HF/XF`, `simImpl_XF`, `seg_XF`); `CDHFrame.lean`: `KW`, `W_csize`, `StepF`, `W_stepF`,
  `W_XF`, `extPrepF_frame` (HP = honest E matches secret e). Remaining: `CDHMain.lean` —
  per-step conditions of `prEvent_eq_until_stop` for (implA, implB, p = (subE, id),
  stop = rec.isSome, Ev = uv•g ∈ rec), A projects to W (`simulateQ_proj_evalDistEq`, prep by
  `extPrepF_bij`, entering by `sign1K_post`), invariant of A (|ses| = next, no session on slot k
  before recording, HP, col_k → uv•g ∈ rec, csize ≤ steps·KW), bookkeeping of B (|rec| ≤ Lcap),
  CDH adversary (random index), bad₂ ≤ Σ_k col_k, final theorem.
- **DONE (2026-12-12): KG20 Theorem 1 for FROST-Interactive** (`Theorem1Final.lean`,
  `theorem1`), under DL and CDH, in the Phase 3 model. CDH: `StopCouple.lean`, `CDHGame.lean`,
  `CDHFrame.lean`, `CDHMain.lean` (`bad_le_cdh`). Axiom audit extended (50 more results). Not
  proved: plain FROST (§6), running time, models beyond Phase 3.
- **DONE (2026-12-12): plain FROST (FROST1) under OMDL** (`Frost/Plain/`, `plainFrost_omdl`):
  trusted dealer, `t = n`, one honest participant, finite message space; local forking lemma,
  birthday and cross-run collision bounds, lazy = eager, OMDL experiment with caching, lazy
  reduction `redBL`. Not done: PedPoP key generation for plain FROST, `t < n`, BCKMTZ's stronger
  unforgeability notions.
- **DONE (2026-12-12): plain FROST with PedPoP key generation under OMDL**
  (`Frost/Plain/PedPoP/`, `plainFrostPedPoP_omdl`). The trusted-dealer game gained forger tapes
  and a key/share offset request (`setOff`); `toB` simulates PedPoP (interpolated commitment,
  programmed honest proof, seeded KeyGen oracle), extracts the corrupted secrets by rewinding
  (Phase 3's `Extract.lean`), sets the offsets and forwards signing. Loss
  `d Q (1/(N+1) + N/|F|)`; the reduction's hash budget is `q₁ (1 + d N) + q₂ + q_M`.
- **DONE (2026-12-13): plain FROST for any threshold `t ≤ n`** (`Frost/Plain/`,
  `Frost/Plain/PedPoP/`): `t − 1` static corruptions (`e : Fin d ↪ Fin n`), several honest signers
  with their own nonces, signing sets per request (`CL n G`), a strong win condition (no honest
  answer on the same message and group commitment). The OMDL reduction uses the first challenge as
  the group key and Lagrange interpolation in the exponent for the honest shares (`2nK + 1`
  challenges). PedPoP: one honest participant holds the dealer's polynomial, the reduction plays
  the others, every honest proof is programmed (`program_evalDistEq`).
- **DONE (2026-12-13): BCKMTZ22 hierarchy, query complexity, FROST-Interactive for any threshold**.
  `Frost/Plain/Hierarchy.lean`: TS-SUF-k triviality predicates, TS-SUF-2 = `Win` with `t − 1`
  corruptions (`plainFrost_tsSuf2`). `Frost/Plain/Cost.lean`: the plain reduction's query
  complexity (`core_bound`). `Frost/Inter/`: FROST-Interactive (Figs. 4–5) under OMDL for any
  `t ≤ n`, trusted dealer (`frostInter_omdl`) and PedPoP (`frostInterPedPoP_omdl`), for the
  variant whose `H_ρ` hashes the whole tuples. Not done: Fig. 5's exact `H_ρ` for `t < n`,
  TS-SUF-3, adaptive corruption, concurrent KeyGen sessions, running time.
