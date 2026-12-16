# How the main theorems are proved

For each main result this page gives the proof as a short chain of steps, names the lemma that
carries each step, and says which file it is in. It is a reading guide, not a proof: the proofs
are the Lean files. Statements are in [Theorems.md](Theorems.md); notation and the recurring
techniques (lazy = eager, deterministic runs, the local fork, identical-until-bad, seeded
rewinding) are explained in [ReadingLean.md](ReadingLean.md), section 5.

Contents: [Phase 4, plain FROST](#phase-4-plain-frost-under-omdl) ·
[PedPoP](#pedpop-key-generation-phases-46) · [TS-SUF-3u](#ts-suf-3u) ·
[Phase 5](#phase-5-the-frost-interactive-variant) ·
[Phase 6](#phase-6-frost-interactive-exactly-as-in-figs-45) ·
[Phase 3, Theorem 1](#phase-3-kg20-theorem-1) · [fewer corruptions](#fewer-corruptions) ·
[Phase 1](#phase-1-key-generation) · [Phase 2](#phase-2-signing)

## Phase 4: plain FROST under OMDL

Theorem `plainFrost_omdl` (`Frost/Plain/Theorem.lean`). The proof follows Bellare, Crites, Komlo,
Maller, Tessaro and Zhu (CRYPTO 2022), with the local forking lemma of Bellare, Dai and Li.

**The idea.** The reduction receives `2nK + 1` OMDL challenges. It uses the first, `X`, as the
group key and the others as the honest nonce commitments `(Dᵢⱼ, Eᵢⱼ)`. It knows no honest
secret, so it answers a signing request by asking its discrete-log oracle for the logarithm of
`Dᵢⱼ + ρ Eᵢⱼ + (λ c) • (share of i in the exponent)`, which is exactly the honest answer. It runs
the forger twice, the second time with a different answer at the forgery's `H₂` point. Two
forgeries with the same `R` and different challenges give `log X`. Each nonce pair was used at
most once per run: two uses with different `ρ` give two equations and both nonces; otherwise one
more oracle query finishes the pair. The count works out to at most `2nK` queries for `2nK + 1`
logarithms.

| Step | What is shown | Lemma | File |
|---|---|---|---|
| 1 | The game with a lazy oracle is the game with a random function `H` drawn first; a run is then a deterministic function of the secrets `s` and `H`, and the forger wins iff `Acc (oaS S e A s) tgtP (Win S) H` | `realGame_eq`, using `lazy_eq_eager` | `Theorem.lean`, `Eager.lean` |
| 2 | Deterministic semantics of a run and its invariants (every record is consistent with `H`, each nonce used once) | `implP`, `gameP`, `RecInv` | `Bridge.lean` |
| 3 | The run logs at most `q` hash points and the forgery's `H₂` point is one of them | `oaGame_log_le`, `oaGame_tgt_logged` | `Theorem.lean` |
| 4 | **Local fork**: both runs accept with the same target and different answers with probability ≥ ε (ε/q − 1/&#124;F&#124;) | `localFork` | `Eager.lean` |
| 5 | Two different points of the two runs get equal answers with probability ≤ (2q)²/&#124;F&#124; | `crossCollision` | `Eager.lean` |
| 6 | **Correctness**: on a successful fork without such a collision, the reduction's output is every logarithm and it asked at most `2nK` distinct points | `outB_good` | `Analysis.lean` |
| 7 | The reduction's own randomness (corrupted shares, challenges) is distributed as the game's secrets | `polyB_bijective`, `secrets_evalDistEq` | `Analysis.lean`, `Theorem.lean` |
| 8 | The actual adversary `redBL` (lazy oracle, real oracle queries) behaves as the analysis object `outB` | `redBL_sim` | `Lazy.lean` |
| 9 | Steps 6–8 give `Pr[fork ok, no collision] ≤ Pr[OMDL]`; a cache makes "distinct points" the query count | `omdl_ge`, `omdlExp_cached` | `Theorem.lean`, `OMDL.lean` |
| 10 | Assemble: ε(ε/q − 1/&#124;F&#124;) ≤ Pr[fork ok] ≤ Pr[OMDL] + (2q)²/&#124;F&#124; | `prEvent_split3`, `plainFrost_omdl` | `Theorem.lean` |

The key point of step 6 is why a nonce pair never costs a third query. A pair is used at most
once per run. If it was used in both runs with the same binding factor `ρ`, then (no collision)
the two requests had the same message and commitment list, hence the same `R`; the forgery's
point is not a signing record's point, so the challenge is also the same, and the two oracle
queries were at the same point.

`Reduction.lean` holds the reduction's ingredients (`shareF`, `shareG`, `ptB`, `solveP`,
`assemble`); `Cost.lean` proves its query complexity (`core_bound`); `Complete.lean` shows the
game is not vacuous; `Hierarchy.lean` relates the win condition to the TS-SUF notions.

## PedPoP key generation (Phases 4–6)

Theorems `plainFrostPedPoP_omdl`, `frostInterPedPoP_omdl`, `frostFig5PedPoP_omdl`
(`Frost/{Plain,Inter,Fig5}/PedPoP/`). The three developments are parallel; file names are the
same in each directory.

**The idea.** Build, from a PedPoP forger `A`, a *trusted-dealer* forger `toB … A` and apply the
trusted-dealer theorem to it. `toB` receives the dealer's key `Y` and the corrupted shares, and
must make `A` believe it is in a KeyGen whose result is a key it can relate to `Y`:

* one honest participant `h` "holds the dealer's polynomial": its commitment is interpolated in
  the exponent from `Y` and the corrupted shares, and its proof of knowledge is simulated by
  programming the oracle;
* the other honest participants are played honestly with secrets from `toB`'s tape;
* the corrupted participants' secrets `aₗ₀` are **extracted** from their proofs of knowledge by
  rerunning KeyGen round 1 up to `N` times with fresh oracle answers after the proof's challenge;
* the final key is `Y + Δ • g` and each honest share is the dealer's plus `δ i`, for offsets
  `toB` knows; it tells the dealer game through the request `setOff Δ δ`.

| Step | What is shown | Lemma | File |
|---|---|---|---|
| 1 | The game (`ppGame`) and the forger type (`PPForger`: two rushing KeyGen stages, then signing) | — | `Game.lean` |
| 2 | Hash answers from a seed list instead of an oracle (`seedDet`, `runSeed`); a uniform seed is a uniform oracle | `seed_eager`; the rewinding itself is `Frost/ROM/SeedRO.lean`, `Extract.lean` | `Plain/PedPoP/Seed.lean` |
| 3 | The reduction `toB` (its run is `bMain`) | — | `Red.lean` |
| 4 | Against fixed signing hashes, `toB`'s run is a seeded run of the PedPoP computation | `implP_bImplM`, `seed_ppImpl` | `Eval.lean` |
| 5 | A successful PedPoP run has valid proofs, so extraction has something to find | `kgVerify_valid`, `pp_valid`, `extFail_of_pp` | `Valid.lean` |
| 6 | Extraction fails with probability ≤ d Q (1/(N+1) + N/&#124;F&#124;) | `prEvent_extFail_le` | `Ext.lean` |
| 7 | **Crux**: with correct extraction, after `setOff` every dealer-game answer equals the PedPoP answer, so a PedPoP forgery is a forgery in the dealer game | `bWin_of_pp` | `Crux.lean` |
| 8 | Programming the honest proofs, simulating `h`'s, and seeding change nothing | `program_evalDistEq`, `innerK_eq` | `Hop.lean` |
| 9 | **Hop**: `Pr[ppGame] ≤ Pr[dealer game with toB] + extraction loss` | `ppGame_le` | `Hop.lean` |
| 10 | Query bounds of `toB`, then the trusted-dealer theorem | `bMain_hash_bound`, `bMain_sign_bound` | `Bound.lean`, `Theorem.lean` |

For the exact Fig. 5 protocol the honest participants flip coins during signing (batch secrets),
while step 4 needs the signing phase to be deterministic. `Fig5/PedPoP/List.lean`,
`ListGame.lean` and `DealerList.lean` first replace those coins by a list drawn up front
(`coins_eq_list`).

## TS-SUF-3u

Theorems `plainFrost_tsSuf3u` and `plainFrost_tsSuf3u_fewer` (`Frost/Plain/Suf3/`).

A TS-SUF-3u forgery is split into cases (`win3u_split` in `Defs.lean`, `split4` in `Fewer.lean`):

* **Case A**: the honest answers on the forged message and commitment come from distinct
  signers, too few to reach the threshold together with the corrupted ones (`WinA`). Reduction
  `redBLA` (`RedA.lean`, `GoodA.lean`, `LazyA.lean`): as in Phase 4, but with `m` further honest
  shares as challenges ("anchors"); after the fork, signers that answered the forged request in
  both runs reveal their shares, and the remaining anchors are queried. Correctness: `outBA_good`.
* **Case B**: the forged request lists an honest member `j*` with an unused published nonce pair
  that did not answer (`pickB`). Reduction `redBLB` (`RedB.lean`, `LazyB.lean`): it knows the key
  and forks at `H₁(j*, m*, B*)` instead, so only `ρ_{j*}` changes and the two forgeries give the
  logarithm of `j*`'s unused `E`, saving one query. Correctness: `outBB_good`.
* **Two honest records** on one message and commitment with different lists: probability
  `≤ q²/|F|` (`rColl_le`, `Coll.lean`).
* **A repeated nonce pair**: probability `≤ nK²/|F|` (`dup_le`, `Coll.lean`).

## Phase 5: the FROST-Interactive variant

Theorem `frostInter_omdl` (`Frost/Inter/Theorem.lean`). The skeleton is Phase 4's, file by file
(`Game`, `Bridge`, `Reduction`, `Core`, `Lazy`, `Analysis`, `Theorem`; lemmas `realGameI_eq`,
`outBI_good`, `redI_sim`, `omdl_geI`). Differences:

* The reduction draws the honest VRF keys `(a, b)` and proof nonces itself and takes only the
  nonce commitments `(D, E)` from the OMDL challenges, so it runs preprocessing honestly and
  computes every `ρᵢ = a + b H_ρ(m, B)`.
* The step "same `ρ` implies same query point" (`outBI_good`, `Analysis.lean`) now goes: `b ≠ 0`
  (the signer checks its own tuple), so equal `ρ` means equal `H_ρ` answers, so (no collision)
  equal `(m, B)`; the VRF check then fixes every other signer's `ρₗ` (`gR_congr`), so `R` is equal.
  This needs `H_ρ` to cover the whole tuples, which is why this is a variant of Fig. 5.

## Phase 6: FROST-Interactive exactly as in Figs. 4–5

Theorem `frostFig5_omdl` (`Frost/Fig5/Theorem5.lean`).

**The obstacle.** With Fig. 5's hash (only `(D, E)` are hashed), a batch that the honest
participant committed to before the fork and finished after it can pair the same honest tuple
with *different* corrupted VRF keys in the two runs: same `ρ`, different `R`, a third query.

**The fix** is a hybrid game **G1** in which a batch's secrets are not chosen at round 1 but
*derived from the random oracle* at round 2, at a point that includes the round-1 values the
participant was shown. A batch whose round-1 values differ between the two runs then has fresh,
unrelated secrets in the second run.

| Step | What is shown | Lemma | File |
|---|---|---|---|
| 1 | G0 (the real game) and its handlers | `realGame5` | `Game.lean` |
| 2 | G1: `Kᵢ = H(Hk(i, b))`, secrets `H(Hs(i, b, Ks', k, ·))`, `H₃(batch)` programmed at round 2 | `game1` | `Hybrid.lean`, `Oracle.lean` |
| 3 | G2: G0's code with `Kᵢ` fresh and the batch hash programmed at round 2 | — | `G2.lean` |
| 4 | G0 ≤ G2 unless a batch point is already cached or two collide | `g0_le_g2` | `Flat.lean`, `Over.lean`, `G2Dom.lean` |
| 5 | G2 = G1 after drawing the pending batches' secrets (an intertwining) | `g2_eq_g1_fill` | `G1G2.lean`, `G1G2Run.lean` |
| 6 | The bad event of the hop has probability `≤ badHop` | `bad_inner` | `Hazard5.lean` |
| 7 | **Hop**: `Pr[G0] ≤ Pr[G1 accepts] + badHop` | `realGame5_le` | `Hop.lean`, `Theorem5.lean` |
| 8 | Invariant of G1 runs and the **key lemma**: two records of one tuple with the same `ρ` in the two runs have the same `B` and `c` | `key_same` | `Inv.lean`, `InvProof.lean` |
| 9 | The reduction `red5`: nonce points get OMDL challenges by position of first query; correctness on a good fork | `outB5_good` | `Red.lean`, `RedEval.lean`, `Solve.lean`, `Win.lean`, `Good.lean` |
| 10 | Reading challenges by position is a uniform oracle, so the good event has its eager probability | `runPos_eager`, `good_prob_eq` | `Relabel.lean`, `Seeded.lean`, `Prob.lean`, `G1Bound.lean` |
| 11 | **G1 under OMDL**: local fork, cross collisions, and "no honest `b = 0`" (`zeroHit`) | `g1_omdl` | `G1Bound.lean`, `ZeroHit.lean` |
| 12 | Assemble steps 7 and 11 | `frostFig5_omdl` | `Theorem5.lean` |

## Phase 3: KG20 Theorem 1

Theorem `theorem1` (`Frost/ROM/Theorem1Final.lean`), for `n = t` and one honest participant `h`.
This proof follows KG20 App. A: simulate everything the honest participant does without its
secret, embed a discrete-log challenge `ω` in its key, extract the corrupted secrets, and fork
once.

The proof is a chain of games. Each is a handler for the same forger; the forger's success
changes by at most the stated amount from one to the next.

| Game (handler) | What changes | Cost | Lemma, file |
|---|---|---|---|
| real (`realProg`) | — | | `Interactive.lean` |
| ghost (`ghostImpl`) | bookkeeping only: one record per signing session | 0 | `real_eq_ghost`, `SignHops.lean` |
| early | the challenge of a session is sampled at signing round 1 instead of at round 2 | 0 | `ghost_early_evalDist`, `SignHops.lean` |
| c̄ | each tuple's effective challenge `c̄` is sampled at preprocessing | 0 | `early_cbar_evalDist`, `SignHopsC.lean` |
| sim (`simImpl`) | **the honest signer no longer uses its share**: `D = z̄ • g − c̄ • Yₕ`, `H₂(R, Y, m) := c̄/λₕ` programmed at round 1, answer `z̄ + e ρ` (KG20 Algorithm 4) | the flag `bad` (the programmed point was already queried) | `cbar_le_sim`, `SignHopsD.lean`; the four hops together are `realGame_le_sim` |
| simP (`simPImpl`) | the honest batch proofs of knowledge are simulated | the flag `badP` | `sim_le_simP`, `SimP.lean`, `PoKSim.lean` |
| ext (`extImpl`) | the run is unchanged, but the corrupted KeyGen secrets and VRF keys are also **extracted** by rewinding blocks | 0 (a projection); extraction may `fail` | `ext_run_proj`, `GExt.lean`; `Extract.lean`, `KGExtract.lean`, `PrepExtract*.lean` |
| extK (`extImplK`) | the simulator uses the extracted VRF keys instead of discrete logarithms | `Pr[fail]` | `ext_le_extK`, `GExt2.lean` |
| W (`extImplW`) | the honest KeyGen is simulated from `ω` (KG20 `SimKeyGen`) | 0 | `extK_eq_extK0`, `extK0_eq_W`, `DLGame.lean`, `DLKeyGen.lean` |

`real_le_chain` (`Chain.lean`) collects the chain:

```
Pr[real wins] ≤ Pr[W wins, no fail] + Pr[W: bad, no fail] + Pr[simP: badP] + 2 Pr[ext: fail]
```

The four terms are then bounded:

* **`Pr[W wins, no fail]` → DL.** In game W nothing depends on `log ω` except the forgery check,
  so the whole game is a Schnorr forger with *no* signing queries against the key `ω` plus a known
  offset. The game's oracle is mirrored into the external Schnorr oracle (`Mirror.lean`,
  `Couple.lean`, `DLRed.lean`, `DLForge.lean`, `SchnorrAdapter.lean`, `DLFinal.lean`), its query
  budget is computed (`DLQuery.lean`), and VCVio's forking theorem for Schnorr signatures gives
  `W_dlog_bounded`: `ε (ε/(qB+1) − 1/|F|) ≤ Pr[DL]`.
* **`Pr[fail]`, `Pr[badP]` → statistics.** `ext_bad_le` (`ExtStats.lean`, with `Hazard2.lean`,
  `CacheStats.lean`, `PrepStats.lean`, `KGStats.lean`) bounds them by `statW`.
* **`Pr[bad]` → CDH.** `bad` means the forger queried `H₂(R, Y, m)` before the honest signer's
  round 1 of that session. After its `H_ρ` query the forger knows every term of `R` except
  `ρₕ Eₕ = (aₕ + bₕ h) eₕ • g`, a Diffie–Hellman value of public points. **KG20 claims this
  programming "always succeeds"; it does not follow from DL**, and this development bounds it by
  CDH instead: the reduction embeds a CDH challenge in the tuple of session `k`, stops there, and
  outputs a random candidate (`StopCouple.lean`, `CDHGame.lean`, `CDHFrame.lean`, `CDHMain.lean`:
  `colK_le_cdh`, `bad_le_cdh`).

`theorem1_dl` (`Theorem1.lean`) combines the chain with the DL and statistics bounds;
`theorem1` adds the CDH bound. `DlogFree.lean` proves that the named reductions equal versions
that never take the generator hypothesis (`bodyB_eq_bodyB0`, `cdhAdv_eq_cdhAdv0`), giving
`theorem1_dlogFree`.

Earlier, simpler results in the same directory: the KeyGen view in the query model and its
simulation (`KeyGen.lean`, `SimKeyGen.lean`), single-proof extraction (`Extraction.lean`), and
key-only unforgeability reduced to Schnorr (`KeyOnly.lean`).

## Fewer corruptions

`Frost/Fewer/`. All of these are *wrapper reductions*: given a forger `A` that corrupts `c`
participants when the threshold is `c + m + 1`, the wrapper corrupts `m` more ("anchors"), plays
them honestly with secrets from its own tape, and forwards everything else. It is then a forger
with exactly `t − 1` corruptions, to which the main theorem applies.

| Step | What is shown | Lemma | File |
|---|---|---|---|
| 1 | The game's uniform secrets split into the anchors' part and the rest | `mixF`, `unif_mix_evalDistEq` | `Wrap.lean` |
| 2 | Step by step, the small game and the wrapper inside the large game give equal answers and keep a relation between the states | `sim_wrap` (generic), e.g. `reqI_step` | `Wrap.lean`, `Inter.lean` |
| 3 | If `A` wins, the wrapper wins: the large game has fewer honest records, and the win condition is "no honest record matches" | `win_wrapI`, `win_wrap`, `wrap_wins`, `wrap_wins5` | per protocol |
| 4 | So `Pr[small game] ≤ Pr[large game with wrapper]` | `realGameIF_le_wrap`, `fewer_le`, `ppGame_le_wrap`, `ppGame5_le_wrap` | per protocol |
| 5 | The wrapper's query bounds, then the `t − 1` theorem | `wrap_bounded`, `wrap5_bound` | per protocol |

Step 3 is where the *strong* win condition matters: with a weaker one (the message was never
signed) the wrapper, which signs for its anchors, would not win.

For KG20 Theorem 1 (`Frost/Fewer/ROM/`) the forger of Phase 3 is deterministic, so the wrapper
cannot flip coins for the participants it plays. Their coins are put on a tape `τ`:
`realGameP_eq_tape` (drawing them up front changes nothing), `realGamePT_eq_wrap` (for a fixed
tape the game is Phase 3's game against `wrapP … τ`), and `theorem1_avg` averages Theorem 1 over
the tape. The bound `ε ↦ ε(ε/(qB+1) − 1/|F|)` is convex, so the average is handled by Jensen's
inequality (`jensen_mul_tsub`, `Average.lean`).

## Phase 1: key generation

`Frost/DKG/`.

* **Deterministic guarantees** (`Properties.lean`). `Execution.lean` defines an execution: honest
  coins, an adversary that sees honest broadcasts before choosing its own (rushing), consistent
  broadcast, private channels. Each participant's result is `run` (`Party.lean`) on what it
  received. The properties follow from the Feldman check being exact (`shareValid_iff`,
  `Feldman/Commitment.lean`) and interpolation in the exponent
  (`sum_lagrangeAtZero_smul_evalExp`).
* **Secrecy** (`SimKeyGen.lean`, `Secrecy.lean`). First without an oracle: for a fixed secret,
  the `t − 1` shares seen by the coalition determine the polynomial bijectively
  (`sharesOf_bijective`), so real and simulated messages of one honest participant have the same
  distribution (`realView_evalDistEq_simView`). Then with the oracle as a uniformly random
  function: programming it at one point is a bijection on oracles (`programming_injective`),
  giving `realPart_evalDistEq_simPart`, and the adversary's whole view is a function of that part
  and independent coins (`realGame_evalDistEq_simGame`, `keyGen_secrecy`).
* **Reduction pieces** (`Reduction.lean`): `extractDLog_correct` (KG20 Eq. 2),
  `reduction_success` (conditional on extraction), and the rogue-key attack that the proofs of
  knowledge prevent (`rogueKey_fixes_groupKey`).

## Phase 2: signing

`Frost/Sign/`. `Protocol.lean` is Figs. 2–3 as functions (`selectPair`, `signShare`,
`aggregate`). Correctness (`honest_signing_valid`, `Correctness.lean`) is the identity
`∑ λᵢ sᵢ = s` applied to the responses. `Aggregation.lean`: each share check has exactly one
passing value (`shareOk_iff`), so an output signature is valid whatever the signers send
(`aggregate_valid`). `Nonce.lean`: a signer never uses a pair twice (`usedPairs_nodup`), and
three answers under one pair reveal the share (`nonce_reuse_reveals_share`). `Simulation.lean`:
the signer simulator of KG20 App. A.2 for one signer, as an exact equality of distributions
(`realSigner_evalDistEq_simSigner`); Phase 3 uses the same idea inside the game.
