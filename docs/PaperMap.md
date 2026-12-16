# From KG20 to Lean

KG20 = Komlo, Goldberg, *FROST*, SAC 2020 (final version). Fig. = figure, App. = appendix.
"Proved" = a theorem in the axiom audit. "Assumed" = an explicit hypothesis or success event.
"Not modelled" = outside this formalization.

## Fig. 1 — FROST KeyGen

| Step | Paper | Lean |
|---|---|---|
| R1.1 | sample `aᵢ₀ … aᵢ₍ₜ₋₁₎`, `fᵢ(x) = ∑ aᵢⱼ xʲ` | `HonestCoins.coeffs`; `evalCoeffs` |
| R1.2 | `k`, `Rᵢ = gᵏ`, `cᵢ = H(i, Φ, g^{aᵢ₀}, Rᵢ)`, `μᵢ = k + aᵢ₀ cᵢ` | `pokProve` (hashes the index `i : Fin n`; the point is `Setup.pt i`) |
| R1.3 | `Cᵢ = ⟨g^{aᵢ₀}, …⟩` | `commit` |
| R1.4 | broadcast `(Cᵢ, σᵢ)` | `Round1Msg`, `broadcastOf` |
| R1.5 | check `Rₗ = g^{μₗ} φₗ₀^{-cₗ}`, abort | `Round1Ok`, `Round1Pass`, `run` |
| R2.1 | send `(ℓ, fᵢ(ℓ))` securely, only after R1.5 passed | `round2Share`; `view2Of` releases shares only if `Round1Pass` |
| R2.2 | check `g^{fₗ(i)} = ∏ₖ φₗₖ^{iᵏ}`, abort | `Round2Ok`, `ShareValid`, `evalExp`, `run` |
| R2.3 | `sᵢ = ∑ₗ fₗ(i)` | `finalize` |
| R2.4 | `Yᵢ = g^{sᵢ}`, `Y = ∏ φⱼ₀`, public `Yᵢ` | `groupKey`, `verificationShare` |
| deletions | delete `σₗ`, `fᵢ`, received shares | not modelled (static corruption only) |

## Assumptions (KG20 §4, §5.1)

| | Paper | Lean |
|---|---|---|
| T1 | fewer than `t` static corruptions | `Adversary.corrupt` fixed in advance; &#124;T&#124; < t is a hypothesis of `keyGen_secrecy` |
| T2 | commitments broadcast consistently | one `broadcastOf` for everyone; rushing `Adversary.round1` |
| T3 | shares sent securely | `view2Of`: only honest→corrupted shares, after Round 1 passed |
| T4 | participant identification | messages indexed by sender; `Blame.culprit` |
| T5 | reliable delivery | total, synchronous `output` |
| T6 | abort on misbehaviour | `Except Blame KeyShare`; protocol-level `Succeeded` |
| T7 | ROM, discrete log | whole-function model: `Secrecy.Oracle` sampled uniformly, given to the adversary. Query-based model: `Frost.ROM.gameComp` under VCVio's lazy `randomOracle`, related by `realROGame_evalDistEq_eager`. `IsGenerator` |
| T8 | participants fixed out of band | `Setup` |

## Security argument (KG20 §5.1, §6, App. A)

| Paper | Status | Lean |
|---|---|---|
| Feldman checks give a consistent view | proved | `shareValid_iff`, `committed_secret`, `agreement`, `verificationShare_eq` |
| aborts identify the culprit | proved (honest parties' blames only) | `no_false_blame`, `round1_abort_agreement` |
| Simulating KeyGen: `x̄` random, `φ₀ = ω`, Lagrange in the exponent, simulated proof, `H(i, Φ, ω, R) := c` | proved, perfect, against any static adversary, for any `n`; the oracle is a whole random function given to the adversary (information-theoretic, so no `q_H/q` term and no efficiency) | `Secrecy.simGame`, `keyGenSimulator`, `realGame_evalDistEq_simGame`, `keyGen_secrecy` |
| simulating KeyGen against a query-based adversary (lazy ROM) | proved, against the whole-table simulator (corollary of `keyGen_secrecy`); no query-level simulator or bad event | `Frost.ROM.keyGen_secrecy_ROM`, `eval_gameComp`, `realROGame_evalDistEq_eager` |
| "the case for general n is similar" | proved for the adversary's view | `keyGen_secrecy` (other honest participants run honestly; the simulator lacks their secret shares, which matters for signing) |
| `Yₜ` derived from public data | proved | `verificationShare`, `verificationShare_eq` |
| `C(ω)`, Algorithm 2 | KeyGen part proved, conditional on extraction; for `n > t` the reduction supplies the other honest `aₗ₀` from its own coins | `Secrecy.reduction`, `reduction_success`, `simGameC_support` |
| `ExtractDLog`, Algorithm 3 / Eq. 2 | proved | `dlog_groupKey_of_forgeries`, `extractDLog_correct` |
| "the extractor for the zero-knowledge proofs" | **not discharged in the whole-table model** (`reduction_success` keeps it a success event); proved for a standalone Fiat–Shamir prover (single proof, fixed or adaptive statement) and, one participant at a time, for query-model KeyGen Round 1 (`keyGen_extraction`). **Joint extraction of all `t − 1` corrupted secrets is proved in the query-model games** by rerunning KeyGen round 1 (not nested forking), failure ≤ d Q (1/(N+1) + N/&#124;F&#124;), and used by `theorem1` and the PedPoP theorems | `pok_knowledgeExtraction`, `adaptiveExtract_success_of_acceptance`; the paper's extractor is the success event of `reduction_success` |
| PoK prevents rogue-key attacks (§5.1) | **proved within the query-model theorems** (`theorem1`, the PedPoP theorems of Phases 4–6 extract every corrupted secret, so rogue-key forgers are covered); in the whole-table model only the attack and why extraction defeats it | `rogueKey_fixes_groupKey`, `rogueKey_witness_reveals` |
| Φ prevents replay (§5.1) | single-shot core only | `replay_prob_le` |
| extracting a corrupted participant's KeyGen secret in the query model (one participant, honest parties run honestly) | proved | `Frost.ROM.keyGen_extraction`, `keyGenProver`, `round1Ok_iff_adaptiveSigma` |
| key-only unforgeability (no corruptions, no signing queries): reduction to Schnorr EUF-CMA, then DL via forking | proved, end to end, for each `h` (which fixes the sampling order); no running time claimed | `Frost.ROM.KeyOnly.keyOnly_eq_schnorr`, `reduction_queryBound`, `keyOnly_dlog` |
| GFA / forking for signatures, Theorem 1 (corruptions and signing queries) | proved for FROST-Interactive in the Phase 3 model, under DL and CDH (forking via VCVio's Schnorr theorem, with no signing queries in the reduction) | `Frost.ROM.Interactive.theorem1` |

## Fig. 2–3 — Preprocess and Sign

| Step | Paper | Lean (`Frost/Sign/`) |
|---|---|---|
| Fig. 2 | nonce pairs `(dᵢⱼ, eᵢⱼ)`, commitments `(g^d, g^e)` | `preprocess`, `NoncePair`, `NoncePair.Matches`; signer state = unused pairs; `preprocess_not_nodup_prob_le` |
| 3.1–2 | SA forms `B = ⟨(i, Dᵢ, Eᵢ)⟩`, sends `(m, B)` | `Entry`, `CommitmentList`, `signers` |
| 3.3 | validate `m`; `Dₗ, Eₗ ∈ G*` | `MsgValid`, `WellFormed` (also: distinct signers), `selectPair` |
| §5.2 | reused or foreign commitment ⇒ abort | `selectPair` (`unknownCommitment`), `reuse_rejected` |
| 3.4 | `ρₗ = H₁(ℓ, m, B)`, `R = ∏ Dₗ Eₗ^{ρₗ}`, `c = H₂(R, Y, m)` | `bindingFactor`, `groupCommitment`, `challenge` |
| 3.5 | `zᵢ = dᵢ + eᵢρᵢ + λᵢ sᵢ c` | `shareValue`, `signShare` |
| 3.6 | delete `(dᵢ, eᵢ)` | `signShare` returns `st.erase p`; `usedPairs_nodup`, `stateAfter`, `used_not_mem_stateAfter` |
| 3.7.a–b | `g^{zᵢ} = Rᵢ Yᵢ^{cλᵢ}`, blame | `ShareOk`, `aggregate`, `aggregate_eq_error` |
| 3.7.c–d | `σ = (R, ∑ zᵢ)` | `aggregate` |
| §2.3 | Schnorr verification | `SchnorrValid` |

## Signing security argument (§5.2, §6, App. A.2)

| Paper | Status | Lean |
|---|---|---|
| §6.1 correctness | proved, including composition with any KeyGen execution | `honest_signing_valid`, `keyGen_sign_valid` |
| an honest SA detects bad shares and never publishes an invalid signature | proved (given &#124;S&#124; ≥ t distinct signers, as SA selects) | `aggregate_valid`, `keyGen_aggregate_valid`, `shareOk_iff`, `aggregate_not_blame_honest`, `keyGen_not_blame_honest` |
| a malicious SA cannot get a signature on a message no honest signer approved (§6.3) | **proved within the unforgeability models** of Phases 3–6, where the forger is the aggregator: a forgery on a message no honest signer approved wins the game | `theorem1`, `plainFrost_omdl`, `frostInter_omdl`, `frostFig5_omdl` and their PedPoP versions |
| nonce reuse exposes `sᵢ`; SA reusing commitments makes `Pᵢ` abort | proved | `nonce_reuse_reveals_share`, `usedPairs_nodup`, `reuse_rejected` |
| binding thwarts Drijvers-style recombination | single-shot bounds only (fixed challenge) | `commitment_unpredictable`, `entryCommitment_unpredictable`, `crossSession_prob_le` |
| simulating `P_t`'s signing (`D = g^{z̄} Y_t^{-c̄}`, answer `z̄ + eρ`) | proved, perfect, adaptive in `ρ`, for **one** simulated signer (KG20's `n = t`); programming `H₂` to `c̄` not covered; does not extend as is to `n > t` | `realSigner_evalDistEq_simSigner` |
| Theorem 1 (FROST-Interactive) | **proved, as a corrected variant** (extra CDH term `cdhTerm`, larger loss) in the Phase 3 model (`n = t`, one honest participant, deterministic stage-structured forger with per-stage query bound `qA`, KeyGen first, each preprocessing batch atomic): ε (ε/(qB+1) − 1/&#124;F&#124;) ≤ Adv_DL with `ε = Pr[forge] − cdhTerm − 3·statW`; with fewer corruptions `Frost.Fewer.ROM.theorem1_fewer`. Not for `n > t`: KG20's simulation serves one simulated signer per session, and `n > t` forces two (README, What is not proved); `n > t` is proved under OMDL in Phases 5–6 | `Frost.ROM.Interactive.theorem1` (`Theorem1Final.lean`); chain `real_le_chain`, DL `W_dlog_bounded`, statistics `ext_bad_le`, CDH `bad_le_cdh`; reductions without discrete logarithms `theorem1_dlogFree` (`Theorem1DlogFree.lean`) |
| Plain FROST (FROST1) unforgeability, heuristic in KG20 | **proved** under OMDL with a trusted dealer, any `t ≤ n`, `t − 1` static corruptions, several honest signers, signing sets per request, strong win condition (BCKMTZ22's FROST1 argument with the Bellare–Dai–Li local fork) | `Frost.Plain.plainFrost_omdl` (`Frost/Plain/Theorem.lean`); local fork `Frost.Plain.localFork`, reduction `Frost.Plain.redBL` |
| Plain FROST with PedPoP key generation (Fig. 1 + Figs. 2–3) | **proved** under OMDL, any `t ≤ n`: one honest participant holds the dealer's polynomial, the reduction plays the others, honest proofs programmed, corrupted secrets extracted by rewinding, then the trusted-dealer reduction with key and share offsets | `Frost.Plain.PedPoP.plainFrostPedPoP_omdl` (`Frost/Plain/PedPoP/Theorem.lean`); game `ppGame`, forger `toB`, hop `ppGame_le` |
| FROST-Interactive (App. A.2, Figs. 4–5), any threshold | **proved for a variant** under OMDL with a trusted dealer, any `t ≤ n`, several honest signers, Fig. 4 preprocessing (the proofs of knowledge are modelled but unused by the proof) and two-round signing, strong win condition. Variant (all differences in README Phase 5): `H_ρ(m, B)` hashes the whole tuples `(D, E, A, B)` (Fig. 5 hashes `(D, E)` and takes `(A, B)` from preprocessing); the proof needs this binding. The reduction draws the VRF keys itself and takes the nonce commitments from OMDL challenges | `Frost.Inter.frostInter_omdl` (`Frost/Inter/Theorem.lean`); reduction `Frost.Inter.redI`, key step `Frost.Inter.outBI_good` |
| FROST-Interactive (App. A.2, Figs. 4–5), exact, any threshold | **proved** under OMDL with a trusted dealer, any `t ≤ n` (modelling choices: serial preprocessing per participant, finite `G`, `M`, no minimum signing-set size, key-offset request): `H_ρ(m, B)` on the listed `(D, E)`, next-tuple signing with row checks. Hybrid with batch secrets from `Hs(i, b, Ks', ·)` and `H₃(batch)` programmed at round 2; hop bounded by `badHop` | `Frost.Fig5.frostFig5_omdl` (`Frost/Fig5/Theorem5.lean`); hybrid bound `Frost.Fig5.g1_omdl`, hop `Frost.Fig5.realGame5_le` |
| FROST-Interactive with PedPoP key generation | **proved for the same variant** under OMDL, any `t ≤ n` (the plain PedPoP reduction ported to this signing protocol) | `Frost.Inter.PedPoP.frostInterPedPoP_omdl` (`Frost/Inter/PedPoP/Theorem.lean`) |
| FROST-Interactive (App. A.2, Figs. 4–5), exact, with PedPoP key generation | **proved** under OMDL, any `t ≤ n`: batch secrets drawn up front as a uniform list (`coins_eq_list`), Phase 5's PedPoP reduction as a forger in the exact dealer game, then `frostFig5_omdl` | `Frost.Fig5.PedPoP.frostFig5PedPoP_omdl` (`Frost/Fig5/PedPoP/Theorem.lean`); hop `Frost.Fig5.PedPoP.ppGame_le`, crux `Frost.Fig5.PedPoP.bWin_of_pp` |
| BCKMTZ22 TS-SUF-k notions (as restated in arXiv 2610.02805) | TS-SUF-2 equals the strong win condition with `t − 1` corruptions. **TS-SUF-3u proved for any &#124;CS&#124; ≤ t − 1** (TS-SUF-3 with tokens counted only while unused), hence TS-SUF-2 and the strong win condition with fewer corruptions. TS-SUF-3 itself not proved (an unanswered member's token used for another request) | `Frost.Plain.winSUF2_iff`, `plainFrost_tsSuf2` (`Hierarchy.lean`); `plainFrost_tsSuf3u`, `plainFrost_tsSuf3u_fewer`, `tsSuf2_le_tsSuf3u`, `win_le_tsSuf3u` (`Frost/Plain/Suf3/`) |
| Fewer than `t − 1` corruptions (KG20 App. A: "WLOG F controls t−1 participants") | **Proved** for the OMDL theorems of Phases 4–6, trusted dealer and PedPoP, under the strong win condition, by a wrapper that corrupts the extra participants and plays them honestly. Also for Phase 3 (KG20 Theorem 1, `n = t`): honest set `H ∋ h`, network-controlling forger, forgery under `h`'s key; the wrapper has a coin tape and Theorem 1 is averaged over it | `plainFrost_tsSuf3u_fewer`, `win_le_tsSuf3u` (`Frost/Plain/Suf3/`); `plainFrostPedPoP_omdl_fewer`, `frostInter_omdl_fewer`, `frostInterPedPoP_omdl_fewer`, `frostFig5_omdl_fewer`, `frostFig5PedPoP_omdl_fewer` (`Frost/Fewer/`); `Frost.Fewer.ROM.theorem1_fewer`, `theorem1_avg` (`Frost/Fewer/ROM/`) |
| App. A.1 `SimKeyGen` (lazy programming) | proved, exact | `Frost.ROM.keyGen_secrecy_ROM_lazy` |
| Figs. 4–5 (FROST-Interactive) and the EUF-CMA game | defined | `Frost.ROM.Interactive.realGame` |
| Algorithm 4, signing simulation | proved; the programming-collision term (KG20 claims it never happens) is bounded by CDH via named adversaries | `Frost.ROM.Interactive.realGame_le_sim`, `Frost.ROM.Interactive.bad_le_cdh` |
| "A rewinds F" (KeyGen extraction) | proved with retries, failure ≤ d Q (1/(N+1) + N/&#124;F&#124;) | `Frost.ROM.Interactive.kgExtract_correct`, `kgExtract_fail_le` |
| "A rewinds F" (preprocessing extraction) | proved with `H₃` binding and a copy-resistant extractor | `Frost.ROM.Interactive.prepExtract_fail_le`, `prepKeys_isSome` |
