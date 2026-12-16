# Known problems in FROST proofs, and how this formalization handles them

This list was compiled during a review of the whole repository. Each entry names a published flaw
or a pitfall that recurs in security proofs of FROST and related Schnorr threshold and
multi-signature schemes, says how the Lean development handles it, and names the definitions or
theorems to check. "Phase n" refers to the sections of the [list of claims](Claims.md).

Sources were read directly where a link is given. ePrint pages were not reachable during the
review, so the revision history of ePrint 2020/852 (KG20) was not compared.

## KG20's own proofs

| Problem | How it is handled here |
|---|---|
| Plain FROST (FROST1) is argued only heuristically in KG20 §6.2. | Phase 4 proves it under OMDL following Bellare–Crites–Komlo–Maller–Tessaro–Zhu (CRYPTO 2022) with the Bellare–Dai–Li local fork; no lemma about FROST-Interactive's VRF is used (`Frost.Plain.plainFrost_omdl`). |
| KG20 proves FROST-Interactive only for `n = t` ("the case for general n is similar"); one DL challenge cannot cover several honest signers. | Theorem 1 (Phase 3) is stated for `n = t`, as in the paper. Several honest signers are covered only under OMDL (Phases 4–6). |
| KG20's Theorem 1 assumes DL only, but its argument that programming `H₂(R, Y, m)` "always succeeds" does not bound the programming collision (after `H_ρ(m, B)` the forger misses only a CDH value). | `theorem1` adds an explicit CDH term (`cdhTerm`, bounded by `bad_le_cdh` with named CDH adversaries). It is called a corrected variant; whether DL alone suffices is open. |
| KG20's bound leaves out the cost of extracting the `t − 1` corrupted KeyGen secrets ("using the extractor"); extracting them one after another by Bellare–Neven forking of the whole run costs a factor exponential in `t` (Chu–Gerhart–Ruffing–Schröder, CRYPTO 2023, §1). | Extraction is proved, not assumed: KeyGen round 1 alone is rerun from the position of each corrupted proof's challenge, up to `N` times with fresh seeds, with additive failure d Q (1/(N+1) + N/&#124;F&#124;) (`kgExtract_fail_le`, `prEvent_extFail_le`). Round 1 makes no signing request, so the reruns cost no discrete-log queries, and the loss is polynomial (the reruns are not nested). No extractor or knowledge-of-exponent statement is a hypothesis; the axiom audit covers every theorem. |
| KG20's simulator rewinds the forger inside every preprocessing call to extract the VRF keys, without bounding the failure or the bias of continuing in the rewound branch. | Phase 3 extracts the VRF keys from the batched proofs with its own failure term (`PrepExtract*.lean`, part of `statW`); each preprocessing batch is one atomic block (a disclosed restriction). Phases 5–6 do not extract VRF keys: the reduction chooses the honest ones and the corrupted ones are bound by `H_ρ` (Phase 5) or by the verified rows (Phase 6). |
| Alg. 4 programs `H₂ := c̄` without the Lagrange coefficient, which is right only when `λ = 1`. | The simulator programs `c̄ / λₕ` (`Frost/ROM/SignSim.lean`). |
| KG20's win condition is weak: a message counts as signed as soon as signing round 1 starts. | Phase 3 uses KG20's notion. Phases 4–6 use a strong one: a forgery `(m, R, z)` counts unless an honest participant completed a session on `m` with group commitment `R`. |
| KG20 requires serial preprocessing. | Phases 5–6: one batch per participant at a time. Phase 3: each batch is an atomic block. |

## Later analyses

| Problem | How it is handled here |
|---|---|
| Unforgeability notions differ (BCKMTZ22 TS-UF-0…4, TS-SUF-2/3): FROST1 is TS-SUF-3 but not TS-UF-4. | Phase 4 proves TS-SUF-2 with `t − 1` corruptions (`winSUF2_iff`, `plainFrost_tsSuf2`, from the restated definitions in arXiv 2610.02805) and TS-SUF-3u for any number of corruptions (`plainFrost_tsSuf3u_fewer`): TS-SUF-3 with an unanswered honest member counted only if its token is unused. TS-SUF-3 itself is not claimed. |
| KG20 (App. A.1) proves Theorem 1 "for simplicity" with `n = t`. This is not without loss of generality: the signing simulation (Algorithm 4) programs one challenge per session as `H₂(R, Y, m) := c̄ / λ`, with the honest tuple's `c̄` fixed at preprocessing, so it serves one simulated signer per session. With the DL challenge embedded in the honest secrets, at least `n − t + 1` honest participants have shares depending on it, so for `n > t` a session can contain two simulated signers with incompatible `c̄`s. | Theorem 1 is formalized for `n = t` only (`theorem1`, and `theorem1_fewer` for any honest set). `n > t` is proved under OMDL (Phases 5–6) and is listed as open for DL + CDH, with this argument, in the README's "What is not proved". |
| KG20 (App. A) assumes "without loss of generality" that the forger controls exactly `t − 1` participants; the reduction from fewer corruptions is left informal. | Formalized as wrapper reductions for the OMDL theorems of Phases 4–6, trusted dealer and PedPoP (`Frost/Fewer/`): the wrapper corrupts the missing participants and plays them honestly, and it wins whenever the forger wins under the strong win condition. Phase 3 (KG20 Theorem 1) too (`theorem1_fewer`): its forger is deterministic, so the wrapper reads the extra honest participants' coins from a tape, and Theorem 1 is averaged over the tape (`theorem1_avg`, Jensen for ε (ε/(qB+1) − 1/&#124;F&#124;)). |
| BCKMTZ22's PedPoP result needs Schnorr knowledge-of-exponent (justified only in the algebraic group model) and reaches TS-UF-0; its simulation relies on PedPoP aborting when a corrupted participant copies an honest commitment. | The PedPoP theorems of Phases 4–6 are under OMDL alone, by rewinding KeyGen round 1. The proof hash contains the participant index (`KD n G = Fin n × G × G`), so a copied honest proof does not verify for a corrupted index. |
| OMDL reductions must keep the number of discrete-log queries below the number of challenges, across all forks and KeyGen rewinds (Chu–Gerhart–Ruffing–Schröder). | The OMDL experiment `omdlExp` itself counts every discrete-log query (`countDL`) and requires all `k + 1` logarithms; the theorems bound that experiment, so the count is proved, not assumed. The KeyGen reruns run before any signing request. |
| Reductions that run in expected time. | All reruns are bounded by `N` (strict). |

## Attacks and pitfalls of related protocols

| Problem | How it is handled here |
|---|---|
| Drijvers et al. (S&P 2019): proofs of CoSi, MuSig v1, BCJ, MWLD forked with sessions open, needing two responses for one honest nonce; ROS (Benhamouda et al., EUROCRYPT 2021) and Wagner's attack break two-round schemes with concurrent sessions. | The games let the forger interleave any number of open sessions per honest signer (Phase 3: sessions per tuple; Phase 4: any published, unused pair; Phases 5–6: open sessions `(i, j)`). The bounds hold for any number of sessions. Binding factors hash the message and the full commitment list. |
| Binding factor inputs: RFC 9591 hashes the group key, the message and the encoded commitment list. | KG20's `ρᵢ = H₁(i, m, B)` (plain) and `H_ρ(m, B)` (Interactive) are modelled, without the group key. With a single key per game this is harmless; multi-key settings and key re-randomization are not modelled. |
| Single-nonce variants with hash re-randomization are broken (Shoup, CiC 2025, §2.5). | Two nonces `(D, E)` throughout. |
| Rogue-key attacks; rushing adversaries. | Both KeyGen rounds are rushing; the proofs of knowledge are checked and extracted. `rogueKey_fixes_groupKey` shows the attack without proofs. |
| Key bias in Pedersen-style DKGs (Gennaro–Jarecki–Krawczyk–Rabin). | Nothing assumes the group key is uniform; the reductions embed the challenge in one honest participant's contribution. |
| Identifier `0`, duplicate identifiers (Trail of Bits 2021; RFC 9591 §5.2); the signer must find its own commitment in the list (NCC audit of ZF FROST, 2023). | `Setup` requires injective, non-zero evaluation points; signing sets are sets of `Fin n`; every honest signer checks its own `(D, E)` in `B` (`findPair`, `findSlot`, `RowOk`). |
| Commitment vectors longer than the threshold silently raise it (Trail of Bits, 2024). | The Feldman commitment has type `Fin (d + 1) → G`: its length is fixed by the type. |
| Identity elements. | Signers reject zero `D, E` (the `G*` check); in Phases 3, 5 and 6 preprocessing rejects other participants' tuples with a zero component. |
| Nonce reuse and state rollback (RFC 9591 §7.3). | A tuple or pair is marked used at signing and never reused; sessions close on success and on failure. State rollback is outside the model. |
| Fiat–Shamir proofs of knowledge are not straight-line extractable (Lindell, CiC 2024, §6). | Extraction is by rewinding, never by an online-extraction oracle. |
| FROST is not robust (ROAST, CCS 2022). | Robustness is not claimed; the coordinator is the adversary. |
| Full adaptive security of FROST-like schemes needs assumptions beyond (A)OMDL (Crites–Komlo–Maller 2023, and later work reported to invalidate parts of it). | Corruption is static and fixed before KeyGen; nothing is claimed about adaptive corruption. |
| Broadcast equivocation during KeyGen (KG20 assumes consistent broadcast). | The forger's corrupted broadcasts are one value per participant, seen by every honest participant (reliable broadcast, as in KG20). Signing-phase messages pass through the forger, which may show participants different values. |
| Forking-lemma misuse. | The forking lemmas used are VCVio's and the local fork (`Frost.Plain.localFork`), both kernel-checked; the fork point is the forgery's `H₂` query. |

## Modelling checks added in the review

* **Honest flows answer.** In every unforgeability game an honest flow passes every check and the
  honest responses aggregate to a valid signature (`Complete.lean` in `Frost/ROM/`,
  `Frost/Plain/`, `Frost/Inter/`, `Frost/Fig5/`), and honest PedPoP KeyGen messages pass the proof
  and Feldman checks (`kgOk_honest`, `feldOk_honest`).
* **Plain-FROST game vs. signing library.** The game's response, group commitment, Lagrange
  coefficients and verification are the library's (`signH_response_eq`, `groupR_toCL`,
  `lamS_toCL`, `win_check_iff`).
* **No discrete logarithm in the named reductions.** For Theorem 1 this is a theorem
  (`theorem1_dlogFree`). For every phase the build checks it structurally (`#assert_no_dlog` in
  `Tests/AxiomAudit.lean`): the DL, CDH and OMDL adversaries and the wrappers are not built from
  `dlogOf`, `IsGenerator.dlog`, the generator hypothesis or a generic classical inverse, and no
  definition inside them uses a classical choice operator directly, except `Sim.interp` (inverse
  of the public evaluation map) and `domList` (a finite cache as a list). This matters because
  an adversary in these experiments is any Lean function, including a non-constructive one.
* **Axioms.** Every declaration of the `Frost` modules depends only on `propext`,
  `Classical.choice` and `Quot.sound`. The build checks this for all of them
  (`#assert_all_axioms Frost`), not only for the theorems listed by name.
