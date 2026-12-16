# frost-lean4

Machine-checked proofs about **FROST** (Komlo–Goldberg, *FROST: Flexible Round-Optimized
Schnorr Threshold Signatures*, SAC 2020), in Lean 4 with Mathlib and
[VCVio](https://github.com/Verified-zkEVM/VCVio).

**Phase 1 covers the distributed key generation (KeyGen, KG20 Fig. 1)** and **Phase 2 the
preprocessing and signing protocol (Figs. 2–3)**, under the paper's own trust assumptions. Every
declaration of the library is checked by an axiom audit that fails the build on `sorry`,
`native_decide`, or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`; the headline
theorems are also registered by name. Cryptographic assumptions are hypotheses or explicit events,
never axioms. The named reductions are checked, also at build time, not to be built from a
classical discrete logarithm (`Tests/AxiomAudit.lean`).

**Proved: a corrected variant of KG20 Theorem 1 (EUF-CMA of FROST-Interactive) under DL and CDH,
in the random-oracle model** (`Frost.ROM.Interactive.theorem1`, `Frost/ROM/Theorem1Final.lean`),
for the model of Phase 3: `n = t` participants, one honest participant, a deterministic
stage-structured forger that controls all others and acts as aggregator, one tagged lazy random
oracle, per-stage hash query bounds `qA`, KeyGen before everything else, and each preprocessing
batch run atomically (no signing while a batch is open). The bound: with
`ε = Pr[forge] − cdhTerm − 3·statW` (truncated), a named DL solver succeeds with probability
`≥ ε (ε / (qB + 1) − 1/|F|)`, where `qB = (q(qA + 1) + qA + 2)(2qA + 3)(2d + 4) + 1` for `q` main
steps. `cdhTerm = ∑_{k ≤ nR} (Lcap + 1) · Adv_CDH(cdhAdv k)` (`nR = q(qA + 1) + qA + 1`,
`Lcap = (nR + 1)(KW + 1)`) is a sum of advantages of named CDH adversaries, which the paper's
proof misses (see the CDH finding below), and `statW` is an explicit statistical term (extraction
failures with `N` reruns, of order `nR · d · Q / (N + 1)`, failed batch programming, `H₃`
collisions). So the reduction needs `N` of order `q · qA² · d / ε` reruns, and its loss is larger
than the paper's. Running time is not formalized; the modelling restrictions are listed in
[What is not proved](#what-is-not-proved).

**Proved: Theorem 1 also holds with fewer corruptions** (`Frost.Fewer.ROM.theorem1_fewer`,
`Frost/Fewer/ROM/Theorem.lean`): any honest set `H ∋ h` (any number `c ≤ t − 1` of corrupted
participants, still `n = t`), a forger that controls the network, and a forgery under `h`'s key.
A wrapper with a coin tape plays the other honest participants inside Phase 3's game, and Theorem 1
is averaged over the tape (`theorem1_avg`, which also gives Theorem 1 for randomized forgers). See
[Fewer corruptions in Phase 3](#fewer-corruptions-in-phase-3-frostfewerrom).

**Proved: plain FROST (FROST1, binding factors `ρᵢ = H₁(i, m, B)`) is unforgeable under
one-more discrete log (OMDL), in the random-oracle model, for any threshold `t ≤ n`, with a
trusted dealer** (`Frost.Plain.plainFrost_omdl`, `Frost/Plain/Theorem.lean`) **and with KG20's
PedPoP key generation** (`Frost.Plain.PedPoP.plainFrostPedPoP_omdl`,
`Frost/Plain/PedPoP/Theorem.lean`). KG20 only argue this heuristically; the proof follows
Bellare–Crites–Komlo–Maller–Tessaro–Zhu (CRYPTO 2022) with the local forking lemma of
Bellare–Dai–Li (2019), both formalized here. The forger statically corrupts `t − 1` of the `n`
participants, every other participant is an honest signer with `K` nonce pairs, the forger chooses
the signing set of every request, and the win condition is strong: a valid forgery `(m, R, z)`
counts unless some honest participant answered a request on `m` whose group commitment was `R`
(this implies KG20's "message never signed"). For a forger making `q_H` hash queries and `q_S`
signing requests, with success probability `ε` and `q = q_H + (n + 1) q_S + 1`, the named OMDL
adversary `cached (redBL S e A)` (lazy random oracle, two runs of the forger) solves all
`2nK + 1` challenges with `≤ 2nK` oracle queries with probability `≥ ε (ε / q − 1/|F|) − (2q)²/|F|`.
Under PedPoP the adversary is `cached (redBL S e (toB S e h A Q N))`: `toB` plays one honest
participant `h` with the dealer's polynomial and the other honest ones itself, and extracts the
corrupted secrets by rewinding KeyGen round 1 up to `N` times; with `q₁`, `q₂` hash queries in the
two KeyGen rounds and `q_M`, `q_S` afterwards, `Q = q₁ + d + q₂ + q_M`, `ε` the PedPoP success
probability minus `d Q (1/(N+1) + N/|F|)` and `q = q₁ (1 + d N) + q₂ + q_M + (n + 1) q_S + 1`, the
bound has the same form. See [Phase 4](#phase-4-plain-frost-under-omdl-frostplain).

**Proved: plain FROST is TS-SUF-3u secure under OMDL, with any number `|CS| ≤ t − 1` of static
corruptions** (`Frost.Plain.plainFrost_tsSuf3u`, `Frost.Plain.plainFrost_tsSuf3u_fewer`,
`Frost/Plain/Suf3/`). TS-SUF-3u is BCKMTZ22's TS-SUF-3 with one restriction: an honest member of
the forged request that did not answer counts only if its token there is one it published and has
**not used** for another request (BCKMTZ22 count every published token). It lies between TS-SUF-2
and TS-SUF-3, so the theorem also gives **TS-SUF-2 and the strong win condition with fewer
than `t − 1` corruptions** (`tsSuf2_le_tsSuf3u`, `win_le_tsSuf3u`). A TS-SUF-3u success splits
into two cases, each bounded by a named OMDL reduction via the local fork, plus `q²/|F|` (two
honest records on one message and commitment with different lists) and `nK²/|F|` (a repeated
nonce pair). The case where the forged request has an honest member with an unused published
token that did not answer is handled by a reduction that knows the key and forks at that
member's binding factor. The other case (fewer than `t − |CS|` honest answers) is handled by a
reduction that embeds the `t − |CS|` unknown key dimensions and recovers them from the signers
that answered in both runs. See [Phase 4](#phase-4-plain-frost-under-omdl-frostplain).

**Proved: a variant of FROST-Interactive (KG20 App. A.2) is unforgeable under OMDL, in the
random-oracle model, for any threshold `t ≤ n`, with a trusted dealer** (`Frost.Inter.frostInter_omdl`,
`Frost/Inter/Theorem.lean`) **and with PedPoP key generation**
(`Frost.Inter.PedPoP.frostInterPedPoP_omdl`, `Frost/Inter/PedPoP/Theorem.lean`). This covers
several honest signers, which the Phase 3 model (`n = t`, one honest participant) does not, under
the same strong win condition as Phase 4. The variant differs from Fig. 5 in signing: the binding
hash `H_ρ(m, B)` covers every listed participant's whole tuple `(D, E, A, B)` (Fig. 5 hashes only
`(D, E)`), the other participants' `(A, B)` are taken from `B` rather than from the verified
preprocessing (so their preprocessing and proofs of knowledge do not constrain signing), and the
signer uses any usable tuple of its own that `B` lists. The proof needs the binding (see Phase 5);
Phase 6 proves Fig. 5 itself. For `q_H` hash queries and `q_O` requests to the honest
participants (all preprocessing and signing rounds), `q = q_H + 2n q_O + 1`, the named adversary
`cached (redI S e A)` solves all `2nK + 1` OMDL challenges with `≤ 2nK` queries with probability
`≥ ε (ε / q − 1/|F|) − (2q)²/|F|`; under PedPoP the forger is `toB S e h A Q N` and the bound is
as in Phase 4 with `q = q₁ (1 + d N) + q₂ + q_M + 2n (q_S + 1) + 1`. See
[Phase 5](#phase-5-frost-interactive-for-any-threshold-under-omdl-frostinter).

**Proved: FROST-Interactive as in KG20 Figs. 4–5 is unforgeable under OMDL, in the
random-oracle model, for any threshold `t ≤ n`, with a trusted dealer** (`Frost.Fig5.frostFig5_omdl`,
`Frost/Fig5/Theorem5.lean`) **and with PedPoP key generation**
(`Frost.Fig5.PedPoP.frostFig5PedPoP_omdl`, `Frost/Fig5/PedPoP/Theorem.lean`). Here `H_ρ(m, B)`
hashes only the listed `(D, E)`, the signer uses its next preprocessed tuple, checks every
listed `(D, E)` against that tuple's verified row and takes `(A, B)` from the row. The
modelling choices (serial preprocessing per participant, finite message and group types, and
relaxations that only help the forger: no minimum signing-set size, the key-offset request of the
trusted-dealer game) are listed in Phase 6. For `q_H`
hash queries, `q_O` requests, `π ≥ 1` tuples per batch and `q = q_H + q_O (6π + 2n + 5) + 1`,
the named adversary `cached (red5 S e A)` solves all
`2 q_O (2π + 2) + 1` OMDL challenges with as many queries less one with probability
`≥ ε' (ε' / q − 1/|F|) − (2q)²/|F| − q/|F|`, where `ε' = ε − badHop` and
`badHop = (N² K + n N K + n²)/|F|`, `N = q_H + q_O + 1`, `K = 6π + 2n + 6`. Under PedPoP the
forger is `toB5 S e h A Q N`, `ε` is the PedPoP success probability minus
`d Q (1/(N+1) + N/|F|)` (here `N` is the number of KeyGen reruns, not `badHop`'s `N`), and the
bound has the same form with `q_H = q₁ (1 + d N) + q₂ + q_M` and `q_O = q_S + 1`. See
[Phase 6](#phase-6-frost-interactive-exact-figs-45-any-threshold-under-omdl-frostfig5).

**Proved: the OMDL theorems for FROST-Interactive and for PedPoP key generation hold with any
number `c ≤ t − 1` of static corruptions** (`Frost/Fewer/`): `plainFrostPedPoP_omdl_fewer`,
`frostInter_omdl_fewer`, `frostInterPedPoP_omdl_fewer`, `frostFig5_omdl_fewer` and
`frostFig5PedPoP_omdl_fewer`; plain FROST with a trusted dealer is covered by `Suf3/` above. Each
is a wrapper reduction. A forger corrupting `c` participants, threshold `c + m + 1`, becomes a
forger that corrupts `m` more participants and plays them honestly itself, in KeyGen and in
signing. Under the strong win condition the wrapper wins whenever the forger wins, because its
game has fewer honest records. So the `t − 1` theorem applies to the wrapper, with its query
counts: at most `2n + 2` more hash queries per request and `n` more in KeyGen round 1. Phase 3
(KG20's Theorem 1 model) is extended too (`theorem1_fewer`, above); see
[Fewer corruptions](#fewer-corruptions-frostfewer).

**Sanity checks** (`Complete.lean` in `Frost/ROM/`, `Frost/Plain/`, `Frost/Inter/`,
`Frost/Fig5/`): in every unforgeability game an honest flow passes every check (batch checks,
row and VRF checks, the signing oracles answer), and the honest responses of a signing set of at
least `t` participants aggregate to a valid Schnorr signature. So no game is vacuous through
honest oracles that never answer. For plain FROST the game's signing is also proved equal to the
Phase 2 signing library (`signH_response_eq`).

Known problems in FROST and related proofs (KG20's own gaps, ROS and Drijvers et al., rogue
keys, key bias, identifier and commitment-list checks, adaptive security) and how this
formalization handles each are listed in [`docs/KnownPitfalls.md`](docs/KnownPitfalls.md).

**New to the repository? Start with [`docs/Overview.md`](docs/Overview.md)**: what the repository
contains and where to begin. [`docs/Theorems.md`](docs/Theorems.md) quotes the main statements and
explains every symbol, [`docs/ProofGuide.md`](docs/ProofGuide.md) walks through each proof with
the lemma and file for every step, and [`docs/ReadingLean.md`](docs/ReadingLean.md) explains the
notation and naming conventions. This README is the complete list of claims and restrictions.

The step-by-step map from the paper to Lean is in [`docs/PaperMap.md`](docs/PaperMap.md); the
working notes of each phase are the `PLAN*.md` files.

## Build

```
lake exe cache get     # Mathlib cache (first build only)
lake build             # library, test vectors and axiom audit
python3 scripts/gen_docs.py --check   # generated docs and quoted statements are current
```

The documentation in `docs/` is also built into a site for GitHub Pages with mdBook (`book.toml`,
`.github/workflows/docs.yml`; see [`docs/README.md`](docs/README.md)).

Lean `v4.36.0`, VCVio `v4.36.0`. The first build compiles the VCVio modules used (about 2 min).

## What is proved

### Building blocks
* **Shamir** (`Frost/Shamir/`):
  * `sum_lagrangeAtZero_mul_evalCoeffs`: any `t` shares reconstruct `f(0)`;
  * `eq_of_evalCoeffs_eq`: a polynomial of degree below `t` is determined by `t` points;
  * `evalCoeffs_sum`: shares add, which is how Pedersen's DKG combines the dealers.
* **Feldman VSS** (`Frost/Feldman/Commitment.lean`):
  * `shareValid_iff`: against any commitment, a share passes the check iff it lies on the
    committed polynomial;
  * `commit_injective`: commitments are binding;
  * `sum_lagrangeAtZero_smul_evalExp`: interpolation in the exponent works for arbitrary
    commitments.
* **Proof of knowledge of `aᵢ₀`** (`Frost/PoK/`):
  * completeness and special soundness;
  * `sigma_verify_iff`: the FROST check is VCVio's Schnorr Σ-protocol, giving perfect HVZK
    (`sigma_hvzk`);
  * `replay_prob_le`: a single-shot bound — a fixed transcript passes a fresh challenge with
    probability ≤ `1/|F|`;
  * `pok_knowledgeExtraction`: random-oracle extraction for a statement **fixed in advance**
    (VCVio's forking extractor).
  * `adaptiveExtract_success_of_acceptance` (`Frost/PoK/Adaptive.lean`): random-oracle extraction
    for a statement a standalone prover **chooses adaptively**. FROST hashes `φ` into the
    challenge, so forking replays it. With probability at least `acc · (acc / (Q + 1) - 1/|F|)`
    (truncated subtraction: vacuous when `acc/(Q+1) ≤ 1/|F|`), the extractor returns one of the
    prover's possible accepted transcripts together with the discrete log of **that
    transcript's** `φ`. The transcript is the first fork branch, conditioned on the fork
    succeeding, so it is not distributed like a plain run.

### The protocol (`Frost/DKG/`)
* `Party.lean`: Fig. 1 as one participant's algorithm.
* `Execution.lean`: executions against a **static, rushing** adversary. Consistent broadcast,
  private authenticated channels, identification, reliable delivery and abort-on-misbehaviour
  are part of the model (T1–T8). As in Fig. 1, honest participants send their Round-2 shares
  only after their own Round-1 checks pass.
* `Correctness.lean`: the exact outputs of an all-honest run, and reconstruction of the secret.

### Guarantees against any adversary (`Properties.lean`)
These hold for every hash function and **any** number of corruptions:
* `agreement`: participants that finish agree on `Y` and all `Yⱼ`. This holds by construction
  from consistent broadcast.
* `verificationShare_eq`: an honest participant's public share is `sⱼ • g` in everyone's table.
* `sum_lagrange_verificationShares`: any `t` public shares interpolate to `Y`.
* `no_false_blame`: an abort never blames an honest participant.
* `round1_abort_agreement`: honest participants abort in Round 1 together.
* `committed_secret`: there is a unique committed polynomial `A` with `Y = A(0) • g`, and every
  honest participant that finishes holds `A(pt i)`.
* `honest_shares_reconstruct`, `succeeded_honest_reconstruct`: honest participants' actual
  outputs reconstruct `dlog Y`. When every honest participant finishes and at least `t` are
  honest, they jointly hold the key.

### Secrecy (`Secrecy.lean`, `SimKeyGen.lean`)
* `keyGen_secrecy`: take any static adversary corrupting fewer than `t` participants, whose
  strategy may depend arbitrarily on the random oracle, and any honest participant `h`. The
  adversary's **entire view** of the real execution, with `h`'s secret `x`, is distributed
  **exactly** as the explicit simulator `keyGenSimulator` run on `ω = g^x`. The view is the
  oracle, the honest broadcasts, and the shares sent to corrupted participants.
* The simulator is the paper's App. A.1 `SimKeyGen` (`simGame`), including programming the
  oracle at `(h, Φ, ω, R)`. The theorem names this fixed simulator, because a statement
  "there exists a simulator" would be trivially true.
* `realGameC_evalDistEq_simGameC`: the same equality, jointly with the other honest
  participants' coins.
* **Oracle model.** The random oracle is a uniformly random function, given to the adversary
  in full. This is information-theoretic, not the query-based model of KG20's proof:
  * the simulation is perfect only because there is no "queried before" event to bound;
  * neither the simulator nor the reduction is efficient;
  * forking, needed for extraction, cannot be expressed in this model.
* `outcome_eq_publicOutcome`, `realGame_outcome_eq`: an honest participant's abort or success,
  and whom it blames, is a function of the adversary's view, so the adversary learns nothing
  more from it.
* `realView_evalDistEq_simView`: the oracle-free core of the simulation, for one participant.
  `shares_evalDistEq` gives Shamir privacy.

### Reduction pieces and rogue keys (`Reduction.lean`)
* `extractDLog_correct` (App. A, Eq. 2) and `dlog_groupKey_of_forgeries` (Alg. 3).
* `simGameC_support`: on every run of the simulated KeyGen, `ω` is embedded in the group key, and
  the other honest participants' contributions are commitments to coins the reduction holds.
* `extraction_real_evalDistEq_sim`: any extractor behaves identically on the real and the
  simulated KeyGen.
* `reduction_success`: the reduction `C(ω)` outputs `dlog ω` whenever its extraction stage
  returns the corrupted participants' `aₗ₀` and `dlog Y`, for any `n`. It is a correctness
  statement *conditional on* extraction, and the extraction stage is an arbitrary, unbounded
  computation.
* `rogueKey_fixes_groupKey`: without proofs of knowledge, one corrupted participant fixes `Y`.
* `rogueKey_witness_reveals`: a witness for a rogue key yields the discrete log of the other
  participants' combined key (the honest participants' key when one participant is corrupted).

### Phase 3: the query-based random-oracle model (`Frost/ROM/`, plan in [`PLAN-ROM.md`](PLAN-ROM.md))
* `gameComp`: the adversary-view part of KeyGen (Round 1 and the honest shares released to the
  adversary) as a VCVio oracle computation. Every hash, including the adversary's, is a query to
  a lazily sampled random oracle; this is the model in which forking can be expressed.
  Corrupted Round-2 shares and honest outputs are not run, since the view does not depend on
  them.
* `eval_gameComp`: against a fixed table, the adversary's output is its final stage on the
  whole-function `Execution` views.
* `keyGen_secrecy_ROM`: for every query-based, static, deterministic adversary corrupting fewer
  than `t` participants, its output in the real lazy-ROM KeyGen is distributed exactly as against
  KG20's `SimKeyGen`. The comparison is still with the **whole-table** simulator
  (`keyGenSimulator`, not efficient), so this is a corollary of `keyGen_secrecy` via VCVio's
  lazy-equals-eager theorem. No query-level simulator and no `q_H/|G|` bad event are proved.
* `keyGen_extraction` (`Extraction.lean`, R3 first half): KeyGen Round 1 against a query-based
  deterministic adversary is a Fiat–Shamir prover for a corrupted participant `c`'s proof
  (`keyGenProver`). The adaptive extractor returns, with probability at least
  `acc · (acc / (Q + 1) - 1/|F|)`, a trace of that prover whose transcript for `c` is accepted,
  together with the discrete log of `c`'s `φ_{c0}`. One participant at a time, with the honest
  participants run honestly (not simulated); the query bound `Q ≥ n + q_A` is a hypothesis.
* **Key-only unforgeability, end to end** (`KeyOnly.lean`). All participants run KeyGen
  Round 1 honestly; the adversary sees every broadcast, corrupts nobody, makes no signing
  queries, and must output a signature valid under the group key `Y`. One random oracle answers
  both the KeyGen proof hashes and the signature challenges.
  * `keyOnly_eq_schnorr`: the adversary's advantage **equals** the EUF-CMA advantage of the
    named `reduction` against Schnorr signatures. The reduction embeds the Schnorr key `ω` as
    one participant's constant term, gets that participant's KeyGen proof from **one** signing
    query, and converts a forgery under `Y = ω + K • g` into `(R, z - c K)` under `ω`.
  * `keyOnly_dlog`: with `q_H = n + q_A + 1` (`reduction_queryBound`), the named solver
    `dlogSolver` (VCVio's Schnorr forking reduction applied to `reduction`) computes discrete
    logs with probability at least `ε (ε / (q_H + 1) - 1/|F|)`, where `ε` is the advantage
    minus `(1 + q_H)/|F|`. The bound is vacuous when the advantage is at most `(1 + q_H)/|F|`
    (truncated subtraction). No running time is claimed; the solver forks, running the
    adversary twice.
  * Both hold for each choice of the participant `h` whose key the reduction embeds; `h` only
    fixes the order in which the experiment samples participants.
* **Efficient KeyGen simulator** (`SimKeyGen.lean`, R3 second half). `keyGen_secrecy_ROM_lazy`:
  the real lazy-ROM KeyGen equals KG20's `SimKeyGen` that programs the lazy oracle at the single
  point `(h, Φ, ω, R)`. Exact: no adversary stage precedes the honest broadcast, so the point is
  fresh.
* **FROST-Interactive and its EUF-CMA game** (`Interactive.lean`). KG20 Figs. 4–5 (VRF-based
  `ρ`, batched proofs of knowledge with `H₃`/`H₄`), with `n = t`, one honest participant, a
  stage-structured deterministic forger acting as aggregator, and one tagged random oracle.
* **Signing simulation (R5)**, `realGame_le_sim` (`SignHops*.lean`): the forger's winning
  probability in the real game is at most the probability that, in the game where the honest
  participant signs **without its secret share** (KG20 Algorithm 4: `D = z̄•g − c̄•Yₕ`,
  `H₂(R, Y, m) := c̄/λₕ` programmed at round 1, `zₕ = z̄ + eρₕ`), the forger wins or a
  *programming collision* happens. Four hops, each proved with VCVio's stateful-handler tools
  (passive extension, two deferred-sampling intertwinings, identical-until-bad). In this game
  KeyGen is still real, and the corrupted VRF keys used to compute `R` are discrete
  logarithms; R4 replaces them by extraction.
* **Finding (KG20 proof gap).** KG20 says programming `H₂(R, Y, m)` "always succeeds because A can
  always compute R before F can". After querying `H_ρ(m, B)` the forger knows every term of `R`
  except `ρₜEₜ = (aₜ + bₜ h)eₜ•g`, a CDH value of public points. So the collision probability is
  not bounded by DL alone as the paper argues: it splits into an information-theoretic part and a
  CDH part, and the formal statement bounds the latter by CDH (`cdhTerm`). Whether DL alone
  suffices is open; what is shown is that the paper's argument does not cover this term.
* **Rewinding with retries (R4).** `RetryFork.lean`, `SeedRO.lean`, `Extract.lean`:
  a seeded lazy random oracle, a generic extractor that reruns a stage from the fork point up to
  `N` times (`prEvent_extractOne_fail_le`: failure ≤ `Q(1/(N+1) + N/|F|)`; `extractOne_spec`: a
  returned rerun proves the same target). `KGExtract.lean`: the corrupted participants' KeyGen
  secrets (`kgExtract_correct`, `kgExtract_fail_le`). `Blocks.lean`: the game with KeyGen
  round 1 and preprocessing batches as single blocks (`simulateQ_toCompB`).
* **Extraction (R4), done.** `PrepExtract*.lean`, `PrepBinding.lean`: VRF-key extraction from
  the batched proofs, with `H₃` binding and a copy-resistant extractor (finding: a forger copying
  the honest batch breaks the textbook formula; the extractor checks candidates).
  `GExt*.lean`, `Extract0.lean`, `DLGame.lean`, `DLKeyGen.lean`: the extraction game, its
  projection onto the programmed simulator, substitution of extracted keys (`ext_le_extK`), and the
  honest KeyGen simulated from a DL challenge `ω` (`extK0_eq_W`).
* **DL reduction (R6), done.** `Mirror.lean`, `Couple.lean` (a coupling calculus for running the
  game against an external lazy oracle), `DLRed.lean`, `DLForge.lean`, `SchnorrAdapter.lean`,
  `DLFinal.lean`, `DLQuery.lean`: the game is mirrored into a Schnorr EUF-CMA adversary with **no**
  signing queries; `W_dlog_bounded` applies VCVio's `Schnorr.signature_euf_cma`. The hash-query
  budget `qB` is derived from per-stage forger bounds (`Forger.Bounded`).
* **Statistics, done.** `Hazard2.lean`, `CacheStats.lean`, `PrepStats.lean`, `KGStats.lean`,
  `ExtStats.lean`: `ext_bad_le` bounds extraction failure, failed batch programming and `H₃`
  collisions by `statW` (needs `π > 0` and seed length `Q ≥ 2 qA + 2 d + 4`).
* **CDH reduction, done.** `StopCouple.lean`, `CDHGame.lean`, `CDHFrame.lean`, `CDHMain.lean`:
  a programming collision is a collision at some session `k`; the reduction embeds the CDH
  challenge into the tuple that becomes slot `k` (re-randomized per batch), stops at session `k`,
  and outputs a uniformly chosen guess `R' − R_known` (`colK_le_cdh`, `bad_le_cdh`).
* **Theorem 1.** `Chain.lean` (`real_le_chain`), `Theorem1.lean` (`theorem1_dl`),
  `Theorem1Final.lean` (`theorem1`).
* **The reductions compute no discrete logarithm** (`DlogFree.lean`, `Theorem1DlogFree.lean`).
  `theorem1` names its solvers through `bodyB S h hg …` and `cdhAdv S h hg …`, which mention the
  generator hypothesis `hg` (so, syntactically, `IsGenerator.dlog`) in a signing-round-1 handler
  of the simulator. That handler is only run on the KeyGen and preprocessing blocks, which never
  send a signing request (`isQueryBoundP_kgSeg_sign1`, `isQueryBoundP_prepSeg_sign1`), so
  `bodyB_eq_bodyB0` and `cdhAdv_eq_cdhAdv0` replace both by definitions that do not take `hg`,
  and `theorem1_dlogFree` restates Theorem 1 with them.
* **Restrictions of the model** (beyond `n = t` and one honest participant): KeyGen runs first and
  once; each preprocessing batch is one block (`Forger.loop`: `prep1`, the forger's round 1,
  `prep2`, its round 2, `prep3`, with no other request in between), which is what makes block
  rewinding simple; signing sessions may interleave freely. The forger is deterministic (its
  stages are oracle computations without coins); a randomized forger is a family of
  deterministic ones, and `Frost.Fewer.ROM.theorem1_avg` (`Frost/Fewer/ROM/Average.lean`) averages
  Theorem 1 over its coins (convexity of `ε ↦ ε (ε/(qB+1) − 1/|F|)`), with reductions that draw
  the coins first. The win condition is KG20's: the message was never submitted to signing round 1.

### Phase 4: plain FROST under OMDL (`Frost/Plain/`)
* **Model** (`Game.lean`): KG20 Figs. 2–3 with `ρₗ = H₁(ℓ, m, B)`, `R = ∑_{ℓ ∈ S} (Dₗ + ρₗ Eₗ)`,
  `c = H₂(R, Y, m)`, `zᵢ = dᵢⱼ + eᵢⱼ ρᵢ + λᵢ,S sᵢ c`. `n` participants, threshold `t = d + 1`; a
  trusted dealer shares a uniform polynomial of degree `≤ d`. The forger statically corrupts the
  `d` participants `e` (an injection `Fin d ↪ Fin n`), gets their shares and every verification
  share, and is the aggregator; every other participant is honest. A commitment list
  `B : Fin n → Option (G × G)` fixes the signing set `S` of each request. Honest participant `i`
  publishes its `K` nonce pairs in batches of `π`, and answers `sign i m B` only if `B i` is one
  of its published, unused pairs and every listed commitment is non-zero. The forger (an oracle
  computation with an explicit random tape) wins with a valid forgery `(m, R, z)` unless an honest
  participant answered a request on `m` with group commitment `R` (`Win`, `realGame`). An extra
  request `setOff Δ δ`, used by the PedPoP reduction, lets the forger fix before signing a known
  offset of the key (`Y + Δ • g`) and of each honest share (`sᵢ + δ i`); the theorem covers
  forgers that use it, and a forger that never does plays the game above.
* **Assumption** (`OMDL.lean`): `omdlExp`, the standard OMDL experiment (`k + 1` challenges, every
  oracle query counted). `omdlExp_cached`: a cache in front of the oracle makes the count the
  number of distinct points.
* **Local forking lemma** (`Eager.lean`): a computation is run against a fixed function `H`
  (`runH`); `localFork` (Bellare–Dai–Li): rerunning with *only* the answer at the target point
  resampled succeeds twice, on the same target with distinct answers, with probability
  `≥ acc (acc/q − 1/|F|)`. Also `birthday`, `crossCollision` (collisions across the two runs) and
  `lazy_eq_eager`. The *local* fork is needed: with the standard fork, a nonce pair reused after the
  fork with the same binding factor but a fresh challenge breaks the OMDL query count.
* **Reduction** (`Reduction.lean`, `Lazy.lean`, `Analysis.lean`): `redBL` uses the first challenge
  `X` as the group key and draws the corrupted shares `σ`; every honest share is then an affine
  function of `log X` (Lagrange interpolation through `0` and the corrupted points, `shareF`), and
  its image `shareG X σ i` is computable from `X`. The other challenges are the nonce commitments
  `(Dᵢⱼ, Eᵢⱼ)` of every participant. Each signing request costs one discrete-log query at
  `Dᵢⱼ + ρ Eᵢⱼ + (λᵢ,S c) • shareG X σ i`. The reduction samples the oracle lazily, reruns the
  forger with the forgery's hash answer replaced, extracts `log X` from the two forgeries, and
  solves every pair, querying `Eᵢⱼ` (and `Dᵢⱼ`) only when the runs gave fewer than two independent
  equations. `outB_good`: on a successful local fork without cross collisions it outputs every
  logarithm with at most `2nK` distinct queries; `polyB_bijective`, `secrets_evalDistEq`: its
  draws give a uniform dealer polynomial and uniform nonces. `redBL_sim` relates the lazy reduction
  to the eager analysis.
* **Theorem** (`Theorem.lean`): `plainFrost_omdl`, as above.
* **PedPoP key generation** (`PedPoP/`):
  * *Game* (`Game.lean`, `ppGame`): KG20 Fig. 1 then FROST1 signing. Every honest participant `i`
    broadcasts `(commit aᵢ, (kᵢ • g, kᵢ + aᵢ₀ cᵢ))` with `cᵢ = H(i, aᵢ₀ • g, kᵢ • g)`; the rushing
    forger answers with the corrupted broadcasts (`kg1`); the honest participants check every
    corrupted proof, send their shares to the corrupted participants, receive the corrupted shares
    (`kg2`, also rushing) and check them against the commitments; any failed check ends the game.
    Then `Y = ∑ₗ φₗ₀`, `sᵢ = ∑ₗ fₗ(i)`, and signing is as above (`main`). One random oracle on the
    tagged domain of KeyGen proofs and signing hashes.
  * *Reduction* (`Red.lean`, `toB`): a trusted-dealer forger. A designated honest participant `h`
    holds the dealer's polynomial: its commitment is interpolated in the exponent from `Y` and the
    corrupted shares (KG20 App. A.1). The other honest participants are played by the reduction
    with polynomials from its tape. All honest proofs are programmed into the KeyGen oracle (`h`'s
    simulated as `H(h, Y, μ • g − c • Y) := c`). KeyGen proof queries are answered from a seed on the
    tape (`Seed.lean`); KeyGen round 1 is rewound from the position of each corrupted proof's
    challenge with up to `N` fresh rerun seeds (the rewinding of Phase 3's `Extract.lean`). The
    offsets are the sum of every secret except `h`'s (`Δ`) and every share of `i` except `h`'s
    (`δ i`).
  * *Analysis*: `bWin_of_pp` (`Crux.lean`): with correct extraction the reduction replays the
    PedPoP run exactly; `prEvent_extFail_le` (`Ext.lean`): extraction fails with probability at
    most `d Q (1/(N+1) + N/|F|)`; `program_evalDistEq`, `innerK_eq`, `ppGame_le` (`Hop.lean`):
    programming the honest proofs, simulating `h`'s and seeding are exact, so the PedPoP success is
    at most the reduction's success plus that loss.
  * *Theorem* (`Theorem.lean`): `plainFrostPedPoP_omdl`, as above.
* **TS-SUF-3u, and any number of corruptions** (`Suf3/`). The game of `Game.lean` with `c`
  corrupted participants and threshold `c + m + 1`, won by a TS-SUF-3u forgery (`WinSUF3u`:
  BCKMTZ22's `tf₃` with tokens counted only while unused, `trivLRu`).
  * *Split* (`split4`): a TS-SUF-3u forgery is accepted in case A (the honest records on its
    message and commitment have distinct signers, at most `m` = `t − |CS| − 1`, `WinA`) or case B
    (a first honest record on its message and commitment lists an honest member `j*` with an
    unused published pair that did not answer, `pickB`), or two honest records on one message and
    commitment have different lists (`RColl`, at most `q²/|F|` by resampling the later list's
    binding factor, `rColl_le`), or one participant answered a request twice (needs a repeated
    nonce pair, at most `nK²/|F|`, `dup_le`). With `t − 1` corruptions case A is the strong win
    condition, so `plainFrost_tsSuf3u` uses `plainFrost_omdl` for it (`win3u_split`).
  * *Case B* (`RedB.lean`, `LazyB.lean`, `outBB_good`): the reduction draws the dealer's polynomial
    itself; the challenges are the nonce pairs (and an unused `X`); each answer costs one query at
    `D + ρ E`. It forks at `H₁(j*, m*, B*)`: only `ρ_{j*}` changes, so the two forgeries give
    `log E` of `j*`'s pair, unused in the first run, saving one query (`card_leB`).
  * *Case A* (`RedA.lean`, `GoodA.lean`, `LazyA.lean`, `outBA_good`): the challenges are `X`, the
    nonce pairs and the shares of `m` honest anchors (`e'` extends `e`); every share is computable
    in the exponent. After the fork at `H₂`, a signer that answered the forged request in both runs
    reveals its share (`dShare_eq`); the reduction queries further anchors' shares until it knows
    the polynomial at `c + m + 1` points and interpolates (`recon_eq`). At most `2nK + m` queries
    (`card_leA`).
  * *Theorems*: `plainFrost_tsSuf3u` (`t − 1` corruptions) and `plainFrost_tsSuf3u_fewer` (any
    `c ≤ t − 1`); corollaries `tsSuf2_le_tsSuf3u`, `win_le_tsSuf3u`.
  * *Not proved*: BCKMTZ22's TS-SUF-3 itself. When the unanswered member's token was used for
    another request after the fork point in both runs, its two answers already determine the pair
    and the fork's equation is redundant; neither reduction above stays within the query budget.
* **Limitations** (from the reviews of this phase):
  * static corruption; `plainFrost_omdl` and `plainFrostPedPoP_omdl` are stated for exactly
    `t − 1` corrupted participants; `plainFrost_tsSuf3u_fewer` and
    `plainFrostPedPoP_omdl_fewer` (`Frost/Fewer/`) hold for any number;
  * the strong win condition is defined here directly. `Hierarchy.lean` formalizes BCKMTZ22's
    TS-SUF-k triviality predicates (taken from the restatement in arXiv 2610.02805, Fig. 1 and
    Table 1, as the original was not accessible) for this game and proves that **TS-SUF-2 is
    exactly `Win` when `|C| = t − 1`** (`winSUF2_iff`, `plainFrost_tsSuf2`): with `t − 1`
    corruptions one honest answer makes a forgery trivial. TS-SUF-3u and TS-SUF-2 with fewer
    corruptions are proved in `Suf3/` (above); TS-SUF-3 itself is not;
  * query complexity of the reduction (`Cost.lean`, `core_bound`): `core` runs the forger twice and
    makes at most `2 (q_H + (n + 1) q_S) + 1` hash queries and `2 q_S + 2nK` discrete-log queries
    (before the cache);
  * honest signers do not check `|S| ≥ t` (a smaller signing set only helps the forger);
  * hash domains are finite (`Fintype` or `Finite` instances on `G` and `M`; a theorem asks for
    `Fintype` only where its statement needs one), as the analysis draws the oracle eagerly;
    the KeyGen proof hash leaves out the context string `Φ`, a constant of the setup; the PedPoP
    theorem needs an element of `M` (`Inhabited M`) for the reduction's dummy output;
  * nonces are drawn from `F`, not `F*`: a zero nonce only makes the honest participant refuse that
    pair;
  * no running-time statement; the trusted-dealer reduction runs the forger twice plus `O(nK)`
    work, and under PedPoP each of the two runs also reruns KeyGen round 1 up to `d N` times;
  * PedPoP bound tightness: the extraction loss `d Q (1/(N+1) + N/|F|)` is additive, so the bound is
    useful only for `N` around `d Q / ε`; since `q` grows with `q₁ d N`, the OMDL advantage is then
    of order `ε³` over a polynomial rather than `ε²`. The seed length `Q` covers the whole run
    (needed to replace the oracle by the seed), although only KeyGen round 1 is rewound;
  * PedPoP model: one KeyGen session (so leaving out the context string `Φ`, which separates
    sessions, is harmless); honest participants do not recheck each other's proofs (they always
    pass); no broadcast equivocation or complaint/disqualification phase is modelled, a failed
    check ends the game;
  * forgers get their randomness on an explicit tape (`Tape`, `gen`), not from a coin oracle; this
    loses no generality and is what makes rewinding possible;
  * `h`'s commitment in `toB` is computed with Phase 1's `Sim.simCommit`, whose interpolation
    matrix is defined as a classical inverse (`LinearEquiv.ofBijective`); it is a fixed public
    matrix of Lagrange coefficients, so the step is efficient, but the Lean definition does not
    spell out the algorithm (likewise the Mathlib Lagrange basis in `shareG`);
  * the `setOff` request makes `plainFrost_omdl` a statement about a larger class of forgers (the
    offsets need not even come from a polynomial); `oaGame_noOff` shows that a forger never using it
    keeps the offsets at zero, so it plays the standard game;
  * the discrete-log oracle answers `0` off the subgroup generated by `g` (`dlogOf`), so for a group
    larger than `⟨g⟩` it also reveals subgroup membership; for prime-order groups (`G = ⟨g⟩`) it is
    the standard oracle;
  * the OMDL instance has `2nK + 1` challenges, including the corrupted participants' unused pairs
    (each solved with two queries); `2(n − d)K + 1` would suffice. The `(n + 1)` per signing request
    in `q` over-counts `|S| + 1`. If `π` does not divide `K` the last `K mod π` pairs are never
    published, and `π = 0` gives a game without signing.

### Phase 2: signing (`Frost/Sign/`, plan in [`PLAN-Signing.md`](PLAN-Signing.md))
* `Protocol.lean`: Fig. 3 and the signer state of Fig. 2. `preprocess` (Fig. 2 sampling) is in
  `Nonce.lean`.
  * Signer side: `selectPair` (the signer's checks and nonce selection) and `signShare`.
  * Aggregator side: `ShareOk` and `aggregate`.
  * Shared values: `bindingFactor`, `groupCommitment`, `challenge`, `lam`.
* **Correctness (G1, G2).**
  * `honest_signing_valid`: if at least `t` honest signers holding shares of a
    degree-below-`t` polynomial answer the request (`signShare` succeeds for each), the
    aggregate is a valid Schnorr signature. `selectPair_isOk` says when a signer answers.
  * `keyGen_sign_valid`: after **any** KeyGen execution, with `g` a generator, at least `t`
    honest finishers signing together produce a signature valid under the KeyGen group key.
* **Aggregation (G3, G4).**
  * `aggregate_valid`, `keyGen_aggregate_valid`: an honest aggregator facing malicious signers
    never outputs an invalid signature, **whatever the signers send**, provided it selected at
    least `t` distinct signers as Fig. 3.1 requires. `aggregate` itself does not check this.
    The proof uses only the KeyGen fact that the `Yⱼ` interpolate to `Y`. (A *malicious*
    aggregator is a different setting; see "not proved".)
  * `shareOk_honest`, `shareOk_iff`: an honest share always passes, and exactly one value
    passes, namely the one fixed by public data.
  * `aggregate_not_blame_honest`, `keyGen_not_blame_honest`: an honest signer is never
    blamed, also directly after any KeyGen execution.
* **Nonce safety against a malicious aggregator (G5).**
  * `usedPairs_nodup`: over any request sequence, an honest signer uses each preprocessed pair
    at most once, given no repeated pair.
  * `preprocess_not_nodup_prob_le`, `preprocess_reuse_prob_le`: Fig. 2 preprocessing repeats a
    pair with probability at most `π²/|F|²`. So for any request sequence, even one chosen from
    the pairs themselves, the signer reuses a nonce **pair** with probability at most `π²/|F|²`
    (a repeated single nonce with a different partner is not covered).
  * `reuse_rejected`: with `g` a generator and no repeated pair, a used commitment is refused
    in any later request.
  * `nonce_reuse_reveals_share`: the leak that deletion prevents. Three shares under one pair,
    in general position (a nonzero determinant), determine `sᵢ`, even across different
    signing sets.
* **Binding (G6).** `commitment_unpredictable`, `entryCommitment_unpredictable` (stated for the
  protocol's `entryCommitment`) and `crossSession_prob_le` are single-shot `1/|F|` bounds for
  one fresh binding factor `ρ`, with the challenge fixed in advance. They do not cover a challenge that depends on `ρ` (as `H₂(R, …)` does), nor
  adversaries that try many `(m, B)`.
* **Signer simulation (G7).** `realSigner_evalDistEq_simSigner` is the paper's App. A.2
  simulator:
  * it publishes `D = g^{z̄} Yᵢ^{-c̄}`, with `Yᵢ` the signer's verification share, and an
    honest `E`, then answers `z̄ + e ρ` for **any** later `ρ`;
  * this is distributed exactly as the honest signer, from `Yᵢ` alone;
  * the challenge `c̄` is fixed in advance, and programming `H₂` to match it (which needs a
    query-based oracle) is not covered;
  * it covers **one** simulated honest signer, as in KG20's `n = t` proof. With `n > t`,
    several honest signers per session would need to be simulated, and their independently
    fixed challenges would clash.

### Interface and tests
* `Interface.lean`: `keyGen_guarantee` bundles the deterministic KeyGen facts. Phase 2 uses the
  underlying theorems directly.
* `Tests/Vectors.lean`: a 2-of-3 run over `ZMod 101` evaluated by the kernel. It also shows a
  cheating dealer causing a Round-2 abort for one honest participant while another finishes.
* `Tests/SignVectors.lean`: KeyGen → Sign → Verify over `ZMod 101` with `#guard` (compiled
  evaluation; Lagrange coefficients need field inverses, which the kernel does not reduce). It
  also checks:
  * non-degenerate keys;
  * a cheating signer being blamed;
  * shares not transferring to another message;
  * the pair deleted in the state `signShare` returns, and the same request then refused;
  * non-signers and identity commitments refused.
* `Tests/Instances.lean`: the main unforgeability theorems (`plainFrost_omdl`, `frostInter_omdl`,
  `frostFig5_omdl`, `plainFrostPedPoP_omdl`, `theorem1_dlogFree`) applied to the toy setup
  (`ZMod 101`, three participants) and a forger that asks nothing. Every instance argument and
  hypothesis is supplied, so the hypotheses of these theorems can be met together.
* `Tests/AxiomAudit.lean`:
  * `#assert_axioms` on every headline theorem, by name;
  * `#assert_all_axioms Frost`: the same check on every declaration of every `Frost` module, so a
    theorem missing from the list is audited too;
  * `#assert_no_dlog`: the named reductions of every phase (the DL, CDH and OMDL adversaries and
    the fewer-corruption wrappers) are not built from `dlogOf`, `IsGenerator.dlog`, the generator
    hypothesis or a generic classical inverse, and no definition inside them uses a classical
    choice operator directly. The two reviewed exceptions are `Sim.interp` (the inverse of the
    public evaluation map, a fixed matrix of Lagrange coefficients) and `domList` (the points of
    a finite random-oracle cache as a list, in an arbitrary order, from which the CDH adversary
    picks a uniform entry). An adversary in the DL, CDH and OMDL experiments is any Lean
    function, so this is what makes "the named adversary succeeds" meaningful without a cost
    model. It is a check on what the definitions are built from, not a running-time bound.

### Phase 5: FROST-Interactive for any threshold under OMDL (`Frost/Inter/`)
* **Model** (`Game.lean`): KG20 Figs. 4–5, with these changes in Fig. 5 signing (all but the
  last only help the forger):
  * the signer's list `B` carries the whole tuples `(D, E, A, B)` and `H_ρ(m, B)` hashes all of
    them, where Fig. 5 hashes only `(D, E)`;
  * the other listed participants' `(Aₗ, Bₗ)` (and `(Dₗ, Eₗ)`) come from `B` and are not matched
    to any verified preprocessing row, so other participants' preprocessing and proofs of
    knowledge do not constrain signing; preprocessing only gates the signer's own tuples;
  * the signer checks every listed `D, E` non-zero but not the other participants' `A, B`;
  * the signer uses whichever usable, unused tuple of its own `B` lists (Fig. 5: the next one);
  * no minimum signing-set size;
  * added: the signer checks that its own tuple is non-zero (the proof uses `b ≠ 0`).

  The OMDL proof needs the binding:
  with Fig. 5's hash, a batch preprocessed after the fork can pair the same honest tuple with
  different corrupted VRF keys in the two runs. That gives the same `ρᵢ` but a different `R` and
  `c`, so a third discrete-log query for that tuple. Phase 6 proves the paper's version, with a
  different reduction. Each honest participant has `K` tuples
  `(D, E, A, B) = (d, e, a, b) • g`. Preprocessing: `prep1 i` takes the next `π` tuples with proof
  nonces and answers `Kᵢ = H₃(batch)`; `prep2 i Ks` answers the tuples and the responses
  `J = k + (a, b) cᵢ` with `Φ = H₃(K₁, …, Kₙ)`, `cᵢ = H₄(i, Φ)`; `prep3 i LJ` checks every other
  participant's batch (non-zero tuples, recomputed batch hashing to its round-1 value) and on
  success makes the batch usable. Signing: `sign1 i m B` (`B` lists the tuples of the signing set)
  checks that `B i` is a usable, unused tuple of `i`, that every listed `D, E` and its own tuple
  are non-zero, opens session `(i, j)` (`sign1` does not return `j`; the forger computes it from
  the deterministic tuple order) and answers `ρᵢ = a + b H_ρ(m, B)`; `sign2 i j ρs` checks every other listed
  participant's `ρₗ • g = Aₗ + H_ρ(m, B) Bₗ`, computes `R = ∑ (Dₗ + ρₗ Eₗ)`, `c = H₂(R, Y, m)` and
  answers `z = d + e ρᵢ + λᵢ,S sᵢ c`. The signer checks every listed `D, E` and its own tuple are
  non-zero. Trusted dealer, `t − 1` static corruptions, forger as aggregator and network, serial
  preprocessing per participant, strong win condition `WinI`, key-offset request as in Phase 4
  (only the first request counts, and only before the first completed `sign2`). `H₃` on a batch
  and `H₃` on the round-1 values are separate tagged domains (one `H₃` in the paper).
* **Reduction** (`Reduction.lean`, `Core.lean`): as in Phase 4, with the nonce commitments
  `(Dᵢⱼ, Eᵢⱼ)` from the OMDL challenges, while the reduction draws the VRF keys `(aᵢⱼ, bᵢⱼ)` and
  the proof nonces itself, so it runs preprocessing honestly and computes every `ρᵢ`. The proofs
  of knowledge of the VRF keys are modelled but not used by this proof. One
  discrete-log query per completed session; local fork at the forgery's `H₂` point.
* **Key step** (`Analysis.lean`, `outBI_good`): two records of the same tuple with the same `ρ`
  share their query point: `b ≠ 0` (the honest signer checks its own tuple is non-zero), so the
  `H_ρ` answers agree, hence (no cross collision) the same `(m, B)`; the VRF check fixes every other
  `ρₗ` (`gR_congr`), so the same `R`; and the forgery's point is not a record's, so the same `c`.
* **PedPoP** (`PedPoP/`): the Phase 4 PedPoP development ported to this signing protocol (the
  KeyGen part is shared). The forger's signing phase has the five requests without the key offset.
* **Limitations**: those of Phase 4 (static corruption of exactly `t − 1`, extended to any number
  in `Frost/Fewer/`; one KeyGen session,
  finite domains, no running time). The model sends every message through the forger, which may
  show different honest participants different round-1 values; the honest participants' batch
  checks are those of Fig. 4. Each request is counted as `2n` hash queries in `q` (the batch check
  of `prep3` makes `2(n − 1)`). The OMDL instance has `2nK + 1` challenges, set by the tuple cap
  `K` (`prep1` refuses beyond it), including the corrupted participants' unused tuples.

### Phase 6: FROST-Interactive, exact Figs. 4–5, any threshold, under OMDL (`Frost/Fig5/`)
* **Model** (`Game.lean`, G0): Figs. 4–5 as read in `Frost/ROM/Interactive.lean`. One random
  oracle on the tagged domain (`H_ρ(m, B)` with `B` listing the `(D, E)` of the signing set,
  `H₂`, `H₃` on a batch and on the round-1 values, `H₄`). `prep1 i` samples a batch of `π`
  tuples `(d, e, a, b)` with proof nonces and answers `Kᵢ = H₃(batch)`; `prep2` and `prep3` as in
  Fig. 4; `prep3` stores each tuple with its **row**, every participant's verified public tuple.
  `sign1 i m B` uses `i`'s next tuple, checks that `B` lists its own `(D, E)` and that every listed
  `(D, E)` is the row's, and answers `ρᵢ = a + b H_ρ(m, B)`; `sign2` checks the other listed `ρₗ`
  against `(Aₗ, Bₗ)` from the row. Trusted dealer, `t − 1` static corruptions, forger as aggregator
  and network, strong win condition `Win5`, key-offset request as in Phase 4.
* **Hybrid G1** (`Hybrid.lean`, `Oracle.lean`): an oracle-only game where `Kᵢ = H(Hk(i, b))`, the
  batch secrets are `H(Hs(i, b, Ks', k, ·))` with `Ks'` the round-1 values `i` uses in round 2,
  and round 2 programs `H₃(batch) := Kᵢ`. A batch whose round-1 values differ between the two
  runs of the fork is then fresh, which fixes the third-query problem of Phase 5.
* **Key lemma** (`Inv.lean`, `InvProof.lean`: `key_same`): two records of the same tuple in the
  two runs with the same `ρ` have the same `B` and `c`, from an invariant of G1 (every row entry
  verified directly or by programming), no cross collision and no honest `b = 0`.
* **Reduction** (`Red.lean`, `RedEval.lean`, `Solve.lean`, `Win.lean`): nonce points get OMDL
  challenges by position of first query; one discrete-log query per completed session; local fork
  at the forgery's `H₂` point (`outB5_good`).
* **Probability** (`Relabel.lean`, `Prob.lean`, `G1Bound.lean`): positions read from a uniform
  challenge vector are a uniform oracle (`runPos_eager`), so the good event has the probability of
  its eager form (`good_prob_eq`), and `g1_omdl` bounds G1.
* **Hop G0 → G1** (`Flat.lean`, `Over.lean`, `G2*.lean`, `G1G2*.lean`, `Hop.lean`,
  `Hazard5.lean`, `Theorem5.lean`): G2 runs G0's code with `Kᵢ` fresh and batches programmed at
  round 2, and dominates G0 until a batch point is cached or two collide (`g0_le_g2`); drawing
  the pending batches' secrets (`fill12`) intertwines G1 with G2 (`g2_eq_g1_fill`); the bad
  event is bounded by `badHop` (`bad_inner`: a fresh batch hits a cached point at round 2, or a
  pending batch at the end).
* **PedPoP** (`PedPoP/`): KeyGen as in Phase 5 (`Game.lean`: `ppGame5`, forger `PPForger5`),
  then the signing phase of G0 without the key-offset request (only the reduction uses it). The Phase 5 PedPoP proof needs the signing phase to be a
  deterministic function of the signing hashes, while Fig. 5 samples each batch's secrets with
  coins at `prep1`. So:
  * *Batch secrets from a list* (`List.lean`, `ListGame.lean`, `DealerList.lean`): `prep1` pops
    the secrets from a list in the state. For a forger making at most `len` requests, the game is
    the game with a uniform list of length `len` drawn up front (`coins_eq_list`, via an
    intertwining that fills the list lazily; `ppGame5_list`, `realGame5_L`).
  * *Reduction* (`Red.lean`, `Eval.lean`): Phase 5's `toB`, as a forger `toB5` in the dealer
    game, with the dealer game's offset request `setOff Δ δ`; against fixed signing hashes and a
    fixed list, its run is a seeded run of the PedPoP computation (`implP_bImplM`, `seed_ppImpl`).
  * *Crux* (`Crux.lean`): after `setOff Δ δ`, each dealer request with shares `sᵢ` under `Y`
    answers as the PedPoP request with shares `sᵢ + δ i` under `Y + Δ • g`, and the two honest
    states agree up to the offsets, the `fix` flag and the offset shares in the records
    (`honest_rel`, `stepP_rel`, `joint_run`); so a PedPoP forgery is the reduction's
    (`bWin_of_pp`).
  * *Extraction, hop, theorem* (`Ext.lean`, `Valid.lean`, `Bound.lean`, `Hop.lean`,
    `Theorem.lean`): as in Phase 5; `ppGame_le` bounds the PedPoP game by the reduction's list
    game plus `d Q (1/(N+1) + N/|F|)`, and `frostFig5PedPoP_omdl` applies `frostFig5_omdl` to
    `toB5`.
* **Limitations**: those of Phase 4
  (static corruption of exactly `t − 1`, extended to any number in `Frost/Fewer/`; one KeyGen
  session, finite message and group types, no
  running time: the theorem is meaningful because `red5` is efficient by inspection and, checked
  at build time, not built from a classical discrete logarithm); serial
  preprocessing per participant (`prep1` refuses while a batch is pending), as in Phase 5;
  `π ≥ 1`. The game is otherwise forger-friendly (no minimum signing-set size, a failed row check
  costs nothing, `Win5` excludes only completed honest sessions). Under PedPoP, those of Phase 5's
  PedPoP part; the reduction's hash queries include the `d N` KeyGen reruns, so `badHop` and `q`
  grow with `N`.

### Fewer corruptions (`Frost/Fewer/`)

The theorems of Phases 3–6 are stated for exactly `t − 1` corrupted participants. This part
extends those of Phases 5 and 6 and the PedPoP ones of Phase 4 to any number (plain FROST with a
trusted dealer: `Suf3/`, Phase 4), under the same strong win condition, and Phase 3's Theorem 1
(`Frost/Fewer/ROM/`, below).

* *Setting*: corrupted participants `e : Fin c ↪ Fin n`, threshold `c + m + 1`, and
  `e' : Fin (c + m) ↪ Fin n` extending `e` (`e' (Fin.castAdd m j) = e j`). The `m` *anchors* are
  the members of `e'` outside `e`. The trusted-dealer games with a separate threshold are
  `realGameIF` and `realGame5F`. They equal `realGameI` and `realGame5` when the threshold is
  `c + 1` (`realGameIF_self`, `realGame5F_self`). In the three PedPoP games the corruption set is
  already independent of the polynomial degree, so `ppGame S e A` with
  `A : PPForger n (c + m) π F G M` is the game with `c` corruptions.
* *Wrapper* (`wrapI`, `wrapPP`, `wrapIPP`, `wrap5`, `wrapPP5`): a forger for the game with
  corruption set `e'`. Its tape holds the anchors' secrets: polynomials and proof nonces for
  KeyGen, nonces or tuples for signing; for Fig. 5, a list of `q_O` (PedPoP: `q_S`) batches.
  * KeyGen: it adds the anchors' honest broadcasts and shares to the forger's view and to its
    own corrupted messages, and computes the anchors' signing shares and the key.
  * Signing: it answers requests to anchors with the games' own honest code on its own state,
    and forwards everything else. It forwards the key-offset request of the trusted-dealer games
    only while no session has completed, as the smaller game would accept it.
* *Coupling*: the game's uniform secrets split into the anchors' part and the rest (`mixF`,
  `unif_mix_evalDistEq`). With the random oracle drawn eagerly, both runs are deterministic.
  They are compared step by step (`sim_wrap`, relation: the anchors' state in the wrapper, the
  others' in the game, the larger game's records a subset of the smaller game's). Fig. 5 samples
  honest batch secrets lazily, while a forger has no coins: both games are first rewritten as
  list games whose batch secrets come from pre-sampled lists, one list for the anchors and one
  for the others (`realGame5F_L2`, after `Frost/Fig5/PedPoP/List.lean`).
* *Theorems*:
  * Pointwise: if the forger wins, the wrapper wins (`win_wrapI`, `wrap_wins`, `win_wrap`,
    `wrap_wins5`).
  * The success probability of the smaller game is at most the wrapper's (`realGameIF_le_wrap`,
    `ppGame_le_wrap`, `fewer_le`, `ppGame5_le_wrap`).
  * Query bounds (`wrap_bounded`, `wrap5_bound`, `wrap_bounded5`).
  * The final theorems: the `t − 1` theorem applied to the wrapper, with the named OMDL
    adversaries `cached (redI S e' (wrapI S e e' A))`,
    `cached (redBL S e' (toB S e' h (wrapPP S e e' A) Q N))`, and so on.
  * The PedPoP versions need an honest `h ∉ e'`, so `c + m < n`.
* *Generic lemmas* (`Wrap.lean`): `sim_wrap`, `sim_fwd_pure`, `isQueryBoundP_simulateQ_two`,
  `unif_mix_evalDistEq`.

#### Fewer corruptions in Phase 3 (`Frost/Fewer/ROM/`)

* *Game* (`Game.lean`, `realGameP S H h A`): `n = t = d + 1` participants, honest set `H ∋ h`,
  the others corrupted. Every honest participant is an independent copy of Phase 3's honest
  participant (`realProg S i` on its own state, its own coins, one shared lazy random oracle).
  The forger (`ForgerP`) controls the network: it sees every message, honest-to-honest ones
  included, and chooses what each honest participant receives (no broadcast or secure channels,
  which only strengthens it). Rounds are lockstep in Phase 3's order (KeyGen, then at most `q`
  main steps: a preprocessing batch, signing round 1 at any subset of honest participants with
  any messages, signing round 2 likewise, or the forgery); within a round `h` acts first, then
  the others in index order. The forgery must verify under `h`'s view of the key, `h` must have
  finished KeyGen, and the message must never have been submitted to `h`'s signing round 1; the
  game ends when `h` aborts KeyGen. The theorem holds for every `h ∈ H`, so a union bound covers
  forgeries under any honest participant's key.
* *Wrapper* (`Wrap.lean`, `wrapP S H h A τ`): a deterministic Phase 3 forger that plays the
  honest participants of `H` other than `h` with Phase 3's own programs, their coins read from
  the tape `τ`, and forwards everything concerning `h`. When `h` is skipped in a signing round it
  sends a request that `h` answers with an abort and no state change. Each stage makes at most
  `qA + 2 (d + 1)²` hash queries (`wrapP_bounded`).
* *Coupling*:
  * `realGameP_eq_tape` (`Tape.lean`): drawing the other honest participants' coins up front
    (`tapeDist A.q`: KeyGen coins and `q` batches) leaves the game's distribution unchanged.
  * `realGamePT_eq_wrap`: with the tape fixed, the game equals Phase 3's game against the
    wrapper in distribution. Both make the same random-oracle queries in the same order.
  * `realGameP_eq_avg`: together, the game is the tape-average of Phase 3's game against the
    wrapper.
* *Averaging* (`Average.lean`): `theorem1_avg` is Theorem 1 for a randomized forger (a coin
  distribution and a family of deterministic forgers with the same `q` and `qA`). The DL solver
  `dlogAvg` and the CDH adversaries `cdhAvg` draw the coins first. The bound follows from
  Jensen's inequality for `ε ↦ ε (ε/(qB+1) − 1/|F|)` (`jensen_mul_tsub`, via
  `(E ε)² ≤ E ε²`).
* *Theorem* (`Theorem.lean`, `theorem1_fewer`): with `qW = qA + 2 (d + 1)²`, `Q ≥ 2 qW + 2d + 4`
  and `ε = Pr[A wins realGameP] − cdhTermAvg − 3·statW` (the constants of a forger with `A.q`
  main steps and bound `qW`), `dlogAvg` succeeds with probability `≥ ε (ε/(qB+1) − 1/|F|)`.

## What is not proved

* **Extraction in the whole-table KeyGen model (Phase 1).** KG20 App. A.1 needs every corrupted
  participant's `aₗ₀`, extracted from its proof of knowledge for a statement it chose
  adaptively (rushing, with oracle access); the paper invokes "the extractor" without analysis.
  In the whole-table model of Phase 1, `reduction_success` keeps this extraction an explicit
  success event (never an axiom), and the standalone extraction results
  (`adaptiveExtract_success_of_acceptance`, `keyGen_extraction`, one participant at a time, a
  first-branch trace that cannot be resumed) are not connected to it. **In the query-model games
  the extraction is proved**: all `t − 1` corrupted secrets are extracted jointly from one
  KeyGen run by rerunning KeyGen round 1 up to `N` times per proof (not nested forking), with
  failure at most `d Q (1/(N+1) + N/|F|)` (`kgExtract_fail_le` in Phase 3, `prEvent_extFail_le`
  in the PedPoP parts of Phases 4–6). So `theorem1` and the PedPoP theorems cover rogue-key
  forgers within their models; `rogueKey_*` show why the proofs of knowledge are needed.
* **Robustness, guaranteed output, uniform keys.** The paper accepts aborts and the "Stop, Kill
  and Rewind" bias; nothing here claims the group key is uniform (Gennaro et al.'s bias attack
  on Pedersen-style DKGs applies). Round-2 aborts can differ between honest participants, and
  blames made by corrupted participants (framing) are outside the model.
* **Adaptive corruption, concurrent KeyGen, running time.** Not modelled:
  * adaptive corruption, and so the deletion steps of Fig. 1 (adaptive security of FROST-like
    schemes needs stronger assumptions than OMDL in the known proofs, e.g. Crites–Komlo–Maller
    2023; see [`docs/KnownPitfalls.md`](docs/KnownPitfalls.md));
  * several KeyGen sessions (a multi-key notion) and KeyGen proof replay across sessions;
  * running time: there is no cost model. The reductions are named, and their query complexity
    is proved (`core_bound`, the `IsQueryBoundP` hypotheses and bounds of every phase), but
    their efficiency is by inspection. The OMDL and DL experiments enforce their query limits
    themselves (`omdlExp` counts every discrete-log query). Phase 3's named reductions are proved
    equal to versions that do not take the generator hypothesis, so they compute no discrete
    logarithm (`theorem1_dlogFree`). For every phase the build checks that the named reductions
    are not built from a classical discrete logarithm (`#assert_no_dlog` in
    `Tests/AxiomAudit.lean`, see Interface and tests); the OMDL reductions get logarithms only
    from the counted oracle.
* **Concurrency of signing.** The unforgeability games (Phases 3–6) let the forger interleave
  any number of open signing sessions per honest signer, as the ROS / Drijvers et al. attacks
  require (Phase 3: sessions per tuple; Phase 4: any published, unused pair; Phases 5–6: open
  sessions `(i, j)`). Only the Phase 2 signing library models one signer's request stream
  (`usedPairs`). Restrictions: Phase 3 runs each preprocessing batch atomically (the forger
  cannot sign while a batch is open); Phases 5–6 run one batch per participant at a time.
* **Corruption count and TS-SUF-3.** The OMDL theorems of Phases 4–6, with a trusted dealer and
  with PedPoP, and Phase 3's Theorem 1, hold for any number `c ≤ t − 1` of static corruptions
  (`Frost/Fewer/`; plain FROST is also TS-SUF-3u secure, `Suf3/`). Not proved:
  * BCKMTZ22's TS-SUF-3 itself (an unanswered member whose token was used for another request
    also counts there; see Phase 4);
  * Theorem 1 with `n > t`. `theorem1_fewer` keeps Phase 3's `n = t`, so every signing session
    involves every honest participant. Its win condition is a forgery under one honest
    participant's view of the key (honest participants may disagree on the key, since the
    forger controls the network); forgeries under any honest key follow by a union bound.
    `n > t` is **not** a formalization gap that more work closes: KG20's proof technique does
    not extend to it, and no DL + CDH proof for `n > t` is known to us (KG20: "for simplicity
    we let n = t"). The obstruction:
    * The signing simulation (Algorithm 4, `SignSim.lean`) fixes, for each honest tuple, a random
      effective challenge `c̄` and publishes `D = z̄ • g − c̄ • Yₕ` at preprocessing; at signing
      round 1 it programs `H₂(R, Y, m) := c̄ / λ_{h,S}` and answers `z̄ + e ρ` at round 2. A
      varying signing set `S` is harmless (`λ_{h,S}` enters only at round 1), but a session has
      one challenge, so the trick serves **one simulated signer per session**.
    * The reduction embeds the DL challenge `X = x • g` in the honest secrets, so every honest
      share is `sᵢ = αᵢ + βᵢ x` with `βᵢ = p(ptᵢ)` for a polynomial `p` of degree `≤ t − 1` with
      `p(0) = 1`. The corrupted participants' shares go to the forger, so `p` vanishes on them;
      having at most `t − 1` roots, it is nonzero at `n − t + 1` or more honest participants,
      each of which the reduction must simulate.
    * For `n > t` that is at least two simulated signers, and the forger may put two of them,
      `i` and `j`, in one session. Their tuples fixed `c̄ᵢ, c̄ⱼ` at preprocessing, and the one
      programmed challenge `c` would need `λ_{i,S} c = c̄ᵢ` and `λ_{j,S} c = c̄ⱼ`. Moving `X` into
      `E` does not help: `ρ` is determined by the published VRF keys and `H_ρ(m, B)`, which the
      forger can query beforehand.

    The case `n = t` is exactly the one where `n − t + 1 = 1`. FROST-Interactive with `n > t` is
    proved under OMDL instead (Phases 5–6: the one-more oracle answers several honest signers).
    A DL + CDH proof would hold for a restricted forger whose sessions each contain one honest
    signer (for instance `S = C ∪ {i}` with `t − 1` corruptions), but that is not formalized.
* **Theorem 1 is a corrected variant.** `theorem1` adds a CDH term that KG20's Theorem 1 does not
  have: the paper's argument that programming `H₂` "always succeeds" does not bound the
  collision event, and this formalization bounds it by CDH (`bad_le_cdh`). Whether DL alone
  suffices is open. Its loss is larger than the paper's (`qB`, `cdhTerm` and the `N` reruns,
  see Phase 3), and it is stated for deterministic forgers. `theorem1_avg` extends it to
  randomized forgers, that is, families of deterministic ones over a coin distribution.
* **Small differences from the paper:**
  * challenges and nonces range over all of `ℤ_q`, not `ℤ_q^*`; the `G*` checks reject zero
    commitments;
  * secrecy assumes `t ≤ |F|`; if `h` is itself corrupted, `keyGen_secrecy` still holds but says
    nothing;
  * the KeyGen proof hash leaves out the context string `Φ` in Phases 4–6 (one KeyGen session);
  * Phases 5–6 hash `H₃` on a batch and on the round-1 values in separate tagged domains.
* **Signing library vs. games.** The unforgeability games define signing themselves. For plain
  FROST the bridge is proved (`signH_response_eq`, `groupR_toCL`, `lamS_toCL`, `win_check_iff`:
  the game's response, group commitment, Lagrange coefficients and verification are the
  library's `shareValue`, `groupCommitment`, `lam` and `SchnorrValid`). FROST-Interactive's
  preprocessing (Fig. 4) is modelled only in the games (`Frost/ROM/`, `Frost/Inter/`,
  `Frost/Fig5/`), not in the library.
* **Malicious aggregator.** In Phases 3–6 the forger is the aggregator, so a malicious
  aggregator's inability to forge on a message no honest signer approved (KG20 §6.3) is covered by
  the unforgeability theorems within their models. The Phase 2 library proves nonce safety
  against a malicious aggregator (G5).
