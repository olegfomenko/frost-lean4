# FROST in Lean 4 — Phase 2 plan: Preprocessing and Signing

Status (2026-12-11): **implemented, G1–G7.** `lake build` is green and every theorem is in the
axiom audit. Unforgeability (KG20 Theorem 1) is out of scope (§4). Builds on Phase 1 (KeyGen,
`PLAN.md`). The modules are those of §5. Two departures:
- `preprocess` (Fig. 2) lives in `Frost/Sign/Nonce.lean`.
- G7 covers one simulated honest signer, which does not extend to `n > t` (header of
  `Frost/Sign/Simulation.lean`).

## 0. Source

KG20 (final SAC 2020 version):
- Fig. 2 — Preprocess;
- Fig. 3 — Sign;
- §2.3 — Schnorr signatures;
- §5.2 — binding and nonce reuse;
- §6.1 — correctness;
- §6.2, §6.3 and App. A.2 — security (Theorem 1 for FROST-Interactive, a heuristic argument for
  plain FROST).

## 1. The protocol to formalize

**Schnorr (§2.3).** A signature is `σ = (R, z)`. Verification computes `c = H₂(R, Y, m)` and
accepts iff `R = g^z · Y^{-c}`; additively, `z • g = R + c • Y`.

**Preprocess (Fig. 2).**
- Each `Pᵢ` samples single-use nonce pairs `(dᵢⱼ, eᵢⱼ) ←$ ℤ_q* × ℤ_q*`.
- It publishes their commitments `(Dᵢⱼ, Eᵢⱼ) = (g^{dᵢⱼ}, g^{eᵢⱼ})` and stores the pairs.

**Sign (Fig. 3).**
1. The aggregator SA picks a set `S` with `t ≤ |S| ≤ n` and each signer's next commitment, and
   forms the ordered list `B = ⟨(i, Dᵢ, Eᵢ)⟩_{i∈S}`.
2. SA sends `(m, B)` to every `Pᵢ` with `i ∈ S`.
3. `Pᵢ` validates `m` and checks that every `Dₗ, Eₗ` in `B` is in `G*` (non-identity), else it
   aborts. (§5.2, "Handling ephemeral outstanding shares": a commitment that is reused or not
   `Pᵢ`'s own makes `Pᵢ` abort.)
4. `Pᵢ` computes `ρₗ = H₁(ℓ, m, B)`, `R = ∏ Dₗ · Eₗ^{ρₗ}` and `c = H₂(R, Y, m)`.
5. `Pᵢ` responds with `zᵢ = dᵢ + eᵢ ρᵢ + λᵢ sᵢ c`, where `λᵢ` is the Lagrange coefficient over `S`.
6. `Pᵢ` deletes `(dᵢ, eᵢ)` and returns `zᵢ`.
7. SA aggregates:
   - (a) it recomputes `ρᵢ`, `Rᵢ = Dᵢ Eᵢ^{ρᵢ}`, `R` and `c`;
   - (b) it checks `g^{zᵢ} = Rᵢ · Yᵢ^{c λᵢ}` for each share, and on failure blames `i` and
     aborts;
   - (c)–(d) it outputs `σ = (R, ∑ zᵢ)`.

## 2. Trust assumptions (from the paper)

| # | Assumption | Source | Lean |
|---|---|---|---|
| S1 | KeyGen succeeded: the signers' secret shares and the public `Yⱼ`, `Y` come from Phase 1 | §5 | Phase-1 theorems used directly (not through `KeyGenGuarantee`): `committed_secret`, `sum_lagrange_verificationShares`, `verificationShare_self`, `eq_finalize_of_output` |
| S2 | Static corruption of fewer than `t` signers | Thm 1 | not needed by any Phase 2 theorem: G2 and G4-with-KeyGen need only the signers themselves to be honest, and G3 holds for any number of corrupt signers. Only Theorem 1 (not proved) would use the bound |
| S3 | SA is semi-trusted: it may be malicious, but then only denial of service and false blame are possible (§5); an honest SA reports misbehaviour | §5, §6.3 | honest-SA theorems: share checks, blame, and the aggregate being valid whenever the checks pass. Malicious-SA theorem: honest signers never reuse nonces. "A malicious SA gets no signature on an unapproved message" is unforgeability and is not proved |
| S4 | Message validation by each signer | §4 | a predicate `MsgValid` checked by `signShare` |
| S5 | Participant identification and reliable delivery | §4 | shares indexed by signer |
| S6 | ROM for `H₁`, `H₂`; discrete log | §6.2 | arbitrary functions in the deterministic layer; uniform values in single-shot probability bounds |
| S7 | Nonces are single-use and deleted after use | Fig. 3 step 6 | the signer's state removes the used pair |

## 3. Properties

| ID | Property | Kind |
|---|---|---|
| G1 | **Correctness.** With honest signers holding Phase-1 shares, every share passes SA's check and `σ` is a valid Schnorr signature under `Y` (§6.1), for any signing set with `|S| ≥ t` and any hash functions | algebra |
| G2 | **End to end.** For any successful KeyGen execution, against any KeyGen adversary, honest finishers signing together produce a valid signature under the KeyGen group key | composition with Phase 1 |
| G3 | **Aggregation soundness.** For **arbitrary** (malicious) shares, if `B` lists at least `t` distinct signers (Fig. 3.1; `aggregate` does not check this) and every check in 7.b passes, `σ` is a valid signature under `Y`. This relies only on the KeyGen fact that the `Yⱼ` interpolate to `Y`. Without the precondition it is false (one honest signer below the threshold yields an invalid `σ`) | algebra; holds for any KeyGen adversary |
| G4 | **Share-check completeness, uniqueness, and identification.** An honest share always passes; with `g` a generator, exactly one value passes; an honest SA never blames an honest signer, also when composed with KeyGen (`keyGen_not_blame_honest`) | algebra |
| G5 | **Nonce safety against a malicious SA.** An honest signer uses each preprocessed nonce pair at most once, over any sequence of requests, given no repeated pair; Fig. 2 preprocessing repeats a pair with probability at most `π²/|F|²`. It rejects a used commitment in any later request, and unknown or identity commitments. Also proved: three shares under one nonce pair, in general position, determine `sᵢ` — the leak that deletion prevents (§5.2) | state machine + algebra + counting |
| G6 | **Binding (§5.2).** `R` depends on `(m, B)` through `ρ`. Two generic single-shot bounds for one fresh `ρ′`, **with the challenge term fixed in advance**: a fixed share passes another session's check with probability at most `1/|F|`; a commitment `Dᵢ + ρEᵢ` hits a fixed target with probability at most `1/|F|`. Not covered: a challenge depending on `ρ′` (with `w(ρ′) = z•g − D − ρ′E` the event has probability 1), and many attempts | ROM, single-shot (VCVio) |
| G7 | **Signer simulation, oracle-free core (App. A.2).** The paper's simulator publishes `D = z̄•g − c̄•Yᵢ` and an honest `E`, then answers `z̄ + eρ` for any later `ρ`. Its output `(D, E, ρ ↦ z)` is distributed exactly as the honest signer's `(d•g, e•g, ρ ↦ d + eρ + s c̄)` for a fixed effective challenge `c̄ = λc`. Programming `H₂` to `c̄` is not covered | perfect, `ProbComp` |

## 4. Not in Phase 2

**KG20 Theorem 1 (EUF-CMA of FROST-Interactive) and the heuristic argument for plain FROST.**
They need:
- a query-based random-oracle model with programming;
- the generalized forking lemma over the whole signing adversary;
- the KeyGen extractor that is still open from Phase 1 (gap 2).

Phase 1's KeyGen execution model (`Execution`, `Secrecy`) uses a whole-function oracle and cannot
express forking (`PLAN.md`, P7); only the standalone PoK modules use VCVio's query-based model. This is a Phase 3
project on VCVio's `OracleComp` and `Fork` machinery. G6 and G7 are the parts of App. A.2
provable without it, and each states which part of Theorem 1 it covers.

Also out: concurrency and parallel sessions beyond G5's sequential state machine, and the
FROST-Interactive preprocessing (Fig. 4).

## 5. Modules

| Module | Contents |
|---|---|
| `Frost/Sign/Schnorr.lean` | `SchnorrValid`, single-signer `schnorrSign`, its correctness |
| `Frost/Sign/Protocol.lean` | `Entry`, `CommitmentList` `B`, `NoncePair` (the signer's state is a list of these), `bindingFactor`, `groupCommitment`, `challenge`, `selectPair`/`signShare` (participant, with all checks and nonce consumption), `aggregate` (SA, with blame) |
| `Frost/Sign/Correctness.lean` | G1, G2, plus G3 and G4 composed with KeyGen |
| `Frost/Sign/Aggregation.lean` | G3, G4 |
| `Frost/Sign/Nonce.lean` | G5 |
| `Frost/Sign/Binding.lean` | G6 |
| `Frost/Sign/Simulation.lean` | G7 |
| `Tests/SignVectors.lean` | a 2-of-3 KeyGen → Sign → Verify run checked with `#guard` (compiled evaluation), plus refusal and blame cases |

Plus axiom-audit entries, README and PaperMap sections.

## 6. Steps

1. Spec (Schnorr, Protocol).
2. G1, G2.
3. G3, G4.
4. G5.
5. G6, G7.
6. Tests, audit, docs.
7. Independent review → fix.
8. Fresh full review → fix.
