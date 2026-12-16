# FROST in Lean 4 — Formalization Plan, Phase 1: Distributed Key Generation

Status (2026-12-11): **Phase 1 implemented, with one open step.** `lake build` is green and the
axiom audit covers every headline theorem with only `propext`, `Classical.choice` and
`Quot.sound`. The table below gives each property's status; `README.md` lists the claims, and
`docs/PaperMap.md` maps the paper to Lean.

| Property | Status |
|---|---|
| P1 correctness | proved (`output_of_no_corruption`) |
| P2 public consistency | proved (`verificationShare_eq`, `sum_lagrange_verificationShares`) |
| P3 agreement | proved; holds by construction from T2. Round-1 aborts agree (`round1_abort_agreement`); Round-2 aborts can differ, and `Succeeded` is the protocol-level outcome |
| P4 unique committed secret | proved (`committed_secret`, `honest_shares_reconstruct`). Statement changed: the planned "corrupted parties' accepted shares lie on F" is replaced by "every `Yⱼ = A(pt j) • g`", because a corrupted party's own share is adversarial |
| P5 no false blame | proved, for honest parties' blames. Accusations by corrupted parties are outside the model |
| P6 PoK | completeness, special soundness and HVZK proved. Replay: single-shot bound only. Extraction of one proof by forking, for a fixed (`pok_knowledgeExtraction`) or adaptively chosen (`adaptiveExtract_success_of_acceptance`) statement, for a standalone Fiat–Shamir prover only (not connected to the KeyGen model) |
| P7 secrecy | proved, perfect, against any static adversary with `|T| < t`, for any `n`, with the explicit simulator (`keyGen_secrecy`, `keyGenSimulator`). The oracle is a whole random function given to the adversary. That model is information-theoretic, not the planned query-based one: it has no `q_H/q` term only because no "queried before" event exists in it, it has no efficiency, and it cannot express forking. The planned `simKeyGen_tv_le` is replaced by this exact equality |
| P8 embedding and extraction | embedding, honest contributions and Eq. 2 proved for any `n` (`simGameC_support`, `reduction_success`). **In this whole-table model, joint extraction of all corrupted `aₗ₀` stays an explicit success event of `reduction_success` (gap 2); single adaptive extraction is proved for a standalone prover only.** Closing it needed a query-based oracle model: Phase 3 and the PedPoP parts of Phases 4–6 prove joint extraction there by rerunning KeyGen round 1 (`kgExtract_fail_le`, `prEvent_extFail_le`), so rogue-key resistance holds within those theorems. In this model, the attack (`rogueKey_fixes_groupKey`) and why extraction defeats it (`rogueKey_witness_reveals`) are |

Departures from the plan:

- **No `TrustModel` structure.** T1–T8 are structural choices of `Execution` and `Secrecy`,
  listed in their headers and in `docs/PaperMap.md`.
- **Layout.** The modules are `Party`, `Execution`, `Correctness`, `Properties`, `SimKeyGen`,
  `Secrecy`, `Reduction` and `Interface`, not the layout in §4.
- **Probability.** VCVio's `ProbComp` with `=ᵈ` (equality in distribution) is used throughout;
  Mathlib's `PMF` uniform API is deprecated in this Mathlib version.
- **Random oracle.** In `Execution`/`Secrecy` it is a uniformly random function on a finite
  domain, given to the adversary, rather than a lazily sampled, query-based `roSpec`; see P7
  for what this costs. The PoK modules (`pok_knowledgeExtraction`, `Adaptive.lean`) use VCVio's
  query-based model instead. The two models are not composed in Phase 1; the query-based model
  of Phase 3 (`Frost/ROM/`) redoes KeyGen there (`gameComp`, `keyGen_extraction`, `theorem1`).
- **M8 bundle.** `KeyGenGuarantee` holds only the deterministic facts. The simulator and the
  extractor are separate theorems (`keyGen_secrecy`, `reduction_success`), not fields of the
  bundle. Phase 2 uses `committed_secret`, `sum_lagrange_verificationShares` and
  `verificationShare_self` directly, not the bundle.
- **Tooling.** CI is a GitHub Actions workflow (`.github/workflows/ci.yml`). Mathlib's standard
  linters run on every build and the code is warning-free, except Lake's suggestions to adopt
  the `module` system, which are left as they are. The copyright-header linter is disabled,
  because the licence is the owner's choice. Conventions the linters enforce here: a theorem
  omits the section variables it does not use (`omit … in`); a `Decidable`/`Fintype` instance
  that only the proof needs is not a hypothesis (the proof starts with `classical`, or takes
  `Finite` and uses `Fintype.ofFinite`); a `simp` whose result a later tactic depends on is a
  `simp only [...]`; lines are at most 100 characters.

## 0. Sources

| Ref | Document | Use |
|---|---|---|
| **[KG20]** | Komlo, Goldberg. *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*. SAC 2020, final version ([PDF](https://www.cs.uwaterloo.ca/~iang/pubs/frost-sac20.pdf); also ePrint 2020/852 rev. 2020-12-22) | **The normative source.** Fig. 1 (KeyGen), §4 (Security Assumptions), §5.1 (Key Generation), §6.2 + Thm 1, App. A.1 (KeyGen simulation) |
| [KG20-ext] | Earlier extended abstract ([PDF](https://crysp.uwaterloo.ca/software/frost/frost-extabs.pdf)) | Do **not** follow: its Fig. 1 is plain Pedersen DKG with no proof of knowledge. Used here only to confirm that the PoK was added later |
| [RFC9591] | IETF RFC 9591, FROST | Not used for Phase 1. It covers trusted-dealer keygen only and leaves the DKG out of scope |
| [ZF] | Zcash Foundation `frost` book, DKG chapter (frost.zfnd.org) | Engineering cross-check. It follows Fig. 1 **without the context string Φ** and spells out what "broadcast" requires |
| [btc-verified] | github.com/ProofOfKeags/btc-verified | Engineering template: proof leaves, axiom audit, crypto assumptions given as *hypotheses* rather than axioms, claim-stating READMEs |
| [VCVio] | github.com/Verified-zkEVM/VCVio (Lean `v4.36.0`) | Probabilistic and oracle foundations: `OracleComp`/`ProbComp`, `evalDist`, random oracles, Σ-protocols (`Schnorr.sigma` with completeness, special soundness, HVZK), Fiat–Shamir, forking lemma, DLog hardness, Schnorr in the algebraic group model (AGM) |

Follow-ups not read in this pass, for later phases: Crites–Komlo–Maller ePrint 2021/1375 (PedPoP, the DKG analysed in the AGM), Chu–Gerhart–Ruffing–Schröder ePrint 2023/899 (FROST DKG security without the AGM), Bellare et al. ePrint 2022/833.

---

## 1. The protocol to formalize (KG20 Fig. 1, verbatim structure)

Parameters: a group 𝔾 of prime order q with generator g; a hash H into ℤ_q; participants P_1..P_n; threshold t; a context string Φ.

**Round 1**, for every P_i:
1. Sample a_{i0},…,a_{i(t−1)} ←$ ℤ_q and set f_i(x) = Σ_{j<t} a_{ij} x^j.
2. Prove knowledge of a_{i0}: k ←$ ℤ_q, R_i = g^k, c_i = H(i, Φ, g^{a_{i0}}, R_i), μ_i = k + a_{i0}·c_i, σ_i = (R_i, μ_i).
3. Commit: C_i = ⟨φ_{i0},…,φ_{i(t−1)}⟩ with φ_{ij} = g^{a_{ij}}.
4. **Broadcast** (C_i, σ_i).
5. For each ℓ ≠ i, check R_ℓ = g^{μ_ℓ}·φ_{ℓ0}^{−c_ℓ}, where c_ℓ = H(ℓ, Φ, φ_{ℓ0}, R_ℓ). **Abort** on failure. Delete the σ_ℓ.

**Round 2**, for every P_i:
1. **Securely send** (ℓ, f_i(ℓ)) to each P_ℓ. Keep (i, f_i(i)) and delete f_i.
2. For each ℓ, check g^{f_ℓ(i)} = Π_{k<t} φ_{ℓk}^{i^k mod q}. **Abort** on failure.
3. s_i = Σ_{ℓ=1}^{n} f_ℓ(i).
4. Y_i = g^{s_i} and Y = Π_j φ_{j0}. Anyone can compute any Y_i = Π_j Π_k φ_{jk}^{i^k mod q}.

## 2. Trust assumptions, exactly as the paper states them

Each assumption becomes an explicit Lean object: a field of a `TrustModel` structure, or a restriction on the execution semantics. It is never an `axiom`. Theorems name the assumptions they use, so the dependency stays visible (the [btc-verified] discipline).

| # | Assumption | Where in [KG20] | Lean formalization |
|---|---|---|---|
| T1 | **Static corruption of fewer than t parties.** The adversary fully controls ≤ t−1 participants ("full power over how these participants behave, what secret and public values they generate") | Thm 1; App. A ("WLOG F controls t−1 participants") | `Corrupt : Finset ι`, fixed before the run, with `Corrupt.card < t`. Corrupt parties are arbitrary adversary code |
| T2 | **Consistent broadcast of (C_i, σ_i).** "participants broadcast the commitment values honestly (e.g., participants do not provide different commitment values to a subset of participants)" | §5.1 *View of Commitment Values*; §2.1 | Round 1 uses an ideal broadcast functionality: each sender, including a corrupt one, fixes one message, and every honest party receives that same message. The adversary is **rushing**: it picks corrupt messages after seeing the honest ones. This is a stronger adversary than the paper needs, so it is safe |
| T3 | **Secure point-to-point channels** for Round-2 shares ("securely sends") | Fig. 1 R2.1 | Private and authenticated channels: the adversary sees only shares addressed to corrupt parties and cannot forge or alter honest-to-honest shares. Corrupt senders may send *different, arbitrary* values to each recipient |
| T4 | **Participant identification / authentication**: "values submitted by participants [are] identifiable" | §4 Security Assumptions | Every received message is tagged with its true sender. This makes blame meaningful |
| T5 | **Reliable message delivery** | §4 | Synchronous rounds with no dropped messages. A missing message from a corrupt party counts as a misbehaviour that leads to abort |
| T6 | **Abort on misbehaviour, no robustness.** The run ends and the cause is investigated out of band. The "Stop, Kill and Rewind" bias of Gennaro et al. is accepted explicitly | §5 *Efficiency over Robustness*; §5.1 *Security tradeoffs* | A party's output is `Except Blame Output`. We model **a single execution**. We claim **no** uniformity of the key and **no** guaranteed termination with output |
| T7 | **Random oracle model, discrete log hard in 𝔾** | §6.2, Thm 1 | VCVio random-oracle `OracleSpec`. DLog hardness is a `ProbComp` advantage bound and appears only as a hypothesis or in the final bound |
| T8 | **Participant set fixed out of band** | §5.1 | n, t, Φ, the identifier map and the group are public parameters |

Out of scope by the paper's own model, recorded as non-goals: robustness and guaranteed output delivery; uniformly distributed keys; adaptive corruption (so the *deletion* steps in Fig. 1 are not modelled); how broadcast and channels are implemented (echo broadcast, encryption, TLS); side channels.

## 3. Properties to prove for KeyGen

"KeyGen is secure" in [KG20] is not stated on its own. It is the first step of the Thm 1 reduction (App. A.1, `SimKeyGen` + `ExtractDLog`). We prove the standalone properties a DKG should have, then the exact interface Thm 1 consumes.

| ID | Property | Assumptions | Kind |
|---|---|---|---|
| P1 | **Correctness.** If everyone is honest, no one aborts, every party gets s_i = F(i) with F = Σ f_ℓ of degree < t, Y = F(0)·g, Y_i = s_i·g, and any t shares reconstruct F(0) by Lagrange interpolation | — | algebra |
| P2 | **Public consistency.** The publicly computed Y_j (Fig. 1 R2.4) equals s_j·g for every honest j that did not abort. For *any* commitments, including adversarial ones, and any t-set S, Σ_{i∈S} λ_i·Y_i = Y ("interpolation in the exponent") | T2 | algebra |
| P3 | **Agreement.** All honest parties that finish output the same Y and the same table (Y_j)_j | T2, T4 | execution |
| P4 | **Unique committed secret.** If every honest party finishes, there is a unique polynomial F of degree < t "in the exponent" such that every honest s_i = F(i) and Y = F(0)·g. Corrupt parties' accepted shares lie on the same F | T2, T3 | algebra + execution (information-theoretic) |
| P5 | **Identifiable abort, no false blame.** An honest party only blames a corrupt party. An honest party never fails a check on an honest sender | T2–T5 | execution |
| P6 | **PoK soundness.** Completeness; special soundness (two accepting σ with the same R and different c give a_{ℓ0}); domain separation: a proof is bound to (ℓ, Φ, φ_{ℓ0}), so it cannot be replayed under another index or context (rogue-key and replay protection, §5.1) | T7 | Σ-protocol / ROM |
| P7 | **Simulatability of an honest party (secrecy).** Given only ω = a_{h0}·g, `SimKeyGen` produces (C_h, σ_h, (f_h(j))_{j∈Corrupt}) with the same distribution as the real party, up to random-oracle programming loss ≤ q_H/q. Method (App. A.1): shares x̄_j uniform, φ_{h0} = ω, φ_{hk} by Lagrange in the exponent, σ via the HVZK simulator with the oracle programmed | T1, T3, T7 | probabilistic (`evalDist` equality / TV bound) |
| P8 | **Key embedding and extraction (Thm 1 interface).** In the simulated run, Y = ω + Σ_{ℓ∈Corrupt} a_{ℓ0}·g plus the other honest contributions. Given the corrupt a_{ℓ0} (from P6 extraction) and dlog(Y), `ExtractDLog` returns dlog(ω) (App. A.1 eq. 2) | T1–T7 | algebra + reduction |

### 3.1 Gaps in the paper the formalization must close

These are where a proof assistant earns its keep. Each becomes a tracked issue.

1. **"The case for general n is similar" (App. A.1)** is not immediate. The paper sets n = t, so there is exactly one honest party. For n > t there are several honest parties. Each honest j ≠ h receives f_h(j) from the embedded party h, and the simulator cannot compute it without a_{h0}. So the simulator knows only the *public* shares Y_j of every honest party, not s_j, and signing must later be simulated for **all** honest parties from public shares. Our `SimKeyGen` is stated for general n with output "secret shares for corrupt parties, public shares for honest parties". Alternatively we prove n = t first, as the paper does, and generalize second.
2. **Extracting the t−1 corrupt a_{ℓ0}** is done "using the extractor for the zero-knowledge proofs" with no analysis. These are parallel Fiat–Shamir proofs of knowledge, so naive rewinding costs multiply. The paper itself warns about "the difficulty of simulating zero-knowledge proofs in parallel". Plan: (a) state the extractor as an explicit hypothesis first; (b) discharge it in the ROM with VCVio's forking machinery, extracting one party at a time and accepting a loose bound; (c) optionally give a straight-line extraction in the AGM (VCVio has `Schnorr/AGM`), the route later papers take (2021/1375). (b) and (c) go beyond the paper's text and are labelled as such.
3. **Hash range.** §2.4 has H map into ℤ_q^*, while the Σ-protocol uses challenges in ℤ_q. We use full-field challenges, which is VCVio's `Schnorr.sigma`, and note the difference.
4. **Notation in Fig. 1 R2.2.** The PDF renders the product as over φ_{ik}. The intended check is over the *sender's* commitment, Π_k φ_{ℓk}^{i^k}. We formalize the intended version and say so.
5. **Missing messages** (T5 versus abort) are not discussed. We treat them as blameable misbehaviour.

## 4. Lean architecture

**Toolchain and dependencies.** Pin Lean to VCVio's toolchain (`v4.36.0`). Require **VCVio** pinned to a commit or tag, which brings Mathlib. VCVio warns that names move between tags, so bump the pin deliberately. Phases M1–M2 need only Mathlib, but taking VCVio from the start avoids a toolchain migration later.

**Algebraic setting** (matches VCVio's `Schnorr.sigma`, additive notation):
`F` = `ZMod q` with `[Fact q.Prime]`; `[AddCommGroup G] [Module F G]`; generator `g : G` with `hg : Function.Bijective (· • g : F → G)`, which is the prime-order assumption and gives a noncomputable `dlog`. Participants are `ι` with `[Fintype ι] [DecidableEq ι]` and evaluation points `pt : ι ↪ F` with `∀ i, pt i ≠ 0` (the paper's `i` is `pt i`; RFC-style identifiers fit too).

**Layout as originally planned** (the actual modules are listed in the status section above):

```
Frost.lean                       -- root; every module imported here
Frost/Group/PrimeOrder.lean      -- setting above, dlog, injectivity lemmas
Frost/Shamir/Poly.lean           -- coefficient vectors Fin t → F  ≃ Polynomial.degreeLT F t
Frost/Shamir/Lagrange.lean       -- λ_i over S, reconstruction (Mathlib.LinearAlgebra.Lagrange)
Frost/Shamir/Privacy.lean        -- t−1 shares are uniform & independent of the secret (ProbComp)
Frost/Feldman/Commitment.lean    -- commit, verify, homomorphism
Frost/Feldman/Exponent.lean      -- polynomial evaluation/interpolation in the exponent
Frost/PoK/Schnorr.lean           -- σ_i with hash input (i, Φ, φ, R); bridge to VCVio Schnorr.sigma
Frost/PoK/DomainSeparation.lean  -- binding to (i, Φ, φ)
Frost/DKG/Params.lean            -- n, t, Φ, pt, constraints (t ≤ n, n < q)
Frost/DKG/Messages.lean          -- Round1Msg, Round2Share, Blame
Frost/DKG/Party.lean             -- honest party: round1 / check1 / round2 / check2 / finalize
Frost/DKG/Honest.lean            -- all-honest run + P1
Frost/DKG/TrustModel.lean        -- T1–T8 as structure/semantics
Frost/DKG/Execution.lean         -- adversarial execution: broadcast functionality, private channels, rushing
Frost/DKG/Agreement.lean         -- P2, P3
Frost/DKG/Consistency.lean       -- P4
Frost/DKG/Blame.lean             -- P5
Frost/DKG/SimKeyGen.lean         -- P7 (App. A.1 simulator)
Frost/DKG/Extraction.lean        -- P6 extraction + P8 ExtractDLog
Frost/DKG/Interface.lean         -- KeyGenGuarantee bundle (Phase 2 ended up using the underlying theorems directly)
Tests/AxiomAudit.lean            -- #assert_axioms on every headline theorem (fails on sorryAx)
Tests/Vectors.lean               -- executable run over a tiny ZMod group, checked by decide/#eval
docs/PaperMap.md                 -- Fig. 1 step / assumption → Lean declaration
```

**Two semantic layers:**
- *Pure*: the party's steps as total functions returning `Except Blame _`, randomness passed in as arguments. P1, P2, P4 and P5 are stated here, quantified over **all** adversary messages (no probability).
- *Probabilistic*: `OracleComp (unifSpec + roSpec)` games for P6–P8, with random oracle `roSpec : (ι × Ctx × G × G) →ₒ F`, reusing VCVio's `simulateQ`, random-oracle implementations, the relational program logic and the forking lemma.

**Conventions** taken from btc-verified: no `sorry` on main; an axiom audit allowing only `propext`, `Classical.choice`, `Quot.sound`; hardness and extraction enter as **hypotheses**, never `axiom`; every theorem's docstring states its claim in English; module headers list `Checked claims:`; each paper step is linked in `docs/PaperMap.md`.

## 5. Milestones

Sizes: S ≈ days, M ≈ 1–2 weeks, L ≈ several weeks of focused work.

| M | Deliverable | Headline theorems | Depends | Size |
|---|---|---|---|---|
| **M0** | Scaffold: `lakefile`, toolchain v4.36.0, VCVio pin, CI (`lake build`, axiom audit, lint), README, AGENTS/CLAUDE.md, PaperMap | builds green | — | S |
| **M1** | Shamir over 𝔽_q | `reconstruct_eq_secret` (any t distinct nonzero points); `shares_add` (sum of polynomials gives sum of shares) | M0 | S–M |
| **M2** | Feldman VSS + exponent algebra | `verify_honest`; `verify_iff_eval_dlogPoly` (a share is accepted iff it equals the evaluation of the polynomial committed in the exponent); `publicShare_eq`; `interpolate_exponent` (Σ λ_i Y_i = Y for arbitrary commitments) | M1 | M |
| **M3** | KeyGen PoK | completeness, special soundness and HVZK by bridging to VCVio `Schnorr.sigma`; domain separation over (i, Φ, φ) | M0 | M |
| **M4** | Honest KeyGen spec + P1 | `honest_run_no_abort`, `honest_run_correct` (s_i = F(i), Y = F(0)·g, t-reconstruction); executable test vector | M2, M3 | S–M |
| **M5** | Trust model + adversarial execution | definitions T1–T8; P3 `agreement`, P5 `honest_never_blamed`, P4 `exists_unique_committed_poly` (all for every adversary, information-theoretic) | M4 | M–L |
| **M6** | Secrecy / simulation (P7) | `shamir_privacy` (t−1 shares uniform); `simKeyGen_eq_real` (perfect, given an ideal PoK simulation); `simKeyGen_tv_le` (with oracle programming, ≤ q_H/q); for n = t first, then general n (§3.1.1) | M5 | L |
| **M7** | Extraction + embedding (P6, P8) | `extractDLog_correct` (algebraic, App. A eq. 2); `keyGen_reduction` with the extractor as a **hypothesis**; then discharge it via VCVio forking (§3.1.2 b). AGM variant optional | M6 | L |
| **M8** | Phase-1 interface | `KeyGenGuarantee` bundle (Y, Y_j table, P2/P4 facts, simulator + extractor) consumed by the signing phase; audit and README claims | M7 | S |

Each milestone is done when: built without `sorry`, headline theorems registered in `Tests/AxiomAudit.lean`, claims listed in the module README, and the PaperMap rows filled in.

**Critical path:** M0 → M1 → M2 → M4 → M5 → M6 → M7 → M8. M3 can run in parallel with M1/M2.

## 6. After KeyGen

Preprocessing and signing are Phase 2, done; see `PLAN-Signing.md`. Open after Phase 2 (since done: Thm 1 as a corrected variant in `Frost/ROM/`, plain FROST
under OMDL in `Frost/Plain/`, FROST-Interactive in `Frost/Inter/` and `Frost/Fig5/`; see README):
**Thm 1** for FROST-Interactive (EUF-CMA from DL in the ROM via the generalized forking lemma, the bound in [KG20] §6.2). Plain FROST: [KG20] only *heuristically* argues it, so a full proof needs a later paper's analysis (2022/833 with OMDL), which changes the trust assumptions and must be a deliberate decision. Optional: an executable instance over secp256k1 or ristretto checked against [RFC9591] / [ZF] vectors.

## 7. Risks

- **VCVio API churn and toolchain drift.** Mitigation: pin a commit, keep a thin `Frost/Bridge/VCVio.lean` adapter.
- **Multi-PoK extraction (§3.1.2)** may be much harder than the paper suggests. Mitigation: keep it a hypothesis at first so M8 does not depend on it.
- **Probabilistic proofs (M6/M7) are the bulk of the effort.** Mitigation: prove everything possible in the pure layer first; use VCVio's relational logic (pRHL) for the game hops.
- **General n (§3.1.1)** changes what the signing simulator needs. Decide before starting M6.

## 8. Open decisions

1. Do M6/M7 cover general n, or n = t first (as the paper) and then generalize? Recommended: n = t first.
2. Extraction route after the hypothesis stage: ROM rewinding, which stays within the paper's assumptions, or AGM straight-line, which follows later work. Recommended: ROM, with AGM as an optional extra.
3. Keep Φ in the hash (the paper) or drop it (ZF)? Recommended: keep it, as an arbitrary type `Ctx`; dropping it is the special case `Ctx = Unit`.
