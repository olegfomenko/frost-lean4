# What this repository contains

This is a Lean 4 development (about 58,500 lines in 172 modules) of the security of **FROST**, the
two-round Schnorr threshold signature scheme of Komlo and Goldberg (SAC 2020, cited here as
**KG20**). It contains the protocol as executable definitions, its security games, the hardness
assumptions, the reductions, and machine-checked proofs that the reductions work.

This page is the map. The other pages go deeper:

| Page | Answers |
|---|---|
| [Theorems.md](Theorems.md) | Which statements are proved, exactly, and what each symbol in them means |
| [ProofGuide.md](ProofGuide.md) | How each main theorem is proved: the chain of games and lemmas, with file names |
| [ReadingLean.md](ReadingLean.md) | How to read the Lean code: notation, how a game and a reduction are written, naming conventions |
| [reference/Modules.md](reference/Modules.md) | Every module with a one-line description (generated) |
| [reference/Definitions.md](reference/Definitions.md) | Every definition with its one-line description, as a glossary (generated) |
| [PaperMap.md](PaperMap.md) | KG20 step by step, and where each step is in Lean |
| [KnownPitfalls.md](KnownPitfalls.md) | Known flaws in FROST proofs and related schemes, and how each is handled here |
| [Claims.md](Claims.md) | The full list of claims with their restrictions, and what is *not* proved (the repository's README) |

## The protocol, in one paragraph

`n` participants share a secret key `s` with threshold `t`: any `t` of them can sign, fewer
cannot. **KeyGen** (KG20 Fig. 1, also called PedPoP) is Pedersen's distributed key generation:
every participant deals a random polynomial with Feldman commitments and proves knowledge of its
constant term; the key is the sum. **Preprocessing** (Fig. 2) has every signer publish pairs of
nonce commitments `(D, E)`. **Signing** (Fig. 3) takes one round: each signer of the chosen set
computes binding factors `ρₗ = H₁(ℓ, m, B)` from the message and the list `B` of commitments, the
group commitment `R = ∑ (Dₗ + ρₗ Eₗ)`, the challenge `c = H₂(R, Y, m)`, and answers
`zᵢ = dᵢ + eᵢ ρᵢ + λᵢ sᵢ c`; the sum of the answers with `R` is an ordinary Schnorr signature.
**FROST-Interactive** (Figs. 4–5) is the variant KG20 proves secure: the binding factors come from
one-time VRF keys, `ρᵢ = aᵢ + bᵢ H_ρ(m, B)`, at the price of a second signing round.

## What "proved" means here

* Every statement is a Lean theorem checked by Lean's kernel. The build fails on `sorry`, on
  `native_decide`, and on any axiom other than Lean's three standard ones (`propext`,
  `Classical.choice`, `Quot.sound`). This is checked for **every** declaration of the library
  (`Tests/AxiomAudit.lean`).
* A hardness assumption is never an axiom. A security theorem has the form "the forger's success
  probability, put through this formula, is at most the success probability of **this named
  adversary** in the assumption's experiment". The adversary is a definition you can read.
* Because an adversary is a Lean function and Lean functions may be non-constructive, the build
  also checks that no named adversary is built from a classical discrete logarithm
  (`#assert_no_dlog` in `Tests/AxiomAudit.lean`).
* What you still have to read yourself, because no tool can check it: that the **definitions**
  say what you think they say. Those are the games (what the forger may do, what counts as a
  win), the assumption experiments, and the protocol. [Theorems.md](Theorems.md) quotes them.
* Not covered at all: running time (there is no cost model; query counts are proved), adaptive
  corruption, and the items under "What is not proved" in the [list of claims](Claims.md#what-is-not-proved).

## The results at a glance

All unforgeability results are in the random-oracle model with static corruption.

| # | Result | Lean theorem | Key generation | Corruptions | Assumption |
|---|---|---|---|---|---|
| 1 | KeyGen: agreement, consistency, identifiable abort, unique committed secret | `Frost.DKG.Execution.agreement`, `committed_secret`, … | — | any number | none (holds for every hash function) |
| 2 | KeyGen secrecy: the adversary's whole view is simulated from `g^x` | `Frost.DKG.Secrecy.keyGen_secrecy` | PedPoP | fewer than `t` | none (perfect, whole-table oracle) |
| 3 | Signing: correctness, aggregator's checks, single-use nonces, signer simulation | `Frost.Sign.honest_signing_valid`, `aggregate_valid`, … | any | — | none |
| 4 | **KG20 Theorem 1** (FROST-Interactive, `n = t`), corrected | `Frost.ROM.Interactive.theorem1` | PedPoP | `t − 1` (any number: `theorem1_fewer`) | DL and CDH |
| 5 | **Plain FROST** is unforgeable | `Frost.Plain.plainFrost_omdl` | trusted dealer | `t − 1` | OMDL |
| 6 | Plain FROST with PedPoP | `Frost.Plain.PedPoP.plainFrostPedPoP_omdl` | PedPoP | `t − 1` (any: `…_fewer`) | OMDL |
| 7 | Plain FROST is TS-SUF-3u secure | `Frost.Plain.plainFrost_tsSuf3u_fewer` | trusted dealer | any `≤ t − 1` | OMDL |
| 8 | FROST-Interactive variant, any `t ≤ n` | `Frost.Inter.frostInter_omdl` | trusted dealer, PedPoP | `t − 1` (any: `…_fewer`) | OMDL |
| 9 | **FROST-Interactive exactly as in Figs. 4–5**, any `t ≤ n` | `Frost.Fig5.frostFig5_omdl` | trusted dealer, PedPoP | `t − 1` (any: `…_fewer`) | OMDL |

"OMDL" is the one-more discrete-logarithm assumption, "DL" the discrete-logarithm assumption and
"CDH" computational Diffie–Hellman. Result 4 is called *corrected* because KG20's own argument
misses a term, which this development bounds by CDH (see [ProofGuide.md](ProofGuide.md), Phase 3).

## The layers and where they live

The library was written in phases, and the directory layout follows them. Each layer uses the
ones above it in this table.

| Layer | Directory | Lines | What it holds |
|---|---|---:|---|
| Algebra | `Frost/Group`, `Shamir`, `Feldman`, `PoK` | 900 | Prime-order group setting, polynomials as coefficient vectors, Lagrange interpolation (also "in the exponent"), Feldman commitments, the Schnorr proof of knowledge |
| Phase 1 | `Frost/DKG` | 1,700 | KeyGen as one participant's algorithm, executions against a rushing adversary, and what every execution guarantees; secrecy by simulation |
| Phase 2 | `Frost/Sign` | 1,050 | Preprocessing and signing as functions; correctness, the aggregator's checks, nonce reuse, binding, the signer simulator |
| Phase 3 | `Frost/ROM` | 17,500 | FROST-Interactive and KeyGen as one game with a lazily sampled random oracle; the game hops, rewinding extractors and reductions of KG20 Theorem 1 |
| Phase 4 | `Frost/Plain` | 10,500 | Plain FROST's unforgeability game, the OMDL experiment, the local forking lemma, the OMDL reduction; PedPoP key generation (`PedPoP/`); TS-SUF-3u (`Suf3/`) |
| Phase 5 | `Frost/Inter` | 5,000 | The same for a FROST-Interactive variant whose binding hash covers the whole tuples |
| Phase 6 | `Frost/Fig5` | 13,500 | The same for FROST-Interactive exactly as in Figs. 4–5, which needs a programmed hybrid game |
| Fewer corruptions | `Frost/Fewer` | 8,200 | Wrapper reductions that turn a forger with fewer than `t − 1` corruptions into one with exactly `t − 1` |
| Checks | `Tests` | 900 | Axiom audit, the no-discrete-log audit, test vectors, and the headline theorems applied to a concrete toy instance |

```mermaid
flowchart TD
  Alg["Group · Shamir · Feldman · PoK"] --> DKG["DKG (Phase 1)"]
  Alg --> Sign["Sign (Phase 2)"]
  DKG --> Sign
  Alg --> ROM["ROM (Phase 3): Theorem 1, DL + CDH"]
  DKG --> ROM
  DKG --> Plain["Plain (Phase 4): plain FROST, OMDL"]
  Sign -->|"game = library"| Plain
  ROM -->|"probability and oracle tools"| Plain
  Plain --> PlainPP["Plain/PedPoP"]
  ROM -->|"seeded oracle, rewinding"| PlainPP
  Plain --> Suf3["Plain/Suf3: TS-SUF-3u"]
  Plain --> Inter["Inter (Phase 5)"]
  PlainPP --> InterPP["Inter/PedPoP"]
  Inter --> InterPP
  Inter --> Fig5["Fig5 (Phase 6)"]
  InterPP --> Fig5PP["Fig5/PedPoP"]
  Fig5 --> Fig5PP
  ROM --> FewerROM["Fewer/ROM"]
  PlainPP --> Fewer["Fewer"]
  InterPP --> Fewer
  Fig5PP --> Fewer
```

Phases 4–6 share one proof skeleton (deterministic game runs, the local forking lemma, an OMDL
reduction that answers each signing request with one discrete-log query). Phase 3 is a different
proof: it follows KG20's own argument (simulate the honest signer by programming the random
oracle, extract the corrupted secrets by rewinding, fork once at the end).

## Where to start reading

1. [ReadingLean.md](ReadingLean.md), the first three sections: the notation takes ten minutes and
   every file uses it.
2. `Frost/Plain/Game.lean` and `Frost/Plain/OMDL.lean` (460 lines together): a complete security
   game and a complete assumption. Then the statement of `plainFrost_omdl` at the end of
   `Frost/Plain/Theorem.lean`. This is the shortest path to one full security theorem.
3. [ProofGuide.md](ProofGuide.md), "Phase 4", with the files it names open.
4. From there, by interest: `Frost/DKG/Party.lean` and `Frost/Sign/Protocol.lean` for the protocol
   as code; Phase 6 for the paper's exact protocol; Phase 3 for KG20's Theorem 1.

Each module starts with a header comment that says what it defines, what model it assumes and
which claims it checks; the main theorems carry a docstring starting in bold.

## Checking it yourself

```
lake exe cache get     # Mathlib's compiled files (first build only)
lake build             # the library, the tests and both audits
python3 scripts/gen_docs.py --check    # the generated pages and quoted statements are current
```

A green `lake build` means: every proof was accepted by the kernel, no declaration uses a
non-standard axiom, and no named reduction is built from a classical discrete logarithm. The
build also evaluates a 2-of-3 run of KeyGen and signing over `ZMod 101` (`Tests/Vectors.lean`,
`Tests/SignVectors.lean`) and applies the headline theorems to that toy setup
(`Tests/Instances.lean`), which shows that their hypotheses can be met.
