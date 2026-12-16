# How to read the Lean code

This page explains the notation and the recurring patterns, so that a statement such as
`plainFrost_omdl` can be read without knowing the libraries behind it. It assumes you know what a
Schnorr signature and a security game are, and a little Lean (what `def`, `theorem` and `:=`
mean). Names of Lean objects are in `code font`; look any of them up in
[reference/Definitions.md](reference/Definitions.md).

## 1. The group

Lean's `G` is the group and `F` the scalar field, written **additively**, as in the Schnorr
formalization of the VCVio library:

| Paper | Lean | Read as |
|---|---|---|
| `g^x` | `x • g` | scalar `x : F` times the generator `g : G` |
| `g^x · h^y` | `x • g + y • h` | |
| `∏ φⱼ` | `∑ j, φ j` | |
| group of prime order `q` with generator `g` | `IsGenerator F g` | `x ↦ x • g` is a bijection `F → G` |

`F` is any field and `G` any `F`-module; for `F = ZMod q` this is a group of prime order `q`.
Most unforgeability theorems need less than a generator: `hinj : Function.Injective (· • S.g)`.
`IsGenerator.dlog` is the (non-computable) discrete logarithm. It appears in statements and
proofs, never in a protocol algorithm or a reduction (the build checks the latter).

`Setup n F G Ctx` (`Frost/DKG/Party.lean`) bundles the public parameters: the generator `S.g`,
the participants' evaluation points `S.pt : Fin n → F` (distinct, non-zero) and a context string.
Participants are `Fin n`, the numbers `0, …, n − 1`. The threshold is written `d + 1` (or `T + 1`),
so that `d` is the degree of the sharing polynomial and `Fin (d + 1) → F` its coefficient vector.
`evalCoeffs a x` evaluates such a vector as a polynomial; `lagrangeAtZero S pt i` is the Lagrange
coefficient `λᵢ`.

## 2. Probability and oracles (VCVio)

All randomness and all oracle access use the [VCVio](https://github.com/Verified-zkEVM/VCVio)
library.

| Lean | Meaning |
|---|---|
| `ProbComp α` | a probabilistic computation returning an `α` (it can only flip coins) |
| `$ᵗ T` | sample uniformly from the finite type `T`; needs `[SampleableType T]` |
| `do let x ← c; …` | run `c`, call its result `x`, continue (ordinary monadic notation) |
| `Pr{let x ← c}[P x]` | the probability that `P x` holds when `x` is drawn by running `c`; a number in `ℝ≥0∞` |
| `c₁ =ᵈ c₂` | `c₁` and `c₂` have the same output distribution |
| `OracleComp spec α` | a computation that may query the oracles described by `spec` |
| `D →ₒ F` | the specification of one oracle taking a `D` and answering an `F` (a hash function) |
| `spec₁ + spec₂` | both families of oracles; a query is `.inl q` or `.inr q` |
| `QueryImpl spec m` | a *handler*: for each query of `spec`, how to answer it in the monad `m` |
| `simulateQ impl comp` | run `comp`, answering its queries with the handler `impl` |
| `StateT σ m` | computations in `m` that carry a state `σ`; `(c.run s)` returns the result and the final state, `c.run' s` only the result |
| `randomOracle`, `romImpl` | the handler of a **lazily sampled random oracle**: its state is a cache; a new point gets a fresh uniform answer, a repeated point the cached one |
| `oa.IsQueryBoundP p q` | on every execution path, `oa` makes at most `q` queries satisfying `p` |

Two facts about `ℝ≥0∞` (the extended non-negative reals, where probabilities live) matter for
reading bounds: subtraction is **truncated** (`a - b = 0` when `b ≥ a`), so a bound such as
`ε (ε/q − 1/|F|) − … ≤ Adv` is true but says nothing when the left side truncates to `0`; and
`x⁻¹` is `1/x`, with `(Fintype.card F : ℝ≥0∞)⁻¹` being `1/|F|`.

## 3. How a security game is written

Every unforgeability game in Phases 4–6 has the same five parts. `Frost/Plain/Game.lean` is the
smallest complete example (284 lines).

1. **The forger** is a structure with a random tape and a computation with oracle access:

    ```lean4
    structure PForger (n π : ℕ) (F G M : Type) where
      Tape : Type
      gen : ProbComp Tape
      main : Tape → (Fin n → F) → G → (Fin n → G) → OracleComp (PSp n π F G M) (M × G × F)
    ```

    `main` receives the corrupted shares, the group key and the verification shares, may query the
    random oracle and the honest participants (`PSp` is the sum of both), and outputs a forgery
    `(m, R, z)`. It is an arbitrary function: nothing bounds its running time. Its number of
    queries is bounded by hypotheses of the theorems (`IsQueryBoundP`).

2. **The requests** the forger can send to honest participants are an inductive type (`PQ`:
    `prep i`, `sign i m B`, `setOff Δ δ`), each with its answer type (`PQ.Range`).

3. **The honest participants** are a handler with a state: `honestImpl : QueryImpl (PGS …)
    (StateT (PSt …) (OracleComp (PH …)))`. The state `PSt` records what was published, which nonces
    were used, and one record (`Rec`) per answered signing request. This handler *is* the protocol
    as the forger sees it; reading `signH` is reading Fig. 3 from the signer's side.

4. **A game run** (`oaGame`) runs the forger against the handler and then makes the hash query
    needed to check the forgery. **The game** (`realGame`) draws the secrets and runs `oaGame`
    against the lazily sampled random oracle, returning a `Bool`.

5. **The win condition** is a predicate on the result (`Win`): the forgery verifies, and it is
    not one of the signatures the honest participants helped produce.

The Phase 3 game (`Frost/ROM/Interactive.lean`) is organised differently, because its proof
rewinds the forger: the forger is a structure of *stages* (`Forger.kg1`, `kg2`, `next`, `prep1`,
`prep2`), each an oracle computation, and `Forger.toComp` composes them with the honest
participant's programs (`realProg`).

## 4. How a security theorem is stated

There is no "for every efficient adversary, the advantage is negligible". A theorem names a
concrete adversary against the assumption and relates two probabilities:

```
f(Pr[forger wins the game])  ≤  Pr[named adversary wins the assumption's experiment]
```

For example, in `plainFrost_omdl` the right side is
`Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e A))}[b = true]`: the probability that
the adversary `cached (redBL S e A)`, built from the forger `A`, wins the OMDL experiment with
`2nK + 1` challenges. To trust the theorem as a security statement you read three definitions:
the game (`realGame`), the experiment (`omdlExp`) and, if you care that the reduction is
efficient, the adversary (`redBL`). [Theorems.md](Theorems.md) quotes them.

Hypotheses you will meet:

| Hypothesis | Meaning |
|---|---|
| `(e : Fin d ↪ Fin n)` | the `d` corrupted participants (an injection, so they are distinct) |
| `(hinj : Function.Injective (· • S.g : F → G))` | distinct scalars give distinct points |
| `(hg : IsGenerator F S.g)` | `G` is generated by `g` |
| `(hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)` | the forger makes at most `qH` hash queries (`.inl` queries), whatever its inputs |
| `(hS : … IsQueryBoundP (fun t => isSignQ t = true) qS)` | at most `qS` signing requests |
| `(hA : A.Bounded qA)` (Phase 3) | every stage of the forger makes at most `qA` hash queries |
| `(hπ : 0 < π)` | preprocessing batches are non-empty |
| `[Fintype F]`, `[Finite G]`, `[Finite M]` | finiteness, so that a uniformly random function on the hash domain exists |
| `[DecidableEq G]`, … | equality can be decided (needed to *define* the games) |

## 5. Proof techniques that recur

These are the ideas behind most of the 58,000 lines. [ProofGuide.md](ProofGuide.md) says where
each is used.

* **Lazy equals eager.** A lazily sampled random oracle gives the same distribution as drawing a
  whole random function `H : D → F` first (`Frost.Plain.lazy_eq_eager`). After this step a game
  run is a *deterministic* function of `H` and the secrets.
* **Deterministic runs.** `runH H oa L` evaluates an oracle computation against a fixed function
  `H`, extending the log `L` of queried points; `outH` is its output and `logH` its log
  (`Frost/Plain/Eager.lean`). The `Bridge.lean` files give each game a pure handler (`implP`,
  `gameP`) and state its invariants (`RecInv`).
* **The local forking lemma** (`Frost.Plain.localFork`, after Bellare–Dai–Li). If a run on `H`
  is accepted with probability `acc` and its *target point* (the forgery's `H₂` query) is among
  at most `q` logged points, then rerunning with only the answer at the target replaced by a
  fresh `c` gives two accepted runs with the same target and different answers (`ForkOK`) with
  probability at least `acc (acc/q − 1/|F|)`.
* **Identical until bad.** Two games that behave the same unless a flag is raised differ by at
  most the probability of the flag (VCVio's stateful-handler lemmas; used in Phase 3's hops and
  Phase 6's hop).
* **Intertwining and coupling.** To show two handlers give the same distribution, exhibit a map
  (or a probabilistic "fill") between their states that commutes with every step
  (`QueryImpl.IntertwinesOn`, `Frost/ROM/Couple.lean`, `Frost/Fewer/Wrap.lean: sim_wrap`).
* **Seeded oracles and rewinding with retries.** To extract a secret from a proof of knowledge,
  the proof answers hash queries from a list (a *seed*) and reruns a stage with a fresh seed from
  the position of the proof's challenge, up to `N` times (`Frost/ROM/SeedRO.lean`,
  `RetryFork.lean`, `Extract.lean`). The failure probability is at most `Q (1/(N+1) + N/|F|)`.
* **Wrapper reductions.** A forger with fewer corruptions is wrapped into one with exactly
  `t − 1`: the wrapper corrupts extra participants and plays them honestly (`Frost/Fewer/`).

## 6. Naming conventions

Names are short because they are used thousands of times. The patterns:

| Pattern | Meaning | Examples |
|---|---|---|
| suffix `I` | the Phase 5 game (FROST-**I**nteractive variant) | `IForger`, `realGameI`, `WinI`, `redI`, `coreI` |
| suffix `5`, `G`, `1` | Phase 6: the exact Fig. **5** game (`…5`, handlers `…G`), its hybrid G**1** (`…1`) | `Forger5`, `realGame5`, `sign1G`, `game1`, `Win1` |
| prefix `pp`, `PP` | **P**ed**P**oP key generation | `ppGame`, `PPForger`, `PPBounded` |
| suffix `P` | a **p**ure version against a fixed function `H` | `implP`, `gameP`, `runP` |
| suffix `L` | **l**azy oracle (`redBL`) or secrets from a **l**ist (`realGame5L`) | |
| suffix `F` | a game with a separate threshold, for **f**ewer corruptions | `realGameIF`, `realGame5F` |
| `A`, `B` after a name in `Suf3/` | the two cases of the TS-SUF-3u proof | `WinA`, `redBLA`, `redBLB` |
| `red…`, `core…`, `outB…` | the OMDL adversary, its computation, and its analysis version with the true discrete-log oracle | `redBL`, `core`, `outB` |
| `toB`, `bMain`, `bGen` | the PedPoP reduction as a trusted-dealer forger ("adversary **B**") | |
| `wrap…` | a wrapper forger for fewer corruptions | `wrapI`, `wrap5`, `wrapP` |
| `oa…` | an **o**racle computation ("oracle algorithm") for a whole game run | `oaGame`, `oaS`, `oaI`, `oa5` |
| `sec…` | the game's **sec**rets as one sample | `secS`, `secS1` |
| `tgt…` | the fork's **t**ar**g**e**t** point | `tgtP`, `tgt1` |
| `…Impl` | a handler (`QueryImpl`) | `honestImpl`, `gameImpl`, `simImpl`, `extImpl` |
| `…Prog` | one program of the Phase 3 honest participant | `kg1Prog`, `sign2Prog` |
| `…_evalDistEq`, `…_eq` | two computations have the same distribution | `secrets_evalDistEq` |
| `…_le` | a probability bound | `ppGame_le`, `bad_le_cdh` |
| `…_bound`, `…_boundD` | a query bound (`IsQueryBoundP`) | `core_bound` |
| `…_good` | the reduction succeeds on a successful fork | `outB_good`, `outB5_good` |

In Phase 3 the successive games of the chain are handlers named after what they add:
`realProg` (real) → `ghostImpl` → `simImpl` (signing simulated) → `simPImpl` (honest batch proofs
simulated) → `extImpl` (corrupted secrets extracted) → `extImplK` (extracted keys used) →
`extImplW` (honest KeyGen simulated from the DL challenge `ω`). Their states grow accordingly:
`GState` → `XState` (plus `Ghost` bookkeeping) → `PState` → `EState`.

Common variable names: `S` the `Setup`; `e` the corrupted participants; `h` an honest
participant; `A` the forger; `ω` its tape; `H` a hash function as a total function; `c'` the
replaced answer of the fork; `st` an honest state; `B` a commitment list; `m` a message; `ρ`
binding factors; `Y` the group key; `sh` the shares; `ns` the honest nonces; `K` the number of
nonce pairs (or tuples) per participant; `π` the batch size; `qH`, `qS`, `qO` query bounds.

## 7. Reading a file

Every module starts with a header comment (`/-! … -/`) that states what it defines, the model,
and a list of "Checked claims". Sections are introduced by `/-! ## … -/`. A docstring that starts
in **bold** marks a definition or theorem that the header or the documentation refers to.
Before a theorem you will often see

```lean4
omit [DecidableEq F] [SampleableType F] in
```

which only says that the theorem does not need these section-wide assumptions; skip it. A proof
that starts with `classical` uses classical logic to decide equalities inside the proof; this
does not affect what is proved.
