# The statements that are proved

This page lists the main theorems with their exact Lean statements and says, symbol by symbol,
what they mean. The Lean code blocks are copied from the sources by `scripts/gen_docs.py`, so
they are the statements the kernel checked. [ReadingLean.md](ReadingLean.md) explains the
notation; [ProofGuide.md](ProofGuide.md) explains the proofs.

A statement quoted here shows the arguments written in the theorem itself. Arguments declared
earlier in the file with `variable` (typically the setup `S`, the corrupted participants `e`, the
forger `A` and its query bounds) are named in the text below the block.

Contents: [assumptions](#1-the-assumptions) · [plain FROST](#2-plain-frost) ·
[PedPoP](#3-plain-frost-with-pedpop-key-generation) · [TS-SUF-3u](#4-ts-suf-3u) ·
[FROST-Interactive](#5-frost-interactive) · [KG20 Theorem 1](#6-kg20-theorem-1) ·
[fewer corruptions](#7-fewer-corruptions) · [KeyGen](#8-key-generation) ·
[signing](#9-signing) · [sanity checks](#10-sanity-checks)

## 1. The assumptions

Three experiments are used. None is an axiom: each is a definition, and each security theorem
bounds the probability that a named adversary wins one of them.

### One-more discrete logarithm (OMDL)

<!-- lean:def Frost/Plain/OMDL.lean omdlExp -->
```lean4
/-- **The OMDL experiment**: all `k + 1` logarithms, with at most `k` oracle queries. -/
noncomputable def omdlExp (g : G) (k : ℕ) (B : OMDLAdv F G k) : ProbComp Bool := do
  let xs ← ($ᵗ (Fin (k + 1) → F) : ProbComp _)
  let z ← (simulateQ (coinsI (σ := ℕ) + countDL g) (B fun i => xs i • g)).run 0
  pure (decide (z.1 = xs ∧ z.2 ≤ k))
```
<!-- /lean -->

The experiment draws `k + 1` uniform scalars `xs`, gives the adversary `B` the challenges
`xs i • g`, and runs it with two oracles: coins, and a discrete-logarithm oracle (`countDL`) that
answers `dlogOf g P` and counts the call. `B` wins if it outputs every `xs i` after at most `k`
oracle calls. The adversary type is

<!-- lean:def Frost/Plain/OMDL.lean OMDLAdv -->
```lean4
/-- An OMDL adversary against `k + 1` challenges. -/
abbrev OMDLAdv (F G : Type) (k : ℕ) :=
  (Fin (k + 1) → G) → OracleComp (OSpec F G) (Fin (k + 1) → F)
```
<!-- /lean -->

`cached B` is `B` with a cache in front of the oracle, so repeated questions are not counted
twice; `omdlExp_cached` proves that this is the same as counting distinct points.

### Discrete logarithm (DL) and computational Diffie–Hellman (CDH)

These are VCVio's definitions (`VCVio/CryptoFoundations/HardnessAssumptions/DiffieHellman.lean`):

```lean4
def dlogExperiment (g : G) (adversary : DLogAdversary F G) : ProbComp Bool := do
  let x ← $ᵗ F
  let x' ← adversary g (x • g)
  return decide (x' = x)

def cdhExperiment (g : G) (adversary : CDHAdversary F G) : ProbComp Bool := do
  let a ← $ᵗ F; let b ← $ᵗ F
  let h ← adversary g (a • g) (b • g)
  return decide (h = (a * b) • g)
```

## 2. Plain FROST

*Model*: `n` participants, threshold `d + 1`, a trusted dealer, the `d` participants `e`
corrupted from the start, every other participant an honest signer, the forger also acting as
aggregator and choosing the signing set of every request. File: `Frost/Plain/Game.lean`.

The game and its win condition:

<!-- lean:def Frost/Plain/Game.lean realGame -->
```lean4
/-- **The unforgeability game of plain FROST** with threshold `d + 1`, the corrupted
participants `e`, and `K` nonce pairs per participant: the dealer's polynomial, the nonces and
the forger's tape are drawn, then the run uses the lazily sampled random oracle. -/
noncomputable def realGame (A : PForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).run' ∅
  pure (decide (Win S r r.c))
```
<!-- /lean -->

<!-- lean:def Frost/Plain/Game.lean Win -->
```lean4
/-- **The forgery wins** with challenge `v`: it is valid, and no honest participant answered a
signing request on its message with its group commitment. -/
def Win (r : PRes n F G M) (v : F) : Prop :=
  (∀ q ∈ r.st.recs, ¬ (q.m = r.m ∧ q.R = r.R)) ∧ r.z • S.g = r.R + v • r.Y
```
<!-- /lean -->

`realGame` draws the dealer's polynomial `f`, the honest nonces `ns` and the forger's tape, and
runs `oaGame` (the forger against the honest participants) with a lazily sampled random oracle.
The result `r` holds the forgery `(r.m, r.R, r.z)`, the final honest state `r.st`, the challenge
`r.c = H₂(R, Y, m)` and the key `r.Y`. `Win` is the **strong** condition: the signature verifies,
and no honest participant answered a request on message `m` whose group commitment was `R`.

The theorem:

<!-- lean:stmt Frost/Plain/Theorem.lean plainFrost_omdl -->
```lean4
theorem plainFrost_omdl [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
    (e : Fin d ↪ Fin n) [SampleableType F] [Fintype F] [Finite G] [Finite M]
    (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    Pr{let b ← realGame (K := K) S e A}[b = true] *
        (Pr{let b ← realGame (K := K) S e A}[b = true] / ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e A))}[b = true]
```
<!-- /lean -->

**In words.** Let `ε` be the probability that the forger `A` wins `realGame`, and
`q = qH + (n + 1) qS + 1` (its hash queries, plus the `n + 1` hash queries each signing request
causes, plus one for the final check). Then

```
ε (ε / q − 1/|F|) − (2q)² / |F|   ≤   Pr[cached (redBL S e A) wins OMDL with 2nK + 1 challenges]
```

**Reading the statement.**

* `S`, `e`: the setup and the corrupted participants. `K`: nonce pairs per participant.
* `hinj`: `x ↦ x • g` is injective.
* `hH`, `hS`: `A` makes at most `qH` hash queries and `qS` signing requests, for every tape and
  input.
* The first two lines of the conclusion are `ε * (ε / q − 1/|F|)`; the third subtracts
  `(2q)²/|F|` (collisions between the two runs of the fork).
* `omdlExp S.g (2 * (n * K)) …`: `k = 2nK`, so `2nK + 1` challenges and at most `2nK` queries.
* `redBL S e A` (`Frost/Plain/Lazy.lean`) is the reduction: it uses the first challenge as the
  group key, the others as the honest nonce commitments, answers each signing request with one
  discrete-log query, runs the forger twice, and solves for every challenge.

The subtraction is truncated at `0`, so the bound is informative when `ε > q/|F|` roughly.

## 3. Plain FROST with PedPoP key generation

*Model*: as above, but the key comes from KG20's KeyGen (Fig. 1) run with the forger, who is
rushing in both rounds. Game: `ppGame` in `Frost/Plain/PedPoP/Game.lean`.

<!-- lean:stmt Frost/Plain/PedPoP/Theorem.lean plainFrostPedPoP_omdl -->
```lean4
theorem plainFrostPedPoP_omdl [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
    [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
    (h : Fin n) (hh : h ∉ corrSet e) (hinj : Function.Injective (· • S.g : F → G))
    (A : PPForger n d π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS) (N : ℕ) :
    let Q := q₁ + d + q₂ + qM
    let q := q₁ * (1 + d * N) + q₂ + qM + (n + 1) * qS + 1
    let ε := Pr{let b ← ppGame (K := K) S e A}[b = true] -
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹))
    ε * (ε / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e (toB S e h A Q N)))}[b = true]
```
<!-- /lean -->

**In words.** With `q₁`, `q₂` the forger's hash queries in the two KeyGen rounds, `qM` and `qS`
its hash queries and signing requests afterwards, and `N` a free parameter (the number of times
the reduction may rerun KeyGen round 1 per corrupted proof):

* `Q = q₁ + d + q₂ + qM` is the length of the seed the reduction uses;
* `ε` is the forger's success probability in `ppGame` **minus** the extraction loss
  `d Q (1/(N+1) + N/|F|)`;
* the bound has the same shape as in section 2, with `q = q₁ (1 + d N) + q₂ + qM + (n+1) qS + 1`,
  against the adversary `cached (redBL S e (toB S e h A Q N))`.

`h` is any honest participant (`hh : h ∉ corrSet e`); in the reduction it is the one holding the
OMDL challenge. `toB` (`Frost/Plain/PedPoP/Red.lean`) turns the PedPoP forger into a
trusted-dealer forger; the theorem is `plainFrost_omdl` applied to it.

## 4. TS-SUF-3u

*Notion*: the game of section 2 with any number `c` of corrupted participants and threshold
`c + m + 1`, won by a forgery that is not *trivial* in the sense of Bellare et al.'s TS-SUF-3,
except that an honest signer's nonce pair counts only while unused (hence the `u`). Definitions:
`Frost/Plain/Suf3/Defs.lean` (`trivLRu`, `WinSUF3u`).

<!-- lean:stmt Frost/Plain/Suf3/Fewer.lean plainFrost_tsSuf3u_fewer -->
```lean4
theorem plainFrost_tsSuf3u_fewer (e' : Fin (c + m) ↪ Fin n)
    (he' : ∀ j, e' (Fin.castAdd m j) = e j) (hinj : Function.Injective (· • S.g : F → G))
    (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    let q := qH + (n + 1) * qS + 1
    let εA := Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      Acc (oaSC S e A s) tgtP (WinA S m) H]
    let εB := Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H]
    Pr{let b ← tsSuf3uGame (K := K) (T := c + m) S e A}[b = true] ≤
        εA + εB + (q ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ +
          ((n * K ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ∧
      εA * (εA / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
          ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
        Pr{let b ← omdlExp S.g (2 * (n * K) + m) (cached (redBLA S e e' A))}[b = true] ∧
      εB * (εB / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) ≤
        Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBLB S e (T := c + m) A))}[b = true]
```
<!-- /lean -->

**In words.** The theorem is a conjunction of three inequalities:

1. `Pr[TS-SUF-3u forgery] ≤ εA + εB + q²/|F| + nK²/|F|`, where `εA` and `εB` are the
   probabilities of two cases (the forged request has too few honest answers; or it has an
   honest member with an unused nonce pair that did not answer);
2. `εA (εA/q − 1/|F|) − (2q)²/|F| ≤` the OMDL advantage of `cached (redBLA S e e' A)` with
   `2nK + m + 1` challenges;
3. `εB (εB/q − 1/|F|) ≤` the OMDL advantage of `cached (redBLB S e A)`.

`e'` extends `e` by `m` further participants (`he'`), whose shares the first reduction receives
as challenges. `tsSuf2_le_tsSuf3u` and `win_le_tsSuf3u` show that TS-SUF-2 and the strong win
condition of section 2 are implied.

## 5. FROST-Interactive

### Exactly as in KG20 Figs. 4–5

*Model*: trusted dealer, `d` corrupted participants, forger as aggregator and network; honest
participants run preprocessing (three requests per batch) and two-round signing. Game:
`realGame5` in `Frost/Fig5/Game.lean`; win condition `Win5`, as strong as in section 2.

<!-- lean:stmt Frost/Fig5/Theorem5.lean frostFig5_omdl -->
```lean4
theorem frostFig5_omdl [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (hπ : 0 < π) :
    (Pr{let b ← realGame5 S e A}[b = true] - badHop n π qH qO (Fintype.card F)) *
        ((Pr{let b ← realGame5 S e A}[b = true] - badHop n π qH qO (Fintype.card F)) /
            (q5 n π qH qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
      (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := qO + 1) A))}[b = true]
```
<!-- /lean -->

Declared before the theorem: the setup `S`, the corrupted participants `e`, the forger `A`, and
its bounds `hH` (at most `qH` hash queries) and `hO` (at most `qO` requests to honest
participants, of any kind).

**In words.** With `ε' = Pr[A wins realGame5] − badHop` and `q = q5 n π qH qO`
(`= qH + qO (6π + 2n + 5) + 1`):

```
ε' (ε' / q − 1/|F|) − (2q)²/|F| − q/|F|   ≤   Pr[cached (red5 S e A) wins OMDL]
```

with `Lc5 n π qO + 1 = 2 qO (2π + 2) + 1` challenges. `badHop` (`Frost/Fig5/Hazard5.lean`) is the
cost of replacing the game by a hybrid in which batch secrets are derived from the oracle; it is
of order `(qH + qO)² (π + n) / |F|`.

### The variant of Phase 5

`Frost.Inter.frostInter_omdl` (`Frost/Inter/Theorem.lean`) is the same statement, with the bound
of section 2 and `q = qH + 2n qO + 1`, for a variant whose binding hash `H_ρ(m, B)` covers each
listed participant's whole tuple `(D, E, A, B)`. It was proved first; the exact protocol needed
the hybrid above.

<!-- lean:stmt Frost/Inter/Theorem.lean frostInter_omdl -->
```lean4
theorem frostInter_omdl [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
    (e : Fin d ↪ Fin n) [SampleableType F] [Fintype F] [Finite G] [Finite M]
    (hinj : Function.Injective (· • S.g : F → G)) (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    Pr{let b ← realGameI (K := K) S e A}[b = true] *
        (Pr{let b ← realGameI (K := K) S e A}[b = true] / ((qH + 2 * n * qO + 1 : ℕ) : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + 2 * n * qO + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e A))}[b = true]
```
<!-- /lean -->

### With PedPoP key generation

`Frost.Inter.PedPoP.frostInterPedPoP_omdl` and `Frost.Fig5.PedPoP.frostFig5PedPoP_omdl` are to
the two theorems above what section 3 is to section 2. Here `qS` bounds all of the forger's
requests to honest participants after KeyGen (preprocessing and both signing rounds), and the
reduction itself makes one more (`qO = qS + 1`, the key-offset request).

<!-- lean:stmt Frost/Fig5/PedPoP/Theorem.lean frostFig5PedPoP_omdl -->
```lean4
theorem frostFig5PedPoP_omdl [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
    [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
    (h : Fin n) (hh : h ∉ corrSet e) (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (A : PPForger5 n d π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS) (N : ℕ) :
    let Q := q₁ + d + q₂ + qM
    let qH := q₁ * (1 + d * N) + q₂ + qM
    let qO := qS + 1
    let ε := Pr{let b ← ppGame5 S e A}[b = true] -
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) -
        badHop n π qH qO (Fintype.card F)
    ε * (ε / (q5 n π qH qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
        (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := qO + 1) (toB5 S e h A Q N)))}[
        b = true]
```
<!-- /lean -->

## 6. KG20 Theorem 1

*Model* (`Frost/ROM/Interactive.lean`): `n = t = d + 1` participants, one honest participant
`h`, a deterministic forger given as stages (KeyGen round 1 and 2, a main step choosing the next
action, two preprocessing rounds) that controls everyone else; KeyGen is PedPoP; one random
oracle; the forger wins with a valid signature on a message never submitted to signing round 1.

<!-- lean:stmt Frost/ROM/Theorem1Final.lean theorem1 -->
```lean4
theorem theorem1 [Fintype F] [SampleableType G] (hπ : 0 < π) {qA : ℕ} (hA : A.Bounded qA)
    (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    let eps := Pr{let x ← realGame S h A}[x = true] -
      (cdhTerm S h hg A Q N qA + 3 * statW A Q N qA)
    eps * (eps / ((qB A (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB S h hg A Q N))
          (qB A (d := d) qA)))}[x = true]
```
<!-- /lean -->

Declared before the theorem: `S`, `h`, the generator hypothesis `hg : IsGenerator F S.g`, the
forger `A`, and the extraction parameters `Q` (seed length) and `N` (number of reruns).

**In words.** Let

```
eps = Pr[A wins realGame] − (cdhTerm + 3 · statW)
```

Then `eps (eps / (qB + 1) − 1/|F|)` is at most the probability that the named solver computes a
discrete logarithm (`DiffieHellman.dlogExperiment`). The solver is VCVio's forking reduction for
Schnorr signatures (`Schnorr.dlogReduction`) applied to `advX S.g (bodyB …)`, a Schnorr
forger with no signing queries that runs the whole simulated game.

* `cdhTerm` is `∑_{k ≤ nR} (Lcap + 1) · Pr[cdhAdv k wins CDH]`: a sum of advantages of named CDH
  adversaries. KG20's theorem has no such term; see [ProofGuide.md](ProofGuide.md).
* `statW` is an explicit statistical term (extraction failures, failed programming, hash
  collisions) of order `nR · d · Q / (N + 1)` plus terms in `1/|F|`.
* `qB` is the solver's hash-query budget, derived from `A.q` (the number of main steps) and `qA`.
* `hA : A.Bounded qA`: each stage makes at most `qA` hash queries. `hQ`: the seed is long enough.

`theorem1_dlogFree` (`Frost/ROM/Theorem1DlogFree.lean`) is the same statement with reductions
`bodyB0`, `cdhAdv0` that do not take `hg`, so they visibly use no discrete logarithm.

## 7. Fewer corruptions

Sections 2–6 assume exactly `t − 1` corrupted participants. These theorems remove that:

| Theorem | File | Statement |
|---|---|---|
| `plainFrost_tsSuf3u_fewer` | `Frost/Plain/Suf3/Fewer.lean` | section 4 (already for any `c`) |
| `plainFrostPedPoP_omdl_fewer` | `Frost/Fewer/PlainPedPoP.lean` | section 3 with `c` corruptions, threshold `c + m + 1` |
| `frostInter_omdl_fewer`, `frostInterPedPoP_omdl_fewer` | `Frost/Fewer/Inter.lean`, `InterPedPoP.lean` | section 5, variant |
| `frostFig5_omdl_fewer`, `frostFig5PedPoP_omdl_fewer` | `Frost/Fewer/Fig5.lean`, `Fig5PedPoP.lean` | section 5, exact |
| `theorem1_fewer` | `Frost/Fewer/ROM/Theorem.lean` | section 6 with any honest set `H ∋ h` (still `n = t`) |

Each has the shape of its `t − 1` counterpart with the forger replaced by a *wrapper* (`wrapI`,
`wrap5`, `wrapPP`, …) and slightly larger query counts. For example:

<!-- lean:stmt Frost/Fewer/Fig5.lean frostFig5_omdl_fewer -->
```lean4
theorem frostFig5_omdl_fewer [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (hπ : 0 < π)
    (A : Forger5 n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    (Pr{let b ← realGame5F S e (c + m) A}[b = true] -
          badHop n π (qH + qO * hcost n) qO (Fintype.card F)) *
        ((Pr{let b ← realGame5F S e (c + m) A}[b = true] -
            badHop n π (qH + qO * hcost n) qO (Fintype.card F)) /
            (q5 n π (qH + qO * hcost n) qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * q5 n π (qH + qO * hcost n) qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
      (q5 n π (qH + qO * hcost n) qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e' (NB := qO + 1) (wrap5 S e e' qO A)))}[
        b = true]
```
<!-- /lean -->

Here `e : Fin c ↪ Fin n` are the corrupted participants, the threshold is `c + m + 1`
(`realGame5F S e (c + m) A`), and `e'` extends `e` by `m` participants that the wrapper
`wrap5 S e e' qO A` corrupts and plays honestly.

## 8. Key generation

These hold for **every** execution of KeyGen against a static, rushing adversary `A`, for every
hash function `H` and any number of corruptions (`Frost/DKG/Execution.lean` defines executions).

<!-- lean:stmt Frost/DKG/Properties.lean agreement -->
```lean4
theorem agreement {i j : Fin n} {o₁ o₂ : KeyShare n F G}
    (h₁ : output S H coins A i = .ok o₁) (h₂ : output S H coins A j = .ok o₂) :
    o₁.groupKey = o₂.groupKey ∧ o₁.verificationShares = o₂.verificationShares
```
<!-- /lean -->

Two participants that finish agree on the group key and on all verification shares.

<!-- lean:stmt Frost/DKG/Properties.lean committed_secret -->
```lean4
theorem committed_secret :
    let A' := committedCoeffs H coins A hg
    (∀ B : Fin t → F, commit S.g B = ∑ l, (broadcast S H coins A l).commitment ↔ B = A') ∧
    groupKey (broadcast S H coins A) = A' 0 • S.g ∧
    (∀ j, verificationShare S (broadcast S H coins A) j = evalCoeffs A' (S.pt j) • S.g) ∧
    (∀ i, i ∉ A.corrupt → ∀ o, output S H coins A i = .ok o →
      o.secretShare = evalCoeffs A' (S.pt i)) ∧
    (∀ P : Finset (Fin n), t ≤ P.card →
      ∑ j ∈ P, lagrangeAtZero P S.pt j * evalCoeffs A' (S.pt j) = A' 0)
```
<!-- /lean -->

With `g` a generator there is exactly one coefficient vector `A'` committed by the sum of the
broadcast commitments; the group key is `A' 0 • g`; every verification share is the committed
polynomial at that participant's point; every honest participant that finishes holds its value
of that polynomial; and any `t` of those values interpolate to `A' 0`.

<!-- lean:stmt Frost/DKG/Secrecy.lean keyGen_secrecy -->
```lean4
theorem keyGen_secrecy (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} (hT : ∀ O, (AF O).corrupt = T) (hcard : T.card < d + 1)
    (hF : d + 1 ≤ Fintype.card F) (h : Fin n) (x : F) :
    realGame S AF h x =ᵈ keyGenSimulator S AF T (by omega) hF h (x • S.g)
```
<!-- /lean -->

For an adversary corrupting the set `T` of fewer than `d + 1` participants, whose strategy `AF`
may depend on the whole random oracle: its entire view of the real execution in which the honest
participant `h` has secret `x` has **the same distribution** as the output of the explicit
simulator `keyGenSimulator`, which is given only `x • g`. The oracle here is a uniformly random
function handed to the adversary in full (not the query-based model of sections 2–6).

Also in `Properties.lean`: `no_false_blame` (an abort never blames an honest participant),
`verificationShare_eq`, `sum_lagrange_verificationShares`, `honest_shares_reconstruct`.

## 9. Signing

<!-- lean:stmt Frost/Sign/Correctness.lean honest_signing_valid -->
```lean4
theorem honest_signing_valid (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G)
    (Yv : Fin n → G) (m : M) (B : CommitmentList n G) (A : Fin t → F)
    (ht : t ≤ (signers B).card) (s : Fin n → F)
    (hs : ∀ i ∈ signers B, s i = evalCoeffs A (S.pt i)) (hY : Y = A 0 • S.g)
    (hYv : ∀ i ∈ signers B, Yv i = s i • S.g) (st st' : Fin n → List (NoncePair F))
    (z : Fin n → F)
    (hz : ∀ i ∈ signers B, signShare S H₁ H₂ MsgValid Y i (s i) (st i) m B = .ok (z i, st' i)) :
    ∃ σ, aggregate S H₁ H₂ Y Yv m B z = .ok σ ∧ SchnorrValid S.g H₂ Y m σ
```
<!-- /lean -->

If the signers of `B` (at least `t`) hold shares `s i` of a polynomial `A` with key
`Y = A 0 • g`, and each of them answers the request (`signShare … = .ok …`), then the aggregator
outputs a signature and it is a valid Schnorr signature under `Y`.

<!-- lean:stmt Frost/Sign/Aggregation.lean aggregate_valid -->
```lean4
theorem aggregate_valid (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (z : Fin n → F) (σ : Signature F G) (hB : (B.map Entry.id).Nodup)
    (hY : ∑ i ∈ signers B, lam S B i • Yv i = Y)
    (h : aggregate S H₁ H₂ Y Yv m B z = .ok σ) : SchnorrValid S.g H₂ Y m σ
```
<!-- /lean -->

Whatever the signers send: if the aggregator outputs `σ`, then `σ` is valid, provided the
verification shares of the selected (distinct) signers interpolate to `Y`.

Further results in `Frost/Sign/`: single-use nonces (`usedPairs_nodup`, `reuse_rejected`), what
nonce reuse leaks (`nonce_reuse_reveals_share`), and the simulator of an honest signer
(`realSigner_evalDistEq_simSigner`).

## 10. Sanity checks

A security theorem about a game in which honest participants never answer would be true and
useless. Two kinds of checks guard against that.

* **Honest flows succeed** (`Complete.lean` in `Frost/ROM`, `Frost/Plain`, `Frost/Inter`,
  `Frost/Fig5`): in each game an honest execution passes every check, the signing oracles
  answer, and the answers of `t` or more signers aggregate to a valid signature. For plain FROST
  the game's signing is proved equal to the library of section 9 (`signH_response_eq`).
* **The hypotheses can be met** (`Tests/Instances.lean`): the theorems of sections 2, 3, 5 and 6
  are applied to a concrete setup (`ZMod 101`, three participants) and a forger that asks
  nothing, with every instance argument and hypothesis supplied.
