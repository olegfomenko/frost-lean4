# Plan: FROST-Interactive, exact Fig. 5, any threshold, under OMDL

Goal: prove KG20's FROST-Interactive (Figs. 4–5, as read in `Frost/ROM/Interactive.lean`) unforgeable
under OMDL in the ROM for `t = d + 1 ≤ n`, trusted dealer (then PedPoP), strong win condition.
Exact Fig. 5: `ρᵢ = a + b·H_ρ(m, B)` with `B` listing only `(D_l, E_l)`; the signer uses its **next**
preprocessed slot, checks every listed `(D_l, E_l)` against that slot's row, and takes `(A_l, B_l)`
from the row (verified in preprocessing).

## Why the variant proof does not carry over

With the local fork at the forgery's `H₂` point, a batch whose `prep1` is before the fork and whose
`prep2` is after it in run 2 keeps the same honest tuple (committed by `Kᵢ = H₃(batch)`), while the
corrupted rows may differ. The same honest tuple is then answered with the same `ρᵢ` but a different
`R` and `c`: three DL queries for two unknowns. The OMDL count is tight (the fork gives `log X` for
free, every tuple costs ≥ 2), so this cannot be absorbed. Fix: make the honest batch **fresh when
the round-1 values differ**, which needs programming `H₃`.

## Proof

### Games
* **G0** (`Frost/Fig5/Game.lean`): the exact game. Runtime `unifSpec + RO` (honest samples its
  batch secrets at `prep1`). Honest state: `nxt`, `pend` (with sampled secrets), `slots` (secret +
  row `Fin n → PT G`), `next` (signing pointer), sessions keyed by slot index, records, offsets.
* **G1** (`Frost/Fig5/Hybrid.lean`): oracle-only (no coins), domain `D5 ⊕ Aux`,
  `Aux = Hk (i, start) | Hs (i, start, Ks', k, comp)`. `prep1`: `Kᵢ := H(Hk(i,start))`. `prep2 Ks`:
  `Ks' := Ks[i ↦ Kᵢ]`, secrets `:= H(Hs(i,start,Ks',k,·))`, program `H₃(batch) := Kᵢ` (first match
  wins). Every `D5` hash (forger's and honest) is answered by `val x := prog x <|> H x`.

### Hop G0 → G1 (Part II), as implemented

Handlers flattened to `StateT (honest state × RO cache) ProbComp` (VCVio `flattenStateT`), with
the final `H₂` query as an extra oracle `fin (m, R)` answered from the honest state's offset.
* **G1 lazy**: `Pr{secS1; H}[Acc] = Pr[lazy G1 run wins]` (`lazy_eq_eager`).
* **G1e = G1 + ghost**: state `St1 × Cache1 × ghost`, `ghost i` the secrets of `i`'s pending batch
  (prep2 not run), sampled at `prep1`; `prep2` writes the ghost into the cache at the `Hs` points,
  then runs G1's `prep2`. `fill` (sample the ghost of every pending batch) intertwines G1 with
  G1e (`IntertwinesOn`; invariant: the `Hs` points of pending/future batches and the `Hk` points
  of future batches are uncached).
* **G1e dominates G0 until bad** (`DominatedUntilBad`) through `f`: `St5` from `St1`, the cached
  secrets and the ghost; G0's cache = programmed batches (first match), then pending ghost
  batches, then G1's cache on `fwd`. `bad`: two batch points (programmed or pending) collide, or
  one of them is in G1's cache on `fwd`, or some `nxt i ≥ NB` (never, `NB > q_O`).
* **Hazard**: on G1, only `prep2` creates a batch point (fresh `Hs` answers): new point in the cache
  or among the programmed ones with probability `≤ (|cache| + |prog|)/|F|` (needs `π ≥ 1`,
  `hinj`); the final `fill`: `≤ n (|cache| + |prog| + n)/|F|`.
* Result: `Pr[G0] ≤ Pr[G1] + bad`.

### Hop G0 → G1 (Part II), first sketch
`Pr[G0] ≤ Pr[G1] + bad`, chain:
1. G0 → G0a: `Kᵢ` from `Hk`, program `H₃(batch)` at `prep1`. Identical until `H₃(batch)` was
   already cached at `prep1` (`prEvent_eq_until_stop`); hazard `≤ |cache|/|F|` (fresh secrets).
2. G0a → G*: program at `prep2` instead. Identical until a query hits a pending batch.
3. G* → G1c: secrets sampled at `prep2` (unused before: commutation, `Frost.ROM.Commute`); the bad
   event becomes "at `prep2`, `batch(s)` is cached", hazard `≤ |cache|/|F|` (`prEvent_bad_run_le`).
4. G1c → G1: a fresh `Hs` point is a fresh uniform sample (each `(i, start)` has one `prep2` a run).

### Fork on G1 (Part III)
Good event: `ForkOK ∧ ¬CrossD ∧ ¬BadB` (`BadB`: an honest `b` is `0`, `≤ q/|F|` per run; run 2's
oracle `update H x c'` is uniform).

**Key lemma.** Records of the same `(P, k)` (`P = (i, start, Ks')`) in the two runs with the same
`ρ` have the same DL point:
* same `P` ⇒ same secrets, same `Φ = H(pPhi Ks')`, same `c_l = H(H₄(l, Φ))`;
* rows: each listed `l`'s batch passed `val_r(H₃(recomp(LJ_l^r, c_l))) = Ks'_l` in run `r`. Equal
  points ⇒ equal pubs. Otherwise `val_r` is `H` at the point or `H(Hk …)` for a programmed honest
  batch; distinct underlying points give `CrossD`. Same underlying `Hk` point with distinct batches:
  the two batches come from distinct `Hs` points of the same honest `(i', start')`, and equal listed
  `(D, E)` mean `H(Hs(P₁', k, d)) = H(Hs(P₂', k, d))` at distinct points: `CrossD`;
* `b ≠ 0` ⇒ same `H_ρ` answer ⇒ (no `CrossD`) same `(m, B)`; rows ⇒ same `ρ_l` (VRF + `hinj`) ⇒ same
  `R`; the forgery's point is no record's ⇒ same `c`.

**Reduction.** Challenges `X, (D_c, E_c)_{c < L}`. Lazy RO on everything but the `Hs` `d`/`e`
points; a fresh `(P, k)` gets the next pair `c` (seed). One DL query per completed session. Two runs
(local fork), `log X` from the forgeries, every pair solved as in Phase 4 (≤ 2 distinct queries per
pair by the key lemma). `L ≥ 2 qO π` pairs.

**Distribution.** `H = Sum.elim Ho Hs`; the two-run computation substituted at `Ho` is an oracle
computation over the `Hs` `d`/`e` points; `seed_eager` (Plain PedPoP `Seed.lean`) turns eager `Hs`
into a uniform seed list = the challenge logs; the reduction is the seeded run with DL queries.

### Theorem
`ε − bad_hop`, then `(ε')(ε'/q − 1/|F|) − (2q)²/|F| − 2 q/|F| ≤ Pr[OMDL(cached (red5 A))]` with
`2L + 1` challenges.

## Status
- [x] G0 game (`Frost/Fig5/Game.lean`)
- [x] G1 hybrid: pure semantics (`Hybrid.lean`), oracle form + bridge `oa1_out` (`Oracle.lean`)
- [x] key lemma `key_same` from the invariant `Inv1` (`Inv.lean`)
- [x] invariant proof (`InvProof.lean`: `invR1_step`, `inv1_out`)
- [x] reduction handler `implR` (`Red.lean`); evaluation `implR_run` (`RedEval.lean`)
- (detail) reduction (`Red.lean`): handler over `(Oth →ₒ F) + (DEp →ₒ ℕ) + DL`; a `DEp` query returns
  the point's seed position `t` (fresh points take the next position), the nonce commitment is
  `chal (t + 1)`. Analysis: partial evaluation (Oth by `Kf`, DL by true logs, DE kept) of the
  reduction equals the hybrid with `DEp` answered through positions and `xs` (`hybPos`), plus the
  DL points; `runSeed` with the naturals = run against `Sum.elim Kf (xs ∘ pos)`.
- [x] counting / solving by position (`Solve.lean`: `solve5P_eq`, `card_le5`); runs with positions = runs against `hR` (`Good.lean`)
- [x] `outB5_good` (`Win.lean`)
- [x] probability: positions read from a uniform challenge vector are an eager oracle
  (`Relabel.lean`: `runSeed_relab`, `unif_vec_list`; `Prob.lean`: `runPos_eager`), the logged
  two-run computation `combL` (`good_iff`, `runPos_combL`)
- [x] query counting (`Bound.lean`), reduction-side bound `omdl_ge5`, the chain `good_prob_eq`,
  and **`g1_omdl`** (`G1Bound.lean`): the bound for the hybrid G1
- [x] hop, part 1: flat handlers (`Flat.lean`: `realGame5_eq`, `g1_eq`); the programmed oracle
  (`Over.lean`: `valRO_dominated`); **G2** (`G2.lean`: G0's code, `Kᵢ` fresh at prep1, batches
  programmed at prep2) and `g0_le_g2` (`G2Dom.lean`): `Pr[G0 event] ≤ Pr[G2: event∘f2 ∨ bad2]`
- [x] hop, part 2: intertwining `fill12` G1 → G2 on `Inv12` (`G1G2.lean`, all steps), invariant
  preserved, run level `g2_eq_g1_fill` (`G1G2Run.lean`), `hop_inner` (`Hop.lean`):
  `Pr[G0 | f, ω] ≤ Pr[G1 wins | f, ω] + Pr[G1 run; fill12; bad2]`
- [x] hazard (`Hazard5.lean`): `bad_inner`: `Pr[G1; fill12; bad2] ≤ badHop n π qH qO |F|`
  (H1 `implG1_frozen`, H2 `prep2_hazard`/`batch_hit`, H3 `size_step`, H4 `hazG1`, H5 `fill_bad`,
  H6 `nxt_bound`): `bad2 (h12 s g) → badG s ∨ pendBad s g ∨ NB ≤ nxt`, with
  `badG s` := a programmed batch point (`progPt`) is cached, or programmed keys collide.
  (H1) every G1 step never asks an uncached `progPt` point of the pre-state's `prog` (per-step
  query bounds, via `valM` answering programmed points without a query); (H2) prep2: new point
  `batch5 v` (`v` uniform by `run1_prep2`) in `T` w.p. ≤ |T|/|F| (needs `0 < π`, `hinj`);
  (H3) growth `csize + |prog|` ≤ K per step; (H4) `Frost.ROM.prEvent_bad_run_le`;
  (H5) the final fill: `pendBad` ≤ n (size + n)/|F|; (H6) NB part impossible (`size_run_le`,
  `NB > q_O`).
- [x] assembly: `realGame5_le` and **`frostFig5_omdl`** (`Theorem5.lean`); imported in
  `Frost.lean`, audited in `Tests/AxiomAudit.lean`, axioms `[propext, Classical.choice, Quot.sound]`.
- [x] theorem, audit, docs (README Phase 6, PaperMap)
- [ ] PedPoP
