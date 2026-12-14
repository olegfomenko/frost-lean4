# Plan: exact Fig. 5 FROST-Interactive with PedPoP key generation, under OMDL

Goal: `Frost.Fig5.PedPoP.frostFig5PedPoP_omdl`, the analogue of
`Frost.Inter.PedPoP.frostInterPedPoP_omdl` for the exact game of `Frost/Fig5/Game.lean`.

## Shape of the proof

`ppGame5 A` (PedPoP KeyGen of `Frost/Inter/PedPoP/Game.lean`, then Fig. 5 signing exactly as in
`honest5`, coins at `prep1`)
  = `ppGame5L A`  (batch secrets from a list `L` of `q_S` uniform batches drawn up front)
  ≤ `realGame5L (toB5 A)` + extraction loss       (port of `Frost/Inter/PedPoP/*`)
  = `realGame5 (toB5 A)`                          (same list lemma, dealer side)
and `frostFig5_omdl` on `toB5 A`.

Why the list: the Phase 5 PedPoP proof (Inter) fixes the signing hashes `Hp` and the honest
nonces `nk`, so the run is a deterministic function of the KeyGen proof oracle (seeding,
rewinding). Fig. 5's honest code samples its batch secrets with coins at `prep1`; drawing them up
front as a list consumed by `prep1` makes the signing phase coin-free.

## Steps
- [x] L1/L2 (`Frost/Fig5/PedPoP/List.lean`): `honest5L`, generic hash domain `Dh` with `emb`,
  flat handlers `implC`/`implL`, `intertwinesL`, `fallback_eq`, **`coins_eq_list`**.
  L2 detail, coins = list: intertwining (`fill` = a uniform list of the remaining length, which is
  `len - #accepted prep1`; with a coin fallback on `[]` this is exact), then the fallback is never
  used under the request bound (`evalDistEq_simulateQ_run_of_impl_eq_queryBound`).
- [x] P1 PedPoP game `ppGame5`, forger `PPForger5` (`PedPoP/Game.lean`); `ppGame5_list`
  (`PedPoP/ListGame.lean`); dealer list game `realGame5L`, `oa5L`, `game5L` and `realGame5_L`
  (`PedPoP/DealerList.lean`). The port now works with the coin-free `ppOA5L` / `oa5L`.
- [x] P2 port of `Frost/Inter/PedPoP/{Red,Eval,Crux,Ext,Valid,Bound,Hop}` with the Fig. 5
  list signing: pure semantics `stepP` / `implP5` given `Hp` and `L`; the relation `SRel` (states
  equal after `normL`, offsets `(Δ, δ)` against `0`) with `honest_rel` at the program level.
- [x] P3 `frostFig5PedPoP_omdl` (`PedPoP/Theorem.lean`), axiom audit, README / PaperMap,
  full build.
