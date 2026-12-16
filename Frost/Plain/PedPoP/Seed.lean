import Frost.Plain.Eager
import Frost.ROM.Extract

/-!
  # A deterministic seeded random oracle

  The PedPoP reduction answers the forger's KeyGen proof queries itself, from a seed list on its
  random tape: a fresh point takes the next seed entry (or `0` once the seed is used up) and is
  logged, so the reduction can rewind to the position of a proof's challenge. This is the
  deterministic counterpart of `Frost.ROM.seedRO`, which samples once the seed is used up.

  Checked claims:

  * `seed_eager`: over a uniform seed at least as long as the computation's query bound, the seeded
    run has the output distribution of the run against a uniform function (programmed by the
    starting cache).
  * `seedRO₀_det`: with a seed at least as long as the query bound, `seedRO` never samples and is
    the deterministic seeded run.
-/

open OracleComp OracleSpec Frost.ROM

namespace Frost.Plain.PedPoP

variable {D F α : Type} [DecidableEq D]

section det

variable [Zero F]

/-- One seeded step: a cached point keeps its answer; a fresh point takes the next seed entry
(`0` once the seed is used up) and is logged. -/
def seedStep (x : D) (st : SeedState D F) : F × SeedState D F :=
  match st.1 x with
  | some v => (v, st)
  | none =>
    match st.2.1 with
    | v :: rest => (v, (st.1.cacheQuery x v, rest, st.2.2 ++ [x]))
    | [] => (0, (st.1.cacheQuery x 0, [], st.2.2 ++ [x]))

/-- The deterministic seeded oracle. -/
def seedDet : QueryImpl (D →ₒ F) (StateT (SeedState D F) Id) := fun x st => pure (seedStep x st)

/-- A seeded run. -/
def runSeed (oa : OracleComp (D →ₒ F) α) (st : SeedState D F) : α × SeedState D F :=
  ((simulateQ seedDet oa).run st : Id _)

/-- A seeded run of a pure computation returns its value and leaves the seed state unchanged. -/
@[simp] theorem runSeed_pure (a : α) (st : SeedState D F) :
    runSeed (pure a : OracleComp (D →ₒ F) α) st = (a, st) := rfl

/-- A seeded run answers a query at `x` by `seedStep` and continues from the new state. -/
theorem runSeed_query_bind (x : D) (k : F → OracleComp (D →ₒ F) α) (st : SeedState D F) :
    runSeed (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k) st =
      runSeed (k (seedStep x st).1) (seedStep x st).2 := by
  unfold runSeed
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

/-- A seeded run of `oa >>= ob` is the seeded run of `oa` followed by that of `ob` on its output,
from the state that `oa` left. -/
theorem runSeed_bind {β : Type} (oa : OracleComp (D →ₒ F) α) (ob : α → OracleComp (D →ₒ F) β)
    (st : SeedState D F) :
    runSeed (oa >>= ob) st = runSeed (ob (runSeed oa st).1) (runSeed oa st).2 := by
  unfold runSeed
  simp only [simulateQ_bind, StateT.run_bind]
  rfl

/-- A cached point is answered from the cache, and the state is unchanged. -/
theorem seedStep_of_some {x : D} {st : SeedState D F} {v : F} (h : st.1 x = some v) :
    seedStep x st = (v, st) := by
  simp [seedStep, h]

/-- A fresh point, when the seed is not used up, is answered with the next seed entry `v`; the
answer is cached and the point is logged. -/
theorem seedStep_of_cons {x : D} {st : SeedState D F} (h : st.1 x = none) {v : F}
    {rest : List F} (hs : st.2.1 = v :: rest) :
    seedStep x st = (v, (st.1.cacheQuery x v, rest, st.2.2 ++ [x])) := by
  simp [seedStep, h, hs]

end det

omit [DecidableEq D] in
/-- The output of a run against a fixed function does not depend on the starting log. -/
theorem runH_fst_log {D : Type} [DecidableEq D] (H : D → F) (oa : OracleComp (D →ₒ F) α) :
    ∀ L L', (runH H oa L).1 = (runH H oa L').1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro L L'; rfl
  | query_bind x k ih =>
    intro L L'
    rw [runH_query_bind, runH_query_bind]
    exact ih _ _ _

/-- The output of a run that starts with a query at `x` is the output of the continuation on
`H x`. -/
theorem outH_query_bind (H : D → F) (x : D) (k : F → OracleComp (D →ₒ F) α) :
    outH H (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k) = outH H (k (H x)) := by
  unfold outH
  rw [runH_query_bind]
  exact runH_fst_log H _ _ _

variable [Field F] [SampleableType F] [Fintype D]

/-- **A seeded run over a uniform seed is a run against a uniform function.** The seed must be
at least as long as the computation's query bound; the starting cache `c` programs the
function. -/
theorem seed_eager (oa : OracleComp (D →ₒ F) α) :
    ∀ n, oa.IsQueryBoundP (fun _ => True) n → ∀ m, n ≤ m → ∀ (c : (D →ₒ F).QueryCache)
      (log : List D),
      (unifList F m >>= fun u => pure (runSeed oa (c, u, log)).1) =ᵈ
        ((fun H => outH (merge c H) oa) <$> ($ᵗ (D → F) : ProbComp _)) := by
  let : MeasurableSpace α := ⊤
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ m _ c log
    simp only [runSeed_pure]
    refine EvalDistEq.of_evalDist_eq ?_
    rw [show (unifList F m >>= fun _ => (pure a : ProbComp α)) = (fun _ => a) <$> unifList F m by
      simp [map_eq_bind_pure_comp]]
    rw [show (fun H => outH (merge c H) (pure a : OracleComp (D →ₒ F) α)) = fun _ => a from rfl]
    rw [OracleComp.evalDist_map_const, OracleComp.evalDist_map_const]
  | query_bind x k ih =>
    intro n hn m hm c log
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [not_true_eq_false, false_or, ite_true] at hn
    obtain ⟨hpos, hk⟩ := hn
    have hR : ((fun H => outH (merge c H) (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k)) <$>
        ($ᵗ (D → F) : ProbComp _)) =
        ((fun H => outH (merge c H) (k (merge c H x))) <$> ($ᵗ (D → F) : ProbComp _)) := by
      congr 1; funext H; exact outH_query_bind _ _ _
    rw [hR]
    cases hcx : c x with
    | some v =>
      have hmx : ∀ H, merge c H x = v := fun H => by simp [merge, hcx]
      simp only [hmx]
      have hs : ∀ u, runSeed (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k) (c, u, log) =
          runSeed (k v) (c, u, log) := fun u => by
        rw [runSeed_query_bind, seedStep_of_some (st := (c, u, log)) hcx]
      simp only [hs]
      exact ih v (n - 1) (hk v) m (by omega) c log
    | none =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hmx : ∀ H, merge c H x = H x := fun H => by simp [merge, hcx]
      simp only [hmx]
      have hs : ∀ v vs, runSeed (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k)
          (c, v :: vs, log) = runSeed (k v) (c.cacheQuery x v, vs, log ++ [x]) := fun v vs => by
        rw [runSeed_query_bind, seedStep_of_cons (st := (c, v :: vs, log)) hcx rfl]
      simp only [unifList, bind_assoc, pure_bind, hs]
      refine (EvalDistEq.bind_right _ fun v => ih v (n - 1) (hk v) m' (by omega) _ _).trans ?_
      simp only [merge_cacheQuery c _ hcx, map_eq_bind_pure_comp, Function.comp_def]
      exact update_evalDistEq (β := α) x (fun H v => pure (outH (merge c H) (k v)))

end Frost.Plain.PedPoP

namespace Frost.Plain.PedPoP

variable {D F α : Type} [DecidableEq D] [Field F] [SampleableType F] [DecidableEq F]

omit [DecidableEq F] in
/-- **With a long enough seed, `seedRO` is the deterministic seeded run.** -/
theorem seedRO₀_det (oa : OracleComp (D →ₒ F) α) :
    ∀ n, oa.IsQueryBoundP (fun _ => True) n → ∀ st : SeedState D F, n ≤ st.2.1.length →
      (simulateQ seedRO₀ oa).run st = pure (runSeed oa st) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ st _; rfl
  | query_bind x k ih =>
    intro n hn st hst
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [not_true_eq_false, false_or, ite_true] at hn
    obtain ⟨hpos, hk⟩ := hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [runSeed_query_bind]
    cases hcx : st.1 x with
    | some v =>
      have e : (seedRO₀ (D := D) (R := F) x).run st = pure (v, st) := by
        simp [seedRO₀, StateT.run, hcx]
      rw [e, pure_bind, seedStep_of_some hcx]
      exact ih v (n - 1) (hk v) st (by omega)
    | none =>
      obtain ⟨v, rest, hs⟩ : ∃ v rest, st.2.1 = v :: rest := by
        cases h2 : st.2.1 with
        | nil => rw [h2] at hst; simp at hst; omega
        | cons v rest => exact ⟨v, rest, rfl⟩
      have e : (seedRO₀ (D := D) (R := F) x).run st =
          pure (v, (st.1.cacheQuery x v, rest, st.2.2 ++ [x])) := by
        simp [seedRO₀, StateT.run, hcx, hs]
      rw [e, pure_bind, seedStep_of_cons hcx hs]
      refine ih v (n - 1) (hk v) _ ?_
      rw [hs] at hst; simp at hst ⊢; omega

/-- The same for a lifted computation run by the seeded oracle with programming. -/
theorem seedRO_lift_det (oa : OracleComp (D →ₒ F) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun _ => True) n) (st : SeedState D F) (hst : n ≤ st.2.1.length) :
    (simulateQ seedRO (liftComp oa (PSpec D F))).run st = pure (runSeed oa st) := by
  rw [show seedRO (D := D) (R := F) = seedRO₀ + seedProg from rfl,
    QueryImpl.simulateQ_add_liftComp_left]
  exact seedRO₀_det oa n hn st hst

end Frost.Plain.PedPoP
