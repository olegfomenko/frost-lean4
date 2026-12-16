import Frost.Plain.Lazy

/-!
  # Lazy random oracle with discrete-log queries, for any hash domain

  The generic form of `Frost.Plain.Lazy`'s first part: computations making hash queries on a
  domain `D` and discrete-log queries, their deterministic evaluation `evalKD`, and the lazily
  sampled oracle `lazyID` with `lazy_evalKD` (lazy equals eager).
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.Plain

variable {F G D : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Hash queries and discrete-log queries. -/
abbrev CSpecD (D F G : Type) := (D →ₒ F) + DLS F G

section lazy

variable [DecidableEq G] [DecidableEq D]

/-- A hash query. -/
def roD (y : D) : OracleComp (CSpecD D F G) F :=
  liftM ((CSpecD D F G).query (.inl y))

/-- A discrete-log query. -/
def dlD (P : G) : OracleComp (CSpecD D F G) F :=
  liftM ((CSpecD D F G).query (.inr P))

/-- Deterministic evaluation: hash queries answered by `Kf`, discrete-log queries by the true
logarithm, recording the queried points. -/
noncomputable def evalKD (g : G) (Kf : D → F) {α : Type}
    (oa : OracleComp (CSpecD D F G) α) : Finset G → α × Finset G :=
  OracleComp.construct (C := fun _ => Finset G → α × Finset G)
    (fun a T => (a, T))
    (fun t _ r T => match t, r with
      | .inl y, r => r (Kf y) T
      | .inr P, r => r (dlogOf (F := F) g P) (insert P T)) oa

omit [DecidableEq D] in
/-- `evalKD` of a result: it is returned with the recorded set `T` of discrete-log queries
unchanged. -/
@[simp] theorem evalKD_pure (g : G) (Kf : D → F) {α : Type} (a : α) (T : Finset G) :
    evalKD g Kf (pure a : OracleComp (CSpecD D F G) α) T = (a, T) := rfl

omit [DecidableEq D] in
/-- `evalKD` of a hash query `roD y` followed by `k`: the query is answered by `Kf y` and the
recorded set is unchanged. -/
theorem evalKD_ro_bind (g : G) (Kf : D → F) {α : Type} (y : D)
    (k : F → OracleComp (CSpecD D F G) α) (T : Finset G) :
    evalKD g Kf (roD y >>= k) T = evalKD g Kf (k (Kf y)) T := rfl

omit [DecidableEq D] in
/-- `evalKD` of a discrete-log query `dlD P` followed by `k`: the query is answered by the true
logarithm `dlogOf g P`, and `P` is added to the recorded set. -/
theorem evalKD_dl_bind (g : G) (Kf : D → F) {α : Type} (P : G)
    (k : F → OracleComp (CSpecD D F G) α) (T : Finset G) :
    evalKD g Kf (dlD P >>= k) T = evalKD g Kf (k (dlogOf g P)) (insert P T) := rfl

omit [DecidableEq D] in
/-- `evalKD` of a bind: evaluate `oa` from `T`, then the continuation on its result, starting from
the set of points `oa` recorded. -/
theorem evalKD_bind (g : G) (Kf : D → F) {α β : Type} (oa : OracleComp (CSpecD D F G) α)
    (ob : α → OracleComp (CSpecD D F G) β) (T : Finset G) :
    evalKD g Kf (oa >>= ob) T = evalKD g Kf (ob (evalKD g Kf oa T).1) (evalKD g Kf oa T).2 := by
  induction oa using OracleComp.inductionOn generalizing T with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with y | P
    · rw [bind_assoc]; exact ih _ T
    · rw [bind_assoc]; exact ih _ _

variable [SampleableType F]

/-- The lazily sampled random oracle on a cache; discrete-log queries are forwarded. -/
noncomputable def lazyID :
    QueryImpl (CSpecD D F G) (StateT ((D →ₒ F)).QueryCache (OracleComp (OSpec F G)))
  | .inl y => StateT.mk fun C =>
    match C y with
    | some v => pure (v, C)
    | none => do
      let v ← liftComp ($ᵗ F) (OSpec F G)
      pure (v, C.cacheQuery y v)
  | .inr P => StateT.mk fun C => do
    let z ← dlq P
    pure (z, C)

omit [DecidableEq D] [SampleableType F] in
theorem dlq_runD' (g P : G) (T : Finset G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g) (dlq P)).run T =
      pure (dlogOf g P, insert P T) := by
  rw [dlq, simulateQ_spec_query, QueryImpl.add_apply_inr]
  rfl

variable [Fintype D]

/-- **Lazy equals eager, with discrete-log queries.** -/
theorem lazy_evalKD (g : G) {α : Type} (oa : OracleComp (CSpecD D F G) α) :
    ∀ C T, (fun z => (z.1.1, z.2)) <$> (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g)
        ((simulateQ (lazyID (D := D) (G := G)) oa).run C)).run T =ᵈ
      (fun H => evalKD g (merge C H) oa T) <$> ($ᵗ (D → F) : ProbComp _) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro C T
    simp only [simulateQ_pure, StateT.run_pure, map_pure, evalKD_pure]
    let : MeasurableSpace (α × Finset G) := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_map_const _ _).symm
  | query_bind t k ih =>
    intro C T
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with y | P
    · cases hC : C y with
      | some v =>
        have hl : (lazyID (D := D) (G := G) (.inl y)).run C = pure (v, C) := by
          simp [lazyID, hC]
        rw [hl, simulateQ_pure, StateT.run_pure, pure_bind]
        have hm : ∀ H, merge C H y = v := fun H => by simp [merge, hC]
        have : ∀ H, evalKD g (merge C H) (liftM ((CSpecD D F G).query (.inl y)) >>= k) T =
            evalKD g (merge C H) (k v) T := fun H => by
          rw [show (liftM ((CSpecD D F G).query (.inl y)) >>= k) = roD y >>= k from rfl,
            evalKD_ro_bind, hm]
        simp only [this]
        exact ih v C T
      | none =>
        have hl : (lazyID (D := D) (G := G) (.inl y)).run C =
            (liftComp ($ᵗ F) (OSpec F G) >>= fun v => pure (v, C.cacheQuery y v)) := by
          simp [lazyID, hC]
        rw [hl, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
          coinsI_sim, bind_map_left]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_bind, bind_assoc]
        refine (EvalDistEq.bind_right _ fun v => ih v _ T).trans ?_
        simp only [merge_cacheQuery C _ hC, map_eq_bind_pure_comp, Function.comp_def]
        have hmx : ∀ H, merge C H y = H y := fun H => by simp [merge, hC]
        have : ∀ H, evalKD g (merge C H) (liftM ((CSpecD D F G).query (.inl y)) >>= k) T =
            evalKD g (merge C H) (k (H y)) T := fun H => by
          rw [show (liftM ((CSpecD D F G).query (.inl y)) >>= k) = roD y >>= k from rfl,
            evalKD_ro_bind, hmx]
        simp only [this]
        exact update_evalDistEq (β := α × Finset G) y
          (fun H v => pure (evalKD g (merge C H) (k v) T))
    · have hl : (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g)
          ((lazyID (D := D) (G := G) (.inr P)).run C)).run T =
          pure ((dlogOf (F := F) g P, C), insert P T) := by
        simp only [lazyID, StateT.run_mk, simulateQ_bind, StateT.run_bind, dlq_runD',
          pure_bind, simulateQ_pure, StateT.run_pure]
      rw [hl, pure_bind]
      have : ∀ H, evalKD g (merge C H) (liftM ((CSpecD D F G).query (.inr P)) >>= k) T =
          evalKD g (merge C H) (k (dlogOf (F := F) g P)) (insert P T) := fun H => by
        rw [show (liftM ((CSpecD D F G).query (.inr P)) >>= k) = dlD P >>= k from rfl,
          evalKD_dl_bind]
      simp only [this]
      exact ih _ C _

end lazy

end Frost.Inter
