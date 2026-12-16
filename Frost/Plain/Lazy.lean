import Frost.Plain.Analysis

/-!
  # Plain FROST: the reduction with a lazily sampled random oracle

  The reduction `redBL` samples the random oracle lazily (a cache filled on demand), so it is an
  efficient algorithm given the forger. Its two runs and the final solving are one computation
  `core` over hash queries and discrete-log queries; the hash queries are answered from the cache
  (`lazyI`). With the true discrete-log oracle this is distributed as the eager analysis object
  `outB` (`redBL_sim`).
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-- Hash queries and discrete-log queries. -/
abbrev CSpec (n : ℕ) (F G M : Type) := PH n F G M + DLS F G

section lazy

variable [DecidableEq G] [DecidableEq M]

/-- A hash query. -/
def roC (y : PD n G M) : OracleComp (CSpec n F G M) F :=
  liftM ((CSpec n F G M).query (.inl y))

/-- A discrete-log query. -/
def dlC (P : G) : OracleComp (CSpec n F G M) F :=
  liftM ((CSpec n F G M).query (.inr P))

/-- Deterministic evaluation: hash queries answered by `Kf`, discrete-log queries by the true
logarithm, recording the queried points. -/
noncomputable def evalK (g : G) (Kf : PD n G M → F) {α : Type}
    (oa : OracleComp (CSpec n F G M) α) : Finset G → α × Finset G :=
  OracleComp.construct (C := fun _ => Finset G → α × Finset G)
    (fun a T => (a, T))
    (fun t _ r T => match t, r with
      | .inl y, r => r (Kf y) T
      | .inr P, r => r (dlogOf (F := F) g P) (insert P T)) oa

omit [DecidableEq M] in
/-- Evaluating a pure computation returns its value and leaves the set of queried points
unchanged. -/
@[simp] theorem evalK_pure (g : G) (Kf : PD n G M → F) {α : Type} (a : α) (T : Finset G) :
    evalK g Kf (pure a : OracleComp (CSpec n F G M) α) T = (a, T) := rfl

omit [DecidableEq M] in
theorem evalK_ro_bind (g : G) (Kf : PD n G M → F) {α : Type} (y : PD n G M)
    (k : F → OracleComp (CSpec n F G M) α) (T : Finset G) :
    evalK g Kf (roC y >>= k) T = evalK g Kf (k (Kf y)) T := rfl

omit [DecidableEq M] in
theorem evalK_dl_bind (g : G) (Kf : PD n G M → F) {α : Type} (P : G)
    (k : F → OracleComp (CSpec n F G M) α) (T : Finset G) :
    evalK g Kf (dlC P >>= k) T = evalK g Kf (k (dlogOf g P)) (insert P T) := rfl

omit [DecidableEq M] in
/-- `evalK` of `oa >>= ob` evaluates `oa`, then `ob` on its value, starting from the set of points
that `oa` left. -/
theorem evalK_bind (g : G) (Kf : PD n G M → F) {α β : Type} (oa : OracleComp (CSpec n F G M) α)
    (ob : α → OracleComp (CSpec n F G M) β) (T : Finset G) :
    evalK g Kf (oa >>= ob) T = evalK g Kf (ob (evalK g Kf oa T).1) (evalK g Kf oa T).2 := by
  induction oa using OracleComp.inductionOn generalizing T with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with y | P
    · rw [bind_assoc]; exact ih _ T
    · rw [bind_assoc]; exact ih _ _

variable [SampleableType F]

/-- The lazily sampled random oracle on a cache; discrete-log queries are forwarded. -/
noncomputable def lazyI :
    QueryImpl (CSpec n F G M) (StateT (PH n F G M).QueryCache (OracleComp (OSpec F G)))
  | .inl y => StateT.mk fun C =>
    match C y with
    | some v => pure (v, C)
    | none => do
      let v ← liftComp ($ᵗ F) (OSpec F G)
      pure (v, C.cacheQuery y v)
  | .inr P => StateT.mk fun C => do
    let z ← dlq P
    pure (z, C)

omit [DecidableEq M] [SampleableType F] in
theorem dlq_run' (g P : G) (T : Finset G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g) (dlq P)).run T =
      pure (dlogOf g P, insert P T) := by
  rw [dlq, simulateQ_spec_query, QueryImpl.add_apply_inr]
  rfl

variable [Fintype G] [Fintype M]

/-- **Lazy equals eager, with discrete-log queries.** -/
theorem lazy_evalK (g : G) {α : Type} (oa : OracleComp (CSpec n F G M) α) :
    ∀ C T, (fun z => (z.1.1, z.2)) <$> (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g)
        ((simulateQ (lazyI (n := n) (M := M)) oa).run C)).run T =ᵈ
      (fun H => evalK g (merge C H) oa T) <$> ($ᵗ (PD n G M → F) : ProbComp _) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro C T
    simp only [simulateQ_pure, StateT.run_pure, map_pure, evalK_pure]
    let : MeasurableSpace (α × Finset G) := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_map_const _ _).symm
  | query_bind t k ih =>
    intro C T
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with y | P
    · cases hC : C y with
      | some v =>
        have hl : (lazyI (n := n) (M := M) (.inl y)).run C = pure (v, C) := by
          simp [lazyI, hC]
        rw [hl, simulateQ_pure, StateT.run_pure, pure_bind]
        have hm : ∀ H, merge C H y = v := fun H => by simp [merge, hC]
        have : ∀ H, evalK g (merge C H) (liftM ((CSpec n F G M).query (.inl y)) >>= k) T =
            evalK g (merge C H) (k v) T := fun H => by
          rw [show (liftM ((CSpec n F G M).query (.inl y)) >>= k) = roC y >>= k from rfl,
            evalK_ro_bind, hm]
        simp only [this]
        exact ih v C T
      | none =>
        have hl : (lazyI (n := n) (M := M) (.inl y)).run C =
            (liftComp ($ᵗ F) (OSpec F G) >>= fun v => pure (v, C.cacheQuery y v)) := by
          simp [lazyI, hC]
        rw [hl, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
          coinsI_sim, bind_map_left]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_bind, bind_assoc]
        refine (EvalDistEq.bind_right _ fun v => ih v _ T).trans ?_
        simp only [merge_cacheQuery C _ hC, map_eq_bind_pure_comp, Function.comp_def]
        have hmx : ∀ H, merge C H y = H y := fun H => by simp [merge, hC]
        have : ∀ H, evalK g (merge C H) (liftM ((CSpec n F G M).query (.inl y)) >>= k) T =
            evalK g (merge C H) (k (H y)) T := fun H => by
          rw [show (liftM ((CSpec n F G M).query (.inl y)) >>= k) = roC y >>= k from rfl,
            evalK_ro_bind, hmx]
        simp only [this]
        exact update_evalDistEq (β := α × Finset G) y
          (fun H v => pure (evalK g (merge C H) (k v) T))
    · have hl : (simulateQ (coinsI (σ := Finset G) + distDL (F := F) g)
          ((lazyI (n := n) (M := M) (.inr P)).run C)).run T =
          pure ((dlogOf (F := F) g P, C), insert P T) := by
        simp only [lazyI, StateT.run_mk, simulateQ_bind, StateT.run_bind, dlq_run',
          pure_bind, simulateQ_pure, StateT.run_pure]
      rw [hl, pure_bind]
      have : ∀ H, evalK g (merge C H) (liftM ((CSpec n F G M).query (.inr P)) >>= k) T =
          evalK g (merge C H) (k (dlogOf (F := F) g P)) (insert P T) := fun H => by
        rw [show (liftM ((CSpec n F G M).query (.inr P)) >>= k) = dlC P >>= k from rfl,
          evalK_dl_bind]
      simp only [this]
      exact ih _ C _

end lazy

/-! ## The reduction as one computation -/

section core

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The reduction's handler for one run; `ro` answers hash queries. -/
noncomputable def implC (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) :
    QueryImpl (PSp n π F G M) (StateT (PSt n F G M) (OracleComp (CSpec n F G M)))
  | .inl y => liftM (ro y)
  | .inr (.prep i) => fun st => pure (prepH e (π := π) K (chalPair chal) st i)
  | .inr (.sign i m B) => fun st =>
    if i ∈ corrSet e then pure (none, st) else
    match findPair (chalPair chal) st i B with
    | none => pure (none, st)
    | some j =>
      if NZ B then do
        let ρs ← (List.finRange n).mapM fun l =>
          if (B l).isSome then ro (.inl (l, m, B)) else pure 0
        let c ← ro (.inr (groupR B ρs, chal 0 + st.off.1 • S.g, m))
        let z ← dlC (n := n) (M := M) (ptB S e chal σ i j B (ρs.getD i 0) c)
        pure (some (z + lamS S B i * st.off.2 i * c), { st with
          used := (i, j) :: st.used
          recs := st.recs ++ [⟨i, j, m, B, ρs.getD i 0, c, z + lamS S B i * st.off.2 i * c,
            st.off.2 i, groupR B ρs⟩]
          fix := true })
      else pure (none, st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffH st Δ δ)

/-- Hash queries with the answer at `x` replaced by `c'`. -/
def ovRo (x : PD n G M) (c' : F) (y : PD n G M) : OracleComp (CSpec n F G M) F :=
  if y = x then pure c' else roC y

/-- Solving pair `(i, j)`, with discrete-log queries. -/
noncomputable def solveC (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : OracleComp (CSpec n F G M) (F × F) :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      pure (wOf S e y σ a - a.ρ * ((wOf S e y σ a - wOf S e y σ b) / (a.ρ - b.ρ)),
        (wOf S e y σ a - wOf S e y σ b) / (a.ρ - b.ρ))
    else do let e' ← dlC (chalPair chal i j).2; pure (wOf S e y σ a - a.ρ * e', e')
  | some a, none => do let e' ← dlC (chalPair chal i j).2; pure (wOf S e y σ a - a.ρ * e', e')
  | none, some b => do let e' ← dlC (chalPair chal i j).2; pure (wOf S e y σ b - b.ρ * e', e')
  | none, none => do
    let dd ← dlC (chalPair chal i j).1
    let e' ← dlC (chalPair chal i j).2
    pure (dd, e')

/-- Solving every pair, in the order of `allPairs`. -/
noncomputable def solveAll (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (L₁ L₂ : List (Rec n F G M)) : OracleComp (CSpec n F G M) (List ((Fin n × ℕ) × (F × F))) :=
  ((List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j)).mapM fun p => do
    let s ← solveC S e chal y σ (findR L₁ p.1 p.2) (findR L₂ p.1 p.2) p.1 p.2
    pure (p, s)

/-- Look up a solved pair. -/
def lookupSol (sols : List ((Fin n × ℕ) × (F × F))) (i : Fin n) (j : ℕ) : F × F :=
  (sols.lookup (i, j)).getD (0, 0)

/-- **The reduction's computation**: both runs of the forger (the second with the answer at the
forgery's point replaced by `c'`), then the solving. -/
noncomputable def core (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (c' : F) : OracleComp (CSpec n F G M) (Fin (2 * (n * K) + 1) → F) := do
  let z₁ ← (simulateQ (implC S e roC chal σ)
    (A.main ω (csB e σ) (chal 0) (shareG S e (chal 0) σ))).run PSt.init
  let x : PD n G M := .inr (z₁.1.2.1, chal 0 + z₁.2.off.1 • S.g, z₁.1.1)
  let hx ← roC x
  let z₂ ← (simulateQ (implC S e (ovRo x c') chal σ)
    (A.main ω (csB e σ) (chal 0) (shareG S e (chal 0) σ))).run PSt.init
  let y := (z₁.1.2.2 - z₂.1.2.2) / (hx - c') - z₁.2.off.1
  let sols ← solveAll S e chal y σ z₁.2.recs z₂.2.recs
  pure (assemble y (lookupSol sols))

/-! ### Deterministic evaluation of the core -/

omit [DecidableEq F] [DecidableEq M] in
/-- A hash query at `y` evaluates to `Kf y` and adds no discrete-log point. -/
theorem evalK_ro (Kf : PD n G M → F) (y : PD n G M) (T : Finset G) :
    evalK S.g Kf (roC y) T = (Kf y, T) := by
  classical
  rw [show roC (F := F) y = roC y >>= pure from (bind_pure _).symm, evalK_ro_bind]; rfl

omit [DecidableEq F] [DecidableEq M] in
/-- A discrete-log query at `P` evaluates to the true logarithm of `P` and records `P`. -/
theorem evalK_dl (Kf : PD n G M → F) (P : G) (T : Finset G) :
    evalK S.g Kf (dlC (n := n) (M := M) P) T = (dlogOf S.g P, insert P T) := by
  classical
  rw [show dlC (n := n) (M := M) (F := F) P = dlC P >>= pure from (bind_pure _).symm,
    evalK_dl_bind]; rfl

omit [DecidableEq F] in
/-- The overridden hash query `ovRo x c'` evaluates as a hash query to `Function.update Kf x c'`. -/
theorem evalK_ovRo (Kf : PD n G M → F) (x : PD n G M) (c' : F) (y : PD n G M) (T : Finset G) :
    evalK S.g Kf (ovRo x c' y) T = (Function.update Kf x c' y, T) := by
  unfold ovRo
  split_ifs with hy
  · subst hy; simp
  · rw [evalK_ro, Function.update_of_ne hy]

omit [DecidableEq F] [DecidableEq M] in
/-- If each `f a` evaluates to `fP a` and adds the points `cP a`, then `xs.mapM f` evaluates to
`xs.map fP` and adds the points `cP a` of every `a ∈ xs`. -/
theorem evalK_mapM_gen (Kf : PD n G M → F) {α β : Type} (f : α → OracleComp (CSpec n F G M) β)
    (fP : α → β) (cP : α → Finset G) [DecidableEq α]
    (hf : ∀ a T, evalK S.g Kf (f a) T = (fP a, T ∪ cP a)) (xs : List α) :
    ∀ T, evalK S.g Kf (xs.mapM f) T = (xs.map fP, T ∪ xs.toFinset.biUnion cP) := by
  classical
  induction xs with
  | nil => intro T; simp
  | cons a as ih =>
    intro T
    simp only [List.mapM_cons, evalK_bind, hf, ih, evalK_pure, List.map_cons, List.toFinset_cons,
      Finset.biUnion_insert]
    rw [Finset.union_assoc]

omit [DecidableEq F] [DecidableEq M] in
theorem implC_step (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (t : (PSp n π F G M).Domain) (st : PSt n F G M) (T : Finset G)
    (hT : ptsOf S e chal σ st ⊆ T) :
    evalK S.g Kf ((implC S e ro chal σ t).run st) T =
      (((implP e (K := K) S.g K' (chalPair chal) (respD S e chal σ) (chal 0) t).run st : Id _),
        T ∪ ptsOf S e chal σ ((implP e (K := K) S.g K' (chalPair chal) (respD S e chal σ)
          (chal 0) t).run st : Id _).2) := by
  classical
  rcases t with y | q
  · change evalK S.g Kf ((liftM (ro y) : StateT (PSt n F G M) (OracleComp (CSpec n F G M)) F
      ).run st) T = ((K' y, st), T ∪ ptsOf S e chal σ st)
    rw [StateT.run_monadLift]
    simp only [monadLift_self]
    rw [evalK_bind, hro, evalK_pure, Finset.union_eq_left.mpr hT]
  · cases q with
    | prep i =>
      change evalK S.g Kf (pure (prepH e (π := π) K (chalPair chal) st i)) T =
        (prepH e (π := π) K (chalPair chal) st i,
          T ∪ ptsOf S e chal σ (prepH e (π := π) K (chalPair chal) st i).2)
      rw [evalK_pure]
      have : ptsOf S e chal σ (prepH e (π := π) K (chalPair chal) st i).2 =
          ptsOf S e chal σ st := by
        unfold prepH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hT]
    | setOff Δ δ =>
      change evalK S.g Kf (pure ((), setOffH st Δ δ)) T =
        (((), setOffH st Δ δ), T ∪ ptsOf S e chal σ (setOffH st Δ δ))
      rw [evalK_pure]
      have : ptsOf S e chal σ (setOffH st Δ δ) = ptsOf S e chal σ st := by
        unfold setOffH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hT]
    | sign i m B =>
      change evalK S.g Kf ((implC S e ro chal σ (.inr (.sign i m B))).run st) T =
        (signP e S.g K' (chalPair chal) (respD S e chal σ) (chal 0) i m B st,
          T ∪ ptsOf S e chal σ (signP e S.g K' (chalPair chal) (respD S e chal σ) (chal 0) i m B
            st).2)
      simp only [implC, signP, StateT.run]
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc, evalK_pure, Finset.union_eq_left.mpr hT]
      rw [ite_eq_right hc, ite_eq_right hc]
      cases hf : findPair (chalPair chal) st i B with
      | none =>
        simp only
        rw [evalK_pure, Finset.union_eq_left.mpr hT]
      | some j =>
        simp only
        by_cases hnz : NZ B
        · rw [ite_eq_left hnz, ite_eq_left hnz]
          have hmap := evalK_mapM_gen S Kf (fun l : Fin n => if (B l).isSome then
              ro (.inl (l, m, B)) else pure 0) (fun l => if (B l).isSome then K' (.inl (l, m, B))
              else 0) (fun _ => ∅) (fun l T => by
                split_ifs
                · rw [hro]; simp
                · rw [evalK_pure]; simp) (List.finRange n)
          have hbe : ((List.finRange n).toFinset.biUnion fun _ => (∅ : Finset G)) = ∅ := by
            ext; simp
          rw [evalK_bind, hmap, evalK_bind, hro, evalK_bind, evalK_dl, evalK_pure, hbe]
          simp only [Finset.union_empty, rhoOf, respD]
          congr 1
          unfold ptsOf
          simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rw [← Finset.union_assoc, Finset.union_eq_left.mpr (show (List.map (fun r =>
            ptB S e chal σ r.i r.j r.B r.ρ r.c) st.recs).toFinset ⊆ T from hT),
            Finset.union_singleton]
        · rw [ite_eq_right hnz, ite_eq_right hnz, evalK_pure, Finset.union_eq_left.mpr hT]

omit [DecidableEq M] [DecidableEq F] in
theorem implC_run (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) {α : Type} (oa : OracleComp (PSp n π F G M) α) :
    ∀ st T, ptsOf S e chal σ st ⊆ T →
      evalK S.g Kf ((simulateQ (implC S e ro chal σ) oa).run st) T =
        (((simulateQ (implP e (K := K) S.g K' (chalPair chal) (respD S e chal σ) (chal 0)) oa).run
            st : Id _),
          T ∪ ptsOf S e chal σ ((simulateQ (implP e (K := K) S.g K' (chalPair chal)
            (respD S e chal σ) (chal 0)) oa).run st : Id _).2) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st T hT
    rw [simulateQ_pure, StateT.run_pure, evalK_pure]
    change _ = ((a, st), T ∪ ptsOf S e chal σ st)
    rw [Finset.union_eq_left.mpr hT]
  | query_bind t k ih =>
    intro st T hT
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [evalK_bind, implC_step S e Kf K' ro hro chal σ t st T hT]
    set st' := ((implP e (K := K) S.g K' (chalPair chal) (respD S e chal σ) (chal 0) t).run
      st : Id _)
    rw [ih st'.1 st'.2 _ Finset.subset_union_right]
    congr 1
    rw [Finset.union_assoc, Finset.union_eq_right.mpr (ptsOf_mono S e chal σ
      (implP_recs_mono S e K' (chalPair chal) (respD S e chal σ) (chal 0) (k st'.1) st'.2))]
    rfl

omit [DecidableEq M] in
theorem solveC_eval (Kf : PD n G M → F) (chal : Fin (2 * (n * K) + 1) → G) (y : F)
    (σ : Fin d → F) (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) (T : Finset G) :
    evalK S.g Kf (solveC S e chal y σ r₁ r₂ i j) T =
      (solveP S e chal y σ r₁ r₂ i j, T ∪ compP chal r₁ r₂ i j) := by
  classical
  rcases r₁ with _ | a <;> rcases r₂ with _ | b
  · simp only [solveC, solveP, compP, evalK_bind, evalK_dl, evalK_pure]
    congr 1
    ext P; simp [or_comm, or_left_comm]
  · simp only [solveC, solveP, compP, evalK_bind, evalK_dl, evalK_pure]
    rw [Finset.union_singleton]
  · simp only [solveC, solveP, compP, evalK_bind, evalK_dl, evalK_pure]
    rw [Finset.union_singleton]
  · by_cases hρ : a.ρ ≠ b.ρ
    · simp only [solveC, solveP, compP]
      rw [ite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, evalK_pure, Finset.union_empty]
    · simp only [solveC, solveP, compP]
      rw [ite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ]
      simp only [evalK_bind, evalK_dl, evalK_pure]
      rw [Finset.union_singleton]

/-- The list of all pairs, in the order `solveAll` handles them. -/
def pairsL (n K : ℕ) : List (Fin n × ℕ) :=
  (List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j)

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem mem_pairsL {i : Fin n} {j : ℕ} : (i, j) ∈ pairsL n K ↔ j < K := by
  simp [pairsL]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The list `pairsL n K` enumerates the finite set `allPairs K`. -/
theorem pairsL_toFinset : (pairsL n K).toFinset = allPairs K := by
  ext ⟨i, j⟩; simp [pairsL, allPairs]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- Looking up a member `q` of `L` in the association list `L.map fun p => (p, f p)` gives
`f q`. -/
theorem lookup_map_pair {β : Type} (f : Fin n × ℕ → β) (L : List (Fin n × ℕ)) (q : Fin n × ℕ)
    (hq : q ∈ L) : (L.map fun p => (p, f p)).lookup q = some (f q) := by
  induction L with
  | nil => simp at hq
  | cons a as ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases hqa : q = a
    · subst hqa; simp
    · have : (q == a) = false := by simpa using hqa
      rw [this]
      exact ih (by simpa [hqa] using hq)

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The assembled answer vector depends only on the solutions of the pairs `(i, j)` with
`j < K`. -/
theorem assemble_congr (y : F) {sol sol' : Fin n → ℕ → F × F}
    (h : ∀ i j, j < K → sol i j = sol' i j) : assemble (K := K) y sol = assemble y sol' := by
  funext idx
  unfold assemble
  split_ifs with h0 hp hpar
  · rfl
  · have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK => by
      subst hK; have := idx.isLt; simp at this; omega
    rw [h _ _ (Nat.mod_lt _ hKpos)]
  · have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK => by
      subst hK; have := idx.isLt; simp at this; omega
    rw [h _ _ (Nat.mod_lt _ hKpos)]
  · rfl

variable [SampleableType F] [Fintype G] [Fintype M]

omit [SampleableType F] [Fintype G] [Fintype M] in
/-- **The core, evaluated against `H`, is the eager analysis object.** -/
theorem core_eval (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (c' : F) (H : PD n G M → F) :
    evalK S.g H (core S e A ω chal σ c') ∅ = outB S e A ω chal σ H c' := by
  unfold core outB runP gameP
  rw [evalK_bind, implC_run S e H H roC (fun y T => evalK_ro S H y T) chal σ _ PSt.init ∅
    (by simp [ptsOf, PSt.init])]
  simp only
  rw [evalK_bind, evalK_ro, evalK_bind, implC_run S e H _ (ovRo _ c')
    (fun y T => evalK_ovRo S H _ c' y T) chal σ _ PSt.init _ (by simp [ptsOf, PSt.init])]
  simp only
  unfold solveAll
  rw [evalK_bind, evalK_mapM_gen S H _ (fun p => (p, solveP S e chal _ σ _ _ p.1 p.2))
    (fun p => compP chal _ _ p.1 p.2) (fun p T => by
      rw [evalK_bind, solveC_eval, evalK_pure]) _, evalK_pure]
  simp only [Prod.mk.injEq]
  constructor
  · apply assemble_congr
    intro i j hj
    unfold lookupSol
    rw [show ((List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j)) = pairsL n K
      from rfl]
    erw [lookup_map_pair _ _ (i, j) (mem_pairsL.2 hj)]
    rfl
  · rw [show ((List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j)) = pairsL n K
      from rfl, pairsL_toFinset]

/-- **The OMDL adversary**, with a lazily sampled random oracle: it draws the forger's tape, the
corrupted shares and the second challenge, then runs `core`. -/
noncomputable def redBL (A : PForger n π F G M) : OMDLAdv F G (2 * (n * K)) := fun chal => do
  let ω ← liftComp A.gen (OSpec F G)
  let σ ← liftComp ($ᵗ (Fin d → F)) (OSpec F G)
  let c' ← liftComp ($ᵗ F) (OSpec F G)
  (simulateQ lazyI (core S e A ω chal σ c')).run' ∅

/-- **The lazy reduction with the true discrete-log oracle** is distributed as the eager
analysis: four draws, then `outB`. -/
theorem redBL_sim (A : PForger n π F G M) (chal : Fin (2 * (n * K) + 1) → G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g) (redBL S e A chal)).run ∅ =ᵈ
      (do
        let ω ← A.gen
        let σ ← ($ᵗ (Fin d → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c' ← ($ᵗ F : ProbComp F)
        pure (outB S e A ω chal σ H c')) := by
  unfold redBL
  simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left, coinsI_sim,
    bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ => ?_
  have key : ∀ c' : F, (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      ((simulateQ (lazyI (n := n) (M := M)) (core S e A ω chal σ c')).run' ∅)).run ∅ =ᵈ
      ((fun H => outB S e A ω chal σ H c') <$> ($ᵗ (PD n G M → F) : ProbComp _)) := by
    intro c'
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
    have := lazy_evalK (n := n) (M := M) S.g (core S e A ω chal σ c') ∅ ∅
    have hm : ∀ H : PD n G M → F, merge (∅ : (PH n F G M).QueryCache) H = H := fun H => by
      funext y; simp [merge]
    simp only [hm, core_eval] at this
    exact this
  refine (EvalDistEq.bind_right _ fun c' => key c').trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

end core

end Frost.Plain
