import Frost.Plain.Suf3.RedB

/-!
  # Plain FROST, TS-SUF-3: the binding-factor reduction with a lazily sampled random oracle

  `redBLB` samples the random oracle lazily, so it is an efficient algorithm given the forger. Its
  two runs and the final solving are one computation `coreB` over hash queries and discrete-log
  queries. With the true discrete-log oracle it is distributed as the eager analysis object
  `outBB` (`redBLB_sim`).

  Checked claims: `implCB_run`, `solveCB_eval`, `coreB_eval`, `redBLB_sim`.
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π K T : ℕ}

section core

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- The reduction's handler for one run; `ro` answers hash queries, `sh` are the shares. -/
noncomputable def implCB (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (chal : Fin (2 * (n * K) + 1) → G) (Y : G) (sh : Fin n → F) :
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
        let c ← ro (.inr (groupR B ρs, Y + st.off.1 • S.g, m))
        let z ← dlC (n := n) (M := M) (ptBB chal i j (ρs.getD i 0))
        pure (some (z + lamS S B i * (sh i + st.off.2 i) * c), { st with
          used := (i, j) :: st.used
          recs := st.recs ++ [⟨i, j, m, B, ρs.getD i 0, c,
            z + lamS S B i * (sh i + st.off.2 i) * c, st.off.2 i, groupR B ρs⟩]
          fix := true })
      else pure (none, st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffH st Δ δ)

/-- Solving pair `(i, j)`, with discrete-log queries. -/
noncomputable def solveCB (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F) (Es : G) (es : F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : OracleComp (CSpec n F G M) (F × F) :=
  if (chalPair chal i j).2 = Es then
    match r₁, r₂ with
    | some a, _ => pure (wOfB S sh a - a.ρ * es, es)
    | none, some b => pure (wOfB S sh b - b.ρ * es, es)
    | none, none => do let dd ← dlC (n := n) (M := M) (chalPair chal i j).1; pure (dd, es)
  else
    match r₁, r₂ with
    | some a, some b =>
      if a.ρ ≠ b.ρ then
        pure (wOfB S sh a - a.ρ * ((wOfB S sh a - wOfB S sh b) / (a.ρ - b.ρ)),
          (wOfB S sh a - wOfB S sh b) / (a.ρ - b.ρ))
      else do
        let e' ← dlC (n := n) (M := M) (chalPair chal i j).2
        pure (wOfB S sh a - a.ρ * e', e')
    | some a, none => do
      let e' ← dlC (n := n) (M := M) (chalPair chal i j).2
      pure (wOfB S sh a - a.ρ * e', e')
    | none, some b => do
      let e' ← dlC (n := n) (M := M) (chalPair chal i j).2
      pure (wOfB S sh b - b.ρ * e', e')
    | none, none => do
      let dd ← dlC (n := n) (M := M) (chalPair chal i j).1
      let e' ← dlC (n := n) (M := M) (chalPair chal i j).2
      pure (dd, e')

/-- Solving every pair, in the order of `allPairs`. -/
noncomputable def solveAllB (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F) (Es : G) (es : F)
    (L₁ L₂ : List (Rec n F G M)) : OracleComp (CSpec n F G M) (List ((Fin n × ℕ) × (F × F))) :=
  (pairsL n K).mapM fun p => do
    let s ← solveCB S chal sh Es es (findR L₁ p.1 p.2) (findR L₂ p.1 p.2) p.1 p.2
    pure (p, s)

/-- **The reduction's computation**: the first run, the target `H₁(j*, m*, B*)`, the second run
with the answer there replaced by `c'`, the query for `X`, then the solving. -/
noncomputable def coreB (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (f : Fin (T + 1) → F) (c' : F) : OracleComp (CSpec n F G M) (Fin (2 * (n * K) + 1) → F) := do
  let z₁ ← (simulateQ (implCB S e roC chal (f 0 • S.g) (shOf S f))
    (A.main ω (corrupt e (shOf S f)) (f 0 • S.g) (fun i => shOf S f i • S.g))).run PSt.init
  let hc₁ ← roC (.inr (z₁.1.2.1, f 0 • S.g + z₁.2.off.1 • S.g, z₁.1.1))
  let r₁ : PRes n F G M := ⟨z₁.1.1, z₁.1.2.1, z₁.1.2.2, z₁.2, hc₁, f 0 • S.g + z₁.2.off.1 • S.g⟩
  match pickB e (chalPair chal) r₁ with
  | none => pure fun _ => 0
  | some p => do
    let x : PD n G M := .inl (p.1, r₁.m, p.2)
    let hx ← roC x
    let z₂ ← (simulateQ (implCB S e (ovRo x c') chal (f 0 • S.g) (shOf S f))
      (A.main ω (corrupt e (shOf S f)) (f 0 • S.g) (fun i => shOf S f i • S.g))).run PSt.init
    let hc₂ ← ovRo x c' (.inr (z₂.1.2.1, f 0 • S.g + z₂.2.off.1 • S.g, z₂.1.1))
    let r₂ : PRes n F G M :=
      ⟨z₂.1.1, z₂.1.2.1, z₂.1.2.2, z₂.2, hc₂, f 0 • S.g + z₂.2.off.1 • S.g⟩
    let y₀ ← dlC (n := n) (M := M) (chal 0)
    let sols ← solveAllB S chal (shOf S f) ((p.2 p.1).getD (0, 0)).2
      (esOf f r₁ r₂ z₁.2.off.1 z₂.2.off.1 hx c') z₁.2.recs z₂.2.recs
    pure (assemble y₀ (lookupSol sols))

/-! ### Deterministic evaluation -/

omit [DecidableEq F] [DecidableEq M] in
theorem ptsB_mono (chal : Fin (2 * (n * K) + 1) → G) {st st' : PSt n F G M}
    (h' : ∀ r ∈ st.recs, r ∈ st'.recs) : ptsB chal st ⊆ ptsB chal st' := by
  intro P hP
  unfold ptsB at hP ⊢
  simp only [List.mem_toFinset, List.mem_map] at hP ⊢
  obtain ⟨r, hr, rfl⟩ := hP
  exact ⟨r, h' r hr, rfl⟩

omit [DecidableEq F] [DecidableEq M] in
theorem implCB_step (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + 1) → G) (Y : G)
    (sh : Fin n → F) (t : (PSp n π F G M).Domain) (st : PSt n F G M) (U : Finset G)
    (hU : ptsB chal st ⊆ U) :
    evalK S.g Kf ((implCB S e ro chal Y sh t).run st) U =
      (((implP e (K := K) S.g K' (chalPair chal) (respDB S chal sh) Y t).run st : Id _),
        U ∪ ptsB chal ((implP e (K := K) S.g K' (chalPair chal) (respDB S chal sh) Y
          t).run st : Id _).2) := by
  classical
  rcases t with y | q
  · change evalK S.g Kf ((liftM (ro y) : StateT (PSt n F G M) (OracleComp (CSpec n F G M)) F
      ).run st) U = ((K' y, st), U ∪ ptsB chal st)
    rw [StateT.run_monadLift]
    simp only [monadLift_self]
    rw [evalK_bind, hro, evalK_pure, Finset.union_eq_left.mpr hU]
  · cases q with
    | prep i =>
      change evalK S.g Kf (pure (prepH e (π := π) K (chalPair chal) st i)) U =
        (prepH e (π := π) K (chalPair chal) st i,
          U ∪ ptsB chal (prepH e (π := π) K (chalPair chal) st i).2)
      rw [evalK_pure]
      have : ptsB chal (prepH e (π := π) K (chalPair chal) st i).2 = ptsB chal st := by
        unfold prepH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hU]
    | setOff Δ δ =>
      change evalK S.g Kf (pure ((), setOffH st Δ δ)) U =
        (((), setOffH st Δ δ), U ∪ ptsB chal (setOffH st Δ δ))
      rw [evalK_pure]
      have : ptsB chal (setOffH st Δ δ) = ptsB chal st := by
        unfold setOffH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hU]
    | sign i m B =>
      change evalK S.g Kf ((implCB S e ro chal Y sh (.inr (.sign i m B))).run st) U =
        (signP e S.g K' (chalPair chal) (respDB S chal sh) Y i m B st,
          U ∪ ptsB chal (signP e S.g K' (chalPair chal) (respDB S chal sh) Y i m B st).2)
      simp only [implCB, signP, StateT.run]
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc, evalK_pure, Finset.union_eq_left.mpr hU]
      rw [ite_eq_right hc, ite_eq_right hc]
      cases hf : findPair (chalPair chal) st i B with
      | none =>
        simp only
        rw [evalK_pure, Finset.union_eq_left.mpr hU]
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
          simp only [Finset.union_empty, rhoOf, respDB]
          congr 1
          unfold ptsB
          simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rw [← Finset.union_assoc, Finset.union_eq_left.mpr (show (List.map (fun r =>
            ptBB chal r.i r.j r.ρ) st.recs).toFinset ⊆ U from hU), Finset.union_singleton]
        · rw [ite_eq_right hnz, ite_eq_right hnz, evalK_pure, Finset.union_eq_left.mpr hU]

omit [DecidableEq M] [DecidableEq F] in
theorem implCB_run (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + 1) → G) (Y : G)
    (sh : Fin n → F) {α : Type} (oa : OracleComp (PSp n π F G M) α) :
    ∀ st U, ptsB chal st ⊆ U →
      evalK S.g Kf ((simulateQ (implCB S e ro chal Y sh) oa).run st) U =
        (((simulateQ (implP e (K := K) S.g K' (chalPair chal) (respDB S chal sh) Y) oa).run
            st : Id _),
          U ∪ ptsB chal ((simulateQ (implP e (K := K) S.g K' (chalPair chal)
            (respDB S chal sh) Y) oa).run st : Id _).2) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st U hU
    rw [simulateQ_pure, StateT.run_pure, evalK_pure]
    change _ = ((a, st), U ∪ ptsB chal st)
    rw [Finset.union_eq_left.mpr hU]
  | query_bind t k ih =>
    intro st U hU
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [evalK_bind, implCB_step S e Kf K' ro hro chal Y sh t st U hU]
    set st' := ((implP e (K := K) S.g K' (chalPair chal) (respDB S chal sh) Y t).run st : Id _)
    rw [ih st'.1 st'.2 _ Finset.subset_union_right]
    congr 1
    rw [Finset.union_assoc, Finset.union_eq_right.mpr (ptsB_mono chal
      (implP_recs_mono S e K' (chalPair chal) (respDB S chal sh) Y (k st'.1) st'.2))]
    rfl

omit [DecidableEq M] in
theorem solveCB_eval (Kf : PD n G M → F) (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F)
    (Es : G) (es : F) (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) (U : Finset G) :
    evalK S.g Kf (solveCB S chal sh Es es r₁ r₂ i j) U =
      (solvePB S chal sh Es es r₁ r₂ i j, U ∪ compPB chal Es r₁ r₂ i j) := by
  classical
  unfold solveCB solvePB compPB
  split_ifs with hE
  · rcases r₁ with _ | a <;> rcases r₂ with _ | b
    · simp only [evalK_bind, evalK_dl, evalK_pure]
      rw [Finset.union_singleton]
    · simp only [evalK_pure, Finset.union_empty]
    · simp only [evalK_pure, Finset.union_empty]
    · simp only [evalK_pure, Finset.union_empty]
  · rcases r₁ with _ | a <;> rcases r₂ with _ | b
    · simp only [compP, evalK_bind, evalK_dl, evalK_pure]
      congr 1
      ext P; simp [or_comm, or_left_comm]
    · simp only [compP, evalK_bind, evalK_dl, evalK_pure]
      rw [Finset.union_singleton]
    · simp only [compP, evalK_bind, evalK_dl, evalK_pure]
      rw [Finset.union_singleton]
    · by_cases hρ : a.ρ ≠ b.ρ
      · simp only [compP]
        rw [ite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, evalK_pure, Finset.union_empty]
      · simp only [compP]
        rw [ite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ]
        simp only [evalK_bind, evalK_dl, evalK_pure]
        rw [Finset.union_singleton]

variable [SampleableType F] [Fintype G] [Fintype M]

omit [SampleableType F] [Fintype G] [Fintype M] in
/-- **The core, evaluated against `H`, is the eager analysis object.** -/
theorem coreB_eval (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (f : Fin (T + 1) → F) (c' : F) (H : PD n G M → F) :
    evalK S.g H (coreB S e A ω chal f c') ∅ = outBB S e A ω chal f H c' := by
  unfold coreB outBB runPB gameP resP
  rw [evalK_bind, implCB_run S e H H roC (fun y T => evalK_ro S H y T) chal _ _ _ PSt.init ∅
    (by simp [ptsB, PSt.init])]
  simp only
  rw [evalK_bind, evalK_ro]
  simp only [Finset.empty_union]
  split
  · rename_i hp
    rw [hp]
    simp only [evalK_pure]
  · rename_i p hp
    rw [hp]
    simp only
    rw [evalK_bind, evalK_ro, evalK_bind, implCB_run S e H _ (ovRo _ c')
      (fun y T => evalK_ovRo S H _ c' y T) chal _ _ _ PSt.init _ (by simp [ptsB, PSt.init])]
    simp only
    rw [evalK_bind, evalK_ovRo, evalK_bind, evalK_dl]
    unfold solveAllB
    rw [evalK_bind, evalK_mapM_gen S H _ (fun q => (q, solvePB S chal (shOf S f) _ _ _ _ q.1 q.2))
      (fun q => compPB chal _ _ _ q.1 q.2) (fun q U => by
        rw [evalK_bind, solveCB_eval, evalK_pure]) _, evalK_pure]
    simp only [Prod.mk.injEq]
    constructor
    · apply assemble_congr
      intro i j hj
      unfold lookupSol
      erw [lookup_map_pair _ _ (i, j) (mem_pairsL.2 hj)]
      rfl
    · rw [pairsL_toFinset]
      ext P
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- **The OMDL adversary of the second case**, with a lazily sampled random oracle: it draws the
forger's tape, the dealer's polynomial and the resampled answer, then runs `coreB`. -/
noncomputable def redBLB (A : PForger n π F G M) : OMDLAdv F G (2 * (n * K)) := fun chal => do
  let ω ← liftComp A.gen (OSpec F G)
  let f ← liftComp ($ᵗ (Fin (T + 1) → F)) (OSpec F G)
  let c' ← liftComp ($ᵗ F) (OSpec F G)
  (simulateQ lazyI (coreB S e A ω chal f c')).run' ∅

/-- **The lazy reduction with the true discrete-log oracle** is distributed as the eager
analysis. -/
theorem redBLB_sim (A : PForger n π F G M) (chal : Fin (2 * (n * K) + 1) → G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g) (redBLB S e (T := T) A chal)).run ∅
      =ᵈ (do
        let ω ← A.gen
        let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c' ← ($ᵗ F : ProbComp F)
        pure (outBB S e A ω chal f H c')) := by
  unfold redBLB
  simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left, coinsI_sim,
    bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun f => ?_
  have key : ∀ c' : F, (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      ((simulateQ (lazyI (n := n) (M := M)) (coreB S e A ω chal f c')).run' ∅)).run ∅ =ᵈ
      ((fun H => outBB S e A ω chal f H c') <$> ($ᵗ (PD n G M → F) : ProbComp _)) := by
    intro c'
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
    have := lazy_evalK (n := n) (M := M) S.g (coreB S e A ω chal f c') ∅ ∅
    have hm : ∀ H : PD n G M → F, merge (∅ : (PH n F G M).QueryCache) H = H := fun H => by
      funext y; simp [merge]
    simp only [hm, coreB_eval] at this
    exact this
  refine (EvalDistEq.bind_right _ fun c' => key c').trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

end core

end Frost.Plain
