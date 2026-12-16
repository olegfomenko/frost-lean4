import Frost.Plain.Suf3.GoodA
import Frost.Plain.Suf3.LazyB

/-!
  # Plain FROST with fewer corruptions: the reduction with a lazily sampled random oracle

  `redBLA` samples the random oracle lazily. Its two runs, the queries for the anchors' shares and
  the final solving are one computation `coreA`; with the true discrete-log oracle it is
  distributed as the eager analysis object `outBA` (`redBLA_sim`).

  Checked claims: `valsA_congr`, `implCA_run`, `solveCA_eval`, `coreA_eval`, `redBLA_sim`.
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

section core

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

omit [DecidableEq G] [DecidableEq M] in
/-- The reconstruction only reads the anchor values of the queried anchors. -/
theorem valsA_congr (y : F) (σ : Fin c → F) (av av' : Fin m → F) (L₁ L₂ : List (Rec n F G M))
    (hq : ∀ a ∈ qList S e' (K := K) L₁ L₂, av a = av' a) :
    recon S e e' (K := K) y σ av L₁ L₂ = recon S e e' (K := K) y σ av' L₁ L₂ := by
  unfold recon
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun o ho => ?_
  rcases o with _ | i
  · rfl
  · simp only [valsA]
    split_ifs with hic
    · rfl
    · cases hdv : dval S (K := K) L₁ L₂ i with
      | some v => rfl
      | none =>
        simp only
        unfold Nset at ho
        rcases Finset.mem_insert.1 ho with h | ho
        · exact absurd h (by simp)
        · obtain ⟨i', hi', hii⟩ := Finset.mem_map.1 ho
          simp only [Function.Embedding.some_apply, Option.some.injEq] at hii
          subst hii
          have hiD : i' ∉ Dset S (K := K) L₁ L₂ := by simp [Dset, hdv]
          rcases Finset.mem_union.1 hi' with h | h
          · rcases Finset.mem_union.1 h with h | h
            · exact absurd h hic
            · exact absurd h hiD
          · simp only [List.mem_toFinset, List.mem_map] at h
            obtain ⟨a, ha, rfl⟩ := h
            rw [ancIdx_ancA]
            exact hq a ha

/-- The reduction's handler for one run; `ro` answers hash queries. -/
noncomputable def implCA (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) :
    QueryImpl (PSp n π F G M) (StateT (PSt n F G M) (OracleComp (CSpec n F G M)))
  | .inl y => liftM (ro y)
  | .inr (.prep i) => fun st => pure (prepH e (π := π) K (chalPair (cmA chal)) st i)
  | .inr (.sign i mm B) => fun st =>
    if i ∈ corrSet e then pure (none, st) else
    match findPair (chalPair (cmA chal)) st i B with
    | none => pure (none, st)
    | some j =>
      if NZ B then do
        let ρs ← (List.finRange n).mapM fun l =>
          if (B l).isSome then ro (.inl (l, mm, B)) else pure 0
        let cc ← ro (.inr (groupR B ρs, cmA chal 0 + st.off.1 • S.g, mm))
        let z ← dlC (n := n) (M := M) (ptA S e' chal σ i j B (ρs.getD i 0) cc)
        pure (some (z + lamS S B i * st.off.2 i * cc), { st with
          used := (i, j) :: st.used
          recs := st.recs ++ [⟨i, j, mm, B, ρs.getD i 0, cc, z + lamS S B i * st.off.2 i * cc,
            st.off.2 i, groupR B ρs⟩]
          fix := true })
      else pure (none, st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffH st Δ δ)

/-- Solving pair `(i, j)`, with discrete-log queries. -/
noncomputable def solveCA (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : OracleComp (CSpec n F G M) (F × F) :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      pure (wOfA S sh a - a.ρ * ((wOfA S sh a - wOfA S sh b) / (a.ρ - b.ρ)),
        (wOfA S sh a - wOfA S sh b) / (a.ρ - b.ρ))
    else do
      let e₀ ← dlC (n := n) (M := M) (chalPair chal i j).2
      pure (wOfA S sh a - a.ρ * e₀, e₀)
  | some a, none => do
    let e₀ ← dlC (n := n) (M := M) (chalPair chal i j).2
    pure (wOfA S sh a - a.ρ * e₀, e₀)
  | none, some b => do
    let e₀ ← dlC (n := n) (M := M) (chalPair chal i j).2
    pure (wOfA S sh b - b.ρ * e₀, e₀)
  | none, none => do
    let dd ← dlC (n := n) (M := M) (chalPair chal i j).1
    let e₀ ← dlC (n := n) (M := M) (chalPair chal i j).2
    pure (dd, e₀)

/-- Solving every pair, in the order of `allPairs`. -/
noncomputable def solveAllA (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F)
    (L₁ L₂ : List (Rec n F G M)) : OracleComp (CSpec n F G M) (List ((Fin n × ℕ) × (F × F))) :=
  (pairsL n K).mapM fun p => do
    let s ← solveCA S chal sh (findR L₁ p.1 p.2) (findR L₂ p.1 p.2) p.1 p.2
    pure (p, s)

/-- **The reduction's computation**: both runs (the second with the answer at the forgery's
point replaced by `c'`), the queries for the anchors' shares, the reconstruction, then the
solving. -/
noncomputable def coreA (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + m + 1) → G)
    (σ : Fin c → F) (c' : F) : OracleComp (CSpec n F G M) (Fin (2 * (n * K) + m + 1) → F) := do
  let z₁ ← (simulateQ (implCA S e e' roC chal σ)
    (A.main ω (csB e σ) (cmA chal 0) (shareGG S e' (cmA chal 0) (sigG S σ chal)))).run PSt.init
  let x : PD n G M := .inr (z₁.1.2.1, cmA chal 0 + z₁.2.off.1 • S.g, z₁.1.1)
  let hx ← roC x
  let z₂ ← (simulateQ (implCA S e e' (ovRo x c') chal σ)
    (A.main ω (csB e σ) (cmA chal 0) (shareGG S e' (cmA chal 0) (sigG S σ chal)))).run PSt.init
  let y := (z₁.1.2.2 - z₂.1.2.2) / (hx - c') - z₁.2.off.1
  let qs ← (qList S e' (K := K) z₁.2.recs z₂.2.recs).mapM fun a => do
    let v ← dlC (n := n) (M := M) (caA chal a)
    pure (a, v)
  let P := recon S e e' (K := K) y σ (fun a => (qs.lookup a).getD 0) z₁.2.recs z₂.2.recs
  let sols ← solveAllA S (cmA chal) (fun i => P.eval (S.pt i)) z₁.2.recs z₂.2.recs
  pure (assembleA y (lookupSol sols) (fun a => P.eval (S.pt (ancA e' a))))

/-! ### Deterministic evaluation -/

omit [DecidableEq F] [DecidableEq M] in
theorem ptsA_mono (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) {st st' : PSt n F G M}
    (h' : ∀ r ∈ st.recs, r ∈ st'.recs) : ptsA S e' chal σ st ⊆ ptsA S e' chal σ st' := by
  intro P hP
  unfold ptsA at hP ⊢
  simp only [List.mem_toFinset, List.mem_map] at hP ⊢
  obtain ⟨r, hr, rfl⟩ := hP
  exact ⟨r, h' r hr, rfl⟩

omit [DecidableEq F] [DecidableEq M] in
theorem implCA_step (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + m + 1) → G)
    (σ : Fin c → F) (t : (PSp n π F G M).Domain) (st : PSt n F G M) (U : Finset G)
    (hU : ptsA S e' chal σ st ⊆ U) :
    evalK S.g Kf ((implCA S e e' ro chal σ t).run st) U =
      (((implP e (K := K) S.g K' (chalPair (cmA chal)) (respDA S e' chal σ) (cmA chal 0) t).run
          st : Id _),
        U ∪ ptsA S e' chal σ ((implP e (K := K) S.g K' (chalPair (cmA chal)) (respDA S e' chal σ)
          (cmA chal 0) t).run st : Id _).2) := by
  classical
  rcases t with y | q
  · change evalK S.g Kf ((liftM (ro y) : StateT (PSt n F G M) (OracleComp (CSpec n F G M)) F
      ).run st) U = ((K' y, st), U ∪ ptsA S e' chal σ st)
    rw [StateT.run_monadLift]
    simp only [monadLift_self]
    rw [evalK_bind, hro, evalK_pure, Finset.union_eq_left.mpr hU]
  · cases q with
    | prep i =>
      change evalK S.g Kf (pure (prepH e (π := π) K (chalPair (cmA chal)) st i)) U =
        (prepH e (π := π) K (chalPair (cmA chal)) st i,
          U ∪ ptsA S e' chal σ (prepH e (π := π) K (chalPair (cmA chal)) st i).2)
      rw [evalK_pure]
      have : ptsA S e' chal σ (prepH e (π := π) K (chalPair (cmA chal)) st i).2 =
          ptsA S e' chal σ st := by
        unfold prepH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hU]
    | setOff Δ δ =>
      change evalK S.g Kf (pure ((), setOffH st Δ δ)) U =
        (((), setOffH st Δ δ), U ∪ ptsA S e' chal σ (setOffH st Δ δ))
      rw [evalK_pure]
      have : ptsA S e' chal σ (setOffH st Δ δ) = ptsA S e' chal σ st := by
        unfold setOffH; split_ifs <;> rfl
      rw [this, Finset.union_eq_left.mpr hU]
    | sign i mm B =>
      change evalK S.g Kf ((implCA S e e' ro chal σ (.inr (.sign i mm B))).run st) U =
        (signP e S.g K' (chalPair (cmA chal)) (respDA S e' chal σ) (cmA chal 0) i mm B st,
          U ∪ ptsA S e' chal σ (signP e S.g K' (chalPair (cmA chal)) (respDA S e' chal σ)
            (cmA chal 0) i mm B st).2)
      simp only [implCA, signP, StateT.run]
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc, evalK_pure, Finset.union_eq_left.mpr hU]
      rw [ite_eq_right hc, ite_eq_right hc]
      cases hf : findPair (chalPair (cmA chal)) st i B with
      | none =>
        simp only
        rw [evalK_pure, Finset.union_eq_left.mpr hU]
      | some j =>
        simp only
        by_cases hnz : NZ B
        · rw [ite_eq_left hnz, ite_eq_left hnz]
          have hmap := evalK_mapM_gen S Kf (fun l : Fin n => if (B l).isSome then
              ro (.inl (l, mm, B)) else pure 0) (fun l => if (B l).isSome then K' (.inl (l, mm, B))
              else 0) (fun _ => ∅) (fun l T => by
                split_ifs
                · rw [hro]; simp
                · rw [evalK_pure]; simp) (List.finRange n)
          have hbe : ((List.finRange n).toFinset.biUnion fun _ => (∅ : Finset G)) = ∅ := by
            ext; simp
          rw [evalK_bind, hmap, evalK_bind, hro, evalK_bind, evalK_dl, evalK_pure, hbe]
          simp only [Finset.union_empty, rhoOf, respDA]
          congr 1
          unfold ptsA
          simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rw [← Finset.union_assoc, Finset.union_eq_left.mpr (show (List.map (fun r =>
            ptA S e' chal σ r.i r.j r.B r.ρ r.c) st.recs).toFinset ⊆ U from hU),
            Finset.union_singleton]
        · rw [ite_eq_right hnz, ite_eq_right hnz, evalK_pure, Finset.union_eq_left.mpr hU]

omit [DecidableEq M] [DecidableEq F] in
theorem implCA_run (Kf K' : PD n G M → F) (ro : PD n G M → OracleComp (CSpec n F G M) F)
    (hro : ∀ y T, evalK S.g Kf (ro y) T = (K' y, T)) (chal : Fin (2 * (n * K) + m + 1) → G)
    (σ : Fin c → F) {α : Type} (oa : OracleComp (PSp n π F G M) α) :
    ∀ st U, ptsA S e' chal σ st ⊆ U →
      evalK S.g Kf ((simulateQ (implCA S e e' ro chal σ) oa).run st) U =
        (((simulateQ (implP e (K := K) S.g K' (chalPair (cmA chal)) (respDA S e' chal σ)
            (cmA chal 0)) oa).run st : Id _),
          U ∪ ptsA S e' chal σ ((simulateQ (implP e (K := K) S.g K' (chalPair (cmA chal))
            (respDA S e' chal σ) (cmA chal 0)) oa).run st : Id _).2) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st U hU
    rw [simulateQ_pure, StateT.run_pure, evalK_pure]
    change _ = ((a, st), U ∪ ptsA S e' chal σ st)
    rw [Finset.union_eq_left.mpr hU]
  | query_bind t k ih =>
    intro st U hU
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [evalK_bind, implCA_step S e e' Kf K' ro hro chal σ t st U hU]
    set st' := ((implP e (K := K) S.g K' (chalPair (cmA chal)) (respDA S e' chal σ) (cmA chal 0)
      t).run st : Id _)
    rw [ih st'.1 st'.2 _ Finset.subset_union_right]
    congr 1
    rw [Finset.union_assoc, Finset.union_eq_right.mpr (ptsA_mono S e' chal σ
      (implP_recs_mono S e K' (chalPair (cmA chal)) (respDA S e' chal σ) (cmA chal 0) (k st'.1)
        st'.2))]
    rfl

omit [DecidableEq M] in
theorem solveCA_eval (Kf : PD n G M → F) (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) (U : Finset G) :
    evalK S.g Kf (solveCA S chal sh r₁ r₂ i j) U =
      (solvePA S chal sh r₁ r₂ i j, U ∪ compP chal r₁ r₂ i j) := by
  classical
  rcases r₁ with _ | a <;> rcases r₂ with _ | b
  · simp only [solveCA, solvePA, compP, evalK_bind, evalK_dl, evalK_pure]
    congr 1
    ext P; simp [or_comm, or_left_comm]
  · simp only [solveCA, solvePA, compP, evalK_bind, evalK_dl, evalK_pure]
    rw [Finset.union_singleton]
  · simp only [solveCA, solvePA, compP, evalK_bind, evalK_dl, evalK_pure]
    rw [Finset.union_singleton]
  · by_cases hρ : a.ρ ≠ b.ρ
    · simp only [solveCA, solvePA, compP]
      rw [ite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, evalK_pure, Finset.union_empty]
    · simp only [solveCA, solvePA, compP]
      rw [ite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ]
      simp only [evalK_bind, evalK_dl, evalK_pure]
      rw [Finset.union_singleton]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem lookup_map_val {α β : Type} [DecidableEq α] (f : α → β) (L : List α) (q : α)
    (hq : q ∈ L) : ((L.map fun p => (p, f p)).lookup q) = some (f q) := by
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
theorem assembleA_congr (y : F) (κ : Fin m → F) {sol sol' : Fin n → ℕ → F × F}
    (h : ∀ i j, j < K → sol i j = sol' i j) :
    assembleA (K := K) y sol κ = assembleA y sol' κ := by
  funext idx
  unfold assembleA
  split_ifs
  · rw [assemble_congr y h]
  · rfl

variable [SampleableType F] [Fintype G] [Fintype M]

omit [SampleableType F] [Fintype G] [Fintype M] in
/-- **The core, evaluated against `H`, is the eager analysis object.** -/
theorem coreA_eval (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + m + 1) → G)
    (σ : Fin c → F) (c' : F) (H : PD n G M → F) :
    evalK S.g H (coreA S e e' A ω chal σ c') ∅ = outBA S e e' A ω chal σ H c' := by
  unfold coreA outBA runPA gameP
  rw [evalK_bind, implCA_run S e e' H H roC (fun y T => evalK_ro S H y T) chal σ _ PSt.init ∅
    (by simp [ptsA, PSt.init])]
  simp only
  rw [evalK_bind, evalK_ro, evalK_bind, implCA_run S e e' H _ (ovRo _ c')
    (fun y T => evalK_ovRo S H _ c' y T) chal σ _ PSt.init _ (by simp [ptsA, PSt.init])]
  simp only
  rw [evalK_bind, evalK_mapM_gen S H _ (fun a => (a, dlogOf S.g (caA chal a)))
    (fun a => {caA chal a}) (fun a U => by
      rw [evalK_bind, evalK_dl, evalK_pure, Finset.union_singleton]) _]
  simp only
  unfold solveAllA
  rw [evalK_bind, evalK_mapM_gen S H _ (fun q => (q, solvePA S (cmA chal) _ _ _ q.1 q.2))
    (fun q => compP (cmA chal) _ _ q.1 q.2) (fun q U => by
      rw [evalK_bind, solveCA_eval, evalK_pure]) _, evalK_pure]
  -- the anchors' values
  have hrec : ∀ (y : F) (L₁ L₂ : List (Rec n F G M)),
      recon S e e' (K := K) y σ (fun a => ((List.map (fun a => (a, dlogOf S.g (caA chal a)))
        (qList S e' (K := K) L₁ L₂)).lookup a).getD 0) L₁ L₂ =
      recon S e e' (K := K) y σ (fun a => dlogOf S.g (caA chal a)) L₁ L₂ := fun y L₁ L₂ =>
    valsA_congr S e e' y σ _ _ L₁ L₂ fun a ha => by
      rw [lookup_map_val _ _ a ha]; rfl
  have hbu : ∀ (L : List (Fin m)), (L.toFinset.biUnion fun a => ({caA chal a} : Finset G)) =
      (L.map (caA chal)).toFinset := fun L => by
    ext P; simp [eq_comm]
  simp only [hrec, hbu, Prod.mk.injEq]
  constructor
  · apply assembleA_congr
    intro i j hj
    unfold lookupSol
    erw [lookup_map_pair _ _ (i, j) (mem_pairsL.2 hj)]
    rfl
  · rw [pairsL_toFinset]
    simp only [Finset.empty_union]
    ac_rfl
/-- **The OMDL adversary of the first case**, with a lazily sampled random oracle: it draws the
forger's tape, the corrupted shares and the resampled answer, then runs `coreA`. -/
noncomputable def redBLA (A : PForger n π F G M) : OMDLAdv F G (2 * (n * K) + m) := fun chal => do
  let ω ← liftComp A.gen (OSpec F G)
  let σ ← liftComp ($ᵗ (Fin c → F)) (OSpec F G)
  let c' ← liftComp ($ᵗ F) (OSpec F G)
  (simulateQ lazyI (coreA S e e' A ω chal σ c')).run' ∅

/-- **The lazy reduction with the true discrete-log oracle** is distributed as the eager
analysis. -/
theorem redBLA_sim (A : PForger n π F G M) (chal : Fin (2 * (n * K) + m + 1) → G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g) (redBLA S e e' A chal)).run ∅ =ᵈ
      (do
        let ω ← A.gen
        let σ ← ($ᵗ (Fin c → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c' ← ($ᵗ F : ProbComp F)
        pure (outBA S e e' A ω chal σ H c')) := by
  unfold redBLA
  simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left, coinsI_sim,
    bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ => ?_
  have key : ∀ c' : F, (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      ((simulateQ (lazyI (n := n) (M := M)) (coreA S e e' A ω chal σ c')).run' ∅)).run ∅ =ᵈ
      ((fun H => outBA S e e' A ω chal σ H c') <$> ($ᵗ (PD n G M → F) : ProbComp _)) := by
    intro c'
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
    have := lazy_evalK (n := n) (M := M) S.g (coreA S e e' A ω chal σ c') ∅ ∅
    have hm : ∀ H : PD n G M → F, merge (∅ : (PH n F G M).QueryCache) H = H := fun H => by
      funext y; simp [merge]
    simp only [hm, coreA_eval] at this
    exact this
  refine (EvalDistEq.bind_right _ fun c' => key c').trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

end core

end Frost.Plain
