import Frost.ROM.SeedRO
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
  # Pre-filling a point of the lazy random oracle (R4)

  A run of the lazy random oracle with programming (`lazyP`) from a cache in which a point `X` is
  free is dominated by the run from the cache in which `X` already holds `v`, as long as `X` never
  receives another value (`lazyP_dominated_fill`). This is the step that lets the honest
  participant's preprocessing proof commit to `Kₕ = H₃(…)` at round 1 and *program* the batch
  point only at round 2.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]

/-- The point `X` holds a value other than `v`. -/
def BadAt (X : D) (v : R) (c : (D →ₒ R).QueryCache) : Prop := ∃ w, c X = some w ∧ w ≠ v

/-- A hash query at a cached point returns the cached answer and leaves the cache unchanged. -/
theorem lazyP_run_inl_some {x : D} {c : (D →ₒ R).QueryCache} {w : R} (h : c x = some w) :
    (lazyP (D := D) (R := R) (.inl x)).run c = pure (w, c) := by
  simp only [lazyP, QueryImpl.add_apply_inl]
  exact QueryImpl.withCaching_run_some _ h

/-- A hash query at an uncached point samples a uniform answer and caches it. -/
theorem lazyP_run_inl_none {x : D} {c : (D →ₒ R).QueryCache} (h : c x = none) :
    (lazyP (D := D) (R := R) (.inl x)).run c =
      (($ᵗ R : ProbComp R) >>= fun w => pure (w, c.cacheQuery x w)) := by
  simp only [lazyP, QueryImpl.add_apply_inl]
  rw [QueryImpl.withCaching_run_none _ h]
  simp [uniformSampleImpl_apply]

/-- A programming query `p` returns `progOk c p` and leaves the cache `progC c p`, without
sampling. -/
theorem lazyP_run_inr (p : D × R) (c : (D →ₒ R).QueryCache) :
    (lazyP (D := D) (R := R) (.inr p)).run c = pure (progOk c p, progC c p) := by
  simp [lazyP, progLazy, StateT.run]

omit [SampleableType R] [DecidableEq R] in
/-- Programming a point that is already cached does not change the cache. -/
theorem progC_of_some {c : (D →ₒ R).QueryCache} {p : D × R} {w : R} (h : c p.1 = some w) :
    progC c p = c := by
  simp [progC, h]

omit [SampleableType R] [DecidableEq R] in
/-- Programming an uncached point `p.1` caches the value `p.2` there. -/
theorem progC_of_none {c : (D →ₒ R).QueryCache} {p : D × R} (h : c p.1 = none) :
    progC c p = c.cacheQuery p.1 p.2 := by
  simp [progC, h]

omit [SampleableType R] [DecidableEq R] in
/-- Programming the point `p.1` does not change the cache at any other point. -/
theorem progC_apply_of_ne (c : (D →ₒ R).QueryCache) (p : D × R) {y : D} (hy : y ≠ p.1) :
    progC c p y = c y := by
  unfold progC; split_ifs
  · rfl
  · exact QueryCache.cacheQuery_of_ne _ _ hy

omit [SampleableType R] [DecidableEq R] in
theorem progC_cacheQuery_comm (c : (D →ₒ R).QueryCache) (p : D × R) {y : D} (hy : y ≠ p.1)
    (w : R) : progC (c.cacheQuery y w) p = (progC c p).cacheQuery y w := by
  unfold progC
  rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hy)]
  split_ifs
  · rfl
  · exact QueryCache.cacheQuery_comm (spec := D →ₒ R) c hy w p.2

omit [SampleableType R] [DecidableEq R] in
theorem progC_progC_comm (c : (D →ₒ R).QueryCache) (p q : D × R) (h : q.1 ≠ p.1) :
    progC (progC c q) p = progC (progC c p) q := by
  unfold progC
  rw [show (if (c q.1).isSome then c else c.cacheQuery q.1 q.2) p.1 = c p.1 by
    split_ifs
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ (Ne.symm h)]
  rw [show (if (c p.1).isSome then c else c.cacheQuery p.1 p.2) q.1 = c q.1 by
    split_ifs
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ h]
  split_ifs <;> first | rfl | exact QueryCache.cacheQuery_comm (spec := D →ₒ R) c h q.2 p.2

/-- Lazy runs never change a cached answer. -/
theorem lazyP_step_mono (t : (PSpec D R).Domain) (c : (D →ₒ R).QueryCache) :
    ∀ z ∈ support ((lazyP (D := D) (R := R) t).run c), c ≤ z.2 := by
  intro z hz
  rcases t with x | p
  · cases hcx : c x with
    | some w =>
      rw [lazyP_run_inl_some hcx] at hz
      simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl
    | none =>
      rw [lazyP_run_inl_none hcx] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact QueryCache.le_cacheQuery _ hcx
  · rw [lazyP_run_inr] at hz
    simp only [add_apply_inr, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact progC_mono _ _

/-- A bad point stays bad. -/
theorem lazyP_preserves_badAt (X : D) (v : R) :
    QueryImpl.PreservesInv (lazyP (D := D) (R := R)) (BadAt X v) := by
  intro t c ⟨w, hw, hne⟩ z hz
  exact ⟨w, lazyP_step_mono t c z hz hw, hne⟩

omit [DecidableEq D] [DecidableEq R] in
theorem prEvent_le_of_map_eq {α σ₁ σ₂ : Type} {m₁ : ProbComp (α × σ₁)} {m₂ : ProbComp (α × σ₂)}
    (f : σ₁ → σ₂) (B : σ₁ → Prop) (Q : α × σ₂ → Prop)
    (h : (fun z => (z.1, f z.2)) <$> m₁ = m₂) :
    Pr{let z ← m₁}[Q (z.1, f z.2) ∧ B z.2] ≤ Pr{let z ← m₂}[Q z] := by
  subst h
  rw [prEvent_map]
  exact prEvent_mono _ _ _ fun z hz => hz.1

/-- **Pre-filling dominates.** Until `X` holds a value other than `v`, a lazy step from `c`, with
`X` filled afterwards, is dominated by the step from `c` with `X` filled. -/
theorem lazyP_dominated_fill (X : D) (v : R) :
    QueryImpl.DominatedUntilBad (lazyP (D := D) (R := R)) lazyP (fun c => progC c (X, v))
      (fun _ => True) (BadAt X v) := by
  classical
  intro t c _ hb Q
  beta_reduce
  rcases t with y | ⟨y, w⟩
  · by_cases hyX : y = X
    · subst hyX
      cases hcy : c y with
      | some w =>
        have hw : w = v := by
          by_contra hne; exact hb ⟨w, hcy, hne⟩
        subst hw
        refine prEvent_le_of_map_eq (fun c => progC c (y, w)) (fun c => ¬BadAt y w c) Q ?_
        rw [lazyP_run_inl_some hcy, progC_of_some (p := (y, w)) hcy, lazyP_run_inl_some hcy]
        simp [progC_of_some (p := (y, w)) hcy]
      | none =>
        rw [lazyP_run_inl_none hcy, progC_of_none (p := (y, v)) hcy,
          lazyP_run_inl_some (x := y) (w := v) (by simp)]
        simp only [prEvent_norm]
        calc _ ≤ Pr{let w' ← ($ᵗ R : ProbComp R)}[Q (v, c.cacheQuery y v)] := by
              refine prEvent_mono _ _ _ fun w' hw' => ?_
              obtain ⟨hq, hnb⟩ := hw'
              have : w' = v := by
                by_contra hne; exact hnb ⟨w', by simp, hne⟩
              subst this
              simpa [progC_of_some (p := (y, w')) (show (c.cacheQuery y w') y = some w' by simp)]
                using hq
          _ ≤ _ := by
              by_cases hq : Q (v, c.cacheQuery y v)
              · simp [hq]
              · simp [hq]
    · cases hcy : c y with
      | some w =>
        have hcy' : progC c (X, v) y = some w := by rw [progC_apply_of_ne _ _ hyX, hcy]
        refine prEvent_le_of_map_eq (fun c => progC c (X, v)) (fun c => ¬BadAt X v c) Q ?_
        rw [lazyP_run_inl_some hcy, lazyP_run_inl_some hcy']
        simp
      | none =>
        have hcy' : progC c (X, v) y = none := by rw [progC_apply_of_ne _ _ hyX, hcy]
        refine prEvent_le_of_map_eq (fun c => progC c (X, v)) (fun c => ¬BadAt X v c) Q ?_
        rw [lazyP_run_inl_none hcy, lazyP_run_inl_none hcy']
        simp [progC_cacheQuery_comm c (X, v) (y := y) (show y ≠ (X, v).1 from hyX)]
  · by_cases hyX : y = X
    · subst hyX
      cases hcy : c y with
      | some u =>
        have hu : u = v := by
          by_contra hne; exact hb ⟨u, hcy, hne⟩
        subst hu
        refine prEvent_le_of_map_eq (fun c => progC c (y, u)) (fun c => ¬BadAt y u c) Q ?_
        rw [lazyP_run_inr, lazyP_run_inr]
        simp [progC_of_some (p := (y, u)) hcy, progC_of_some (p := (y, w)) hcy]
      | none =>
        rw [lazyP_run_inr, lazyP_run_inr, progC_of_none (p := (y, v)) hcy]
        have hfill : progC (c.cacheQuery y v) (y, w) = c.cacheQuery y v :=
          progC_of_some (p := (y, w)) (show (c.cacheQuery y v) y = some v by simp)
        rw [hfill, prEvent_pure, prEvent_pure]
        by_cases hwv : w = v
        · subst hwv
          have e1 : progOk c (y, w) = progOk (c.cacheQuery y w) (y, w) := by
            simp [progOk, hcy]
          have e2 : progC (progC c (y, w)) (y, w) = c.cacheQuery y w := by
            rw [progC_of_none (p := (y, w)) hcy]
            exact progC_of_some (p := (y, w)) (show (c.cacheQuery y w) y = some w by simp)
          rw [e2, ← e1]
          split_ifs with h1 h2 <;> simp_all
        · have hbad : BadAt y v (progC c (y, w)) :=
            ⟨w, by rw [progC_of_none (p := (y, w)) hcy]; simp, hwv⟩
          split_ifs with h1 <;> simp_all
    · have hok : progOk (progC c (X, v)) (y, w) = progOk c (y, w) := by
        simp only [progOk, progC_apply_of_ne c (X, v) (y := y) (show y ≠ (X, v).1 from hyX)]
      refine prEvent_le_of_map_eq (fun c => progC c (X, v)) (fun c => ¬BadAt X v c) Q ?_
      rw [lazyP_run_inr, lazyP_run_inr, hok, map_pure,
        progC_progC_comm c (X, v) (y, w) (show (y, w).1 ≠ (X, v).1 from hyX)]

/-- Lazy runs never change a cached answer. -/
theorem lazyP_run_mono {α : Type} (oa : OracleComp (PSpec D R) α) (c : (D →ₒ R).QueryCache) :
    ∀ z ∈ support ((simulateQ (lazyP (D := D) (R := R)) oa).run c), c ≤ z.2 := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact le_trans (lazyP_step_mono t c w hw) (ih w.1 w.2 z hz)

/-- **Pre-filling dominates, for whole runs.** -/
theorem lazyP_fill_le {α : Type} (oa : OracleComp (PSpec D R) α) (c : (D →ₒ R).QueryCache)
    (X : D) (v : R) (Q : α × (D →ₒ R).QueryCache → Prop) :
    Pr{let z ← (simulateQ (lazyP (D := D) (R := R)) oa).run c}[Q (z.1, progC z.2 (X, v)) ∧
        ¬BadAt X v z.2] ≤
      Pr{let z ← (simulateQ (lazyP (D := D) (R := R)) oa).run (progC c (X, v))}[Q z] :=
  (lazyP_dominated_fill X v).prEvent_simulateQ_run_map_and_not_bad_le
    (fun _ _ _ _ _ => trivial) (lazyP_preserves_badAt X v) oa c trivial Q

/-- A programming query at a point that already holds the value changes nothing and answers
`true`. -/
theorem lazyP_run_bind_prog {α β : Type} (pre : OracleComp (PSpec D R) α) (X : D) (v : R)
    (rest : α → Bool → OracleComp (PSpec D R) β) (c : (D →ₒ R).QueryCache)
    (hc : c X = some v) :
    (simulateQ (lazyP (D := D) (R := R)) (pre >>= fun a =>
        liftM ((PSpec D R).query (.inr (X, v))) >>= fun fr => rest a fr)).run c =ᵈ
      (simulateQ (lazyP (D := D) (R := R)) (pre >>= fun a => rest a true)).run c := by
  let : MeasurableSpace (β × (D →ₒ R).QueryCache) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [simulateQ_bind, StateT.run_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
  have hX : z.2 X = some v := lazyP_run_mono pre c z hz hc
  have e : (simulateQ (lazyP (D := D) (R := R))
      (liftM ((PSpec D R).query (.inr (X, v))) : OracleComp (PSpec D R) Bool)).run z.2 =
      pure (true, z.2) := by
    rw [show simulateQ (lazyP (D := D) (R := R))
        (liftM ((PSpec D R).query (.inr (X, v))) : OracleComp (PSpec D R) Bool) =
        lazyP (.inr (X, v)) by simp]
    rw [lazyP_run_inr, progC_of_some (p := (X, v)) hX]
    simp [progOk, hX]
  rw [e, pure_bind]

end Frost.ROM
