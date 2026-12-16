import Frost.Fig5.Flat

/-!
  # FROST-Interactive, exact Fig. 5: a programmed oracle against an overlaid cache

  `valRO prog`: the runtime of the game with the batches of `prog` answered first (first match)
  and every other point by the lazy random oracle. Against the plain lazy random oracle from the
  overlaid cache `ovl prog pv c` (programmed values, then extra values `pv`, then `c`), it is
  dominated until a cached point carries a programmed or extra value (`valRO_dominated`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M]

/-- The programmed value at a point of the game's domain. -/
def progv (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) : Option F :=
  match x with
  | .inr (.inr (.inl Kb)) => progOf prog Kb
  | _ => none

variable [SampleableType F]

/-- The runtime with programmed batches answered first. -/
noncomputable def valRO (prog : List ((Fin π → KT G) × F)) :
    QueryImpl (RS5 n π F G M) (StateT (C5 n π F G M) ProbComp)
  | .inl t => (H5 n π F G M).romImpl (.inl t)
  | .inr x => match progv prog x with
    | some v => pure v
    | none => (H5 n π F G M).romImpl (.inr x)

/-- The overlaid cache. -/
def ovl (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F) (c : C5 n π F G M) :
    C5 n π F G M :=
  QueryCache.ofFn fun x => (progv prog x).or ((pv x).or (c x))

/-- A cached point carries a programmed or extra value. -/
def hitC (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F) (c : C5 n π F G M) :
    Prop :=
  ∃ x, ((progv prog x).isSome ∨ (pv x).isSome) ∧ (c x).isSome

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
/-- The overlaid cache at a point `x`: the programmed value if any, else the extra value `pv x`
if any, else the cached value `c x`. -/
theorem ovl_apply (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F)
    (c : C5 n π F G M) (x : D5 n π F G M) :
    ovl prog pv c x = (progv prog x).or ((pv x).or (c x)) := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- A mapped equality bounds an event conjoined with anything. -/
theorem pr_map_le {α σ τ : Type} (A : ProbComp (α × σ)) (B : ProbComp (α × τ)) (f : σ → τ)
    (h : (fun z => (z.1, f z.2)) <$> A = B) (Q : α × τ → Prop) (P : α × σ → Prop) :
    Pr{let z ← A}[Q (z.1, f z.2) ∧ P z] ≤ Pr{let z ← B}[Q z] := by
  rw [← h]
  refine le_trans (prEvent_mono A _ (fun z => Q (z.1, f z.2)) fun z hz => hz.1) (le_of_eq ?_)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- An event that fails on the whole support. -/
theorem pr_false_le {α σ τ : Type} (A : ProbComp (α × σ)) (B : ProbComp (α × τ)) (f : σ → τ)
    (P : α × σ → Prop) (h : ∀ z ∈ support A, ¬ P z) (Q : α × τ → Prop) :
    Pr{let z ← A}[Q (z.1, f z.2) ∧ P z] ≤ Pr{let z ← B}[Q z] := by
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => h z hz hq.2]
  exact bot_le

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem ovl_cacheQuery (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F)
    (c : C5 n π F G M) (x : D5 n π F G M) (u : F) (hp : progv prog x = none) (hv : pv x = none) :
    ovl prog pv (c.cacheQuery x u) = (ovl prog pv c).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy; simp [ovl_apply, hp, hv]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    simp only [ovl_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ hy]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **One query.** -/
theorem valRO_step (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F)
    (t : (RS5 n π F G M).Domain) (c : C5 n π F G M) (hc : ¬ hitC prog pv c)
    (Q : (RS5 n π F G M).Range t × C5 n π F G M → Prop) :
    Pr{let z ← (valRO prog t).run c}[Q (z.1, ovl prog pv z.2) ∧ ¬ hitC prog pv z.2] ≤
      Pr{let z ← ((H5 n π F G M).romImpl t).run (ovl prog pv c)}[Q z] := by
  rcases t with u | x
  · refine pr_map_le _ _ _ ?_ Q _
    change (fun z => (z.1, ovl prog pv z.2)) <$> ((H5 n π F G M).romImpl (.inl u)).run c = _
    simp [OracleSpec.romImpl, unifFwdImpl]
  · rcases hpx : progv prog x with _ | v
    · rcases hvx : pv x with _ | w
      · refine pr_map_le _ _ _ ?_ Q _
        change (fun z => (z.1, ovl prog pv z.2)) <$> (match progv prog x with
          | some v => pure v
          | none => (H5 n π F G M).romImpl (.inr x) : StateT _ ProbComp F).run c = _
        rw [hpx]
        simp only [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
        have hov : (ovl prog pv c) x = c x := by simp [ovl_apply, hpx, hvx]
        rw [hov]
        rcases hcx : c x with _ | u
        · simp only [map_bind, map_pure]
          refine bind_congr fun u => ?_
          rw [ovl_cacheQuery prog pv c x u hpx hvx]
        · simp
      · refine pr_false_le _ _ _ _ (fun z hz hb => ?_) Q
        change z ∈ support ((match progv prog x with
          | some v => pure v
          | none => (H5 n π F G M).romImpl (.inr x) : StateT _ ProbComp F).run c) at hz
        rw [hpx] at hz
        simp only [OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hz
        rcases hcx : c x with _ | u
        · rw [hcx] at hz
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
          obtain ⟨u, -, rfl⟩ := hz
          exact hb ⟨x, Or.inr (by simp [hvx]), by simp⟩
        · exact hc ⟨x, Or.inr (by simp [hvx]), by simp [hcx]⟩
    · refine pr_map_le _ _ _ ?_ Q _
      change (fun z => (z.1, ovl prog pv z.2)) <$> (match progv prog x with
          | some v => pure v
          | none => (H5 n π F G M).romImpl (.inr x) : StateT _ ProbComp F).run c = _
      rw [hpx]
      simp only [OracleSpec.romImpl_apply_inr, randomOracle.run_eq]
      have hov : (ovl prog pv c) x = some v := by simp [ovl_apply, hpx]
      rw [hov]
      simp

omit [Field F] [AddCommGroup G] [Module F G] in
/-- One query answered by `valRO prog` keeps every cached point cached. -/
theorem valRO_hit_mono (prog : List ((Fin π → KT G) × F))
    (t : (RS5 n π F G M).Domain) (c : C5 n π F G M) :
    ∀ z ∈ support ((valRO prog t).run c), ∀ x, (c x).isSome → (z.2 x).isSome := by
  intro z hz x hx
  rcases t with u | y
  · change z ∈ support (((H5 n π F G M).romImpl (.inl u)).run c) at hz
    simp only [add_apply_inl, romImpl, unifFwdImpl, QueryImpl.ofLift_eq_id',
        QueryImpl.add_apply_inl, PFunctor.Handler.liftTarget_apply, ofPFunctor_toPFunctor,
        QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self, bind_pure_comp,
        MonadAttach.support_map, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
        Set.range_id, Set.image_univ, Set.mem_range] at hz
    obtain ⟨_, rfl⟩ := hz
    exact hx
  · change z ∈ support ((match progv prog y with
          | some v => pure v
          | none => (H5 n π F G M).romImpl (.inr y) : StateT _ ProbComp F).run c) at hz
    rcases hpy : progv prog y with _ | v
    · rw [hpy] at hz
      simp only [OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hz
      rcases hcy : c y with _ | u
      · rw [hcy] at hz
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨u, -, rfl⟩ := hz
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [QueryCache.cacheQuery_of_ne _ _ hxy]; exact hx
      · rw [hcy] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hx
    · rw [hpy] at hz
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hx

omit [Field F] [AddCommGroup G] [Module F G] in
theorem valRO_preserves_hit (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F) :
    QueryImpl.PreservesInv (valRO prog) (hitC prog pv) := by
  intro t c ⟨x, hx, hcx⟩ z hz
  exact ⟨x, hx, valRO_hit_mono prog t c z hz x hcx⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **A run with programmed batches is dominated by the run on the overlaid cache** until a cached
point carries a programmed or extra value. -/
theorem valRO_dominated (prog : List ((Fin π → KT G) × F)) (pv : D5 n π F G M → Option F)
    {α : Type} (p : OracleComp (RS5 n π F G M) α) (c : C5 n π F G M) (Q : α × C5 n π F G M → Prop) :
    Pr{let z ← (simulateQ (valRO prog) p).run c}[Q (z.1, ovl prog pv z.2) ∧ ¬ hitC prog pv z.2] ≤
      Pr{let z ← (simulateQ (H5 n π F G M).romImpl p).run (ovl prog pv c)}[Q z] := by
  have hd : QueryImpl.DominatedUntilBad (valRO prog) (H5 n π F G M).romImpl (ovl prog pv)
      (fun _ => True) (hitC prog pv) :=
    fun t c _ hc Q => valRO_step prog pv t c hc Q
  exact hd.prEvent_simulateQ_run_map_and_not_bad_le (fun _ _ _ _ _ => trivial)
    (valRO_preserves_hit prog pv) p c trivial Q

end Frost.Fig5
