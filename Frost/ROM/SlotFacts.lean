import Frost.ROM.SimP

/-!
  # Which steps change the usable tuples (R4)

  Every step of the signing simulator except the preprocessing verification (`prep3`) leaves the
  list of usable tuples unchanged (`simImpl_slots`); so do the KeyGen block and a batch block
  before KeyGen has finished (`kgSeg_slots`, `prepSeg_slots_notReady`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-- A query that is not the preprocessing verification. -/
def NotPrep3 : (Spec d π F G Ctx M).Domain → Prop
  | .inr (.prep3 _) => False
  | _ => True

instance : DecidablePred (NotPrep3 (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by rcases t with _ | q <;> [exact isTrue trivial; (cases q <;> simp only [NotPrep3] <;>
    infer_instance)]

omit [DecidableEq Ctx] in
theorem progWith_sim_slots (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m)
    (hq3 : ∀ LJ, q ≠ .prep3 LJ) (hs : HState d π F G M) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q hs),
      w.2.slots = hs.slots := by
  classical
  intro w hw
  cases q with
  | prep1 =>
    by_cases hr : hs.ready
    · simp only [progWith, hr, ite_true, simPrep1Prog, mem_support_bind_iff] at hw
      obtain ⟨_, _, _, _, _, _, _, _, hw⟩ := hw
      simp at hw; simp [hw]
    · simp [progWith, hr] at hw; simp [hw]
  | sign2 sid ρ =>
    by_cases hr : hs.ready
    · simp only [progWith, hr, ite_true, simSign2Prog] at hw
      cases hss : sessionSlot hs sid with
      | none => simp [hss] at hw; simp [hw]
      | some x =>
        obtain ⟨ss, sl⟩ := x
        simp only [hss] at hw
        split_ifs at hw
        · simp only [mem_support_bind_iff] at hw
          obtain ⟨_, _, hw⟩ := hw
          simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw]
    · simp [progWith, hr] at hw; simp [hw]
  | prep3 LJ => exact absurd rfl (hq3 LJ)
  | sign1 m => exact absurd rfl (hq m)
  | kg1 => exact realProg_slots S h .kg1 (by simp) (by simp) (by simp) hs w hw
  | kg2 bc => exact realProg_slots S h (.kg2 bc) (by simp) (by simp) (by simp) hs w hw
  | kg3 sh => exact realProg_slots S h (.kg3 sh) (by simp) (by simp) (by simp) hs w hw
  | prep2 Ks => exact realProg_slots S h (.prep2 Ks) (by simp) (by simp) (by simp) hs w hw
  | final m R z => exact realProg_slots S h (.final m R z) (by simp) (by simp) (by simp) hs w hw

/-- **The simulator's steps keep the usable tuples**, except the verification. -/
theorem simImpl_slots (t : (Spec d π F G Ctx M).Domain) (ht : NotPrep3 t)
    (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((simImpl S h hg t).run x), z.2.1.2.slots = x.1.2.slots := by
  intro z hz
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl, progStep_ro] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; rfl
  · by_cases h1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := h1
      rw [simImpl, hybridImpl_run_sign1, progSign1, sign1With_run] at hz
      split_ifs at hz
      · cases hsl : x.1.2.slots[x.1.2.next]? with
        | none =>
          simp only [add_apply_inr, hsl, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          rfl
        | some sl =>
          simp only [hsl, mem_support_bind_iff] at hz
          obtain ⟨w, _, hz⟩ := hz
          split_ifs at hz <;>
              simp only [add_apply_inr, bind_pure_comp, map_pure, MonadAttach.support_pure,
              Set.mem_singleton_iff] at hz <;> rw [hz]
      · simp only [add_apply_inr, MonadAttach.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl
    · push Not at h1
      rw [simImpl, hybridImpl_run_inr _ _ q h1] at hz
      obtain ⟨-, -, hw⟩ := progStep_support _ x hz
      refine progWith_sim_slots S h q h1 (fun LJ e => ?_) x.1.2 _ hw
      subst e; exact ht

/-- **Run invariants from good queries.** If every good query preserves `inv`, a computation
that issues only good queries preserves it. -/
theorem simulateQ_run_inv_of_good {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (good : ι → Prop) [DecidablePred good]
    (inv : σ → Prop) (hstep : ∀ t, good t → ∀ x, inv x → ∀ z ∈ support ((impl t).run x), inv z.2)
    (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP (fun t => ¬good t) 0) :
    ∀ x, inv x → ∀ z ∈ support ((simulateQ impl oa).run x), inv z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro x hx z hz
    simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hz
    subst hz
    exact hx
  | query_bind t k ih =>
    intro x hx z hz
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : good t := by
      rcases hoa.1 with h | h
      · simpa using h
      · omega
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hk : (k w.1).IsQueryBoundP (fun t => ¬good t) 0 := by
      have := hoa.2 w.1; simpa [ht] using this
    exact ih w.1 hk w.2 (hstep t ht x hx w hw) z hz

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- A forger stage lifted into the composed run makes only hash queries, so it makes no query
satisfying a predicate `p` that no hash query satisfies. -/
theorem isQueryBoundP_liftH {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (p : (Spec d π F G Ctx M).Domain → Prop) [DecidablePred p] (hp : ∀ x, ¬p (.inl x)) :
    (liftH oa).IsQueryBoundP p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftH]
  | query_bind x k ih =>
    simp only [liftH, liftComp_bind] at ih ⊢
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun u _ => ih u).mono (by omega)
    rw [liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]
    simp [hp]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- A game query `q` makes no query satisfying `p` when `p` does not hold of `q`. -/
theorem isQueryBoundP_gq (q : GQuery d π F G M) (p : (Spec d π F G Ctx M).Domain → Prop)
    [DecidablePred p] (hp : ¬p (.inr q)) : (gq (Ctx := Ctx) q).IsQueryBoundP p 0 := by
  simp [gq, hp]

/-- The KeyGen block keeps the usable tuples. -/
theorem kgSeg_slots (A : Forger d π F G Ctx M) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((simulateQ (simImpl S h hg) A.kgSeg).run x), z.2.1.2.slots = x.1.2.slots := by
  intro z hz
  refine simulateQ_run_inv_of_good (simImpl S h hg) NotPrep3 (fun y => y.1.2.slots = x.1.2.slots)
    (fun t ht y hy w hw => (simImpl_slots S h hg t ht y w hw).trans hy) A.kgSeg ?_ x rfl z hz
  unfold Forger.kgSeg
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [NotPrep3]))
    fun hb _ => (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftH _ _ (by simp [NotPrep3])) fun p _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [NotPrep3]))
          fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono (by omega)

/-- A batch block before KeyGen has finished changes nothing in the honest state's tuples. -/
theorem prepSeg_slots_notReady (A : Forger d π F G Ctx M) (σ : A.St) (x : XState d π F G Ctx M)
    (hr : x.1.2.ready = false) :
    ∀ z ∈ support ((simulateQ (simImpl S h hg) (A.prepSeg σ)).run x),
      z.2.1.2.slots = x.1.2.slots := by
  intro z hz
  let good : (Spec d π F G Ctx M).Domain → Prop := fun t => match t with
    | .inl _ => True
    | .inr .prep1 => True
    | .inr (.prep2 _) => True
    | .inr (.prep3 _) => True
    | _ => False
  have : DecidablePred good := fun t => by
    rcases t with _ | q
    · exact isTrue trivial
    · cases q <;> simp only [good] <;> infer_instance
  have key := simulateQ_run_inv_of_good (simImpl S h hg) good
    (fun y => y.1.2.slots = x.1.2.slots ∧ y.1.2.ready = false) ?_ (A.prepSeg σ) ?_ x ⟨rfl, hr⟩ z hz
  · exact key.1
  · intro t ht y hy w hw
    rcases t with v | q
    · rw [simImpl, hybridImpl_run_inl, progStep_ro] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨_, _, rfl⟩ := hw; exact hy
    · rw [simImpl, hybridImpl_run_inr _ _ q (by cases q <;> simp_all [good])] at hw
      obtain ⟨-, -, hw'⟩ := progStep_support _ y hw
      cases q <;> simp only [good] at ht <;>
        simp only [progWith, hy.2, Bool.false_eq_true, ↓reduceIte, MonadAttach.support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq, realProg] at hw' <;> rw [hw'.2] <;> exact hy
  · unfold Forger.prepSeg
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [good])) fun _ _ =>
      (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [good])) fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [good])) fun _ _ =>
          (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [good]))
            fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
              (isQueryBoundP_gq _ _ (by simp [good])) fun _ _ =>
                isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
                  (by omega)).mono (by omega)).mono (by omega)

end Frost.ROM.Interactive
