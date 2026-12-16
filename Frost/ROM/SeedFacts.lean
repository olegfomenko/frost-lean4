import Frost.ROM.SeedRO

/-!
  # Facts about seeded runs (R4)

  Provenance of the final cache of a seeded run without programming queries
  (`seedRO_cache_noProg`): every answer is from the initial cache or at a newly logged point; and
  the log grows by at most the number of random-oracle queries (`seedRO_log_length_le`).
-/

open OracleComp OracleSpec

namespace Frost.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]

/-- The random-oracle queries among the queries of a seeded computation. -/
def roQuery : (PSpec D R).Domain → Prop := fun t => t.isLeft

instance : DecidablePred (roQuery (D := D) (R := R)) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- A computation makes no programming query. -/
def NoProg {α : Type} (oa : OracleComp (PSpec D R) α) : Prop :=
  oa.IsQueryBoundP (fun t => t.isRight) 0

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- `NoProg` is closed under bind: if `oa` and every continuation `ob a` make no programming
query, neither does `oa >>= ob`. -/
theorem NoProg.bind {α β : Type} {oa : OracleComp (PSpec D R) α}
    {ob : α → OracleComp (PSpec D R) β} (h₁ : NoProg oa) (h₂ : ∀ a, NoProg (ob a)) :
    NoProg (oa >>= ob) :=
  (isQueryBoundP_bind h₁ fun a _ => h₂ a).mono (by omega)

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- `pure a` makes no programming query. -/
theorem NoProg.pure {α : Type} (a : α) : NoProg (pure a : OracleComp (PSpec D R) α) :=
  isQueryBoundP_pure _ _ _

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- A random-oracle computation lifted to `PSpec` makes no programming query. -/
theorem noProg_liftComp {α : Type} (oa : OracleComp (D →ₒ R) α) :
    NoProg (liftComp oa (PSpec D R)) := by
  unfold NoProg
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind x k ih =>
    rw [liftComp_bind]
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun u _ => ih u).mono (by omega)
    rw [liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]
    simp

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- A single random-oracle query makes no programming query. -/
theorem noProg_query (x : D) :
    NoProg (liftM ((PSpec D R).query (.inl x)) : OracleComp (PSpec D R) R) := by
  unfold NoProg; simp

/-- **Provenance without programming.** Every answer in the final cache of a seeded run without
programming queries is an answer of the initial cache or sits at a newly logged point. -/
theorem seedRO_cache_noProg {α : Type} (oa : OracleComp (PSpec D R) α) (hoa : NoProg oa) :
    ∀ (st : SeedState D R), ∀ z ∈ support ((simulateQ seedRO oa).run st),
      ∀ x v, z.2.1 x = some v → st.1 x = some v ∨
        ∃ i, st.2.2.length ≤ i ∧ ∃ hi : i < z.2.2.2.length, z.2.2.2[i] = x := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st z hz x v hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Or.inl hx
  | query_bind t k ih =>
    intro st z hz x v hx
    unfold NoProg at hoa
    rw [isQueryBoundP_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rcases t with y | p
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hoa
      have hlog := seedRO_log_prefix (k w.1) w.2 z hz
      rcases ih w.1 (hoa.2 w.1) w.2 z hz x v hx with h1 | ⟨i, hi, hi', he⟩
      · -- the answer was in the cache after the step
        cases hcy : st.1 y with
        | some u =>
          rw [seedRO_run_some hcy] at hw
          simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact Or.inl h1
        | none =>
          have hstep : w.2.1 = st.1.cacheQuery y w.1 ∧ w.2.2.2 = st.2.2 ++ [y] := by
            cases hu : st.2.1 with
            | nil =>
              rw [seedRO_run_nil hcy hu] at hw
              simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map,
                  support_uniformSample, Set.image_univ, Set.mem_range] at hw
              obtain ⟨u, _, rfl⟩ := hw; exact ⟨rfl, rfl⟩
            | cons u r =>
              rw [seedRO_run_cons hcy u r hu] at hw
              simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
              subst hw
              exact ⟨rfl, rfl⟩
          by_cases hxy : x = y
          · subst hxy
            right
            refine ⟨st.2.2.length, le_rfl, ?_, ?_⟩
            · have := hlog.length_le; rw [hstep.2] at this; simp at this; omega
            · obtain ⟨t, ht⟩ := hlog
              rw [hstep.2] at ht
              simp [← ht]
          · left
            rw [hstep.1, QueryCache.cacheQuery_of_ne _ _ hxy] at h1
            exact h1
      · right
        refine ⟨i, le_trans ?_ hi, hi', he⟩
        cases hcy : st.1 y with
        | some u =>
          rw [seedRO_run_some hcy] at hw
          simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact le_rfl
        | none =>
          cases hu : st.2.1 with
          | nil =>
            rw [seedRO_run_nil hcy hu] at hw
            simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map,
                support_uniformSample, Set.image_univ, Set.mem_range] at hw
            obtain ⟨u, _, rfl⟩ := hw; simp
          | cons u r =>
            rw [seedRO_run_cons hcy u r hu] at hw
            simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
            subst hw
            simp
    · simp at hoa

/-- The log grows by at most the number of random-oracle queries. -/
theorem seedRO_log_length_le {α : Type} (oa : OracleComp (PSpec D R) α) {q : ℕ}
    (hq : oa.IsQueryBoundP roQuery q) :
    ∀ (st : SeedState D R), ∀ z ∈ support ((simulateQ seedRO oa).run st),
      z.2.2.2.length ≤ st.2.2.length + q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure a =>
    intro st z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    intro st z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rcases t with y | p
    · simp only [roQuery, Sum.isLeft_inl, ite_true] at hq
      have h1 := ih w.1 (hq.2 w.1) w.2 z hz
      have h2 : w.2.2.2.length ≤ st.2.2.length + 1 := by
        cases hcy : st.1 y with
        | some u =>
          rw [seedRO_run_some hcy] at hw
          simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
          subst hw
          simp
        | none =>
          cases hu : st.2.1 with
          | nil =>
            rw [seedRO_run_nil hcy hu] at hw
            simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map,
                support_uniformSample, Set.image_univ, Set.mem_range] at hw
            obtain ⟨u, _, rfl⟩ := hw; simp
          | cons u r =>
            rw [seedRO_run_cons hcy u r hu] at hw
            simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
            subst hw
            simp
      have := hq.1.resolve_left (by simp)
      omega
    · simp only [roQuery, Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hq
      rw [seedRO_run_prog] at hw
      simp only [add_apply_inr, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      have := ih _ (hq.2 _) _ z hz
      simpa using this

end Frost.ROM
