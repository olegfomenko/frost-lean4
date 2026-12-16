import Frost.ROM.Hazard2
import Frost.ROM.SeedFacts
import Frost.ROM.Fill
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # Cache sizes and fresh-answer collisions (R6 statistics)

  * `csize c`: the number of cached points.
  * `prEvent_uniform_mem_le`: a uniform answer lands in a set with probability at most its size
    over `|R|`.
  * `CollP P c`: two distinct cached points satisfying `P` share an answer;
    `romImpl_collP_le`: a lazy random-oracle run of `k` hash queries from a collision-free cache
    creates such a collision with probability at most `k (|c| + k) / |R|`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]

/-- The number of cached points. -/
noncomputable def csize (c : (D →ₒ R).QueryCache) : ℕ∞ := {x | (c x).isSome}.encard

omit [SampleableType R] [DecidableEq R] in
/-- Caching one answer adds at most one cached point. -/
theorem csize_cacheQuery_le (c : (D →ₒ R).QueryCache) (x : D) (v : R) :
    csize (c.cacheQuery x v) ≤ csize c + 1 := by
  unfold csize
  refine (Set.encard_le_encard (t := insert x {y | (c y).isSome}) fun y hy => ?_).trans
    (Set.encard_insert_le _ _)
  by_cases hyx : y = x
  · exact Or.inl hyx
  · right; simpa [QueryCache.cacheQuery_of_ne _ _ hyx] using hy

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
theorem csize_mono {c c' : (D →ₒ R).QueryCache}
    (hsub : ∀ x, (c' x).isSome → (c x).isSome) : csize c' ≤ csize c := by
  unfold csize
  exact Set.encard_le_encard fun x hx => hsub x hx

omit [DecidableEq R] in
/-- **A uniform answer lands in a set with probability at most its size over `|R|`.** -/
theorem prEvent_uniform_mem_le [Fintype R] (S : Set R) :
    Pr{let v ← ($ᵗ R : ProbComp R)}[v ∈ S] ≤ (S.encard : ℝ≥0∞) / Fintype.card R := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  have : (Finset.univ.filter (· ∈ S)) = S.toFinset := by ext; simp
  rw [this, Set.encard_eq_coe_toFinset_card]
  simp

/-- Two distinct cached points satisfying `P` share an answer. -/
def CollP (P : D → Prop) (c : (D →ₒ R).QueryCache) : Prop :=
  ∃ x y, x ≠ y ∧ P x ∧ P y ∧ ∃ v, c x = some v ∧ c y = some v

/-- The answers cached at points satisfying `P`. -/
def valsP (P : D → Prop) (c : (D →ₒ R).QueryCache) : Set R := {v | ∃ x, P x ∧ c x = some v}

omit [DecidableEq D] [DecidableEq R] in
/-- The answers cached at `P`-points are at most as many as the cached points. This bounds the
set a fresh answer has to hit to create a `CollP` collision. -/
theorem valsP_encard_le (P : D → Prop) (c : (D →ₒ R).QueryCache) :
    (valsP P c).encard ≤ csize c := by
  unfold valsP csize
  have : {v | ∃ x, P x ∧ c x = some v} ⊆
      (fun x => (c x).getD (Classical.arbitrary R)) '' {x | (c x).isSome} := by
    intro v ⟨x, _, hx⟩
    exact ⟨x, by simp [hx], by simp [hx]⟩
  · exact (Set.encard_le_encard this).trans (Set.encard_image_le _ _)

omit [SampleableType R] [DecidableEq R] in
theorem collP_cacheQuery {P : D → Prop} {c : (D →ₒ R).QueryCache} {x : D} (hx : c x = none)
    (hc : ¬CollP P c) {v : R} (h : CollP P (c.cacheQuery x v)) : v ∈ valsP P c := by
  obtain ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩ := h
  by_cases hyx : y = x
  · subst hyx
    rw [QueryCache.cacheQuery_self] at hyw
    cases hyw
    have hzx : z ≠ y := fun e => hyz e.symm
    rw [QueryCache.cacheQuery_of_ne _ _ hzx] at hzw
    exact ⟨z, hz, hzw⟩
  · by_cases hzx : z = x
    · subst hzx
      rw [QueryCache.cacheQuery_self] at hzw
      cases hzw
      rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw
      exact ⟨y, hy, hyw⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw
      rw [QueryCache.cacheQuery_of_ne _ _ hzx] at hzw
      exact absurd ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩ hc

/-- The collision weight `m / |R|`. -/
noncomputable def collW [Fintype R] (m : ℕ∞) : ℝ≥0∞ := (m : ℝ≥0∞) / Fintype.card R

omit [SampleableType R] [DecidableEq R] in
/-- The collision weight `collW` is monotone in the number of cached points. -/
theorem collW_mono [Fintype R] : Monotone (collW (R := R)) := fun a b hab =>
  ENNReal.div_le_div_right (by exact_mod_cast hab) _

omit [DecidableEq R] in
/-- One lazy random-oracle step: the cache grows by at most one point, and a new collision
needs a fresh answer among the answers at `P`-points. -/
theorem romImpl_step [Fintype R] (P : D → Prop) (t : (unifSpec + (D →ₒ R)).Domain)
    (c : (D →ₒ R).QueryCache) (hc : ¬CollP P c) :
    (∀ z ∈ support (((D →ₒ R).romImpl t).run c), csize z.2 ≤ csize c + 1) ∧
      Pr{let z ← ((D →ₒ R).romImpl t).run c}[CollP P z.2] ≤ collW (R := R) (csize c) := by
  classical
  rcases t with n | x
  · have e : ((D →ₒ R).romImpl (.inl n)).run c =
        (fun u => (u, c)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      have :=
          unifFwdImpl.simulateQ_run (hashSpec := D →ₒ R) (liftM (unifSpec.query n) : ProbComp _) c
      simpa using this
    rw [e]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact le_self_add
    · rw [prEvent_map]
      simp only [hc]
      simp
  · change (∀ z ∈ support (((D →ₒ R).randomOracle x).run c), _) ∧
      Pr{let z ← ((D →ₒ R).randomOracle x).run c}[CollP P z.2] ≤ _
    cases hx : c x with
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hx]
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact le_self_add
      · simp [hc]
    | none =>
      rw [QueryImpl.withCaching_run_none _ hx]
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨v, -, rfl⟩ := hz
        exact csize_cacheQuery_le _ _ _
      · rw [prEvent_map]
        simp only [uniformSampleImpl]
        refine (prEvent_mono_of_support _ _ _ fun v _ hv => collP_cacheQuery hx hc hv).trans ?_
        exact (prEvent_uniform_mem_le _).trans
          (ENNReal.div_le_div_right (by exact_mod_cast valsP_encard_le P c) _)

omit [DecidableEq R] in
theorem romImpl_unif_supp (n : ℕ) (c : (D →ₒ R).QueryCache) :
    ∀ z ∈ support (((D →ₒ R).romImpl (.inl n)).run c), z.2 = c := by
  intro z hz
  have e : ((D →ₒ R).romImpl (.inl n)).run c =
      (fun u => (u, c)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
    have := unifFwdImpl.simulateQ_run (hashSpec := D →ₒ R) (liftM (unifSpec.query n) : ProbComp _) c
    simpa using this
  rw [e] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨u, -, rfl⟩ := hz
  rfl

omit [DecidableEq R] in
/-- **Collisions in a lazy random-oracle run** of a program with at most `n` hash queries. -/
theorem romImpl_collP_le [Fintype R] (P : D → Prop) {α : Type}
    (p : OracleComp (unifSpec + (D →ₒ R)) α) (n : ℕ) (hn : p.IsQueryBoundP (fun t => t.isRight) n)
    (c : (D →ₒ R).QueryCache) (hc : ¬CollP P c) :
    Pr{let z ← (simulateQ ((D →ₒ R).romImpl) p).run c}[CollP P z.2] ≤
      n * collW (R := R) (csize c + n * 1) := by
  classical
  exact prEvent_bad_run_le' _ (fun _ => True) (fun t => t.isRight) (fun _ => True) csize (CollP P) 1
      (collW (R := R)) collW_mono (fun _ _ _ _ _ _ _ => trivial)
      (fun t _ ht s _ hb z hz => by
        rcases t with i | x
        · rw [romImpl_unif_supp i s z hz]; exact ⟨hb, le_rfl⟩
        · simp at ht)
      (fun t _ _ s _ hb => (romImpl_step P t s hb).1)
          (fun t _ _ s _ hb => (romImpl_step P t s hb).2)
      p n hn (by simp) c trivial hc

omit [DecidableEq R] in
/-- **Cache growth of a lazy random-oracle run.** -/
theorem romImpl_csize_le {α : Type} (p : OracleComp (unifSpec + (D →ₒ R)) α) (n : ℕ)
    (hn : p.IsQueryBoundP (fun t => t.isRight) n) (c : (D →ₒ R).QueryCache) :
    ∀ z ∈ support ((simulateQ ((D →ₒ R).romImpl) p).run c), csize z.2 ≤ csize c + n * 1 := by
  classical
  exact size_run_le _ (fun t => t.isRight) csize 1
      (fun t ht s z hz => by
        rcases t with i | x
        · rw [romImpl_unif_supp i s z hz]
        · simp at ht)
      (fun t _ s z hz => by
        rcases t with i | x
        · rw [romImpl_unif_supp i s z hz]; exact le_self_add
        · change z ∈ support (((D →ₒ R).randomOracle x).run s) at hz
          cases hx : s x with
          | some v =>
            rw [QueryImpl.withCaching_run_some _ hx] at hz
            simp only [support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact le_self_add
          | none =>
            rw [QueryImpl.withCaching_run_none _ hx] at hz
            simp only [support_map, Set.mem_image] at hz
            obtain ⟨v, -, rfl⟩ := hz
            exact csize_cacheQuery_le _ _ _)
      p n hn c

/-! ## The lazy programmable oracle -/

theorem lazyP_inl_step [Fintype R] (P : D → Prop) (x : D) (c : (D →ₒ R).QueryCache)
    (hc : ¬CollP P c) :
    (∀ z ∈ support ((lazyP (D := D) (R := R) (.inl x)).run c), csize z.2 ≤ csize c + 1) ∧
      Pr{let z ← (lazyP (D := D) (R := R) (.inl x)).run c}[CollP P z.2] ≤
        collW (R := R) (csize c) := by
  have := romImpl_step P (.inr x) c hc
  simpa [lazyP, QueryImpl.add_apply_inl] using this

/-- **Collisions in a lazy run of a program that does not program.** -/
theorem lazyP_collP_le [Fintype R] (P : D → Prop) {α : Type} (oa : OracleComp (PSpec D R) α)
    (hoa : NoProg oa) (n : ℕ) (hn : oa.IsQueryBoundP (fun t => t.isLeft) n)
    (c : (D →ₒ R).QueryCache) (hc : ¬CollP P c) :
    Pr{let z ← (simulateQ (lazyP (D := D) (R := R)) oa).run c}[CollP P z.2] ≤
      n * collW (R := R) (csize c + n * 1) := by
  refine prEvent_bad_run_le' _ (fun t => t.isLeft) (fun t => t.isLeft) (fun _ => True) csize
    (CollP P) 1 (collW (R := R)) collW_mono (fun _ _ _ _ _ _ _ => trivial)
    (fun t ht hc' => absurd ht hc')
    (fun t ht _ s _ hb => by
      rcases t with x | pr
      · exact (lazyP_inl_step P x s hb).1
      · simp at ht)
    (fun t ht _ s _ hb => by
      rcases t with x | pr
      · exact (lazyP_inl_step P x s hb).2
      · simp at ht) oa n hn ?_ c trivial hc
  exact isQueryBoundP_mono_pred (fun t ht => by rcases t with _ | _ <;> simp_all) hoa

/-- **Cache growth of a lazy run** of a program that does not program and makes at most `n` hash
queries: the cache gains at most `n` points. -/
theorem lazyP_csize_le {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (n : ℕ), NoProg oa → oa.IsQueryBoundP (fun t => t.isLeft) n → ∀ c,
      ∀ z ∈ support ((simulateQ (lazyP (D := D) (R := R)) oa).run c), csize z.2 ≤ csize c + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ c z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_self_add
  | query_bind t k ih =>
    intro n hp hn c z hz
    unfold NoProg at hp
    rw [isQueryBoundP_query_bind_iff] at hn hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    rcases t with x | pr
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hn
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hp
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn.1
      simp only [Nat.zero_add, Nat.add_sub_cancel] at hn
      have h1 : csize q.2 ≤ csize c + 1 := by
        simp only [lazyP, QueryImpl.add_apply_inl] at hq
        change q ∈ support (((D →ₒ R).randomOracle x).run c) at hq
        cases hx : c x with
        | some v =>
          rw [QueryImpl.withCaching_run_some _ hx] at hq
          simp only [support_pure, Set.mem_singleton_iff] at hq
          subst hq; exact le_self_add
        | none =>
          rw [QueryImpl.withCaching_run_none _ hx] at hq
          simp only [support_map, Set.mem_image] at hq
          obtain ⟨v, -, rfl⟩ := hq
          exact csize_cacheQuery_le _ _ _
      calc csize z.2 ≤ csize q.2 + m := ih q.1 m (hp.2 q.1) (hn.2 q.1) q.2 z hz
        _ ≤ csize c + 1 + m := add_le_add h1 le_rfl
        _ = csize c + ↑(0 + m + 1) := by push_cast; ring
    · simp at hp

/-- Lazy runs only add cached points. -/
theorem lazyP_cache_mono {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ c, ∀ z ∈ support ((simulateQ (lazyP (D := D) (R := R)) oa).run c), c ≤ z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_rfl
  | query_bind t k ih =>
    intro c z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    refine le_trans ?_ (ih q.1 q.2 z hz)
    rcases t with x | pr
    · simp only [lazyP, QueryImpl.add_apply_inl] at hq
      exact QueryImpl.withCaching_cache_le _ x c q hq
    · simp only [lazyP, QueryImpl.add_apply_inr, progLazy, StateT.run, support_pure,
        Set.mem_singleton_iff] at hq
      subst hq; exact progC_mono _ _

/-- A fresh answer at a `Px`-point (not cached in `c₀`) lands in `T`. -/
def HitT (Px : D → Prop) (T : Set R) (c₀ c : (D →ₒ R).QueryCache) : Prop :=
  ∃ x, Px x ∧ c₀ x = none ∧ ∃ v, c x = some v ∧ v ∈ T

/-- **Fresh answers hitting a set**, in a lazy run of a program that does not program. -/
theorem lazyP_hit_le [Fintype R] (Px : D → Prop) (T : Set R) {α : Type}
    (oa : OracleComp (PSpec D R) α) (hoa : NoProg oa) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => t.isLeft) n) (c₀ : (D →ₒ R).QueryCache) :
    Pr{let z ← (simulateQ (lazyP (D := D) (R := R)) oa).run c₀}[HitT Px T c₀ z.2] ≤
      n * ((T.encard : ℝ≥0∞) / Fintype.card R) := by
  have key := prEvent_bad_run_le' (lazyP (D := D) (R := R)) (fun t => t.isLeft)
    (fun t => t.isLeft) (fun c => c₀ ≤ c) (fun _ => 0) (HitT Px T c₀) 0
    (fun _ => (T.encard : ℝ≥0∞) / Fintype.card R) (fun _ _ _ => le_rfl)
    (fun t ht s hs _ z hz => by
      rcases t with x | pr
      · simp only [lazyP, QueryImpl.add_apply_inl] at hz
        exact hs.trans (QueryImpl.withCaching_cache_le _ x s z hz)
      · simp at ht)
    (fun t ht hc => absurd ht hc)
    (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun t ht _ s hs hb => by
      rcases t with x | pr
      · simp only [lazyP, QueryImpl.add_apply_inl]
        change Pr{let z ← ((D →ₒ R).randomOracle x).run s}[HitT Px T c₀ z.2] ≤ _
        cases hx : s x with
        | some v =>
          rw [QueryImpl.withCaching_run_some _ hx]
          simp [hb]
        | none =>
          rw [QueryImpl.withCaching_run_none _ hx, prEvent_map]
          simp only [uniformSampleImpl]
          refine (prEvent_mono_of_support _ _ _ fun v _ hv => ?_).trans (prEvent_uniform_mem_le T)
          obtain ⟨y, hy, hy0, w, hyw, hw⟩ := hv
          by_cases hyx : y = x
          · subst hyx
            rw [QueryCache.cacheQuery_self] at hyw
            cases hyw; exact hw
          · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw
            exact absurd ⟨y, hy, hy0, w, hyw, hw⟩ hb
      · simp at ht) oa n hn
    (isQueryBoundP_mono_pred (fun t ht => by rcases t with _ | _ <;> simp_all) hoa) c₀ le_rfl
    (fun ⟨x, _, hx0, v, hxv, _⟩ => by rw [hx0] at hxv; cases hxv)
  simpa using key

omit [DecidableEq R] [SampleableType R] in
/-- Programming a fresh point creates a collision only with its value among the `P`-answers. -/
theorem collP_progC {P : D → Prop} {c : (D →ₒ R).QueryCache} (hc : ¬CollP P c) (x : D) (v : R)
    (h : CollP P (progC c (x, v))) : c x = none ∧ P x ∧ v ∈ valsP P c := by
  classical
  cases hx : c x with
  | some w => rw [progC_of_some (p := (x, v)) hx] at h; exact absurd h hc
  | none =>
    rw [progC_of_none (p := (x, v)) hx] at h
    refine ⟨rfl, ?_, collP_cacheQuery hx hc h⟩
    obtain ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩ := h
    by_cases hyx : y = x
    · exact hyx ▸ hy
    · by_cases hzx : z = x
      · exact hzx ▸ hz
      · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw
        rw [QueryCache.cacheQuery_of_ne _ _ hzx] at hzw
        exact absurd ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩ hc

end Frost.ROM
