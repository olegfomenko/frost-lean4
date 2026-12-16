import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.SimSemantics.StateT.Measure
import Frost.ROM.RetryFork

/-!
  # A random oracle answered from a seed list (R4)

  To rewind a stage at the query whose answer a proof uses, the reduction runs the stage against
  a lazily sampled random oracle whose **fresh** answers are taken, in order, from a pre-sampled
  list (the *seed*), falling back to fresh samples when the list is exhausted. Points are recorded
  in the order they were first answered, so the reduction knows which seed position answered
  which point. A rerun from position `s` keeps the first `s` seed entries and samples the rest
  afresh.

  Checked claims:

  * `seedRO_append_evalDist`: running against a seed `ℓ ++ u` with `u` uniform has, after
    dropping the unused seed, the distribution of running against `ℓ` alone.
  * `seedRO_nil_evalDist`: running against the empty seed is the lazy random oracle.
-/

open OracleComp OracleSpec

namespace Frost.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]

/-! ## The seeded oracle and the lazy oracle with programming -/

/-- The seeded oracle's state: the cache, the remaining seed, and the fresh points answered so far,
in order. -/
abbrev SeedState (D R : Type) := (D →ₒ R).QueryCache × List R × List D

/-- The oracles of a seeded computation: the random oracle, and *programming* queries
`prog (x, v)`, which set the answer at `x` to `v` if `x` is not cached yet (and do nothing
otherwise); the answer says whether `x` now holds `v`. -/
abbrev PSpec (D R : Type) := (D →ₒ R) + (D × R →ₒ Bool)

/-- A programming step on a cache: fill `p.1` with `p.2` if it is uncached. -/
def progC (c : (D →ₒ R).QueryCache) (p : D × R) : (D →ₒ R).QueryCache :=
  if (c p.1).isSome then c else c.cacheQuery p.1 p.2

/-- The answer of a programming query: the point now holds the value. -/
def progOk (c : (D →ₒ R).QueryCache) (p : D × R) : Bool :=
  match c p.1 with
  | none => true
  | some w => decide (w = p.2)

/-- The random oracle answered from a seed: cached points keep their answers; a fresh point takes
the head of the seed (or a fresh sample when the seed is exhausted) and is logged. -/
def seedRO₀ : QueryImpl (D →ₒ R) (StateT (SeedState D R) ProbComp) := fun x st =>
  match st.1 x with
  | some v => pure (v, st)
  | none =>
    match st.2.1 with
    | v :: rest => pure (v, (st.1.cacheQuery x v, rest, st.2.2 ++ [x]))
    | [] => do
      let v ← ($ᵗ R : ProbComp R)
      pure (v, (st.1.cacheQuery x v, [], st.2.2 ++ [x]))

/-- Programming on the seeded state (the seed and the log are untouched). -/
def seedProg : QueryImpl (D × R →ₒ Bool) (StateT (SeedState D R) ProbComp) :=
  fun p st => pure (progOk st.1 p, (progC st.1 p, st.2))

/-- The seeded oracle with programming. -/
def seedRO : QueryImpl (PSpec D R) (StateT (SeedState D R) ProbComp) :=
  seedRO₀ (D := D) (R := R) + seedProg (D := D) (R := R)

/-- Programming on a cache. -/
def progLazy : QueryImpl (D × R →ₒ Bool) (StateT (D →ₒ R).QueryCache ProbComp) :=
  fun p c => pure (progOk c p, progC c p)

/-- The lazy random oracle with programming, on a cache. -/
def lazyP : QueryImpl (PSpec D R) (StateT (D →ₒ R).QueryCache ProbComp) :=
  OracleSpec.randomOracle (spec := D →ₒ R) + progLazy (D := D) (R := R)

/-- `n` uniform samples. -/
def unifList (R : Type) [SampleableType R] : ℕ → ProbComp (List R)
  | 0 => pure []
  | n + 1 => do
    let v ← ($ᵗ R : ProbComp R)
    let vs ← unifList R n
    pure (v :: vs)


/-- The observable part of a seeded run: output, cache and log, without the unused seed. -/
def seedObs {α : Type} (z : α × SeedState D R) : α × (D →ₒ R).QueryCache × List D :=
  (z.1, z.2.1, z.2.2.2)

/-! ## One step of the seeded oracle -/

/-- A seeded hash query at a cached point returns the cached answer and changes nothing. -/
theorem seedRO_run_some {x : D} {st : SeedState D R} {v : R} (h : st.1 x = some v) :
    (seedRO (.inl x)).run st = pure (v, st) := by
  simp [seedRO, seedRO₀, StateT.run, h]

/-- A programming query on the seeded state returns `progOk` and programs the cache (`progC`);
the seed and the log are untouched. -/
theorem seedRO_run_prog (p : D × R) (st : SeedState D R) :
    (seedRO (.inr p)).run st = pure (progOk st.1 p, (progC st.1 p, st.2)) := by
  simp [seedRO, seedProg, StateT.run]

omit [SampleableType R] [DecidableEq R] in
/-- Programming only adds to the cache. -/
theorem progC_mono (c : (D →ₒ R).QueryCache) (p : D × R) : c ≤ progC c p := by
  unfold progC
  split_ifs with h
  · exact le_rfl
  · exact QueryCache.le_cacheQuery _ (by simpa using h)

/-- A seeded hash query at an uncached point, with a non-empty seed: the answer is the head of
the seed, which is cached and removed from the seed, and the point is logged. -/
theorem seedRO_run_cons {x : D} {st : SeedState D R} (h : st.1 x = none) (v : R) (rest : List R)
    (hs : st.2.1 = v :: rest) :
    (seedRO (.inl x)).run st = pure (v, (st.1.cacheQuery x v, rest, st.2.2 ++ [x])) := by
  simp [seedRO, seedRO₀, StateT.run, h, hs]

/-- A seeded hash query at an uncached point, with an empty seed: the answer is a fresh uniform
sample, which is cached, and the point is logged. -/
theorem seedRO_run_nil {x : D} {st : SeedState D R} (h : st.1 x = none) (hs : st.2.1 = []) :
    (seedRO (.inl x)).run st = (do
      let v ← ($ᵗ R : ProbComp R)
      pure (v, (st.1.cacheQuery x v, [], st.2.2 ++ [x]))) := by
  simp [seedRO, seedRO₀, StateT.run, h, hs]

/-! ## Uniform seed entries are invisible; the empty seed -/

/-- **Appending uniform answers to the seed is invisible.** -/
theorem seedRO_append_evalDist {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (n : ℕ) (c : (D →ₒ R).QueryCache) (ℓ : List R) (log : List D),
      (unifList R n >>= fun u => seedObs <$> (simulateQ seedRO oa).run (c, ℓ ++ u, log)) =ᵈ
        seedObs <$> (simulateQ seedRO oa).run (c, ℓ, log) := by
  let : MeasurableSpace (α × (D →ₒ R).QueryCache × List D) := ⊤
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n c ℓ log
    simp only [simulateQ_pure, StateT.run_pure, map_pure, seedObs]
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)
  | query_bind x k ih =>
    intro n c ℓ log
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases x with x | p
    swap
    · simp only [seedRO_run_prog, pure_bind]
      exact ih _ n _ ℓ log
    cases hcx : c x with
    | some v =>
      rw [seedRO_run_some (st := (c, ℓ, log)) hcx]
      simp only [pure_bind]
      have := ih v n c ℓ log
      simp only [seedRO_run_some (st := (c, _, log)) hcx, pure_bind]
      exact this
    | none =>
      cases ℓ with
      | cons v ℓ' =>
        simp only [List.cons_append]
        simp only [seedRO_run_cons (st := (c, _, log)) hcx v _ rfl, pure_bind]
        exact ih v n _ ℓ' _
      | nil =>
        cases n with
        | zero =>
          simp only [unifList, pure_bind, List.append_nil]
          exact EvalDistEq.refl _
        | succ n =>
          simp only [List.nil_append, unifList, bind_assoc, pure_bind,
            seedRO_run_cons (st := (c, _ :: _, log)) hcx _ _ rfl,
            seedRO_run_nil (st := (c, [], log)) hcx rfl]
          refine EvalDistEq.bind_right _ fun v => ?_
          have := ih v n (c.cacheQuery x v) [] (log ++ [x])
          simpa using this


/-- **With an empty seed the seeded oracle is the lazy random oracle.** -/
theorem seedRO_nil_run {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (c : (D →ₒ R).QueryCache) (log : List D),
      (fun z => (z.1, z.2.1)) <$> (simulateQ seedRO oa).run (c, [], log) =
        (simulateQ lazyP oa).run c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c log; simp
  | query_bind x k ih =>
    intro c log
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases x with x | p
    swap
    · simp only [lazyP, QueryImpl.add_apply_inr, progLazy, StateT.run, pure_bind]
      exact ih _ _ log
    simp only [lazyP, QueryImpl.add_apply_inl]
    cases hcx : c x with
    | some v =>
      rw [seedRO_run_some (st := (c, [], log)) hcx, QueryImpl.withCaching_run_some _ hcx]
      simp only [pure_bind]
      exact ih v c log
    | none =>
      rw [seedRO_run_nil (st := (c, [], log)) hcx rfl, QueryImpl.withCaching_run_none _ hcx]
      simp only [bind_assoc, pure_bind, bind_map_left, uniformSampleImpl_apply]
      exact bind_congr fun v => ih v _ _

/-! ## Reruns and the retry bound -/

omit [DecidableEq R] in
theorem unifList_add (s t : ℕ) :
    unifList R (s + t) = (do
      let a ← unifList R s
      let b ← unifList R t
      pure (a ++ b)) := by
  induction s with
  | zero => simp [unifList]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [unifList, ih, bind_assoc, pure_bind, List.cons_append]

omit [DecidableEq R] in
/-- Every outcome of `unifList R n` has length `n`. -/
theorem length_of_mem_support_unifList {n : ℕ} {u : List R} (hu : u ∈ support (unifList R n)) :
    u.length = n := by
  induction n generalizing u with
  | zero => simp [unifList] at hu; simp [hu]
  | succ n ih =>
    simp only [unifList, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨_, _, vs, hvs, rfl⟩ := hu
    simp [ih hvs]

/-- A rerun of `oa` from the first `s` seed entries of `u`, with fresh entries after them. -/
def seedRerun {α : Type} (oa : OracleComp (PSpec D R) α) (c₀ : (D →ₒ R).QueryCache) (Q : ℕ)
    (pre : List R) : ProbComp (α × (D →ₒ R).QueryCache × List D) := do
  let u' ← unifList R Q
  seedObs <$> (simulateQ seedRO oa).run (c₀, pre ++ u', [])

/-- **Retry bound for the seeded oracle.** Run `oa` against a uniform seed of length `Q`, then rerun
it `N` times from the first `s ≤ Q` seed entries with fresh entries after them. The probability
that the original run satisfies `P` while every rerun misses it is at most `1/(N + 1)`. -/
theorem prEvent_seedRetry_le {α : Type} (oa : OracleComp (PSpec D R) α)
    (c₀ : (D →ₒ R).QueryCache) (Q s N : ℕ) (hs : s ≤ Q)
    (P : α × (D →ₒ R).QueryCache × List D → Prop) :
    Pr{let r ← (do
        let u ← unifList R Q
        let z ← seedObs <$> (simulateQ seedRO oa).run (c₀, u, [])
        let bs ← reps (seedRerun oa c₀ Q (u.take s)) N
        pure (z, bs))}[P r.1 ∧ ∀ b ∈ r.2, ¬ P b] ≤ ((N : ENNReal) + 1)⁻¹ := by
  let : MeasurableSpace (α × (D →ₒ R).QueryCache × List D) := ⊤
  let : MeasurableSpace ((α × (D →ₒ R).QueryCache × List D) ×
    List (α × (D →ₒ R).QueryCache × List D)) := ⊤
  have hrun : ∀ pre : List R, seedRerun oa c₀ Q pre =ᵈ
      seedObs <$> (simulateQ seedRO oa).run (c₀, pre, []) := fun pre =>
    seedRO_append_evalDist oa Q c₀ pre []
  obtain ⟨t, rfl⟩ : ∃ t, Q = s + t := ⟨Q - s, by omega⟩
  have key : (do
        let u ← unifList R (s + t)
        let z ← seedObs <$> (simulateQ seedRO oa).run (c₀, u, [])
        let bs ← reps (seedRerun oa c₀ (s + t) (u.take s)) N
        pure (z, bs)) =ᵈ (do
        let a ← unifList R s
        let z ← seedRerun oa c₀ (s + t) a
        let bs ← reps (seedRerun oa c₀ (s + t) a) N
        pure (z, bs)) := by
    rw [unifList_add]
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.of_evalDist_eq ?_
    refine evalDist_bind_congr_of_support _ _ _ fun a ha => ?_
    have hlen := length_of_mem_support_unifList ha
    have htake : ∀ b : List R, (a ++ b).take s = a := fun b => by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simp only [htake]
    -- the original run from `a ++ b`, `b` uniform, is a run from `a` with a fresh tail
    have h1 := (seedRO_append_evalDist oa t c₀ a []).bind_left fun z =>
      reps (seedRerun oa c₀ (s + t) a) N >>= fun bs => pure (z, bs)
    have h2 := ((hrun a).symm).bind_left fun z =>
      reps (seedRerun oa c₀ (s + t) a) N >>= fun bs => pure (z, bs)
    simp only [bind_assoc] at h1 h2 ⊢
    exact (h1.trans h2).evalDist_eq
  rw [key.prEvent_eq]
  have := prEvent_source_main_reps_le (unifList R s) (seedRerun oa c₀ (s + t)) P N
  simpa only [prEvent_norm, bind_assoc, pure_bind] using this

end Frost.ROM

namespace Frost.ROM

variable {D R : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]

/-! ## The log and the cache of a seeded run -/

/-- The log of a seeded run only grows. -/
theorem seedRO_log_prefix {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (st : SeedState D R), ∀ z ∈ support ((simulateQ seedRO oa).run st), st.2.2 <+: z.2.2.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact List.prefix_refl _
  | query_bind x kk ih =>
    intro st z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine List.IsPrefix.trans ?_ (ih w.1 w.2 z hz)
    rcases x with x | p
    swap
    · rw [seedRO_run_prog] at hw
      simp only [add_apply_inr, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact List.prefix_refl _
    cases hcx : st.1 x with
    | some v =>
      rw [seedRO_run_some hcx] at hw
      simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact List.prefix_refl _
    | none =>
      cases hu : st.2.1 with
      | nil =>
        rw [seedRO_run_nil hcx hu] at hw
        simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map, support_uniformSample,
            Set.image_univ, Set.mem_range] at hw
        obtain ⟨_, _, rfl⟩ := hw; exact List.prefix_append _ _
      | cons v r =>
        rw [seedRO_run_cons hcx v r hu] at hw
        simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact List.prefix_append _ _

/-- **Runs agree until their seeds do.** Two seeded runs from the same cache and log, whose seeds
agree on their first `k` entries, have logs that agree on their first `|log| + k + 1` entries:
the first `k` fresh answers are the same, so the next fresh point is too. -/
theorem seedRO_log_take {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (k : ℕ) (c : (D →ₒ R).QueryCache) (u₁ u₂ : List R) (log : List D),
      u₁.take k = u₂.take k → k ≤ u₁.length → k ≤ u₂.length →
      ∀ z₁ ∈ support ((simulateQ seedRO oa).run (c, u₁, log)),
      ∀ z₂ ∈ support ((simulateQ seedRO oa).run (c, u₂, log)),
        z₁.2.2.2.take (log.length + k + 1) = z₂.2.2.2.take (log.length + k + 1) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro k c u₁ u₂ log _ _ _ z₁ h₁ z₂ h₂
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₁ h₂
    subst h₁ h₂; rfl
  | query_bind x kk ih =>
    intro k c u₁ u₂ log hk hl₁ hl₂ z₁ h₁ z₂ h₂
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
      at h₁ h₂
    obtain ⟨w₁, hw₁, h₁⟩ := h₁
    obtain ⟨w₂, hw₂, h₂⟩ := h₂
    rcases x with x | p
    swap
    · rw [seedRO_run_prog] at hw₁ hw₂
      simp only [support_pure, Set.mem_singleton_iff] at hw₁ hw₂
      subst hw₁ hw₂
      exact ih _ k _ u₁ u₂ log hk hl₁ hl₂ z₁ h₁ z₂ h₂
    cases hcx : c x with
    | some v =>
      rw [seedRO_run_some (st := (c, u₁, log)) hcx] at hw₁
      rw [seedRO_run_some (st := (c, u₂, log)) hcx] at hw₂
      simp only [support_pure, Set.mem_singleton_iff] at hw₁ hw₂
      subst hw₁ hw₂
      exact ih v k c u₁ u₂ log hk hl₁ hl₂ z₁ h₁ z₂ h₂
    | none =>
      cases k with
      | zero =>
        -- both runs log `x` next; the logs agree on `log ++ [x]`
        have e : ∀ (u : List R) (w : R × SeedState D R),
            w ∈ support ((seedRO (.inl x)).run (c, u, log)) → w.2.2.2 = log ++ [x] := by
          intro u w hw
          cases hu : u with
          | nil =>
            rw [seedRO_run_nil (st := (c, u, log)) hcx hu] at hw
            simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map,
                support_uniformSample, Set.image_univ, Set.mem_range] at hw
            obtain ⟨_, _, rfl⟩ := hw; rfl
          | cons v r =>
            rw [seedRO_run_cons (st := (c, u, log)) hcx v r hu] at hw
            simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
            subst hw
            rfl
        have p₁ := seedRO_log_prefix (kk w₁.1) w₁.2 z₁ h₁
        have p₂ := seedRO_log_prefix (kk w₂.1) w₂.2 z₂ h₂
        rw [e u₁ w₁ hw₁] at p₁
        rw [e u₂ w₂ hw₂] at p₂
        have t₁ := List.prefix_iff_eq_take.1 p₁
        have t₂ := List.prefix_iff_eq_take.1 p₂
        simp only [List.length_append, List.length_singleton, Nat.add_zero] at t₁ t₂ ⊢
        rw [← t₁, ← t₂]
      | succ k =>
        obtain ⟨v, r₁, rfl⟩ : ∃ v r, u₁ = v :: r := by
          cases u₁ with
          | nil => simp at hl₁
          | cons v r => exact ⟨v, r, rfl⟩
        obtain ⟨v', r₂, rfl⟩ : ∃ v r, u₂ = v :: r := by
          cases u₂ with
          | nil => simp at hl₂
          | cons v r => exact ⟨v, r, rfl⟩
        simp only [List.take_succ_cons, List.cons.injEq] at hk
        obtain ⟨rfl, hk⟩ := hk
        rw [seedRO_run_cons (st := (c, v :: r₁, log)) hcx v r₁ rfl] at hw₁
        rw [seedRO_run_cons (st := (c, v :: r₂, log)) hcx v r₂ rfl] at hw₂
        simp only [support_pure, Set.mem_singleton_iff] at hw₁ hw₂
        subst hw₁ hw₂
        have := ih v k (c.cacheQuery x v) r₁ r₂ (log ++ [x]) hk
          (by simp at hl₁; omega) (by simp at hl₂; omega) z₁ h₁ z₂ h₂
        simp only [List.length_append, List.length_singleton] at this
        rw [show log.length + (k + 1) + 1 = log.length + 1 + k + 1 by omega]
        exact this

/-- The cache of a seeded run only grows. -/
theorem seedRO_cache_mono {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (st : SeedState D R), ∀ z ∈ support ((simulateQ seedRO oa).run st), st.1 ≤ z.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_rfl
  | query_bind x kk ih =>
    intro st z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine le_trans ?_ (ih w.1 w.2 z hz)
    rcases x with x | p
    swap
    · rw [seedRO_run_prog] at hw
      simp only [add_apply_inr, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact progC_mono _ _
    cases hcx : st.1 x with
    | some v =>
      rw [seedRO_run_some hcx] at hw
      simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact le_rfl
    | none =>
      cases hu : st.2.1 with
      | nil =>
        rw [seedRO_run_nil hcx hu] at hw
        simp only [add_apply_inl, bind_pure_comp, MonadAttach.support_map, support_uniformSample,
            Set.image_univ, Set.mem_range] at hw
        obtain ⟨_, _, rfl⟩ := hw; exact QueryCache.le_cacheQuery _ hcx
      | cons v r =>
        rw [seedRO_run_cons hcx v r hu] at hw
        simp only [add_apply_inl, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact QueryCache.le_cacheQuery _ hcx

/-- **The `s`-th fresh point holds the `s`-th seed entry.** If the run logs at least
`|log| + s + 1` points and the seed has more than `s` entries, the final cache answers the logged
point at position `|log| + s` with seed entry `s`. -/
theorem seedRO_cache_log {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (c : (D →ₒ R).QueryCache) (u : List R) (log : List D) (s : ℕ) (hs : s < u.length),
      (∀ y ∈ log, (c y).isSome) →
      ∀ z ∈ support ((simulateQ seedRO oa).run (c, u, log)),
      ∀ (hz : log.length + s < z.2.2.2.length),
        z.2.1 (z.2.2.2[log.length + s]) = some (u[s]) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c u log s hs hlog z hz hlen
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp at hlen
  | query_bind x kk ih =>
    intro c u log s hs hlog z hz hlen
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rcases x with x | p
    swap
    · rw [seedRO_run_prog] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw; subst hw
      exact ih _ _ u log s hs (fun y hy => by
        have := hlog y hy
        exact Option.isSome_iff_exists.2 (by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
          exact ⟨v, progC_mono c p hv⟩)) z hz hlen
    cases hcx : c x with
    | some v =>
      rw [seedRO_run_some (st := (c, u, log)) hcx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw; subst hw
      exact ih v c u log s hs hlog z hz hlen
    | none =>
      cases u with
      | nil => simp at hs
      | cons v r =>
        rw [seedRO_run_cons (st := (c, v :: r, log)) hcx v r rfl] at hw
        simp only [support_pure, Set.mem_singleton_iff] at hw; subst hw
        cases s with
        | zero =>
          -- position `|log|` is `x`, cached at `v` from now on
          have hp := seedRO_log_prefix (kk v) _ z hz
          have hx : z.2.2.2[log.length + 0] = x := by
            obtain ⟨t, ht⟩ := hp
            simp only at ht
            simp only [← ht, Nat.add_zero, List.append_assoc, List.singleton_append]
            simp
          have hc := seedRO_cache_mono (kk v) _ z hz
          have key : (c.cacheQuery x v) x = some v := by simp
          rw [hx]
          exact hc key
        | succ s =>
          have := ih v (c.cacheQuery x v) r (log ++ [x]) s (by simpa using hs)
            (fun y hy => by
              simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl
              · by_cases hyx : y = x
                · subst hyx; simp
                · rw [QueryCache.cacheQuery_of_ne _ _ hyx]; exact hlog y hy
              · simp) z hz (by simp at hlen ⊢; omega)
          have e : (log ++ [x]).length + s = log.length + (s + 1) := by simp; omega
          simp only [List.getElem_cons_succ] at this ⊢
          convert this using 3
          exact e.symm

/-! ## Adaptive hitting of a uniform list -/

omit [DecidableEq R] in
/-- **Adaptive hitting.** For a uniform list `u` of length `n`, the probability that some entry
`u[k]` lies in a set `T (u.take k)` determined by the entries before it, of size at most `m`, is at
most `n m / |R|`. -/
theorem prEvent_unifList_hit [Fintype R] (T : List R → Finset R) (m : ℕ)
    (hT : ∀ pre, (T pre).card ≤ m) :
    ∀ (n : ℕ) (pre : List R),
      Pr{let u ← unifList R n}[∃ k : ℕ, ∃ hk : k < u.length, u[k] ∈ T (pre ++ u.take k)] ≤
        n * m * (Fintype.card R : ENNReal)⁻¹ := by
  classical
  intro n
  induction n with
  | zero => intro pre; simp [unifList]
  | succ n ih =>
    intro pre
    let c : ProbComp (R × List R) := do
      let v ← ($ᵗ R : ProbComp R)
      let vs ← unifList R n
      pure (v, vs)
    have e0 : Pr{let u ← unifList R (n + 1)}[∃ k : ℕ, ∃ hk : k < u.length,
        u[k] ∈ T (pre ++ u.take k)] = Pr{let r ← c}[r.1 ∈ T pre ∨
          ∃ k : ℕ, ∃ hk : k < r.2.length, r.2[k] ∈ T ((pre ++ [r.1]) ++ r.2.take k)] := by
      simp only [c, unifList, prEvent_norm]
      congr 1
      refine bind_congr fun v => ?_
      congr 1; funext vs
      apply propext
      constructor
      · rintro ⟨k, hk, hmem⟩
        cases k with
        | zero => exact Or.inl (by simpa using hmem)
        | succ k =>
          right; refine ⟨k, by simpa using hk, ?_⟩
          simpa [List.take_succ_cons, List.append_assoc] using hmem
      · rintro (h0 | ⟨k, hk, hmem⟩)
        · exact ⟨0, by simp, by simpa using h0⟩
        · exact ⟨k + 1, by simpa using hk, by
            simpa [List.take_succ_cons, List.append_assoc] using hmem⟩
    rw [e0]
    refine (prEvent_or_le _ _ _).trans ?_
    have h1 : Pr{let r ← c}[r.1 ∈ T pre] ≤ m * (Fintype.card R : ENNReal)⁻¹ := by
      have := prEvent_bind_and_eq_mul ($ᵗ R : ProbComp R) (fun _ => unifList R n)
        (fun _ => True) (fun v => v ∈ T pre) (fun _ => prEvent_true_eq_one _)
      simp only [true_and, one_mul] at this
      simp only [c, prEvent_norm] at this ⊢
      rw [this, SampleableType.prEvent_uniformSample]
      rw [div_eq_mul_inv]
      gcongr
      have : (Finset.univ.filter fun v => v ∈ T pre) ⊆ T pre := by intro v; simp
      exact_mod_cast (Finset.card_le_card this).trans (hT pre)
    have h2 : Pr{let r ← c}[∃ k : ℕ, ∃ hk : k < r.2.length,
        r.2[k] ∈ T ((pre ++ [r.1]) ++ r.2.take k)] ≤ n * m * (Fintype.card R : ENNReal)⁻¹ := by
      exact prEvent_bind_le_of_forall_le ($ᵗ R : ProbComp R)
        (fun v => unifList R n >>= fun vs => pure (v, vs)) _ fun v => by
          simpa [prEvent_norm] using ih (pre ++ [v])
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast; ring

end Frost.ROM
