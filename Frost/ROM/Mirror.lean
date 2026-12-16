import Frost.ROM.SeedRO
import Frost.ROM.Fill
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
  # Mirroring an external random oracle (R6)

  A reduction that keeps its own copy (`mirror`) of every random-oracle answer it has seen, and
  queries an external lazy random oracle (at `emb x`) only on a miss, behaves exactly like the lazy
  random oracle on its copy, as long as every external answer is mirrored (`MInv`). This is how the
  DL reduction runs the game with the forger's hash queries answered by the Schnorr game's oracle.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {D D' R : Type} [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R]
  (emb : D → D')

/-! ## The mirrored random oracle -/

/-- The external oracles: uniform sampling and the external random oracle. -/
abbrev XSpec (D' R : Type) := unifSpec + (D' →ₒ R)

/-- An external random-oracle query. -/
def xq (y : D') : OracleComp (XSpec D' R) R := liftM ((XSpec D' R).query (.inr y))

/-- The mirrored random oracle: answer from the mirror, else query the external oracle. -/
def mirrorRO : QueryImpl (D →ₒ R) (StateT (D →ₒ R).QueryCache (OracleComp (XSpec D' R))) :=
  fun x M => match M x with
  | some v => pure (v, M)
  | none => do
    let v ← xq (R := R) (emb x)
    pure (v, M.cacheQuery x v)

/-- Every point answered externally has a mirror entry. -/
def MInv (M : (D →ₒ R).QueryCache) (Sc : (D' →ₒ R).QueryCache) : Prop :=
  ∀ x v, Sc (emb x) = some v → (M x).isSome

/-- Running a mirrored stateful step against the lazy external oracle. -/
def outer {α σ : Type} (m : OracleComp (XSpec D' R) (α × σ)) (Sc : (D' →ₒ R).QueryCache) :
    ProbComp ((α × σ) × (D' →ₒ R).QueryCache) :=
  (simulateQ (OracleSpec.romImpl (D' →ₒ R)) m).run Sc

omit [DecidableEq R] in
theorem outer_bind {α β σ τ : Type} (m : OracleComp (XSpec D' R) (α × σ))
    (k : α × σ → OracleComp (XSpec D' R) (β × τ)) (Sc : (D' →ₒ R).QueryCache) :
    outer (m >>= k) Sc = outer m Sc >>= fun p => outer (k p.1) p.2 := by
  simp [outer, simulateQ_bind, StateT.run_bind]

omit [DecidableEq R] in
theorem outer_pure {α σ : Type} (a : α × σ) (Sc : (D' →ₒ R).QueryCache) :
    outer (pure a : OracleComp (XSpec D' R) (α × σ)) Sc = pure (a, Sc) := by
  simp [outer]

omit [DecidableEq R] in
theorem outer_xq {α σ : Type} (y : D') (f : R → α × σ) (Sc : (D' →ₒ R).QueryCache) :
    outer (f <$> xq (R := R) y) Sc =
      (fun p => (f p.1, p.2)) <$> ((OracleSpec.randomOracle (spec := D' →ₒ R)) y).run Sc := by
  simp [outer, xq, map_eq_bind_pure_comp]

variable {emb}

omit [DecidableEq R] in
/-- **Mirroring is the lazy random oracle on the mirror.** -/
theorem mirror_run (hemb : Function.Injective emb) {α : Type} (oa : OracleComp (D →ₒ R) α) :
    ∀ M Sc, MInv emb M Sc →
      (fun p => p.1) <$> outer ((simulateQ (mirrorRO emb) oa).run M) Sc =ᵈ
        (simulateQ (OracleSpec.randomOracle (spec := D →ₒ R)) oa).run M ∧
      ∀ p ∈ support (outer ((simulateQ (mirrorRO emb) oa).run M) Sc), MInv emb p.1.2 p.2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro M Sc hinv
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, map_pure]
    refine ⟨EvalDistEq.refl _, fun p hp => ?_⟩
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hinv
  | query_bind x k ih =>
    intro M Sc hinv
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind]
    cases hMx : M x with
    | some v =>
      have e1 : (mirrorRO emb x).run M = pure (v, M) := by simp [mirrorRO, StateT.run, hMx]
      have e2 : ((OracleSpec.randomOracle (spec := D →ₒ R)) x).run M = pure (v, M) :=
        QueryImpl.withCaching_run_some _ hMx
      rw [e1, e2, outer_pure]
      simp only [pure_bind]
      exact ih v M Sc hinv
    | none =>
      have hSc : Sc (emb x) = none := by
        cases h' : Sc (emb x) with
        | none => rfl
        | some w => have := hinv x w h'; simp [hMx] at this
      have e1 : (mirrorRO emb x).run M =
          (fun v => (v, M.cacheQuery x v)) <$> xq (R := R) (emb x) := by
        simp [mirrorRO, StateT.run, hMx, map_eq_bind_pure_comp]
      have e2 : ((OracleSpec.randomOracle (spec := D →ₒ R)) x).run M =
          (($ᵗ R : ProbComp R) >>= fun v => pure (v, M.cacheQuery x v)) := by
        rw [QueryImpl.withCaching_run_none _ hMx]; simp [uniformSampleImpl_apply]
      have e3 : ((OracleSpec.randomOracle (spec := D' →ₒ R)) (emb x)).run Sc =
          (($ᵗ R : ProbComp R) >>= fun v => pure (v, Sc.cacheQuery (emb x) v)) := by
        rw [QueryImpl.withCaching_run_none _ hSc]; simp [uniformSampleImpl_apply]
      rw [e1, outer_xq, e3, e2]
      simp only [map_bind, map_pure, bind_assoc, pure_bind]
      have hinv' : ∀ v, MInv emb (M.cacheQuery x v) (Sc.cacheQuery (emb x) v) := by
        intro v y w hy
        by_cases hyx : y = x
        · subst hyx
          simp
        · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => hyx (hemb e))] at hy
          rw [QueryCache.cacheQuery_of_ne _ _ hyx]
          exact hinv y w hy
      refine ⟨EvalDistEq.bind_right _ fun v => (ih v _ _ (hinv' v)).1, fun p hp => ?_⟩
      simp only [mem_support_bind_iff] at hp
      obtain ⟨v, _, hp⟩ := hp
      exact (ih v _ _ (hinv' v)).2 p hp

/-! ## Mirroring programs that also sample -/

variable (emb)

/-- Uniform sampling passed to the external world. -/
def unifPass : QueryImpl unifSpec (StateT (D →ₒ R).QueryCache (OracleComp (XSpec D' R))) :=
  fun n M => do
    let u ← liftM ((XSpec D' R).query (.inl n))
    pure (u, M)

/-- The mirrored random oracle for programs that also sample. -/
def mirrorRom : QueryImpl (unifSpec + (D →ₒ R))
    (StateT (D →ₒ R).QueryCache (OracleComp (XSpec D' R))) :=
  unifPass (D := D) (D' := D') (R := R) + mirrorRO (R := R) emb

variable {emb}

omit [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R] in
theorem mirrorMInv_mono {M M' : (D →ₒ R).QueryCache} {Sc : (D' →ₒ R).QueryCache}
    (h : MInv emb M Sc) (hle : M ≤ M') : MInv emb M' Sc := fun x v hx => by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h x v hx)
  rw [hle hw]; rfl

omit [DecidableEq D'] [SampleableType R] [DecidableEq R] in
/-- Overwriting a mirror entry keeps the invariant. -/
theorem MInv.cacheQuery {M : (D →ₒ R).QueryCache} {Sc : (D' →ₒ R).QueryCache}
    (h : MInv emb M Sc) (x : D) (v : R) : MInv emb (M.cacheQuery x v) Sc := fun y w hy => by
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ hyx]; exact h y w hy

omit [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R] in
/-- The invariant for an empty external cache. -/
theorem MInv.empty (M : (D →ₒ R).QueryCache) : MInv emb M ∅ := fun _ _ h => by simp at h

omit [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R] in
/-- The invariant is kept when the external cache only grows by entries mirrored. -/
theorem MInv.mono_ext {M : (D →ₒ R).QueryCache} {Sc Sc' : (D' →ₒ R).QueryCache}
    (h : MInv emb M Sc') (hle : Sc ≤ Sc') : MInv emb M Sc := fun x v hx => h x v (hle hx)

omit [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R] in
theorem unifFwd_run {ι : Type} (spec : OracleSpec ι) (n : ℕ) (s : spec.QueryCache) :
    (unifFwdImpl spec n).run s = (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  have := unifFwdImpl.simulateQ_run (hashSpec := spec) (liftM (unifSpec.query n) : ProbComp _) s
  simpa using this

omit [DecidableEq R] in
/-- **Mirroring, for programs that also sample.** -/
theorem mirrorRom_run (hemb : Function.Injective emb) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ M Sc, MInv emb M Sc →
      (fun p => p.1) <$> outer ((simulateQ (mirrorRom emb) oa).run M) Sc =ᵈ
        (simulateQ (OracleSpec.romImpl (D →ₒ R)) oa).run M ∧
      ∀ p ∈ support (outer ((simulateQ (mirrorRom emb) oa).run M) Sc), MInv emb p.1.2 p.2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro M Sc hinv
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, map_pure]
    refine ⟨EvalDistEq.refl _, fun p hp => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact hinv
  | query_bind t k ih =>
    intro M Sc hinv
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind]
    rcases t with n | x
    · have e1 : (mirrorRom emb (.inl n)).run M =
          (fun u => (u, M)) <$>
              (liftM ((XSpec D' R).query (.inl n)) : OracleComp (XSpec D' R) _) := by
        simp [mirrorRom, unifPass, StateT.run, map_eq_bind_pure_comp]
      have e2 : (OracleSpec.romImpl (D →ₒ R) (.inl n)).run M =
          (fun u => (u, M)) <$> (liftM (unifSpec.query n) : ProbComp _) :=
        unifFwd_run _ n M
      have e3 : outer ((fun u => (u, M)) <$> (liftM ((XSpec D' R).query (.inl n)) :
          OracleComp (XSpec D' R) _)) Sc =
          (fun u => ((u, M), Sc)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
        simp only [outer, simulateQ_map, StateT.run_map]
        rw [show simulateQ (OracleSpec.romImpl (D' →ₒ R))
            (liftM ((XSpec D' R).query (.inl n)) : OracleComp (XSpec D' R) _) =
            OracleSpec.romImpl (D' →ₒ R) (.inl n) by simp, show (OracleSpec.romImpl (D' →ₒ R)
            (.inl n)).run Sc = _ from unifFwd_run _ n Sc]
        simp [Functor.map_map]
      rw [e1, e3, e2]
      simp only [bind_map_left, map_bind]
      refine ⟨EvalDistEq.bind_right _ fun u => (ih u M Sc hinv).1, fun p hp => ?_⟩
      simp only [mem_support_bind_iff] at hp
      obtain ⟨u, _, hp⟩ := hp
      exact (ih u M Sc hinv).2 p hp
    · have h1 : (mirrorRom emb (.inr x)).run M = (mirrorRO emb x).run M := rfl
      have h2 : (OracleSpec.romImpl (D →ₒ R) (.inr x)).run M =
          ((OracleSpec.randomOracle (spec := D →ₒ R)) x).run M := rfl
      rw [h1, h2]
      cases hMx : M x with
      | some v =>
        have e1 : (mirrorRO emb x).run M = pure (v, M) := by simp [mirrorRO, StateT.run, hMx]
        have e2 : ((OracleSpec.randomOracle (spec := D →ₒ R)) x).run M = pure (v, M) :=
          QueryImpl.withCaching_run_some _ hMx
        rw [e1, e2, outer_pure]
        simp only [pure_bind]
        exact ih v M Sc hinv
      | none =>
        have hSc : Sc (emb x) = none := by
          cases h' : Sc (emb x) with
          | none => rfl
          | some w => have := hinv x w h'; simp [hMx] at this
        have e1 : (mirrorRO emb x).run M =
            (fun v => (v, M.cacheQuery x v)) <$> xq (R := R) (emb x) := by
          simp [mirrorRO, StateT.run, hMx, map_eq_bind_pure_comp]
        have e2 : ((OracleSpec.randomOracle (spec := D →ₒ R)) x).run M =
            (($ᵗ R : ProbComp R) >>= fun v => pure (v, M.cacheQuery x v)) := by
          rw [QueryImpl.withCaching_run_none _ hMx]; simp [uniformSampleImpl_apply]
        have e3 : ((OracleSpec.randomOracle (spec := D' →ₒ R)) (emb x)).run Sc =
            (($ᵗ R : ProbComp R) >>= fun v => pure (v, Sc.cacheQuery (emb x) v)) := by
          rw [QueryImpl.withCaching_run_none _ hSc]; simp [uniformSampleImpl_apply]
        rw [e1, outer_xq, e3, e2]
        simp only [map_bind, map_pure, bind_assoc, pure_bind]
        have hinv' : ∀ v, MInv emb (M.cacheQuery x v) (Sc.cacheQuery (emb x) v) := by
          intro v y w hy
          by_cases hyx : y = x
          · subst hyx
            simp
          · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => hyx (hemb e))] at hy
            rw [QueryCache.cacheQuery_of_ne _ _ hyx]
            exact hinv y w hy
        refine ⟨EvalDistEq.bind_right _ fun v => (ih v _ _ (hinv' v)).1, fun p hp => ?_⟩
        simp only [mem_support_bind_iff] at hp
        obtain ⟨v, _, hp⟩ := hp
        exact (ih v _ _ (hinv' v)).2 p hp

/-! ## Mirroring seeded block runs -/

variable (emb)

/-- The mirrored seeded oracle with an empty seed: a miss queries the external oracle and is
logged; programming acts on the mirror. -/
def seedROM : QueryImpl (PSpec D R) (StateT (SeedState D R) (OracleComp (XSpec D' R))) :=
  fun t st => match t with
  | .inl x => match st.1 x with
    | some v => pure (v, st)
    | none => do
      let v ← xq (R := R) (emb x)
      pure (v, (st.1.cacheQuery x v, st.2.1, st.2.2 ++ [x]))
  | .inr p => pure (progOk st.1 p, (progC st.1 p, st.2))

variable {emb}

/-- **Mirroring, for seeded block runs against an empty seed.** -/
theorem seedROM_run (hemb : Function.Injective emb) {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ (st : SeedState D R) Sc, st.2.1 = [] → MInv emb st.1 Sc →
      (fun p => p.1) <$> outer ((simulateQ (seedROM emb) oa).run st) Sc =ᵈ
        (simulateQ seedRO oa).run st ∧
      ∀ p ∈ support (outer ((simulateQ (seedROM emb) oa).run st) Sc),
        p.1.2.2.1 = [] ∧ MInv emb p.1.2.1 p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st Sc hs hinv
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, map_pure]
    refine ⟨EvalDistEq.refl _, fun p hp => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact ⟨hs, hinv⟩
  | query_bind t k ih =>
    intro st Sc hs hinv
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind]
    rcases t with x | p
    · cases hMx : st.1 x with
      | some v =>
        have e1 : (seedROM emb (.inl x)).run st = pure (v, st) := by
          simp [seedROM, StateT.run, hMx]
        rw [e1, seedRO_run_some hMx, outer_pure]
        simp only [pure_bind]
        exact ih v st Sc hs hinv
      | none =>
        have hSc : Sc (emb x) = none := by
          cases h' : Sc (emb x) with
          | none => rfl
          | some w => have := hinv x w h'; simp [hMx] at this
        have e1 : (seedROM emb (.inl x)).run st =
            (fun v => (v, (st.1.cacheQuery x v, st.2.1, st.2.2 ++ [x]))) <$>
                xq (R := R) (emb x) := by
          simp [seedROM, StateT.run, hMx, map_eq_bind_pure_comp]
        have e3 : ((OracleSpec.randomOracle (spec := D' →ₒ R)) (emb x)).run Sc =
            (($ᵗ R : ProbComp R) >>= fun v => pure (v, Sc.cacheQuery (emb x) v)) := by
          rw [QueryImpl.withCaching_run_none _ hSc]; simp [uniformSampleImpl_apply]
        rw [e1, outer_xq, e3, seedRO_run_nil hMx hs]
        simp only [map_bind, map_pure, bind_assoc, pure_bind]
        have hinv' : ∀ v, MInv emb (st.1.cacheQuery x v) (Sc.cacheQuery (emb x) v) := by
          intro v y w hy
          by_cases hyx : y = x
          · subst hyx
            simp
          · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => hyx (hemb e))] at hy
            rw [QueryCache.cacheQuery_of_ne _ _ hyx]
            exact hinv y w hy
        rw [hs]
        refine ⟨EvalDistEq.bind_right _ fun v => (ih v _ _ rfl (hinv' v)).1, fun q hq => ?_⟩
        simp only [mem_support_bind_iff] at hq
        obtain ⟨v, _, hq⟩ := hq
        exact (ih v _ _ rfl (hinv' v)).2 q hq
    · have e1 : (seedROM emb (.inr p)).run st = pure (progOk st.1 p, (progC st.1 p, st.2)) := by
        simp [seedROM, StateT.run]
      rw [e1, seedRO_run_prog, outer_pure]
      simp only [pure_bind]
      exact ih _ _ Sc hs (mirrorMInv_mono hinv (progC_mono _ _))

/-! ## New mirror entries are external answers -/

omit [DecidableEq R] in
/-- New mirror entries of a mirrored random-oracle run are external answers, and the external
cache only grows. -/
theorem mirror_new {α : Type} (oa : OracleComp (D →ₒ R) α) :
    ∀ M Sc, ∀ p ∈ support (outer ((simulateQ (mirrorRO emb) oa).run M) Sc),
      Sc ≤ p.2 ∧ ∀ x v, p.1.2 x = some v → M x = some v ∨ p.2 (emb x) = some v := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro M Sc p hp
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp; exact ⟨le_rfl, fun x v h => Or.inl h⟩
  | query_bind x k ih =>
    intro M Sc p hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind,
      mem_support_bind_iff] at hp
    obtain ⟨w, hw, hp⟩ := hp
    obtain ⟨h1, h2⟩ := ih w.1.1 w.1.2 w.2 p hp
    cases hMx : M x with
    | some v =>
      have e1 : (mirrorRO emb x).run M = pure (v, M) := by simp [mirrorRO, StateT.run, hMx]
      rw [e1, outer_pure] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨h1, h2⟩
    | none =>
      have e1 : (mirrorRO emb x).run M =
          (fun v => (v, M.cacheQuery x v)) <$> xq (R := R) (emb x) := by
        simp [mirrorRO, StateT.run, hMx, map_eq_bind_pure_comp]
      rw [e1, outer_xq] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      have hle := QueryImpl.withCaching_cache_le _ (emb x) Sc q hq
      have hq2 : q.2 (emb x) = some q.1 := QueryImpl.withCaching_run_caches _ (emb x) Sc q hq
      refine ⟨hle.trans h1, fun y v hy => ?_⟩
      rcases h2 y v hy with h | h
      · by_cases hyx : y = x
        · subst hyx
          simp only [QueryCache.cacheQuery_self] at h
          right; rw [← h]; exact h1 hq2
        · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at h
          exact Or.inl h
      · exact Or.inr h

omit [DecidableEq R] in
/-- New mirror entries of a mirrored program are external answers, and the external cache only
grows. -/
theorem mirrorRom_new {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ M Sc, ∀ p ∈ support (outer ((simulateQ (mirrorRom emb) oa).run M) Sc),
      Sc ≤ p.2 ∧ ∀ x v, p.1.2 x = some v → M x = some v ∨ p.2 (emb x) = some v := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro M Sc p hp
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp; exact ⟨le_rfl, fun x v h => Or.inl h⟩
  | query_bind t k ih =>
    intro M Sc p hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind,
      mem_support_bind_iff] at hp
    obtain ⟨w, hw, hp⟩ := hp
    obtain ⟨h1, h2⟩ := ih w.1.1 w.1.2 w.2 p hp
    rcases t with n | x
    · have e1 : (mirrorRom emb (.inl n)).run M =
          (fun u => (u, M)) <$>
              (liftM ((XSpec D' R).query (.inl n)) : OracleComp (XSpec D' R) _) := by
        simp [mirrorRom, unifPass, StateT.run, map_eq_bind_pure_comp]
      rw [e1] at hw
      simp only [outer, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      have hq' : q.2 = Sc := by
        rw [show simulateQ (OracleSpec.romImpl (D' →ₒ R))
            (liftM ((XSpec D' R).query (.inl n)) : OracleComp (XSpec D' R) _) =
            OracleSpec.romImpl (D' →ₒ R) (.inl n) by simp] at hq
        exact unifFwdImpl.snd_eq_of_mem_support_run n Sc hq
      simp only at h1 h2
      rw [hq'] at h1
      exact ⟨h1, h2⟩
    · have := mirror_new (emb := emb) (liftM ((D →ₒ R).query x) : OracleComp (D →ₒ R) _) M Sc
      have h3 : (mirrorRom emb (.inr x)).run M = (mirrorRO emb x).run M := rfl
      rw [h3] at hw
      have hw' : w ∈ support (outer ((simulateQ (mirrorRO emb)
          (liftM ((D →ₒ R).query x) : OracleComp (D →ₒ R) _)).run M) Sc) := by
        simpa using hw
      obtain ⟨h4, h5⟩ := this w hw'
      refine ⟨h4.trans h1, fun y v hy => ?_⟩
      rcases h2 y v hy with h | h
      · rcases h5 y v h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h1 h')
      · exact Or.inr h

/-! ## Programming at `P`-points -/

/-- A programming query at a point outside `P`. -/
def BadProg (P : D → Prop) : (PSpec D R).Domain → Prop
  | .inr p => ¬P p.1
  | .inl _ => False

instance (P : D → Prop) [DecidablePred P] : DecidablePred (BadProg (R := R) P) := fun t => by
  rcases t with _ | _ <;> simp only [BadProg] <;> infer_instance

/-- Every programming query of a computation is at a point satisfying `P`. -/
def ProgAt (P : D → Prop) [DecidablePred P] {α : Type} (oa : OracleComp (PSpec D R) α) : Prop :=
  oa.IsQueryBoundP (BadProg P) 0

/-- New entries of a mirrored seeded run are external answers or programmed (at `P`-points); the
external cache only grows. -/
theorem seedROM_new (P : D → Prop) [DecidablePred P] {α : Type} (oa : OracleComp (PSpec D R) α)
    (hoa : ProgAt P oa) :
    ∀ (st : SeedState D R) Sc, ∀ p ∈ support (outer ((simulateQ (seedROM emb) oa).run st) Sc),
      Sc ≤ p.2 ∧ ∀ x v, p.1.2.1 x = some v → st.1 x = some v ∨ p.2 (emb x) = some v ∨ P x := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st Sc p hp
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, support_pure,
      Set.mem_singleton_iff] at hp
    subst hp; exact ⟨le_rfl, fun x v h => Or.inl h⟩
  | query_bind t k ih =>
    intro st Sc p hp
    unfold ProgAt at hoa
    rw [isQueryBoundP_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind,
      mem_support_bind_iff] at hp
    obtain ⟨w, hw, hp⟩ := hp
    have hk : ∀ u, ProgAt P (k u) := fun u => by
      have := hoa.2 u
      unfold ProgAt
      by_cases hb : BadProg (R := R) P t
      · have := hoa.1; simp [hb] at this
      · simpa [hb] using this
    obtain ⟨h1, h2⟩ := ih w.1.1 (hk w.1.1) w.1.2 w.2 p hp
    rcases t with x | pr
    · cases hMx : st.1 x with
      | some v =>
        have e1 : (seedROM emb (.inl x)).run st = pure (v, st) := by
          simp [seedROM, StateT.run, hMx]
        rw [e1, outer_pure] at hw
        simp only [support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact ⟨h1, h2⟩
      | none =>
        have e1 : (seedROM emb (.inl x)).run st =
            (fun v => (v, (st.1.cacheQuery x v, st.2.1, st.2.2 ++ [x]))) <$>
                xq (R := R) (emb x) := by
          simp [seedROM, StateT.run, hMx, map_eq_bind_pure_comp]
        rw [e1, outer_xq] at hw
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨q, hq, rfl⟩ := hw
        have hle := QueryImpl.withCaching_cache_le _ (emb x) Sc q hq
        have hq2 : q.2 (emb x) = some q.1 := QueryImpl.withCaching_run_caches _ (emb x) Sc q hq
        refine ⟨hle.trans h1, fun y v hy => ?_⟩
        rcases h2 y v hy with h | h | h
        · by_cases hyx : y = x
          · subst hyx
            simp only [QueryCache.cacheQuery_self] at h
            right; left; rw [← h]; exact h1 hq2
          · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at h
            exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · have hP : P pr.1 := by
        have := hoa.1
        rcases this with h | h
        · simpa [BadProg] using h
        · omega
      have e1 : (seedROM emb (.inr pr)).run st = pure (progOk st.1 pr, (progC st.1 pr, st.2)) := by
        simp [seedROM, StateT.run]
      rw [e1, outer_pure] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      refine ⟨h1, fun y v hy => ?_⟩
      rcases h2 y v hy with h | h | h
      · simp only at h
        by_cases hy1 : y = pr.1
        · subst hy1; exact Or.inr (Or.inr hP)
        · rw [progC_apply_of_ne _ _ hy1] at h
          exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-! ## Coupling whole runs -/

omit [DecidableEq R] in
/-- **Coupling whole runs.** If every step of `implB`, run against the external oracle from a
state satisfying `J`, has the distribution of the step of `implA` and stays in `J`, so do whole
runs. -/
theorem twoLayer_run {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (implB : QueryImpl spec (StateT σ (OracleComp (XSpec D' R))))
    (implA : QueryImpl spec (StateT σ ProbComp)) (J : σ → (D' →ₒ R).QueryCache → Prop)
    (hstep : ∀ t s Sc, J s Sc →
      (fun q => q.1) <$> outer ((implB t).run s) Sc =ᵈ (implA t).run s ∧
      ∀ q ∈ support (outer ((implB t).run s) Sc), J q.1.2 q.2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ s Sc, J s Sc →
      (fun q => q.1) <$> outer ((simulateQ implB oa).run s) Sc =ᵈ (simulateQ implA oa).run s ∧
      ∀ q ∈ support (outer ((simulateQ implB oa).run s) Sc), J q.1.2 q.2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s Sc hJ
    simp only [simulateQ_pure, StateT.run_pure, outer_pure, map_pure]
    refine ⟨EvalDistEq.refl _, fun q hq => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hq
    subst hq; exact hJ
  | query_bind t k ih =>
    intro s Sc hJ
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, outer_bind, map_bind]
    obtain ⟨h1, h2⟩ := hstep t s Sc hJ
    refine ⟨?_, fun q hq => ?_⟩
    · let : MeasurableSpace (α × σ) := ⊤
      refine EvalDistEq.of_evalDist_eq ?_
      calc 𝒟[outer ((implB t).run s) Sc >>= fun q =>
            (fun r => r.1) <$> outer ((simulateQ implB (k q.1.1)).run q.1.2) q.2]
          = 𝒟[outer ((implB t).run s) Sc >>= fun q => (simulateQ implA (k q.1.1)).run q.1.2] :=
            evalDist_bind_congr_of_support _ _ _ fun q hq =>
              (ih q.1.1 q.1.2 q.2 (h2 q hq)).1.evalDist_eq
        _ = 𝒟[((fun q => q.1) <$> outer ((implB t).run s) Sc) >>= fun r =>
            (simulateQ implA (k r.1)).run r.2] := by rw [bind_map_left]
        _ = 𝒟[(implA t).run s >>= fun r => (simulateQ implA (k r.1)).run r.2] :=
            (h1.bind_left _).evalDist_eq
    · simp only [mem_support_bind_iff] at hq
      obtain ⟨w, hw, hq⟩ := hq
      exact (ih w.1.1 w.1.2 w.2 (h2 w hw)).2 q hq

end Frost.ROM
