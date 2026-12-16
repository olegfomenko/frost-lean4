import Frost.ROM.DLQuery
import Frost.ROM.CacheStats
import Frost.ROM.UnifFacts

/-!
  # Statistics of a simulated preprocessing batch (R6)

  For one batch from a cache `c₀` without `H₃` collisions, with the honest values sampled as in
  the game: the honest batch point is fresh when programmed, no `H₃` collision appears, and no
  corrupted target `H₄(l, Φ)` was cached before the batch, except with small probability
  (`prep_lazy_bad_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem lazyP_bprog_run (x : HDom d π F G Ctx M) (v : F) (c : (HSpec d π F G Ctx M).QueryCache) :
    (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (bprog (π := π) (Ctx := Ctx) (M := M) x v)).run c =
          pure (progOk c (x, v), progC c (x, v)) := by
  simp [bprog, lazyP, QueryImpl.add_apply_inr, progLazy, StateT.run]

omit [Inhabited F] in
/-- A lazy run of the programmed batch `prepCompP`, split at its programming query: the lazy run
of `prepPre`, then `prepTail` run from the cache with the batch point `progPt` programmed to `Kh`
(`progC`), with the programming answer `progOk` as its `fresh` flag. -/
theorem lazyP_prepCompP_run (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F)) (prepCompP S h A σ hpub Kh μ)).run c₀ =
      (simulateQ lazyP (prepPre h A σ Kh)).run c₀ >>= fun w =>
        (simulateQ lazyP (prepTail S h A hpub μ w.1
          (progOk w.2 (progPt S hpub μ w.1.2.2.2, Kh)))).run
          (progC w.2 (progPt S hpub μ w.1.2.2.2, Kh)) := by
  rw [prepCompP_eq]
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun w => ?_
  rw [lazyP_bprog_run, pure_bind]

omit [Inhabited F] in
theorem prepTail_res (hpub : Fin π → PubTuple G) (μ : Fin π → F × F)
    (x : A.St × (Fin (d + 1) → F) × F × F) (fr : Bool) (c : (HSpec d π F G Ctx M).QueryCache) :
    ∀ z ∈ support ((simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (prepTail S h A hpub μ x fr)).run c), z.1.fresh = fr ∧ z.1.Φ = x.2.2.1 := by
  intro z hz
  have hz' := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  unfold prepTail at hz'
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
  obtain ⟨_, _, _, _, e⟩ := hz'
  rw [e]
  exact ⟨rfl, rfl⟩

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem lazyP_bro_run (x : HDom d π F G Ctx M) (c : (HSpec d π F G Ctx M).QueryCache) :
    (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (bro (π := π) (Ctx := Ctx) (M := M) x)).run c =
      ((HSpec d π F G Ctx M).randomOracle x).run c := by
  simp [bro, lazyP, QueryImpl.add_apply_inl]

omit [Inhabited F] in
theorem prepPre_res (σ : A.St) (Kh : F) (c : (HSpec d π F G Ctx M).QueryCache) :
    ∀ w ∈ support ((simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (prepPre (Ctx := Ctx) h A σ Kh)).run c),
      w.2 (.phi w.1.2.1) = some w.1.2.2.1 ∧ w.1.2.1 h = Kh := by
  intro w hw
  unfold prepPre at hw
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨a, -, b, hb, e, he, rfl⟩ := hw
  rw [lazyP_bro_run] at hb he
  refine ⟨?_, by simp⟩
  have h1 := QueryImpl.withCaching_run_caches _ _ _ _ hb
  exact QueryImpl.withCaching_cache_le _ _ _ _ he h1

omit [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
/-- The part of a batch before the honest round-2 response, `prepPre`, makes no programming
query (a restatement of `noProg_prepPre`). -/
theorem prepPre_noProg (σ : A.St) (Kh : F) : NoProg (prepPre (Ctx := Ctx) h A σ Kh) := by
  classical
  exact noProg_prepPre h A σ Kh

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- `prepPre` of a `qA`-bounded forger makes at most `qA + 2` hash queries: the forger's round 1,
`Φ` and `cₕ`. -/
theorem prepPre_bound {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (Kh : F) :
    (prepPre (Ctx := Ctx) h A σ Kh).IsQueryBoundP (fun t => t.isLeft) (qA + 2) := by
  classical
  unfold prepPre
  exact qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep1 _ Kh)) (fun _ =>
    qb_bind (bro_bound _) (fun _ => qb_bind (bro_bound _) (fun _ => qb_pure _ 0) (le_refl _))
      (le_refl _)) (by omega)

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- `prepTail` of a `qA`-bounded forger makes at most `qA + 2 (d + 1)` hash queries: the
forger's round 2 and the honest verification. -/
theorem prepTail_bound {qA : ℕ} (hA : A.Bounded qA) (hpub : Fin π → PubTuple G)
    (μ : Fin π → F × F) (x : A.St × (Fin (d + 1) → F) × F × F) (fr : Bool) :
    (prepTail S h A hpub μ x fr).IsQueryBoundP (fun t => t.isLeft) (qA + (d + 1) * 2) := by
  classical
  unfold prepTail
  exact qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep2 _ _)) (fun _ =>
    qb_bind (prepVerify_bound S h _ _ _) (fun _ => qb_pure _ 0) (le_refl _)) (le_refl _)

/-- The first coordinates `a` that would put the honest batch point among the cached points. -/
def badA (Yh : G) (cb : Fin π → F) (j : Fin π) (c : (HSpec d π F G Ctx M).QueryCache) : Set F :=
  {a | ∃ K : Fin π → KTuple G, (c (.three K)).isSome ∧ a • S.g = (K j).pub.D + cb j • Yh}

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem badA_encard_le (hgi : Function.Injective fun x : F => x • S.g) (Yh : G) (cb : Fin π → F)
    (j : Fin π) (c : (HSpec d π F G Ctx M).QueryCache) :
    (badA S Yh cb j c).encard ≤ csize c := by
  classical
  let f : HDom d π F G Ctx M → F := fun x => match x with
    | .three K => if h' : ∃ a : F, a • S.g = (K j).pub.D + cb j • Yh then h'.choose else 0
    | _ => 0
  have hsub : badA S Yh cb j c ⊆ f '' {x | (c x).isSome} := by
    rintro a ⟨K, hK, ha⟩
    refine ⟨.three K, hK, ?_⟩
    have hex : ∃ a : F, a • S.g = (K j).pub.D + cb j • Yh := ⟨a, ha⟩
    simp only [f, dite_eq_left hex]
    exact hgi (hex.choose_spec.trans ha.symm)
  exact (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem progPt_cached_badA (Yh : G) (r : Fin π → F × F × F × F) (cb : Fin π → F)
    (μ : Fin π → F × F) (ch : F) (j : Fin π) (c : (HSpec d π F G Ctx M).QueryCache)
    (hc : (c (progPt S (simPub S Yh r cb) μ ch)).isSome) : (r j).1 ∈ badA S Yh cb j c := by
  refine ⟨_, hc, ?_⟩
  simp [batchKR, simPub]

/-- One simulated batch with a lazy oracle, the honest values sampled as in the game. -/
noncomputable def prepLazy (σ : A.St) (Yh : G) (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    ProbComp (PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
    (prepCompP S h A σ (simPub S Yh r cb) Kh μ)).run c₀

/-- **The honest batch point is fresh**, except with probability `(|c₀| + qA + 2) / |F|`. -/
theorem prep_fresh_le [Fintype F] (hπ : 0 < π) (hgi : Function.Injective fun x : F => x • S.g)
    {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (Yh : G) (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    Pr{let z ← prepLazy S h A σ Yh c₀}[z.1.fresh = false] ≤
      ((csize c₀ + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F := by
  classical
  let pre := fun Kh : F => (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
    (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
  let T := fun (r : Fin π → F × F × F × F) (cb : Fin π → F) (μ : Fin π → F × F) (Kh : F)
      (w : (A.St × (Fin (d + 1) → F) × F × F) × (HSpec d π F G Ctx M).QueryCache) =>
    (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F)) (prepTail S h A (simPub S Yh r cb) μ w.1
      (progOk w.2 (progPt S (simPub S Yh r cb) μ w.1.2.2.2, Kh)))).run
      (progC w.2 (progPt S (simPub S Yh r cb) μ w.1.2.2.2, Kh))
  have e0 : prepLazy S h A σ Yh c₀ =
      (($ᵗ (Fin π → F × F × F × F) : ProbComp _) >>= fun r => ($ᵗ (Fin π → F) : ProbComp _) >>=
        fun cb => ($ᵗ F : ProbComp F) >>= fun Kh => ($ᵗ (Fin π → F × F) : ProbComp _) >>=
        fun μ => pre Kh >>= fun w => T r cb μ Kh w) := by
    simp only [prepLazy, lazyP_prepCompP_run, pre, T]
  have e1 : prepLazy S h A σ Yh c₀ =ᵈ
      (($ᵗ (Fin π → F) : ProbComp _) >>= fun cb => ($ᵗ F : ProbComp F) >>= fun Kh =>
        ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun μ => pre Kh >>= fun w =>
        ($ᵗ (Fin π → F × F × F × F) : ProbComp _) >>= fun r => T r cb μ Kh w) := by
    rw [e0]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun cb => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun Kh => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun μ => ?_)
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [e1.prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun cb => prEvent_bind_le_of_forall_le _ _ _ fun Kh =>
    prEvent_bind_le_of_forall_le _ _ _ fun μ =>
      prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw => ?_
  -- the tail answers `fresh = false` only if the point was cached
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun r => (w.2 (progPt S (simPub S Yh r cb) μ w.1.2.2.2)).isSome) _ fun r _ hnc => ?_).trans ?_
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hf => ?_
    have := (prepTail_res S h A _ μ w.1 _ _ z hz).1
    rw [hf] at this
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnc
    simp [progOk, hnc] at this
  · have j : Fin π := ⟨0, hπ⟩
    calc Pr{let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)}[
          (w.2 (progPt S (simPub S Yh r cb) μ w.1.2.2.2)).isSome]
        ≤ Pr{let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)}[(r j).1 ∈ badA S Yh cb j w.2] :=
          prEvent_mono_of_support _ _ _ fun r _ hr => progPt_cached_badA S Yh r cb μ _ j w.2 hr
      _ = Pr{let a ← ($ᵗ F : ProbComp F)}[a ∈ badA S Yh cb j w.2] := by
          rw [prEvent_uniform_pi_apply j (fun x : F × F × F × F => x.1 ∈ badA S Yh cb j w.2),
            prEvent_uniform_fst]
      _ ≤ ((badA S Yh cb j w.2).encard : ℝ≥0∞) / Fintype.card F := prEvent_uniform_mem_le _
      _ ≤ ((csize c₀ + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F := by
          refine ENNReal.div_le_div_right ?_ _
          exact_mod_cast (badA_encard_le S hgi Yh cb j w.2).trans
            (lazyP_csize_le _ (qA + 2) (prepPre_noProg h A σ Kh)
                (prepPre_bound h A hA σ Kh) c₀ w hw)

omit [Inhabited F] in
theorem prepLazy_eq (σ : A.St) (Yh : G) (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    prepLazy S h A σ Yh c₀ =
      (($ᵗ (Fin π → F × F × F × F) : ProbComp _) >>= fun r => ($ᵗ (Fin π → F) : ProbComp _) >>=
        fun cb => (do
          let Kh ← ($ᵗ F : ProbComp F)
          let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
          let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
            (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
          pure (Kh, μ, w)) >>= fun y =>
        (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepTail S h A (simPub S Yh r cb) y.2.1 y.2.2.1
            (progOk y.2.2.2 (progPt S (simPub S Yh r cb) y.2.1 y.2.2.1.2.2.2, y.1)))).run
          (progC y.2.2.2 (progPt S (simPub S Yh r cb) y.2.1 y.2.2.1.2.2.2, y.1))) := by
  simp only [prepLazy, lazyP_prepCompP_run, bind_assoc, pure_bind]

omit [Inhabited F] in
/-- The honest value `Kh` is among the `H₃` answers after the prefix, except with probability
`(|c₀| + qA + 2) / |F|`. -/
theorem kh_hit_le [Fintype F] {qA : ℕ} (hA : A.Bounded qA) (σ : A.St)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    Pr{let y ← (do
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
        pure (Kh, μ, w))}[y.1 ∈ valsP IsTP c₀ ∨ HitT IsTP {y.1} c₀ y.2.2.2] ≤
      ((csize c₀ + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F := by
  classical
  refine (prEvent_or_le _ _ _).trans ?_
  have h1 : Pr{let y ← (do
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
        pure (Kh, μ, w))}[y.1 ∈ valsP IsTP c₀] ≤ (csize c₀ : ℝ≥0∞) / Fintype.card F := by
    refine (prEvent_bind_le_prEvent_of_support _ _ (fun Kh => Kh ∈ valsP IsTP c₀) _
      fun Kh _ hK => prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hy' => ?_).trans ?_
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
      obtain ⟨μ, -, w, -, rfl⟩ := hy
      exact hK hy'
    · exact (prEvent_uniform_mem_le _).trans
        (ENNReal.div_le_div_right (by exact_mod_cast valsP_encard_le IsTP c₀) _)
  have h2 : Pr{let y ← (do
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
        pure (Kh, μ, w))}[HitT IsTP {y.1} c₀ y.2.2.2] ≤
      (qA + 2 : ℕ) * ((1 : ℝ≥0∞) / Fintype.card F) := by
    refine prEvent_bind_le_of_forall_le _ _ _ fun Kh => prEvent_bind_le_of_forall_le _ _ _
      fun μ => ?_
    simp only [bind_pure_comp, prEvent_map]
    refine (lazyP_hit_le IsTP {Kh} _ (prepPre_noProg h A σ Kh) _ (prepPre_bound h A hA σ Kh)
      c₀).trans (le_of_eq ?_)
    simp
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [mul_one_div, ENNReal.div_add_div_same]
  congr 1
  push_cast; ring

omit [Inhabited F] in
/-- **No `H₃` collision appears in a batch**, except with small probability. -/
theorem prep_collTP_le [Fintype F] {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (Yh : G)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) (hc : ¬CollTP c₀) :
    Pr{let z ← prepLazy S h A σ Yh c₀}[CollTP z.2] ≤
      (qA + 2 : ℕ) * collW (R := F) (csize c₀ + (qA + 2 : ℕ) * 1) +
        ((csize c₀ + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F +
        (qA + (d + 1) * 2 : ℕ) * collW (R := F)
          (csize c₀ + (qA + 2 : ℕ) + 1 + (qA + (d + 1) * 2 : ℕ) * 1) := by
  classical
  rw [prepLazy_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun r => prEvent_bind_le_of_forall_le _ _ _ fun cb => ?_
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun y => CollTP (progC y.2.2.2 (progPt S (simPub S Yh r cb) y.2.1 y.2.2.1.2.2.2, y.1))) _
    (ε := (qA + (d + 1) * 2 : ℕ) * collW (R := F)
      (csize c₀ + (qA + 2 : ℕ) + 1 + (qA + (d + 1) * 2 : ℕ) * 1))
    fun y hy hny => ?_).trans ?_
  · -- the tail from a collision-free cache
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨Kh, -, μ, -, w, hw, rfl⟩ := hy
    refine (lazyP_collP_le IsTP _ (noProg_prepTail S h A _ _ _ _) _
        (prepTail_bound S h A hA _ _ _ _)
      _ hny).trans ?_
    gcongr
    refine collW_mono (add_le_add ?_ le_rfl)
    have hp : ∀ (c : (HSpec d π F G Ctx M).QueryCache) (pr : HDom d π F G Ctx M × F),
        csize (progC c pr) ≤ csize c + 1 := fun c pr => by
      cases hx : c pr.1 with
      | some w => rw [progC_of_some hx]; exact le_self_add
      | none => rw [progC_of_none hx]; exact csize_cacheQuery_le _ _ _
    refine (hp _ _).trans (add_le_add ?_ le_rfl)
    exact lazyP_csize_le _ (qA + 2) (prepPre_noProg h A σ Kh) (prepPre_bound h A hA σ Kh) c₀ w hw
  · refine add_le_add ?_ le_rfl
    -- a collision before the tail: in the prefix, or by programming the honest value `Kh`
    refine (prEvent_mono_of_support _ _ (fun y => CollTP y.2.2.2 ∨
      (y.1 ∈ valsP IsTP c₀ ∨ HitT IsTP {y.1} c₀ y.2.2.2)) fun y hy hcol => ?_).trans
      ((prEvent_or_le _ _ _).trans (add_le_add ?_ (kh_hit_le h A hA σ c₀)))
    · by_cases h1 : CollTP y.2.2.2
      · exact Or.inl h1
      · right
        obtain ⟨-, -, hv⟩ := collP_progC h1 _ _ hcol
        obtain ⟨x, hx, hxv⟩ := hv
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨Kh, -, μ, -, w, hw, rfl⟩ := hy
        cases h0 : c₀ x with
        | some v =>
          left
          refine ⟨x, hx, ?_⟩
          have e := lazyP_cache_mono _ c₀ w hw h0
          rw [hxv] at e
          rw [h0]; exact e.symm
        | none => right; exact ⟨x, hx, h0, _, hxv, rfl⟩
    · refine prEvent_bind_le_of_forall_le _ _ _ fun Kh => prEvent_bind_le_of_forall_le _ _ _
        fun μ => ?_
      simp only [bind_pure_comp, prEvent_map]
      exact lazyP_collP_le IsTP _ (prepPre_noProg h A σ Kh) _ (prepPre_bound h A hA σ Kh) c₀ hc

/-- The `h`-th entries of the cached `H₃(K₁, …, Kₙ)` points. -/
def KV (c₀ : (HSpec d π F G Ctx M).QueryCache) : Set F :=
  {K | ∃ Ks : Fin (d + 1) → F, (c₀ (.phi Ks)).isSome ∧ Ks h = K}

/-- The `Φ` of the cached `H₄` points. -/
def FV (c₀ : (HSpec d π F G Ctx M).QueryCache) : Set F :=
  {Φ | ∃ l, (c₀ (.four l Φ)).isSome}

/-- The `H₃(K₁, …, Kₙ)` points. -/
def IsPhi : HDom d π F G Ctx M → Prop
  | .phi _ => True
  | _ => False

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem KV_encard_le (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    (KV (π := π) (Ctx := Ctx) (M := M) h c₀).encard ≤ csize c₀ := by
  classical
  let f : HDom d π F G Ctx M → F := fun x => match x with
    | .phi Ks => Ks h
    | _ => 0
  have : KV h c₀ ⊆ f '' {x | (c₀ x).isSome} := by
    rintro K ⟨Ks, hKs, rfl⟩
    exact ⟨.phi Ks, hKs, rfl⟩
  exact (Set.encard_le_encard this).trans (Set.encard_image_le _ _)

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem FV_encard_le (c₀ : (HSpec d π F G Ctx M).QueryCache) : (FV c₀).encard ≤ csize c₀ := by
  classical
  let f : HDom d π F G Ctx M → F := fun x => match x with
    | .four _ Φ => Φ
    | _ => 0
  have : FV c₀ ⊆ f '' {x | (c₀ x).isSome} := by
    rintro Φ ⟨l, hl⟩
    exact ⟨.four l Φ, hl, rfl⟩
  exact (Set.encard_le_encard this).trans (Set.encard_image_le _ _)

omit [Inhabited F] in
/-- **No corrupted target was cached before the batch**, except with small probability. -/
theorem prep_target_le [Fintype F] {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (Yh : G)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    Pr{let z ← prepLazy S h A σ Yh c₀}[∃ l, l ≠ h ∧ (c₀ (.four l z.1.Φ)).isSome] ≤
      ((csize c₀ : ℝ≥0∞) + (qA + 2 : ℕ) * csize c₀) / Fintype.card F := by
  classical
  rw [prepLazy_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun r => prEvent_bind_le_of_forall_le _ _ _ fun cb => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun y => y.1 ∈ KV h c₀ ∨ HitT IsPhi (FV c₀) c₀ y.2.2.2) _ fun y hy hny => ?_).trans ?_
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨l, hl, hc⟩ => hny ?_
    rw [(prepTail_res S h A _ _ _ _ _ z hz).2] at hc
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨Kh, -, μ, -, w, hw, rfl⟩ := hy
    obtain ⟨hphi, hKs⟩ := prepPre_res h A σ Kh c₀ w hw
    cases h0 : c₀ (.phi w.1.2.1) with
    | some v => exact Or.inl ⟨w.1.2.1, by simp [h0], hKs⟩
    | none => exact Or.inr ⟨.phi w.1.2.1, by simp [IsPhi], h0, _, hphi, l, hc⟩
  · refine (prEvent_or_le _ _ _).trans ?_
    have h1 : Pr{let y ← (do
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
        pure (Kh, μ, w))}[y.1 ∈ KV h c₀] ≤ (csize c₀ : ℝ≥0∞) / Fintype.card F := by
      refine (prEvent_bind_le_prEvent_of_support _ _ (fun Kh => Kh ∈ KV h c₀) _
        fun Kh _ hK => prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hy' => ?_).trans ?_
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨μ, -, w, -, rfl⟩ := hy
        exact hK hy'
      · exact (prEvent_uniform_mem_le _).trans
          (ENNReal.div_le_div_right (by exact_mod_cast KV_encard_le h c₀) _)
    have h2 : Pr{let y ← (do
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let w ← (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
          (prepPre (Ctx := Ctx) h A σ Kh)).run c₀
        pure (Kh, μ, w))}[HitT IsPhi (FV c₀) c₀ y.2.2.2] ≤
        (qA + 2 : ℕ) * ((csize c₀ : ℝ≥0∞) / Fintype.card F) := by
      refine prEvent_bind_le_of_forall_le _ _ _ fun Kh => prEvent_bind_le_of_forall_le _ _ _
        fun μ => ?_
      simp only [bind_pure_comp, prEvent_map]
      refine (lazyP_hit_le IsPhi (FV c₀) _ (prepPre_noProg h A σ Kh) _
        (prepPre_bound h A hA σ Kh) c₀).trans ?_
      gcongr
      exact_mod_cast FV_encard_le c₀
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← mul_div_assoc, ENNReal.div_add_div_same]

/-! ## Accepted batches have valid, logged proofs -/

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
/-- A seeded hash query caches its answer. -/
theorem seedRO_bro_caches (x : HDom d π F G Ctx M) (st : SeedState (HDom d π F G Ctx M) F) :
    ∀ z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (bro (π := π) (Ctx := Ctx) (M := M) x)).run st), z.2.1 x = some z.1 := by
  intro z hz
  have e : (simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (bro (π := π) (Ctx := Ctx) (M := M) x)).run st = (seedRO (.inl x)).run st := by
    simp [bro]
  rw [e] at hz
  cases hx : st.1 x with
  | some v =>
    rw [seedRO_run_some hx] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hx
  | none =>
    cases hs : st.2.1 with
    | cons v rest =>
      rw [seedRO_run_cons hx v rest hs] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp
    | nil =>
      rw [seedRO_run_nil hx hs] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      simp

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
/-- In a seeded run of `L.allM f` that returns `true`, `P b` holds of the final cache for every
`b ∈ L`, provided every run of `f b` that returns `true` establishes `P b` and `P b` is kept when
the cache grows. -/
theorem allM_seedRO_true {β : Type} (f : β → OracleComp (PSpec (HDom d π F G Ctx M) F) Bool)
    (P : β → (HSpec d π F G Ctx M).QueryCache → Prop)
    (hP : ∀ b st, ∀ z ∈
        support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F)) (f b)).run st),
      z.1 = true → P b z.2.1)
    (hmono : ∀ b c c', c ≤ c' → P b c → P b c') :
    ∀ (L : List β) (st : SeedState (HDom d π F G Ctx M) F),
      ∀ z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F)) (L.allM f)).run st),
        z.1 = true → ∀ b ∈ L, P b z.2.1
  | [], st, z, hz, _, b, hb => by simp at hb
  | b₀ :: L, st, z, hz, hz1, b, hb => by
    simp only [List.allM, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    cases hw1 : w.1 with
    | false =>
      rw [hw1] at hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp at hz1
    | true =>
      rw [hw1] at hz
      simp only at hz
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hmono _ _ _ (seedRO_cache_mono _ _ z hz) (hP _ _ w hw hw1)
      · exact allM_seedRO_true f P hP hmono L w.2 z hz hz1 b hb'

omit [Inhabited F] in
/-- **An accepted verification cached every proof check.** -/
theorem prepVerify_ok (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (Φ : F)
    (Ks : Fin (d + 1) → F) (st : SeedState (HDom d π F G Ctx M) F) :
    ∀ z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (prepVerify (Ctx := Ctx) (M := M) S h LJ Φ Ks)).run st), z.1 = true →
      ∀ l ∈ others h, ∃ c, z.2.1 (.four l Φ) = some c ∧
        z.2.1 (recPt (Ctx := Ctx) (M := M) S LJ l c) = some (Ks l) := by
  unfold prepVerify
  refine allM_seedRO_true _ (fun l c => ∃ v, c (.four l Φ) = some v ∧
    c (recPt (Ctx := Ctx) (M := M) S LJ l v) = some (Ks l)) (fun l st z hz hz1 => ?_)
    (fun l c c' hle ⟨v, h1, h2⟩ => ⟨v, hle h1, hle h2⟩) _ st
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
  simp only [decide_eq_true_eq] at hz1
  refine ⟨w₁.1, seedRO_cache_mono _ _ w₂ hw₂ (seedRO_bro_caches _ _ w₁ hw₁), ?_⟩
  rw [← hz1.2]
  exact seedRO_bro_caches _ _ w₂ hw₂

theorem idxOf?_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) :
    ∃ s < l.length, l.idxOf? x = some s := by
  cases hs : l.idxOf? x with
  | none => exact absurd h (List.idxOf?_eq_none_iff.mp hs)
  | some s => exact ⟨s, (List.idxOf?_eq_some_iff.mp hs).1, rfl⟩

omit [Inhabited F] in
theorem prepPre_seed_res (σ : A.St) (Kh : F) (st : SeedState (HDom d π F G Ctx M) F) :
    ∀ w ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (prepPre (Ctx := Ctx) h A σ Kh)).run st),
      w.2.1 (.phi w.1.2.1) = some w.1.2.2.1 ∧ w.2.1 (.four h w.1.2.2.1) = some w.1.2.2.2 := by
  intro w hw
  unfold prepPre at hw
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨a, -, b, hb, e, he, rfl⟩ := hw
  exact ⟨seedRO_cache_mono _ _ e he (seedRO_bro_caches _ _ b hb), seedRO_bro_caches _ _ e he⟩

omit [Inhabited F] in
/-- **An accepted batch has valid proofs with logged targets** (for targets not cached
before). -/
theorem prep_valid_logged (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F)
    {Qb : ℕ} (hQ : (prepCompP S h A σ hpub Kh μ).IsQueryBoundP roQuery Qb)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) (u : List F)
    (z : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F)
    (hz : z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (prepCompP S h A σ hpub Kh μ)).run (c₀, u, [])))
    (hok : z.1.ok = true) (l : Fin (d + 1)) (hl : l ≠ h) (hfresh : c₀ (.four l z.1.Φ) = none) :
    ValidObs (prepTgt A) (prepValid S h A) l (seedObs z) ∧
      ∃ s < Qb, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs z) = some s := by
  have hz' := hz
  rw [prepCompP_eq] at hz'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz'
  obtain ⟨w₁, hw₁, w₂, hw₂, hz'⟩ := hz'
  rw [show simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (bprog (π := π) (Ctx := Ctx) (M := M) (progPt S hpub μ w₁.1.2.2.2) Kh) =
      seedRO (.inr (progPt S hpub μ w₁.1.2.2.2, Kh)) by simp [bprog], seedRO_run_prog] at hw₂
  simp only [support_pure, Set.mem_singleton_iff] at hw₂
  subst hw₂
  unfold prepTail at hz'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
  obtain ⟨w₃, hw₃, w₄, hw₄, rfl⟩ := hz'
  obtain ⟨hphi, hfour⟩ := prepPre_seed_res h A σ Kh _ w₁ hw₁
  have m1 : w₁.2.1 ≤ w₄.2.1 :=
    (progC_mono _ _).trans ((seedRO_cache_mono _ _ w₃ hw₃).trans (seedRO_cache_mono _ _ w₄ hw₄))
  obtain ⟨c, hc1, hc2⟩ := prepVerify_ok S h _ _ _ _ w₄ hw₄ hok l (by simp [others, hl])
  refine ⟨⟨c, hc1, m1 hphi, m1 hfour, hc2⟩, ?_⟩
  -- the target was logged
  rcases prepCompP_seed_prov S h A _ _ _ _ _ _ hz _ _ hc1 with h0 | ⟨i, hi, hix⟩ | ⟨hpt, -⟩
  · rw [hfresh] at h0; cases h0
  · have hmem : HDom.four l w₁.1.2.2.1 ∈ w₄.2.2.2 := by
      rw [← hix]; exact List.getElem_mem hi
    obtain ⟨s, hs, hidx⟩ := idxOf?_of_mem hmem
    refine ⟨s, lt_of_lt_of_le hs ?_, hidx⟩
    have := seedRO_log_length_le _ hQ _ _ hz
    simpa using this
  · simp [progPt] at hpt

/-! ## One batch of the extraction game -/

omit [Inhabited F] in
/-- The main run of the batch extraction is a lazy run. -/
theorem prepExtract_main (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    (fun x => (x.1.1, x.1.2.1)) <$> prepExtract S h A σ hpub Kh μ c₀ Q N =ᵈ
      (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F)) (prepCompP S h A σ hpub Kh μ)).run
          c₀ := by
  refine EvalDistEq.trans ?_ (seeded_lazy (prepCompP S h A σ hpub Kh μ) Q c₀)
  let : MeasurableSpace (PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [prepExtract, map_bind, map_pure]
  refine evalDist_bind_congr_of_support _ _ _ fun u _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  exact OracleComp.evalDist_bind_const _ _

/-- The per-batch probability of a new bad event in the extraction game. -/
noncomputable def prepBadW [Fintype F] (qA : ℕ) (m : ℕ∞) : ℝ≥0∞ :=
  ((m + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F +
    ((qA + 2 : ℕ) * collW (R := F) (m + (qA + 2 : ℕ) * 1) +
      ((m + (qA + 2 : ℕ) : ℕ∞) : ℝ≥0∞) / Fintype.card F +
      (qA + (d + 1) * 2 : ℕ) * collW (R := F) (m + (qA + 2 : ℕ) + 1 + (qA + (d + 1) * 2 : ℕ) * 1)) +
    ((m : ℝ≥0∞) + (qA + 2 : ℕ) * m) / Fintype.card F +
    d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) +
      N * (Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹))

/-- **One batch of the extraction game** creates an extraction failure, a programming failure or
an `H₃` collision with probability at most `prepBadW`. -/
theorem extPrep_bad_le [Fintype F] (hπ : 0 < π) (hgi : Function.Injective fun x : F => x • S.g)
    {qA : ℕ} (hA : A.Bounded qA) (hQ : 2 * qA + 2 * d + 4 ≤ Q) (σ : A.St)
    (st : EState d π F G Ctx M) (hc : ¬CollTP st.1.1.1.1) (hf : st.2.fail = false)
    (hb : st.1.2.badP = false) :
    Pr{let z ← extPrep S h A Q N σ st}[z.2.2.fail = true ∨ z.2.1.2.badP = true ∨
        CollTP z.2.1.1.1.1] ≤ prepBadW (F := F) (d := d) Q N qA (csize st.1.1.1.1) := by
  classical
  set c₀ := st.1.1.1.1
  set Yh := st.1.1.1.2.Yh
  have hQb : ∀ (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F),
      (prepCompP S h A σ hpub Kh μ).IsQueryBoundP roQuery Q := fun hpub Kh μ =>
    (prepCompP_bound S h A hA σ hpub Kh μ).mono (by omega)
  -- the bad event in terms of the extraction's result
  let E1 : PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache → Prop := fun y =>
    y.1.fresh = false ∨ CollTP y.2 ∨ ∃ l, l ≠ h ∧ (c₀ (.four l y.1.Φ)).isSome
  let E2 : PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F) → Prop := fun x =>
    (∀ l, l ≠ h → ValidObs (prepTgt A) (prepValid S h A) l x.1 ∧
      ∃ s < Q, posOf (prepTgt (Ctx := Ctx) (M := M) A) l x.1 = some s) ∧
      x.1.1.fresh = true ∧ ¬CollTP x.1.2.1 ∧ x.2 = none
  have hsplit : Pr{let z ← extPrep S h A Q N σ st}[z.2.2.fail = true ∨ z.2.1.2.badP = true ∨
        CollTP z.2.1.1.1.1] ≤
      Pr{let y ← prepLazy S h A σ Yh c₀}[E1 y] +
        d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) +
          N * (Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
    rw [extPrep_eq]
    -- the event, read on the extraction's result
    have hmono : ∀ (r : Fin π → F × F × F × F) (cb : Fin π → F) (Kh : F) (μ : Fin π → F × F),
        ∀ x ∈ support (prepExtract S h A σ (simPub S Yh r cb) Kh μ c₀ Q N),
          ∀ z ∈ support (pure (prepFinish S h A st r cb x) :
            ProbComp ((A.St × Bool) × EState d π F G Ctx M)),
          (z.2.2.fail = true ∨ z.2.1.2.badP = true ∨ CollTP z.2.1.1.1.1) →
            E1 (x.1.1, x.1.2.1) ∨ E2 x := by
      intro r cb Kh μ x hx z hz hbad
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [prepFinish, hf, hb, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at hbad
      by_cases h1 : E1 (x.1.1, x.1.2.1)
      · exact Or.inl h1
      · right
        simp only [E1, not_or, not_exists, not_and, Bool.not_eq_true,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1
        obtain ⟨hfr, hcol, htgt⟩ := h1
        rcases hbad with ⟨hok, hnone⟩ | hbad | hbad
        · simp only [prepExtract, mem_support_bind_iff, support_map, Set.mem_image,
            support_pure, Set.mem_singleton_iff] at hx
          obtain ⟨u, -, zz, ⟨zr, hzr, rfl⟩, es, -, rfl⟩ := hx
          refine ⟨fun l hl => prep_valid_logged S h A σ _ Kh μ (hQb _ Kh μ) c₀ u zr hzr hok l hl
            (htgt l hl), ?_, hcol, hnone⟩
          simpa [hfr] using hfr
        · simp [hfr] at hbad
        · exact absurd hbad hcol
    let D : ProbComp ((Fin π → F × F × F × F) × (Fin π → F) × F × (Fin π → F × F) ×
        (PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F))) := do
      let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
      let cb ← ($ᵗ (Fin π → F) : ProbComp _)
      let Kh ← ($ᵗ F : ProbComp F)
      let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
      let x ← prepExtract S h A σ (simPub S Yh r cb) Kh μ c₀ Q N
      pure (r, cb, Kh, μ, x)
    have eC : (do
        let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
        let cb ← ($ᵗ (Fin π → F) : ProbComp _)
        let Kh ← ($ᵗ F : ProbComp F)
        let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
        let x ← prepExtract S h A σ (simPub S Yh r cb) Kh μ c₀ Q N
        pure (prepFinish S h A st r cb x)) =
        D >>= fun t => pure (prepFinish S h A st t.1 t.2.1 t.2.2.2.2) := by
      simp only [D, bind_assoc, pure_bind]
    rw [eC]
    refine (prEvent_bind_le_prEvent_of_support _ _ (fun t => E1 (t.2.2.2.2.1.1, t.2.2.2.2.1.2.1) ∨
      E2 t.2.2.2.2) _ fun t ht hnt => prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad =>
        hnt ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
    · simp only [D, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := ht
      exact hmono r cb Kh μ x hx z hz hbad
    · -- the main run is the lazy batch
      have e1 : (fun t => (t.2.2.2.2.1.1, t.2.2.2.2.1.2.1)) <$> D =ᵈ prepLazy S h A σ Yh c₀ := by
        simp only [D, map_bind, map_pure, prepLazy]
        refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun cb =>
          EvalDistEq.bind_right _ fun Kh => EvalDistEq.bind_right _ fun μ => ?_
        have := prepExtract_main S h A Q N σ (simPub S Yh r cb) Kh μ c₀
        simpa [map_eq_bind_pure_comp] using this
      rw [← e1.prEvent_eq, prEvent_map]
    · simp only [D]
      refine prEvent_bind_le_of_forall_le _ _ _ fun r =>
        prEvent_bind_le_of_forall_le _ _ _ fun cb =>
        prEvent_bind_le_of_forall_le _ _ _ fun Kh => prEvent_bind_le_of_forall_le _ _ _ fun μ => ?_
      simp only [bind_pure_comp, prEvent_map]
      exact prepExtract_fail_le S h A σ _ Kh μ c₀ Q N (hQb _ Kh μ)
  refine hsplit.trans (add_le_add ?_ le_rfl)
  refine (prEvent_or_le _ _ _).trans ?_
  rw [add_assoc]
  refine add_le_add (prep_fresh_le S h A hπ hgi hA σ Yh c₀) ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add (prep_collTP_le S h A hA σ Yh c₀ hc)
    (prep_target_le S h A hA σ Yh c₀))

end Frost.ROM.Interactive
