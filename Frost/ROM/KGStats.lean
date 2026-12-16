import Frost.ROM.PrepStats

/-!
  # Statistics of the KeyGen block (R6)

  `extKG_bad_le`: from the initial state, the KeyGen block of the extraction game creates an
  extraction failure or an `H₃` collision with probability at most
  `(qA + d + 1) · collW (1 + qA + d + 1) + d · Q (1/(N+1) + N/|F|)`.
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

omit [Inhabited F] in
/-- **An accepted KeyGen verification cached every proof check.** -/
theorem kgVerify_ok (bc : Fin (d + 1) → Round1Msg (d + 1) F G)
    (st : SeedState (HDom d π F G Ctx M) F) :
    ∀ z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (kgVerify (π := π) (Ctx := Ctx) (M := M) S h bc)).run st), z.1 = true →
      ∀ l ∈ others h, ∃ c, z.2.1 (kgPt (π := π) (M := M) S bc l) = some c ∧ kgOk S bc l c := by
  unfold kgVerify
  refine allM_seedRO_true _ (fun l c => ∃ v, c (kgPt (π := π) (M := M) S bc l) = some v ∧
    kgOk S bc l v) (fun l st z hz hz1 => ?_) (fun l c c' hle ⟨v, h1, h2⟩ => ⟨v, hle h1, h2⟩) _ st
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₁, hw₁, rfl⟩ := hz
  simp only [decide_eq_true_eq] at hz1
  exact ⟨w₁.1, seedRO_bro_caches _ _ w₁ hw₁, hz1⟩

omit [Inhabited F] in
/-- **An accepted KeyGen round has valid proofs with logged targets** (for targets not cached
before). -/
theorem kg_valid_logged (hb : Round1Msg (d + 1) F G) {Qb : ℕ}
    (hQ : (kgComp S h A hb).IsQueryBoundP roQuery Qb) (c₁ : (HSpec d π F G Ctx M).QueryCache)
    (u : List F) (z : KGRes A × SeedState (HDom d π F G Ctx M) F)
    (hz : z ∈ support ((simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (kgComp S h A hb)).run (c₁, u, [])))
    (hok : z.1.2.2 = true) (l : Fin (d + 1)) (hl : l ≠ h) (hfresh : c₁ (kgTgt S A l z.1) = none) :
    ValidObs (kgTgt S A) (kgValid S A) l (seedObs z) ∧
      ∃ s < Qb, posOf (kgTgt S A) l (seedObs z) = some s := by
  have hz' := hz
  unfold kgComp at hz'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz'
  obtain ⟨c, hc1, hc2⟩ := kgVerify_ok S h _ _ w₂ hw₂ hok l (by simp [others, hl])
  refine ⟨⟨c, hc1, hc2⟩, ?_⟩
  have hnp : NoProg (kgComp S h A hb) := NoProg.bind (noProg_bstage _) fun _ =>
    NoProg.bind (noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _)
      fun _ => NoProg.pure _
  rcases seedRO_cache_noProg _ hnp _ _ hz _ _ hc1 with h0 | ⟨i, -, hi, hix⟩
  · exact absurd h0 (by simp [kgTgt] at hfresh; simp [hfresh])
  · have hmem : kgPt (π := π) (M := M) S w₁.1.2 l ∈ w₂.2.2.2 := by
      rw [← hix]; exact List.getElem_mem hi
    obtain ⟨s, hs, hidx⟩ := idxOf?_of_mem hmem
    refine ⟨s, lt_of_lt_of_le hs ?_, hidx⟩
    have := seedRO_log_length_le _ hQ _ _ hz
    simpa using this

omit [Inhabited F] in
/-- The main run of the KeyGen extraction is a lazy run. -/
theorem kgExtract_main (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G) :
    (fun x => (x.1.1, x.1.2.1)) <$> kgExtract S h A c₁ hb Q N =ᵈ
      (simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F)) (kgComp S h A hb)).run c₁ := by
  refine EvalDistEq.trans ?_ (seeded_lazy (kgComp S h A hb) Q c₁)
  let : MeasurableSpace (KGRes A × (HSpec d π F G Ctx M).QueryCache) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [kgExtract, map_bind, map_pure]
  refine evalDist_bind_congr_of_support _ _ _ fun u _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  exact OracleComp.evalDist_bind_const _ _

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
/-- One hash query from the empty cache. -/
theorem ro_empty (x : HDom d π F G Ctx M) :
    ∀ z ∈ support (((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run ∅),
      z.2 = (∅ : (HSpec d π F G Ctx M).QueryCache).cacheQuery x z.1 := by
  intro z hz
  rw [QueryImpl.withCaching_run_none _ (by simp)] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨v, -, rfl⟩ := hz
  rfl

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
theorem not_collTP_single (x : HDom d π F G Ctx M) (hx : ¬IsTP x) (v : F) :
    ¬CollTP ((∅ : (HSpec d π F G Ctx M).QueryCache).cacheQuery x v) := by
  rintro ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩
  by_cases hyx : y = x
  · exact hx (hyx ▸ hy)
  · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw; simp at hyw

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The empty cache has no cached points. -/
theorem csize_empty : csize (∅ : (HSpec d π F G Ctx M).QueryCache) = 0 := by
  simp [csize]

/-- The KeyGen-block bound. -/
noncomputable def kgBadW [Fintype F] (qA : ℕ) : ℝ≥0∞ :=
  (qA + (d + 1) : ℕ) * collW (R := F) (1 + (qA + (d + 1) : ℕ) * 1) +
    d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹))

omit [Inhabited F] in
/-- **The KeyGen block** creates an extraction failure, a programming failure or an `H₃`
collision with probability at most `kgBadW`. -/
theorem extKG_bad_le [Fintype F] {qA : ℕ} (hA : A.Bounded qA) (hQ : qA + d + 1 ≤ Q) :
    Pr{let z ← extKG S h A Q N EState.init}[z.2.2.fail = true ∨ z.2.1.2.badP = true ∨
        CollTP z.2.1.1.1.1] ≤ kgBadW (F := F) (d := d) Q N qA := by
  classical
  have hQb : ∀ hb : Round1Msg (d + 1) F G, (kgComp S h A hb).IsQueryBoundP roQuery Q :=
    fun hb => (kgComp_bound S h A hA hb).mono (by omega)
  rw [extKG_eq]
  let D : ProbComp ((Fin (d + 1) → F) × F × (F × (HSpec d π F G Ctx M).QueryCache) ×
      (Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F))) := do
    let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
    let k ← ($ᵗ F : ProbComp F)
    let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
      (.kg h S.ctx (a 0 • S.g) (k • S.g))).run (EState.init (d := d) (π := π) (F := F) (G := G)
        (Ctx := Ctx) (M := M)).1.1.1.1
    let x ← kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N
    pure (a, k, zc, x)
  have eC : (do
      let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let k ← ($ᵗ F : ProbComp F)
      let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
        (.kg h S.ctx (a 0 • S.g) (k • S.g))).run (EState.init (d := d) (π := π) (F := F) (G := G)
          (Ctx := Ctx) (M := M)).1.1.1.1
      let x ← kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N
      pure (kgFinish S h A EState.init (kgHs (EState.init (d := d) (π := π) (F := F) (G := G)
        (Ctx := Ctx) (M := M)).1.1.1.2 a (kgMsg S a k zc.1)) x)) =
      D >>= fun t => pure (kgFinish S h A EState.init
        (kgHs (EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)).1.1.1.2
          t.1 (kgMsg S t.1 t.2.1 t.2.2.1.1)) t.2.2.2) := by
    simp only [D, bind_assoc, pure_bind]
  rw [eC]
  -- the events on the extraction's result
  let E2 : Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F) → Prop := fun x =>
    (∀ l, l ≠ h → ValidObs (kgTgt S A) (kgValid S A) l x.1 ∧
      ∃ s < Q, posOf (kgTgt S A) l x.1 = some s) ∧ x.2 = none
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun t => E2 t.2.2.2 ∨ CollTP t.2.2.2.1.2.1) _
    fun t ht hnt => prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => hnt ?_).trans
    ((prEvent_or_le _ _ _).trans ?_)
  · simp only [D, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, -, k, -, zc, hzc, x, hx, rfl⟩ := ht
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [kgFinish, EState.init, ExtRec.init, PState.init, Bool.false_eq_true, ite_false,
      Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, false_or] at hbad
    rcases hbad with ⟨hacc, hnone⟩ | hcol
    · left
      refine ⟨fun l hl => ?_, hnone⟩
      simp only [kgExtract, mem_support_bind_iff, support_map, Set.mem_image, support_pure,
        Set.mem_singleton_iff] at hx
      obtain ⟨u, -, zz, ⟨zr, hzr, rfl⟩, es, -, rfl⟩ := hx
      refine kg_valid_logged S h A _ (hQb _) _ u zr hzr hacc l hl ?_
      rw [ro_empty _ zc hzc, QueryCache.cacheQuery_of_ne _ _ (by simp [kgTgt, kgPt, hl])]
      rfl
    · exact Or.inr hcol
  · rw [kgBadW, add_comm]
    refine add_le_add ?_ ?_
    · simp only [D]
      refine prEvent_bind_le_of_forall_le _ _ _ fun a => prEvent_bind_le_of_forall_le _ _ _ fun k =>
        prEvent_bind_le_of_forall_le_of_support _ _ _ fun zc hzc => ?_
      simp only [bind_pure_comp, prEvent_map]
      have e := kgExtract_main S h A Q N zc.2 (kgMsg S a k zc.1)
      rw [show Pr{let y ← kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N}[CollTP y.1.2.1] =
          Pr{let y ← (fun x => (x.1.1, x.1.2.1)) <$> kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N}[
            CollTP y.2] by rw [prEvent_map], e.prEvent_eq]
      have hnp : NoProg (kgComp S h A (kgMsg S a k zc.1)) := NoProg.bind (noProg_bstage _) fun _ =>
        NoProg.bind (noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _)
          fun _ => NoProg.pure _
      have hz₁ := ro_empty _ zc (by simpa [EState.init, PState.init, XState.init] using hzc)
      refine (lazyP_collP_le IsTP _ hnp _ (kgComp_bound S h A hA _) zc.2 ?_).trans ?_
      · rw [hz₁]; exact not_collTP_single _ (by simp [IsTP]) _
      · gcongr
        refine collW_mono (add_le_add ?_ le_rfl)
        rw [hz₁]
        exact (csize_cacheQuery_le _ _ _).trans (by rw [csize_empty]; simp)
    · simp only [D]
      refine prEvent_bind_le_of_forall_le _ _ _ fun a => prEvent_bind_le_of_forall_le _ _ _ fun k =>
        prEvent_bind_le_of_forall_le _ _ _ fun zc => ?_
      simp only [bind_pure_comp, prEvent_map]
      exact kgExtract_fail_le S h A zc.2 _ Q N

end Frost.ROM.Interactive
