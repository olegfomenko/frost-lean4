import Frost.ROM.CDHGame

/-!
  # Frames and cache growth for the CDH games (R6)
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

/-! ## Cache growth of a step -/

/-- The per-step cache growth of the `ω`-game and of the CDH games. -/
def KW (qA : ℕ) : ℕ := (2 * qA + 2 * d + 5) + (qA + d + 2) + (2 * qA + 3) * (2 * d + 5)

theorem prepExtract0_csize {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (hpub : Fin π → PubTuple G)
    (Kh : F) (μ : Fin π → F × F) (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    ∀ x ∈ support (prepExtract0 S h A σ hpub Kh μ c₀ Q N),
      csize x.1.2.1 ≤ csize c₀ + (2 * qA + 2 * d + 5 : ℕ) := by
  intro x hx
  rw [← support_eq_of_evalDistEq (prepExtract_eq0 S h A σ hpub Kh μ c₀ Q N)] at hx
  exact prepExtract_csize S h A Q N hA σ hpub Kh μ c₀ x hx

theorem kgExtract0_csize {qA : ℕ} (hA : A.Bounded qA) (c₁ : (HSpec d π F G Ctx M).QueryCache)
    (hb : Round1Msg (d + 1) F G) :
    ∀ x ∈ support (kgExtract0 S h A c₁ hb Q N), csize x.1.2.1 ≤ csize c₁ + (qA + (d + 1) : ℕ) := by
  intro x hx
  rw [← support_eq_of_evalDistEq (kgExtract_eq0 S h A c₁ hb Q N)] at hx
  have hy : (x.1.1, x.1.2.1) ∈ support ((simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (kgComp S h A hb)).run c₁) := by
    rw [← support_eq_of_evalDistEq (kgExtract_main S h A Q N c₁ hb), support_map]
    exact ⟨x, hx, rfl⟩
  have hnp : NoProg (kgComp S h A hb) := NoProg.bind (noProg_bstage _) fun _ =>
    NoProg.bind (noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _)
      fun _ => NoProg.pure _
  exact lazyP_csize_le _ _ hnp (kgComp_bound S h A hA hb) c₁ _ hy

omit [Inhabited F] [SampleableType F] in
/-- The second half of signing round 1, `sign1Post`, adds at most one point (the programmed
session point) to the cache `z.2` left by the `H_ρ` query. -/
theorem sign1Post_csize (ks : Fin (d + 1) → F × F) (m : M) (sl : Slot d F G)
    (x : XState d π F G Ctx M) (z : F × (HSpec d π F G Ctx M).QueryCache) :
    csize (sign1Post S h ks m sl x z).2.1.1 ≤ csize z.2 + 1 := by
  simp only [sign1Post]
  split_ifs
  · exact le_self_add
  · exact csize_cacheQuery_le _ _ _

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
/-- One query to the lazy random oracle adds at most one point to the cache. -/
theorem ro_csize (x : HDom d π F G Ctx M) (c : (HSpec d π F G Ctx M).QueryCache) :
    ∀ z ∈ support (((HSpec d π F G Ctx M).randomOracle x).run c), csize z.2 ≤ csize c + 1 := by
  intro z hz
  cases hx : c x with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hx] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_self_add
  | none =>
    rw [QueryImpl.withCaching_run_none _ hx] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    exact csize_cacheQuery_le _ _ _

omit [Inhabited F] in
theorem sign1K_csize (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((sign1K (π := π) (Ctx := Ctx) S h ks m).run x),
      csize z.2.1.1 ≤ csize x.1.1 + 2 := by
  intro z hz
  by_cases hr : x.1.2.ready = true
  · cases hsl : x.1.2.slots[x.1.2.next]? with
    | none =>
      change z ∈ support (sign1K S h ks m x) at hz
      unfold sign1K at hz
      rw [ite_eq_left hr, hsl] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact le_self_add
    | some sl =>
      rw [sign1K_post S h ks m x sl hr hsl] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      calc csize (sign1Post S h ks m sl x w).2.1.1 ≤ csize w.2 + 1 :=
          sign1Post_csize S h ks m sl x w
        _ ≤ csize x.1.1 + 1 + 1 := add_le_add (ro_csize _ _ w hw) le_rfl
        _ = csize x.1.1 + 2 := by rw [add_assoc]; norm_num
  · change z ∈ support (sign1K S h ks m x) at hz
    unfold sign1K at hz
    rw [ite_eq_right hr] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_self_add

theorem extPrepF_csize {qA : ℕ} (hA : A.Bounded qA)
    (f : (Fin π → F × F × F × F) → Fin π → F × F × F × F)
    (σ : A.St) (st : EState d π F G Ctx M) :
    ∀ z ∈ support (extPrepF S h A Q N f σ st),
      csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (2 * qA + 2 * d + 5 : ℕ) := by
  intro z hz
  simp only [extPrepF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := hz
  exact prepExtract0_csize S h A Q N hA σ _ Kh μ _ x hx

theorem extPrepU_csize {qA : ℕ} (hA : A.Bounded qA) (U V : G) (k : ℕ) (σ : A.St)
    (st : EState d π F G Ctx M) :
    ∀ z ∈ support (extPrepU S h A Q N U V k σ st),
      csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (2 * qA + 2 * d + 5 : ℕ) := by
  intro z hz
  simp only [extPrepU, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := hz
  exact prepExtract0_csize S h A Q N hA σ _ Kh μ _ x hx

/-- **The cache grows by at most `KW` points in a step of the `ω`-game.** -/
theorem W_csize {qA : ℕ} (hA : A.Bounded qA) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ¬StandQ (A := A) t) (st : EState d π F G Ctx M) :
    ∀ z ∈ support ((extImplW S h hg A Q N t).run st),
      csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (KW (d := d) qA : ℕ) := by
  have hK1 : ((2 * d + 5 : ℕ) : ℕ∞) ≤ (KW (d := d) qA : ℕ) := by
    unfold KW; exact_mod_cast (by nlinarith)
  have hwrap : ∀ {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α) (n : ℕ∞),
      n ≤ (KW (d := d) qA : ℕ) →
      (∀ y ∈ support (m.run st.1.1), csize y.2.1.1 ≤ csize st.1.1.1.1 + n) →
      ∀ z ∈ support ((liftExt (liftAux m)).run st),
        csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (KW (d := d) qA : ℕ) := fun m n hn hm z hz => by
    obtain ⟨w, hw, e⟩ := wrap_csize _ st z hz
    rw [e]; exact (hm w hw).trans (add_le_add le_rfl hn)
  rcases t with x | q | (_ | σ)
  · exact hwrap _ _ hK1 (simImpl_csize S h hg (.inl x) st.1.1)
  · by_cases hs1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hs1
      intro z hz
      change z ∈ support (do
        let w ← (sign1K S h (nextKeys st) m).run st.1.1
        pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (sign1K_csize S h _ m _ w hw).trans (add_le_add le_rfl
        (by exact_mod_cast (show 2 ≤ KW (d := d) qA by unfold KW; omega)))
    · push Not at hs1
      have e : extImplW S h hg A Q N (.inr (.inl q)) = extImplK0 S h hg A Q N (.inr (.inl q)) := rfl
      rw [e, extImplK0_inr_inl S h hg A Q N q hs1, ite_eq_right (show ¬Standalone q from ht)]
      exact hwrap _ _ hK1 (simImpl_csize S h hg (.inr q) st.1.1)
  · intro z hz
    change z ∈ support (if st.1.1.1.2.ready then
      (liftExt (liftAux (simulateQ (simImpl S h hg) A.kgSeg))).run st else
          extKGW S h A Q N st) at hz
    split_ifs at hz
    · exact hwrap _ _ (by exact_mod_cast (show (qA + 2) * (2 * d + 5) ≤ KW (d := d) qA by
          unfold KW; nlinarith))
        (simSeg_csize S h hg _ _ (kgSeg_bound A hA) st.1.1) z hz
    · simp only [extKGW, kgFromView, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨x, -, v', -, r, hr, rfl⟩ := hz
      refine (kgExtract0_csize S h A Q N hA _ _ r hr).trans ?_
      calc _ ≤ csize st.1.1.1.1 + 1 + (qA + (d + 1) : ℕ) :=
            add_le_add (csize_cacheQuery_le _ _ _) le_rfl
        _ ≤ _ := by
          rw [add_assoc]
          exact add_le_add le_rfl (by exact_mod_cast (show 1 + (qA + (d + 1)) ≤ KW (d := d) qA by
            unfold KW; omega))
  · intro z hz
    change z ∈ support ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st) at hz
    rw [extImplK0_prep_run] at hz
    split_ifs at hz with hr
    · rw [extPrep0_eq_F] at hz
      exact (extPrepF_csize S h A Q N hA _ σ st z hz).trans
        (add_le_add le_rfl (by exact_mod_cast (show 2 * qA + 2 * d + 5 ≤ KW (d := d) qA by
          unfold KW; omega)))
    · rw [liftExt_simP_prep_notReady S h hg A σ st hr] at hz
      exact hwrap _ _ (by exact_mod_cast (show (2 * qA + 3) * (2 * d + 5) ≤ KW (d := d) qA by
          unfold KW; omega))
        (simSeg_csize S h hg _ _ (prepSeg_bound A hA σ) st.1.1) z hz

/-! ## The step bookkeeping `StepF` -/

/-- A step's bookkeeping: one more step, at most `KW` new cached points, at most one new ghost
session. -/
def StepF (qA : ℕ) (st st' : EState d π F G Ctx M) : Prop :=
  st'.1.2.steps = st.1.2.steps + 1 ∧ csize st'.1.1.1.1 ≤ csize st.1.1.1.1 + (KW (d := d) qA : ℕ) ∧
    (st'.1.1.2.ses = st.1.1.2.ses ∨ ∃ g, st'.1.1.2.ses = st.1.1.2.ses ++ [g])

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem wrap_stepF {α : Type} {qA : ℕ} (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : EState d π F G Ctx M) {n : ℕ∞} (hn : n ≤ (KW (d := d) qA : ℕ))
    (hm : ∀ y ∈ support (m.run st.1.1), csize y.2.1.1 ≤ csize st.1.1.1.1 + n ∧ y.2.2 = st.1.1.2) :
    ∀ z ∈ support ((liftExt (liftAux m)).run st), StepF qA st z.2 := by
  intro z hz
  change z ∈ support (do
      let v' ← (do
        let w ← m.run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v'.1, (v'.2, st.2))) at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨v', ⟨w, hw, rfl⟩, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := hm w hw
  exact ⟨rfl, h1.trans (add_le_add le_rfl hn), Or.inl (by simp [h2])⟩

/-! ## Ghost sessions: only signing round 1 adds one -/

omit [Inhabited F] in
theorem sign1K_ghost (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((sign1K (π := π) (Ctx := Ctx) S h ks m).run x),
      z.2.2.ses = x.2.ses ∨ ∃ g, z.2.2.ses = x.2.ses ++ [g] := by
  intro z hz
  by_cases hr : x.1.2.ready = true
  · cases hsl : x.1.2.slots[x.1.2.next]? with
    | none =>
      change z ∈ support (sign1K S h ks m x) at hz
      unfold sign1K at hz
      rw [ite_eq_left hr, hsl] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl rfl
    | some sl =>
      rw [sign1K_post S h ks m x sl hr hsl] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact Or.inr ⟨_, rfl⟩
  · change z ∈ support (sign1K S h ks m x) at hz
    unfold sign1K at hz
    rw [ite_eq_right hr] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Or.inl rfl

omit [Inhabited F] in
theorem simImpl_ghost_csize (t : (Spec d π F G Ctx M).Domain) (ht : ∀ m, t ≠ .inr (.sign1 m))
    (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((simImpl S h hg t).run x), z.2.2 = x.2 := by
  intro z hz
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl] at hz
    exact (Frost.ROM.Interactive.progStep_supp _ x z hz).choose_spec.2.2
  · have hq1 : ∀ m, q ≠ .sign1 m := fun m e => ht m (by rw [e])
    rw [simImpl, hybridImpl_run_inr _ _ q hq1] at hz
    exact (Frost.ROM.Interactive.progStep_supp _ x z hz).choose_spec.2.2

omit [Inhabited F] in
theorem simSeg_ghost {α : Type} (G0 : (Spec d π F G Ctx M).Domain → Prop) [DecidablePred G0]
    (hG0 : ∀ t, G0 t → ∀ m, t ≠ .inr (.sign1 m)) (oa : OracleComp (Spec d π F G Ctx M) α)
    (hoa : oa.IsQueryBoundP (fun t => ¬G0 t) 0) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((simulateQ (simImpl S h hg) oa).run x), z.2.2 = x.2 :=
  simulateQ_run_inv_of_good (simImpl S h hg) G0 (fun y => y.2 = x.2)
    (fun t ht y hy z hz => (simImpl_ghost_csize S h hg t (hG0 t ht) y z hz).trans hy) oa hoa x rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem kgSegQ_not_sign1 : ∀ t, KgSegQ (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) t →
    ∀ m, t ≠ .inr (.sign1 m) := by
  intro t ht m e; subst e; exact ht

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem prepSegQ_not_sign1 : ∀ t,
    PrepSegQ (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) t →
    ∀ m, t ≠ .inr (.sign1 m) := by
  intro t ht m e; subst e; exact ht

omit [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem kgSeg_noBad : A.kgSeg.IsQueryBoundP (fun t => ¬KgSegQ (d := d) (π := π) (F := F) (G := G)
    (Ctx := Ctx) (M := M) t) 0 := by
  classical
  unfold Forger.kgSeg
  exact (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KgSegQ]))
    fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftH _ _ (by simp [KgSegQ])) fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KgSegQ]))
          fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono (by omega)

omit [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem prepSeg_noBad (σ : A.St) : (A.prepSeg σ).IsQueryBoundP (fun t => ¬PrepSegQ (d := d)
    (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) t) 0 := by
  classical
  unfold Forger.prepSeg
  exact (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [PrepSegQ]))
    fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftH _ _ (by simp [PrepSegQ])) fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [PrepSegQ]))
          fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
            (isQueryBoundP_liftH _ _ (by simp [PrepSegQ])) fun _ _ =>
              (isQueryBoundP_bind (n := 0) (m := 0)
                (isQueryBoundP_gq _ _ (by simp [PrepSegQ])) fun _ _ =>
                  isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
                    (by omega)).mono (by omega)).mono (by omega)

/-! ## `StepF` for the batches and for the `ω`-game -/

/-- A batch `extPrepF` (honest values transformed by `f`) is a `StepF` step: the step counter
grows by one, the cache by at most `KW qA` points, and at most one ghost session is added. -/
theorem extPrepF_stepF {qA : ℕ} (hA : A.Bounded qA)
    (f : (Fin π → F × F × F × F) → Fin π → F × F × F × F) (σ : A.St) (st : EState d π F G Ctx M) :
    ∀ z ∈ support (extPrepF S h A Q N f σ st), StepF qA st z.2 := by
  intro z hz
  have hc := extPrepF_csize S h A Q N hA f σ st z hz
  simp only [extPrepF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := hz
  exact ⟨rfl, hc.trans (add_le_add le_rfl (by exact_mod_cast (show 2 * qA + 2 * d + 5 ≤
    KW (d := d) qA by unfold KW; omega))), Or.inl rfl⟩

/-- The reduction's batch `extPrepU` is a `StepF` step: the step counter grows by one, the cache
by at most `KW qA` points, and at most one ghost session is added. -/
theorem extPrepU_stepF {qA : ℕ} (hA : A.Bounded qA) (U V : G) (k : ℕ) (σ : A.St)
    (st : EState d π F G Ctx M) :
    ∀ z ∈ support (extPrepU S h A Q N U V k σ st), StepF qA st z.2 := by
  intro z hz
  have hc := extPrepU_csize S h A Q N hA U V k σ st z hz
  simp only [extPrepU, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := hz
  exact ⟨rfl, hc.trans (add_le_add le_rfl (by exact_mod_cast (show 2 * qA + 2 * d + 5 ≤
    KW (d := d) qA by unfold KW; omega))), Or.inl rfl⟩

/-- **The bookkeeping of a step of the `ω`-game.** -/
theorem W_stepF {qA : ℕ} (hA : A.Bounded qA) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ¬StandQ (A := A) t) (st : EState d π F G Ctx M) :
    ∀ z ∈ support ((extImplW S h hg A Q N t).run st), StepF qA st z.2 := by
  have hK1 : ((2 * d + 5 : ℕ) : ℕ∞) ≤ (KW (d := d) qA : ℕ) := by
    unfold KW; exact_mod_cast (by nlinarith)
  rcases t with x | q | (_ | σ)
  · exact wrap_stepF _ st hK1 fun y hy =>
      ⟨simImpl_csize S h hg (.inl x) st.1.1 y hy,
        simImpl_ghost_csize S h hg (.inl x) (fun m e => by cases e) _ y hy⟩
  · by_cases hs1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hs1
      intro z hz
      change z ∈ support (do
        let w ← (sign1K S h (nextKeys st) m).run st.1.1
        pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨rfl, (sign1K_csize S h _ m _ w hw).trans (add_le_add le_rfl
        (by exact_mod_cast (show 2 ≤ KW (d := d) qA by unfold KW; omega))),
        sign1K_ghost S h _ m _ w hw⟩
    · push Not at hs1
      have e : extImplW S h hg A Q N (.inr (.inl q)) = extImplK0 S h hg A Q N (.inr (.inl q)) := rfl
      rw [e, extImplK0_inr_inl S h hg A Q N q hs1, ite_eq_right (show ¬Standalone q from ht)]
      exact wrap_stepF _ st hK1 fun y hy =>
        ⟨simImpl_csize S h hg (.inr q) st.1.1 y hy,
          simImpl_ghost_csize S h hg (.inr q) (fun m e => hs1 m (Sum.inr.inj e)) _ y hy⟩
  · intro z hz
    change z ∈ support (if st.1.1.1.2.ready then
      (liftExt (liftAux (simulateQ (simImpl S h hg) A.kgSeg))).run st else
          extKGW S h A Q N st) at hz
    split_ifs at hz
    · exact wrap_stepF _ st (by exact_mod_cast (show (qA + 2) * (2 * d + 5) ≤ KW (d := d) qA by
          unfold KW; nlinarith))
        (fun y hy => ⟨simSeg_csize S h hg _ _ (kgSeg_bound A hA) st.1.1 y hy,
          simSeg_ghost S h hg KgSegQ kgSegQ_not_sign1 _ (kgSeg_noBad A) st.1.1 y hy⟩) z hz
    · have hc := W_csize S h hg A Q N hA (.inr (.inr .kg)) ht st z (by
        change z ∈ support (if st.1.1.1.2.ready then _ else extKGW S h A Q N st)
        rw [ite_eq_right (by assumption)]; exact hz)
      simp only [extKGW, kgFromView, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨x, -, v', -, r, hr, rfl⟩ := hz
      exact ⟨rfl, hc, Or.inl rfl⟩
  · intro z hz
    change z ∈ support ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st) at hz
    rw [extImplK0_prep_run] at hz
    split_ifs at hz with hr
    · rw [extPrep0_eq_F] at hz
      exact extPrepF_stepF S h A Q N hA _ σ st z hz
    · rw [liftExt_simP_prep_notReady S h hg A σ st hr] at hz
      exact wrap_stepF _ st (by exact_mod_cast (show (2 * qA + 3) * (2 * d + 5) ≤ KW (d := d) qA by
          unfold KW; omega))
        (fun y hy => ⟨simSeg_csize S h hg _ _ (prepSeg_bound A hA σ) st.1.1 y hy,
          simSeg_ghost S h hg PrepSegQ prepSegQ_not_sign1 _ (prepSeg_noBad A σ) st.1.1 y hy⟩) z hz

/-! ## Frames: what a step keeps of the ghost, the slots and the sessions -/

/-- The honest public tuple of a slot matches its secret `e`. -/
def HP (sl : Slot d F G) : Prop := (sl.pub h).E = sl.sec.e • S.g

/-- **Steps other than signing round 1 and ready batches keep the ghost, counter, slots and the
sessions' slots.** -/
theorem W_XF (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬StandQ (A := A) t)
    (hs1 : ∀ m, t ≠ .inr (.inl (.sign1 m))) (st : EState d π F G Ctx M)
    (hp : ∀ σ, t = .inr (.inr (.prep σ)) → st.1.1.1.2.ready = false) :
    ∀ z ∈ support ((extImplW S h hg A Q N t).run st), XF st.1.1 z.2.1.1 := by
  have hwrap : ∀ {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α),
      (∀ y ∈ support (m.run st.1.1), XF st.1.1 y.2) →
      ∀ z ∈ support ((liftExt (liftAux m)).run st), XF st.1.1 z.2.1.1 := fun m hm z hz => by
    obtain ⟨w, hw, e⟩ := wrap_csize _ st z hz
    rw [e]; exact hm w hw
  rcases t with x | q | (_ | σ)
  · exact hwrap _ (simImpl_XF S h hg (.inl x) st.1.1 (Or.inl ⟨x, rfl⟩))
  · have hq1 : ∀ m, q ≠ .sign1 m := fun m e => hs1 m (by rw [e])
    have e : extImplW S h hg A Q N (.inr (.inl q)) = extImplK0 S h hg A Q N (.inr (.inl q)) := rfl
    rw [e, extImplK0_inr_inl S h hg A Q N q hq1, ite_eq_right (show ¬Standalone q from ht)]
    refine hwrap _ (simImpl_XF S h hg (.inr q) st.1.1 ?_)
    cases q with
    | kg3 sh => exact Or.inr (Or.inl ⟨sh, rfl⟩)
    | final m R z => exact Or.inr (Or.inr (Or.inl ⟨m, R, z, rfl⟩))
    | sign2 sid ρ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sid, ρ, rfl⟩)))
    | sign1 m => exact absurd rfl (hq1 m)
    | kg1 => exact absurd trivial ht
    | kg2 bc => exact absurd trivial ht
    | prep1 => exact absurd trivial ht
    | prep2 Ks => exact absurd trivial ht
    | prep3 LJ => exact absurd trivial ht
  · intro z hz
    change z ∈ support (if st.1.1.1.2.ready then
      (liftExt (liftAux (simulateQ (simImpl S h hg) A.kgSeg))).run st else
          extKGW S h A Q N st) at hz
    split_ifs at hz with hr
    · exact hwrap _ (seg_XF S h hg _ true (by simpa using kgSeg_noBad A) st.1.1 hr) z hz
    · simp only [extKGW, kgFromView, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨x, -, v', -, r, -, rfl⟩ := hz
      refine ⟨rfl, ?_⟩
      simp only [kgFinishW, kgUpd, forgetH, kgHs]
      split_ifs
      · exact ⟨rfl, rfl, fun ss h' => ⟨ss, h', rfl⟩⟩
      · exact ⟨rfl, rfl, fun ss h' => ⟨ss, h', rfl⟩⟩
  · intro z hz
    have hr := hp σ rfl
    change z ∈ support ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st) at hz
    rw [extImplK0_prep_run, ite_eq_right (by simp [hr]),
      liftExt_simP_prep_notReady S h hg A σ st (by simp [hr])] at hz
    exact hwrap _ (seg_XF S h hg _ false (by simpa using prepSeg_noBad A σ) st.1.1 hr) z hz

/-- **A batch keeps the ghost, the counter and the sessions, and appends honest-consistent
slots.** -/
theorem extPrepF_frame (f : (Fin π → F × F × F × F) → Fin π → F × F × F × F) (σ : A.St)
    (st : EState d π F G Ctx M) :
    ∀ z ∈ support (extPrepF S h A Q N f σ st),
      z.2.1.1.2 = st.1.1.2 ∧ z.2.1.1.1.2.next = st.1.1.1.2.next ∧
        z.2.1.1.1.2.sessions = st.1.1.1.2.sessions ∧
        ∃ L : List (Slot d F G), z.2.1.1.1.2.slots = st.1.1.1.2.slots ++ L ∧ ∀ sl ∈ L,
            HP S h sl := by
  intro z hz
  simp only [extPrepF, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, cb, -, Kh, -, μ, -, x, -, rfl⟩ := hz
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [prepFinish, prepUpd]
  split_ifs
  · refine ⟨_, rfl, fun sl hsl => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hsl
    simp [HP, simPub, simSec]
  · exact ⟨[], by simp, by simp⟩

end Frost.ROM.Interactive
