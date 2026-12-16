import Frost.ROM.KGStats

/-!
  # The statistical terms of the extraction game (R6)

  `ext_bad_le`: in the extraction game, an extraction failure, a failed honest batch
  programming, or an `H₃` collision happens with probability at most
  `kgBadW + nR · εstep (2 + qA + d + nR · Kstep)`.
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

theorem collP_cacheQuery_nonP {D R : Type} [DecidableEq D] {P : D → Prop}
    {c : (D →ₒ R).QueryCache} {x : D} (hx : ¬P x) (v : R) (h' : CollP P (c.cacheQuery x v)) :
    CollP P c := by
  obtain ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩ := h'
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  have hzx : z ≠ x := fun e => hx (e ▸ hz)
  rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hyw
  rw [QueryCache.cacheQuery_of_ne _ _ hzx] at hzw
  exact ⟨y, z, hyz, hy, hz, w, hyw, hzw⟩

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem csize_progStep_le {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) {n : ℕ}
    (hp : ∀ hs, (p hs).IsQueryBoundP (fun t => t.isRight) n) (st : XState d π F G Ctx M) :
    ∀ z ∈ support (progStep p st), csize z.2.1.1 ≤ csize st.1.1 + n := by
  intro z hz
  simp only [progStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simpa using romImpl_csize_le _ n (hp _) _ w hw

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem collTP_progStep_le [Fintype F] {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) {n : ℕ}
    (hp : ∀ hs, (p hs).IsQueryBoundP (fun t => t.isRight) n) (st : XState d π F G Ctx M)
    (hc : ¬CollTP st.1.1) :
    Pr{let z ← progStep p st}[CollTP z.2.1.1] ≤ n * collW (R := F) (csize st.1.1 + n * 1) := by
  simp only [progStep, bind_pure_comp, prEvent_map]
  exact romImpl_collP_le IsTP _ n (hp _) _ hc

omit [Inhabited F] in
/-- A step of the simulator grows the cache by at most `2 d + 5` points. -/
theorem simImpl_csize (t : (Spec d π F G Ctx M).Domain) (st : XState d π F G Ctx M) :
    ∀ z ∈ support ((simImpl S h hg t).run st), csize z.2.1.1 ≤ csize st.1.1 + (2 * d + 5 : ℕ) := by
  rcases t with x | q
  · rw [simImpl, hybridImpl_run_inl]
    intro z hz
    exact (csize_progStep_le (n := 1) _ (fun hs => by simp [ro]) st z hz).trans
      (add_le_add le_rfl (by exact_mod_cast (by omega : 1 ≤ 2 * d + 5)))
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change ∀ z ∈ support ((progSign1 S h hg m).run st), _
      rw [progSign1_eq_sign1P]
      intro z hz
      change z ∈ support (sign1P S h _ m st) at hz
      unfold sign1P at hz
      split_ifs at hz
      · split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact le_self_add
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          have h1 := romImpl_csize_le _ 1 (by simp [ro]) _ w hw
          simp only
          split_ifs
          · exact h1.trans (add_le_add le_rfl (by exact_mod_cast (by omega : 1 ≤ 2 * d + 5)))
          · refine (csize_cacheQuery_le _ _ _).trans ?_
            calc csize w.2 + 1 ≤ csize st.1.1 + 1 * 1 + 1 := add_le_add h1 le_rfl
              _ ≤ csize st.1.1 + (2 * d + 5 : ℕ) := by
                rw [add_assoc]; exact add_le_add le_rfl (by norm_num; exact_mod_cast (by omega))
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact le_self_add
    · push Not at hq
      rw [simImpl, hybridImpl_run_inr _ _ q hq]
      intro z hz
      exact (csize_progStep_le _ (fun hs => progWith_bound S h q hs) st z hz).trans
        (add_le_add le_rfl (by exact_mod_cast (by omega : 2 * d + 4 ≤ 2 * d + 5)))

omit [Inhabited F] in
/-- A step of the simulator creates an `H₃` collision with probability at most
`(2 d + 4) collW (|c| + 2 d + 4)`. -/
theorem simImpl_collTP [Fintype F] (t : (Spec d π F G Ctx M).Domain) (st : XState d π F G Ctx M)
    (hc : ¬CollTP st.1.1) :
    Pr{let z ← (simImpl S h hg t).run st}[CollTP z.2.1.1] ≤
      (2 * d + 4 : ℕ) * collW (R := F) (csize st.1.1 + (2 * d + 4 : ℕ) * 1) := by
  rcases t with x | q
  · rw [simImpl, hybridImpl_run_inl]
    refine (collTP_progStep_le (n := 1) _ (fun hs => by simp [ro]) st hc).trans ?_
    gcongr
    · exact_mod_cast (by omega : 1 ≤ 2 * d + 4)
    · exact collW_mono (add_le_add le_rfl (by norm_num; exact_mod_cast (by omega : 1 ≤ 2 * d + 4)))
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change Pr{let z ← (progSign1 S h hg m).run st}[CollTP z.2.1.1] ≤ _
      rw [progSign1_eq_sign1P]
      change Pr{let z ← sign1P S h _ m st}[CollTP z.2.1.1] ≤ _
      unfold sign1P
      split_ifs
      · split
        · simp [hc]
        · simp only [bind_pure_comp, prEvent_map]
          refine (prEvent_mono_of_support _ _ (fun w => CollTP w.2) fun w _ hw => ?_).trans ?_
          · split_ifs at hw
            · exact hw
            · exact collP_cacheQuery_nonP (by simp [sessPt, IsTP]) _ hw
          · refine (romImpl_collP_le IsTP _ 1 (by simp [ro]) _ hc).trans ?_
            gcongr
            · exact_mod_cast (by omega : 1 ≤ 2 * d + 4)
            · exact collW_mono
                (add_le_add le_rfl (by norm_num; exact_mod_cast (by omega : 1 ≤ 2 * d + 4)))
      · simp [hc]
    · push Not at hq
      rw [simImpl, hybridImpl_run_inr _ _ q hq]
      exact collTP_progStep_le _ (fun hs => progWith_bound S h q hs) st hc

omit [Inhabited F] in
/-- **A simulated segment** creates an `H₃` collision with probability at most
`n (2 d + 4) collW (|c| + n (2 d + 5) + 2 d + 4)`. -/
theorem simSeg_collTP [Fintype F] {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun _ => True) n) (st : XState d π F G Ctx M) (hc : ¬CollTP st.1.1) :
    Pr{let z ← (simulateQ (simImpl S h hg) oa).run st}[CollTP z.2.1.1] ≤
      n * ((2 * d + 4 : ℕ) * collW (R := F)
        (csize st.1.1 + n * (2 * d + 5 : ℕ) + (2 * d + 4 : ℕ) * 1)) :=
  prEvent_bad_run_le' (simImpl S h hg) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun x => csize x.1.1) (fun x => CollTP x.1.1) (2 * d + 5 : ℕ)
    (fun m => (2 * d + 4 : ℕ) * collW (R := F) (m + (2 * d + 4 : ℕ) * 1))
    (fun a b hab => by
      simp only
      gcongr
      exact collW_mono (add_le_add hab le_rfl))
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ h' => absurd trivial h')
    (fun t _ _ s _ _ z hz => simImpl_csize S h hg t s z hz)
    (fun t _ _ s _ hb => simImpl_collTP S h hg t s hb) oa n hn (by simp) st trivial hc

omit [Inhabited F] in
/-- A simulated segment of at most `n` queries adds at most `n (2 d + 5)` points to the cache. -/
theorem simSeg_csize {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun _ => True) n) (st : XState d π F G Ctx M) :
    ∀ z ∈ support ((simulateQ (simImpl S h hg) oa).run st),
      csize z.2.1.1 ≤ csize st.1.1 + n * (2 * d + 5 : ℕ) :=
  size_run_le (simImpl S h hg) (fun _ => True) (fun x => csize x.1.1) (2 * d + 5 : ℕ)
    (fun _ h' => absurd trivial h') (fun t _ s z hz => simImpl_csize S h hg t s z hz) oa n hn st

omit [Inhabited F] in
/-- The cache after a batch extraction. -/
theorem prepExtract_csize {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (hpub : Fin π → PubTuple G)
    (Kh : F) (μ : Fin π → F × F) (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    ∀ x ∈ support (prepExtract S h A σ hpub Kh μ c₀ Q N),
      csize x.1.2.1 ≤ csize c₀ + (2 * qA + 2 * d + 5 : ℕ) := by
  intro x hx
  have hy : (x.1.1, x.1.2.1) ∈ support ((simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (prepCompP S h A σ hpub Kh μ)).run c₀) := by
    rw [← support_eq_of_evalDistEq (prepExtract_main S h A Q N σ hpub Kh μ c₀), support_map]
    exact ⟨x, hx, rfl⟩
  rw [lazyP_prepCompP_run] at hy
  simp only [mem_support_bind_iff] at hy
  obtain ⟨w, hw, hy⟩ := hy
  have h1 := lazyP_csize_le _ (qA + 2) (prepPre_noProg h A σ Kh) (prepPre_bound h A hA σ Kh) c₀ w hw
  have h2 := lazyP_csize_le _ (qA + (d + 1) * 2) (noProg_prepTail S h A _ _ _ _)
    (prepTail_bound S h A hA _ _ _ _) _ _ hy
  have h3 : ∀ (c : (HSpec d π F G Ctx M).QueryCache) (pr : HDom d π F G Ctx M × F),
      csize (progC c pr) ≤ csize c + 1 := fun c pr => by
    cases hx : c pr.1 with
    | some w => rw [progC_of_some hx]; exact le_self_add
    | none => rw [progC_of_none hx]; exact csize_cacheQuery_le _ _ _
  calc csize x.1.2.1 ≤ csize w.2 + 1 + (qA + (d + 1) * 2 : ℕ) :=
      h2.trans (add_le_add (h3 _ _) le_rfl)
    _ ≤ csize c₀ + (qA + 2 : ℕ) + 1 + (qA + (d + 1) * 2 : ℕ) := by gcongr
    _ = csize c₀ + (2 * qA + 2 * d + 5 : ℕ) := by push_cast; ring

/-! ## The whole run -/

/-- The bad events of the extraction game. -/
def ExtBad (st : EState d π F G Ctx M) : Prop :=
  st.2.fail = true ∨ st.1.2.badP = true ∨ CollTP st.1.1.1.1

/-- The queries the block form never issues after KeyGen. -/
def BadQ : (SpecB d π F G Ctx M A.St).Domain → Prop
  | .inr (.inr .kg) => True
  | .inr (.inl q) => Standalone q
  | _ => False

instance : DecidablePred (BadQ (A := A)) := fun t => by
  rcases t with _ | q | b
  · exact isFalse id
  · cases q <;> simp only [BadQ, Standalone] <;> infer_instance
  · cases b <;> simp only [BadQ] <;> infer_instance

omit [Field F] [Inhabited F] [DecidableEq F] [SampleableType F] in
theorem prepBadW_mono [Fintype F] (qA : ℕ) : Monotone (prepBadW (F := F) (d := d) Q N qA) := by
  classical
  intro a b hab
  unfold prepBadW
  gcongr
  all_goals exact collW_mono (by gcongr)

/-- The per-step weight after KeyGen. -/
noncomputable def εstep [Fintype F] (qA : ℕ) (m : ℕ∞) : ℝ≥0∞ :=
  prepBadW (F := F) (d := d) Q N qA m +
    (2 * qA + 3 : ℕ) * ((2 * d + 4 : ℕ) * collW (R := F)
      (m + (2 * qA + 3 : ℕ) * (2 * d + 5 : ℕ) + (2 * d + 4 : ℕ) * 1)) +
    (2 * d + 4 : ℕ) * collW (R := F) (m + (2 * d + 4 : ℕ) * 1)

omit [DecidableEq F] [Field F] [Inhabited F] [SampleableType F] in
theorem εstep_mono [Fintype F] (qA : ℕ) : Monotone (εstep (F := F) (d := d) Q N qA) := by
  classical
  intro a b hab
  unfold εstep
  gcongr
  · exact prepBadW_mono Q N qA hab
  · exact collW_mono (by gcongr)
  · exact collW_mono (by gcongr)

/-- The per-step cache growth after KeyGen. -/
def Kstep (qA : ℕ) : ℕ := (2 * qA + 2 * d + 5) + (2 * qA + 3) * (2 * d + 5)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem wrap_bad {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : EState d π F G Ctx M) (hf : st.2.fail = false) (hbP : st.1.2.badP = false) :
    Pr{let z ← (liftExt (liftAux m)).run st}[ExtBad z.2] = Pr{let w ← m.run st.1.1}[
        CollTP w.2.1.1] := by
  change Pr{let z ← (do
      let v ← (do
        let w ← m.run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v.1, (v.2, st.2)))}[ExtBad z.2] = _
  simp only [bind_pure_comp, prEvent_map]
  congr 2
  funext w
  simp [ExtBad, hf, hbP]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The simulator state after a lifted step `liftExt (liftAux m)` is the state after some outcome
of `m`: lifting only updates the bookkeeping. This transfers facts about `m`'s final state (cache
size, frames) to the lifted step. -/
theorem wrap_csize {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : EState d π F G Ctx M) :
    ∀ z ∈ support ((liftExt (liftAux m)).run st), ∃ w ∈ support (m.run st.1.1), z.2.1.1 = w.2 := by
  intro z hz
  change z ∈ support (do
      let v ← (do
        let w ← m.run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v.1, (v.2, st.2))) at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

/-- **Each step after KeyGen** creates a bad event with probability at most `εstep`. -/
theorem ext_step_bad [Fintype F] (hπ : 0 < π) (hgi : Function.Injective fun x : F => x • S.g)
    {qA : ℕ} (hA : A.Bounded qA) (hQ : 2 * qA + 2 * d + 4 ≤ Q)
    (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬BadQ (A := A) t)
    (st : EState d π F G Ctx M) (hb : ¬ExtBad st) :
    Pr{let z ← (extImpl S h hg A Q N t).run st}[ExtBad z.2] ≤
        εstep (F := F) (d := d) Q N qA (csize st.1.1.1.1) ∧
      ∀ z ∈ support ((extImpl S h hg A Q N t).run st),
        csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (Kstep (d := d) qA : ℕ) := by
  simp only [ExtBad, not_or, Bool.not_eq_true] at hb
  obtain ⟨hf, hbP, hc⟩ := hb
  have hK1 : ((2 * d + 5 : ℕ) : ℕ∞) ≤ (Kstep (d := d) qA : ℕ) := by
    unfold Kstep; exact_mod_cast (by nlinarith)
  -- a simulator step wrapped into the extraction game
  have hsim : ∀ t' : (Spec d π F G Ctx M).Domain,
      Pr{let z ← (liftExt (liftAux (simImpl S h hg t'))).run st}[ExtBad z.2] ≤
        εstep (F := F) (d := d) Q N qA (csize st.1.1.1.1) ∧
      ∀ z ∈ support ((liftExt (liftAux (simImpl S h hg t'))).run st),
        csize z.2.1.1.1.1 ≤ csize st.1.1.1.1 + (Kstep (d := d) qA : ℕ) := fun t' => by
    refine ⟨?_, fun z hz => ?_⟩
    · rw [wrap_bad _ st hf hbP]
      exact (simImpl_collTP S h hg t' st.1.1 hc).trans le_add_self
    · obtain ⟨w, hw, e⟩ := wrap_csize _ st z hz
      rw [e]
      exact (simImpl_csize S h hg t' st.1.1 w hw).trans (add_le_add le_rfl hK1)
  rcases t with x | q | (_ | σ)
  · exact hsim (.inl x)
  · simp only [BadQ] at ht
    change Pr{let z ← (if Standalone q then failExt (liftExt (simPImpl S h hg A (.inr (.inl q))))
        else liftExt (simPImpl S h hg A (.inr (.inl q)))).run st}[ExtBad z.2] ≤ _ ∧
      ∀ z ∈ support ((if Standalone q then failExt (liftExt (simPImpl S h hg A (.inr (.inl q))))
        else liftExt (simPImpl S h hg A (.inr (.inl q)))).run st), _
    rw [ite_eq_right ht]
    exact hsim (.inr q)
  · exact absurd trivial ht
  · change Pr{let z ← (if st.1.1.1.2.ready then extPrep S h A Q N σ st
        else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st)}[ExtBad z.2] ≤ _ ∧
      ∀ z ∈ support (if st.1.1.1.2.ready then extPrep S h A Q N σ st
        else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st), _
    split_ifs with hr
    · refine ⟨(extPrep_bad_le S h A Q N hπ hgi hA hQ σ st hc hf hbP).trans ?_, fun z hz => ?_⟩
      · unfold εstep; rw [add_assoc]; exact le_self_add
      · rw [extPrep_eq] at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨r, -, cb, -, Kh, -, μ, -, x, hx, rfl⟩ := hz
        refine (prepExtract_csize S h A Q N hA σ _ Kh μ _ x hx).trans (add_le_add le_rfl ?_)
        unfold Kstep; exact_mod_cast (by omega)
    · rw [liftExt_simP_prep_notReady S h hg A σ st hr]
      refine ⟨?_, fun z hz => ?_⟩
      · rw [wrap_bad _ st hf hbP]
        refine (simSeg_collTP S h hg _ _ (prepSeg_bound A hA σ) st.1.1 hc).trans ?_
        unfold εstep
        exact le_add_right le_add_self
      · obtain ⟨w, hw, e⟩ := wrap_csize _ st z hz
        rw [e]
        refine (simSeg_csize S h hg _ _ (prepSeg_bound A hA σ) st.1.1 w hw).trans
          (add_le_add le_rfl ?_)
        unfold Kstep; push_cast; exact le_add_self

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in open scoped Classical in
theorem isQueryBoundP_loopB_badQ :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F), (A.loopB k σ r).IsQueryBoundP (BadQ (A := A)) 0
  | 0, σ, r => by simp [Forger.loopB]
  | k + 1, σ, r => by
    simp only [Forger.loopB]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => ?_).mono (by omega)
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [bq, BadQ]) fun _ _ =>
        isQueryBoundP_loopB_badQ k _ _).mono (by omega)
    | sign1 m =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, BadQ, Standalone]) fun _ _ =>
        isQueryBoundP_loopB_badQ k _ _).mono (by omega)
    | sign2 sid ρ =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, BadQ, Standalone]) fun _ _ =>
        isQueryBoundP_loopB_badQ k _ _).mono (by omega)
    | forge m R z => simp [gqB, BadQ, Standalone]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- After the KeyGen block, the block-form run issues no `BadQ` query: no second KeyGen block and
no standalone honest step. -/
theorem isQueryBoundP_restB_badQ (p : A.St × Option (Fin (d + 1) → F)) :
    (A.restB p).IsQueryBoundP (BadQ (A := A)) 0 := by
  classical
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => simp [Forger.restB]
  | some sh =>
    simp only [Forger.restB]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, BadQ, Standalone])
        fun ok _ => ?_).mono (by omega)).mono (by omega)
    split_ifs
    · exact isQueryBoundP_loopB_badQ A _ _ _
    · simp

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in open scoped Classical in
theorem loopB_bound {qA : ℕ} (hA : A.Bounded qA) :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F),
      (A.loopB k σ r).IsQueryBoundP (fun _ => True) (k * (qA + 1))
  | 0, σ, r => by simp [Forger.loopB]
  | k + 1, σ, r => by
    simp only [Forger.loopB]
    refine qb_bind (isQueryBoundP_liftComp_left _ qA (hA.next σ r)) (fun p => ?_)
      (m := k * (qA + 1) + 1) (by rw [Nat.succ_mul]; omega)
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      exact qb_bind (isQueryBoundP_bq_total A _) (fun _ => loopB_bound hA k _ _) (by omega)
    | sign1 m =>
      exact qb_bind (isQueryBoundP_gqB_total A _) (fun _ => loopB_bound hA k _ _) (by omega)
    | sign2 sid ρ =>
      exact qb_bind (isQueryBoundP_gqB_total A _) (fun _ => loopB_bound hA k _ _) (by omega)
    | forge m R z => exact (isQueryBoundP_gqB_total A _).mono (by omega)

/-- The number of queries after KeyGen. -/
def nR (qA : ℕ) : ℕ := A.q * (qA + 1) + qA + 1

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- After the KeyGen block, the block-form run of a `qA`-bounded forger makes at most `nR A qA`
queries (hash, game and block queries together). -/
theorem restB_bound {qA : ℕ} (hA : A.Bounded qA) (p : A.St × Option (Fin (d + 1) → F)) :
    (A.restB p).IsQueryBoundP (fun _ => True) (nR A qA) := by
  classical
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => exact qb_pure _ _
  | some sh =>
    simp only [Forger.restB, nR]
    refine qb_bind (isQueryBoundP_liftComp_left _ qA (hA.kg2 σ sh)) (fun p =>
      qb_bind (isQueryBoundP_gqB_total A _) (fun ok => ?_) (m := A.q * (qA + 1)) (le_refl _))
      (by omega)
    split_ifs
    · exact loopB_bound A hA _ _ _
    · exact qb_pure _ _

omit [Inhabited F] in
/-- The cache after KeyGen. -/
theorem extKG_csize {qA : ℕ} (hA : A.Bounded qA) :
    ∀ z ∈ support (extKG S h A Q N EState.init),
      csize z.2.1.1.1.1 ≤ 1 + (qA + (d + 1) : ℕ) := by
  intro z hz
  rw [extKG_eq] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, k, -, zc, hzc, x, hx, rfl⟩ := hz
  have hy : (x.1.1, x.1.2.1) ∈ support ((simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (kgComp S h A (kgMsg S a k zc.1))).run zc.2) := by
    rw [← support_eq_of_evalDistEq (kgExtract_main S h A Q N zc.2 _), support_map]
    exact ⟨x, hx, rfl⟩
  have hnp : NoProg (kgComp S h A (kgMsg S a k zc.1)) := NoProg.bind (noProg_bstage _) fun _ =>
    NoProg.bind (noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _)
      fun _ => NoProg.pure _
  have h1 := lazyP_csize_le _ _ hnp (kgComp_bound S h A hA _) zc.2 _ hy
  have hz₁ := ro_empty _ zc (by simpa [EState.init, PState.init, XState.init] using hzc)
  have h2 : csize zc.2 ≤ 1 := by
    rw [hz₁]; exact (csize_cacheQuery_le _ _ _).trans (by rw [csize_empty]; simp)
  exact h1.trans (add_le_add h2 le_rfl)

/-- **The statistical terms of the extraction game.** -/
theorem ext_bad_le [Fintype F] (hπ : 0 < π) (hgi : Function.Injective fun x : F => x • S.g)
    {qA : ℕ} (hA : A.Bounded qA) (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    Pr{let z ← (simulateQ (extImpl S h hg A Q N) A.toCompB).run EState.init}[ExtBad z.2] ≤
      kgBadW (F := F) (d := d) Q N qA + nR A qA * εstep (F := F) (d := d) Q N qA
        (1 + (qA + (d + 1) : ℕ) + nR A qA * (Kstep (d := d) qA : ℕ)) := by
  rw [toCompB_eq]
  simp only [simulateQ_bind, StateT.run_bind]
  have hkg : (simulateQ (extImpl S h hg A Q N) (bq A .kg)).run EState.init =
      extKG S h A Q N EState.init := by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  rw [hkg]
  have hkgb : Pr{let p ← extKG S h A Q N EState.init}[ExtBad p.2] ≤
      kgBadW (F := F) (d := d) Q N qA := extKG_bad_le S h A Q N hA (by omega)
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun p => ExtBad p.2) _ fun p hp hnb =>
    ?_).trans
    (add_le_add hkgb le_rfl)
  refine (prEvent_bad_run_le' (extImpl S h hg A Q N) (fun t => ¬BadQ (A := A) t) (fun _ => True)
    (fun _ => True) (fun st => csize st.1.1.1.1) ExtBad (Kstep (d := d) qA : ℕ)
    (εstep (F := F) (d := d) Q N qA) (εstep_mono Q N qA) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ h' => absurd trivial h')
    (fun t ht _ s _ hb z hz => (ext_step_bad S h hg A Q N hπ hgi hA hQ t ht s hb).2 z hz)
    (fun t ht _ s _ hb => (ext_step_bad S h hg A Q N hπ hgi hA hQ t ht s hb).1)
    (A.restB p.1) (nR A qA) (restB_bound A hA p.1) (by simpa using isQueryBoundP_restB_badQ A p.1)
    p.2 trivial hnb).trans ?_
  gcongr
  exact εstep_mono Q N qA (add_le_add (by exact_mod_cast extKG_csize S h A Q N hA p hp) le_rfl)

end Frost.ROM.Interactive
