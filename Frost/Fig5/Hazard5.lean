import Frost.Fig5.Hop
import Frost.ROM.CacheStats
import Frost.ROM.Hazard2

/-!
  # FROST-Interactive, exact Fig. 5: the bad event of the hop

  Bounds `Pr[G1 run; fill12; bad2]`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  [SampleableType F]

/-- A programmed batch point. -/
def progPt (prog : List ((Fin π → KT G) × F)) : D1 n π NB F G M → Bool
  | .inl (.inl (.inr (.inr (.inl K)))) => (progOf prog K).isSome
  | _ => false

/-- The queries G1 must not ask: uncached programmed points. -/
def PP (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) (x : D1 n π NB F G M) : Prop :=
  progPt prog x = true ∧ c x = none

instance (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) :
    DecidablePred (PP prog c) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem q1_pp (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) (x : D1 n π NB F G M)
    (hx : progPt prog x = false) {β : Type} (k : F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (PP prog c) 0) : (q1 x >>= k).IsQueryBoundP (PP prog c) 0 := by
  unfold q1
  rw [isQueryBoundP_query_bind_iff]
  have : ¬ PP prog c x := fun h => by
    have h1 := h.1
    rw [hx] at h1
    exact Bool.false_ne_true h1
  simp only [this, ite_false, not_false_eq_true, true_or, true_and]
  exact hk

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem progPt_fwd_ne (prog : List ((Fin π → KT G) × F)) (y : D5 n π F G M)
    (hy : ∀ K, y ≠ qThree K) : progPt (NB := NB) prog (fwd y) = false := by
  rcases y with a | b | K | c | f
  · rfl
  · rfl
  · exact absurd rfl (hy K)
  · rfl
  · rfl

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem valM_pp (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) (x : D5 n π F G M)
    {β : Type} (k : F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (PP prog c) 0) :
    (valM (NB := NB) prog x >>= k).IsQueryBoundP (PP prog c) 0 := by
  classical
  rw [valM_progv]
  rcases hpx : progv prog x with _ | v
  · refine q1_pp prog c _ ?_ k hk
    rcases x with a | b | K | c' | f
    · rfl
    · rfl
    · simp only [progv] at hpx
      simp [progPt, fwd, hpx]
    · rfl
    · rfl
  · simpa using hk v

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secQ_pp (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) (i : Fin n)
    (t : Fin NB × (Fin n → F) × Fin π) {β : Type}
        (k : F × F × F × F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (PP prog c) 0) :
    (secQ i t >>= k).IsQueryBoundP (PP prog c) 0 := by
  classical
  unfold secQ
  simp only [bind_assoc, pure_bind]
  exact q1_pp prog c _ rfl _ fun _ => q1_pp prog c _ rfl _ fun _ =>
    q1_pp prog c _ rfl _ fun _ => q1_pp prog c _ rfl _ fun _ => hk _

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secM_pp (prog : List ((Fin π → KT G) × F)) (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB)
    (Ks : Fin n → F) {β : Type} (k : List (Sec F) → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (PP prog c) 0) :
    (secM i b Ks >>= k).IsQueryBoundP (PP prog c) 0 := by
  classical
  unfold secM
  suffices hL : ∀ (L : List (Fin π)) (k : List (Sec F) → OracleComp (H1 n π NB F G M) β),
      (∀ v, (k v).IsQueryBoundP (PP prog c) 0) →
      ((L.mapM fun k => do
        let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
        let e ← q1 (dePt i b Ks k 1)
        let a ← q1 (oPt i b Ks k 0)
        let b' ← q1 (oPt i b Ks k 1)
        let ka ← q1 (oPt i b Ks k 2)
        let kb ← q1 (oPt i b Ks k 3)
        pure ((d, e, a, b'), (ka, kb))) >>= k).IsQueryBoundP (PP prog c) 0 from hL _ k hk
  intro L
  induction L with
  | nil => intro k hk; simpa using hk []
  | cons a L ih =>
    intro k hk
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    exact q1_pp prog c _ rfl _ fun _ => q1_pp prog c _ rfl _ fun _ =>
      q1_pp prog c _ rfl _ fun _ => q1_pp prog c _ rfl _ fun _ =>
      q1_pp prog c _ rfl _ fun _ => q1_pp prog c _ rfl _ fun _ => ih _ fun _ => hk _

variable (sh : Fin n → F) (Y : G)

omit [DecidableEq M] [SampleableType F] in
theorem game1_pp (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (c : C1 n π NB F G M) :
    ((game1 S e (NB := NB) sh Y t).run st).IsQueryBoundP (PP st.prog c) 0 := by
  classical
  rcases t with x | q
  · change (valM st.prog x >>= fun v => pure (v, st)).IsQueryBoundP _ _
    exact valM_pp st.prog c x _ fun _ => isQueryBoundP_pure _ _ _
  · cases q with
    | prep1 i =>
      change (prep1O e (π := π) (G := G) (M := M) i st).IsQueryBoundP _ _
      unfold prep1O
      split_ifs
      · exact q1_pp _ c _ rfl _ fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | prep2 i Ks =>
      change (prep2O S i Ks st).IsQueryBoundP _ _
      unfold prep2O
      split
      · split_ifs
        · exact secM_pp _ c _ _ _ _ fun _ =>
            q1_pp _ c _ (progPt_fwd_ne _ _ fun K => by simp [qPhi, qThree]) _ fun _ =>
            q1_pp _ c _ (progPt_fwd_ne _ _ fun K => by simp [qFour, qThree]) _ fun _ =>
            isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | prep3 i LJ =>
      change (prep3O S i LJ st).IsQueryBoundP _ _
      unfold prep3O
      split
      · split
        · refine isQueryBoundP_bind (m := 0) (nocoin_allM _ _ _ fun l =>
            q1_pp _ c _ (progPt_fwd_ne _ _ fun K => by simp [qFour, qThree]) _ fun _ =>
            valM_pp _ c _ _ fun _ => isQueryBoundP_pure _ _ _) fun ok _ => ?_
          exact secM_pp _ c _ _ _ _ fun _ => isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | sign1 i m B =>
      change (sign1O e i m B st).IsQueryBoundP _ _
      unfold sign1O
      split_ifs
      · exact isQueryBoundP_pure _ _ _
      · split
        · exact isQueryBoundP_pure _ _ _
        · split_ifs
          · exact secQ_pp _ c _ _ _ fun _ =>
              q1_pp _ c _ (progPt_fwd_ne _ _ fun K => by simp [qRho, qThree]) _ fun _ =>
              isQueryBoundP_pure _ _ _
          · exact isQueryBoundP_pure _ _ _
    | sign2 i j ρs =>
      change (sign2O S sh Y i j ρs st).IsQueryBoundP _ _
      unfold sign2O
      split
      · split_ifs
        · exact secQ_pp _ c _ _ _ fun _ =>
            q1_pp _ c _ (progPt_fwd_ne _ _ fun K => by simp [qTwo, qThree]) _ fun _ =>
            isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | setOff Δ δ => exact isQueryBoundP_pure _ _ _

/-- **No step caches an old programmed point.** -/
theorem implG1_frozen (t : (SF5 n π F G M).Domain) (s : St1 n π NB F G M × C1 n π NB F G M) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y t).run s), ∀ x, progPt s.1.prog x = true →
      s.2 x = none → z.2.2 x = none := by
  intro z hz x hx h0
  have hq : ∀ {β : Type} (code : St1 n π NB F G M → OracleComp (H1 n π NB F G M)
      (β × St1 n π NB F G M)), (code s.1).IsQueryBoundP (PP s.1.prog s.2) 0 →
      ∀ z ∈ support ((run1 code) s), z.2.2 x = none := by
    intro β code hcode z hz
    obtain ⟨w, hw, hz2⟩ := run1_mem code s z hz
    rw [hz2]
    exact ro1_frozen (fun y => progPt s.1.prog y = true) _ s.2 hcode w hw x hx h0
  rcases t with t | mR
  · exact hq _ (game1_pp S e sh Y t s.1 s.2) z hz
  · refine hq (fun st => (fun c => (c, st)) <$> q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)))
      ?_ z hz
    rw [map_eq_bind_pure_comp]
    exact q1_pp _ _ _ (progPt_fwd_ne _ _ fun K => by simp [qTwo, qThree]) _ fun _ =>
      isQueryBoundP_pure _ _ _

/-! ## A uniform batch hits a fixed set rarely -/

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Field F] in
theorem first_coord_unif [Finite F] (hπ : 0 < π) (P : F → Prop) :
    Pr{let v ← ($ᵗ (Fin π → Sec F) : ProbComp _)}[P (v ⟨0, hπ⟩).1.1] =
      Pr{let d ← ($ᵗ F : ProbComp F)}[P d] := by
  have := Fintype.ofFinite F
  obtain ⟨π', rfl⟩ : ∃ π', π = π' + 1 := ⟨π - 1, by omega⟩
  have e1 := Frost.Plain.PedPoP.unif_cons (F := Sec F) π'
    (fun v => (pure (P (v ⟨0, hπ⟩).1.1) : ProbComp Prop))
  have e2 : (($ᵗ (Sec F) : ProbComp _) >>= fun x => ($ᵗ (Fin π' → Sec F) : ProbComp _) >>= fun w =>
      (pure (P ((Fin.cons x w : Fin (π' + 1) → Sec F) ⟨0, hπ⟩).1.1) : ProbComp Prop)) =ᵈ
      (($ᵗ F : ProbComp F) >>= fun d => (pure (P d) : ProbComp Prop)) := by
    simp only [show ∀ (x : Sec F) (w : Fin π' → Sec F),
      (Fin.cons x w : Fin (π' + 1) → Sec F) ⟨0, hπ⟩ = x from fun x w => rfl]
    simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun d => ?_
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _
        fun _ => Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
        Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      EvalDistEq.bind_right _ fun _ => Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
      Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun _ => Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans ?_
    exact Frost.Plain.PedPoP.bind_const_evalDistEq' _ _
  have := (e1.trans e2).prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
  exact this

omit [DecidableEq F] [DecidableEq G] in
/-- **A uniform batch lands in a set of batches with probability at most its size over `|F|`.** -/
theorem batch_hit [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (T : Set (Fin π → KT G)) :
    Pr{let v ← ($ᵗ (Fin π → Sec F) : ProbComp _)}[batch5 S v ∈ T] ≤
      (T.encard : ℝ≥0∞) / Fintype.card F := by
  classical
  classical
  set T' : Set F := {d | ∃ K ∈ T, (K ⟨0, hπ⟩).1.1 = d • S.g} with hT'
  have hmono : Pr{let v ← ($ᵗ (Fin π → Sec F) : ProbComp _)}[batch5 S v ∈ T] ≤
      Pr{let v ← ($ᵗ (Fin π → Sec F) : ProbComp _)}[(v ⟨0, hπ⟩).1.1 ∈ T'] :=
    prEvent_mono _ _ _ fun v hv => ⟨batch5 S v, hv, rfl⟩
  refine hmono.trans ?_
  rw [first_coord_unif hπ (· ∈ T')]
  refine (Frost.ROM.prEvent_uniform_mem_le T').trans ?_
  refine ENNReal.div_le_div_right ?_ _
  have hsub : T' ⊆ (fun K : Fin π → KT G =>
      if h : ∃ d : F, (K ⟨0, hπ⟩).1.1 = d • S.g then h.choose else 0) '' T := by
    rintro d ⟨K, hK, hd⟩
    refine ⟨K, hK, ?_⟩
    have h : ∃ d : F, (K ⟨0, hπ⟩).1.1 = d • S.g := ⟨d, hd⟩
    simp only [h, dite_true]
    exact hinj (h.choose_spec.symm.trans hd)
  exact_mod_cast (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)

/-! ## The bad event of G1 -/

/-- A programmed batch point is cached, or two programmed batches share their key. -/
def badG (s : St1 n π NB F G M × C1 n π NB F G M) : Prop :=
  (∃ x, progPt s.1.prog x = true ∧ (s.2 x).isSome) ∨ ¬ (s.1.prog.map Prod.fst).Nodup

/-- The batch keys a fresh batch must avoid. -/
def keysT (s : St1 n π NB F G M × C1 n π NB F G M) : Set (Fin π → KT G) :=
  {K | (s.2 (fwd (qThree K))).isSome} ∪ {K | K ∈ s.1.prog.map Prod.fst}

/-- The size of G1's state for the hazard bound. -/
noncomputable def sizeG (s : St1 n π NB F G M × C1 n π NB F G M) : ℕ∞ :=
  Frost.ROM.csize s.2 + s.1.prog.length

omit [SampleableType F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M]
  [DecidableEq G] in
theorem keysT_encard (s : St1 n π NB F G M × C1 n π NB F G M) : (keysT s).encard ≤ sizeG s := by
  classical
  classical
  unfold keysT sizeG
  refine (Set.encard_union_le _ _).trans (add_le_add ?_ ?_)
  · unfold Frost.ROM.csize
    have hinj : Set.InjOn (fun K : Fin π → KT G => (fwd (qThree K) : D1 n π NB F G M))
        {K | (s.2 (fwd (qThree K))).isSome} := by
      intro a _ b _ h
      simpa [fwd, qThree] using h
    rw [← hinj.encard_image]
    exact Set.encard_le_encard fun x ⟨K, hK, hx⟩ => hx ▸ hK
  · calc ({K | K ∈ s.1.prog.map Prod.fst} : Set (Fin π → KT G)).encard
        = ((s.1.prog.map Prod.fst).toFinset : Set (Fin π → KT G)).encard := by
          congr 1; ext K; simp
      _ = (s.1.prog.map Prod.fst).toFinset.card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (s.1.prog.map Prod.fst).length := by exact_mod_cast List.toFinset_card_le _
      _ = s.1.prog.length := by simp

/-- A point of `H₃` on a batch. -/
def isQ3 : D1 n π NB F G M → Bool
  | .inl (.inl (.inr (.inr (.inl _)))) => true
  | _ => false

omit [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem p5of_q3 (st : St1 n π NB F G M) (i : Fin n) (p : Pend1 n π NB F) (Ks : Fin n → F)
    (v : Fin π → Sec F) (c : C1 n π NB F G M) :
    (simulateQ (tau st.prog) (p5of S st i p Ks v)).IsQueryBoundP
      (fun y => isQ3 y = true ∧ c y = none) 0 := by
  classical
  simp only [p5of, simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure]
  refine q1_nb _ c _ (by simp [isQ3, fwd, qPhi]) _ fun _ => ?_
  exact q1_nb _ c _ (by simp [isQ3, fwd, qFour]) _ fun _ => isQueryBoundP_pure _ _ _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem progPt_fwd_q3 (prog : List ((Fin π → KT G) × F)) (K : Fin π → KT G) :
    progPt (n := n) (NB := NB) (M := M) prog (fwd (qThree K)) = (progOf prog K).isSome := rfl

omit [DecidableEq M] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem progPt_eq (prog : List ((Fin π → KT G) × F)) (x : D1 n π NB F G M)
    (h : progPt prog x = true) : ∃ K, x = fwd (qThree K) ∧ K ∈ prog.map Prod.fst := by
  classical
  rcases x with ((a | b | K | c | f) | aux) | de
  all_goals simp only [progPt, Bool.false_eq_true] at h
  exact ⟨K, rfl, (progOf_isSome prog K).mp h⟩

/-- **The hazard of round 2.** -/
theorem prep2_hazard [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (hb : ¬ badG s) (i : Fin n)
    (Ks : Fin n → F) :
    Pr{let z ← (implG1 S e (NB := NB) sh Y (.inl (.inr (.prep2 i Ks)))).run s}[badG z.2] ≤
      (sizeG s : ℝ≥0∞) / Fintype.card F := by
  change Pr{let z ← (run1 (prep2O S i Ks)) s}[badG z.2] ≤ _
  by_cases hmain : ∃ p, s.1.pend i = some p ∧ p.Φ = none
  · obtain ⟨p, hp, hΦ⟩ := hmain
    rw [(run1_prep2 S s hs i Ks p hp hΦ).prEvent_eq]
    refine le_trans ?_ ((batch_hit S hinj hπ (keysT s)).trans
      (ENNReal.div_le_div_right (by exact_mod_cast keysT_encard s) _))
    classical
    have hnd0 : (s.1.prog.map Prod.fst).Nodup := by
      by_contra h; exact hb (Or.inr h)
    refine le_trans (prEvent_bind_mono_of_forall_le_of_support _ _ (fun v => pure v) _
      (fun v => batch5 S v ∈ keysT s) fun v _ => ?_) (le_of_eq (by rw [bind_pure]))
    by_cases hv : batch5 S v ∈ keysT s
    · rw [prEvent_pure]
      simp only [hv, ite_true]
      exact prEvent_le_one _
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbz => hv ?_)
        bot_le
      rw [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      set W := wrB s.2 i p.b (Function.update Ks i p.Kh) v with hW
      have hw1 := mem_support_run_fst _ _ _ w hw
      simp only [p5of, simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure, support_bind,
        support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw1
      obtain ⟨Φ, -, c', -, hweq⟩ := hw1
      have hprog : w.1.2.prog = s.1.prog ++ [(batch5 S v, p.Kh)] := by rw [hweq]
      -- a batch point cached at the end was cached at the start
      have hback : ∀ K, (w.2 (fwd (qThree K))).isSome → (s.2 (fwd (qThree K))).isSome := by
        intro K hK
        by_contra hn
        have hn' : s.2 (fwd (qThree K)) = none := by simpa using hn
        have hW0 : W (fwd (qThree K)) = none := by
          rw [hW, wrB_other _ _ _ _ _ _ fun k c2 c4 => ⟨by simp [fwd, dePt], by simp [fwd, oPt]⟩]
          exact hn'
        have := ro1_frozen (fun y => isQ3 y = true) _ W (p5of_q3 S s.1 i p Ks v W) w hw
          (fwd (qThree K)) rfl hW0
        rw [this] at hK
        simp at hK
      simp only at hbz
      rcases hbz with ⟨x, hx, hxc⟩ | hnd
      · rw [hprog] at hx
        obtain ⟨K, rfl, hK⟩ := progPt_eq _ x hx
        have hKs := hback K hxc
        rw [List.map_append, List.mem_append] at hK
        rcases hK with hK | hK
        · exact absurd (Or.inl ⟨fwd (qThree K), by rw [progPt_fwd_q3, progOf_isSome]; exact hK,
            hKs⟩) hb
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hK
          rw [hK] at hKs
          exact Or.inl hKs
      · rw [hprog, List.map_append, List.nodup_append] at hnd
        right
        by_contra hnot
        refine hnd ⟨hnd0, by simp, fun a ha b hb' => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
        subst hb'
        exact fun h => hnot (h ▸ ha)
  · have hG1 : (run1 (prep2O S i Ks)) s = pure (none, s) := by
      unfold run1 prep2O
      rcases hp : s.1.pend i with _ | p
      · simp
      · have hΦ : p.Φ ≠ none := fun h => hmain ⟨p, hp, h⟩
        simp [hΦ]
    rw [hG1, prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb]
    exact bot_le

/-! ## Shapes of the steps -/

omit [DecidableEq M] [SampleableType F] in
/-- Each step keeps `prog` and `nxt`, except that round 1 may advance one `nxt` and round 2 may
program one batch. -/
theorem game1_shape (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) :
    ∀ y ∈ support ((game1 S e (NB := NB) sh Y t).run st),
      (y.2.prog = st.prog ∨ (∃ i Ks, t = .inr (.prep2 i Ks)) ∧ ∃ e', y.2.prog = st.prog ++ [e']) ∧
      (y.2.nxt = st.nxt ∨ ∃ i, t = .inr (.prep1 i) ∧
        y.2.nxt = Function.update st.nxt i (st.nxt i + 1)) := by
  intro y hy
  rcases t with x | q
  · change y ∈ support (valM st.prog x >>= fun v => pure (v, st)) at hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · cases q with
    | prep1 i =>
      change y ∈ support (prep1O e (π := π) (G := G) (M := M) i st) at hy
      unfold prep1O at hy
      split_ifs at hy
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨_, -, rfl⟩ := hy
        exact ⟨Or.inl rfl, Or.inr ⟨i, rfl, rfl⟩⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    | prep2 i Ks =>
      change y ∈ support (prep2O S i Ks st) at hy
      unfold prep2O at hy
      split at hy
      · split_ifs at hy
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
          obtain ⟨_, -, _, -, _, -, rfl⟩ := hy
          exact ⟨Or.inr ⟨⟨i, Ks, rfl⟩, _, rfl⟩, Or.inl rfl⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    | prep3 i LJ =>
      change y ∈ support (prep3O S i LJ st) at hy
      unfold prep3O at hy
      split at hy
      · split at hy
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
          obtain ⟨_, -, _, -, rfl⟩ := hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    | sign1 i m B =>
      change y ∈ support (sign1O e i m B st) at hy
      unfold sign1O at hy
      split_ifs at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl rfl, Or.inl rfl⟩
      · split at hy
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
        · split_ifs at hy
          · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
            obtain ⟨_, -, _, -, rfl⟩ := hy
            exact ⟨Or.inl rfl, Or.inl rfl⟩
          · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
            exact ⟨Or.inl rfl, Or.inl rfl⟩
    | sign2 i j ρs =>
      change y ∈ support (sign2O S sh Y i j ρs st) at hy
      unfold sign2O at hy
      split at hy
      · split_ifs at hy
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
          obtain ⟨_, -, _, -, rfl⟩ := hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    | setOff Δ δ =>
      change y ∈ support (pure ((), setOff1 st Δ δ) : OracleComp _ _) at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      unfold setOff1
      split_ifs <;> exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- A step that programs nothing keeps G1 good. -/
theorem nobad_step (t : (SF5 n π F G M).Domain) (ht : ∀ i Ks, t ≠ .inl (.inr (.prep2 i Ks)))
    (s : St1 n π NB F G M × C1 n π NB F G M) (hb : ¬ badG s) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y t).run s), ¬ badG z.2 := by
  intro z hz hbz
  have hprog : z.2.1.prog = s.1.prog := by
    rcases t with t | mR
    · obtain ⟨w, hw, hz2⟩ := run1_mem (game1 S e (NB := NB) sh Y t).run s z hz
      rw [hz2]
      rcases (game1_shape S e sh Y t s.1 w.1 (mem_support_run_fst _ _ _ w hw)).1 with h |
          ⟨⟨i, Ks, rfl⟩, -⟩
      · exact h
      · exact absurd rfl (ht i Ks)
    · obtain ⟨w, hw, hz2⟩ := run1_mem (fun st => (fun c => (c, st)) <$>
        q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1))) s z hz
      rw [hz2]
      have := mem_support_run_fst _ _ _ w hw
      rw [support_map, Set.mem_image] at this
      obtain ⟨_, -, h⟩ := this
      rw [← h]
  have hfz := implG1_frozen S e sh Y t s z hz
  rcases hbz with ⟨x, hx, hxc⟩ | hnd
  · rw [hprog] at hx
    have hsx : (s.2 x).isSome := by
      by_contra hn
      have := hfz x hx (by simpa using hn)
      rw [this] at hxc
      simp at hxc
    exact hb (Or.inl ⟨x, hx, hsx⟩)
  · rw [hprog] at hnd
    exact hb (Or.inr hnd)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem ro1_csize_le {α : Type} (p : OracleComp (H1 n π NB F G M) α) (q : ℕ)
    (hq : p.IsQueryBoundP (fun _ => True) q) (c : C1 n π NB F G M) :
    ∀ z ∈ support ((simulateQ (H1 n π NB F G M).randomOracle p).run c),
      Frost.ROM.csize z.2 ≤ Frost.ROM.csize c + q * 1 :=
  Frost.ROM.size_run_le _ (fun _ => True) Frost.ROM.csize 1
    (fun t ht => absurd trivial ht)
    (fun t _ s z hz => by
      rw [randomOracle.run_eq] at hz
      cases hx : s t with
      | some v =>
        rw [hx] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact le_self_add
      | none =>
        rw [hx] at hz
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨v, -, rfl⟩ := hz
        exact Frost.ROM.csize_cacheQuery_le _ _ _)
    p q hq c

/-- The per-step growth of `sizeG`. -/
abbrev Kstep (n π : ℕ) : ℕ := reqCost n π 1 1 + 1

theorem size_step (t : (SF5 n π F G M).Domain) (s : St1 n π NB F G M × C1 n π NB F G M) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y t).run s), sizeG z.2 ≤ sizeG s + Kstep n π := by
  intro z hz
  rcases t with t | mR
  · obtain ⟨w, hw, hz2⟩ := run1_mem (game1 S e (NB := NB) sh Y t).run s z hz
    rw [hz2]
    unfold sizeG
    have hb := gameStep1_bound S e (fun _ : D1 n π NB F G M => True) 1 1
      (fun _ _ => Nat.one_pos) (fun _ _ => Nat.one_pos) sh Y t s.1
    have hc := ro1_csize_le _ _ (hb.mono (show (if t.isLeft = true then 1 else reqCost n π 1 1) ≤
      reqCost n π 1 1 by split_ifs <;> simp [reqCost])) s.2 w hw
    have hsh := game1_shape S e sh Y t s.1 w.1 (mem_support_run_fst _ _ _ w hw)
    have hl : (w.1.2.prog.length : ℕ∞) ≤ s.1.prog.length + 1 := by
      rcases hsh.1 with h | ⟨-, e', h⟩
      · rw [h]; exact le_self_add
      · rw [h]; simp
    simp only [mul_one] at hc
    calc Frost.ROM.csize w.2 + (w.1.2.prog.length : ℕ∞)
        ≤ (Frost.ROM.csize s.2 + reqCost n π 1 1) + (s.1.prog.length + 1) := add_le_add hc hl
      _ = Frost.ROM.csize s.2 + s.1.prog.length + Kstep n π := by
          simp only [Kstep]; push_cast; ring
  · obtain ⟨w, hw, hz2⟩ := run1_mem (fun st => (fun c => (c, st)) <$>
        q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1))) s z hz
    rw [hz2]
    unfold sizeG
    have hq : ((fun c => (c, s.1)) <$> q1 (fwd (qTwo mR.2 (Y + s.1.off.1 • S.g) mR.1)) :
        OracleComp (H1 n π NB F G M) _).IsQueryBoundP (fun _ => True) 1 := by
      rw [map_eq_bind_pure_comp]
      unfold q1
      rw [isQueryBoundP_query_bind_iff]
      simp
    have hc := ro1_csize_le _ 1 hq s.2 w hw
    have hp : w.1.2.prog = s.1.prog := by
      have := mem_support_run_fst _ _ _ w hw
      rw [support_map, Set.mem_image] at this
      obtain ⟨_, -, h⟩ := this
      rw [← h]
    rw [hp]
    simp only [mul_one, Nat.cast_one] at hc
    calc Frost.ROM.csize w.2 + (s.1.prog.length : ℕ∞)
        ≤ (Frost.ROM.csize s.2 + 1) + s.1.prog.length := add_le_add hc le_rfl
      _ ≤ Frost.ROM.csize s.2 + s.1.prog.length + Kstep n π := by
          have : (1 : ℕ∞) ≤ Kstep n π := by simp [Kstep]
          calc Frost.ROM.csize s.2 + 1 + s.1.prog.length
              = Frost.ROM.csize s.2 + s.1.prog.length + 1 := by ring
            _ ≤ _ := add_le_add le_rfl this

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- Every computation makes zero queries that satisfy the always-false predicate. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α) :
    oa.IsQueryBoundP (fun _ => ¬ True) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k _ =>
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp), fun u => ?_⟩
    simp

omit [SampleableType F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
theorem badG_init : ¬ badG ((St1.init, ∅) : St1 n π NB F G M × C1 n π NB F G M) := by
  rintro (⟨x, -, hx⟩ | hnd)
  · simp at hx
  · exact hnd (by simp [St1.init])

/-- **The bad event of G1's run.** -/
theorem hazG1 [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π) {α : Type}
    (oa : OracleComp (SF5 n π F G M) α) (N : ℕ) (hN : oa.IsQueryBoundP (fun _ => True) N) :
    Pr{let z ← (simulateQ (implG1 S e (NB := NB) sh Y) oa).run (St1.init, ∅)}[badG z.2] ≤
      N * (((N * Kstep n π : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have h := Frost.ROM.prEvent_bad_run_le (implG1 S e (NB := NB) sh Y) (fun _ => True) Inv12 sizeG
    badG (Kstep n π : ℕ∞) (fun k => (k : ℝ≥0∞) / Fintype.card F)
    (fun a b hab => ENNReal.div_le_div_right (by exact_mod_cast hab) _)
    (fun t _ s hs _ z hz => implG1_preserves S e sh Y t s hs z hz)
    (fun t _ s _ _ z hz => size_step S e sh Y t s z hz)
    (fun t _ s hs hb => by
      by_cases hp : ∃ i Ks, t = .inl (.inr (.prep2 i Ks))
      · obtain ⟨i, Ks, rfl⟩ := hp
        exact prep2_hazard S e sh Y hinj hπ s hs hb i Ks
      · push Not at hp
        rw [prEvent_eq_zero_of_forall_mem_support _ _ (nobad_step S e sh Y t hp s hb)]
        exact bot_le)
    oa N hN (isQueryBoundP_false oa) (St1.init, ∅) inv12_init badG_init
  refine h.trans (le_of_eq ?_)
  congr 2
  simp [sizeG, Frost.ROM.csize, St1.init]

/-! ## The fill -/

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Field F] in
theorem coord_unif [Finite F] (i : Fin n) (P : (Fin π → Sec F) → Prop) :
    Pr{let g ← ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)}[P (g i)] =
      Pr{let x ← ($ᵗ (Fin π → Sec F) : ProbComp _)}[P x] := by
  have := Fintype.ofFinite F
  have e1 := (unif_update (X := Fin π → Sec F) i (fun g => (pure (P (g i)) : ProbComp Prop))).symm
  have e2 : (($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
      ($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun x =>
        (pure (P ((Function.update g i x) i)) : ProbComp Prop)) =ᵈ
      (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun x => (pure (P x) : ProbComp Prop)) := by
    simp only [Function.update_self]
    exact Frost.Plain.PedPoP.bind_const_evalDistEq' _ _
  have := (e1.trans e2).prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
  exact this

omit [DecidableEq F] [DecidableEq G] in
theorem pair_coll [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (i j : Fin n) (hij : i ≠ j) :
    Pr{let g ← ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)}[batch5 S (g i) = batch5 S (g j)] ≤
      1 / Fintype.card F := by
  classical
  have e1 := (unif_update (X := Fin π → Sec F) i
    (fun g => (pure (batch5 S (g i) = batch5 S (g j)) : ProbComp Prop))).symm
  have e2 := e1.prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    Function.update_self, Function.update_of_ne hij.symm] at e2
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [e2]
  have h := prEvent_bind_le_of_forall_le_of_support (m := ProbComp)
    ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) (fun g => ($ᵗ (Fin π → Sec F) : ProbComp _) >>=
      fun x => (pure (batch5 S x = batch5 S (g j)) : ProbComp Prop)) (fun b => b)
    (ε := 1 / Fintype.card F) fun g _ => by
      have := batch_hit S hinj hπ {batch5 S (g j)}
      rw [Set.encard_singleton] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by norm_num)))
      simp only [Set.mem_singleton_iff, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
        pure_bind]
  refine le_trans (le_of_eq ?_) h
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem filterMap_dup {α β : Type} (f : α → Option β) :
    ∀ L : List α, L.Nodup → ¬ (L.filterMap f).Nodup →
      ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ (f a).isSome ∧ f a = f b := by
  classical
  intro L
  induction L with
  | nil => intro _ h; exact absurd List.nodup_nil h
  | cons x L ih =>
    intro hnd hdup
    rw [List.nodup_cons] at hnd
    rcases hfx : f x with _ | y
    · rw [List.filterMap_cons_none hfx] at hdup
      obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := ih hnd.2 hdup
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, h1, h2⟩
    · rw [List.filterMap_cons_some hfx, List.nodup_cons] at hdup
      by_cases hy : y ∈ L.filterMap f
      · obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
        refine ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, fun h => hnd.1 (h ▸ hb),
          by simp [hfx], by rw [hfx, hfb]⟩
      · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := ih hnd.2 fun h => hdup ⟨hy, h⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, h1, h2⟩

omit [SampleableType F] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pendKeys_toSt5 (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F) :
    (pendPts S (toSt5 s.1 s.2 g)).map Prod.fst = (List.finRange n).filterMap fun i =>
      (s.1.pend i).bind fun p => if p.Φ = none then some (batch5 S (g i)) else none := by
  classical
  rw [pendPts_eq, List.map_filterMap]
  congr 1
  funext i
  simp only [pendE, toSt5]
  rcases s.1.pend i with _ | p
  · rfl
  · by_cases hΦ : p.Φ = none <;> simp [hΦ]

omit [DecidableEq F] [DecidableEq M] in
/-- **The bad event of the fill.** -/
theorem fill_bad [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (s : St1 n π NB F G M × C1 n π NB F G M) (hb : ¬ badG s) (hn : ∀ i, s.1.nxt i < NB) :
    Pr{let g ← ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)}[bad2 S NB (h12 s g)] ≤
      n * ((sizeG s : ℝ≥0∞) / Fintype.card F) + ((n * n : ℕ) : ℝ≥0∞) * (1 / Fintype.card F) := by
  classical
  classical
  have hnd0 : (s.1.prog.map Prod.fst).Nodup := by by_contra h; exact hb (Or.inr h)
  have himp : ∀ g : Fin n → Fin π → Sec F, bad2 S NB (h12 s g) →
      (∃ i ∈ (Finset.univ : Finset (Fin n)), batch5 S (g i) ∈ keysT s) ∨
      (∃ p ∈ (Finset.univ : Finset (Fin n)).offDiag, batch5 S (g p.1) = batch5 S (g p.2)) := by
    intro g hbad
    have hmemf : ∀ K, K ∈ (pendPts S (toSt5 s.1 s.2 g)).map Prod.fst → ∃ i, K = batch5 S (g i) := by
      intro K hK
      rw [pendKeys_toSt5, List.mem_filterMap] at hK
      obtain ⟨i, -, hi⟩ := hK
      rcases hp : s.1.pend i with _ | p
      · rw [hp] at hi; simp at hi
      · rw [hp] at hi
        by_cases hΦ : p.Φ = none
        · simp [hΦ] at hi; exact ⟨i, hi.symm⟩
        · simp [hΦ] at hi
    rcases hbad with ⟨x, hx, hxc⟩ | hdup | ⟨i, hi⟩
    · rw [progv_or_isSome] at hx
      obtain ⟨Kb, rfl, hKb⟩ := hx
      have hc : (s.2 (fwd (qThree Kb))).isSome := by simpa [h12, c5of] using hxc
      rw [List.map_append, List.mem_append] at hKb
      rcases hKb with hK | hK
      · exact absurd (Or.inl ⟨fwd (qThree Kb), by rw [progPt_fwd_q3, progOf_isSome]; exact hK, hc⟩)
          hb
      · obtain ⟨i, rfl⟩ := hmemf _ hK
        exact Or.inl ⟨i, Finset.mem_univ _, Or.inl hc⟩
    · simp only [h12] at hdup
      rw [List.map_append, List.nodup_append] at hdup
      by_cases hpend : ((pendPts S (toSt5 s.1 s.2 g)).map Prod.fst).Nodup
      · have : ¬ ∀ a ∈ s.1.prog.map Prod.fst, ∀ b ∈ (pendPts S (toSt5 s.1 s.2 g)).map Prod.fst,
            a ≠ b := fun h => hdup ⟨hnd0, hpend, h⟩
        push Not at this
        obtain ⟨a, ha, b, hb', rfl⟩ := this
        obtain ⟨i, rfl⟩ := hmemf _ hb'
        exact Or.inl ⟨i, Finset.mem_univ _, Or.inr ha⟩
      · rw [pendKeys_toSt5] at hpend
        obtain ⟨a, -, b, -, hab, hfa, hfab⟩ := filterMap_dup _ _ (List.nodup_finRange n) hpend
        right
        refine ⟨(a, b), by simp [hab], ?_⟩
        rcases hpa : s.1.pend a with _ | pa
        · simp [hpa] at hfa
        · rcases hpb : s.1.pend b with _ | pb
          · simp only [hpa, Option.bind_some, hpb, Option.bind_none, ite_eq_right_iff, reduceCtorEq,
              imp_false, Option.isSome_ite] at hfab hfa
            exact absurd hfab (by simp [hfa])
          · simp only [hpa, hpb, Option.bind_some] at hfab hfa
            by_cases ha' : pa.Φ = none
            · by_cases hb'' : pb.Φ = none
              · simpa [ha', hb''] using hfab
              · simp [ha', hb''] at hfab
            · simp [ha'] at hfa
    · exfalso
      simp only [h12, toSt5] at hi
      have := hn i
      have h2 : π * NB ≤ π * s.1.nxt i := hi
      have := Nat.le_of_mul_le_mul_left h2 hπ
      omega
  refine (prEvent_mono _ _ _ himp).trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · refine (prEvent_exists_finset_le _ _ _).trans ?_
    calc ∑ i ∈ (Finset.univ : Finset (Fin n)),
          Pr{let g ← ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)}[batch5 S (g i) ∈ keysT s]
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), (sizeG s : ℝ≥0∞) / Fintype.card F := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coord_unif i (fun x => batch5 S x ∈ keysT s)]
          exact (batch_hit S hinj hπ (keysT s)).trans
            (ENNReal.div_le_div_right (by exact_mod_cast keysT_encard s) _)
      _ = n * ((sizeG s : ℝ≥0∞) / Fintype.card F) := by simp
  · refine (prEvent_exists_finset_le _ _ _).trans ?_
    calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          Pr{let g ← ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)}[batch5 S (g p.1) = batch5 S (g p.2)]
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, 1 / (Fintype.card F : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_offDiag] at hp
          exact pair_coll S hinj hπ p.1 p.2 hp.2.2
      _ ≤ ((n * n : ℕ) : ℝ≥0∞) * (1 / Fintype.card F) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have : (Finset.univ : Finset (Fin n)).offDiag.card ≤ n * n := by
            rw [Finset.offDiag_card]; simp
          exact_mod_cast this

/-! ## Counting -/

/-- A request to the honest participants. -/
def isReq : (SF5 n π F G M).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem emb_bound (P : (S5 n π F G M).Domain → Prop) [DecidablePred P]
    (P' : (SF5 n π F G M).Domain → Prop) [DecidablePred P'] (hPP : ∀ t, P' (.inl t) ↔ P t)
    {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ q, oa.IsQueryBoundP P q → (simulateQ embF oa).IsQueryBoundP P' q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro q hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    change (liftM (OracleSpec.query (spec := SF5 n π F G M) (.inl t)) >>=
        _ : OracleComp _ _).IsQueryBoundP _ _
    rw [isQueryBoundP_query_bind_iff]
    simp only [hPP]
    exact ⟨hq.1, fun u => ih u _ (hq.2 u)⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem bound_add {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ a b, oa.IsQueryBoundP (fun t => t.isLeft = true) a →
      oa.IsQueryBoundP (fun t => t.isRight = true) b →
          oa.IsQueryBoundP (fun _ => True) (a + b) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro a b ha hb
    rw [isQueryBoundP_query_bind_iff] at ha hb ⊢
    rcases t with x | q
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at ha
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hb
      refine ⟨Or.inr (by omega), fun u => ?_⟩
      simp only [ite_true]
      exact (ih u _ _ (ha.2 u) (hb.2 u)).mono (by omega)
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at ha
      simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hb
      refine ⟨Or.inr (by omega), fun u => ?_⟩
      simp only [ite_true]
      exact (ih u _ _ (ha.2 u) (hb.2 u)).mono (by omega)

variable (A : Forger5 n π F G M) {qH qO : ℕ}
  (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
  (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
include hH hO in
theorem oaF_bound_all (ω : A.Tape) :
    (oaF S e A ω sh Y).IsQueryBoundP (fun _ => True) (qH + qO + 1) := by
  unfold oaF
  refine isQueryBoundP_bind (emb_bound (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) _ _
    (bound_add _ _ _ (hH _ _ _ _) (hO _ _ _ _))) fun r _ => ?_
  refine (isQueryBoundP_bind (show (liftM (OracleSpec.query (spec := SF5 n π F G M)
    (.inr (r.1, r.2.1))) : OracleComp _ F).IsQueryBoundP (fun _ => True) 1 by simp) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by simp)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
include hO in
theorem oaF_bound_req (ω : A.Tape) :
    (oaF S e A ω sh Y).IsQueryBoundP (fun t => isReq t = true) qO := by
  unfold oaF
  refine (isQueryBoundP_bind (emb_bound (fun t => t.isRight = true) (fun t => isReq t = true)
    (fun t => by rcases t with x | q <;> simp [isReq]) _ _ (hO _ _ _ _)) fun r _ => ?_).mono
    (show qO + 0 ≤ qO by simp)
  refine (isQueryBoundP_bind (show (liftM (OracleSpec.query (spec := SF5 n π F G M)
    (.inr (r.1, r.2.1))) : OracleComp _ F).IsQueryBoundP (fun t => isReq t = true) 0 by
      rw [isQueryBoundP_query_iff]; intro h; exact absurd h (by simp [isReq]))
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)

omit [SampleableType F] in
theorem sum_update_succ (f : Fin n → ℕ) (i : Fin n) :
    (∑ j, ((Function.update f i (f i + 1) j : ℕ) : ℕ∞)) = (∑ j, (f j : ℕ∞)) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ x ∈ Finset.univ.erase i, ((Function.update f i (f i + 1) x : ℕ) : ℕ∞) =
      ∑ x ∈ Finset.univ.erase i, (f x : ℕ∞) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  push_cast
  ring

/-- **The batch counters stay below the number of requests.** -/
theorem nxt_bound {α : Type} (oa : OracleComp (SF5 n π F G M) α) (q : ℕ)
    (hq : oa.IsQueryBoundP (fun t => isReq t = true) q) :
    ∀ z ∈ support ((simulateQ (implG1 S e (NB := NB) sh Y) oa).run (St1.init, ∅)), ∀ i,
      z.2.1.nxt i ≤ q := by
  intro z hz i
  have h := Frost.ROM.size_run_le (implG1 S e (NB := NB) sh Y) (fun t => isReq t = true)
    (fun s : St1 n π NB F G M × C1 n π NB F G M => ∑ j, (s.1.nxt j : ℕ∞)) 1
    (fun t ht s z hz => by
      rcases t with (x | q') | mR
      · obtain ⟨w, hw, hz2⟩ := run1_mem (game1 S e (NB := NB) sh Y (.inl x)).run s z hz
        rw [hz2]
        rcases (game1_shape S e sh Y (.inl x) s.1 w.1 (mem_support_run_fst _ _ _ w hw)).2 with
          h | ⟨i, hi, -⟩
        · simp only [h]; exact le_rfl
        · cases hi
      · simp [isReq] at ht
      · obtain ⟨w, hw, hz2⟩ := run1_mem (fun st => (fun c => (c, st)) <$>
          q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1))) s z hz
        rw [hz2]
        have := mem_support_run_fst _ _ _ w hw
        rw [support_map, Set.mem_image] at this
        obtain ⟨_, -, h⟩ := this
        rw [← h])
    (fun t _ s z hz => by
      rcases t with t | mR
      · obtain ⟨w, hw, hz2⟩ := run1_mem (game1 S e (NB := NB) sh Y t).run s z hz
        rw [hz2]
        rcases (game1_shape S e sh Y t s.1 w.1 (mem_support_run_fst _ _ _ w hw)).2 with
          h | ⟨i, -, h⟩
        · simp only [h]; exact le_self_add
        · simp only [h]; rw [sum_update_succ]
      · obtain ⟨w, hw, hz2⟩ := run1_mem (fun st => (fun c => (c, st)) <$>
          q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1))) s z hz
        rw [hz2]
        have := mem_support_run_fst _ _ _ w hw
        rw [support_map, Set.mem_image] at this
        obtain ⟨_, -, h⟩ := this
        rw [← h]; exact le_self_add)
    oa q hq (St1.init, ∅) z hz
  simp only [St1.init, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one] at h
  have hi : (z.2.1.nxt i : ℕ∞) ≤ ∑ j, (z.2.1.nxt j : ℕ∞) :=
    Finset.single_le_sum (f := fun j => (z.2.1.nxt j : ℕ∞)) (fun j _ => zero_le) (Finset.mem_univ i)
  exact_mod_cast hi.trans h

/-- `sizeG` at the end of a run. -/
theorem sizeG_bound {α : Type} (oa : OracleComp (SF5 n π F G M) α) (N : ℕ)
    (hN : oa.IsQueryBoundP (fun _ => True) N) :
    ∀ z ∈ support ((simulateQ (implG1 S e (NB := NB) sh Y) oa).run (St1.init, ∅)),
      sizeG z.2 ≤ (N * Kstep n π : ℕ) := by
  intro z hz
  have h := Frost.ROM.size_run_le (implG1 S e (NB := NB) sh Y) (fun _ => True) sizeG
    (Kstep n π : ℕ∞) (fun t ht => absurd trivial ht)
    (fun t _ s z hz => size_step S e sh Y t s z hz) oa N hN (St1.init, ∅) z hz
  have h0 : sizeG ((St1.init, ∅) : St1 n π NB F G M × C1 n π NB F G M) = 0 := by
    simp [sizeG, Frost.ROM.csize, St1.init]
  rw [h0, zero_add] at h
  exact_mod_cast h

/-- The hop's bad term. -/
noncomputable def badHop (n π qH qO : ℕ) (q : ℕ) : ℝ≥0∞ :=
  (qH + qO + 1 : ℕ) * ((((qH + qO + 1) * Kstep n π : ℕ) : ℝ≥0∞) / q) +
    (n * ((((qH + qO + 1) * Kstep n π : ℕ) : ℝ≥0∞) / q) + ((n * n : ℕ) : ℝ≥0∞) * (1 / q))

include hH hO in
/-- **The bad term of the hop, for a fixed key and tape.** -/
theorem bad_inner [Fintype F] (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (hNB : qO < NB) (ω : A.Tape) :
    Pr{let z ← (simulateQ (implG1 S e (NB := NB) sh Y) (oaF S e A ω sh Y)).run (St1.init, ∅);
       let s' ← fill12 z.2}[bad2 S NB s'] ≤ badHop n π qH qO (Fintype.card F) := by
  set A1 := (simulateQ (implG1 S e (NB := NB) sh Y) (oaF S e A ω sh Y)).run (St1.init, ∅)
    with hA1
  set N := qH + qO + 1 with hNdef
  have hNb := oaF_bound_all S e sh Y A hH hO ω
  have key : Pr{let y ← A1 >>= fun z => fill12 z.2}[bad2 S NB y] ≤ badHop n π qH qO
      (Fintype.card F) := by
    refine (prEvent_bind_le_prEvent_add_of_support A1 (fun z => fill12 z.2) (fun z => badG z.2)
      (bad2 S NB) (ε := n * (((N * Kstep n π : ℕ) : ℝ≥0∞) / Fintype.card F) +
        ((n * n : ℕ) : ℝ≥0∞) * (1 / Fintype.card F)) fun z hz hbz => ?_).trans ?_
    · unfold fill12
      rw [prEvent_map]
      refine (fill_bad S hinj hπ z.2 hbz fun i => ?_).trans ?_
      · exact lt_of_le_of_lt (nxt_bound S e sh Y _ qO (oaF_bound_req S e sh Y A hO ω) z hz i) hNB
      · gcongr
        exact_mod_cast sizeG_bound S e sh Y _ N hNb z hz
    · unfold badHop
      exact add_le_add (hazG1 S e sh Y hinj hπ _ N hNb) le_rfl
  refine le_trans (le_of_eq ?_) key
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

end Frost.Fig5
