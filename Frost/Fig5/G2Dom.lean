import Frost.Fig5.G2

/-!
  # FROST-Interactive, exact Fig. 5: G2 dominates G0 until `bad2`

  `dom2`: `QueryImpl.DominatedUntilBad (impl2 …) (impl0 …) (f2 S) ⊤ (bad2 S NB)`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## Lookups -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] in
theorem progOf_append (A B : List ((Fin π → KT G) × F)) (Kb : Fin π → KT G) :
    progOf (A ++ B) Kb = (progOf A Kb).or (progOf B Kb) := by
  unfold progOf
  rw [List.find?_append]
  cases List.find? _ A <;> simp

omit [DecidableEq M] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] in
theorem progv_append (A B : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    progv (A ++ B) x = (progv A x).or (progv B x) := by
  classical
  unfold progv
  split
  · exact progOf_append A B _
  · rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] in
theorem progOf_eq_of_mem (A : List ((Fin π → KT G) × F)) (hA : (A.map Prod.fst).Nodup)
    (p : (Fin π → KT G) × F) (hp : p ∈ A) : progOf A p.1 = some p.2 := by
  induction A with
  | nil => simp at hp
  | cons a A ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hA
    unfold progOf
    rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · have hne : a.1 ≠ p.1 := fun h => hA.1 ⟨p, hp', h.symm⟩
      simp only [hne, decide_false]
      exact ih hA.2 hp'

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] in
theorem progOf_eq_none (A : List ((Fin π → KT G) × F)) (Kb : Fin π → KT G)
    (h : ∀ p ∈ A, p.1 ≠ Kb) : progOf A Kb = none := by
  unfold progOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp
  simpa using h p hp

omit [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] in
/-- With distinct keys, the lookup does not depend on the order. -/
theorem progOf_perm {A B : List ((Fin π → KT G) × F)} (h : A.Perm B) (hA : (A.map Prod.fst).Nodup)
    (Kb : Fin π → KT G) : progOf A Kb = progOf B Kb := by
  classical
  have hB : (B.map Prod.fst).Nodup := (h.map Prod.fst).nodup_iff.mp hA
  by_cases hk : ∃ p ∈ A, p.1 = Kb
  · obtain ⟨p, hp, rfl⟩ := hk
    rw [progOf_eq_of_mem A hA p hp, progOf_eq_of_mem B hB p (h.subset hp)]
  · push Not at hk
    rw [progOf_eq_none A Kb hk, progOf_eq_none B Kb fun p hp => hk p (h.symm.subset hp)]

omit [DecidableEq M] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] in
theorem progv_perm {A B : List ((Fin π → KT G) × F)} (h : A.Perm B) (hA : (A.map Prod.fst).Nodup)
    (x : D5 n π F G M) : progv A x = progv B x := by
  classical
  unfold progv
  split
  · exact progOf_perm h hA _
  · rfl

/-! ## Runs -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The output of a stateful simulation is a possible output of the computation: every outcome of
`(simulateQ impl oa).run s` has its first component in the support of `oa`. -/
theorem mem_support_run_fst {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) :
    ∀ s, ∀ z ∈ support ((simulateQ impl oa).run s), z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, -, hz⟩ := hz
    rw [mem_support_bind_iff]
    exact ⟨p.1, by simp, ih p.1 p.2 z hz⟩

/-! ## Pending batches -/

/-- The pending batch of `i`. -/
def pendE (st : St5 n π F G M) (i : Fin n) : Option ((Fin π → KT G) × F) :=
  match st.pend i with
  | some p => if p.Φ = none then some (batch5 S p.sec, p.Kh) else none
  | none => none

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The pending batches `pendPts` are the `filterMap` of `pendE` over the participants. -/
theorem pendPts_eq (st : St5 n π F G M) : pendPts S st = (List.finRange n).filterMap (pendE S st) :=
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pendPts_congr {st st' : St5 n π F G M} (h : ∀ i, pendE S st' i = pendE S st i) :
    pendPts S st' = pendPts S st := by
  classical
  rw [pendPts_eq, pendPts_eq]
  congr 1
  funext i
  exact h i

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pendE_of_pend {st st' : St5 n π F G M} (h : st'.pend = st.pend) (i : Fin n) :
    pendE S st' i = pendE S st i := by
  unfold pendE; rw [h]

omit [DecidableEq M] in
/-- The honest steps other than `prep1` and `prep2` keep the pending batches. -/
theorem honest5_pend [SampleableType F] (sh : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (hq : ∀ i, q ≠ .prep1 i) (hq' : ∀ i Ks, q ≠ .prep2 i Ks) (st : St5 n π F G M) :
    ∀ y ∈ support ((honest5 S e sh Y q).run st), pendPts S y.2 = pendPts S st ∧ y.2.nxt =
        st.nxt := by
  classical
  intro y hy
  suffices h : (∀ l, pendE S y.2 l = pendE S st l) ∧ y.2.nxt = st.nxt from
    ⟨pendPts_congr S h.1, h.2⟩
  cases q with
  | prep1 i => exact absurd rfl (hq i)
  | prep2 i Ks => exact absurd rfl (hq' i Ks)
  | prep3 i LJ =>
    change y ∈ support (prep3G S i LJ st) at hy
    unfold prep3G at hy
    split at hy
    · rename_i p hp
      split at hy
      · rename_i Φ hΦ
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨ok, -, rfl⟩ := hy
        refine ⟨fun l => ?_, rfl⟩
        unfold pendE
        by_cases hl : l = i
        · subst hl; simp [hp, hΦ]
        · simp [Function.update_of_ne hl]
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
  | sign1 i m B =>
    change y ∈ support (sign1G e i m B st) at hy
    unfold sign1G at hy
    split_ifs at hy
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
    · split at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
      · split_ifs at hy
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
          obtain ⟨_, -, rfl⟩ := hy
          exact ⟨fun _ => rfl, rfl⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
  | sign2 i j ρs =>
    change y ∈ support (sign2G S sh Y i j ρs st) at hy
    unfold sign2G at hy
    split at hy
    · split_ifs at hy
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨_, -, rfl⟩ := hy
        exact ⟨fun _ => rfl, rfl⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun _ => rfl, rfl⟩
  | setOff Δ δ =>
    change y ∈ support (pure ((), setOff5 st Δ δ) : OracleComp _ _) at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    unfold setOff5
    split_ifs <;> exact ⟨fun _ => rfl, rfl⟩

/-! ## Steps that leave the batches alone -/

variable [SampleableType F]

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem ovl_or (prog P : List ((Fin π → KT G) × F)) (c : C5 n π F G M) (x : D5 n π F G M) :
    ovl prog (progv P) c x = ((progv prog x).or (progv P x)).or (c x) := by
  classical
  rw [ovl_apply, Option.or_assoc]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem hitC_iff (prog P : List ((Fin π → KT G) × F)) (c : C5 n π F G M) :
    hitC prog (progv P) c ↔ ∃ x, ((progv prog x).or (progv P x)).isSome ∧ (c x).isSome := by
  unfold hitC
  simp only [Option.isSome_or, Bool.or_eq_true]

theorem step2_dom (NB : ℕ) (extra : List ((Fin π → KT G) × F)) {α : Type}
    (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M)) (s : S2 n π F G M)
    (hp : ∀ y ∈ support (p s.1), ∀ c', ¬ bad2 S NB (y.2, c', s.2.2 ++ extra) → ∀ x : D5 n π F G M,
      (progv (s.2.2 ++ extra) x).or (progv (pendPts S y.2) x) =
        (progv s.2.2 x).or (progv (pendPts S s.1) x))
    (Q : α × (St5 n π F G M × C5 n π F G M) → Prop) :
    Pr{let z ← (fun z => (z.1, (z.2.1, z.2.2.1, s.2.2 ++ extra))) <$> (run2 p) s}[
        Q (z.1, f2 S z.2) ∧ ¬ bad2 S NB z.2] ≤
      Pr{let z ← (run0 p) (f2 S s)}[Q z] := by
  have e1 : (fun z => (z.1, (z.2.1, z.2.2.1, s.2.2 ++ extra))) <$> (run2 p) s =
      (fun z => (z.1.1, (z.1.2, z.2, s.2.2 ++ extra))) <$>
      (simulateQ (valRO s.2.2) (p s.1)).run s.2.1 := by
    simp [run2, map_eq_bind_pure_comp]
  have e2 : (run0 p) (f2 S s) = (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (H5 n π F G M).romImpl (p s.1)).run (ovl s.2.2 (progv (pendPts S s.1)) s.2.1) := by
    simp [run0, f2, map_eq_bind_pure_comp]
  rw [e1, e2, prEvent_map, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => (fun w : (α × St5 n π F G M) × C5 n π F G M => Q (w.1.1, (w.1.2, w.2)))
      (z.1, ovl s.2.2 (progv (pendPts S s.1)) z.2) ∧ ¬ hitC s.2.2 (progv (pendPts S s.1)) z.2)
    fun z hz h => ?_) (valRO_dominated s.2.2 (progv (pendPts S s.1)) (p s.1) s.2.1
      (fun w : (α × St5 n π F G M) × C5 n π F G M => Q (w.1.1, (w.1.2, w.2))))
  have hk := hp z.1 (mem_support_run_fst _ _ _ z hz) z.2 h.2
  have hov : ovl (s.2.2 ++ extra) (progv (pendPts S z.1.2)) z.2 =
      ovl s.2.2 (progv (pendPts S s.1)) z.2 := by
    ext x : 1
    rw [ovl_or, ovl_or, hk x]
  simp only [f2, hov] at h
  refine ⟨h.1, fun hh => h.2 (Or.inl ?_)⟩
  rw [hitC_iff] at hh ⊢
  obtain ⟨x, h1, h2⟩ := hh
  exact ⟨x, by rw [hk x]; exact h1, h2⟩

theorem run2_dom (NB : ℕ) {α : Type}
    (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M)) (s : S2 n π F G M)
    (hp : ∀ y ∈ support (p s.1), pendPts S y.2 = pendPts S s.1)
    (Q : α × (St5 n π F G M × C5 n π F G M) → Prop) :
    Pr{let z ← (run2 p) s}[Q (z.1, f2 S z.2) ∧ ¬ bad2 S NB z.2] ≤
      Pr{let z ← (run0 p) (f2 S s)}[Q z] := by
  have h := step2_dom S NB [] p s (fun y hy c' _ x => by rw [List.append_nil, hp y hy]) Q
  have e : (fun z => (z.1, (z.2.1, z.2.2.1, s.2.2 ++ []))) <$> (run2 p) s = (run2 p) s := by
    simp [run2, map_eq_bind_pure_comp]
  rw [e] at h
  exact h

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem filterMap_perm_remove {α β : Type} (f g : α → Option β) (i : α) (e : β)
    (hi : f i = some e) (hg : g i = none) (hne : ∀ l, l ≠ i → g l = f l) :
    ∀ L : List α, L.Nodup → i ∈ L → (L.filterMap f).Perm (e :: L.filterMap g) := by
  classical
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons a L ih =>
    intro hnd hmem
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hL
    · rw [List.filterMap_cons_some hi, List.filterMap_cons_none hg]
      have : L.filterMap f = L.filterMap g := by
        refine List.filterMap_congr fun l hl => ?_
        exact (hne l fun h => hnd.1 (h ▸ hl)).symm
      rw [this]
    · have hai : a ≠ i := fun h => hnd.1 (h ▸ hL)
      have hfg : g a = f a := hne a hai
      rcases hfa : f a with _ | b
      · rw [List.filterMap_cons_none hfa, List.filterMap_cons_none (hfg.trans hfa)]
        exact ih hnd.2 hL
      · rw [List.filterMap_cons_some hfa, List.filterMap_cons_some (hfg.trans hfa)]
        exact ((ih hnd.2 hL).cons b).trans (List.Perm.swap e b _)

omit [SampleableType F] [DecidableEq F] [DecidableEq M] in
theorem prep2_keys (NB : ℕ) (i : Fin n) (Ks : Fin n → F) (s : S2 n π F G M)
    (y : Option ((Fin π → PT G) × (Fin π → F × F)) × St5 n π F G M)
    (hy : y ∈ support (prep2G S i Ks s.1)) (c' : C5 n π F G M)
    (hb : ¬ bad2 S NB (y.2, c', s.2.2 ++ newProg S s.1 i)) (x : D5 n π F G M) :
    (progv (s.2.2 ++ newProg S s.1 i) x).or (progv (pendPts S y.2) x) =
      (progv s.2.2 x).or (progv (pendPts S s.1) x) := by
  classical
  unfold prep2G at hy
  rcases hp : s.1.pend i with _ | p
  · rw [hp] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp [newProg, hp]
  · rw [hp] at hy
    simp only at hy
    by_cases hΦ : p.Φ = none
    · rw [ite_eq_left hΦ] at hy
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨Φ, -, c, -, hyeq⟩ := hy
      have hpend : y.2.pend = Function.update s.1.pend i
          (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh }) := by
        rw [hyeq]
      have hnew : newProg S s.1 i = [(batch5 S p.sec, p.Kh)] := by simp [newProg, hp, hΦ]
      rw [hnew] at hb ⊢
      have hperm : (pendPts S s.1).Perm ((batch5 S p.sec, p.Kh) :: pendPts S y.2) := by
        rw [pendPts_eq, pendPts_eq]
        refine filterMap_perm_remove _ _ i _ ?_ ?_ ?_ _ (List.nodup_finRange n)
          (List.mem_finRange i)
        · simp [pendE, hp, hΦ]
        · simp [pendE, hpend]
        · intro l hl; simp [pendE, hpend, Function.update_of_ne hl]
      have hnd : (((s.2.2 ++ [(batch5 S p.sec, p.Kh)]) ++ pendPts S y.2).map Prod.fst).Nodup := by
        by_contra h
        exact hb (Or.inr (Or.inl h))
      rw [← progv_append, ← progv_append]
      refine progv_perm ?_ hnd x
      rw [List.append_assoc]
      exact List.Perm.append_left _ (by simpa using hperm.symm)
    · rw [ite_eq_right hΦ] at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [newProg, hp, hΦ]

/-! ## Round 1 -/

/-- G2's (and G0's) state after round 1. -/
def st1' (st : St5 n π F G M) (i : Fin n) (sec : Fin π → Sec F) (Kh : F) : St5 n π F G M :=
  { st with
    nxt := Function.update st.nxt i (st.nxt i + π)
    pend := Function.update st.pend i (some ⟨st.nxt i, sec, Kh, none, fun _ => 0⟩) }

omit [SampleableType F] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pendPts_prep1 (st : St5 n π F G M) (i : Fin n) (hp : st.pend i = none)
    (sec : Fin π → Sec F) (Kh : F) :
    (pendPts S (st1' st i sec Kh)).Perm ((batch5 S sec, Kh) :: pendPts S st) := by
  classical
  rw [pendPts_eq, pendPts_eq]
  refine filterMap_perm_remove _ _ i _ ?_ ?_ ?_ _ (List.nodup_finRange n) (List.mem_finRange i)
  · simp [pendE, st1']
  · simp [pendE, hp]
  · intro l hl; simp [pendE, st1', Function.update_of_ne hl]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
theorem progOf_cons_self (P : List ((Fin π → KT G) × F)) (b : Fin π → KT G) (v : F) :
    progOf ((b, v) :: P) b = some v := by
  simp [progOf]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
theorem progOf_cons_ne (P : List ((Fin π → KT G) × F)) (b Kb : Fin π → KT G) (v : F)
    (h : b ≠ Kb) : progOf ((b, v) :: P) Kb = progOf P Kb := by
  simp [progOf, h]

omit [SampleableType F] in
/-- The overlaid cache after a round 1 whose batch point was free. -/
theorem f2_prep1 (NB : ℕ) (s : S2 n π F G M) (hs : ¬ bad2 S NB s) (i : Fin n)
    (hp : s.1.pend i = none) (sec : Fin π → Sec F) (Kh : F)
    (hx : ovl s.2.2 (progv (pendPts S s.1)) s.2.1 (qThree (batch5 S sec)) = none) :
    ovl s.2.2 (progv (pendPts S (st1' s.1 i sec Kh))) s.2.1 =
      (ovl s.2.2 (progv (pendPts S s.1)) s.2.1).cacheQuery (qThree (batch5 S sec)) Kh := by
  have hx' := hx
  simp only [ovl_apply, Option.or_eq_none_iff] at hx'
  obtain ⟨hpx, hvx, hcx⟩ := hx'
  have hnd0 : ((pendPts S s.1).map Prod.fst).Nodup := by
    by_contra h
    refine hs (Or.inr (Or.inl fun h' => h ?_))
    rw [List.map_append] at h'
    exact List.Nodup.sublist (List.sublist_append_right _ _) h'
  have hnd : (((batch5 S sec, Kh) :: pendPts S s.1).map Prod.fst).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hnd0⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    have := progOf_eq_of_mem _ hnd0 q hq
    rw [hqe] at this
    simp [progv, qThree, this] at hvx
  have hperm := (pendPts_prep1 S s.1 i hp sec Kh)
  ext y : 1
  rw [ovl_apply, progv_perm hperm ((hperm.map Prod.fst).nodup_iff.mpr hnd) y]
  by_cases hy : y = qThree (batch5 S sec)
  · subst hy
    rw [QueryCache.cacheQuery_self]
    simp [progv, qThree, progOf_cons_self] at hpx ⊢
    simp [hpx]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy, ovl_apply]
    congr 2
    unfold progv
    split
    · rename_i Kb
      refine progOf_cons_ne _ _ _ _ fun h => hy ?_
      rw [h]; rfl
    · rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- G2's round 1 when its condition holds (`i` honest, no batch in progress, `nxt i < π · NB`):
it draws the secrets `sec` and the round-1 value `Kh` uniformly and moves the honest state to
`st1' s.1 i sec Kh`, leaving the cache and the programmed batches unchanged. -/
theorem prep1G2_eq (NB : ℕ) (i : Fin n) (s : S2 n π F G M)
    (hc : i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < π * NB) :
    prep1G2 e (π := π) (M := M) NB i s = (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun sec =>
      ($ᵗ F : ProbComp F) >>= fun Kh => pure (some Kh, (st1' s.1 i sec Kh, s.2.1, s.2.2))) := by
  unfold prep1G2
  rw [ite_eq_left hc]
  rfl

theorem prep1G_run0 (i : Fin n) (s : St5 n π F G M × C5 n π F G M)
    (hc : i ∉ corrSet e ∧ s.1.pend i = none) :
    run0 (prep1G S e (π := π) (M := M) i) s = (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun sec =>
      ((H5 n π F G M).randomOracle (qThree (batch5 S sec))).run s.2 >>= fun w =>
        pure (some w.1, (st1' s.1 i sec w.1, w.2))) := by
  unfold run0 prep1G
  rw [ite_eq_left hc]
  simp only [simulateQ_bind, StateT.run_bind, liftComp_eq_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, bind_assoc, simulateQ_pure,
    StateT.run_pure, pure_bind, hq5, simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
  rfl

/-- **Round 1 is dominated.** From a state `s` without `bad2`, the probability that G2's `prep1 i`
ends without `bad2` in an outcome that satisfies `Q` when read through `f2` is at most the
probability of `Q` after G0's `prep1G` from `f2 S s`. This is the `prep1` case of `dom2`. -/
theorem prep1_dom (NB : ℕ) (i : Fin n) (s : S2 n π F G M) (hs : ¬ bad2 S NB s)
    (Q : Option F × (St5 n π F G M × C5 n π F G M) → Prop) :
    Pr{let z ← prep1G2 e (π := π) (M := M) NB i s}[Q (z.1, f2 S z.2) ∧ ¬ bad2 S NB z.2] ≤
      Pr{let z ← run0 (prep1G S e (π := π) (M := M) i) (f2 S s)}[Q z] := by
  by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none
  · by_cases hn : s.1.nxt i < π * NB
    · rw [prep1G2_eq e NB i s ⟨hc.1, hc.2, hn⟩, prep1G_run0 S e i (f2 S s) hc]
      refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun sec _ => ?_
      rw [randomOracle.run_eq]
      rcases hx : (f2 S s).2 (qThree (batch5 S sec)) with _ | u
      · refine pr_map_le _ _ (f2 S) ?_ Q _
        simp only [map_bind, map_pure, bind_assoc, pure_bind]
        refine bind_congr fun Kh => ?_
        congr 2
        exact Prod.ext rfl (f2_prep1 S NB s hs i hc.2 sec Kh hx)
      · refine pr_false_le _ _ (f2 S) _ (fun z hz hb => hb ?_) Q
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨Kh, -, rfl⟩ := hz
        have hperm := pendPts_prep1 S s.1 i hc.2 sec Kh
        change ovl s.2.2 (progv (pendPts S s.1)) s.2.1 (qThree (batch5 S sec)) = some u at hx
        rw [ovl_apply] at hx
        rcases hpx : progv s.2.2 (qThree (batch5 S sec)) with _ | v
        · rcases hvx : progv (pendPts S s.1) (qThree (batch5 S sec)) with _ | w
          · -- the point is cached
            rw [hpx, hvx] at hx
            simp only [Option.none_or] at hx
            refine Or.inl ⟨qThree (batch5 S sec), Or.inr ?_, by simp [hx]⟩
            have hnd : ¬ ((((batch5 S sec, Kh) :: pendPts S s.1).map Prod.fst).Nodup) ∨
                progv (pendPts S (st1' s.1 i sec Kh))
                  (qThree (n := n) (M := M) (batch5 S sec)) = some Kh := by
              by_cases hn' : (((batch5 S sec, Kh) :: pendPts S s.1).map Prod.fst).Nodup
              · right
                rw [progv_perm hperm ((hperm.map Prod.fst).nodup_iff.mpr hn')]
                simp [progv, qThree, progOf_cons_self]
              · exact Or.inl hn'
            rcases hnd with hn' | hv
            · exfalso
              refine hn' ?_
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ?_⟩
              · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
                have hnd0 : ((pendPts S s.1).map Prod.fst).Nodup := by
                  by_contra h
                  refine hs (Or.inr (Or.inl fun h' => h ?_))
                  rw [List.map_append] at h'
                  exact List.Nodup.sublist (List.sublist_append_right _ _) h'
                have := progOf_eq_of_mem _ hnd0 q hq
                rw [hqe] at this
                simp [progv, qThree, this] at hvx
              · by_contra h
                refine hs (Or.inr (Or.inl fun h' => h ?_))
                rw [List.map_append] at h'
                exact List.Nodup.sublist (List.sublist_append_right _ _) h'
            · rw [hv]; rfl
          · -- two pending batches share the point
            refine Or.inr (Or.inl fun hnd => ?_)
            obtain ⟨q, hq, hqk⟩ : ∃ q ∈ pendPts S s.1, q.1 = batch5 S sec := by
              simp only [progv, qThree, progOf, Option.map_eq_some_iff] at hvx
              obtain ⟨q, hq, -⟩ := hvx
              have := List.find?_some hq
              exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using this⟩
            have h2 := ((hperm.append_left s.2.2).map Prod.fst).nodup_iff.mp hnd
            simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h2
            exact h2.2.1.1 (List.mem_map.mpr ⟨q, hq, hqk⟩)
        · -- a programmed batch shares the point
          refine Or.inr (Or.inl fun hnd => ?_)
          obtain ⟨q, hq, hqk⟩ : ∃ q ∈ s.2.2, q.1 = batch5 S sec := by
            simp only [progv, qThree, progOf, Option.map_eq_some_iff] at hpx
            obtain ⟨q, hq, -⟩ := hpx
            have := List.find?_some hq
            exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using this⟩
          have h2 := ((hperm.append_left s.2.2).map Prod.fst).nodup_iff.mp hnd
          simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h2
          exact h2.2.2 _ (List.mem_map.mpr ⟨q, hq, hqk⟩) _ (List.mem_cons_self) rfl
    · exact absurd (Or.inr (Or.inr ⟨i, not_lt.mp hn⟩)) hs
  · have h2 : prep1G2 e (π := π) (M := M) NB i s = pure (none, s) := by
      unfold prep1G2
      rw [ite_eq_right fun h => hc ⟨h.1, h.2.1⟩]
    have h0 : run0 (prep1G S e (π := π) (M := M) i) (f2 S s) = pure (none, f2 S s) := by
      unfold run0 prep1G
      rw [ite_eq_right (show ¬(i ∉ corrSet e ∧ (f2 S s).1.pend i = none) from hc)]
      simp
    rw [h2, h0]
    exact pr_map_le _ _ _ (by simp) Q _

/-! ## `bad2` is preserved -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
/-- A batch has a programmed value exactly when it is a key of the list. -/
theorem progOf_isSome (A : List ((Fin π → KT G) × F)) (Kb : Fin π → KT G) :
    (progOf A Kb).isSome ↔ Kb ∈ A.map Prod.fst := by
  unfold progOf
  rw [Option.isSome_map, List.find?_isSome]
  simp [List.mem_map]

omit [DecidableEq M] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
/-- A point has a programmed value in `A` or in `B` exactly when it is the `H₃` point `qThree Kb`
of a key `Kb` of `A ++ B`. -/
theorem progv_or_isSome (A B : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    ((progv A x).isSome ∨ (progv B x).isSome) ↔
      ∃ Kb, x = qThree Kb ∧ Kb ∈ (A ++ B).map Prod.fst := by
  classical
  unfold progv
  split
  · rename_i Kb
    rw [progOf_isSome, progOf_isSome, List.map_append]
    constructor
    · intro h; exact ⟨Kb, rfl, List.mem_append.mpr h⟩
    · rintro ⟨Kb', h, hm⟩
      cases h; exact List.mem_append.mp hm
  · simp only [Option.isSome_none, Bool.false_eq_true, or_self, false_iff, not_exists, not_and]
    rintro Kb rfl
    rename_i h
    exact absurd rfl (h Kb)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem valRO_run_mono (prog : List ((Fin π → KT G) × F)) {α : Type}
    (p : OracleComp (RS5 n π F G M) α) :
    ∀ c, ∀ z ∈ support ((simulateQ (valRO prog) p).run c), ∀ x, (c x).isSome → (z.2 x).isSome := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro c z hz x hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hx
  | query_bind t k ih =>
    intro c z hz x hx
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact ih w.1 w.2 z hz x (valRO_hit_mono prog t c w hw x hx)

omit [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem bad2_mono (NB : ℕ) (s s' : S2 n π F G M)
    (hc : ∀ x, (s.2.1 x).isSome → (s'.2.1 x).isSome)
    (hk : ((s.2.2 ++ pendPts S s.1).map Prod.fst).Subperm ((s'.2.2 ++ pendPts S s'.1).map Prod.fst))
    (hn : ∀ i, s.1.nxt i ≤ s'.1.nxt i) : bad2 S NB s → bad2 S NB s' := by
  classical
  rintro (⟨x, hx, hcx⟩ | hnd | ⟨i, hi⟩)
  · rw [progv_or_isSome] at hx
    obtain ⟨Kb, rfl, hm⟩ := hx
    refine Or.inl ⟨qThree Kb, (progv_or_isSome _ _ _).mpr ⟨Kb, rfl, hk.subset hm⟩, hc _ hcx⟩
  · refine Or.inr (Or.inl fun h => hnd ?_)
    obtain ⟨l, hl, hsub⟩ := hk
    exact hl.nodup_iff.mp (h.sublist hsub)
  · exact Or.inr (Or.inr ⟨i, hi.trans (hn i)⟩)

omit [SampleableType F] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Round 2 moves a batch from pending to programmed: for any outcome `y` of G0's `prep2G` from
`st`, the programmed batches with `newProg S st i` appended, followed by the pending batches of
`y.2`, are a permutation of `prog ++ pendPts S st`; and `nxt` does not change. -/
theorem prep2_perm (i : Fin n) (Ks : Fin n → F) (st : St5 n π F G M)
    (y : Option ((Fin π → PT G) × (Fin π → F × F)) × St5 n π F G M)
    (hy : y ∈ support (prep2G S i Ks st)) (prog : List ((Fin π → KT G) × F)) :
    ((prog ++ newProg S st i) ++ pendPts S y.2).Perm (prog ++ pendPts S st) ∧
      y.2.nxt = st.nxt := by
  classical
  unfold prep2G at hy
  rcases hp : st.pend i with _ | p
  · rw [hp] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp [newProg, hp]
  · rw [hp] at hy
    simp only at hy
    by_cases hΦ : p.Φ = none
    · rw [ite_eq_left hΦ] at hy
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨Φ, -, c, -, hyeq⟩ := hy
      have hpend : y.2.pend = Function.update st.pend i
          (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh }) := by
        rw [hyeq]
      have hnew : newProg S st i = [(batch5 S p.sec, p.Kh)] := by simp [newProg, hp, hΦ]
      rw [hnew]
      have hperm : (pendPts S st).Perm ((batch5 S p.sec, p.Kh) :: pendPts S y.2) := by
        rw [pendPts_eq, pendPts_eq]
        refine filterMap_perm_remove _ _ i _ ?_ ?_ ?_ _ (List.nodup_finRange n)
          (List.mem_finRange i)
        · simp [pendE, hp, hΦ]
        · simp [pendE, hpend]
        · intro l hl; simp [pendE, hpend, Function.update_of_ne hl]
      refine ⟨?_, by rw [hyeq]⟩
      rw [List.append_assoc]
      exact List.Perm.append_left _ (by simpa using hperm.symm)
    · rw [ite_eq_right hΦ] at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [newProg, hp, hΦ]

variable (NB : ℕ) (sh : Fin n → F) (Y : G)

theorem run2_bad {α : Type} (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M))
    (s : S2 n π F G M)
        (hp : ∀ y ∈ support (p s.1), pendPts S y.2 = pendPts S s.1 ∧ y.2.nxt = s.1.nxt)
    (hb : bad2 S NB s) : ∀ z ∈ support ((run2 p) s), bad2 S NB z.2 := by
  intro z hz
  simp only [run2, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hy := hp w.1 (mem_support_run_fst _ _ _ w hw)
  refine bad2_mono S NB s _ (valRO_run_mono s.2.2 (p s.1) s.2.1 w hw) ?_ (fun i => by
    simp [hy.2]) hb
  simp only [hy.1]
  exact List.Subperm.refl _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem subperm_map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hl, hsub⟩ := h
  exact ⟨l.map f, hl.map f, hsub.map f⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
theorem hq5_keep (x : D5 n π F G M) (st : St5 n π F G M) :
    ∀ y ∈ support ((fun c => (c, st)) <$> hq5 x), pendPts S y.2 = pendPts S st ∧ y.2.nxt =
        st.nxt := by
  intro y hy
  rw [support_map, Set.mem_image] at hy
  obtain ⟨_, -, rfl⟩ := hy
  exact ⟨rfl, rfl⟩

/-- **`bad2` stays.** -/
theorem impl2_preserves :
    QueryImpl.PreservesInv (impl2 (π := π) (M := M) S e NB sh Y) (bad2 S NB) := by
  intro t s hb z hz
  rcases t with (x | q) | mR
  · change z ∈ support ((run2 fun st => (fun c => (c, st)) <$> hq5 x) s) at hz
    exact run2_bad S NB _ s (hq5_keep S x s.1) hb z hz
  · cases q with
    | prep1 i =>
      change z ∈ support (prep1G2 e (π := π) (M := M) NB i s) at hz
      by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < π * NB
      · rw [prep1G2_eq e NB i s hc] at hz
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨sec, -, Kh, -, rfl⟩ := hz
        refine bad2_mono S NB s _ (fun x h => h) ?_ (fun l => ?_) hb
        · have hperm := (pendPts_prep1 S s.1 i hc.2.1 sec Kh)
          have h1 : (pendPts S s.1).Subperm (pendPts S (st1' s.1 i sec Kh)) :=
            (List.sublist_cons_self (batch5 S sec, Kh) _).subperm.trans hperm.symm.subperm
          exact subperm_map Prod.fst ((List.subperm_append_left s.2.2).mpr h1)
        · by_cases hl : l = i
          · subst hl; simp [st1']
          · simp [st1', Function.update_of_ne hl]
      · have : prep1G2 e (π := π) (M := M) NB i s = pure (none, s) := by
          unfold prep1G2; rw [ite_eq_right hc]
        rw [this] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hb
    | prep2 i Ks =>
      change z ∈ support (prep2G2 S i Ks s) at hz
      simp only [prep2G2, run2, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨w, ⟨v, hv, rfl⟩, rfl⟩ := hz
      have hy := prep2_perm S i Ks s.1 v.1 (mem_support_run_fst _ _ _ v hv) s.2.2
      refine bad2_mono S NB s _ (valRO_run_mono s.2.2 _ s.2.1 v hv) ?_ (fun l => by
        simp [hy.2]) hb
      exact subperm_map Prod.fst hy.1.symm.subperm
    | prep3 i LJ =>
      change z ∈ support ((run2 (honest5 S e sh Y (.prep3 i LJ)).run) s) at hz
      exact run2_bad S NB _ s (honest5_pend S e sh Y (.prep3 i LJ) (by simp) (by simp) s.1) hb z hz
    | sign1 i m B =>
      change z ∈ support ((run2 (honest5 S e sh Y (.sign1 i m B)).run) s) at hz
      exact run2_bad S NB _ s (honest5_pend S e sh Y (.sign1 i m B) (by simp) (by simp) s.1) hb z hz
    | sign2 i j ρs =>
      change z ∈ support ((run2 (honest5 S e sh Y (.sign2 i j ρs)).run) s) at hz
      exact run2_bad S NB _ s
          (honest5_pend S e sh Y (.sign2 i j ρs) (by simp) (by simp) s.1) hb z hz
    | setOff Δ δ =>
      change z ∈ support ((run2 (honest5 S e sh Y (.setOff Δ δ)).run) s) at hz
      exact run2_bad S NB _ s (honest5_pend S e sh Y (.setOff Δ δ) (by simp) (by simp) s.1) hb z hz
  · change z ∈ support ((run2 fun st => (fun c => (c, st)) <$>
      hq5 (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)) s) at hz
    exact run2_bad S NB _ s (fun y hy => hq5_keep S _ _ y hy) hb z hz

omit [DecidableEq M] in
/-- The game's handler on a hash query `x`: the random-oracle query `hq5 x`, with the honest state
unchanged. -/
theorem game5_inl (x : D5 n π F G M) :
    (game5 S e (π := π) (M := M) sh Y (.inl x)).run = fun st => (fun c => (c, st)) <$> hq5 x := by
  funext st
  change (liftM (hq5 x) : StateT (St5 n π F G M) (OracleComp (RS5 n π F G M)) F).run st = _
  simp [StateT.run_monadLift, map_eq_bind_pure_comp]

/-- **G2 dominates G0 until `bad2`.** -/
theorem dom2 : QueryImpl.DominatedUntilBad (impl2 (π := π) (M := M) S e NB sh Y) (impl0 S e sh Y)
    (f2 S) (fun _ => True) (bad2 S NB) := by
  intro t s _ hs Q
  rcases t with (x | q) | mR
  · change Pr{let z ← (run2 fun st => (fun c => (c, st)) <$> hq5 x) s}[_] ≤
      Pr{let z ← run0 (game5 S e sh Y (.inl x)).run (f2 S s)}[Q z]
    rw [game5_inl]
    exact run2_dom S NB _ s (fun y hy => (hq5_keep S x s.1 y hy).1) Q
  · cases q with
    | prep1 i => exact prep1_dom S e NB i s hs Q
    | prep2 i Ks =>
      change Pr{let z ← prep2G2 S i Ks s}[_] ≤ Pr{let z ← run0 (prep2G S i Ks) (f2 S s)}[Q z]
      have e1 : prep2G2 S i Ks s = (fun z => (z.1, (z.2.1, z.2.2.1, s.2.2 ++ newProg S s.1 i))) <$>
          (run2 (prep2G S i Ks)) s := by
        simp [prep2G2, map_eq_bind_pure_comp]
      rw [e1]
      exact step2_dom S NB _ _ s (fun y hy c' hb x => prep2_keys S NB i Ks s y hy c' hb x) Q
    | prep3 i LJ =>
      exact run2_dom S NB _ s (fun y hy =>
        (honest5_pend S e sh Y (.prep3 i LJ) (by simp) (by simp) s.1 y hy).1) Q
    | sign1 i m B =>
      exact run2_dom S NB _ s (fun y hy =>
        (honest5_pend S e sh Y (.sign1 i m B) (by simp) (by simp) s.1 y hy).1) Q
    | sign2 i j ρs =>
      exact run2_dom S NB _ s (fun y hy =>
        (honest5_pend S e sh Y (.sign2 i j ρs) (by simp) (by simp) s.1 y hy).1) Q
    | setOff Δ δ =>
      exact run2_dom S NB _ s (fun y hy =>
        (honest5_pend S e sh Y (.setOff Δ δ) (by simp) (by simp) s.1 y hy).1) Q
  · exact run2_dom S NB (fun st => (fun c => (c, st)) <$>
      hq5 (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)) s (fun y hy => (hq5_keep S _ s.1 y hy).1) Q

/-- **G0 is at most G2 or `bad2`.** -/
theorem g0_le_g2 {α : Type} (oa : OracleComp (SF5 n π F G M) α)
    (P : α × (St5 n π F G M × C5 n π F G M) → Prop) :
    Pr{let z ← (simulateQ (impl0 S e sh Y) oa).run (St5.init, ∅)}[P z] ≤
      Pr{let z ← (simulateQ (impl2 (π := π) (M := M) S e NB sh Y) oa).run (St5.init, ∅, [])}[
        P (z.1, f2 S z.2) ∨ bad2 S NB z.2] := by
  have hf : f2 S ((St5.init, ∅, []) : S2 n π F G M) = (St5.init, ∅) := by
    refine Prod.ext rfl ?_
    ext x : 1
    simp only [f2, ovl_apply]
    have : pendPts S (St5.init : St5 n π F G M) = [] := by simp [pendPts, St5.init]
    rw [this]
    simp [progv, progOf]
    split <;> rfl
  rw [← hf]
  exact (dom2 S e NB sh Y).prEvent_simulateQ_run_le_map_or_bad (fun _ _ _ _ _ => trivial)
    (impl2_preserves S e NB sh Y) oa _ trivial P

end Frost.Fig5
