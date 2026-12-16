import Frost.Fig5.Inv

/-!
  # FROST-Interactive, exact Fig. 5: every hybrid run keeps the invariant

  `InvR1`: the full invariant of a hybrid run (programmed batches are honest batches whose points
  are logged; pending batches; good slots with fresh tags; sessions; records). `invR1_step`: every
  step of `game1`, evaluated against `H` with its log, keeps it. `inv1_run`: the end state of a run
  satisfies `Inv1` (the facts used by `key_same`).
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## Logs -/

section logs

variable (H : D1 n π NB F G M → F)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runH_mono {α : Type} (oa : OracleComp (H1 n π NB F G M) α) (L : List (D1 n π NB F G M)) :
    ∀ y ∈ L, y ∈ (runH H oa L).2 := by
  intro y hy
  obtain ⟨M', hM'⟩ := runH_log_ext H oa L
  rw [hM']; exact List.mem_append_left _ hy

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runH_q1_mem (x : D1 n π NB F G M) (L : List (D1 n π NB F G M)) :
    x ∈ (runH H (q1 (F := F) x) L).2 := by
  rw [show q1 (F := F) x = (liftM (OracleSpec.query (spec := H1 n π NB F G M) x) >>= pure) from
    (bind_pure _).symm, runH_query_bind, runH_pure]
  simp only
  split_ifs with h
  · exact h
  · simp

omit [Field F] [AddCommGroup G] [Module F G] in
theorem mem_bind_l {α β : Type} (oa : OracleComp (H1 n π NB F G M) α)
    (ob : α → OracleComp (H1 n π NB F G M) β) (L : List (D1 n π NB F G M)) (y : D1 n π NB F G M)
    (h : y ∈ (runH H oa L).2) : y ∈ (runH H (oa >>= ob) L).2 := by
  rw [runH_bind]; exact runH_mono H _ _ y h

omit [Field F] [AddCommGroup G] [Module F G] in
theorem mem_bind_r {α β : Type} (oa : OracleComp (H1 n π NB F G M) α)
    (ob : α → OracleComp (H1 n π NB F G M) β) (L : List (D1 n π NB F G M)) (y : D1 n π NB F G M)
    (h : ∀ a L', y ∈ (runH H (ob a) L').2) : y ∈ (runH H (oa >>= ob) L).2 := by
  rw [runH_bind]; exact h _ _

omit [Field F] [AddCommGroup G] [Module F G] in
theorem mem_q1_bind {β : Type} (x : D1 n π NB F G M) (ob : F → OracleComp (H1 n π NB F G M) β)
    (L : List (D1 n π NB F G M)) : x ∈ (runH H (q1 x >>= ob) L).2 :=
  mem_bind_l H _ _ L x (runH_q1_mem H x L)

/-- The six secret points of tuple `k` of a batch. -/
def ptsK (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) : List (D1 n π NB F G M) :=
  [dePt i b K k 0, dePt i b K k 1, oPt i b K k 0, oPt i b K k 1, oPt i b K k 2, oPt i b K k 3]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem secM_logs (i : Fin n) (b : Fin NB) (K : Fin n → F) (L : List (D1 n π NB F G M)) :
    ∀ k, ∀ y ∈ (ptsK i b K k : List (D1 n π NB F G M)),
      y ∈ (runH H (secM (π := π) (G := G) (M := M) i b K) L).2 := by
  have hf : ∀ k L, ∀ y ∈ (ptsK i b K k : List (D1 n π NB F G M)), y ∈ (runH H (do
      let d ← q1 (G := G) (M := M) (dePt i b K k 0)
      let e ← q1 (dePt i b K k 1)
      let a ← q1 (oPt i b K k 0)
      let b' ← q1 (oPt i b K k 1)
      let ka ← q1 (oPt i b K k 2)
      let kb ← q1 (oPt i b K k 3)
      pure ((d, e, a, b'), (ka, kb))) L).2 := by
    intro k L y hy
    simp only [ptsK, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_q1_bind H _ _ _
    · exact mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
    · exact mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
    · exact mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ =>
        mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
    · exact mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ =>
        mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
    · exact mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ =>
        mem_bind_r H _ _ _ _ fun _ _ => mem_bind_r H _ _ _ _ fun _ _ =>
          mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
  have hall : ∀ (xs : List (Fin π)) L, ∀ k ∈ xs, ∀ y ∈ (ptsK i b K k : List (D1 n π NB F G M)),
      y ∈ (runH H (xs.mapM fun k => do
        let d ← q1 (G := G) (M := M) (dePt i b K k 0)
        let e ← q1 (dePt i b K k 1)
        let a ← q1 (oPt i b K k 0)
        let b' ← q1 (oPt i b K k 1)
        let ka ← q1 (oPt i b K k 2)
        let kb ← q1 (oPt i b K k 3)
        pure ((d, e, a, b'), (ka, kb))) L).2 := by
    intro xs
    induction xs with
    | nil => intro L k hk; simp at hk
    | cons x xs ih =>
      intro L k hk y hy
      rw [List.mapM_cons]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact mem_bind_l H _ _ _ _ (hf _ L y hy)
      · exact mem_bind_r H _ _ _ _ fun _ L' => mem_bind_l H _ _ _ _ (ih L' k hk y hy)
  intro k y hy
  exact hall _ L k (List.mem_finRange k) y hy

omit [Field F] [AddCommGroup G] [Module F G] in
theorem valM_logs (prog : List ((Fin π → KT G) × F)) (Kb : Fin π → KT G)
    (L : List (D1 n π NB F G M)) (h : progOf prog Kb = none) :
    fwd (qThree Kb) ∈
        (runH H (valM (NB := NB) prog (qThree (n := n) (F := F) (M := M) Kb)) L).2 := by
  unfold valM qThree
  simp only [h]
  exact runH_q1_mem H _ L

/-- The point checked for `l`'s batch in round 3. -/
def chkPt (Φ : F) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (H : D1 n π NB F G M → F)
    (l : Fin n) : Fin π → KT G :=
  recB S (LJ l) (H (fwd (qFour (π := π) (G := G) (M := M) l Φ)))

theorem allM_logs (prog : List ((Fin π → KT G) × F)) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs : List (Fin n)) :
    ∀ L : List (D1 n π NB F G M), (runH H (xs.allM fun l => do
        let c ← q1 (fwd (qFour l Φ))
        let Kl ← valM prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) L).1 = true →
      ∀ l ∈ xs, progOf prog (chkPt S Φ LJ H l) = none →
        fwd (qThree (chkPt S Φ LJ H l)) ∈ (runH H (xs.allM fun l => do
          let c ← q1 (fwd (qFour l Φ))
          let Kl ← valM prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
          pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) L).2 := by
  induction xs with
  | nil => intro L _ l hl; simp at hl
  | cons x xs ih =>
    intro L hres l hl hp
    rw [List.allM_cons, runH_bind] at hres ⊢
    -- the head check
    have hx : ∀ L', progOf prog (chkPt S Φ LJ H x) = none →
        fwd (qThree (chkPt S Φ LJ H x)) ∈ (runH H (do
          let c ← q1 (fwd (qFour x Φ))
          let Kl ← valM prog (qThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) c)
          pure (decide ((∀ k, NZT ((LJ x).1 k)) ∧ Kl = Ks x))) L').2 := by
      intro L' hp'
      rw [runH_bind]
      refine mem_bind_l H _ _ _ _ ?_
      rw [runH_q1]
      exact valM_logs H prog _ _ hp'
    generalize hr : runH H (do
      let c ← q1 (fwd (qFour x Φ))
      let Kl ← valM prog (qThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) c)
      pure (decide ((∀ k, NZT ((LJ x).1 k)) ∧ Kl = Ks x))) L = r at hres hx ⊢
    obtain ⟨b, L₁⟩ := r
    cases b with
    | false => simp only at hres; exact absurd hres (by simp)
    | true =>
      simp only at hres ⊢
      rcases List.mem_cons.mp hl with rfl | hl
      · have := hx L hp
        rw [hr] at this
        exact runH_mono H _ _ _ this
      · exact ih L₁ hres l hl hp

end logs

/-! ## The invariant -/

/-- **The invariant of a hybrid run** against `H`, with log `L`. -/
structure InvR1 (H : D1 n π NB F G M → F) (Y : G) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) : Prop where
  prog : ∀ q ∈ st.prog, ∃ i b K, q.1 = batch5 S (secOf H i b K) ∧ q.2 = H (kPt i b) ∧
    kPt i b ∈ L ∧ ∀ k c, (dePt i b K k c : D1 n π NB F G M) ∈ L
  pend : ∀ i p, st.pend i = some p → p.b.val + 1 = st.nxt i ∧ p.Kh = H (kPt i p.b) ∧
    kPt i p.b ∈ L ∧ ∀ Φ, p.Φ = some Φ → Φ = H (fwd (qPhi p.Ks))
  slot : ∀ i, ∀ sl ∈ st.slots i, SlotI S H L i sl ∧ sl.tag.1.val < st.nxt i ∧
    ∀ p, st.pend i = some p → sl.tag.1 ≠ p.b
  tags : ∀ i, ((st.slots i).map Slot1.tag).Nodup
  next : ∀ i, st.next i ≤ (st.slots i).length
  sess : ∀ i j v, st.sess i j = some v → j < st.next i ∧ ∃ sl, (st.slots i)[j]? = some sl ∧
    RowOk1 i sl v.2.1 ∧ v.2.2 = H (fwd (qRho v.1 v.2.1)) ∧ fwd (qRho v.1 v.2.1) ∈ L
  rnd : (st.recs.map fun r => (r.i, r.j)).Nodup
  recs : ∀ r ∈ st.recs, r.j < st.next r.i ∧ (st.slots r.i)[r.j]? = some ⟨r.row, r.tag⟩ ∧
    st.sess r.i r.j = none ∧ RecI S H Y st L r
  fix : st.recs ≠ [] → st.fix = true

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem rowVer_mono {H : D1 n π NB F G M → F} {L L' : List (D1 n π NB F G M)}
    (hL : ∀ y ∈ L, y ∈ L') {Ks : Fin n → F} {k : Fin π} {l : Fin n} {e' : PT G}
    (h : RowVer S H L Ks k l e') : RowVer S H L' Ks k l e' := by
  obtain ⟨LJ, he, hv⟩ := h
  refine ⟨LJ, he, ?_⟩
  rcases hv with ⟨hm, hh⟩ | ⟨i', b', K', hm, hh, hb, hd⟩
  · exact Or.inl ⟨hL _ hm, hh⟩
  · exact Or.inr ⟨i', b', K', hL _ hm, hh, hb, fun k c => hL _ (hd k c)⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem slotI_mono {H : D1 n π NB F G M → F} {L L' : List (D1 n π NB F G M)}
    (hL : ∀ y ∈ L, y ∈ L') {i : Fin n} {sl : Slot1 n π NB F G} (h : SlotI S H L i sl) :
    SlotI S H L' i sl := by
  classical
  exact ⟨h.1, fun l hl => rowVer_mono S hL (h.2.1 l hl), fun c => hL _ (h.2.2.1 c),
      fun c => hL _ (h.2.2.2 c)⟩

omit [DecidableEq F] [DecidableEq M] in
theorem recI_mono {H : D1 n π NB F G M → F} {Y : G} {st : St1 n π NB F G M}
    {L L' : List (D1 n π NB F G M)} (hL : ∀ y ∈ L, y ∈ L') {r : Rec1 n π NB F G M}
    (h : RecI S H Y st L r) : RecI S H Y st L' r := by
  classical
  exact ⟨slotI_mono S hL h.1, h.2.1, h.2.2.1, hL _ h.2.2.2.1, h.2.2.2.2⟩

omit [DecidableEq F] [DecidableEq M] in
theorem invR1_mono {H : D1 n π NB F G M → F} {Y : G} {st : St1 n π NB F G M}
    {L L' : List (D1 n π NB F G M)} (hL : ∀ y ∈ L, y ∈ L') (h : InvR1 S H Y st L) :
    InvR1 S H Y st L' := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun q hq => ?_, fun i p hp => ?_, fun i sl hsl => ?_, h4, h5, fun i j v hv => ?_, h7,
    fun r hr => ?_, h9⟩
  · obtain ⟨i, b, K, a1, a2, a3, a4⟩ := h1 q hq
    exact ⟨i, b, K, a1, a2, hL _ a3, fun k c => hL _ (a4 k c)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h2 i p hp
    exact ⟨a1, a2, hL _ a3, a4⟩
  · obtain ⟨a1, a2, a3⟩ := h3 i sl hsl
    exact ⟨slotI_mono S hL a1, a2, a3⟩
  · obtain ⟨a1, sl, a2, a3, a4, a5⟩ := h6 i j v hv
    exact ⟨a1, sl, a2, a3, a4, hL _ a5⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h8 r hr
    exact ⟨a1, a2, a3, recI_mono S hL a4⟩

omit [DecidableEq F] [DecidableEq M] in
theorem invR1_init (H : D1 n π NB F G M → F) (Y : G) :
    InvR1 S H Y (St1.init : St1 n π NB F G M) [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [St1.init]

/-! ## Steps -/

section steps

variable (H : D1 n π NB F G M → F) (sh : Fin n → F) (Y : G)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem getElem?_append_some {α : Type} {l l' : List α} {j : ℕ} {a : α} (h : l[j]? = some a) :
    (l ++ l')[j]? = some a := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hj]; exact h

theorem invR1_prep1 (i : Fin n) (st : St1 n π NB F G M) (L : List (D1 n π NB F G M))
    (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).1.2
      (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).2 := by
  have hL := runH_mono H (prep1O e (π := π) (G := G) (M := M) i st) L
  have hst : (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).1 = prep1P1 e H i st := by
    unfold prep1O prep1P1
    split_ifs
    · rw [runH_bind, runH_q1, runH_pure]
    · rw [runH_pure]
  by_cases hc : i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i < NB
  · have hk : kPt i ⟨st.nxt i, hc.2.2⟩ ∈
      (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).2 := by
      unfold prep1O; rw [dite_eq_left hc]; exact mem_q1_bind H _ _ _
    rw [hst]
    generalize (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).2 = L' at hL hk
    unfold prep1P1
    rw [dite_eq_left hc]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := invR1_mono S hL hI
    refine ⟨h1, fun i' p hp => ?_, fun i' sl hsl => ?_, h4, h5, h6, h7, h8, h9⟩
    · simp only at hp ⊢
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self] at hp
        cases hp
        simp only [Function.update_self, reduceCtorEq, IsEmpty.forall_iff,
            implies_true, and_true, true_and]
        exact hk
      · rw [Function.update_of_ne hi] at hp
        rw [Function.update_of_ne hi]
        exact h2 i' p hp
    · simp only at hsl ⊢
      obtain ⟨a1, a2, a3⟩ := h3 i' sl hsl
      by_cases hi : i' = i
      · subst hi
        refine ⟨a1, by rw [Function.update_self]; omega, fun p hp => ?_⟩
        rw [Function.update_self] at hp
        cases hp
        intro heq
        have := congrArg Fin.val heq
        simp only at this
        omega
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact ⟨a1, a2, a3⟩
  · rw [hst]
    unfold prep1P1
    rw [dite_eq_right hc]
    exact invR1_mono S hL hI

theorem invR1_prep2 (i : Fin n) (Ks : Fin n → F) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H (prep2O S i Ks st) L).1.2 (runH H (prep2O S i Ks st) L).2 := by
  have hL := runH_mono H (prep2O S i Ks st) L
  have hst : (runH H (prep2O S i Ks st) L).1 = prep2P1 S H i Ks st := by
    unfold prep2O prep2P1
    rcases hp : st.pend i with _ | p
    · simp only; rw [runH_pure]
    · simp only
      split_ifs
      · rw [runH_bind]
        have hs := runH_secM H i p.b (Function.update Ks i p.Kh) L
        generalize runH H (secM (π := π) (G := G) (M := M) i p.b (Function.update Ks i p.Kh)) L
          = r at hs ⊢
        rw [runH_bind, runH_q1, runH_bind, runH_q1, runH_pure]
        simp only [hs]
      · rw [runH_pure]
  rcases hp : st.pend i with _ | p
  · have : prep2P1 S H i Ks st = (none, st) := by unfold prep2P1; rw [hp]
    rw [hst, this]; exact invR1_mono S hL hI
  · by_cases hΦ : p.Φ = none
    swap
    · have : prep2P1 S H i Ks st = (none, st) := by unfold prep2P1; rw [hp]; simp [hΦ]
      rw [hst, this]; exact invR1_mono S hL hI
    -- the batch's points are logged
    have hlog : ∀ k, ∀ y ∈ (ptsK i p.b (Function.update Ks i p.Kh) k : List (D1 n π NB F G M)),
        y ∈ (runH H (prep2O S i Ks st) L).2 := by
      intro k y hy
      unfold prep2O
      rw [hp]
      simp only [hΦ, ite_true]
      exact mem_bind_l H _ _ _ _ (secM_logs H i p.b _ L k y hy)
    rw [hst]
    generalize (runH H (prep2O S i Ks st) L).2 = L' at hL hlog
    have hst' : (prep2P1 S H i Ks st).2 = { st with
        pend := Function.update st.pend i (some { p with
          Φ := some (H (fwd (qPhi (Function.update Ks i p.Kh))))
          Ks := Function.update Ks i p.Kh })
        prog := st.prog ++ [(batch5 S (secOf H i p.b (Function.update Ks i p.Kh)), p.Kh)] } := by
      unfold prep2P1; rw [hp]; simp [hΦ]
    rw [hst']
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := invR1_mono S hL hI
    obtain ⟨p1, p2, p3, -⟩ := h2 i p hp
    refine ⟨fun q hq => ?_, fun i' p' hp' => ?_, fun i' sl hsl => ?_, h4, h5, h6, h7, h8, h9⟩
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h1 q hq
      · refine ⟨i, p.b, Function.update Ks i p.Kh, rfl, p2, p3, fun k c => ?_⟩
        exact hlog k _ (by fin_cases c <;> simp [ptsK])
    · simp only at hp' ⊢
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self] at hp'
        cases hp'
        exact ⟨p1, p2, p3, fun Φ hΦ' => by simp only [Option.some.injEq] at hΦ'; rw [← hΦ']⟩
      · rw [Function.update_of_ne hi] at hp'
        exact h2 i' p' hp'
    · simp only at hsl ⊢
      obtain ⟨a1, a2, a3⟩ := h3 i' sl hsl
      refine ⟨a1, a2, fun p' hp' => ?_⟩
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self] at hp'
        cases hp'
        exact a3 p hp
      · rw [Function.update_of_ne hi] at hp'
        exact a3 p' hp'

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
theorem mem_othersI {i l : Fin n} : l ∈ othersI i ↔ l ≠ i := by
  simp [othersI]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] in
theorem progOf_some {prog : List ((Fin π → KT G) × F)} {Kb : Fin π → KT G} {v : F}
    (h : progOf prog Kb = some v) : ∃ q ∈ prog, q.1 = Kb ∧ q.2 = v := by
  unfold progOf at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨q, List.mem_of_find?_eq_some hq, ?_, rfl⟩
  have := List.find?_some hq
  simpa using this

theorem invR1_prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (st : St1 n π NB F G M) (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H (prep3O S i LJ st) L).1.2 (runH H (prep3O S i LJ st) L).2 := by
  have hL := runH_mono H (prep3O S i LJ st) L
  have hst : (runH H (prep3O S i LJ st) L).1 = prep3P1 S H i LJ st := by
    unfold prep3O prep3P1
    rcases hp : st.pend i with _ | p
    · simp only; rw [runH_pure]
    · simp only
      rcases hΦ : p.Φ with _ | Φ
      · simp only; rw [runH_pure]
      · simp only
        rw [runH_bind, runH_allM1, runH_bind]
        have hs := runH_secM H i p.b p.Ks
          (runH H ((othersI i).allM fun l => do
            let c ← q1 (fwd (qFour l Φ))
            let Kl ← valM st.prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
            pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))) L).2
        generalize runH H (secM (π := π) (G := G) (M := M) i p.b p.Ks) _ = r at hs ⊢
        rw [runH_pure]
        simp only [hs]
  rcases hp : st.pend i with _ | p
  · have : prep3P1 S H i LJ st = (false, st) := by unfold prep3P1; rw [hp]
    rw [hst, this]; exact invR1_mono S hL hI
  rcases hΦ : p.Φ with _ | Φ
  · have : prep3P1 S H i LJ st = (false, st) := by unfold prep3P1; rw [hp]; simp [hΦ]
    rw [hst, this]; exact invR1_mono S hL hI
  set ok := (othersI i).all (batchOk5 S (val H st.prog) Φ p.Ks LJ) with hok
  -- logs
  have hall : ∀ y : D1 n π NB F G M, y ∈ (runH H ((othersI i).allM fun l => do
      let c ← q1 (fwd (qFour l Φ))
      let Kl ← valM st.prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
      pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))) L).2 →
      y ∈ (runH H (prep3O S i LJ st) L).2 := by
    intro y hy
    unfold prep3O; rw [hp]; simp only [hΦ]
    exact mem_bind_l H _ _ _ _ hy
  have hsecl : ∀ k, ∀ y ∈ (ptsK i p.b p.Ks k : List (D1 n π NB F G M)),
      y ∈ (runH H (prep3O S i LJ st) L).2 := by
    intro k y hy
    unfold prep3O; rw [hp]; simp only [hΦ]
    exact mem_bind_r H _ _ _ _ fun _ _ => mem_bind_l H _ _ _ _ (secM_logs H i p.b p.Ks _ k y hy)
  have hres : (runH H ((othersI i).allM fun l => do
      let c ← q1 (fwd (qFour l Φ))
      let Kl ← valM st.prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
      pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))) L).1 = ok := runH_allM1 S H _ _ _ _ _ L
  have hlogs := allM_logs S H st.prog Φ p.Ks LJ (othersI i) L
  rw [hres] at hlogs
  rw [hst]
  have hst' : (prep3P1 S H i LJ st).2 = { st with
      pend := Function.update st.pend i none
      slots := if ok then Function.update st.slots i (st.slots i ++ List.ofFn fun k =>
        ⟨row5 S i (secOf H i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩) else st.slots } := by
    unfold prep3P1; rw [hp]; simp only [hΦ]; rfl
  rw [hst']
  generalize hL' : (runH H (prep3O S i LJ st) L).2 = L' at hL hall hsecl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := invR1_mono S hL hI
  obtain ⟨p1, p2, p3, p4⟩ := h2 i p hp
  have hΦv : Φ = H (fwd (qPhi p.Ks)) := p4 Φ hΦ
  -- the new slots are good
  have hnew : ok = true → ∀ k : Fin π,
      SlotI S H L' i ⟨row5 S i (secOf H i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩ := by
    intro hok' k
    refine ⟨by
      simp [row5, secT], fun l hl => ?_, fun c => hsecl k _ (by fin_cases c <;> simp [ptsK]),
      fun c => hsecl k _ (by fin_cases c <;> simp [ptsK])⟩
    have hb : batchOk5 S (val H st.prog) Φ p.Ks LJ l = true :=
      List.all_eq_true.mp hok' l (mem_othersI.mpr hl)
    unfold batchOk5 at hb
    rw [decide_eq_true_eq] at hb
    obtain ⟨-, hv⟩ := hb
    have hchk : val H st.prog (qFour l Φ) = chk H p.Ks l := by
      unfold chk; rw [← hΦv]; rfl
    rw [hchk] at hv
    refine ⟨LJ l, by simp [row5, hl], ?_⟩
    have hz : (fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) (chk H p.Ks l)) =
        recB S (LJ l) (chk H p.Ks l) := rfl
    rw [hz] at hv
    rcases hpo : progOf st.prog (recB S (LJ l) (chk H p.Ks l)) with _ | v
    · left
      have hv' : val H st.prog (qThree (recB S (LJ l) (chk H p.Ks l))) =
          H (fwd (qThree (recB S (LJ l) (chk H p.Ks l)))) := by
        simp [val, qThree, hpo]
      refine ⟨?_, hv' ▸ hv⟩
      have := hlogs hok' l (mem_othersI.mpr hl)
      unfold chkPt at this
      have hc : H (fwd (qFour l Φ)) = chk H p.Ks l := by unfold chk; rw [← hΦv]
      rw [hc] at this
      exact hall _ (this hpo)
    · right
      obtain ⟨q, hq, hq1, hq2⟩ := progOf_some hpo
      obtain ⟨i', b', K', e1, e2, e3, e4⟩ := h1 q hq
      have hv' : val H st.prog (qThree (recB S (LJ l) (chk H p.Ks l))) = v := by
        simp [val, qThree, hpo]
      refine ⟨i', b', K', e3, ?_, ?_, e4⟩
      · rw [← e2, hq2, ← hv', hv]
      · rw [← hq1, e1]
  refine ⟨h1, fun i' p' hp' => ?_, fun i' sl hsl => ?_, fun i' => ?_, fun i' => ?_,
    fun i' j v hv => ?_, h7, fun r hr => ?_, h9⟩
  · simp only at hp'
    by_cases hi : i' = i
    · subst hi; rw [Function.update_self] at hp'; cases hp'
    · rw [Function.update_of_ne hi] at hp'; exact h2 i' p' hp'
  · simp only at hsl ⊢
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self]
      by_cases hok' : ok = true
      · rw [ite_eq_left hok', Function.update_self] at hsl
        rcases List.mem_append.mp hsl with hsl | hsl
        · obtain ⟨a1, a2, -⟩ := h3 i' sl hsl
          exact ⟨a1, a2, fun _ h => by cases h⟩
        · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hsl
          exact ⟨hnew hok' k, by simp only; omega, fun _ h => by cases h⟩
      · rw [ite_eq_right hok'] at hsl
        obtain ⟨a1, a2, -⟩ := h3 i' sl hsl
        exact ⟨a1, a2, fun _ h => by cases h⟩
    · rw [Function.update_of_ne hi]
      have hsl' : sl ∈ st.slots i' := by
        by_cases hok' : ok = true
        · rw [ite_eq_left hok', Function.update_of_ne hi] at hsl; exact hsl
        · rw [ite_eq_right hok'] at hsl; exact hsl
      exact h3 i' sl hsl'
  · simp only
    by_cases hok' : ok = true
    · rw [ite_eq_left hok']
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self, List.map_append]
        refine List.nodup_append.mpr ⟨h4 i', ?_, ?_⟩
        · rw [List.map_ofFn]
          refine List.nodup_ofFn.mpr fun a b hab => ?_
          simpa using hab
        · intro a ha b hb hab
          obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
          rw [List.map_ofFn] at hb
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
          exact (h3 i' sl hsl).2.2 p hp (congrArg Prod.fst hab)
      · rw [Function.update_of_ne hi]; exact h4 i'
    · rw [ite_eq_right hok']; exact h4 i'
  · simp only
    refine le_trans (h5 i') ?_
    by_cases hok' : ok = true
    · rw [ite_eq_left hok']
      by_cases hi : i' = i
      · subst hi; rw [Function.update_self, List.length_append]; omega
      · rw [Function.update_of_ne hi]
    · rw [ite_eq_right hok']
  · obtain ⟨a1, sl, a2, a3⟩ := h6 i' j v hv
    refine ⟨a1, sl, ?_, a3⟩
    simp only
    by_cases hok' : ok = true
    · rw [ite_eq_left hok']
      by_cases hi : i' = i
      · subst hi; rw [Function.update_self]; exact getElem?_append_some a2
      · rw [Function.update_of_ne hi]; exact a2
    · rw [ite_eq_right hok']; exact a2
  · obtain ⟨a1, a2, a3, a4⟩ := h8 r hr
    refine ⟨a1, ?_, a3, a4⟩
    simp only
    by_cases hok' : ok = true
    · rw [ite_eq_left hok']
      by_cases hi : r.i = i
      · rw [hi, Function.update_self]; rw [hi] at a2; exact getElem?_append_some a2
      · rw [Function.update_of_ne hi]; exact a2
    · rw [ite_eq_right hok']; exact a2

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem close1_sess (st : St1 n π NB F G M) (i : Fin n) (j : ℕ) (i' : Fin n) (j' : ℕ) :
    (close1 st i j).sess i' j' = if i' = i ∧ j' = j then none else st.sess i' j' := by
  unfold close1
  simp only
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    by_cases hj : j' = j
    · subst hj; simp
    · rw [Function.update_of_ne hj]; simp [hj]
  · rw [Function.update_of_ne hi]; simp [hi]

theorem invR1_sign1 (i : Fin n) (m : M) (B : CL n G) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H (sign1O e (NB := NB) i m B st) L).1.2
      (runH H (sign1O e (NB := NB) i m B st) L).2 := by
  have hL := runH_mono H (sign1O e (NB := NB) i m B st) L
  have hst : (runH H (sign1O e (NB := NB) i m B st) L).1 = sign1P1 e H i m B st := by
    unfold sign1O sign1P1
    by_cases hc : i ∈ corrSet e
    · rw [ite_eq_left hc, ite_eq_left hc, runH_pure]
    rw [ite_eq_right hc, ite_eq_right hc]
    cases (st.slots i)[st.next i]? with
    | none => rw [runH_pure]
    | some sl =>
      simp only
      split_ifs
      · rw [runH_bind, runH_secQ, runH_bind, runH_q1, runH_pure]
      · rw [runH_pure]
  rw [hst]
  by_cases hc : i ∈ corrSet e
  · have : sign1P1 e H i m B st = (none, st) := by unfold sign1P1; rw [ite_eq_left hc]
    rw [this]; exact invR1_mono S hL hI
  rcases hsl : (st.slots i)[st.next i]? with _ | sl
  · have : sign1P1 e H i m B st = (none, st) := by unfold sign1P1; rw [ite_eq_right hc, hsl]
    rw [this]; exact invR1_mono S hL hI
  by_cases hok : RowOk1 i sl B
  swap
  · have : sign1P1 e H i m B st = (none, st) := by
      unfold sign1P1; rw [ite_eq_right hc, hsl]; simp [hok]
    rw [this]; exact invR1_mono S hL hI
  have hlog : fwd (qRho m B) ∈ (runH H (sign1O e (NB := NB) i m B st) L).2 := by
    unfold sign1O
    rw [ite_eq_right hc, hsl]
    simp only [hok, ite_true]
    exact mem_bind_r H _ _ _ _ fun _ _ => mem_q1_bind H _ _ _
  have hst' : (sign1P1 e H i m B st).2 = { st with
      next := Function.update st.next i (st.next i + 1)
      sess := Function.update st.sess i (Function.update (st.sess i) (st.next i)
        (some (m, B, H (fwd (qRho m B))))) } := by
    unfold sign1P1; rw [ite_eq_right hc, hsl]; simp [hok]
  rw [hst']
  generalize (runH H (sign1O e (NB := NB) i m B st) L).2 = L' at hL hlog
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := invR1_mono S hL hI
  have hlt : st.next i < (st.slots i).length := (List.getElem?_eq_some_iff.mp hsl).1
  refine ⟨h1, h2, h3, h4, fun i' => ?_, fun i' j' v hv => ?_, h7, fun r hr => ?_, h9⟩
  · simp only
    by_cases hi : i' = i
    · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact h5 i'
  · simp only at hv ⊢
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self] at hv
      rw [Function.update_self]
      by_cases hj : j' = st.next i'
      · subst hj
        rw [Function.update_self] at hv
        cases hv
        exact ⟨by omega, sl, hsl, hok, rfl, hlog⟩
      · rw [Function.update_of_ne hj] at hv
        obtain ⟨a1, a2⟩ := h6 i' j' v hv
        exact ⟨by omega, a2⟩
    · rw [Function.update_of_ne hi] at hv
      rw [Function.update_of_ne hi]
      exact h6 i' j' v hv
  · obtain ⟨a1, a2, a3, a4⟩ := h8 r hr
    refine ⟨?_, a2, ?_, a4⟩
    · simp only
      by_cases hi : r.i = i
      · rw [hi, Function.update_self]; rw [hi] at a1; omega
      · rw [Function.update_of_ne hi]; exact a1
    · simp only
      by_cases hi : r.i = i
      · have hj : r.j ≠ st.next i := by rw [hi] at a1; omega
        rw [hi, Function.update_self, Function.update_of_ne hj, ← hi]; exact a3
      · rw [Function.update_of_ne hi]; exact a3

theorem invR1_sign2 (i : Fin n) (j : ℕ) (ρs : Fin n → F) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H (sign2O S sh Y i j ρs st) L).1.2
      (runH H (sign2O S sh Y i j ρs st) L).2 := by
  have hL := runH_mono H (sign2O S sh Y i j ρs st) L
  have hst : (runH H (sign2O S sh Y i j ρs st) L).1 = sign2P1 S H (resp1 S H sh) Y i j ρs st := by
    unfold sign2O sign2P1
    rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩ <;> rcases hsl : (st.slots i)[j]? with _ | sl
    · simp only [runH_pure]
    · simp only [runH_pure]
    · simp only [runH_pure]
    · simp only
      split_ifs
      · rw [runH_bind, runH_secQ, runH_bind, runH_q1, runH_pure]; rfl
      · rw [runH_pure]
  rw [hst]
  rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩
  · have : sign2P1 S H (resp1 S H sh) Y i j ρs st = (none, st) := by unfold sign2P1; rw [hs]
    rw [this]; exact invR1_mono S hL hI
  rcases hsl : (st.slots i)[j]? with _ | sl
  · have : sign2P1 S H (resp1 S H sh) Y i j ρs st = (none, st) := by
      unfold sign2P1; rw [hs, hsl]
    rw [this]; exact invR1_mono S hL hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := invR1_mono S hL hI
  obtain ⟨s1, sl', s2, s3, s4, s5⟩ := h6 i j _ hs
  rw [hsl] at s2
  cases s2
  simp only at s3 s4 s5
  have hslot : SlotI S H (runH H (sign2O S sh Y i j ρs st) L).2 i sl :=
    (h3 i sl (List.mem_of_getElem? hsl)).1
  have hnorec : ∀ r ∈ st.recs, ¬ (r.i = i ∧ r.j = j) := by
    intro r hr ⟨e1, e2⟩
    have := (h8 r hr).2.2.1
    rw [e1, e2, hs] at this
    cases this
  have hsessC : ∀ i' j' v, (close1 st i j).sess i' j' = some v → st.sess i' j' = some v := by
    intro i' j' v hv
    rw [close1_sess] at hv
    split_ifs at hv
    exact hv
  by_cases hv : Vrf5 S i sl.row B hρ ρs
  swap
  · have : (sign2P1 S H (resp1 S H sh) Y i j ρs st).2 = close1 st i j := by
      unfold sign2P1; rw [hs, hsl]; simp [hv]
    rw [this]
    refine ⟨h1, h2, h3, h4, h5, fun i' j' v hv' => h6 i' j' v (hsessC i' j' v hv'), h7,
      fun r hr => ?_, h9⟩
    obtain ⟨a1, a2, a3, a4⟩ := h8 r hr
    refine ⟨a1, a2, ?_, a4⟩
    rw [close1_sess]; split_ifs <;> [rfl; exact a3]
  have hst' : (sign2P1 S H (resp1 S H sh) Y i j ρs st).2 = { close1 st i j with
      recs := st.recs ++ [⟨i, j, m, B, hρ,
        (secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ,
        H (fwd (qTwo (gR5 B (Function.update ρs i ((secT H i sl.tag).2.2.1 +
          (secT H i sl.tag).2.2.2 * hρ))) (Y + st.off.1 • S.g) m)),
        resp1 S H sh i sl.tag B ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)
          (H (fwd (qTwo (gR5 B (Function.update ρs i ((secT H i sl.tag).2.2.1 +
            (secT H i sl.tag).2.2.2 * hρ))) (Y + st.off.1 • S.g) m))) (st.off.2 i),
        st.off.2 i, gR5 B (Function.update ρs i ((secT H i sl.tag).2.2.1 +
          (secT H i sl.tag).2.2.2 * hρ)), sl.row, sl.tag⟩]
      fix := true } := by
    unfold sign2P1; rw [hs, hsl]; simp [hv]
  rw [hst']
  refine ⟨h1, h2, h3, h4, h5, fun i' j' v hv' => h6 i' j' v (hsessC i' j' v hv'), ?_,
    fun r hr => ?_, fun _ => rfl⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h7, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    simp only [Prod.mk.injEq] at hab
    exact hnorec r hr hab
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a1, a2, a3, a4⟩ := h8 r hr
      refine ⟨a1, a2, ?_, a4⟩
      change (close1 st i j).sess r.i r.j = none
      rw [close1_sess]; split_ifs <;> [rfl; exact a3]
    · simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨s1, ?_, ?_, ⟨hslot, s3, s4, s5, rfl, ⟨ρs, hv, rfl⟩, rfl⟩⟩
      · exact hsl
      · change (close1 st i j).sess i j = none
        rw [close1_sess]; simp

omit [DecidableEq F] [DecidableEq M] in
theorem invR1_setOff (Δ : F) (δ : Fin n → F) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (setOff1 st Δ δ) L := by
  unfold setOff1
  split_ifs with hf
  · exact hI
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
    have hnil : st.recs = [] := by by_contra hne; exact hf (h9 hne)
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun r hr => ?_, fun _ => rfl⟩
    simp only [hnil, List.not_mem_nil] at hr

/-- **Every step keeps the invariant.** -/
theorem invR1_step (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (hI : InvR1 S H Y st L) :
    InvR1 S H Y (runH H ((game1 S e sh Y t).run st) L).1.2
      (runH H ((game1 S e sh Y t).run st) L).2 := by
  rcases t with x | q
  · have hL := runH_mono H ((game1 S e sh Y (.inl x)).run st) L
    have hst := runH_game1Step S e H sh Y (.inl x) st L
    rw [hst]
    exact invR1_mono S hL hI
  · cases q with
    | prep1 i => exact invR1_prep1 S e H Y i st L hI
    | prep2 i Ks => exact invR1_prep2 S H Y i Ks st L hI
    | prep3 i LJ => exact invR1_prep3 S H Y i LJ st L hI
    | sign1 i m B => exact invR1_sign1 S e H Y i m B st L hI
    | sign2 i j ρs => exact invR1_sign2 S H sh Y i j ρs st L hI
    | setOff Δ δ =>
      change InvR1 S H Y (runH H (pure ((), setOff1 st Δ δ)) L).1.2
          (runH H (pure ((), setOff1 st Δ δ)) L).2
      rw [runH_pure]
      exact invR1_setOff S H Y Δ δ st L hI

end steps

/-! ## Runs -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [DecidableEq G] in
theorem idx_inj {l : List (Slot1 n π NB F G)} (hl : (l.map Slot1.tag).Nodup)
    {j₁ j₂ : ℕ} {s₁ s₂ : Slot1 n π NB F G} (h₁ : l[j₁]? = some s₁) (h₂ : l[j₂]? = some s₂)
    (ht : s₁.tag = s₂.tag) : j₁ = j₂ := by
  have e₁ : (l.map Slot1.tag)[j₁]? = some s₁.tag := by rw [List.getElem?_map, h₁]; rfl
  have e₂ : (l.map Slot1.tag)[j₂]? = some s₂.tag := by rw [List.getElem?_map, h₂]; rfl
  rw [← ht] at e₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact List.nodup_iff_getElem?_ne_getElem?.mp hl j₁ j₂ hlt
      (List.getElem?_eq_some_iff.mp e₂).1 (e₁.trans e₂.symm)
  · exact List.nodup_iff_getElem?_ne_getElem?.mp hl j₂ j₁ hlt
      (List.getElem?_eq_some_iff.mp e₁).1 (e₂.trans e₁.symm)

omit [DecidableEq F] [DecidableEq M] in
theorem inv1_of_invR1 {H : D1 n π NB F G M → F} {Y : G} {st : St1 n π NB F G M}
    {L : List (D1 n π NB F G M)} (h : InvR1 S H Y st L) : Inv1 S H Y st L := by
  refine ⟨?_, fun r hr => (h.recs r hr).2.2.2⟩
  have hnd : st.recs.Nodup := List.Nodup.of_map _ h.rnd
  refine hnd.map_on fun a ha b hb hab => ?_
  simp only [Prod.mk.injEq] at hab
  obtain ⟨hi, ht⟩ := hab
  obtain ⟨-, a2, -⟩ := h.recs a ha
  obtain ⟨-, b2, -⟩ := h.recs b hb
  rw [hi] at a2
  have hj := idx_inj (h.tags b.i) a2 b2 ht
  exact List.inj_on_of_nodup_map h.rnd ha hb (by rw [hi, hj])

/-- **The end state of a hybrid run satisfies the invariant**, with the run's log. -/
theorem inv1_out (A : Forger5 n π F G M) (ω : A.Tape) (H : D1 n π NB F G M → F) (sh : Fin n → F)
    (Y : G) :
    Inv1 S H Y (outH H (oa1 S e (NB := NB) A ω sh Y)).st
        (logH H (oa1 S e (NB := NB) A ω sh Y)) := by
  have hrun := runH_sim_inv H (game1 S e (NB := NB) sh Y) (InvR1 S H Y)
    (fun t st L hI => invR1_step S e H sh Y t st L hI)
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) St1.init [] (invR1_init S H Y)
  apply inv1_of_invR1
  unfold outH logH oa1
  rw [runH_bind, runH_bind, runH_pure]
  simp only
  generalize runH H ((simulateQ (game1 S e (NB := NB) sh Y)
      (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run St1.init) [] = z at hrun ⊢
  exact invR1_mono S (runH_mono H _ _) hrun

end Frost.Fig5
