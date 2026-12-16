import Frost.Fig5.Win
import Frost.Fig5.Relabel
import Frost.Fig5.ZeroHit

/-!
  # FROST-Interactive, exact Fig. 5: positions are an eager oracle

  `runPos_eager`: a hybrid computation run with positions read from a uniform challenge vector is
  distributed as the same computation against a uniform function on the nonce points (from
  `seed_eager`, `runSeed_relab` and `unif_vec_list`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter Frost.Plain.PedPoP

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M]

/-- Substitute `Kf` for the points other than the nonces. -/
def substK (Kf : Oth n π NB F G M → F) :
    QueryImpl (H1 n π NB F G M) (OracleComp (DEp n π NB F →ₒ F)) := fun x =>
  match x with
  | .inl o => pure (Kf o)
  | .inr p => liftM (OracleSpec.query (spec := DEp n π NB F →ₒ F) p)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem outH_substK (Kf : Oth n π NB F G M → F) (Hde : DEp n π NB F → F) {α : Type}
    (oa : OracleComp (H1 n π NB F G M) α) :
    outH Hde (simulateQ (substK Kf) oa) = outH (Sum.elim Kf Hde) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind x k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, outH_query_bind]
    rcases x with o | p
    · change outH Hde (pure (Kf o) >>= _) = _
      rw [pure_bind]; exact ih _
    · change outH Hde (liftM (OracleSpec.query (spec := DEp n π NB F →ₒ F) p) >>= _) = _
      rw [outH_query_bind]; exact ih _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem substK_bound (Kf : Oth n π NB F G M → F) {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ q, oa.IsQueryBoundP (fun t => t.isRight = true) q →
      (simulateQ (substK Kf) oa).IsQueryBoundP (fun _ => True) q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind x k ih =>
    intro q hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases x with o | p
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hq
      change (pure (Kf o) >>= _ : OracleComp _ _).IsQueryBoundP _ _
      rw [pure_bind]; exact ih _ _ (hq.2 _)
    · simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hq
      change (liftM (OracleSpec.query (spec := DEp n π NB F →ₒ F) p) >>= _ :
        OracleComp _ _).IsQueryBoundP _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [not_true_eq_false, false_or, ite_true]
      exact ⟨hq.1, fun v => ih _ _ (hq.2 v)⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem xsAt_cons {L : ℕ} (x0 : F) (w : Fin L → F) (t : ℕ) :
    xsAt (Fin.cons x0 w : Fin (L + 1) → F) t = (List.ofFn w).getD t 0 := by
  unfold xsAt
  split_ifs with h
  · have ht : t < L := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [ht, ↓reduceDIte, Option.getD_some]
    rw [show (⟨t + 1, h⟩ : Fin (L + 1)) = (⟨t, ht⟩ : Fin L).succ from rfl, Fin.cons_succ]
  · have ht : ¬ t < L := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [ht]

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem runPos_relab (Kf : Oth n π NB F G M → F) {L : ℕ} (x0 : F) (w : Fin L → F) {α : Type}
    (oa : OracleComp (H1 n π NB F G M) α) {q : ℕ}
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (hL : q ≤ L) :
    (runPos Kf (Fin.cons x0 w) oa (ps0 L)).1 =
      (runSeed (simulateQ (substK Kf) oa) (∅, List.ofFn w, [])).1 := by
  classical
  have hcomp : simulateQ (hybPos Kf (Fin.cons x0 w)) oa =
      simulateQ (relab (List.ofFn w)) (simulateQ (substK Kf) oa) := by
    refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa).symm
    rcases t with o | p
    · rfl
    · change simulateQ (relab (List.ofFn w))
        (liftM (OracleSpec.query (spec := DEp n π NB F →ₒ F) p)) =
        (xsAt (Fin.cons x0 w)) <$> liftM (OracleSpec.query (spec := PO n π NB F) p)
      rw [simulateQ_spec_query]
      unfold relab
      congr 1
      funext t
      rw [xsAt_cons]
  unfold runPos ps0
  rw [hcomp]
  have := runSeed_relab (List.ofFn w) (simulateQ (substK Kf) oa) q (substK_bound Kf oa q hq) ∅ ∅ []
    0 (fun p => by simp) (by simp only [zero_add, List.length_ofFn]; exact hL)
  simp only [Nat.sub_zero, List.drop_zero, List.length_ofFn] at this
  rw [List.range_eq_range']
  exact this

section eager

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [Fintype G] [Fintype M] [AddCommGroup G] [Module F G] in
/-- **Positions read from a uniform challenge vector are a uniform oracle on the nonce points.** -/
theorem runPos_eager (Kf : Oth n π NB F G M → F) (L : ℕ) {α : Type}
    (oa : F → OracleComp (H1 n π NB F G M) α) {q : ℕ}
    (hq : ∀ x0, (oa x0).IsQueryBoundP (fun t => t.isRight = true) q) (hL : q ≤ L) :
    (do
      let xs ← ($ᵗ (Fin (L + 1) → F) : ProbComp _)
      pure (xs 0, (runPos Kf xs (oa (xs 0)) (ps0 L)).1)) =ᵈ
    (do
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      pure (x0, outH (Sum.elim Kf Hde) (oa x0))) := by
  refine (unif_cons L _).trans ?_
  refine EvalDistEq.bind_right _ fun x0 => ?_
  simp only [Fin.cons_zero, runPos_relab Kf x0 _ (oa x0) (hq x0) hL]
  have e1 := unif_vec_list (F := F) L (fun u =>
    (pure (x0, (runSeed (simulateQ (substK Kf) (oa x0)) (∅, u, [])).1) : ProbComp _))
  refine e1.trans ?_
  have e2 := seed_eager (simulateQ (substK Kf) (oa x0)) q (substK_bound Kf (oa x0) q (hq x0)) L hL
    ∅ []
  have hm : ∀ H : DEp n π NB F → F, merge (∅ : (DEp n π NB F →ₒ F).QueryCache) H = H := fun H => by
    funext y; simp [merge]
  simp only [hm, outH_substK] at e2
  have e3 := e2.bind_left (fun r => (pure (x0, r) : ProbComp _))
  simp only [bind_assoc, pure_bind, bind_map_left] at e3
  exact e3

end eager

/-! ## Logging -/

/-- Record every query and its answer. -/
def logImpl : QueryImpl (H1 n π NB F G M)
    (StateT (List (D1 n π NB F G M × F)) (OracleComp (H1 n π NB F G M))) := fun x l => do
  let v ← liftM (OracleSpec.query (spec := H1 n π NB F G M) x)
  pure (v, l ++ [(x, v)])

/-- A run with its log of queries and answers. -/
def withLog {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    OracleComp (H1 n π NB F G M) (α × List (D1 n π NB F G M × F)) :=
  (simulateQ logImpl oa).run []

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem logImpl_run (x : D1 n π NB F G M) (l : List (D1 n π NB F G M × F)) :
    (logImpl x).run l = (liftM (OracleSpec.query (spec := H1 n π NB F G M) x) >>= fun v =>
      pure (v, l ++ [(x, v)])) := rfl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A single oracle query at `x`, run against `H` from the log `L`: the answer is `H x`, and the
points of the new log are those of `L` and `x`. -/
theorem runH_q_fst (H : D1 n π NB F G M → F) (x : D1 n π NB F G M) (L : List (D1 n π NB F G M)) :
    (runH H (liftM (OracleSpec.query (spec := H1 n π NB F G M) x)) L).1 = H x ∧
      ∀ y, y ∈ (runH H (liftM (OracleSpec.query (spec := H1 n π NB F G M) x)) L).2 ↔
        y ∈ L ∨ y = x := by
  rw [show (liftM (OracleSpec.query (spec := H1 n π NB F G M) x) : OracleComp _ F) =
    liftM (OracleSpec.query (spec := H1 n π NB F G M) x) >>= pure from (bind_pure _).symm,
    runH_query_bind, runH_pure]
  refine ⟨rfl, fun y => ?_⟩
  simp only
  split_ifs with hx
  · constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact hx
  · simp

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runH_withLog (H : D1 n π NB F G M → F) {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ (l : List (D1 n π NB F G M × F)) (L : List (D1 n π NB F G M)), (∀ yv ∈ l, yv.1 ∈ L) →
      (runH H ((simulateQ logImpl oa).run l) L).1.1 = (runH H oa L).1 ∧
      (∀ yv ∈ (runH H ((simulateQ logImpl oa).run l) L).1.2, yv ∈ l ∨ yv.2 = H yv.1) ∧
      (∀ y, y ∈ (runH H oa L).2 ↔
        y ∈ L ∨ ∃ v, (y, v) ∈ (runH H ((simulateQ logImpl oa).run l) L).1.2) ∧
      (∀ yv ∈ l, yv ∈ (runH H ((simulateQ logImpl oa).run l) L).1.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro l L hl
    simp only [simulateQ_pure, StateT.run_pure, runH_pure]
    refine ⟨by simp, fun yv h => Or.inl h, fun y => ⟨Or.inl, ?_⟩, fun yv h => h⟩
    rintro (h | ⟨v, hv⟩)
    · exact h
    · exact hl _ hv
  | query_bind x k ih =>
    intro l L hl
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [logImpl_run, bind_assoc]
    simp only [pure_bind]
    rw [runH_bind, runH_bind]
    obtain ⟨q1v, q1m⟩ := runH_q_fst H x L
    rw [q1v]
    set L₁ := (runH H (liftM (OracleSpec.query (spec := H1 n π NB F G M) x)) L).2 with hL₁
    have hl' : ∀ yv ∈ l ++ [(x, H x)], yv.1 ∈ L₁ := by
      intro yv hyv
      rcases List.mem_append.mp hyv with h | h
      · exact (q1m _).mpr (Or.inl (hl yv h))
      · simp only [List.mem_singleton] at h; subst h; exact (q1m _).mpr (Or.inr rfl)
    obtain ⟨e1, e2, e3, e4⟩ := ih (H x) (l ++ [(x, H x)]) L₁ hl'
    refine ⟨e1, fun yv h => ?_, fun y => ?_, fun yv h => e4 yv (List.mem_append_left _ h)⟩
    · rcases e2 yv h with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact Or.inl h'
        · simp only [List.mem_singleton] at h'; subst h'; exact Or.inr rfl
      · exact Or.inr h'
    · rw [e3 y]
      constructor
      · rintro (h | h)
        · rcases (q1m y).mp h with h | rfl
          · exact Or.inl h
          · exact Or.inr ⟨H y, e4 _ (by simp)⟩
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ((q1m y).mpr (Or.inl h))
        · exact Or.inr h

omit [Field F] [AddCommGroup G] [Module F G] in
theorem withLog_out (H : D1 n π NB F G M → F) {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    (outH H (withLog oa)).1 = outH H oa ∧
      (∀ yv ∈ (outH H (withLog oa)).2, yv.2 = H yv.1) ∧
      (∀ y, y ∈ logH H oa ↔ ∃ v, (y, v) ∈ (outH H (withLog oa)).2) := by
  obtain ⟨e1, e2, e3, -⟩ := runH_withLog H oa [] [] (by simp)
  refine ⟨e1, fun yv h => ?_, fun y => ?_⟩
  · unfold outH withLog at h
    rcases e2 yv h with h | h
    · simp at h
    · exact h
  · unfold logH; rw [e3 y]; simp; rfl

/-! ## Position runs of logged and overridden computations -/

section posrun

variable (Kf : Oth n π NB F G M → F) {Lc : ℕ} (xs : Fin (Lc + 1) → F)

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem runPos_q1_bind {β : Type} (x : D1 n π NB F G M) (k : F → OracleComp (H1 n π NB F G M) β)
    (ss : PS n π NB F) :
    runPos Kf xs (q1 x >>= k) ss = runPos Kf xs (k (runPos Kf xs (q1 x) ss).1)
      (runPos Kf xs (q1 x) ss).2 := by
  classical
  exact runPos_bind Kf xs _ _ ss

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- Logging does not change a position run. -/
theorem runPos_withLog {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ (l : List (D1 n π NB F G M × F)) (ss : PS n π NB F),
      (runPos Kf xs ((simulateQ logImpl oa).run l) ss).1.1 = (runPos Kf xs oa ss).1 ∧
      (runPos Kf xs ((simulateQ logImpl oa).run l) ss).2 = (runPos Kf xs oa ss).2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro l ss; exact ⟨rfl, rfl⟩
  | query_bind x k ih =>
    intro l ss
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logImpl_run, bind_assoc]
    simp only [pure_bind]
    change (runPos Kf xs (q1 x >>= fun v => (simulateQ logImpl (k v)).run (l ++ [(x, v)])) ss).1.1 =
        (runPos Kf xs (q1 x >>= k) ss).1 ∧
      (runPos Kf xs (q1 x >>= fun v => (simulateQ logImpl (k v)).run (l ++ [(x, v)])) ss).2 =
        (runPos Kf xs (q1 x >>= k) ss).2
    rw [runPos_q1_bind, runPos_q1_bind Kf xs x k]
    exact ih _ _ _

omit [AddCommGroup G] [Module F G] in
/-- Overriding the answer at an off-nonce point is changing `Kf` there. -/
theorem runPos_ovImpl {α : Type} (o : Oth n π NB F G M) (c' : F)
    (oa : OracleComp (H1 n π NB F G M) α) : ∀ ss : PS n π NB F,
      runPos Kf xs (simulateQ (ovImpl (.inl o : D1 n π NB F G M) c') oa) ss =
        runPos (Function.update Kf o c') xs oa ss := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro ss; rfl
  | query_bind y k ih =>
    intro ss
    rw [simulateQ_bind, simulateQ_spec_query]
    change _ = runPos (Function.update Kf o c') xs (q1 y >>= k) ss
    by_cases hy : y = .inl o
    · subst hy
      simp only [ovImpl, ite_true, pure_bind]
      rw [runPos_oth, Function.update_self]
      exact ih c' ss
    · simp only [ovImpl, hy, ite_false]
      change runPos Kf xs (q1 y >>= fun v => simulateQ (ovImpl (.inl o : D1 n π NB F G M) c') (k v))
        ss = _
      rcases y with o' | p
      · have ho : o' ≠ o := fun h => hy (by rw [h])
        rw [runPos_oth, runPos_oth, Function.update_of_ne ho]
        exact ih _ ss
      · rw [runPos_de, runPos_de]
        exact ih _ _

end posrun

/-! ## Query bounds of logged and overridden runs -/

section qb

variable (P : D1 n π NB F G M → Prop) [DecidablePred P]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Logging keeps query bounds: if `oa` makes at most `q` queries satisfying `P`, so does its run
under `logImpl` from any log `l`. -/
theorem withLog_bound {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ q, oa.IsQueryBoundP P q → ∀ l, ((simulateQ logImpl oa).run l).IsQueryBoundP P q := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind x k ih =>
    intro q hq l
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logImpl_run, bind_assoc]
    simp only [pure_bind]
    rw [isQueryBoundP_query_bind_iff] at hq ⊢
    exact ⟨hq.1, fun v => ih v _ (hq.2 v) _⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- Overriding one answer keeps query bounds: if `oa` makes at most `q` queries satisfying `P`,
so does `oa` run under `ovImpl x c`. -/
theorem ovImpl_bound (x : D1 n π NB F G M) (c : F) {α : Type}
    (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ q, oa.IsQueryBoundP P q → (simulateQ (ovImpl x c) oa).IsQueryBoundP P q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind y k ih =>
    intro q hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    by_cases hy : y = x
    · subst hy
      simp only [ovImpl, ite_true, pure_bind]
      exact (ih c _ (hq.2 c)).mono (by split_ifs <;> omega)
    · simp only [ovImpl, hy, ite_false]
      change (liftM (OracleSpec.query (spec := H1 n π NB F G M) y) >>=
          _ : OracleComp _ _).IsQueryBoundP _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun v => ih v _ (hq.2 v)⟩

end qb

/-! ## The two runs with logs -/

section comb

variable (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (A : Forger5 n π F G M) (ω : A.Tape)
  (σ : Fin d → F)

/-- The hybrid run for the key `x0 • g`. -/
noncomputable def oaGx (x0 : F) : OracleComp (H1 n π NB F G M) (Res1 n π NB F G M) :=
  oa1 S e (NB := NB) A ω (shareF S e x0 σ) (x0 • S.g)

/-- Both runs of the local fork, with their logs. -/
noncomputable def combL (x0 c' : F) : OracleComp (H1 n π NB F G M)
    ((Res1 n π NB F G M × List (D1 n π NB F G M × F)) ×
      (Res1 n π NB F G M × List (D1 n π NB F G M × F))) := do
  let o₁ ← withLog (oaGx S e (NB := NB) A ω σ x0)
  let o₂ ← simulateQ (ovImpl (tgt1 o₁.1) c') (withLog (oaGx S e (NB := NB) A ω σ x0))
  pure (o₁, o₂)

/-- The good event as a function of both runs and their logs. -/
def GoodOut (c' : F)
    (o : (Res1 n π NB F G M × List (D1 n π NB F G M × F)) ×
      (Res1 n π NB F G M × List (D1 n π NB F G M × F))) : Prop :=
  Win1 S o.1.1 o.1.1.c ∧ tgt1 o.2.1 = tgt1 o.1.1 ∧ Win1 S o.2.1 c' ∧ o.1.1.c ≠ c' ∧
    ¬ (∃ a va, (a, va) ∈ o.1.2 ∧ ∃ b vb, (b, vb) ∈ o.2.2 ∧ b ≠ tgt1 o.1.1 ∧ a ≠ b ∧ va = vb) ∧
    ¬ (∃ (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (v : F),
      ((oPt i b K k 1 : D1 n π NB F G M), v) ∈ o.1.2 ∧ v = 0)

theorem outH_combL [Finite F] [Finite G] [Finite M] [SampleableType F] (H : D1 n π NB F G M → F)
    (x0 c' : F) :
    outH H (combL S e A ω σ x0 c') =
      (outH H (withLog (oaGx S e (NB := NB) A ω σ x0)),
        outH (Function.update H (tgt1 (outH H (oaGx S e (NB := NB) A ω σ x0))) c')
          (withLog (oaGx S e (NB := NB) A ω σ x0))) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  unfold outH combL
  rw [runH_bind, runH_bind, runH_pure]
  have h1 := (withLog_out H (oaGx S e (NB := NB) A ω σ x0)).1
  unfold outH at h1
  simp only
  rw [h1]
  congr 1
  exact (runH_ov H _ c' _ _ []).1

/-- The hybrid's `c` is its answer at the forgery's point. -/
theorem oaGx_c (H : D1 n π NB F G M → F) (x0 : F) :
    (outH H (oaGx S e (NB := NB) A ω σ x0)).c =
        H (tgt1 (outH H (oaGx S e (NB := NB) A ω σ x0))) := by
  unfold oaGx; rw [oa1_out]; rfl

/-- **The good event is a property of the logged runs.** -/
theorem good_iff [Finite F] [Finite G] [Finite M] [SampleableType F]
    (H : D1 n π NB F G M → F) (x0 c' : F) :
    GoodOut S c' (outH H (combL S e (NB := NB) A ω σ x0 c')) ↔
      (ForkOK (oaGx S e (NB := NB) A ω σ x0) tgt1 (Win1 S) H c' ∧
        ¬ CrossD tgt1 (oaGx S e (NB := NB) A ω σ x0) H c' ∧
        ¬ BadB H (logH H (oaGx S e (NB := NB) A ω σ x0))) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [outH_combL]
  set oa := oaGx S e (NB := NB) A ω σ x0 with hoa
  obtain ⟨a1, a2, a3⟩ := withLog_out H oa
  set T := tgt1 (outH H oa) with hT
  set H' := Function.update H T c' with hH'
  obtain ⟨b1, b2, b3⟩ := withLog_out H' oa
  have hc :
      (∃ a va, (a, va) ∈ (outH H (withLog oa)).2 ∧ ∃ b vb, (b, vb) ∈ (outH H' (withLog oa)).2 ∧
      b ≠ T ∧ a ≠ b ∧ va = vb) ↔
          (∃ a ∈ logH H oa, ∃ b ∈ logH H' oa, b ≠ T ∧ a ≠ b ∧ H a = H b) := by
    constructor
    · rintro ⟨a, va, ha, b, vb, hb, hbT, hab, hv⟩
      refine ⟨a, (a3 a).mpr ⟨va, ha⟩, b, (b3 b).mpr ⟨vb, hb⟩, hbT, hab, ?_⟩
      rw [← a2 _ ha, hv, b2 _ hb]
      exact Function.update_of_ne hbT _ _
    · rintro ⟨a, ha, b, hb, hbT, hab, hv⟩
      obtain ⟨va, ha'⟩ := (a3 a).mp ha
      obtain ⟨vb, hb'⟩ := (b3 b).mp hb
      refine ⟨a, va, ha', b, vb, hb', hbT, hab, ?_⟩
      have e1 : va = H a := a2 _ ha'
      have e2 : vb = H' b := b2 _ hb'
      rw [e1, e2, hH', Function.update_of_ne hbT]; exact hv
  have hb : (∃ (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (v : F),
      ((oPt i b K k 1 : D1 n π NB F G M), v) ∈ (outH H (withLog oa)).2 ∧ v = 0) ↔
      BadB H (logH H oa) := by
    constructor
    · rintro ⟨i, b, K, k, v, hv, h0⟩
      exact ⟨i, b, K, k, (a3 _).mpr ⟨v, hv⟩, by rw [← a2 _ hv]; exact h0⟩
    · rintro ⟨i, b, K, k, hm, h0⟩
      obtain ⟨v, hv⟩ := (a3 _).mp hm
      have e1 : v = H (oPt i b K k 1) := a2 _ hv
      exact ⟨i, b, K, k, v, hv, by rw [e1]; exact h0⟩
  unfold GoodOut ForkOK CrossD
  simp only [a1, b1]
  rw [hc, hb, oaGx_c, and_assoc, and_assoc, and_assoc]

end comb

/-! ## The logged two runs with positions are the reduction's runs -/

section red

variable (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (A : Forger5 n π F G M) (ω : A.Tape)
  (σ : Fin d → F) (Kf : Oth n π NB F G M → F) {Lc : ℕ} (xs : Fin (Lc + 1) → F) (c' : F)

omit [DecidableEq M] in
theorem runPos_oaGx (Kf' : Oth n π NB F G M → F) (ss : PS n π NB F) :
    (runPos Kf' xs (oaGx S e (NB := NB) A ω σ (xs 0)) ss).2 =
      (runPos Kf' xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
        (mainR S e xs σ A ω)).run St1.init) ss).2 ∧
    tgt1 (runPos Kf' xs (oaGx S e (NB := NB) A ω σ (xs 0)) ss).1 =
      .inl (oF (qTwo (runPos Kf' xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ)
          (xs 0 • S.g)) (mainR S e xs σ A ω)).run St1.init) ss).1.1.2.1
        (xs 0 • S.g + (runPos Kf' xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ)
          (xs 0 • S.g)) (mainR S e xs σ A ω)).run St1.init) ss).1.2.off.1 • S.g)
        (runPos Kf' xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ)
          (xs 0 • S.g)) (mainR S e xs σ A ω)).run St1.init) ss).1.1.1)) := by
  classical
  unfold oaGx oa1
  rw [runPos_bind, runPos_q1_bind, runPos_pure, mainR_eq]
  have hq : ∀ (x : D5 n π F G M) (ss' : PS n π NB F),
      (runPos Kf' xs (q1 (fwd x : D1 n π NB F G M)) ss').2 = ss' := fun x ss' =>
    congrArg Prod.snd (runPos_q1_oth (F := F) (G := G) (M := M) Kf' xs (oF x) ss')
  refine ⟨?_, rfl⟩
  dsimp only
  rw [hq]

theorem runPos_combL_state :
    (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).2 =
      (run₂ S e Kf xs σ A ω c').2 := by
  unfold combL withLog
  rw [runPos_bind, runPos_bind, runPos_pure]
  obtain ⟨w1, w2⟩ := runPos_withLog Kf xs (oaGx S e (NB := NB) A ω σ (xs 0)) [] (ps0 Lc)
  obtain ⟨o1, o2⟩ := runPos_oaGx S e A ω σ xs Kf (ps0 Lc)
  rw [w1, o2, w2, o1, runPos_ovImpl]
  rw [(runPos_withLog _ xs (oaGx S e (NB := NB) A ω σ (xs 0)) [] _).2,
      (runPos_oaGx S e A ω σ xs _ _).1]
  rfl

/-- **The logged two runs, with positions, are the logged two runs against `hR`.** -/
theorem runPos_combL :
    (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1 =
      outH (hR S e Kf xs σ A ω c') (combL S e (NB := NB) A ω σ (xs 0) c') := by
  unfold outH hR
  refine runPos_eq_runH Kf xs _ (ps0 Lc) _ [] fun p t hp => ?_
  rw [runPos_combL_state] at hp
  unfold hdeR
  rw [hp]
  rfl

end red

end Frost.Fig5
