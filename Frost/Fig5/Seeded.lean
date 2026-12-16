import Frost.Fig5.RedEval

/-!
  # FROST-Interactive, exact Fig. 5: runs with positions

  * `runPos_eq_runH`: a run with positions is the run against any function agreeing, on the
    nonce points, with `xs` at their final positions.
  * `PosI`: starting from the positions `0, 1, 2, …`, a nonce point has position `t` exactly when it
    is the `t`-th point of the log (as long as the positions do not run out, `posI_runPos`).
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter
open Frost.Plain.PedPoP (seedStep runSeed runSeed_pure runSeed_query_bind runSeed_bind)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] {Lc : ℕ}

section det

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F)

omit [AddCommGroup G] [Module F G] in
/-- **A run with positions is a run against a function**, agreeing with the final positions. -/
theorem runPos_eq_runH {α : Type} (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ (ss : PS n π NB F) (Hde : DEp n π NB F → F) (L : List (D1 n π NB F G M)),
      (∀ p t, (runPos Kf xs oa ss).2.1 p = some t → Hde p = xsAt xs t) →
      (runPos Kf xs oa ss).1 = (runH (Sum.elim Kf Hde) oa L).1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _; rfl
  | query_bind x k ih =>
    intro ss Hde L h
    rcases x with o | p
    · have e1 : runPos Kf xs (liftM ((H1 n π NB F G M).query (.inl o)) >>= k) ss =
          runPos Kf xs (k (Kf o)) ss := runPos_oth Kf xs o k ss
      rw [e1] at h ⊢
      rw [runH_query_bind]
      exact ih _ _ _ _ h
    · have e1 : runPos Kf xs (liftM ((H1 n π NB F G M).query (.inr p)) >>= k) ss =
          runPos Kf xs (k (xsAt xs (seedStep p ss).1)) (seedStep p ss).2 := runPos_de Kf xs p k ss
      rw [e1] at h ⊢
      rw [runH_query_bind]
      have hp : Hde p = xsAt xs (seedStep p ss).1 := by
        refine h p _ ?_
        exact runPos_cache_mono Kf xs _ _ p _ (Frost.Plain.PedPoP.seedStep_cache_self p ss)
      simp only [Sum.elim_inr]
      rw [hp]
      exact ih _ _ _ _ h

end det

/-! ## Positions in order -/

/-- The position state after the first `t` positions were taken, in order, by `log`. -/
def PosI (Lc : ℕ) (ss : PS n π NB F) : Prop :=
  ss.2.2.length ≤ Lc ∧ ss.2.1 = List.range' ss.2.2.length (Lc - ss.2.2.length) ∧
    ∀ p t, ss.1 p = some t ↔ ss.2.2[t]? = some p

omit [Field F] [DecidableEq F] in
/-- `PosI` holds at the start: no position assigned, the positions `0, …, Lc - 1` available, and
an empty log. -/
theorem posI_init (Lc : ℕ) : PosI Lc ((∅, List.range Lc, []) : PS n π NB F) := by
  refine ⟨by simp, by simp [List.range_eq_range'], fun p t => ?_⟩
  simp

omit [Field F] in
theorem posI_seedStep (p : DEp n π NB F) (ss : PS n π NB F) (h : PosI Lc ss)
    (hl : (ss.1 p).isSome = true ∨ ss.2.2.length < Lc) : PosI Lc (seedStep p ss).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold seedStep
  rcases hp : ss.1 p with _ | v
  · simp only
    have hlt : ss.2.2.length < Lc := by
      rcases hl with hl | hl
      · rw [hp] at hl; cases hl
      · exact hl
    obtain ⟨c, sd, l⟩ := ss
    simp only at h1 h2 h3 hlt hp ⊢
    rw [h2]
    have : Lc - l.length = (Lc - (l.length + 1)) + 1 := by omega
    rw [this, List.range'_succ]
    simp only
    refine ⟨by simp; omega, by simp [Nat.add_comm], fun q t => ?_⟩
    by_cases hq : q = p
    · subst hq
      rw [QueryCache.cacheQuery_self]
      constructor
      · intro ht
        have := Option.some.inj ht
        subst this
        simp
      · intro ht
        rw [List.getElem?_append] at ht
        split_ifs at ht with htl
        · exact absurd ((h3 q t).mpr ht) (by rw [hp]; simp)
        · rw [List.getElem?_singleton] at ht
          split_ifs at ht with h0
          · congr 1
            exact (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) (Nat.not_lt.mp htl)).symm
    · rw [QueryCache.cacheQuery_of_ne _ _ hq, h3 q t]
      rw [List.getElem?_append]
      split_ifs with htl
      · rfl
      · simp only [List.getElem?_singleton]
        constructor
        · intro ht
          exact absurd (List.getElem?_eq_some_iff.mp ht).1 htl
        · intro ht
          split_ifs at ht
          exact absurd (Option.some.inj ht).symm hq
  · simp only; exact ⟨h1, h2, h3⟩

omit [Field F] in
theorem seedStep_log_le (p : DEp n π NB F) (ss : PS n π NB F) :
    (seedStep p ss).2.2.2.length ≤ ss.2.2.length + 1 := by
  unfold seedStep
  rcases ss.1 p with _ | v
  · simp only; rcases ss.2.1 with _ | ⟨w, ws⟩ <;> simp
  · simp

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- **Positions stay in order** while they last: a run making at most `q` nonce queries from a
state with room for `q` more positions. -/
theorem posI_runPos (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) {α : Type}
    (oa : OracleComp (H1 n π NB F G M) α) :
    ∀ q, oa.IsQueryBoundP (fun t => t.isRight = true) q → ∀ ss : PS n π NB F, PosI Lc ss →
      ss.2.2.length + q ≤ Lc →
      PosI Lc (runPos Kf xs oa ss).2 ∧ (runPos Kf xs oa ss).2.2.2.length ≤ ss.2.2.length + q := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro q _ ss h hq; exact ⟨h, by simp⟩
  | query_bind x k ih =>
    intro q hb ss h hq
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases x with o | p
    · have e1 : runPos Kf xs (liftM ((H1 n π NB F G M).query (.inl o)) >>= k) ss =
          runPos Kf xs (k (Kf o)) ss := runPos_oth Kf xs o k ss
      rw [e1]
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hb
      exact ih _ q (hb.2 _) ss h hq
    · have e1 : runPos Kf xs (liftM ((H1 n π NB F G M).query (.inr p)) >>= k) ss =
          runPos Kf xs (k (xsAt xs (seedStep p ss).1)) (seedStep p ss).2 := runPos_de Kf xs p k ss
      rw [e1]
      simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hb
      have hpos := hb.1
      have h' := posI_seedStep p ss h (Or.inr (by omega))
      have hlen := seedStep_log_le p ss
      obtain ⟨a1, a2⟩ := ih _ (q - 1) (hb.2 _) _ h' (by omega)
      exact ⟨a1, by omega⟩

/-! ## Responses of the records -/

section zinv

variable (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- Every record's response is `d + e ρ + λ (s + δ) c`. -/
def ZInv (H : D1 n π NB F G M → F) (sh : Fin n → F) (st : St1 n π NB F G M) : Prop :=
  ∀ r ∈ st.recs, r.z = (secT H r.i r.tag).1 + (secT H r.i r.tag).2.1 * r.ρ +
    lam5 S r.B r.i * (sh r.i + r.δ) * r.c

omit [DecidableEq M] in
/-- `ZInv` holds after any run of the pure hybrid handler `implP1` with the real responses `resp1`
from the initial state: every record's response is `d + e ρ + λ (s + δ) c`. -/
theorem zinv_run (H : D1 n π NB F G M → F) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) :
    ZInv S H sh ((simulateQ (implP1 S e H (resp1 S H sh) Y) oa).run St1.init : Id _).2 := by
  refine sim_inv_id _ (ZInv S H sh) (fun t st hI => ?_) oa St1.init (by simp [ZInv, St1.init])
  rcases t with x | q
  · exact hI
  · cases q with
    | prep1 i =>
      change ZInv S H sh (prep1P1 e H i st).2
      unfold prep1P1; split_ifs <;> exact hI
    | prep2 i Ks =>
      change ZInv S H sh (prep2P1 S H i Ks st).2
      unfold prep2P1; split <;> (try split_ifs) <;> exact hI
    | prep3 i LJ =>
      change ZInv S H sh (prep3P1 S H i LJ st).2
      unfold prep3P1; split <;> (try split) <;> exact hI
    | sign1 i m B =>
      change ZInv S H sh (sign1P1 e H i m B st).2
      unfold sign1P1
      split_ifs
      · exact hI
      · split
        · exact hI
        · split_ifs <;> exact hI
    | sign2 i j ρs =>
      change ZInv S H sh (sign2P1 S H (resp1 S H sh) Y i j ρs st).2
      unfold sign2P1
      split
      · split_ifs
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hI r hr
          · simp only [List.mem_singleton] at hr; subst hr; rfl
        · exact hI
      · exact hI
    | setOff Δ δ =>
      change ZInv S H sh (setOff1 st Δ δ)
      unfold setOff1; split_ifs <;> exact hI

end zinv

end Frost.Fig5
