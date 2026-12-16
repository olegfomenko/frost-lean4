import Frost.Fig5.Oracle
import Frost.Inter.Theorem

/-!
  # FROST-Interactive, exact Fig. 5: query counting for the hybrid

  Counting the hybrid's queries for any predicate `P` on its points, with cost `cO` for a point
  off the nonces and `cD` for a nonce point: a hash query costs `cO`, a request at most
  `π (2 cD + 4 cO) + 2n cO + 3 cO + 2 cD` (`gameStep1_bound`, `gameRun1_bound`). With `P` true
  everywhere this is the total count, and with `P` the nonce points it is the count of nonce
  points.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

section bounds

variable (P : D1 n π NB F G M → Prop) [DecidablePred P] (cO cD : ℕ)
  (hO : ∀ o, P (.inl o) → 0 < cO) (hD : ∀ p, P (.inr p) → 0 < cD)

/-- The cost of a request. -/
def reqCost (n π cO cD : ℕ) : ℕ := π * (2 * cD + 4 * cO) + 2 * n * cO + 3 * cO + 2 * cD

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
include hO in
theorem q1_boundO (o : Oth n π NB F G M) :
    (q1 (.inl o : D1 n π NB F G M)).IsQueryBoundP P cO := by
  unfold q1; rw [isQueryBoundP_query_iff]; exact hO o

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
include hD in
theorem q1_boundD (p : DEp n π NB F) :
    (q1 (F := F) (G := G) (M := M) (.inr p : D1 n π NB F G M)).IsQueryBoundP P cD := by
  unfold q1; rw [isQueryBoundP_query_iff]; exact hD p

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
include hO in
theorem valM_bound (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    (valM (NB := NB) prog x).IsQueryBoundP P cO := by
  classical
  unfold valM
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · exact q1_boundO P cO hO _
  · exact q1_boundO P cO hO _

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
include hO hD in
theorem secM_bound (i : Fin n) (b : Fin NB) (Ks : Fin n → F) :
    (secM (G := G) (M := M) i b Ks).IsQueryBoundP P (π * (2 * cD + 4 * cO)) := by
  classical
  unfold secM
  suffices h : ∀ l : List (Fin π), (l.mapM fun k => do
      let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
      let e ← q1 (dePt i b Ks k 1)
      let a ← q1 (oPt i b Ks k 0)
      let b' ← q1 (oPt i b Ks k 1)
      let ka ← q1 (oPt i b Ks k 2)
      let kb ← q1 (oPt i b Ks k 3)
      pure ((d, e, a, b'), (ka, kb))).IsQueryBoundP P (l.length * (2 * cD + 4 * cO)) by
    simpa using h (List.finRange π)
  intro l
  induction l with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons k l ih =>
    rw [List.mapM_cons]
    have hD' := q1_boundD P cD hD (G := G) (M := M)
    have hO' := q1_boundO P cO hO (NB := NB) (F := F) (G := G) (M := M)
    refine (isQueryBoundP_bind (isQueryBoundP_bind (hD' _) fun _ _ =>
      isQueryBoundP_bind (hD' _) fun _ _ => isQueryBoundP_bind (hO' _) fun _ _ =>
      isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_bind (hO' _) fun _ _ =>
      isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_pure _ _ 0) fun _ _ =>
      isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
    simp only [List.length_cons]; ring_nf; omega

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
include hO hD in
theorem secQ_bound (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) :
    (secQ (G := G) (M := M) i t).IsQueryBoundP P (2 * cD + 2 * cO) := by
  classical
  unfold secQ
  have hD' := q1_boundD P cD hD (G := G) (M := M)
  have hO' := q1_boundO P cO hO (NB := NB) (F := F) (G := G) (M := M)
  exact (isQueryBoundP_bind (hD' _) fun _ _ =>
    isQueryBoundP_bind (hD' _) fun _ _ => isQueryBoundP_bind (hO' _) fun _ _ =>
    isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [DecidableEq M] in
include hO in
theorem allM_bound1 (prog : List ((Fin π → KT G) × F)) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs : List (Fin n)) :
    (xs.allM fun l => do
        let c ← q1 (NB := NB) (fwd (qFour l Φ))
        let Kl ← valM prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))).IsQueryBoundP P
      (2 * xs.length * cO) := by
  classical
  induction xs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons x xs ih =>
    rw [List.allM_cons]
    refine (isQueryBoundP_bind (isQueryBoundP_bind (q1_boundO P cO hO _) fun _ _ =>
      isQueryBoundP_bind (valM_bound P cO hO _ _) fun _ _ => isQueryBoundP_pure _ _ 0)
      fun b _ => ?_).mono (show cO + (cO + 0) + 2 * xs.length * cO ≤ 2 * (x :: xs).length * cO by
        simp only [List.length_cons]; ring_nf; omega)
    cases b
    · exact isQueryBoundP_pure _ _ _
    · exact ih

omit [DecidableEq M] in
include hO hD in
/-- **One step**: a hash query costs `cO`, a request at most `reqCost`. -/
theorem gameStep1_bound (sh : Fin n → F) (Y : G) (t : (S5 n π F G M).Domain)
    (st : St1 n π NB F G M) :
    ((game1 S e (NB := NB) sh Y t).run st).IsQueryBoundP P
      (if t.isLeft = true then cO else reqCost n π cO cD) := by
  classical
  have hO' := q1_boundO P cO hO (NB := NB) (F := F) (G := G) (M := M)
  have hR : 2 * cO ≤ reqCost n π cO cD := by unfold reqCost; omega
  rcases t with x | q
  · simp only [Sum.isLeft_inl, ite_true]
    exact (isQueryBoundP_bind (valM_bound P cO hO _ x) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by omega)
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep1 i =>
      change (prep1O e (π := π) (G := G) (M := M) i st).IsQueryBoundP _ _
      unfold prep1O
      split_ifs
      · exact (isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
      · exact isQueryBoundP_pure _ _ _
    | prep2 i Ks =>
      change (prep2O S i Ks st).IsQueryBoundP _ _
      unfold prep2O
      split
      · split_ifs
        · exact (isQueryBoundP_bind (secM_bound P cO cD hO hD _ _ _) fun _ _ =>
            isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_bind (hO' _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono (by unfold reqCost; omega)
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | prep3 i LJ =>
      change (prep3O S i LJ st).IsQueryBoundP _ _
      unfold prep3O
      split
      · split
        · have hl := othersI_length i
          refine (isQueryBoundP_bind (allM_bound1 S P cO hO _ _ _ LJ (othersI i)) fun _ _ =>
            isQueryBoundP_bind (secM_bound P cO cD hO hD _ _ _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono ?_
          unfold reqCost
          have : 2 * (othersI i).length * cO ≤ 2 * n * cO :=
            Nat.mul_le_mul_right _ (by omega)
          omega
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
          · exact (isQueryBoundP_bind (secQ_bound P cO cD hO hD _ _) fun _ _ =>
              isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
              (by unfold reqCost; omega)
          · exact isQueryBoundP_pure _ _ _
    | sign2 i j ρs =>
      change (sign2O S sh Y i j ρs st).IsQueryBoundP _ _
      unfold sign2O
      split
      · split_ifs
        · exact (isQueryBoundP_bind (secQ_bound P cO cD hO hD _ _) fun _ _ =>
            isQueryBoundP_bind (hO' _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
            (by unfold reqCost; omega)
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | setOff Δ δ => exact isQueryBoundP_pure _ _ _

omit [DecidableEq M] in
include hO hD in
/-- **A run** with `nH` hash queries and `nO` requests costs at most `nH cO + nO reqCost`. -/
theorem gameRun1_bound (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ nH nO, oa.IsQueryBoundP (fun t => t.isLeft = true) nH →
      oa.IsQueryBoundP (fun t => t.isRight = true) nO → ∀ st,
        ((simulateQ (game1 S e (NB := NB) sh Y) oa).run st).IsQueryBoundP P
          (nH * cO + nO * reqCost n π cO cD) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro nH nO hH hOq st
    rw [isQueryBoundP_query_bind_iff] at hH hOq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hs := gameStep1_bound S e P cO cD hO hD sh Y t st
    rcases t with x | q
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hH hs
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hOq
      refine (isQueryBoundP_bind hs fun p _ => ih p.1 (nH - 1) nO (hH.2 _) (hOq.2 _) p.2).mono ?_
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hH.1
      simp only [Nat.zero_add, Nat.add_sub_cancel]
      ring_nf; omega
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hH hs
      simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hOq
      refine (isQueryBoundP_bind hs fun p _ => ih p.1 nH (nO - 1) (hH.2 _) (hOq.2 _) p.2).mono ?_
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hOq.1
      simp only [Nat.zero_add, Nat.add_sub_cancel]
      ring_nf; omega

end bounds

end Frost.Fig5
