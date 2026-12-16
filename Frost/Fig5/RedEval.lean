import Frost.Fig5.Red

/-!
  # FROST-Interactive, exact Fig. 5: evaluating the reduction

  `hybPos Kf xs`: the hybrid's oracle with every point but the honest nonces answered by `Kf`, and
  a nonce point answered `xs (t + 1)` for its position `t` (`runPos`: run with positions assigned
  in order of first appearance). `implR_step`: one step of the reduction, evaluated with `Kf` and
  the true discrete-log oracle, is the hybrid's step run with positions, and records the response
  points.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter
open Frost.Plain.PedPoP (seedStep runSeed runSeed_pure runSeed_query_bind runSeed_bind)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  {Lc : ℕ}

/-- The position oracle. -/
abbrev PO (n π NB : ℕ) (F : Type) := DEp n π NB F →ₒ ℕ

/-- The hybrid's oracle answered by `Kf` and, at a nonce point, by `xs` at its position. -/
def hybPos (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) :
    QueryImpl (H1 n π NB F G M) (OracleComp (PO n π NB F)) := fun x =>
  match x with
  | .inl o => pure (Kf o)
  | .inr p => (xsAt xs) <$> liftM (OracleSpec.query (spec := PO n π NB F) p)

/-- A hybrid computation run with positions. -/
def runPos (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) {α : Type}
    (oa : OracleComp (H1 n π NB F G M) α) (ss : PS n π NB F) : α × PS n π NB F :=
  runSeed (simulateQ (hybPos Kf xs) oa) ss

section pos

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F)

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- A run with positions of `pure a` returns `a` and leaves the position state unchanged. -/
@[simp] theorem runPos_pure {α : Type} (a : α) (ss : PS n π NB F) :
    runPos Kf xs (pure a : OracleComp (H1 n π NB F G M) α) ss = (a, ss) := rfl

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- A run with positions of `oa >>= ob` runs `oa`, then `ob` from the position state `oa` left. -/
theorem runPos_bind {α β : Type} (oa : OracleComp (H1 n π NB F G M) α)
    (ob : α → OracleComp (H1 n π NB F G M) β) (ss : PS n π NB F) :
    runPos Kf xs (oa >>= ob) ss =
        runPos Kf xs (ob (runPos Kf xs oa ss).1) (runPos Kf xs oa ss).2 := by
  unfold runPos; rw [simulateQ_bind, runSeed_bind]

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- A query at a point `o` off the honest nonces, in a run with positions, is answered by `Kf o`
and leaves the position state unchanged; the continuation `k` runs on `Kf o`. -/
theorem runPos_oth {β : Type} (o : Oth n π NB F G M) (k : F → OracleComp (H1 n π NB F G M) β)
    (ss : PS n π NB F) : runPos Kf xs (q1 (.inl o) >>= k) ss = runPos Kf xs (k (Kf o)) ss := by
  classical
  rw [runPos_bind]; rfl

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- A query at a nonce point `p`, in a run with positions, is answered by `xs` at the position
that `seedStep p ss` gives `p`; the continuation `k` runs from the updated position state. -/
theorem runPos_de {β : Type} (p : DEp n π NB F) (k : F → OracleComp (H1 n π NB F G M) β)
    (ss : PS n π NB F) :
    runPos Kf xs (q1 (.inr p) >>= k) ss =
      runPos Kf xs (k (xsAt xs (seedStep p ss).1)) (seedStep p ss).2 := by
  classical
  rw [runPos_bind]
  unfold runPos q1
  simp only [simulateQ_spec_query, hybPos]
  rw [map_eq_bind_pure_comp, runSeed_query_bind]
  rfl

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- The single query `q1 (.inl o)` run with positions returns `Kf o` and leaves the position
state unchanged. -/
theorem runPos_q1_oth (o : Oth n π NB F G M) (ss : PS n π NB F) :
    runPos Kf xs (q1 (F := F) (.inl o : D1 n π NB F G M)) ss = (Kf o, ss) := by
  classical
  rw [show q1 (F := F) (.inl o : D1 n π NB F G M) = q1 (.inl o) >>= pure from (bind_pure _).symm,
    runPos_oth]; rfl

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem runPos_q1_de (p : DEp n π NB F) (ss : PS n π NB F) :
    runPos Kf xs (q1 (F := F) (G := G) (M := M) (.inr p : D1 n π NB F G M)) ss =
      (xsAt xs (seedStep p ss).1, (seedStep p ss).2) := by
  classical
  rw [show q1 (F := F) (G := G) (M := M) (.inr p : D1 n π NB F G M) = q1 (.inr p) >>= pure from
    (bind_pure _).symm, runPos_de]; rfl

end pos

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- For the challenges `xs i • S.g`, the challenge at position `t` is `xsAt xs t • S.g`: `xsAt`
is its discrete logarithm. -/
theorem chalAt_smul (xs : Fin (Lc + 1) → F) (t : ℕ) :
    chalAt (fun i => xs i • S.g) t = xsAt xs t • S.g := by
  unfold chalAt xsAt; split_ifs <;> simp

/-- The reduction's view of a hybrid tuple: nonce commitments instead of nonces. -/
def toR (s : Sec F) : SecR F G := ((s.1.1 • S.g, s.1.2.1 • S.g, s.1.2.2.1, s.1.2.2.2), s.2)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pubR_toR (s : Sec F) : pubR S (toR S s).1 = pub5 S s.1 := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem secFnR_map (l : List (Sec F)) :
    secFnR (π := π) (l.map (toR S)) = fun k => toR S (secFn l k) := by
  funext k
  unfold secFnR secFn
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[(k : ℕ)]? <;> simp [toR]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem batchR_map (l : List (Sec F)) :
    batchR (π := π) S (secFnR (l.map (toR S))) = batch5 S (secFn l) := by
  rw [secFnR_map]; rfl

section eval

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F)

omit [DecidableEq M] in
theorem secRL_eval (i : Fin n) (b : Fin NB) (K : Fin n → F) (ks : List (Fin π))
    (ss : PS n π NB F) (T : Finset G) :
    evalKD S.g Kf (secRL (fun i => xs i • S.g) i b K ks ss) T =
      (((runPos Kf xs (ks.mapM fun k => do
          let d ← q1 (G := G) (M := M) (dePt i b K k 0)
          let e ← q1 (dePt i b K k 1)
          let a ← q1 (oPt i b K k 0)
          let b' ← q1 (oPt i b K k 1)
          let ka ← q1 (oPt i b K k 2)
          let kb ← q1 (oPt i b K k 3)
          pure ((d, e, a, b'), (ka, kb))) ss).1.map (toR S),
        (runPos Kf xs (ks.mapM fun k => do
          let d ← q1 (G := G) (M := M) (dePt i b K k 0)
          let e ← q1 (dePt i b K k 1)
          let a ← q1 (oPt i b K k 0)
          let b' ← q1 (oPt i b K k 1)
          let ka ← q1 (oPt i b K k 2)
          let kb ← q1 (oPt i b K k 3)
          pure ((d, e, a, b'), (ka, kb))) ss).2), T) := by
  classical
  induction ks generalizing ss with
  | nil => rfl
  | cons k ks ih =>
    simp only [secRL, List.mapM_cons, roR]
    rw [evalKD_ro_bind, evalKD_ro_bind, evalKD_ro_bind, evalKD_ro_bind, evalKD_bind, ih,
      evalKD_pure]
    simp only [bind_assoc, pure_bind, dePt, oPt]
    rw [runPos_de, runPos_de, runPos_oth, runPos_oth, runPos_oth, runPos_oth, runPos_bind,
      runPos_pure]
    simp only [List.map_cons, toR, chalAt_smul]
    rfl

omit [DecidableEq M] in
theorem secTR_eval (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) (ss : PS n π NB F)
    (T : Finset G) :
    evalKD S.g Kf (secTR (G := G) (M := M) (fun i => xs i • S.g) i t ss) T =
      ((((runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss).1.1 • S.g,
        (runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss).1.2.1 • S.g,
        (runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss).1.2.2.1,
        (runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss).1.2.2.2),
        (runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss).2), T) := by
  classical
  simp only [secTR, roR, secQ]
  rw [evalKD_ro_bind, evalKD_ro_bind, evalKD_pure]
  simp only [dePt, oPt]
  rw [runPos_de, runPos_de, runPos_oth, runPos_oth, runPos_pure]
  simp only [chalAt_smul]
  rfl

end eval

/-! ## One step -/

/-- The position of a nonce point in a position state. -/
def posOf (ss : PS n π NB F) (p : DEp n π NB F) : ℕ := (ss.1 p).getD 0

/-- The answer at a point of the game's domain, with `Oth` answered by `Kf`. -/
def valK (Kf : Oth n π NB F G M → F) (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) : F :=
  match x with
  | .inr (.inr (.inl Kb)) => (progOf prog Kb).getD (Kf (oF x))
  | _ => Kf (oF x)

/-- The response points of the reduction's records. -/
noncomputable def ptsR (chal : Fin (Lc + 1) → G) (σ : Fin d → F)
    (s : RSt n π NB F G M) : Finset G :=
  (s.1.recs.map fun r => ptR S e chal σ r.i
    (chalAt chal (posOf s.2 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0)))
    (chalAt chal (posOf s.2 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1))) r.B r.ρ r.c).toFinset

/-- Every record's nonce points have positions. -/
def Cached (s : RSt n π NB F G M) : Prop :=
  ∀ r ∈ s.1.recs, ∀ c, (s.2.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)).isSome = true

section step

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)

omit [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem runPos_valM (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) (ss : PS n π NB F) :
    runPos Kf xs (valM (NB := NB) prog x) ss = (valK Kf prog x, ss) := by
  classical
  rcases x with x | x | x | x | x
  · unfold valM valK; exact runPos_q1_oth Kf xs _ ss
  · unfold valM valK; exact runPos_q1_oth Kf xs _ ss
  · unfold valM valK
    simp only
    cases progOf prog x with
    | some v => rfl
    | none => exact runPos_q1_oth Kf xs _ ss
  · unfold valM valK; exact runPos_q1_oth Kf xs _ ss
  · unfold valM valK; exact runPos_q1_oth Kf xs _ ss

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- If `ss'` keeps every position assigned in `ss`, a nonce point that has a position in `ss` has
the same position in `ss'`. -/
theorem posOf_mono {ss ss' : PS n π NB F}
    (h : ∀ y v, ss.1 y = some v → ss'.1 y = some v) {p : DEp n π NB F}
    (hp : (ss.1 p).isSome = true) : posOf ss' p = posOf ss p := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp
  unfold posOf; rw [hv, h p v hv]

omit [DecidableEq M] [DecidableEq F] in
theorem ptsR_eq_of (chal : Fin (Lc + 1) → G) {st st' : St1 n π NB F G M} {ss ss' : PS n π NB F}
    (hrecs : st'.recs = st.recs) (h : ∀ y v, ss.1 y = some v → ss'.1 y = some v)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    ptsR S e chal σ (st', ss') = ptsR S e chal σ (st, ss) := by
  classical
  unfold ptsR
  rw [hrecs]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  simp only
  rw [posOf_mono h (hC r hr 0), posOf_mono h (hC r hr 1)]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem cached_of {st st' : St1 n π NB F G M} {ss ss' : PS n π NB F}
    (hrecs : st'.recs = st.recs) (h : ∀ y v, ss.1 y = some v → ss'.1 y = some v)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) : Cached ((st', ss') : RSt n π NB F G M) := by
  intro r hr c
  rw [hrecs] at hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hC r hr c)
  simp [h _ v hv]

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- A run with positions keeps every position already assigned. -/
theorem runPos_cache_mono {α : Type} (oa : OracleComp (H1 n π NB F G M) α) (ss : PS n π NB F) :
    ∀ y v, ss.1 y = some v → (runPos Kf xs oa ss).2.1 y = some v :=
  fun _ _ hy => Frost.Plain.PedPoP.runSeed_cache_mono _ ss hy

/-- The step's target: the hybrid step run with positions, in the reduction's state shape. -/
noncomputable def tgtStep (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (T : Finset G) : ((S5 n π F G M).Range t × RSt n π NB F G M) × Finset G :=
  let r := runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss
  ((r.1.1, (r.1.2, r.2)), T ∪ ptsR S e (fun i => xs i • S.g) σ (r.1.2, r.2))

omit [DecidableEq M] in
theorem step_prep1 (i : Fin n) (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G)
    (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
        (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep1 i))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.prep1 i)) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inr (.prep1 i))).run st =
    prep1O e (π := π) (G := G) (M := M) i st := rfl
  rw [hg]
  change evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep1 i))) (st, ss)) T = _
  simp only [implR]
  unfold prep1O
  by_cases h : i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i < NB
  · rw [dite_eq_left h, dite_eq_left h, roR, evalKD_ro_bind, evalKD_pure]
    simp only [kPt]
    rw [runPos_oth, runPos_pure]
    simp only
    have hp : ∀ st' : St1 n π NB F G M, st'.recs = st.recs →
        ptsR S e (fun i => xs i • S.g) σ (st', ss) = ptsR S e (fun i => xs i • S.g) σ (st, ss) :=
      fun st' h => ptsR_eq_of S e σ _ h (fun _ _ h => h) hC
    rw [hp]
    · rw [Finset.union_eq_left.mpr hT]; rfl
    · rfl
  · rw [dite_eq_right h, dite_eq_right h, evalKD_pure, runPos_pure]
    simp only
    rw [Finset.union_eq_left.mpr hT]

omit [DecidableEq F] [DecidableEq M] in
theorem evalKD_valR (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) (T : Finset G) :
    evalKD S.g Kf (valR (NB := NB) prog x) T = (valK Kf prog x, T) := by
  classical
  rcases x with x | x | x | x | x
  · unfold valR valK roR; rw [show roD (F := F) (G := G) (oF (n := n) (π := π) (NB := NB) (M := M)
      (.inl x)) = roD _ >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl
  · unfold valR valK roR; rw [show roD (F := F) (G := G) (oF (n := n) (π := π) (NB := NB) (M := M)
      (.inr (.inl x))) = roD _ >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl
  · unfold valR valK
    simp only
    cases progOf prog x with
    | some v => rfl
    | none =>
      unfold roR; rw [show roD (F := F) (G := G) (oF (n := n) (π := π) (NB := NB) (M := M)
        (.inr (.inr (.inl x)))) = roD _ >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl
  · unfold valR valK roR; rw [show roD (F := F) (G := G) (oF (n := n) (π := π) (NB := NB) (M := M)
      (.inr (.inr (.inr (.inl x))))) = roD _ >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl
  · unfold valR valK roR; rw [show roD (F := F) (G := G) (oF (n := n) (π := π) (NB := NB) (M := M)
      (.inr (.inr (.inr (.inr x))))) = roD _ >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl

omit [DecidableEq M] in
theorem evalKD_allMR (prog : List ((Fin π → KT G) × F)) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs' : List (Fin n)) (T : Finset G) :
    evalKD S.g Kf (xs'.allM fun l => do
        let c ← roR (G := G) (M := M) (NB := NB) (oF (qFour l Φ))
        let Kl ← valR (NB := NB) prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) T =
      (xs'.all (batchOk5 S (valK Kf prog) Φ Ks LJ), T) := by
  classical
  induction xs' with
  | nil => rfl
  | cons x xs' ih =>
    rw [List.allM_cons, List.all_cons]
    simp only [bind_assoc, pure_bind]
    rw [roR, evalKD_ro_bind, evalKD_bind, evalKD_valR]
    dsimp only
    unfold batchOk5
    have hv : valK Kf prog (qFour x Φ) = Kf (oF (qFour x Φ)) := rfl
    rw [hv]
    by_cases h1 : (∀ k, NZT ((LJ x).1 k)) ∧
        valK Kf prog (qThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) (Kf (oF (qFour x Φ)))) =
          Ks x
    · have hd := decide_eq_true h1
      rw [ite_eq_left hd, hd, Bool.true_and]; exact ih
    · have hd := decide_eq_false h1
      rw [ite_eq_right (by rw [hd]; simp), hd, Bool.false_and, evalKD_pure]

omit [DecidableEq M] in
theorem runPos_allM1 (prog : List ((Fin π → KT G) × F)) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs' : List (Fin n)) (ss : PS n π NB F) :
    runPos Kf xs (xs'.allM fun l => do
        let c ← q1 (fwd (qFour l Φ))
        let Kl ← valM prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) ss =
      (xs'.all (batchOk5 S (valK Kf prog) Φ Ks LJ), ss) := by
  classical
  induction xs' with
  | nil => rfl
  | cons x xs' ih =>
    rw [List.allM_cons, List.all_cons]
    simp only [bind_assoc, pure_bind, fwd]
    rw [runPos_oth, runPos_bind, runPos_valM]
    dsimp only
    unfold batchOk5
    have hv : valK Kf prog (qFour x Φ) = Kf (Sum.inl (qFour x Φ)) := rfl
    rw [hv]
    by_cases h1 : (∀ k, NZT ((LJ x).1 k)) ∧
        valK Kf prog
            (qThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) (Kf (Sum.inl (qFour x Φ)))) =
          Ks x
    · have hd := decide_eq_true h1
      rw [ite_eq_left hd, hd, Bool.true_and]; exact ih
    · have hd := decide_eq_false h1
      rw [ite_eq_right (by rw [hd]; simp), hd, Bool.false_and, runPos_pure]

omit [DecidableEq M] in
theorem step_hash (x : D5 n π F G M) (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G)
    (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inl x)).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inl x) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inl x)).run st =
    (valM st.prog x >>= fun v => pure (v, st)) := rfl
  rw [hg, runPos_bind, runPos_valM, runPos_pure]
  have hi : (implR S e (fun i => xs i • S.g) σ roR (.inl x)).run (st, ss) =
      (valR (NB := NB) st.prog x >>= fun v => pure (v, (st, ss))) := by
    rcases x with x | x | x | x | x
    · rfl
    · rfl
    · simp only [implR, valR, StateT.run]
      cases progOf st.prog x <;> rfl
    · rfl
    · rfl
  rw [hi, evalKD_bind, evalKD_valR, evalKD_pure]
  simp only
  rw [Finset.union_eq_left.mpr hT]

omit [DecidableEq M] in
theorem step_setOff (Δ : F) (δ : Fin n → F) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (T : Finset G) (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.setOff Δ δ))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.setOff Δ δ)) st ss T := by
  classical
  unfold tgtStep
  change ((((), (setOff1 st Δ δ, ss)), T) : _) = _
  have hr : (setOff1 st Δ δ).recs = st.recs := by unfold setOff1; split_ifs <;> rfl
  change _ =
      ((((), (setOff1 st Δ δ, ss)), T ∪ ptsR S e (fun i => xs i • S.g) σ (setOff1 st Δ δ, ss)))
  rw [ptsR_eq_of S e σ _ hr (fun _ _ h => h) hC, Finset.union_eq_left.mpr hT]

omit [DecidableEq M] in
theorem step_prep2 (i : Fin n) (Ks : Fin n → F) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (T : Finset G) (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep2 i Ks))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.prep2 i Ks)) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inr (.prep2 i Ks))).run st =
    prep2O S i Ks st := rfl
  rw [hg]
  change evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep2 i Ks))) (st, ss)) T = _
  simp only [implR]
  unfold prep2O
  rcases hp : st.pend i with _ | p
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only
    by_cases hΦ : p.Φ = none
    · rw [ite_eq_left hΦ, ite_eq_left hΦ]
      rw [evalKD_bind, secRL_eval S Kf xs, roR, evalKD_ro_bind, roR, evalKD_ro_bind, evalKD_pure]
      unfold secM
      rw [runPos_bind]
      simp only [fwd]
      rw [runPos_oth, runPos_oth, runPos_pure]
      simp only [secFnR_map, pubR_toR]
      have hp' : ∀ st' : St1 n π NB F G M, st'.recs = st.recs → ∀ ss' : PS n π NB F,
          (∀ y v, ss.1 y = some v → ss'.1 y = some v) →
          ptsR S e (fun i => xs i • S.g) σ (st', ss') = ptsR S e (fun i => xs i • S.g) σ (st, ss) :=
        fun st' h ss' h' => ptsR_eq_of S e σ _ h h' hC
      rw [hp']
      · rw [Finset.union_eq_left.mpr hT]; rfl
      · rfl
      · exact runPos_cache_mono Kf xs _ ss
    · rw [ite_eq_right hΦ, ite_eq_right hΦ, evalKD_pure, runPos_pure]
      simp only
      rw [Finset.union_eq_left.mpr hT]

omit [DecidableEq M] in
theorem step_prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G)
    (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep3 i LJ))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.prep3 i LJ)) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inr (.prep3 i LJ))).run st =
    prep3O S i LJ st := rfl
  rw [hg]
  change evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.prep3 i LJ))) (st, ss)) T = _
  simp only [implR]
  unfold prep3O
  rcases hp : st.pend i with _ | p
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only
    rcases hΦ : p.Φ with _ | Φ
    · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
    · simp only
      have hA := evalKD_allMR S Kf st.prog Φ p.Ks LJ (othersI i) T
      unfold valR at hA
      rw [evalKD_bind, hA, evalKD_bind, secRL_eval S Kf xs, evalKD_pure]
      rw [runPos_bind, runPos_allM1, runPos_bind]
      unfold secM
      rw [runPos_pure]
      simp only [secFnR_map, pubR_toR]
      have hp' : ∀ st' : St1 n π NB F G M, st'.recs = st.recs → ∀ ss' : PS n π NB F,
          (∀ y v, ss.1 y = some v → ss'.1 y = some v) →
          ptsR S e (fun i => xs i • S.g) σ (st', ss') = ptsR S e (fun i => xs i • S.g) σ (st, ss) :=
        fun st' h ss' h' => ptsR_eq_of S e σ _ h h' hC
      rw [hp']
      · rw [Finset.union_eq_left.mpr hT]; rfl
      · rfl
      · exact runPos_cache_mono Kf xs _ ss

omit [DecidableEq M] in
theorem step_sign1 (i : Fin n) (m : M) (B : CL n G) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (T : Finset G) (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.sign1 i m B))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.sign1 i m B)) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inr (.sign1 i m B))).run st =
    sign1O e (NB := NB) i m B st := rfl
  rw [hg]
  change evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.sign1 i m B))) (st, ss)) T =
      _
  simp only [implR]
  unfold sign1O
  by_cases hc : i ∈ corrSet e
  · rw [ite_eq_left hc, ite_eq_left hc, evalKD_pure, runPos_pure]
    simp only; rw [Finset.union_eq_left.mpr hT]
  rw [ite_eq_right hc, ite_eq_right hc]
  rcases hsl : (st.slots i)[st.next i]? with _ | sl
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only
    by_cases hok : RowOk1 i sl B
    · rw [ite_eq_left hok, ite_eq_left hok, evalKD_bind, secTR_eval S Kf xs, roR, evalKD_ro_bind,
        evalKD_pure,
        runPos_bind]
      simp only [fwd]
      rw [runPos_oth, runPos_pure]
      have hp' : ∀ st' : St1 n π NB F G M, st'.recs = st.recs → ∀ ss' : PS n π NB F,
          (∀ y v, ss.1 y = some v → ss'.1 y = some v) →
          ptsR S e (fun i => xs i • S.g) σ (st', ss') = ptsR S e (fun i => xs i • S.g) σ (st, ss) :=
        fun st' h ss' h' => ptsR_eq_of S e σ _ h h' hC
      simp only
      rw [hp']
      · rw [Finset.union_eq_left.mpr hT]; rfl
      · rfl
      · exact runPos_cache_mono Kf xs _ ss
    · rw [ite_eq_right hok, ite_eq_right hok, evalKD_pure, runPos_pure]
      simp only; rw [Finset.union_eq_left.mpr hT]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem ptR_eq (dd ee : F) (i : Fin n) (B : CL n G) (ρ c : F) :
    ptR S e (fun i => xs i • S.g) σ i (dd • S.g) (ee • S.g) B ρ c =
      (dd + ee * ρ + lam5 S B i * shareF S e (xs 0) σ i * c) • S.g := by
  unfold ptR
  rw [show (fun i => xs i • S.g) 0 = xs 0 • S.g from rfl, shareG_eq]
  simp only [add_smul, smul_smul]
  congr 2
  · ring_nf
  · ring

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem posOf_seedStep_self (p : DEp n π NB F) (ss : PS n π NB F) :
    posOf (seedStep p ss).2 p = (seedStep p ss).1 := by
  unfold posOf; rw [Frost.Plain.PedPoP.seedStep_cache_self]; rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem posOf_seedStep_of_some (p q : DEp n π NB F) (ss : PS n π NB F)
    (h : (ss.1 q).isSome = true) : posOf (seedStep p ss).2 q = posOf ss q := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  unfold posOf; rw [Frost.Plain.PedPoP.seedStep_cache_mono _ _ hv, hv]

omit [DecidableEq M] [DecidableEq F] in
theorem ptsR_append (chal : Fin (Lc + 1) → G) {st st' : St1 n π NB F G M} {ss ss' : PS n π NB F}
    (r : Rec1 n π NB F G M) (hrecs : st'.recs = st.recs ++ [r])
    (h : ∀ y v, ss.1 y = some v → ss'.1 y = some v)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    ptsR S e chal σ (st', ss') = ptsR S e chal σ (st, ss) ∪
      {ptR S e chal σ r.i (chalAt chal (posOf ss' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0)))
        (chalAt chal (posOf ss' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1))) r.B r.ρ r.c} := by
  classical
  unfold ptsR
  rw [hrecs, List.map_append, List.toFinset_append]
  congr 1
  · congr 1
    refine List.map_congr_left fun r hr => ?_
    simp only
    rw [posOf_mono h (hC r hr 0), posOf_mono h (hC r hr 1)]

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem runPos_secQ (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) (ss : PS n π NB F) :
    runPos Kf xs (secQ (π := π) (G := G) (M := M) i t) ss =
      ((xsAt xs (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).1,
        xsAt xs (seedStep (i, t.1, t.2.1, t.2.2, 1) (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).2).1,
        Kf (oO i t.1 t.2.1 t.2.2 0), Kf (oO i t.1 t.2.1 t.2.2 1)),
        (seedStep (i, t.1, t.2.1, t.2.2, 1) (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).2).2) := by
  classical
  unfold secQ
  simp only [dePt, oPt]
  rw [runPos_de, runPos_de, runPos_oth, runPos_oth, runPos_pure]
  rfl

omit [DecidableEq M] in
theorem step_sign2 (hinj : Function.Injective (· • S.g : F → G)) (i : Fin n) (j : ℕ)
    (ρs : Fin n → F) (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G)
    (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.sign2 i j ρs))).run (st, ss)) T =
      tgtStep S e Kf xs σ (.inr (.sign2 i j ρs)) st ss T := by
  classical
  unfold tgtStep
  have hg : (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)
      (.inr (.sign2 i j ρs))).run st = sign2O S (shareF S e (xs 0) σ) (xs 0 • S.g) i j ρs st := rfl
  rw [hg]
  change evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR (.inr (.sign2 i j ρs))) (st, ss))
    T = _
  simp only [implR]
  unfold sign2O
  rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩ <;> rcases hsl : (st.slots i)[j]? with _ | sl
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only [evalKD_pure, runPos_pure]; rw [Finset.union_eq_left.mpr hT]
  · simp only
    by_cases hv : Vrf5 S i sl.row B hρ ρs
    · rw [ite_eq_left hv, ite_eq_left hv]
      rw [evalKD_bind, secTR_eval S Kf xs, roR, evalKD_ro_bind, evalKD_dl_bind, evalKD_pure,
        runPos_bind, runPos_secQ]
      simp only [fwd]
      rw [runPos_oth, runPos_pure]
      simp only
      rw [ptR_eq, dlogOf_smul hinj]
      have hz : ∀ a b r l s δ c : F, a + b * r + l * s * c + l * δ * c = a + b * r + l * (s + δ) *
          c :=
        fun a b r l s δ c => by ring
      simp only [hz]
      refine Prod.ext rfl ?_
      simp only
      have hpa : ∀ (st' : St1 n π NB F G M) (ss' : PS n π NB F) (r : Rec1 n π NB F G M),
          st'.recs = st.recs ++ [r] → (∀ y v, ss.1 y = some v → ss'.1 y = some v) →
          ptsR S e (fun i => xs i • S.g) σ (st', ss') = ptsR S e (fun i => xs i • S.g) σ (st, ss) ∪
            {ptR S e (fun i => xs i • S.g) σ r.i
              (chalAt (fun i => xs i • S.g) (posOf ss' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0)))
              (chalAt (fun i => xs i • S.g) (posOf ss' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1)))
              r.B r.ρ r.c} :=
        fun st' ss' r h1 h2 => ptsR_append S e σ _ r h1 h2 hC
      rw [hpa _ _ _ rfl (fun y v hy => Frost.Plain.PedPoP.seedStep_cache_mono _ _
        (Frost.Plain.PedPoP.seedStep_cache_mono _ _ hy))]
      simp only
      rw [posOf_seedStep_of_some _ _ _ (by rw [Frost.Plain.PedPoP.seedStep_cache_self]; rfl),
        posOf_seedStep_self, posOf_seedStep_self, chalAt_smul, chalAt_smul, ptR_eq,
        ← Finset.union_assoc, Finset.union_eq_left.mpr hT, Finset.union_comm,
        Finset.singleton_union]
      rfl
    · rw [ite_eq_right hv, ite_eq_right hv, evalKD_pure, runPos_pure]
      simp only
      have hr : (close1 st i j).recs = st.recs := rfl
      rw [ptsR_eq_of S e σ _ hr (fun _ _ h => h) hC, Finset.union_eq_left.mpr hT]

omit [DecidableEq M] in
/-- A step adds at most one record, whose nonce points have positions. -/
theorem step_recs (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (ss : PS n π NB F) :
    (runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st)
      ss).1.2.recs = st.recs ∨ ∃ r, (runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ)
        (xs 0 • S.g) t).run st) ss).1.2.recs = st.recs ++ [r] ∧ ∀ c,
        ((runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st)
          ss).2.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)).isSome = true := by
  classical
  rcases t with x | q
  · left
    change (runPos Kf xs (valM st.prog x >>= fun v => pure (v, st)) ss).1.2.recs = st.recs
    rw [runPos_bind, runPos_valM, runPos_pure]
  · cases q with
    | prep1 i =>
      left
      change (runPos Kf xs (prep1O e (π := π) (G := G) (M := M) i st) ss).1.2.recs = st.recs
      unfold prep1O
      split_ifs
      · simp only [kPt]; rw [runPos_oth, runPos_pure]
      · rfl
    | prep2 i Ks =>
      left
      change (runPos Kf xs (prep2O S i Ks st) ss).1.2.recs = st.recs
      unfold prep2O
      rcases st.pend i with _ | p
      · rfl
      · simp only
        split_ifs
        · rw [runPos_bind]; simp only [fwd]; rw [runPos_oth, runPos_oth, runPos_pure]
        · rfl
    | prep3 i LJ =>
      left
      change (runPos Kf xs (prep3O S i LJ st) ss).1.2.recs = st.recs
      unfold prep3O
      rcases st.pend i with _ | p
      · rfl
      · simp only
        rcases p.Φ with _ | Φ
        · rfl
        · simp only
          rw [runPos_bind, runPos_allM1, runPos_bind, runPos_pure]
    | sign1 i m B =>
      left
      change (runPos Kf xs (sign1O e (NB := NB) i m B st) ss).1.2.recs = st.recs
      unfold sign1O
      split_ifs
      · rfl
      · split
        · rfl
        · split_ifs
          · rw [runPos_bind, runPos_secQ]; simp only [fwd]; rw [runPos_oth, runPos_pure]
          · rfl
    | sign2 i j ρs =>
      rw [show (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) (.inr (.sign2 i j ρs))).run
          st =
        sign2O S (shareF S e (xs 0) σ) (xs 0 • S.g) i j ρs st from rfl]
      unfold sign2O
      rcases st.sess i j with _ | ⟨m, B, hρ⟩ <;> rcases (st.slots i)[j]? with _ | sl
      · left; rfl
      · left; rfl
      · left; rfl
      · simp only
        split_ifs
        · right
          rw [runPos_bind, runPos_secQ]
          simp only [fwd]
          rw [runPos_oth, runPos_pure]
          refine ⟨_, rfl, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
          · simp only
            rw [show (seedStep (i, sl.tag.1, sl.tag.2.1, sl.tag.2.2, 1)
                (seedStep (i, sl.tag.1, sl.tag.2.1, sl.tag.2.2, 0) ss).2).2.1
                (i, sl.tag.1, sl.tag.2.1, sl.tag.2.2, 0) = some _ from
              Frost.Plain.PedPoP.seedStep_cache_mono _ _
                (Frost.Plain.PedPoP.seedStep_cache_self _ _)]
            rfl
          · simp only
            rw [Frost.Plain.PedPoP.seedStep_cache_self]; rfl
        · left; rfl
    | setOff Δ δ =>
      left
      change (setOff1 st Δ δ).recs = st.recs
      unfold setOff1; split_ifs <;> rfl

omit [DecidableEq M] in
/-- **Every record keeps positions for its nonce points.** -/
theorem cached_step (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    Cached (((runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st)
      ss).1.2, (runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st)
      ss).2) : RSt n π NB F G M) := by
  classical
  have hmono := runPos_cache_mono (G := G) (M := M) Kf xs
    ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss
  rcases step_recs S e Kf xs σ t st ss with h | ⟨r, h, hr⟩
  · exact cached_of h hmono hC
  · intro r' hr' c
    rw [h] at hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hC r' hr' c)
      simp [hmono _ v hv]
    · simp only [List.mem_singleton] at hr'; subst hr'; exact hr c

omit [DecidableEq M] in
theorem ptsR_step_mono (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (ss : PS n π NB F)
    (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ ptsR S e (fun i => xs i • S.g) σ
      ((runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss).1.2,
       (runPos Kf xs
           ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss).2) := by
  classical
  have hmono := runPos_cache_mono (G := G) (M := M) Kf xs
    ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss
  rcases step_recs S e Kf xs σ t st ss with h | ⟨r, h, -⟩
  · rw [ptsR_eq_of S e σ _ h hmono hC]
  · rw [ptsR_append S e σ _ r h hmono hC]; exact Finset.subset_union_left

omit [DecidableEq M] in
/-- **One step of the reduction is the hybrid's step run with positions.** -/
theorem implR_step (hinj : Function.Injective (· • S.g : F → G)) (t : (S5 n π F G M).Domain)
    (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G)
    (hT : ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T)
        (hC : Cached ((st, ss) : RSt n π NB F G M)) :
    evalKD S.g Kf ((implR S e (fun i => xs i • S.g) σ roR t).run (st, ss)) T =
      tgtStep S e Kf xs σ t st ss T := by
  classical
  rcases t with x | q
  · exact step_hash S e Kf xs σ x st ss T hT
  · cases q with
    | prep1 i => exact step_prep1 S e Kf xs σ i st ss T hT hC
    | prep2 i Ks => exact step_prep2 S e Kf xs σ i Ks st ss T hT hC
    | prep3 i LJ => exact step_prep3 S e Kf xs σ i LJ st ss T hT hC
    | sign1 i m B => exact step_sign1 S e Kf xs σ i m B st ss T hT hC
    | sign2 i j ρs => exact step_sign2 S e Kf xs σ hinj i j ρs st ss T hT hC
    | setOff Δ δ => exact step_setOff S e Kf xs σ Δ δ st ss T hT hC

omit [DecidableEq M] in
/-- **A run of the reduction is the hybrid's run with positions**, plus the response points. -/
theorem implR_run (hinj : Function.Injective (· • S.g : F → G)) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) :
    ∀ (st : St1 n π NB F G M) (ss : PS n π NB F) (T : Finset G),
      ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ T → Cached ((st, ss) : RSt n π NB F G M) →
      evalKD S.g Kf ((simulateQ (implR S e (fun i => xs i • S.g) σ roR) oa).run (st, ss)) T =
        (((runPos Kf xs
            ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
            st) ss).1.1,
          ((runPos Kf xs
              ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
            st) ss).1.2,
           (runPos Kf xs
               ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
            st) ss).2)),
          T ∪ ptsR S e (fun i => xs i • S.g) σ
            ((runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
              oa).run st) ss).1.2,
             (runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
              oa).run st) ss).2)) ∧
      Cached (((runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
          oa).run st) ss).1.2,
        (runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
          st) ss).2) : RSt n π NB F G M) ∧
      ptsR S e (fun i => xs i • S.g) σ (st, ss) ⊆ ptsR S e (fun i => xs i • S.g) σ
        ((runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
          st) ss).1.2,
         (runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run
          st) ss).2) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st ss T hT hC
    refine ⟨?_, hC, le_rfl⟩
    rw [simulateQ_pure, StateT.run_pure, evalKD_pure]
    simp only [simulateQ_pure, StateT.run_pure, runPos_pure]
    rw [Finset.union_eq_left.mpr hT]
  | query_bind t k ih =>
    intro st ss T hT hC
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [evalKD_bind, implR_step S e Kf xs σ hinj t st ss T hT hC, runPos_bind]
    unfold tgtStep
    simp only
    set r := runPos Kf xs ((game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g) t).run st) ss
      with hr
    have hC' := cached_step S e Kf xs σ t st ss hC
    have hm := ptsR_step_mono S e Kf xs σ t st ss hC
    rw [← hr] at hC' hm
    obtain ⟨e1, e2, e3⟩ := ih r.1.1 r.1.2 r.2 (T ∪ ptsR S e (fun i => xs i • S.g) σ (r.1.2, r.2))
      Finset.subset_union_right hC'
    refine ⟨?_, e2, hm.trans e3⟩
    rw [e1, Finset.union_assoc, Finset.union_eq_right.mpr e3]

end step

/-! ## The whole reduction -/

section core

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)

theorem evalKD_ovR {α : Type} (x : Oth n π NB F G M) (c' : F)
    (oa : OracleComp (RSp n π NB F G M) α) (T : Finset G) :
    evalKD S.g Kf (simulateQ (ovR x c') oa) T = evalKD S.g (Function.update Kf x c') oa T := by
  induction oa using OracleComp.inductionOn generalizing T with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with y | P
    · have e1 : (liftM ((RSp n π NB F G M).query (.inl y)) >>= k) = roD y >>= k := rfl
      rw [e1, evalKD_ro_bind]
      have e2 : ovR x c' (.inl y) = if y = x then pure c' else roD y := rfl
      rw [e2]
      split_ifs with hy
      · subst hy; rw [pure_bind, Function.update_self]; exact ih _ T
      · rw [evalKD_ro_bind, Function.update_of_ne hy]; exact ih _ T
    · have e1 : (liftM ((RSp n π NB F G M).query (.inr P)) >>= k) = dlD P >>= k := rfl
      have e2 : ovR (n := n) (π := π) (NB := NB) (M := M) x c' (.inr P) = dlD P := rfl
      rw [e1, e2, evalKD_dl_bind, evalKD_dl_bind]; exact ih _ _

/-- The solving, with the true discrete-log oracle. -/
noncomputable def solve5P (y : F) (L₁ L₂ : List (Rec1 n π NB F G M)) (log : List (DEp n π NB F))
    (pos : DEp n π NB F → ℕ) (t : ℕ) : F :=
  (evalKD S.g Kf (solve5 S e (fun i => xs i • S.g) σ y L₁ L₂ log pos t) ∅).1

/-- The points queried by the solving of position `t`. -/
noncomputable def comp5 (y : F) (L₁ L₂ : List (Rec1 n π NB F G M)) (log : List (DEp n π NB F))
    (pos : DEp n π NB F → ℕ) (t : ℕ) : Finset G :=
  (evalKD S.g Kf (solve5 S e (fun i => xs i • S.g) σ y L₁ L₂ log pos t) ∅).2

omit [DecidableEq M] in
theorem evalKD_solve5 (y : F) (L₁ L₂ : List (Rec1 n π NB F G M)) (log : List (DEp n π NB F))
    (pos : DEp n π NB F → ℕ) (t : ℕ) (T : Finset G) :
    evalKD S.g Kf (solve5 S e (fun i => xs i • S.g) σ y L₁ L₂ log pos t) T =
      (solve5P S e Kf xs σ y L₁ L₂ log pos t, T ∪ comp5 S e Kf xs σ y L₁ L₂ log pos t) := by
  classical
  unfold solve5P comp5 solve5
  rcases log[t]? with _ | ⟨i, b, K, k, c⟩
  · simp only
    rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
      dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_dl_bind]
    simp
  · simp only
    rcases findR5 L₁ i (b, K, k) with _ | a <;> rcases findR5 L₂ i (b, K, k) with _ | r
    · simp only
      rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
        dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_dl_bind]
      simp
    · simp only [evalKD_dl_bind, evalKD_pure]; simp
    · simp only [evalKD_dl_bind, evalKD_pure]; simp
    · simp only
      split_ifs <;> (try simp only [evalKD_dl_bind]) <;> simp only [evalKD_pure] <;> simp

omit [DecidableEq F] [DecidableEq M] in
theorem evalKD_mapM5 {α β : Type} [DecidableEq α] (f : α → OracleComp (RSp n π NB F G M) β)
    (fP : α → β) (cP : α → Finset G)
    (hf : ∀ a T, evalKD S.g Kf (f a) T = (fP a, T ∪ cP a)) (l : List α) :
    ∀ T, evalKD S.g Kf (l.mapM f) T = (l.map fP, T ∪ l.toFinset.biUnion cP) := by
  classical
  induction l with
  | nil => intro T; simp
  | cons a as ih =>
    intro T
    simp only [List.mapM_cons, evalKD_bind, hf, ih, evalKD_pure, List.map_cons, List.toFinset_cons,
      Finset.biUnion_insert]
    rw [Finset.union_assoc]

/-- The initial position state. -/
def ps0 (Lc : ℕ) : PS n π NB F := (∅, List.range Lc, [])

/-- **The reduction's output and queried points, analysed**: the two hybrid runs with positions
(the second with the answer at the forgery's point replaced by `c'`, continuing the positions),
then the solving. -/
noncomputable def outB5 (A : Forger5 n π F G M) (ω : A.Tape) (c' : F) :
    (Fin (Lc + 1) → F) × Finset G :=
  let oa := A.main ω (csB e σ) (xs 0 • S.g) (shareG S e (xs 0 • S.g) σ)
  let r₁ := runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
    oa).run St1.init) (ps0 Lc)
  let x : Oth n π NB F G M := oF (qTwo r₁.1.1.2.1 (xs 0 • S.g + r₁.1.2.off.1 • S.g) r₁.1.1.1)
  let r₂ := runPos (Function.update Kf x c') xs ((simulateQ (game1 S e (NB := NB)
    (shareF S e (xs 0) σ) (xs 0 • S.g)) oa).run St1.init) r₁.2
  let y := (r₁.1.1.2.2 - r₂.1.1.2.2) / (Kf x - c') - r₁.1.2.off.1
  (assemble5 y fun t => ((List.range Lc).map fun t => solve5P S e Kf xs σ y r₁.1.2.recs
      r₂.1.2.recs r₂.2.2.2 (fun p => (r₂.2.1 p).getD 0) t).getD t 0,
    ∅ ∪ ptsR S e (fun i => xs i • S.g) σ (r₁.1.2, r₁.2) ∪
      ptsR S e (fun i => xs i • S.g) σ (r₂.1.2, r₂.2) ∪ (List.range Lc).toFinset.biUnion fun t =>
        comp5 S e Kf xs σ y r₁.1.2.recs r₂.1.2.recs r₂.2.2.2 (fun p => (r₂.2.1 p).getD 0) t)

/-- **The reduction's computation, evaluated, is the analysis object.** -/
theorem core5_eval (hinj : Function.Injective (· • S.g : F → G)) (A : Forger5 n π F G M)
    (ω : A.Tape) (c' : F) :
    evalKD S.g Kf (core5 S e (NB := NB) (fun i => xs i • S.g) σ A ω c') ∅ =
      outB5 S e Kf xs σ A ω c' := by
  unfold core5 outB5
  rw [evalKD_bind]
  obtain ⟨e1, -, -⟩ := implR_run S e Kf xs σ hinj (A.main ω (csB e σ) (xs 0 • S.g)
    (shareG S e (xs 0 • S.g) σ)) St1.init (ps0 Lc) ∅ (by simp [ptsR, St1.init])
    (by intro r hr; simp [St1.init] at hr)
  rw [show ((∅, List.range Lc, []) : PS n π NB F) = ps0 Lc from rfl, e1]
  simp only
  rw [roR, evalKD_ro_bind, evalKD_bind, evalKD_ovR]
  set r₁ := runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
    (A.main ω (csB e σ) (xs 0 • S.g) (shareG S e (xs 0 • S.g) σ))).run St1.init) (ps0 Lc) with hr₁
  obtain ⟨e2, -, -⟩ := implR_run S e (Function.update Kf (oF (qTwo r₁.1.1.2.1
    ((fun i => xs i • S.g) 0 + r₁.1.2.off.1 • S.g) r₁.1.1.1)) c') xs σ hinj
    (A.main ω (csB e σ) (xs 0 • S.g) (shareG S e (xs 0 • S.g) σ)) St1.init r₁.2
    (∅ ∪ ptsR S e (fun i => xs i • S.g) σ (r₁.1.2, r₁.2)) (by simp [ptsR, St1.init])
    (by intro r hr; simp [St1.init] at hr)
  rw [e2]
  simp only
  rw [evalKD_bind, evalKD_mapM5 S Kf _ _ (fun t => comp5 S e Kf xs σ _ _ _ _ _ t)
    (fun t T => evalKD_solve5 S e Kf xs σ _ _ _ _ _ t T), evalKD_pure]

end core

/-! ## Lazy sampling -/

section lazy

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

/-- **The lazy reduction with the true discrete-log oracle** is distributed as the analysis
object, with the points other than the honest nonces drawn eagerly. -/
theorem red5_sim (hinj : Function.Injective (· • S.g : F → G)) (A : Forger5 n π F G M)
    (xs : Fin (Lc + 1) → F) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      (red5 S e (NB := NB) A (fun i => xs i • S.g))).run ∅ =ᵈ
      (do
        let ω ← A.gen
        let σ ← ($ᵗ (Fin d → F) : ProbComp _)
        let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
        let c' ← ($ᵗ F : ProbComp F)
        pure (outB5 S e Kf xs σ A ω c')) := by
  unfold red5
  simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left, coinsI_sim,
    bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ => ?_
  have key : ∀ c' : F, (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      ((simulateQ (lazyID (D := Oth n π NB F G M) (G := G)) (core5 S e (NB := NB)
        (fun i => xs i • S.g) σ A ω c')).run' ∅)).run ∅ =ᵈ
      ((fun Kf => outB5 S e Kf xs σ A ω c') <$> ($ᵗ (Oth n π NB F G M → F) : ProbComp _)) := by
    intro c'
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
    have := lazy_evalKD (D := Oth n π NB F G M) S.g (core5 S e (NB := NB) (fun i => xs i • S.g)
      σ A ω c') ∅ ∅
    have hm : ∀ H : Oth n π NB F G M → F,
        merge (∅ : (Oth n π NB F G M →ₒ F).QueryCache) H = H := fun H => by funext y; simp [merge]
    simp only [hm, core5_eval S e _ xs σ hinj] at this
    exact this
  refine (EvalDistEq.bind_right _ fun c' => key c').trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

end lazy

end Frost.Fig5
