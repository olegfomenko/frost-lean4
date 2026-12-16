import Frost.Fig5.Hybrid

/-!
  # FROST-Interactive, exact Fig. 5: the hybrid as an oracle computation

  `game1` runs the hybrid against the random oracle `H1` (honest hash queries made, programmed
  batch values answered without a query). `oa1_out`: against a fixed function it is the pure run
  `gameP1`.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}

section orc

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- A query to the hybrid's oracle. -/
def q1 (x : D1 n π NB F G M) : OracleComp (H1 n π NB F G M) F :=
  liftM (OracleSpec.query (spec := H1 n π NB F G M) x)

/-- The hybrid's answer at a point of the game's domain, as a computation. -/
def valM (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    OracleComp (H1 n π NB F G M) F :=
  match x with
  | .inr (.inr (.inl Kb)) =>
    match progOf prog Kb with
    | some v => pure v
    | none => q1 (fwd x)
  | _ => q1 (fwd x)

/-- The batch secrets, queried tuple by tuple. -/
def secM (i : Fin n) (b : Fin NB) (Ks : Fin n → F) : OracleComp (H1 n π NB F G M) (List (Sec F)) :=
  (List.finRange π).mapM fun k => do
    let d ← q1 (dePt i b Ks k 0)
    let e ← q1 (dePt i b Ks k 1)
    let a ← q1 (oPt i b Ks k 0)
    let b' ← q1 (oPt i b Ks k 1)
    let ka ← q1 (oPt i b Ks k 2)
    let kb ← q1 (oPt i b Ks k 3)
    pure ((d, e, a, b'), (ka, kb))

/-- The secrets `(d, e, a, b)` of a slot, queried. -/
def secQ (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) :
    OracleComp (H1 n π NB F G M) (F × F × F × F) := do
  let d ← q1 (dePt i t.1 t.2.1 t.2.2 0)
  let e ← q1 (dePt i t.1 t.2.1 t.2.2 1)
  let a ← q1 (oPt i t.1 t.2.1 t.2.2 0)
  let b ← q1 (oPt i t.1 t.2.1 t.2.2 1)
  pure (d, e, a, b)

/-- A list of secrets as a function (`0` beyond its length). -/
def secFn (l : List (Sec F)) : Fin π → Sec F := fun k => l.getD k ((0, 0, 0, 0), (0, 0))

/-- Preprocessing round 1. -/
def prep1O (i : Fin n) (st : St1 n π NB F G M) :
    OracleComp (H1 n π NB F G M) (Option F × St1 n π NB F G M) :=
  if h : i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i < NB then do
    let Kh ← q1 (kPt i ⟨st.nxt i, h.2.2⟩)
    pure (some Kh, { st with
      nxt := Function.update st.nxt i (st.nxt i + 1)
      pend := Function.update st.pend i
        (some ⟨⟨st.nxt i, h.2.2⟩, Kh, none, fun _ => 0⟩) })
  else pure (none, st)

/-- Preprocessing round 2. -/
def prep2O (i : Fin n) (Ks : Fin n → F) (st : St1 n π NB F G M) :
    OracleComp (H1 n π NB F G M)
      (Option ((Fin π → PT G) × (Fin π → F × F)) × St1 n π NB F G M) :=
  match st.pend i with
  | some p =>
    if p.Φ = none then do
      let l ← secM i p.b (Function.update Ks i p.Kh)
      let Φ ← q1 (fwd (qPhi (Function.update Ks i p.Kh)))
      let c ← q1 (fwd (qFour i Φ))
      pure (some (fun k => pub5 S (secFn l k).1,
          fun k => ((secFn l k).2.1 + (secFn l k).1.2.2.1 * c,
            (secFn l k).2.2 + (secFn l k).1.2.2.2 * c)),
        { st with
          pend := Function.update st.pend i (some { p with
            Φ := some Φ
            Ks := Function.update Ks i p.Kh })
          prog := st.prog ++ [(batch5 S (secFn l), p.Kh)] })
    else pure (none, st)
  | none => pure (none, st)

/-- Preprocessing verification. -/
def prep3O (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (st : St1 n π NB F G M) :
    OracleComp (H1 n π NB F G M) (Bool × St1 n π NB F G M) :=
  match st.pend i with
  | some p =>
    match p.Φ with
    | some Φ => do
      let ok ← (othersI i).allM fun l => do
        let c ← q1 (fwd (qFour l Φ))
        let Kl ← valM st.prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))
      let sl ← secM i p.b p.Ks
      pure (ok, { st with
        pend := Function.update st.pend i none
        slots := if ok then Function.update st.slots i (st.slots i ++ List.ofFn fun k =>
          ⟨row5 S i (secFn sl) LJ k, (p.b, p.Ks, k)⟩) else st.slots })
    | none => pure (false, st)
  | none => pure (false, st)

/-- Signing round 1. -/
def sign1O (i : Fin n) (m : M) (B : CL n G) (st : St1 n π NB F G M) :
    OracleComp (H1 n π NB F G M) (Option F × St1 n π NB F G M) :=
  if i ∈ corrSet e then pure (none, st) else
  match (st.slots i)[st.next i]? with
  | none => pure (none, st)
  | some sl =>
    if RowOk1 i sl B then do
      let sc ← secQ i sl.tag
      let hρ ← q1 (fwd (qRho m B))
      pure (some (sc.2.2.1 + sc.2.2.2 * hρ), { st with
        next := Function.update st.next i (st.next i + 1)
        sess := Function.update st.sess i (Function.update (st.sess i) (st.next i)
          (some (m, B, hρ))) })
    else pure (none, st)

/-- Signing round 2. -/
noncomputable def sign2O (sh : Fin n → F) (Y : G) (i : Fin n) (j : ℕ) (ρs : Fin n → F)
    (st : St1 n π NB F G M) : OracleComp (H1 n π NB F G M) (Option F × St1 n π NB F G M) :=
  match st.sess i j, (st.slots i)[j]? with
  | some (m, B, hρ), some sl =>
    if Vrf5 S i sl.row B hρ ρs then do
      let sc ← secQ i sl.tag
      let c ← q1 (fwd (qTwo (gR5 B (Function.update ρs i (sc.2.2.1 + sc.2.2.2 * hρ)))
        (Y + st.off.1 • S.g) m))
      pure (some (sc.1 + sc.2.1 * (sc.2.2.1 + sc.2.2.2 * hρ) +
          lam5 S B i * (sh i + st.off.2 i) * c),
        { close1 st i j with
          recs := st.recs ++ [⟨i, j, m, B, hρ, sc.2.2.1 + sc.2.2.2 * hρ, c,
            sc.1 + sc.2.1 * (sc.2.2.1 + sc.2.2.2 * hρ) + lam5 S B i * (sh i + st.off.2 i) * c,
            st.off.2 i, gR5 B (Function.update ρs i (sc.2.2.1 + sc.2.2.2 * hρ)),
            sl.row, sl.tag⟩]
          fix := true })
    else pure (none, close1 st i j)
  | _, _ => pure (none, st)

/-- **The hybrid's handler.** -/
noncomputable def game1 (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St1 n π NB F G M) (OracleComp (H1 n π NB F G M)))
  | .inl x => fun st => do let v ← valM st.prog x; pure (v, st)
  | .inr (.prep1 i) => prep1O e (π := π) (G := G) (M := M) i
  | .inr (.prep2 i Ks) => prep2O S i Ks
  | .inr (.prep3 i LJ) => prep3O S i LJ
  | .inr (.sign1 i m B) => sign1O e i m B
  | .inr (.sign2 i j ρs) => sign2O S sh Y i j ρs
  | .inr (.setOff Δ δ) => fun st => pure ((), setOff1 st Δ δ)

/-- **A hybrid run.** -/
noncomputable def oa1 (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    OracleComp (H1 n π NB F G M) (Res1 n π NB F G M) := do
  let z ← (simulateQ (game1 S e (NB := NB) sh Y) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run St1.init
  let c ← q1 (fwd (qTwo z.1.2.1 (Y + z.2.off.1 • S.g) z.1.1))
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, c, Y + z.2.off.1 • S.g⟩

/-! ## Against a fixed function -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The query `q1 x`, run against the function `H`, returns `H x`. -/
theorem runH_q1 (H : D1 n π NB F G M → F) (x : D1 n π NB F G M) (L : List (D1 n π NB F G M)) :
    (runH H (q1 (F := F) x) L).1 = H x := by
  rw [show q1 (F := F) x = (liftM (OracleSpec.query (spec := H1 n π NB F G M) x) >>= pure) from
    (bind_pure _).symm, runH_query_bind, runH_pure]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runH_valM (H : D1 n π NB F G M → F) (prog : List ((Fin π → KT G) × F))
    (x : D5 n π F G M) (L : List (D1 n π NB F G M)) :
    (runH H (valM prog x) L).1 = val H prog x := by
  rcases x with x | x | x | x | x
  · unfold valM val; rw [runH_q1]
  · unfold valM val; rw [runH_q1]
  · unfold valM val
    simp only
    cases hv : progOf prog x with
    | some v => rw [runH_pure]; rfl
    | none => rw [runH_q1]; rfl
  · unfold valM val; rw [runH_q1]
  · unfold valM val; rw [runH_q1]

omit [AddCommGroup G] [Module F G] in
/-- The batch secrets queried by `secM i b Ks`, run against `H` and read as a function by `secFn`,
are `secOf H i b Ks`. -/
theorem runH_secM (H : D1 n π NB F G M → F) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (L : List (D1 n π NB F G M)) : secFn (runH H (secM (π := π) (G := G) (M := M) i b Ks) L).1 =
      secOf H i b Ks := by
  have : ∀ (xs : List (Fin π)) L, (runH H (xs.mapM fun k => do
      let d ← q1 (G := G) (M := M) (dePt i b Ks k 0)
      let e ← q1 (dePt i b Ks k 1)
      let a ← q1 (oPt i b Ks k 0)
      let b' ← q1 (oPt i b Ks k 1)
      let ka ← q1 (oPt i b Ks k 2)
      let kb ← q1 (oPt i b Ks k 3)
      pure ((d, e, a, b'), (ka, kb))) L).1 = xs.map (secOf H i b Ks) := by
    intro xs
    induction xs with
    | nil => intro L; rfl
    | cons x xs ih =>
      intro L
      rw [List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      rw [runH_bind, runH_q1, runH_bind, runH_q1, runH_bind, runH_q1, runH_bind, runH_q1,
        runH_bind, runH_q1, runH_bind, runH_q1, runH_bind, ih, runH_pure, List.map_cons]
      rfl
  unfold secM
  rw [this]
  funext k
  unfold secFn
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp),
    List.getElem_finRange]
  simp

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The slot secrets queried by `secQ i t`, run against `H`, are `secT H i t`. -/
theorem runH_secQ (H : D1 n π NB F G M → F) (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π)
    (L : List (D1 n π NB F G M)) : (runH H (secQ (π := π) (G := G) (M := M) i t) L).1 =
        secT H i t := by
  unfold secQ
  rw [runH_bind, runH_q1, runH_bind, runH_q1, runH_bind, runH_q1, runH_bind, runH_q1, runH_pure]
  rfl

/-- The batch checks of round 3 over the participants `xs`, run against `H`, return
`xs.all (batchOk5 S (val H prog) Φ Ks LJ)`: the checks of the pure hybrid `prep3P1`. -/
theorem runH_allM1 (H : D1 n π NB F G M → F) (prog : List ((Fin π → KT G) × F)) (Φ : F)
    (Ks : Fin n → F) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs : List (Fin n))
    (L : List (D1 n π NB F G M)) :
    (runH H (xs.allM fun l => do
        let c ← q1 (fwd (qFour l Φ))
        let Kl ← valM prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) L).1 =
      xs.all (batchOk5 S (val H prog) Φ Ks LJ) := by
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM_cons, List.all_cons]
    simp only [bind_assoc, pure_bind]
    rw [runH_bind, runH_q1, runH_bind]
    rw [runH_valM]
    unfold batchOk5
    have hv : val H prog (qFour x Φ) = H (fwd (qFour x Φ)) := rfl
    rw [hv]
    by_cases h1 : (∀ k, NZT ((LJ x).1 k)) ∧
        val H prog (qThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) (H (fwd (qFour x Φ)))) =
          Ks x
    · have hd := decide_eq_true h1
      rw [ite_eq_left hd, hd, Bool.true_and]; exact ih _
    · have hd := decide_eq_false h1
      rw [ite_eq_right (by rw [hd]; simp), hd, Bool.false_and, runH_pure]

/-- **One step of the hybrid against a fixed function.** A step of the handler `game1` from `st`,
run against `H`, returns the answer and state of the pure handler `implP1` with the real responses
`resp1 S H sh`. -/
theorem runH_game1Step (H : D1 n π NB F G M → F) (sh : Fin n → F) (Y : G)
    (t : (S5 n π F G M).Domain) (st : St1 n π NB F G M) (L : List (D1 n π NB F G M)) :
    (runH H ((game1 S e sh Y t).run st) L).1 =
      ((implP1 S e H (resp1 S H sh) Y t).run st : Id _) := by
  rcases t with x | q
  · change (runH H (valM st.prog x >>= fun v => pure (v, st)) L).1 = _
    rw [runH_bind, runH_pure]
    change (( runH H (valM st.prog x) L).1, st) = (val H st.prog x, st)
    rw [runH_valM]
  · cases q with
    | prep1 i =>
      change (runH H (prep1O e (π := π) (G := G) (M := M) i st) L).1 = prep1P1 e H i st
      unfold prep1O prep1P1
      split_ifs
      · rw [runH_bind, runH_q1, runH_pure]
      · rw [runH_pure]
    | prep2 i Ks =>
      change (runH H (prep2O S i Ks st) L).1 = prep2P1 S H i Ks st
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
    | prep3 i LJ =>
      change (runH H (prep3O S i LJ st) L).1 = prep3P1 S H i LJ st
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
    | sign1 i m B =>
      change (runH H (sign1O e (NB := NB) i m B st) L).1 = sign1P1 e H i m B st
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
    | sign2 i j ρs =>
      change (runH H (sign2O S sh Y i j ρs st) L).1 = sign2P1 S H (resp1 S H sh) Y i j ρs st
      unfold sign2O sign2P1
      rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩ <;> rcases hsl : (st.slots i)[j]? with _ | sl
      · simp only [runH_pure]
      · simp only [runH_pure]
      · simp only [runH_pure]
      · simp only
        split_ifs
        · rw [runH_bind, runH_secQ, runH_bind, runH_q1, runH_pure]; rfl
        · rw [runH_pure]
    | setOff Δ δ => rfl

/-- **The hybrid run against `H` is the pure run.** -/
theorem oa1_out (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (H : D1 n π NB F G M → F) :
    outH H (oa1 S e (NB := NB) A ω sh Y) = resP1 S H Y (gameP1 S e A ω H (resp1 S H sh)
      (corrupt e sh) Y (fun i => sh i • S.g)) := by
  unfold outH oa1 resP1 gameP1
  rw [runH_bind, runH_sim_fst H _ _ (runH_game1Step S e H sh Y), runH_bind, runH_q1, runH_pure]

end orc

end Frost.Fig5
