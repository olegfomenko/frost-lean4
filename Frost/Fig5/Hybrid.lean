import Frost.Fig5.Game

/-!
  # FROST-Interactive, exact Fig. 5: the programmed hybrid `G1`

  The analysis game for the local fork. It answers like the real game (`Frost.Fig5.Game`) except
  how the honest batches are made:
  * `prep1 i` answers `Kᵢ = H(Hk(i, b))` (`b` the batch number, below `NB`) without fixing
    the batch;
  * `prep2 i Ks` takes the batch secrets from the oracle at `Hs(i, b, Ks', k, ·)` with
    `Ks' = Ks[i ↦ Kᵢ]`, so a batch is fresh whenever its round-1 values differ, and **programs**
    `H₃(batch) := Kᵢ`;
  * every hash of the game's domain, the forger's and the honest participants', is answered by
    `val`: the programmed value of a batch if any (first programming wins), else the oracle.

  The oracle's domain `D1 = Oth ⊕ DEp` puts the honest nonces `d, e` (`DEp`) apart from everything
  else, for the reduction. `pure` semantics against a fixed function: `implP1`; as an oracle
  computation: `oa1`, related by `oa1_out`.

  Checked claims: none (definitions only); `runH_game1Step` and `oa1_out` are in `Oracle.lean`.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}

/-- The other analysis points: `Hk(i, b)` and the secrets `a, b, k_a, k_b`. -/
abbrev Aux (n π NB : ℕ) (F : Type) :=
  (Fin n × Fin NB) ⊕ (Fin n × Fin NB × (Fin n → F) × Fin π × Fin 4)

/-- Every point but the honest nonces. -/
abbrev Oth (n π NB : ℕ) (F G M : Type) := D5 n π F G M ⊕ Aux n π NB F

/-- The honest nonce points `Hs(i, b, Ks', k, d | e)`. -/
abbrev DEp (n π NB : ℕ) (F : Type) := Fin n × Fin NB × (Fin n → F) × Fin π × Fin 2

/-- The hybrid's oracle domain. -/
abbrev D1 (n π NB : ℕ) (F G M : Type) := Oth n π NB F G M ⊕ DEp n π NB F

instance instDecEqAux [DecidableEq F] : DecidableEq (Aux n π NB F) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
      (@instDecidableEqProd _ _ instDecEqKs inferInstance)))

instance instDecEqDEp [DecidableEq F] : DecidableEq (DEp n π NB F) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ instDecEqKs inferInstance))

instance instDecEqD1 [DecidableEq F] [DecidableEq G] [DecidableEq M] :
    DecidableEq (D1 n π NB F G M) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ instDecEqD5 instDecEqAux) instDecEqDEp

/-- The hybrid's random oracle. -/
abbrev H1 (n π NB : ℕ) (F G M : Type) := D1 n π NB F G M →ₒ F

/-- A point of the game's domain. -/
def fwd (x : D5 n π F G M) : D1 n π NB F G M := .inl (.inl x)
/-- `Hk(i, b)`. -/
def kPt (i : Fin n) (b : Fin NB) : D1 n π NB F G M := .inl (.inr (.inl (i, b)))
/-- `Hs(i, b, Ks', k, c)` for `c` among `a, b, k_a, k_b`. -/
def oPt (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) (c : Fin 4) : D1 n π NB F G M :=
  .inl (.inr (.inr (i, b, Ks, k, c)))
/-- `Hs(i, b, Ks', k, c)` for `c` among `d, e`. -/
def dePt (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) (c : Fin 2) :
    D1 n π NB F G M :=
  .inr (i, b, Ks, k, c)

/-- A batch in progress (its secrets are read from the oracle once `Ks'` is known). -/
structure Pend1 (n π NB : ℕ) (F : Type) where
  b : Fin NB
  Kh : F
  Φ : Option F
  Ks : Fin n → F

/-- A usable tuple: its row and its origin `(b, Ks', k)` (the secrets are `Hs(i, b, Ks', k, ·)`). -/
structure Slot1 (n π NB : ℕ) (F G : Type) where
  row : Fin n → PT G
  tag : Fin NB × (Fin n → F) × Fin π

/-- A completed session. -/
structure Rec1 (n π NB : ℕ) (F G M : Type) where
  i : Fin n
  j : ℕ
  m : M
  B : CL n G
  hρ : F
  ρ : F
  c : F
  z : F
  δ : F
  R : G
  row : Fin n → PT G
  tag : Fin NB × (Fin n → F) × Fin π

/-- The hybrid's honest state. -/
structure St1 (n π NB : ℕ) (F G M : Type) where
  nxt : Fin n → ℕ
  pend : Fin n → Option (Pend1 n π NB F)
  slots : Fin n → List (Slot1 n π NB F G)
  next : Fin n → ℕ
  sess : Fin n → ℕ → Option (M × CL n G × F)
  recs : List (Rec1 n π NB F G M)
  off : F × (Fin n → F)
  fix : Bool
  /-- Programmed batches. -/
  prog : List ((Fin π → KT G) × F)

/-- The initial state. -/
def St1.init : St1 n π NB F G M :=
  ⟨fun _ => 0, fun _ => none, fun _ => [], fun _ => 0, fun _ _ => none, [], (0, fun _ => 0), false,
    []⟩

/-- The key-offset request. -/
def setOff1 (st : St1 n π NB F G M) (Δ : F) (δ : Fin n → F) : St1 n π NB F G M :=
  if st.fix then st else { st with off := (Δ, δ), fix := true }

/-- Close session `(i, j)`. -/
def close1 (st : St1 n π NB F G M) (i : Fin n) (j : ℕ) : St1 n π NB F G M :=
  { st with sess := Function.update st.sess i (Function.update (st.sess i) j none) }

/-- The result of a hybrid run. -/
structure Res1 (n π NB : ℕ) (F G M : Type) where
  m : M
  R : G
  z : F
  st : St1 n π NB F G M
  c : F
  Y : G

section pure

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The programmed value of a batch. -/
def progOf (prog : List ((Fin π → KT G) × F)) (Kb : Fin π → KT G) : Option F :=
  (prog.find? fun p => @decide (p.1 = Kb) (instDecEqKB p.1 Kb)).map Prod.snd

/-- The hybrid's answer at a point of the game's domain. -/
def val (H : D1 n π NB F G M → F) (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) : F :=
  match x with
  | .inr (.inr (.inl Kb)) => (progOf prog Kb).getD (H (fwd x))
  | _ => H (fwd x)

/-- The batch secrets read from the oracle. -/
def secOf (H : D1 n π NB F G M → F) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) : Fin π → Sec F :=
  fun k => ((H (dePt i b Ks k 0), H (dePt i b Ks k 1), H (oPt i b Ks k 0), H (oPt i b Ks k 1)),
    (H (oPt i b Ks k 2), H (oPt i b Ks k 3)))

/-- The secrets `(d, e, a, b)` of a slot of `i` with tag `t`. -/
def secT (H : D1 n π NB F G M → F) (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) :
    F × F × F × F :=
  (secOf H i t.1 t.2.1 t.2.2).1

/-- Preprocessing round 1. -/
def prep1P1 (H : D1 n π NB F G M → F) (i : Fin n) (st : St1 n π NB F G M) :
    Option F × St1 n π NB F G M :=
  if h : i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i < NB then
    (some (H (kPt i ⟨st.nxt i, h.2.2⟩)), { st with
      nxt := Function.update st.nxt i (st.nxt i + 1)
      pend := Function.update st.pend i
        (some ⟨⟨st.nxt i, h.2.2⟩, H (kPt i ⟨st.nxt i, h.2.2⟩), none, fun _ => 0⟩) })
  else (none, st)

/-- Preprocessing round 2. -/
def prep2P1 (H : D1 n π NB F G M → F) (i : Fin n) (Ks : Fin n → F) (st : St1 n π NB F G M) :
    Option ((Fin π → PT G) × (Fin π → F × F)) × St1 n π NB F G M :=
  match st.pend i with
  | some p =>
    if p.Φ = none then
      (some (fun k => pub5 S (secOf H i p.b (Function.update Ks i p.Kh) k).1,
          fun k => ((secOf H i p.b (Function.update Ks i p.Kh) k).2.1 +
              (secOf H i p.b (Function.update Ks i p.Kh) k).1.2.2.1 *
                H (fwd (qFour i (H (fwd (qPhi (Function.update Ks i p.Kh)))))),
            (secOf H i p.b (Function.update Ks i p.Kh) k).2.2 +
              (secOf H i p.b (Function.update Ks i p.Kh) k).1.2.2.2 *
                H (fwd (qFour i (H (fwd (qPhi (Function.update Ks i p.Kh)))))))),
        { st with
          pend := Function.update st.pend i (some { p with
            Φ := some (H (fwd (qPhi (Function.update Ks i p.Kh))))
            Ks := Function.update Ks i p.Kh })
          prog := st.prog ++ [(batch5 S (secOf H i p.b (Function.update Ks i p.Kh)), p.Kh)] })
    else (none, st)
  | none => (none, st)

/-- Preprocessing verification. -/
def prep3P1 (H : D1 n π NB F G M → F) (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (st : St1 n π NB F G M) : Bool × St1 n π NB F G M :=
  match st.pend i with
  | some p =>
    match p.Φ with
    | some Φ =>
      ((othersI i).all (batchOk5 S (val H st.prog) Φ p.Ks LJ), { st with
        pend := Function.update st.pend i none
        slots := if (othersI i).all (batchOk5 S (val H st.prog) Φ p.Ks LJ) then
          Function.update st.slots i (st.slots i ++ List.ofFn fun k =>
            ⟨row5 S i (secOf H i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩) else st.slots })
    | none => (false, st)
  | none => (false, st)

/-- `RowOk` for a hybrid slot. -/
def RowOk1 (i : Fin n) (sl : Slot1 n π NB F G) (B : CL n G) : Prop :=
  RowOk i (⟨(0, 0, 0, 0), sl.row⟩ : Slot5 n F G) B

instance (i : Fin n) (sl : Slot1 n π NB F G) (B : CL n G) : Decidable (RowOk1 i sl B) :=
  inferInstanceAs (Decidable (RowOk _ _ _))

/-- Signing round 1. -/
def sign1P1 (H : D1 n π NB F G M → F) (i : Fin n) (m : M) (B : CL n G) (st : St1 n π NB F G M) :
    Option F × St1 n π NB F G M :=
  if i ∈ corrSet e then (none, st) else
  match (st.slots i)[st.next i]? with
  | none => (none, st)
  | some sl =>
    if RowOk1 i sl B then
      (some ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * H (fwd (qRho m B))), { st with
        next := Function.update st.next i (st.next i + 1)
        sess := Function.update st.sess i (Function.update (st.sess i) (st.next i)
          (some (m, B, H (fwd (qRho m B))))) })
    else (none, st)

/-- Signing round 2, responses `resp i tag B ρ c δ`. -/
noncomputable def sign2P1 (H : D1 n π NB F G M → F)
    (resp : Fin n → Fin NB × (Fin n → F) × Fin π → CL n G → F → F → F → F) (Y : G) (i : Fin n)
        (j : ℕ)
    (ρs : Fin n → F) (st : St1 n π NB F G M) : Option F × St1 n π NB F G M :=
  match st.sess i j, (st.slots i)[j]? with
  | some (m, B, hρ), some sl =>
    if Vrf5 S i sl.row B hρ ρs then
      (some (resp i sl.tag B ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)
          (H
              (fwd
              (qTwo
              (gR5 B
              (Function.update ρs i ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)))
            (Y + st.off.1 • S.g) m))) (st.off.2 i)),
        { close1 st i j with
          recs := st.recs ++
              [⟨i, j, m, B, hρ, (secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ,
            H
                (fwd
                (qTwo
                (gR5 B
                (Function.update ρs i ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)))
              (Y + st.off.1 • S.g) m)),
            resp i sl.tag B ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)
              (H
                  (fwd
                  (qTwo
                  (gR5 B
                  (Function.update ρs i ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)))
                (Y + st.off.1 • S.g) m))) (st.off.2 i),
            st.off.2 i,
                gR5 B
                (Function.update ρs i ((secT H i sl.tag).2.2.1 + (secT H i sl.tag).2.2.2 * hρ)),
            sl.row, sl.tag⟩]
          fix := true })
    else (none, close1 st i j)
  | _, _ => (none, st)

/-- **The hybrid's handler against a fixed function.** -/
noncomputable def implP1 (H : D1 n π NB F G M → F)
    (resp : Fin n → Fin NB × (Fin n → F) × Fin π → CL n G → F → F → F → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St1 n π NB F G M) Id)
  | .inl x => fun st => pure (val H st.prog x, st)
  | .inr (.prep1 i) => fun st => pure (prep1P1 e (π := π) (G := G) (M := M) H i st)
  | .inr (.prep2 i Ks) => fun st => pure (prep2P1 S H i Ks st)
  | .inr (.prep3 i LJ) => fun st => pure (prep3P1 S H i LJ st)
  | .inr (.sign1 i m B) => fun st => pure (sign1P1 e H i m B st)
  | .inr (.sign2 i j ρs) => fun st => pure (sign2P1 S H resp Y i j ρs st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOff1 st Δ δ)

/-- The real responses. -/
noncomputable def resp1 (H : D1 n π NB F G M → F) (sh : Fin n → F) (i : Fin n)
    (t : Fin NB × (Fin n → F) × Fin π) (B : CL n G) (ρ c δ : F) : F :=
  (secT H i t).1 + (secT H i t).2.1 * ρ + lam5 S B i * (sh i + δ) * c

/-- A pure run of the hybrid. -/
noncomputable def gameP1 (A : Forger5 n π F G M) (ω : A.Tape) (H : D1 n π NB F G M → F)
    (resp : Fin n → Fin NB × (Fin n → F) × Fin π → CL n G → F → F → F → F) (cs : Fin n → F) (Y : G)
    (Ys : Fin n → G) : (M × G × F) × St1 n π NB F G M :=
  ((simulateQ (implP1 S e H resp Y) (A.main ω cs Y Ys)).run St1.init : Id _)

/-- The result of a pure run. -/
def resP1 (H : D1 n π NB F G M → F) (Y : G) (z : (M × G × F) × St1 n π NB F G M) :
    Res1 n π NB F G M :=
  ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, H (fwd (qTwo z.1.2.1 (Y + z.2.off.1 • S.g) z.1.1)),
    Y + z.2.off.1 • S.g⟩

end pure

end Frost.Fig5
