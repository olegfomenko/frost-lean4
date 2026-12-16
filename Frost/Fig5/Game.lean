import Frost.Inter.Theorem

/-!
  # FROST-Interactive, exact Fig. 5, any threshold: the unforgeability game

  KG20's FROST-Interactive (App. A.2, Figs. 4–5) as read in `Frost.ROM.Interactive`, for `n`
  participants, threshold `t = d + 1`, the `d` corrupted participants `e`, a trusted dealer.

  **Model.**
  * The forger is the aggregator and the network (it may show different honest participants
    different messages). It gets the corrupted shares and every verification share.
  * One random oracle on the tagged domain `D5`: `H_ρ(m, B)` with `B` listing the `(D, E)` of the
    signing set, `H₂(R, Y, m)`, `H₃` on a batch, `H₃` on the round-1 values, `H₄(i, Φ)`.
  * Preprocessing (Fig. 4), per honest participant `i`, one batch at a time: `prep1 i` samples `π`
    tuples `(d, e, a, b)` and proof nonces `(k_a, k_b)` and answers `Kᵢ = H₃(batch)`; `prep2 i Ks`
    answers the public tuples and `J = (k_a + a cᵢ, k_b + b cᵢ)` with `Φ = H₃(Ks[i ↦ Kᵢ])`,
    `cᵢ = H₄(i, Φ)`; `prep3 i LJ` checks every other participant's batch (non-zero tuples, the
    recomputed batch hashing to its round-1 value) and on success appends `π` slots, each the
    honest secrets and the **row** of every participant's public tuple.
  * Signing (Fig. 5): `sign1 i m B` uses `i`'s **next** slot; `i` checks that `B` lists its own
    `(D, E)` and, for every listed participant, the `(D, E)` of the slot's row, then answers
    `ρᵢ = a + b · H_ρ(m, B)` and opens session `(i, j)` (`j` the slot); a failed check changes
    nothing. `sign2 i j ρs` checks every other listed participant's `ρₗ • g = Aₗ + H_ρ(m, B) • Bₗ`
    with `(Aₗ, Bₗ)` from the row, computes `R = ∑ (Dₗ + ρₗ Eₗ)`, `c = H₂(R, Y, m)` and answers
    `z = d + e ρᵢ + λᵢ,S sᵢ c`; the session closes either way.
  * **Win (strong):** a valid forgery `(m, R, z)` such that no honest participant completed a
    session on `m` with group commitment `R`.
  * `setOff Δ δ` is the key-offset interface of `Frost.Plain.Game` (key `Y + Δ • g`, shares
    `sᵢ + δ i`): only the first request counts, and only before the first completed `sign2`; a
    forger that never uses it plays the game above.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}

/-! ## The hash domain -/

/-- The tagged hash domain: `H_ρ`, `H₂`, `H₃` on a batch, `H₃` on round-1 values, `H₄`. -/
abbrev D5 (n π : ℕ) (F G M : Type) :=
  (M × CL n G) ⊕ ((G × G × M) ⊕ ((Fin π → KT G) ⊕ ((Fin n → F) ⊕ (Fin n × F))))

/-- Decidable equality of commitment lists, used by `instDecEqD5`. -/
def instDecEqCL [DecidableEq G] : DecidableEq (CL n G) := fun a b =>
  decidable_of_iff (∀ i, a i = b i) funext_iff.symm

instance instDecEqD5 [DecidableEq F] [DecidableEq G] [DecidableEq M] :
    DecidableEq (D5 n π F G M) :=
  @instDecidableEqSum _ _ (@instDecidableEqProd _ _ inferInstance instDecEqCL)
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ instDecEqKB (@instDecidableEqSum _ _ instDecEqKs inferInstance)))

/-- The random oracle. -/
abbrev H5 (n π : ℕ) (F G M : Type) := D5 n π F G M →ₒ F

/-- `H_ρ(m, B)`. -/
def qRho (m : M) (B : CL n G) : D5 n π F G M := .inl (m, B)
/-- `H₂(R, Y, m)`. -/
def qTwo (R Y : G) (m : M) : D5 n π F G M := .inr (.inl (R, Y, m))
/-- `H₃` on a batch. -/
def qThree (Kb : Fin π → KT G) : D5 n π F G M := .inr (.inr (.inl Kb))
/-- `H₃` on the round-1 values. -/
def qPhi (Ks : Fin n → F) : D5 n π F G M := .inr (.inr (.inr (.inl Ks)))
/-- `H₄(i, Φ)`. -/
def qFour (i : Fin n) (Φ : F) : D5 n π F G M := .inr (.inr (.inr (.inr (i, Φ))))

/-! ## The forger and its oracles -/

/-- The forger's requests to the honest participants. -/
inductive Q5 (n π : ℕ) (F G M : Type)
  | prep1 (i : Fin n)
  | prep2 (i : Fin n) (Ks : Fin n → F)
  | prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
  | sign1 (i : Fin n) (m : M) (B : CL n G)
  | sign2 (i : Fin n) (j : ℕ) (ρs : Fin n → F)
  | setOff (Δ : F) (δ : Fin n → F)

/-- The answer type of each request. -/
@[reducible] def Q5.Range : Q5 n π F G M → Type
  | .prep1 _ => Option F
  | .prep2 _ _ => Option ((Fin π → PT G) × (Fin π → F × F))
  | .prep3 _ _ => Bool
  | .sign1 _ _ _ => Option F
  | .sign2 _ _ _ => Option F
  | .setOff _ _ => Unit

/-- The honest participants as an oracle. -/
abbrev G5S (n π : ℕ) (F G M : Type) : OracleSpec (Q5 n π F G M) := OracleSpec.ofFn Q5.Range

/-- The forger's oracles. -/
abbrev S5 (n π : ℕ) (F G M : Type) := H5 n π F G M + G5S n π F G M

/-- A forger with an explicit random tape. -/
structure Forger5 (n π : ℕ) (F G M : Type) where
  /-- The random tape. -/
  Tape : Type
  /-- The tape's distribution. -/
  gen : ProbComp Tape
  /-- The forger, from its tape, the corrupted shares, the group key and the verification
  shares. -/
  main : Tape → (Fin n → F) → G → (Fin n → G) → OracleComp (S5 n π F G M) (M × G × F)

/-! ## The honest participants' state -/

/-- An honest tuple's secrets `(d, e, a, b)` and proof nonces `(k_a, k_b)`. -/
abbrev Sec (F : Type) := (F × F × F × F) × (F × F)

/-- A batch in progress. -/
structure Pend5 (n π : ℕ) (F : Type) where
  /-- Index of its first tuple. -/
  start : ℕ
  /-- The honest secrets of the batch. -/
  sec : Fin π → Sec F
  /-- The participant's round-1 value. -/
  Kh : F
  /-- `Φ`, once round 2 ran. -/
  Φ : Option F
  /-- The round-1 values used in round 2. -/
  Ks : Fin n → F

/-- A usable tuple: the honest secrets `(d, e, a, b)` and every participant's public tuple. -/
structure Slot5 (n : ℕ) (F G : Type) where
  /-- The honest secrets `(d, e, a, b)` of the tuple. -/
  sec : F × F × F × F
  /-- Every participant's public tuple `(D, E, A, B)`, as verified in preprocessing. -/
  row : Fin n → PT G

/-- A completed signing session. -/
structure Rec5 (n : ℕ) (F G M : Type) where
  /-- The honest participant. -/
  i : Fin n
  /-- The tuple it used. -/
  j : ℕ
  /-- The message. -/
  m : M
  /-- The commitment list. -/
  B : CL n G
  /-- `H_ρ(m, B)`. -/
  hρ : F
  /-- Its binding value `ρᵢ = a + b · H_ρ(m, B)`. -/
  ρ : F
  /-- The challenge `H₂(R, Y, m)`. -/
  c : F
  /-- Its response `z`. -/
  z : F
  /-- The share offset in force. -/
  δ : F
  /-- The group commitment `R`. -/
  R : G

/-- The honest participants' state. -/
structure St5 (n π : ℕ) (F G M : Type) where
  /-- Next tuple index of each participant. -/
  nxt : Fin n → ℕ
  /-- Batches in progress. -/
  pend : Fin n → Option (Pend5 n π F)
  /-- Usable tuples, in order. -/
  slots : Fin n → List (Slot5 n F G)
  /-- The next available tuple of each participant. -/
  next : Fin n → ℕ
  /-- Open sessions `(m, B, H_ρ(m, B))`, by participant and slot. -/
  sess : Fin n → ℕ → Option (M × CL n G × F)
  /-- Completed sessions. -/
  recs : List (Rec5 n F G M)
  /-- Offsets `(Δ, δ)`. -/
  off : F × (Fin n → F)
  /-- Offsets fixed. -/
  fix : Bool

/-- The initial state. -/
def St5.init : St5 n π F G M :=
  ⟨fun _ => 0, fun _ => none, fun _ => [], fun _ => 0, fun _ _ => none, [], (0, fun _ => 0), false⟩

/-- The key-offset request. -/
def setOff5 (st : St5 n π F G M) (Δ : F) (δ : Fin n → F) : St5 n π F G M :=
  if st.fix then st else { st with off := (Δ, δ), fix := true }

/-- The result of a game run. -/
structure Res5 (n π : ℕ) (F G M : Type) where
  /-- Forgery message. -/
  m : M
  /-- Forgery commitment. -/
  R : G
  /-- Forgery response. -/
  z : F
  /-- Final honest state. -/
  st : St5 n π F G M
  /-- `H₂(R, Y, m)`. -/
  c : F
  /-- Group key (with the offset). -/
  Y : G

/-! ## Batches, rows and the checks -/

section Game

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The public tuple of `(d, e, a, b)`. -/
def pub5 (s : F × F × F × F) : PT G := (s.1 • S.g, s.2.1 • S.g, s.2.2.1 • S.g, s.2.2.2 • S.g)

/-- The batch hashed in round 1. -/
def batch5 (sec : Fin π → Sec F) : Fin π → KT G :=
  fun k => ktOf S (pub5 S (sec k).1) (sec k).2

/-- The row of slot `k` of a verified batch: `i`'s own tuple, the others' from `LJ`. -/
def row5 (i : Fin n) (sec : Fin π → Sec F) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (k : Fin π) : Fin n → PT G :=
  fun l => if l = i then pub5 S (sec k).1 else (LJ l).1 k

/-- The batch check of `l`'s round-2 message against its round-1 value, for hash answers `h`. -/
def batchOk5 (hsh : D5 n π F G M → F) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (l : Fin n) : Bool :=
  decide ((∀ k, NZT ((LJ l).1 k)) ∧
    hsh (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) (hsh (qFour l Φ))) = Ks l)

/-- The list `B` agrees with the row: it lists `i`'s own `(D, E)`, and every listed entry is the
row's `(D, E)`. -/
def RowOk (i : Fin n) (sl : Slot5 n F G) (B : CL n G) : Prop :=
  B i = some ((sl.row i).1, (sl.row i).2.1) ∧
    ∀ l, (B l).all (fun de => decide (de = ((sl.row l).1, (sl.row l).2.1))) = true

instance (i : Fin n) (sl : Slot5 n F G) (B : CL n G) : Decidable (RowOk i sl B) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The VRF check of every other listed participant, with `(Aₗ, Bₗ)` from the row. -/
def Vrf5 (i : Fin n) (row : Fin n → PT G) (B : CL n G) (hρ : F) (ρs : Fin n → F) : Prop :=
  ∀ l, l ≠ i → (B l).isSome = true → ρs l • S.g = (row l).2.2.1 + hρ • (row l).2.2.2

instance (i : Fin n) (row : Fin n → PT G) (B : CL n G) (hρ : F) (ρs : Fin n → F) :
    Decidable (Vrf5 S i row B hρ ρs) := by
  unfold Vrf5; infer_instance

/-- The signing set of a list. -/
def sset5 (B : CL n G) : Finset (Fin n) := Finset.univ.filter fun l => (B l).isSome

/-- `λᵢ,S`. -/
noncomputable def lam5 (B : CL n G) (i : Fin n) : F := lagrangeAtZero (sset5 B) S.pt i

/-- The group commitment with binding factors `ρs`. -/
def gR5 (B : CL n G) (ρs : Fin n → F) : G := ∑ l, (B l).elim 0 fun p => p.1 + ρs l • p.2

/-- Close session `(i, j)`. -/
def close5 (st : St5 n π F G M) (i : Fin n) (j : ℕ) : St5 n π F G M :=
  { st with sess := Function.update st.sess i (Function.update (st.sess i) j none) }

/-! ## The runtime and preprocessing (Fig. 4) -/

/-- The runtime: uniform coins and the random oracle. -/
abbrev RS5 (n π : ℕ) (F G M : Type) := unifSpec + H5 n π F G M

/-- A random-oracle query. -/
def hq5 (x : D5 n π F G M) : OracleComp (RS5 n π F G M) F :=
  liftM (OracleSpec.query (spec := RS5 n π F G M) (.inr x))

variable [SampleableType F]

/-- Preprocessing round 1 of `i`. -/
noncomputable def prep1G (i : Fin n) (st : St5 n π F G M) :
    OracleComp (RS5 n π F G M) (Option F × St5 n π F G M) :=
  if i ∉ corrSet e ∧ st.pend i = none then do
    let sec ← liftComp ($ᵗ (Fin π → Sec F)) (RS5 n π F G M)
    let Kh ← hq5 (qThree (batch5 S sec))
    pure (some Kh, { st with
      nxt := Function.update st.nxt i (st.nxt i + π)
      pend := Function.update st.pend i (some ⟨st.nxt i, sec, Kh, none, fun _ => 0⟩) })
  else pure (none, st)

/-- Preprocessing round 2 of `i`. -/
def prep2G (i : Fin n) (Ks : Fin n → F) (st : St5 n π F G M) :
    OracleComp (RS5 n π F G M) (Option ((Fin π → PT G) × (Fin π → F × F)) × St5 n π F G M) :=
  match st.pend i with
  | some p =>
    if p.Φ = none then do
      let Φ ← hq5 (qPhi (Function.update Ks i p.Kh))
      let c ← hq5 (qFour i Φ)
      pure (some (fun k => pub5 S (p.sec k).1,
          fun k => ((p.sec k).2.1 + (p.sec k).1.2.2.1 * c, (p.sec k).2.2 + (p.sec k).1.2.2.2 * c)),
        { st with
          pend := Function.update st.pend i
            (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh }) })
    else pure (none, st)
  | none => pure (none, st)

/-- Preprocessing verification by `i`. -/
def prep3G (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (st : St5 n π F G M) :
    OracleComp (RS5 n π F G M) (Bool × St5 n π F G M) :=
  match st.pend i with
  | some p =>
    match p.Φ with
    | some Φ => do
      let ok ← (othersI i).allM fun l => do
        let c ← hq5 (qFour l Φ)
        let Kl ← hq5 (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))
      pure (ok, { st with
        pend := Function.update st.pend i none
        slots := if ok then Function.update st.slots i
          (st.slots i ++ List.ofFn fun k => ⟨(p.sec k).1, row5 S i p.sec LJ k⟩) else st.slots })
    | none => pure (false, st)
  | none => pure (false, st)

/-! ## Signing (Fig. 5) -/

/-- Signing round 1 of `i`. -/
def sign1G (i : Fin n) (m : M) (B : CL n G) (st : St5 n π F G M) :
    OracleComp (RS5 n π F G M) (Option F × St5 n π F G M) :=
  if i ∈ corrSet e then pure (none, st) else
  match (st.slots i)[st.next i]? with
  | none => pure (none, st)
  | some sl =>
    if RowOk i sl B then do
      let hρ ← hq5 (qRho m B)
      pure (some (sl.sec.2.2.1 + sl.sec.2.2.2 * hρ), { st with
        next := Function.update st.next i (st.next i + 1)
        sess := Function.update st.sess i (Function.update (st.sess i) (st.next i)
          (some (m, B, hρ))) })
    else pure (none, st)

/-- Signing round 2 of `i`, with shares `sh` and offsets in force. -/
noncomputable def sign2G (sh : Fin n → F) (Y : G) (i : Fin n) (j : ℕ) (ρs : Fin n → F)
    (st : St5 n π F G M) : OracleComp (RS5 n π F G M) (Option F × St5 n π F G M) :=
  match st.sess i j, (st.slots i)[j]? with
  | some (m, B, hρ), some sl =>
    if Vrf5 S i sl.row B hρ ρs then do
      let ρi := sl.sec.2.2.1 + sl.sec.2.2.2 * hρ
      let R := gR5 B (Function.update ρs i ρi)
      let c ← hq5 (qTwo R (Y + st.off.1 • S.g) m)
      let z := sl.sec.1 + sl.sec.2.1 * ρi + lam5 S B i * (sh i + st.off.2 i) * c
      pure (some z, { close5 st i j with
        recs := st.recs ++ [⟨i, j, m, B, hρ, ρi, c, z, st.off.2 i, R⟩]
        fix := true })
    else pure (none, close5 st i j)
  | _, _ => pure (none, st)

/-! ## The game -/

/-- The honest participants' answers. -/
noncomputable def honest5 (sh : Fin n → F) (Y : G) :
    QueryImpl (G5S n π F G M) (StateT (St5 n π F G M) (OracleComp (RS5 n π F G M))) := fun q =>
  match q with
  | .prep1 i => prep1G S e (π := π) (M := M) i
  | .prep2 i Ks => prep2G S i Ks
  | .prep3 i LJ => prep3G S i LJ
  | .sign1 i m B => sign1G e (π := π) i m B
  | .sign2 i j ρs => sign2G S sh Y i j ρs
  | .setOff Δ δ => fun st => pure ((), setOff5 st Δ δ)

/-- The game's oracles. -/
noncomputable def game5 (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M) (OracleComp (RS5 n π F G M))) :=
  (fun x => (liftM (hq5 (n := n) (π := π) (F := F) (G := G) (M := M) x) :
      StateT (St5 n π F G M) (OracleComp (RS5 n π F G M)) F)) +
    honest5 S e (π := π) (M := M) sh Y

/-- **A game run**. -/
noncomputable def oa5 (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    OracleComp (RS5 n π F G M) (Res5 n π F G M) := do
  let z ← (simulateQ (game5 S e sh Y) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run St5.init
  let c ← hq5 (qTwo z.1.2.1 (Y + z.2.off.1 • S.g) z.1.1)
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, c, Y + z.2.off.1 • S.g⟩

/-- **The forgery wins** with challenge `v`. -/
def Win5 (r : Res5 n π F G M) (v : F) : Prop :=
  (∀ q ∈ r.st.recs, ¬ (q.m = r.m ∧ q.R = r.R)) ∧ r.z • S.g = r.R + v • r.Y

instance (r : Res5 n π F G M) (v : F) : Decidable (Win5 S r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [Fintype G] [Fintype M]

/-- **The unforgeability game of FROST-Interactive (exact Fig. 5)** with threshold `d + 1` and
corrupted participants `e`. -/
noncomputable def realGame5 (A : Forger5 n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (H5 n π F G M).romImpl
    (oa5 S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run' ∅
  pure (decide (Win5 S r r.c))

end Game

end Frost.Fig5
