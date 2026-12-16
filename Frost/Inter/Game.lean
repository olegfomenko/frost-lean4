import Frost.Plain.Theorem

/-!
  # FROST-Interactive for any threshold: the unforgeability game

  KG20's FROST-Interactive (App. A.2, Figs. 4–5): the binding factors come from one-time VRF keys,
  `ρᵢ = aᵢⱼ + bᵢⱼ · H_ρ(m, B)`, and preprocessing proves knowledge of the VRF keys.

  **This is a variant of Fig. 5.** Here the commitment list `B` carries every listed participant's
  whole tuple `(D, E, A, B)`, so `H_ρ(m, B)` binds the VRF keys `(A, B)` too, and the signer takes
  the other participants' `(Aₗ, Bₗ)` from `B` without matching them to its preprocessing rows. In
  Fig. 5 (as read in `Frost.ROM.Interactive`), `H_ρ` hashes only `(Dₗ, Eₗ)` and the `(Aₗ, Bₗ)`
  come from the verified preprocessing. The OMDL proof uses the binding: two sessions of an honest
  tuple with the same `ρ` then have the same group commitment. With Fig. 5's hash, a batch
  preprocessed after the fork may pair the same honest tuple with different corrupted `(Aₗ, Bₗ)`
  in the two runs, which breaks the reduction's query count. The proofs of knowledge are modelled
  but play no part in the OMDL proof (the reduction picks the honest VRF keys itself).

  Other differences from Fig. 5, all in the forger's favour except the last: the listed
  `(Dₗ, Eₗ, Aₗ, Bₗ)` of the other participants are never matched to a verified preprocessing row
  (so their preprocessing does not constrain signing), their `Aₗ, Bₗ` are not checked non-zero,
  the signer uses whichever usable, unused tuple of its own `B` lists (not the next one), and the
  signing set has no minimum size; added, the signer checks its own tuple is non-zero.

  **Model.**
  * `n` participants, threshold `t = d + 1`, the `d` corrupted participants `e`; every other
    participant is honest. The forger is the aggregator and controls the network: every message
    between participants passes through it (so it may show different honest participants
    different views).
  * A trusted dealer shares `f` (degree `≤ d`): `sᵢ = f(pt i)`, `Y = f(0) • g`; the forger gets
    the corrupted shares and every verification share.
  * One random oracle on the tagged domain `IDom`: `H_ρ(m, B)`, `H₂(R, Y, m)`, `H₃` on a batch,
    `H₃` on the round-1 values `(K₁, …, Kₙ)`, and `H₄(i, Φ)`.
  * Preprocessing (Fig. 4), per honest participant `i`: `prep1 i` takes its next `π` fresh tuples
    `(Dⱼ, Eⱼ, Aⱼ, Bⱼ) = (dⱼ, eⱼ, aⱼ, bⱼ) • g` with proof nonces `k`, and answers
    `Kᵢ = H₃(batch)`; `prep2 i Ks` answers `(Lᵢ, Jᵢ)` with `Φ = H₃(Ks[i ↦ Kᵢ])`,
    `cᵢ = H₄(i, Φ)`, `Jᵢ = (k_a + a cᵢ, k_b + b cᵢ)`; `prep3 i LJ` checks every other
    participant's batch (non-zero tuples, recomputed batch hashing to its round-1 value) and on
    success makes the batch usable. Tuples are never reused, even when a batch is discarded. A
    participant runs one batch at a time (serial preprocessing, as in KG20 and Phase 3).
  * Signing (Fig. 5): `sign1 i m B` — `B` lists the tuples `(D, E, A, B)` of the signing set; `i`
    checks that `B i` is one of its usable, unused tuples, that every listed `D, E` is non-zero and
    that its own tuple is non-zero, marks the tuple used, opens session `(i, j)` for that tuple
    `j` and answers `ρᵢ = a + b · H_ρ(m, B)`. `sign2 i j ρs` — on its open session `(i, j)`, `i`
    checks every other listed participant's `ρₗ • g = Aₗ + H_ρ(m, B) • Bₗ`, computes
    `R = ∑_{ℓ ∈ S} (Dₗ + ρₗ • Eₗ)`, `c = H₂(R, Y, m)` and answers `zᵢ = d + e ρᵢ + λᵢ,S sᵢ c`; the
    session closes either way.
  * **Win (strong):** a valid forgery `(m, R, z)` such that no honest participant completed a
    session on `m` with group commitment `R`.
  * `setOff Δ δ` is the key-offset interface of `Frost.Plain.Game` (for a PedPoP reduction): the
    key becomes `Y + Δ • g` and each honest share `sᵢ + δ i`. Only the first request counts, and
    only before the first completed `sign2` (either fixes the offsets). A forger that never uses it
    plays the game above
    with the dealer's key; allowing it only strengthens the theorem.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-! ## The hash domain and the random oracle -/

/-- A public tuple `(D, E, A, B)`. -/
abbrev PT (G : Type) := G × G × G × G

/-- A batch entry `(pub, R_a, R_b)` hashed in preprocessing round 1. -/
abbrev KT (G : Type) := PT G × G × G

/-- A commitment list: the public tuple of each member of the signing set. -/
abbrev CLI (n : ℕ) (G : Type) := Fin n → Option (PT G)

/-- The tagged hash domain: `H_ρ`, `H₂`, `H₃` on a batch, `H₃` on round-1 values, `H₄`. -/
abbrev IDom (n π : ℕ) (F G M : Type) :=
  (M × CLI n G) ⊕ ((G × G × M) ⊕ ((Fin π → KT G) ⊕ ((Fin n → F) ⊕ (Fin n × F))))

/-- Decidable equality, used by `instDecEqIDom`. -/
def instDecEqCLI [DecidableEq G] : DecidableEq (CLI n G) := fun a b =>
  decidable_of_iff (∀ i, a i = b i) funext_iff.symm

/-- Decidable equality, used by `instDecEqIDom`. -/
def instDecEqKB [DecidableEq G] : DecidableEq (Fin π → KT G) := fun a b =>
  decidable_of_iff (∀ i, a i = b i) funext_iff.symm

/-- Decidable equality, used by `instDecEqIDom`. -/
def instDecEqKs [DecidableEq F] : DecidableEq (Fin n → F) := fun a b =>
  decidable_of_iff (∀ i, a i = b i) funext_iff.symm

instance instDecEqIDom [DecidableEq F] [DecidableEq G] [DecidableEq M] :
    DecidableEq (IDom n π F G M) :=
  @instDecidableEqSum _ _ (@instDecidableEqProd _ _ inferInstance instDecEqCLI)
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ instDecEqKB (@instDecidableEqSum _ _ instDecEqKs inferInstance)))

/-- The random oracle. -/
abbrev IH (n π : ℕ) (F G M : Type) := IDom n π F G M →ₒ F

/-- `H_ρ(m, B)`. -/
def pRho (m : M) (B : CLI n G) : IDom n π F G M := .inl (m, B)
/-- `H₂(R, Y, m)`. -/
def pTwo (R Y : G) (m : M) : IDom n π F G M := .inr (.inl (R, Y, m))
/-- `H₃` on a batch. -/
def pThree (Kb : Fin π → KT G) : IDom n π F G M := .inr (.inr (.inl Kb))
/-- `H₃` on the round-1 values. -/
def pPhi (Ks : Fin n → F) : IDom n π F G M := .inr (.inr (.inr (.inl Ks)))
/-- `H₄(i, Φ)`. -/
def pFour (i : Fin n) (Φ : F) : IDom n π F G M := .inr (.inr (.inr (.inr (i, Φ))))

/-! ## Requests and the forger -/

/-- The forger's requests to the honest participants. -/
inductive IQ (n π : ℕ) (F G M : Type)
  | prep1 (i : Fin n)
  | prep2 (i : Fin n) (Ks : Fin n → F)
  | prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
  | sign1 (i : Fin n) (m : M) (B : CLI n G)
  | sign2 (i : Fin n) (j : ℕ) (ρs : Fin n → F)
  | setOff (Δ : F) (δ : Fin n → F)

/-- The answer type of each request. -/
@[reducible] def IQ.Range : IQ n π F G M → Type
  | .prep1 _ => Option F
  | .prep2 _ _ => Option ((Fin π → PT G) × (Fin π → F × F))
  | .prep3 _ _ => Bool
  | .sign1 _ _ _ => Option F
  | .sign2 _ _ _ => Option F
  | .setOff _ _ => Unit

/-- The honest participants as an oracle. -/
abbrev IGS (n π : ℕ) (F G M : Type) : OracleSpec (IQ n π F G M) := OracleSpec.ofFn IQ.Range

/-- The forger's oracles. -/
abbrev ISp (n π : ℕ) (F G M : Type) := IH n π F G M + IGS n π F G M

/-- A forger with an explicit random tape. -/
structure IForger (n π : ℕ) (F G M : Type) where
  /-- The random tape. -/
  Tape : Type
  /-- The tape's distribution. -/
  gen : ProbComp Tape
  /-- The forger, from its tape, the corrupted shares, the group key and the verification
  shares. -/
  main : Tape → (Fin n → F) → G → (Fin n → G) → OracleComp (ISp n π F G M) (M × G × F)

/-! ## The honest participants' state -/

/-- An honest preprocessing batch in progress. -/
structure Pend (n : ℕ) (F : Type) where
  /-- Index of its first tuple. -/
  start : ℕ
  /-- The participant's round-1 value. -/
  Kh : F
  /-- `Φ`, once round 2 ran. -/
  Φ : Option F
  /-- The round-1 values used in round 2. -/
  Ks : Fin n → F

/-- A completed signing session. -/
structure IRec (n : ℕ) (F G M : Type) where
  /-- The honest participant. -/
  i : Fin n
  /-- The tuple it used. -/
  j : ℕ
  /-- The message. -/
  m : M
  /-- The commitment list. -/
  B : CLI n G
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
structure ISt (n : ℕ) (F G M : Type) where
  /-- Next fresh tuple of each participant. -/
  nxt : Fin n → ℕ
  /-- Usable tuples of each participant. -/
  slots : Fin n → List ℕ
  /-- Batches in progress. -/
  pend : Fin n → Option (Pend n F)
  /-- Used tuples. -/
  used : List (Fin n × ℕ)
  /-- Open sessions `(m, B, H_ρ(m, B))`, by participant and tuple. -/
  sess : Fin n → ℕ → Option (M × CLI n G × F)
  /-- Completed sessions. -/
  recs : List (IRec n F G M)
  /-- Offsets `(Δ, δ)`. -/
  off : F × (Fin n → F)
  /-- Offsets fixed. -/
  fix : Bool

/-- The initial state. -/
def ISt.init : ISt n F G M :=
  ⟨fun _ => 0, fun _ => [], fun _ => none, [], fun _ _ => none, [], (0, fun _ => 0), false⟩

/-- The key-offset request. -/
def setOffI (st : ISt n F G M) (Δ : F) (δ : Fin n → F) : ISt n F G M :=
  if st.fix then st else { st with off := (Δ, δ), fix := true }

/-- The result of a game run. -/
structure IRes (n : ℕ) (F G M : Type) where
  /-- Forgery message. -/
  m : M
  /-- Forgery commitment. -/
  R : G
  /-- Forgery response. -/
  z : F
  /-- Final honest state. -/
  st : ISt n F G M
  /-- `H₂(R, Y, m)`. -/
  c : F
  /-- Group key (with the offset). -/
  Y : G

/-! ## Secrets, tuples and the signer's checks -/

section Game

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- A random-oracle query. -/
def iq (x : IDom n π F G M) : OracleComp (IH n π F G M) F :=
  liftM (OracleSpec.query (spec := IH n π F G M) x)

/-- The honest secrets of tuple `j` of participant `i`: `(d, e, a, b)` (zero beyond `K`). -/
def tsec (ns : Fin n → Fin K → F × F × F × F) (i : Fin n) (j : ℕ) : F × F × F × F :=
  if hj : j < K then ns i ⟨j, hj⟩ else (0, 0, 0, 0)

/-- Proof nonces of tuple `j` of participant `i`. -/
def tk (ks : Fin n → Fin K → F × F) (i : Fin n) (j : ℕ) : F × F :=
  if hj : j < K then ks i ⟨j, hj⟩ else (0, 0)

/-- The public tuple of `(d, e, a, b)`. -/
def pubOf (s : F × F × F × F) : PT G :=
  (s.1 • S.g, s.2.1 • S.g, s.2.2.1 • S.g, s.2.2.2 • S.g)

/-- A batch entry. -/
def ktOf (p : PT G) (k : F × F) : KT G := (p, k.1 • S.g, k.2 • S.g)

/-- The batch entry recomputed from `L` and `J` with challenge `c` (Fig. 4, round 2 step 3.b). -/
def recomp (p : PT G) (μ : F × F) (c : F) : KT G :=
  (p, μ.1 • S.g - c • p.2.2.1, μ.2 • S.g - c • p.2.2.2)

/-- Every component of the tuple `p` is non-zero. -/
def NZT (p : PT G) : Prop := p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0

instance (p : PT G) : Decidable (NZT p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The signer `i`'s check of a list: every listed nonce commitment is non-zero (KG20's `G*`
check), and so is every component of `i`'s own tuple. -/
def NZL (i : Fin n) (B : CLI n G) : Prop :=
  (∀ l, (B l).all (fun p => decide (p.1 ≠ 0 ∧ p.2.1 ≠ 0)) = true) ∧
    (B i).all (fun p => decide (NZT p)) = true

instance (i : Fin n) (B : CLI n G) : Decidable (NZL i B) := inferInstanceAs (Decidable (_ ∧ _))

/-- The signing set of a list. -/
def ssetI (B : CLI n G) : Finset (Fin n) := Finset.univ.filter fun l => (B l).isSome

/-- `λᵢ,S`. -/
noncomputable def lamI (B : CLI n G) (i : Fin n) : F := lagrangeAtZero (ssetI B) S.pt i

/-- The group commitment with binding factors `ρs`. -/
def gR (B : CLI n G) (ρs : Fin n → F) : G := ∑ l, (B l).elim 0 fun p => p.1 + ρs l • p.2.1

/-- The VRF check of every other listed participant. -/
def VrfOk (i : Fin n) (B : CLI n G) (hρ : F) (ρs : Fin n → F) : Prop :=
  ∀ l, l ≠ i → (B l).all (fun p => decide (ρs l • S.g = p.2.2.1 + hρ • p.2.2.2)) = true

instance (i : Fin n) (B : CLI n G) (hρ : F) (ρs : Fin n → F) :
    Decidable (VrfOk S i B hρ ρs) := by
  unfold VrfOk; infer_instance

/-- The usable, unused tuple of `i` listed in `B`. -/
def findSlot (cp : Fin n → ℕ → PT G) (st : ISt n F G M) (i : Fin n) (B : CLI n G) : Option ℕ :=
  (st.slots i).find? fun j => decide ((i, j) ∉ st.used ∧ B i = some (cp i j))

/-- The participants other than `i`, in order. -/
def othersI (i : Fin n) : List (Fin n) := (List.finRange n).filter (· ≠ i)

/-! ## Preprocessing (Fig. 4) -/

/-- Preprocessing round 1 of `i`. -/
def prep1I (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (i : Fin n)
    (st : ISt n F G M) : OracleComp (IH n π F G M) (Option F × ISt n F G M) :=
  if i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i + π ≤ K then do
    let Kh ← iq (pThree fun k : Fin π =>
      ktOf S (pubOf S (tsec ns i (st.nxt i + k))) (tk ks i (st.nxt i + k)))
    pure (some Kh, { st with
      nxt := Function.update st.nxt i (st.nxt i + π)
      pend := Function.update st.pend i (some ⟨st.nxt i, Kh, none, fun _ => 0⟩) })
  else pure (none, st)

/-- Preprocessing round 2 of `i`. -/
def prep2I (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (i : Fin n)
    (Ks : Fin n → F) (st : ISt n F G M) :
    OracleComp (IH n π F G M) (Option ((Fin π → PT G) × (Fin π → F × F)) × ISt n F G M) :=
  match st.pend i with
  | some p =>
    if p.Φ = none then do
      let Ks' := Function.update Ks i p.Kh
      let Φ ← iq (pPhi Ks')
      let c ← iq (pFour i Φ)
      pure (some (fun k : Fin π => pubOf S (tsec ns i (p.start + k)),
          fun k : Fin π => ((tk ks i (p.start + k)).1 + (tsec ns i (p.start + k)).2.2.1 * c,
            (tk ks i (p.start + k)).2 + (tsec ns i (p.start + k)).2.2.2 * c)),
        { st with pend := Function.update st.pend i (some { p with Φ := some Φ, Ks := Ks' }) })
    else pure (none, st)
  | none => pure (none, st)

/-- Preprocessing verification by `i`: every other participant's batch. -/
def prep3I (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (st : ISt n F G M) :
    OracleComp (IH n π F G M) (Bool × ISt n F G M) :=
  match st.pend i with
  | some p =>
    match p.Φ with
    | some Φ => do
      let ok ← (othersI i).allM fun l => do
        let c ← iq (pFour l Φ)
        let Kl ← iq (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))
      pure (ok, { st with
        pend := Function.update st.pend i none
        slots := if ok then Function.update st.slots i
          (st.slots i ++ (List.range π).map fun k => p.start + k) else st.slots })
    | none => pure (false, st)
  | none => pure (false, st)

/-! ## Signing (Fig. 5) -/

/-- Signing round 1 of `i`. -/
noncomputable def sign1I (ns : Fin n → Fin K → F × F × F × F) (i : Fin n) (m : M) (B : CLI n G)
    (st : ISt n F G M) : OracleComp (IH n π F G M) (Option F × ISt n F G M) :=
  if i ∈ corrSet e then pure (none, st) else
  match findSlot (fun i j => pubOf S (tsec ns i j)) st i B with
  | none => pure (none, st)
  | some j =>
    if NZL i B then do
      let hρ ← iq (pRho m B)
      pure (some ((tsec ns i j).2.2.1 + (tsec ns i j).2.2.2 * hρ), { st with
        used := (i, j) :: st.used
        sess := Function.update st.sess i (Function.update (st.sess i) j (some (m, B, hρ))) })
    else pure (none, st)

/-- Close session `(i, j)`. -/
def closeS (st : ISt n F G M) (i : Fin n) (j : ℕ) : ISt n F G M :=
  { st with sess := Function.update st.sess i (Function.update (st.sess i) j none) }

/-- Signing round 2 of `i`, with shares `sh` and offsets in force. -/
noncomputable def sign2I (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F) (i : Fin n)
    (j : ℕ) (ρs : Fin n → F) (st : ISt n F G M) :
    OracleComp (IH n π F G M) (Option F × ISt n F G M) :=
  match st.sess i j with
  | none => pure (none, st)
  | some (m, B, hρ) =>
    if VrfOk S i B hρ ρs then do
      let ρi := (tsec ns i j).2.2.1 + (tsec ns i j).2.2.2 * hρ
      let R := gR B (Function.update ρs i ρi)
      let c ← iq (pTwo R (Y + st.off.1 • S.g) m)
      let z := (tsec ns i j).1 + (tsec ns i j).2.1 * ρi + lamI S B i * (sh i + st.off.2 i) * c
      pure (some z, { closeS st i j with
        recs := st.recs ++ [⟨i, j, m, B, hρ, ρi, c, z, st.off.2 i, R⟩]
        fix := true })
    else pure (none, closeS st i j)

/-! ## The game and the win condition -/

/-- The honest participants' answers. -/
noncomputable def honestI (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) :
    QueryImpl (IGS n π F G M) (StateT (ISt n F G M) (OracleComp (IH n π F G M))) := fun q =>
  match q with
  | .prep1 i => prep1I S e (π := π) ns ks i
  | .prep2 i Ks => prep2I S (π := π) ns ks i Ks
  | .prep3 i LJ => prep3I S i LJ
  | .sign1 i m B => sign1I S e (π := π) ns i m B
  | .sign2 i j ρs => sign2I S (π := π) sh Y ns i j ρs
  | .setOff Δ δ => fun st => pure ((), setOffI st Δ δ)

/-- The game's oracles. -/
noncomputable def gameI (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) :
    QueryImpl (ISp n π F G M) (StateT (ISt n F G M) (OracleComp (IH n π F G M))) :=
  (fun x => (liftM (iq (n := n) (π := π) (F := F) (G := G) (M := M) x) :
      StateT (ISt n F G M) (OracleComp (IH n π F G M)) F)) +
    honestI S e (π := π) (M := M) sh Y ns ks

/-- **A game run** as a random-oracle computation. -/
noncomputable def oaI (A : IForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) :
    OracleComp (IH n π F G M) (IRes n F G M) := do
  let z ← (simulateQ (gameI S e sh Y ns ks) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run ISt.init
  let c ← iq (pTwo z.1.2.1 (Y + z.2.off.1 • S.g) z.1.1)
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, c, Y + z.2.off.1 • S.g⟩

/-- **The forgery wins** with challenge `v`: valid, and no honest participant completed a session
on its message with its group commitment. -/
def WinI (r : IRes n F G M) (v : F) : Prop :=
  (∀ q ∈ r.st.recs, ¬ (q.m = r.m ∧ q.R = r.R)) ∧ r.z • S.g = r.R + v • r.Y

instance (r : IRes n F G M) (v : F) : Decidable (WinI S r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The forgery's hash point. -/
def tgtI (r : IRes n F G M) : IDom n π F G M := pTwo r.R r.Y r.m

variable [SampleableType F] [Fintype G] [Fintype M]

/-- **The unforgeability game of FROST-Interactive** with threshold `d + 1`, corrupted
participants `e`, and `K` tuples per participant. -/
noncomputable def realGameI (A : IForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
  let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (IH n π F G M).randomOracle
    (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks)).run' ∅
  pure (decide (WinI S r r.c))

end Game

end Frost.Inter
