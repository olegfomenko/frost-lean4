import Frost.Fig5.PedPoP.List
import Frost.Inter.PedPoP.Theorem

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP key generation: the game

  KeyGen as in `Frost.Inter.PedPoP` (KG20 Fig. 1, rushing forger, honest proof and Feldman
  checks), then the signing phase of the exact game `Frost.Fig5.realGame5` (Figs. 4–5): the forger's
  `main` stage makes hash queries (KeyGen proofs or signing hashes) and the five preprocessing /
  signing requests, answered by `honest5` with the PedPoP shares `sᵢ` and key `Y` (batch secrets
  drawn with coins at `prep1`). Strong win condition as in `Win5`.

  `ppGame5`: the game. `ppOA5L`: the run with the batch secrets from a list (coin-free).

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP (KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c d π : ℕ}

/-- The joint hash domain: KeyGen proofs, then the signing hashes. -/
abbrev QD5 (n π : ℕ) (F G M : Type) := KD n G ⊕ D5 n π F G M

instance instDecEqQD5 [DecidableEq F] [DecidableEq G] [DecidableEq M] :
    DecidableEq (QD5 n π F G M) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The random oracle. -/
abbrev QH5 (n π : ℕ) (F G M : Type) := QD5 n π F G M →ₒ F

/-- The forger's requests to the honest participants (those of `Q5` but the key offset). -/
inductive SQ5 (n π : ℕ) (F G M : Type)
  | prep1 (i : Fin n)
  | prep2 (i : Fin n) (Ks : Fin n → F)
  | prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
  | sign1 (i : Fin n) (m : M) (B : CL n G)
  | sign2 (i : Fin n) (j : ℕ) (ρs : Fin n → F)

/-- The answer type of each request. -/
@[reducible] def SQ5.Range : SQ5 n π F G M → Type
  | .prep1 _ => Option F
  | .prep2 _ _ => Option ((Fin π → PT G) × (Fin π → F × F))
  | .prep3 _ _ => Bool
  | .sign1 _ _ _ => Option F
  | .sign2 _ _ _ => Option F

/-- The honest signers as an oracle. -/
abbrev SGS5 (n π : ℕ) (F G M : Type) : OracleSpec (SQ5 n π F G M) := OracleSpec.ofFn SQ5.Range

/-- The forger's oracles in the signing phase. -/
abbrev QSp5 (n π : ℕ) (F G M : Type) := QH5 n π F G M + SGS5 n π F G M

/-- A request as one of the dealer game's. -/
def SQ5.toQ5 : SQ5 n π F G M → Q5 n π F G M
  | .prep1 i => .prep1 i
  | .prep2 i Ks => .prep2 i Ks
  | .prep3 i LJ => .prep3 i LJ
  | .sign1 i m B => .sign1 i m B
  | .sign2 i j ρs => .sign2 i j ρs

/-- A PedPoP forger: rushing KeyGen stages, then the signing stage. -/
structure PPForger5 (n d π : ℕ) (F G M : Type) where
  /-- The random tape. -/
  Tape : Type
  /-- The tape's distribution. -/
  gen : ProbComp Tape
  /-- The forger's state between stages. -/
  St : Type
  /-- KeyGen round 1: from the honest broadcasts, the corrupted broadcasts. -/
  kg1 : Tape → (Fin n → Round1Msg (d + 1) F G) →
    OracleComp (QH5 n π F G M) (St × (Fin n → Round1Msg (d + 1) F G))
  /-- KeyGen round 2: from the honest shares, the corrupted shares. -/
  kg2 : St → (Fin n → Fin n → F) → OracleComp (QH5 n π F G M) (St × (Fin n → Fin n → F))
  /-- The signing phase, ending with a forgery `(m, R, z)`. -/
  main : St → OracleComp (QSp5 n π F G M) (M × G × F)

section game

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- A KeyGen proof query. -/
def kq (x : KD n G) : OracleComp (QH5 n π F G M) F :=
  liftM (OracleSpec.query (spec := QH5 n π F G M) (.inl x))

/-- A signing hash query. -/
def pq (x : D5 n π F G M) : OracleComp (QH5 n π F G M) F :=
  liftM (OracleSpec.query (spec := QH5 n π F G M) (.inr x))

/-- The honest verification of every corrupted proof. -/
def kgVerify (bc : Fin n → Round1Msg (d + 1) F G) : OracleComp (QH5 n π F G M) Bool :=
  (corrL e).allM fun l => do
    let c ← kq (π := π) (M := M) (kgPt bc l)
    pure (decide (kgOk S.g bc l c))

/-- KeyGen round 1 of the forger, then the honest verification. -/
def kgComp (A : PPForger5 n d π F G M) (ω : A.Tape) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH5 n π F G M) (A.St × (Fin n → Round1Msg (d + 1) F G) × Bool) := do
  let r ← A.kg1 ω hbs
  let ok ← kgVerify S e (π := π) (M := M) r.2
  pure (r.1, r.2, ok)

/-- The honest proof challenges, in participant order (`0` for the corrupted ones). -/
def hChal (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) : OracleComp (QH5 n π F G M) (List F) :=
  (List.finRange n).mapM fun i =>
    if i ∈ corrSet e then pure 0 else kq (π := π) (M := M) (hpt S a k i)

/-- The forgery wins against the final state `st`, key `Y` and challenge `c`. -/
def WinPP5 (st : St5 n π F G M) (Y : G) (m : M) (R : G) (z c : F) : Prop :=
  (∀ q ∈ st.recs, ¬ (q.m = m ∧ q.R = R)) ∧ z • S.g = R + c • Y

instance (st : St5 n π F G M) (Y : G) (m : M) (R : G) (z c : F) :
    Decidable (WinPP5 S st Y m R z c) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [SampleableType F]

/-- The runtime of the signing phase: coins and the random oracle. -/
abbrev RQ5 (n π : ℕ) (F G M : Type) := unifSpec + QH5 n π F G M

/-- A KeyGen-phase computation in the runtime. -/
def liftK {α : Type} (oa : OracleComp (QH5 n π F G M) α) : OracleComp (RQ5 n π F G M) α :=
  liftComp oa (RQ5 n π F G M)

/-- **The signing phase** (coins): hash queries forwarded, requests answered by `honest5` with
shares `s` and key `Y`. -/
noncomputable def ppImpl5 (s : Fin n → F) (Y : G) :
    QueryImpl (QSp5 n π F G M) (StateT (St5 n π F G M) (OracleComp (RQ5 n π F G M)))
  | .inl x => fun st => (fun c => (c, st)) <$>
      liftM (OracleSpec.query (spec := RQ5 n π F G M) (.inr x))
  | .inr (.prep1 i) => fun st => simulateQ (embR (Dh := QD5 n π F G M) Sum.inr)
      ((honest5 S e s Y (.prep1 i)).run st)
  | .inr (.prep2 i Ks) => fun st => simulateQ (embR (Dh := QD5 n π F G M) Sum.inr)
      ((honest5 S e s Y (.prep2 i Ks)).run st)
  | .inr (.prep3 i LJ) => fun st => simulateQ (embR (Dh := QD5 n π F G M) Sum.inr)
      ((honest5 S e s Y (.prep3 i LJ)).run st)
  | .inr (.sign1 i m B) => fun st => simulateQ (embR (Dh := QD5 n π F G M) Sum.inr)
      ((honest5 S e s Y (.sign1 i m B)).run st)
  | .inr (.sign2 i j ρs) => fun st => simulateQ (embR (Dh := QD5 n π F G M) Sum.inr)
      ((honest5 S e s Y (.sign2 i j ρs)).run st)

/-- The game after the honest broadcasts `hbs`. -/
noncomputable def ppBody5 (A : PPForger5 n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (hbs : Fin n → Round1Msg (d + 1) F G) : OracleComp (RQ5 n π F G M) Bool := do
  let r ← liftK (kgComp S e A ω hbs)
  if r.2.2 then do
    let r2 ← liftK (A.kg2 r.1 (hShares S e a))
    if FeldOk S e r.2.1 r2.2 then do
      let z ← (simulateQ (ppImpl5 S e (shareOf S e a r2.2) (keyPP e hbs r.2.1))
        (A.main r2.1)).run St5.init
      let c ← liftK (pq (qTwo z.1.2.1 (keyPP e hbs r.2.1) z.1.1))
      pure (decide (WinPP5 S z.2 (keyPP e hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- **A game run** for the tape `ω`, honest polynomials `a` and proof nonces `k`. -/
noncomputable def ppOA5 (A : PPForger5 n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) : OracleComp (RQ5 n π F G M) Bool := do
  let cs ← liftK (hChal S e (π := π) (M := M) a k)
  ppBody5 S e A ω a (hbOf S e a k fun i => cs.getD i 0)

/-- **The unforgeability game of FROST-Interactive (exact Figs. 4–5) with PedPoP key
generation.** -/
noncomputable def ppGame5 (A : PPForger5 n d π F G M) : ProbComp Bool := do
  let ω ← A.gen
  let a ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
  let k ← ($ᵗ (Fin n → F) : ProbComp _)
  (simulateQ (QH5 n π F G M).romImpl (ppOA5 S e A ω a k)).run' ∅

/-! ## The run with the batch secrets from a list -/

/-- The game's runtime without coins (coins answer `0`; the list games never ask them). -/
def liftL : QueryImpl (RS5 n π F G M) (OracleComp (QH5 n π F G M))
  | .inl m => pure (0 : Fin (m + 1))
  | .inr x => liftM (OracleSpec.query (spec := QH5 n π F G M) (.inr x))

/-- The signing phase with the batch secrets from the list. -/
noncomputable def ppImpl5L (s : Fin n → F) (Y : G) :
    QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × List (Secs π F)) (OracleComp (QH5 n π F G M)))
  | .inl x => fun st => (fun c => (c, st)) <$> liftM (OracleSpec.query (spec := QH5 n π F G M) x)
  | .inr (.prep1 i) => fun st => simulateQ liftL ((honest5L S e false s Y (.prep1 i)).run st)
  | .inr (.prep2 i Ks) => fun st => simulateQ liftL ((honest5L S e false s Y (.prep2 i Ks)).run st)
  | .inr (.prep3 i LJ) => fun st => simulateQ liftL ((honest5L S e false s Y (.prep3 i LJ)).run st)
  | .inr (.sign1 i m B) => fun st =>
      simulateQ liftL ((honest5L S e false s Y (.sign1 i m B)).run st)
  | .inr (.sign2 i j ρs) => fun st =>
      simulateQ liftL ((honest5L S e false s Y (.sign2 i j ρs)).run st)

/-- The game after the honest broadcasts, with the list `L`. -/
noncomputable def ppBody5L (A : PPForger5 n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (L : List (Secs π F)) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH5 n π F G M) Bool := do
  let r ← kgComp S e A ω hbs
  if r.2.2 then do
    let r2 ← A.kg2 r.1 (hShares S e a)
    if FeldOk S e r.2.1 r2.2 then do
      let z ← (simulateQ (ppImpl5L S e (shareOf S e a r2.2) (keyPP e hbs r.2.1))
        (A.main r2.1)).run (St5.init, L)
      let c ← pq (qTwo z.1.2.1 (keyPP e hbs r.2.1) z.1.1)
      pure (decide (WinPP5 S z.2.1 (keyPP e hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- **A game run with the list `L`**. -/
noncomputable def ppOA5L (A : PPForger5 n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) (L : List (Secs π F)) : OracleComp (QH5 n π F G M) Bool := do
  let cs ← hChal S e (π := π) (M := M) a k
  ppBody5L S e A ω a L (hbOf S e a k fun i => cs.getD i 0)

end game

end Frost.Fig5.PedPoP
