import Frost.Plain.Theorem
import Frost.DKG.Party
import Frost.DKG.SimKeyGen

/-!
  # Plain FROST with PedPoP key generation: the unforgeability game, any threshold

  The two-round FROST1 signing protocol (KG20 Figs. 2–3, `ρₗ = H₁(ℓ, m, B)`), with keys from KG20's
  **PedPoP** distributed key generation (Fig. 1) instead of a trusted dealer.

  **Model.**
  * `n` participants, threshold `t = d + 1`; the forger statically corrupts the `d` participants
    `e` and is the signature aggregator; every other participant is honest.
  * One random oracle on the tagged domain `QD`: the KeyGen proof hash `H(i, φ, R)` (left) and the
    signing hashes `H₁`, `H₂` of `PD` (right). KG20's proof hash also takes the context string `Φ`;
    it is a constant of the setup (one KeyGen session), so it is left out of the domain.
  * KeyGen (Fig. 1): every honest participant `i` samples its polynomial `aᵢ` and proof nonce `kᵢ`,
    and broadcasts `(commit aᵢ, (kᵢ • g, kᵢ + aᵢ₀ cᵢ))` with `cᵢ = H(i, aᵢ₀ • g, kᵢ • g)`.
    The forger is rushing: it sees the honest broadcasts, then sends the corrupted ones (`kg1`).
    The honest
    participants check every corrupted proof (proofs of honest participants always pass and are not
    rechecked), send their shares `fᵢ(ℓ)` to the corrupted participants, receive the corrupted
    shares `fₗ(i)` (`kg2`, also rushing) and check them against the commitments (Feldman). A failed
    check ends the game (the forger loses). Otherwise `Y = ∑ₗ φₗ₀` and `sᵢ = ∑ₗ fₗ(i)`.
  * Signing: the forger's `main` stage makes hash queries and preprocessing/signing requests to the
    honest participants, answered as in the trusted-dealer game (`Frost.Plain.signH`) with shares
    `sᵢ` and key `Y`. It wins under the strong condition of `Frost.Plain.Win`: a valid forgery
    `(m, R, z)` such that no honest participant answered a request on `m` with group commitment `R`.
  * The forger has an explicit random tape and explicit state between its stages.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c d π K : ℕ}

/-- The KeyGen proof hash domain `(i, φ, R)`. -/
abbrev KD (n : ℕ) (G : Type) := Fin n × G × G

/-- The joint hash domain: KeyGen proofs, then the signing hashes. -/
abbrev QD (n : ℕ) (G M : Type) := KD n G ⊕ PD n G M

/-- Equality on the joint domain is decidable (instance search does not find it unaided). -/
instance instDecEqQD [DecidableEq G] [DecidableEq M] : DecidableEq (QD n G M) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The random oracle. -/
abbrev QH (n : ℕ) (F G M : Type) := QD n G M →ₒ F

/-- The forger's requests to the honest signers. -/
inductive SQ (n π : ℕ) (F G M : Type)
  /-- Participant `i` publishes its next `π` nonce commitment pairs. -/
  | prep (i : Fin n)
  /-- Participant `i` signs `m` with commitment list `B`. -/
  | sign (i : Fin n) (m : M) (B : CL n G)

/-- The answer type of each request. -/
@[reducible] def SQ.Range : SQ n π F G M → Type
  | .prep _ => Option (Fin π → G × G)
  | .sign _ _ _ => Option F

/-- The honest signers as an oracle. -/
abbrev SGS (n π : ℕ) (F G M : Type) : OracleSpec (SQ n π F G M) := OracleSpec.ofFn SQ.Range

/-- The forger's oracles in the signing phase. -/
abbrev QSp (n π : ℕ) (F G M : Type) := QH n F G M + SGS n π F G M

/-- A PedPoP forger: rushing KeyGen stages, then the signing stage. -/
structure PPForger (n d π : ℕ) (F G M : Type) where
  /-- The random tape. -/
  Tape : Type
  /-- The tape's distribution. -/
  gen : ProbComp Tape
  /-- The forger's state between stages. -/
  St : Type
  /-- KeyGen round 1: from the honest broadcasts, the corrupted broadcasts (other entries
  ignored). -/
  kg1 : Tape → (Fin n → Round1Msg (d + 1) F G) →
    OracleComp (QH n F G M) (St × (Fin n → Round1Msg (d + 1) F G))
  /-- KeyGen round 2: from the honest shares `hs i ℓ = fᵢ(ℓ)` (honest `i`, corrupted `ℓ`), the
  corrupted shares `cs ℓ i = fₗ(i)` (corrupted `ℓ`, honest `i`; other entries ignored). -/
  kg2 : St → (Fin n → Fin n → F) → OracleComp (QH n F G M) (St × (Fin n → Fin n → F))
  /-- The signing phase, ending with a forgery `(m, R, z)`. -/
  main : St → OracleComp (QSp n π F G M) (M × G × F)

section game

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- A KeyGen proof query. -/
def kq (x : KD n G) : OracleComp (QH n F G M) F :=
  liftM (OracleSpec.query (spec := QH n F G M) (.inl x))

/-- A signing hash query. -/
def pq (x : PD n G M) : OracleComp (QH n F G M) F :=
  liftM (OracleSpec.query (spec := QH n F G M) (.inr x))

/-- A signing-hash computation, on the joint oracle. -/
def liftP {α : Type} (oa : OracleComp (PH n F G M) α) : OracleComp (QH n F G M) α :=
  simulateQ (fun x => pq (F := F) x) oa

/-- The corrupted participants, in order. -/
def corrL : List (Fin n) := (List.finRange n).filter (· ∈ corrSet e)

/-- The proof point of participant `l`'s broadcast. -/
def kgPt (bc : Fin n → Round1Msg (d + 1) F G) (l : Fin n) : KD n G :=
  (l, (bc l).commitment 0, (bc l).proof.commitment)

/-- `l`'s proof verifies with challenge `c`. -/
def kgOk (g : G) (bc : Fin n → Round1Msg (d + 1) F G) (l : Fin n) (c : F) : Prop :=
  (bc l).proof.response • g = (bc l).proof.commitment + c • (bc l).commitment 0

instance (g : G) (bc : Fin n → Round1Msg (d + 1) F G) (l : Fin n) (c : F) :
    Decidable (kgOk g bc l c) :=
  inferInstanceAs (Decidable (_ = _))

/-- The honest verification of every corrupted proof (KG20 Fig. 1, round 1 step 5). -/
def kgVerify (bc : Fin n → Round1Msg (d + 1) F G) : OracleComp (QH n F G M) Bool :=
  (corrL e).allM fun l => do
    let c ← kq (M := M) (kgPt bc l)
    pure (decide (kgOk S.g bc l c))

/-- KeyGen round 1 of the forger, then the honest verification. -/
def kgComp (A : PPForger n d π F G M) (ω : A.Tape) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH n F G M) (A.St × (Fin n → Round1Msg (d + 1) F G) × Bool) := do
  let r ← A.kg1 ω hbs
  let ok ← kgVerify S e (M := M) r.2
  pure (r.1, r.2, ok)

/-- The honest shares `fᵢ(pt ℓ)` for the corrupted `ℓ` (`0` elsewhere). -/
def hShares (a : Fin n → Fin (d + 1) → F) : Fin n → Fin n → F :=
  fun i l => if i ∉ corrSet e ∧ l ∈ corrSet e then evalCoeffs (a i) (S.pt l) else 0

/-- Every corrupted share for an honest participant matches its sender's commitment (Fig. 1,
round 2 step 2). -/
def FeldOk (bc : Fin n → Round1Msg (d + 1) F G) (cs : Fin n → Fin n → F) : Prop :=
  ∀ l, l ∈ corrSet e → ∀ i, i ∉ corrSet e → ShareValid S.g (bc l).commitment (S.pt i) (cs l i)

instance (bc : Fin n → Round1Msg (d + 1) F G) (cs : Fin n → Fin n → F) :
    Decidable (FeldOk S e bc cs) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The group key `Y = ∑ₗ φₗ₀` (honest broadcasts `hbs`, corrupted broadcasts `bc`). -/
def keyPP (hbs bc : Fin n → Round1Msg (d + 1) F G) : G :=
  ∑ l, if l ∈ corrSet e then (bc l).commitment 0 else (hbs l).commitment 0

/-- The honest signing shares `sᵢ = ∑ₗ fₗ(pt i)`. -/
def shareOf (a : Fin n → Fin (d + 1) → F) (cs : Fin n → Fin n → F) : Fin n → F :=
  fun i => ∑ l, if l ∈ corrSet e then cs l i else evalCoeffs (a l) (S.pt i)

/-- The signing phase's oracles: hash queries forwarded, the honest signers with shares `s` and
key `Y` (`Frost.Plain.signH`). -/
noncomputable def ppImpl (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (PSt n F G M) (OracleComp (QH n F G M)))
  | .inl x => (liftM (liftM (OracleSpec.query (spec := QH n F G M) x) :
      OracleComp (QH n F G M) F) : StateT (PSt n F G M) (OracleComp (QH n F G M)) F)
  | .inr (.prep i) => fun st => pure (prepH e (π := π) K (cpair S ns) st i)
  | .inr (.sign i m B) => fun st => liftP (signH S e s Y ns i m B st)

/-- The forgery wins against the final state `st`, key `Y` and challenge `c`. -/
def WinPP (st : PSt n F G M) (Y : G) (m : M) (R : G) (z c : F) : Prop :=
  (∀ q ∈ st.recs, ¬ (q.m = m ∧ q.R = R)) ∧ z • S.g = R + c • Y

instance (st : PSt n F G M) (Y : G) (m : M) (R : G) (z c : F) :
    Decidable (WinPP S st Y m R z c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The game after the honest broadcasts `hbs`: KeyGen round 1 and its checks, round 2 and its
checks, then the signing phase and the forgery check. -/
noncomputable def ppBody (A : PPForger n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH n F G M) Bool := do
  let r ← kgComp S e A ω hbs
  if r.2.2 then do
    let r2 ← A.kg2 r.1 (hShares S e a)
    if FeldOk S e r.2.1 r2.2 then do
      let z ← (simulateQ (ppImpl S e (shareOf S e a r2.2) (keyPP e hbs r.2.1) ns)
        (A.main r2.1)).run PSt.init
      let c ← pq (.inr (z.1.2.1, keyPP e hbs r.2.1, z.1.1))
      pure (decide (WinPP S z.2 (keyPP e hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- A placeholder broadcast (for the corrupted participants' entries). -/
def dummyMsg : Round1Msg (d + 1) F G := ⟨fun _ => 0, ⟨0, 0⟩⟩

/-- The honest broadcasts for the polynomials `a`, proof nonces `k` and challenges `c`. -/
def hbOf (a : Fin n → Fin (d + 1) → F) (k c : Fin n → F) : Fin n → Round1Msg (d + 1) F G :=
  fun i => if i ∈ corrSet e then dummyMsg else ⟨commit S.g (a i), ⟨k i • S.g, k i + a i 0 * c i⟩⟩

/-- The honest proof points. -/
def hpt (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (i : Fin n) : KD n G :=
  (i, a i 0 • S.g, k i • S.g)

/-- The honest proof challenges, in participant order (`0` for the corrupted ones). -/
def hChal (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) : OracleComp (QH n F G M) (List F) :=
  (List.finRange n).mapM fun i =>
    if i ∈ corrSet e then pure 0 else kq (M := M) (hpt S a k i)

/-- **A game run** for the tape `ω`, honest polynomials `a`, proof nonces `k` and nonce pairs
`ns` (entries of corrupted participants unused). -/
noncomputable def ppOA (A : PPForger n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) (ns : Fin n → Fin K → F × F) : OracleComp (QH n F G M) Bool := do
  let cs ← hChal S e (M := M) a k
  ppBody S e A ω a ns (hbOf S e a k fun i => cs.getD i 0)

variable [SampleableType F]

/-- **The unforgeability game of plain FROST with PedPoP key generation**, with `K` nonce pairs
per participant and the lazily sampled random oracle. -/
noncomputable def ppGame (A : PPForger n d π F G M) : ProbComp Bool := do
  let ω ← A.gen
  let a ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
  let k ← ($ᵗ (Fin n → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  (simulateQ (QH n F G M).randomOracle (ppOA (K := K) S e A ω a k ns)).run' ∅

end game

end Frost.Plain.PedPoP
