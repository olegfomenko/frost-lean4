import Frost.Inter.Theorem
import Frost.Plain.PedPoP.Theorem
import Frost.DKG.Party
import Frost.DKG.SimKeyGen

/-!
  # FROST-Interactive with PedPoP key generation: the unforgeability game, any threshold

  FROST-Interactive (KG20 App. A.2, Figs. 4–5, `Frost.Inter`), with keys from KG20's **PedPoP**
  distributed key generation (Fig. 1) instead of a trusted dealer.

  **Model.**
  * `n` participants, threshold `t = d + 1`; the forger statically corrupts the `d` participants
    `e` and is the signature aggregator; every other participant is honest.
  * One random oracle on the tagged domain `QD`: the KeyGen proof hash `H(i, φ, R)` (left) and the
    signing hashes of `Frost.Inter.IDom` (right). KG20's proof hash also takes the context
    string `Φ`; it is a constant of the setup (one KeyGen session), so it is left out of the
    domain.
  * KeyGen (Fig. 1): every honest participant `i` samples its polynomial `aᵢ` and proof nonce `kᵢ`,
    and broadcasts `(commit aᵢ, (kᵢ • g, kᵢ + aᵢ₀ cᵢ))` with `cᵢ = H(i, aᵢ₀ • g, kᵢ • g)`.
    The forger is rushing: it sees the honest broadcasts, then sends the corrupted ones (`kg1`).
    The honest
    participants check every corrupted proof (proofs of honest participants always pass and are not
    rechecked), send their shares `fᵢ(ℓ)` to the corrupted participants, receive the corrupted
    shares `fₗ(i)` (`kg2`, also rushing) and check them against the commitments (Feldman). A failed
    check ends the game (the forger loses). Otherwise `Y = ∑ₗ φₗ₀` and `sᵢ = ∑ₗ fₗ(i)`.
  * Signing: the forger's `main` stage makes hash queries and preprocessing/signing requests to the
    honest participants, answered as in the trusted-dealer game (`Frost.Inter.honestI`) with shares
    `sᵢ` and key `Y`. It wins under the strong condition of `Frost.Inter.WinI`: a valid forgery
    `(m, R, z)` such that no honest participant completed a session on `m` with group commitment
    `R`.
  * The forger has an explicit random tape and explicit state between its stages.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.Inter
open Frost.Plain.PedPoP (KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c d π K : ℕ}

/-- The joint hash domain: KeyGen proofs, then the signing hashes. -/
abbrev QD (n π : ℕ) (F G M : Type) := KD n G ⊕ IDom n π F G M

/-- Equality on the joint domain is decidable (instance search does not find it unaided). -/
instance instDecEqQD [DecidableEq F] [DecidableEq G] [DecidableEq M] :
    DecidableEq (QD n π F G M) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The random oracle. -/
abbrev QH (n π : ℕ) (F G M : Type) := QD n π F G M →ₒ F

/-- The honest participants' tuple secrets `(d, e, a, b)` and proof nonces. -/
abbrev NK (n K : ℕ) (F : Type) := (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)

/-- The forger's requests to the honest participants (those of `Frost.Inter.IQ` but the key
offset). -/
inductive SQ (n π : ℕ) (F G M : Type)
  | prep1 (i : Fin n)
  | prep2 (i : Fin n) (Ks : Fin n → F)
  | prep3 (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
  | sign1 (i : Fin n) (m : M) (B : CLI n G)
  | sign2 (i : Fin n) (j : ℕ) (ρs : Fin n → F)

/-- The answer type of each request. -/
@[reducible] def SQ.Range : SQ n π F G M → Type
  | .prep1 _ => Option F
  | .prep2 _ _ => Option ((Fin π → PT G) × (Fin π → F × F))
  | .prep3 _ _ => Bool
  | .sign1 _ _ _ => Option F
  | .sign2 _ _ _ => Option F

/-- The honest signers as an oracle. -/
abbrev SGS (n π : ℕ) (F G M : Type) : OracleSpec (SQ n π F G M) := OracleSpec.ofFn SQ.Range

/-- The forger's oracles in the signing phase. -/
abbrev QSp (n π : ℕ) (F G M : Type) := QH n π F G M + SGS n π F G M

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
    OracleComp (QH n π F G M) (St × (Fin n → Round1Msg (d + 1) F G))
  /-- KeyGen round 2: from the honest shares `hs i ℓ = fᵢ(ℓ)` (honest `i`, corrupted `ℓ`), the
  corrupted shares `cs ℓ i = fₗ(i)` (corrupted `ℓ`, honest `i`; other entries ignored). -/
  kg2 : St → (Fin n → Fin n → F) → OracleComp (QH n π F G M) (St × (Fin n → Fin n → F))
  /-- The signing phase, ending with a forgery `(m, R, z)`. -/
  main : St → OracleComp (QSp n π F G M) (M × G × F)

section game

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- A KeyGen proof query. -/
def kq (x : KD n G) : OracleComp (QH n π F G M) F :=
  liftM (OracleSpec.query (spec := QH n π F G M) (.inl x))

/-- A signing hash query. -/
def pq (x : IDom n π F G M) : OracleComp (QH n π F G M) F :=
  liftM (OracleSpec.query (spec := QH n π F G M) (.inr x))

/-- A signing-hash computation, on the joint oracle. -/
def liftP {α : Type} (oa : OracleComp (IH n π F G M) α) : OracleComp (QH n π F G M) α :=
  simulateQ (fun x => pq (F := F) x) oa

/-- The honest verification of every corrupted proof (KG20 Fig. 1, round 1 step 5). -/
def kgVerify (bc : Fin n → Round1Msg (d + 1) F G) : OracleComp (QH n π F G M) Bool :=
  (corrL e).allM fun l => do
    let c ← kq (π := π) (M := M) (kgPt bc l)
    pure (decide (kgOk S.g bc l c))

/-- KeyGen round 1 of the forger, then the honest verification. -/
def kgComp (A : PPForger n d π F G M) (ω : A.Tape) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH n π F G M) (A.St × (Fin n → Round1Msg (d + 1) F G) × Bool) := do
  let r ← A.kg1 ω hbs
  let ok ← kgVerify S e (π := π) (M := M) r.2
  pure (r.1, r.2, ok)

/-- The signing phase's oracles: hash queries forwarded, the honest participants with shares `s`
and key `Y` (`Frost.Inter.honestI`). -/
noncomputable def ppImpl (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (ISt n F G M) (OracleComp (QH n π F G M)))
  | .inl x => (liftM (liftM (OracleSpec.query (spec := QH n π F G M) x) :
      OracleComp (QH n π F G M) F) : StateT (ISt n F G M) (OracleComp (QH n π F G M)) F)
  | .inr (.prep1 i) => fun st => liftP (prep1I S e (π := π) ns ks i st)
  | .inr (.prep2 i Ks) => fun st => liftP (prep2I S (π := π) ns ks i Ks st)
  | .inr (.prep3 i LJ) => fun st => liftP (prep3I S i LJ st)
  | .inr (.sign1 i m B) => fun st => liftP (sign1I S e (π := π) ns i m B st)
  | .inr (.sign2 i j ρs) => fun st => liftP (sign2I S (π := π) s Y ns i j ρs st)

/-- The forgery wins against the final state `st`, key `Y` and challenge `c`. -/
def WinPP (st : ISt n F G M) (Y : G) (m : M) (R : G) (z c : F) : Prop :=
  (∀ q ∈ st.recs, ¬ (q.m = m ∧ q.R = R)) ∧ z • S.g = R + c • Y

instance (st : ISt n F G M) (Y : G) (m : M) (R : G) (z c : F) :
    Decidable (WinPP S st Y m R z c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The game after the honest broadcasts `hbs`: KeyGen round 1 and its checks, round 2 and its
checks, then the signing phase and the forgery check. -/
noncomputable def ppBody (A : PPForger n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (hbs : Fin n → Round1Msg (d + 1) F G) : OracleComp (QH n π F G M) Bool := do
  let r ← kgComp S e A ω hbs
  if r.2.2 then do
    let r2 ← A.kg2 r.1 (hShares S e a)
    if FeldOk S e r.2.1 r2.2 then do
      let z ← (simulateQ (ppImpl S e (shareOf S e a r2.2) (keyPP e hbs r.2.1) ns ks)
        (A.main r2.1)).run ISt.init
      let c ← pq (pTwo z.1.2.1 (keyPP e hbs r.2.1) z.1.1)
      pure (decide (WinPP S z.2 (keyPP e hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- The honest proof challenges, in participant order (`0` for the corrupted ones). -/
def hChal (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) : OracleComp (QH n π F G M) (List F) :=
  (List.finRange n).mapM fun i =>
    if i ∈ corrSet e then pure 0 else kq (π := π) (M := M) (hpt S a k i)

/-- **A game run** for the tape `ω`, honest polynomials `a`, KeyGen proof nonces `k`, honest
tuples `ns` (the secrets `(d, e, a, b)`) and preprocessing proof nonces `ks` (entries of corrupted
participants unused). -/
noncomputable def ppOA (A : PPForger n d π F G M) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) :
    OracleComp (QH n π F G M) Bool := do
  let cs ← hChal S e (π := π) (M := M) a k
  ppBody S e A ω a ns ks (hbOf S e a k fun i => cs.getD i 0)

variable [SampleableType F]

/-- **The unforgeability game of FROST-Interactive with PedPoP key generation**, with `K` tuples
per participant and the lazily sampled random oracle. -/
noncomputable def ppGame (A : PPForger n d π F G M) : ProbComp Bool := do
  let ω ← A.gen
  let a ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
  let k ← ($ᵗ (Fin n → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
  let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  (simulateQ (QH n π F G M).randomOracle (ppOA (K := K) S e A ω a k ns ks)).run' ∅

end game

end Frost.Inter.PedPoP
