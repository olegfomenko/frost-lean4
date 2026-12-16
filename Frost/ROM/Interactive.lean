import Frost.DKG.Party
import Frost.Shamir.Lagrange
import VCVio.OracleComp.QueryTracking.CachingOracle
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
  # FROST-Interactive and its EUF-CMA game in the query-based random-oracle model (R5)

  KG20 proves Theorem 1 for **FROST-Interactive** (App. A.2, Figs. 4–5), the variant whose binding
  values come from one-time VRF keys: `ρᵢ = aᵢⱼ + bᵢⱼ · H_ρ(m, B)`. This module defines that
  protocol, the honest participant's state machine, and the unforgeability game in which the
  forger controls every other participant and the signature aggregator, all as VCVio oracle
  computations over one lazily sampled random oracle.

  **Model** (PLAN-ROM.md, "Theorem 1 design"):
  * `n = t = d + 1` participants; participant `h` is honest and the forger controls the other
    `d` (KG20 App. A.1: "without loss of generality … F controls t − 1 participants" and "we let
    n = t"). The signing set is therefore everyone, and every signing session involves `h`.
  * One random oracle on the tagged domain `HDom`: the KeyGen proof hash `H(i, Φ, φ, R)`, the
    binding hash `H_ρ(m, B)`, the signature hash `H₂(R, Y, m)`, the preprocessing commitment hash
    `H₃` on a batch of nonce tuples and on the round-1 values, and `H₄(i, Φ)`. KG20 uses `H₃` on two
    input shapes; they are tagged apart here.
  * The forger is **deterministic** and **stage-structured** (`Forger`): its state is explicit,
    and each stage makes random-oracle queries. Stages: KeyGen round 1 and round 2 (rushing),
    a main step choosing the next interaction, and the two preprocessing rounds (rushing;
    serial, as KG20 requires). It takes at most `q` main steps.
  * Forger outputs indexed by participant carry a dummy entry at `h`, which the game ignores.
  * Signing round 1 uses the next available commitment tuple of every participant. In Fig. 5 the
    aggregator chooses `B`, and the honest participant aborts unless every entry is that
    participant's next available tuple; an aborted request changes nothing, so only the valid
    `B` is offered. Messages are not validated (KG20's message check is an application policy).
  * A failed check makes the honest participant abort: in KeyGen the game ends; in
    preprocessing the batch is discarded; in signing the session is closed.

  The forger wins (`realGame`) when KeyGen succeeded, its message was never submitted to signing
  round 1, and `z • g = R + H₂(R, Y, m) • Y`.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}

/-! ## Protocol data -/

/-- A participant's public preprocessing tuple `(Dᵢⱼ, Eᵢⱼ, Aᵢⱼ, Bᵢⱼ)` (Fig. 4, step 1.a). -/
structure PubTuple (G : Type) where
  /-- Hiding nonce commitment `D = d • g`. -/
  D : G
  /-- Binding nonce commitment `E = e • g`. -/
  E : G
  /-- One-time VRF key commitment `A = a • g`. -/
  A : G
  /-- One-time VRF key commitment `B = b • g`. -/
  B : G
  deriving DecidableEq

/-- The value `Kᵢⱼ = (Dᵢⱼ, Eᵢⱼ, Aᵢⱼ, Bᵢⱼ, R_aᵢⱼ, R_bᵢⱼ)` hashed in preprocessing round 1
(Fig. 4, step 1.c). -/
structure KTuple (G : Type) where
  /-- The public tuple. -/
  pub : PubTuple G
  /-- Proof commitment for `a`. -/
  Ra : G
  /-- Proof commitment for `b`. -/
  Rb : G
  deriving DecidableEq

/-- The tagged random-oracle domain. -/
inductive HDom (d π : ℕ) (F G Ctx M : Type)
  /-- KeyGen proof of knowledge `H(i, Φ, φ, R)` (Fig. 1). -/
  | kg (i : Fin (d + 1)) (ctx : Ctx) (φ R : G)
  /-- Binding hash `H_ρ(m, B)` (Fig. 5), with `B` listing every participant's `(D, E)`. -/
  | rho (m : M) (B : Fin (d + 1) → G × G)
  /-- Signature challenge `H₂(R, Y, m)`. -/
  | two (R Y : G) (m : M)
  /-- `H₃` on one participant's batch `(Kᵢ₁, …, Kᵢπ)` (Fig. 4, round 1 step 2). -/
  | three (K : Fin π → KTuple G)
  /-- `H₃` on the round-1 values `(K₁, …, Kₙ)` (Fig. 4, round 2 step 1.a). -/
  | phi (Ks : Fin (d + 1) → F)
  /-- `H₄(i, Φ)` (Fig. 4, round 2 step 1.a). -/
  | four (i : Fin (d + 1)) (Φ : F)
  deriving DecidableEq

/-- The random oracle. -/
abbrev HSpec (d π : ℕ) (F G Ctx M : Type) := HDom d π F G Ctx M →ₒ F

/-- The signing set's commitment list `B = ⟨(i, Dᵢ, Eᵢ)⟩` from every participant's tuple. -/
def commitList (pub : Fin (d + 1) → PubTuple G) : Fin (d + 1) → G × G :=
  fun i => ((pub i).D, (pub i).E)

/-- The group commitment `R = ∑ᵢ (Dᵢ + ρᵢ • Eᵢ)`. -/
def groupCommit (pub : Fin (d + 1) → PubTuple G) (ρ : Fin (d + 1) → F) : G :=
  ∑ i, ((pub i).D + ρ i • (pub i).E)

/-- The VRF check `ρ • g = A + h • B` (Fig. 5, round 2 step 2). -/
def RhoOk (g : G) (p : PubTuple G) (hρ ρ : F) : Prop :=
  ρ • g = p.A + hρ • p.B

instance [DecidableEq G] (g : G) (p : PubTuple G) (hρ ρ : F) : Decidable (RhoOk g p hρ ρ) :=
  inferInstanceAs (Decidable (_ = _))

/-- The tuple recomputed by a verifier from `Lᵢⱼ` and `Jᵢⱼ = (μ_a, μ_b)` with challenge `c`
(Fig. 4, round 2 step 3.b). -/
def recompute (g : G) (p : PubTuple G) (μ : F × F) (c : F) : KTuple G :=
  ⟨p, μ.1 • g - c • p.A, μ.2 • g - c • p.B⟩

/-! ## The honest participant -/

/-- The honest participant's secrets for one preprocessed tuple. -/
structure NonceSecrets (F : Type) where
  /-- Hiding nonce. -/
  d : F
  /-- Binding nonce. -/
  e : F
  /-- VRF key. -/
  a : F
  /-- VRF key. -/
  b : F
  /-- Analysis only (never read by the real game): the simulator's response offset `z̄`. -/
  zbar : F
  /-- Analysis only (never read by the real game): the simulator's effective challenge `c̄`. -/
  cbar : F

/-- The honest participant's public tuple for its secrets. -/
def NonceSecrets.pub (g : G) (s : NonceSecrets F) : PubTuple G :=
  ⟨s.d • g, s.e • g, s.a • g, s.b • g⟩

/-- A usable preprocessed tuple: the honest secrets and every participant's public tuple. -/
structure Slot (d : ℕ) (F G : Type) where
  /-- The honest participant's secrets. -/
  sec : NonceSecrets F
  /-- Every participant's public tuple (the honest entry is `sec.pub g`). -/
  pub : Fin (d + 1) → PubTuple G

/-- A preprocessing batch between round 1 and the verification of round 2. -/
structure Pending (d π : ℕ) (F G : Type) where
  /-- The honest secrets of the batch. -/
  sec : Fin π → NonceSecrets F
  /-- The honest proof nonces `(k_a, k_b)`. -/
  k : Fin π → F × F
  /-- The honest public tuples of the batch. -/
  hpub : Fin π → PubTuple G
  /-- The round-1 values of all participants (set at round 2). -/
  Ks : Fin (d + 1) → F
  /-- `Φ = H₃(K₁, …, Kₙ)` (set at round 2). -/
  Φ : F

/-- A signing session opened by round 1. -/
structure Session (F M : Type) where
  /-- The message. -/
  m : M
  /-- The tuple used. -/
  slot : ℕ
  /-- `H_ρ(m, B)`. -/
  hρ : F
  /-- Still open (round 2 not yet answered or aborted). -/
  isOpen : Bool

/-- The honest participant's state (everything but the random-oracle cache). -/
structure HState (d π : ℕ) (F G M : Type) where
  /-- The honest KeyGen polynomial. -/
  coeffs : Fin (d + 1) → F
  /-- All KeyGen broadcasts (honest entry included), set at KeyGen round 2. -/
  bcast : Fin (d + 1) → Round1Msg (d + 1) F G
  /-- KeyGen finished without abort. -/
  ready : Bool
  /-- The honest long-lived signing share `sₕ`. -/
  share : F
  /-- The group public key `Y`. -/
  Y : G
  /-- The honest verification share `Yₕ`, computed from the commitments. -/
  Yh : G
  /-- The preprocessing batch in progress. -/
  pend : Option (Pending d π F G)
  /-- The usable tuples, in order. -/
  slots : List (Slot d F G)
  /-- The next available tuple. -/
  next : ℕ
  /-- The signing sessions, indexed by their position. -/
  sessions : List (Session F M)
  /-- Messages submitted to signing round 1. -/
  signed : List M

/-- The initial honest state. -/
def HState.init : HState d π F G M where
  coeffs := fun _ => 0
  bcast := fun _ => ⟨fun _ => 0, ⟨0, 0⟩⟩
  ready := false
  share := 0
  Y := 0
  Yh := 0
  pend := none
  slots := []
  next := 0
  sessions := []
  signed := []

/-! ## Game interactions -/

/-- The forger's interactions with the honest participant and the game. -/
inductive GQuery (d π : ℕ) (F G M : Type)
  /-- KeyGen round 1: the honest broadcast. -/
  | kg1
  /-- KeyGen round 1 verification of the corrupted broadcasts; returns the honest shares. -/
  | kg2 (bc : Fin (d + 1) → Round1Msg (d + 1) F G)
  /-- KeyGen round 2: the corrupted shares sent to the honest participant. -/
  | kg3 (sh : Fin (d + 1) → F)
  /-- Preprocessing round 1: the honest `Kₕ`. -/
  | prep1
  /-- Preprocessing round 2: the corrupted `Kₗ`; returns the honest `(Lₕ, Jₕ)`. -/
  | prep2 (Ks : Fin (d + 1) → F)
  /-- Preprocessing verification of the corrupted `(Lₗ, Jₗ)`. -/
  | prep3 (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
  /-- Signing round 1 on message `m`; returns `ρₕ`. -/
  | sign1 (m : M)
  /-- Signing round 2 of session `sid` with the corrupted `ρₗ`; returns `zₕ`. -/
  | sign2 (sid : ℕ) (ρ : Fin (d + 1) → F)
  /-- The forgery `(m, (R, z))`; returns whether the forger wins. -/
  | final (m : M) (R : G) (z : F)

/-- The answer type of each interaction. -/
@[reducible] def GQuery.Range : GQuery d π F G M → Type
  | .kg1 => Round1Msg (d + 1) F G
  | .kg2 _ => Option (Fin (d + 1) → F)
  | .kg3 _ => Bool
  | .prep1 => F
  | .prep2 _ => (Fin π → PubTuple G) × (Fin π → F × F)
  | .prep3 _ => Bool
  | .sign1 _ => Option F
  | .sign2 _ _ => Option F
  | .final _ _ _ => Bool

/-- The game oracle. -/
abbrev GSpec (d π : ℕ) (F G M : Type) : OracleSpec (GQuery d π F G M) :=
  OracleSpec.ofFn GQuery.Range

/-- All oracles available to the forger's composed run. -/
abbrev Spec (d π : ℕ) (F G Ctx M : Type) := HSpec d π F G Ctx M + GSpec d π F G M

/-! ## The forger -/

/-- What the forger asks for at a main step. -/
inductive Req (d : ℕ) (F G M : Type)
  /-- Run a preprocessing batch. -/
  | prep
  /-- Signing round 1 on `m`. -/
  | sign1 (m : M)
  /-- Signing round 2 of session `sid`, with the corrupted participants' `ρ`. -/
  | sign2 (sid : ℕ) (ρ : Fin (d + 1) → F)
  /-- Output the forgery `(m, (R, z))` and stop. -/
  | forge (m : M) (R : G) (z : F)

/-- What the forger learns before a main step. -/
inductive Resp (F : Type)
  /-- KeyGen finished. -/
  | start
  /-- A preprocessing batch finished (`true`) or was discarded. -/
  | prepDone (ok : Bool)
  /-- The honest `ρₕ` (or an abort). -/
  | rho (ρ : Option F)
  /-- The honest `zₕ` (or an abort). -/
  | resp (z : Option F)

/-- A deterministic, stage-structured forger with random-oracle access in every stage. -/
structure Forger (d π : ℕ) (F G Ctx M : Type) [Field F] [AddCommGroup G] [Module F G] where
  /-- The forger's state. -/
  St : Type
  /-- KeyGen round 1 (rushing): from the honest broadcast, the corrupted broadcasts. -/
  kg1 : Round1Msg (d + 1) F G →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → Round1Msg (d + 1) F G))
  /-- KeyGen round 2: from the honest shares, the corrupted shares sent to `h`. -/
  kg2 : St → (Fin (d + 1) → F) → OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → F))
  /-- A main step: the next request. -/
  next : St → Resp F → OracleComp (HSpec d π F G Ctx M) (St × Req d F G M)
  /-- Preprocessing round 1 (rushing): from the honest `Kₕ`, the corrupted `Kₗ`. -/
  prep1 : St → F → OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → F))
  /-- Preprocessing round 2 (rushing): from the honest `(Lₕ, Jₕ)`, the corrupted `(Lₗ, Jₗ)`. -/
  prep2 : St → (Fin π → PubTuple G) × (Fin π → F × F) →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)))
  /-- The number of main steps. -/
  q : ℕ

/-- A query to the game oracle. -/
def gq (x : GQuery d π F G M) : OracleComp (Spec d π F G Ctx M) (GQuery.Range x) :=
  liftM ((Spec d π F G Ctx M).query (Sum.inr x))

/-- A forger stage, lifted into the composed run. -/
def liftH {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    OracleComp (Spec d π F G Ctx M) α :=
  liftComp oa (Spec d π F G Ctx M)

variable (A : Forger d π F G Ctx M)

/-- The main loop: at most `k` more steps. -/
def Forger.loop : ℕ → A.St → Resp F → OracleComp (Spec d π F G Ctx M) Bool
  | 0, _, _ => pure false
  | k + 1, σ, r => do
    let (σ, req) ← liftH (A.next σ r)
    match req with
    | .prep => do
      let Kh ← gq (Ctx := Ctx) (GQuery.prep1 (d := d) (π := π) (G := G) (M := M))
      let (σ, Ks) ← liftH (A.prep1 σ Kh)
      let LJh ← gq (Ctx := Ctx) (GQuery.prep2 (π := π) (G := G) (M := M) Ks)
      let (σ, LJ) ← liftH (A.prep2 σ LJh)
      let ok ← gq (Ctx := Ctx) (GQuery.prep3 (F := F) (M := M) LJ)
      Forger.loop k σ (.prepDone ok)
    | .sign1 m => do
      let ρ ← gq (Ctx := Ctx) (GQuery.sign1 (d := d) (π := π) (F := F) (G := G) m)
      Forger.loop k σ (.rho ρ)
    | .sign2 sid ρ => do
      let z ← gq (Ctx := Ctx) (GQuery.sign2 (π := π) (G := G) (M := M) sid ρ)
      Forger.loop k σ (.resp z)
    | .forge m R z => gq (Ctx := Ctx) (GQuery.final (d := d) (π := π) m R z)

/-- **The forger's composed run**: KeyGen, then at most `q` main steps; every interaction with
the honest participant is a query to the game oracle. Returns whether the forger won. -/
def Forger.toComp : OracleComp (Spec d π F G Ctx M) Bool := do
  let hb ← gq (Ctx := Ctx) (GQuery.kg1 (d := d) (π := π) (F := F) (G := G) (M := M))
  let (σ, bc) ← liftH (A.kg1 hb)
  let sh? ← gq (Ctx := Ctx) (GQuery.kg2 (π := π) (M := M) bc)
  match sh? with
  | none => pure false
  | some sh => do
    let (σ, cs) ← liftH (A.kg2 σ sh)
    let ok ← gq (Ctx := Ctx) (GQuery.kg3 (π := π) (G := G) (M := M) cs)
    if (show Bool from ok) then A.loop A.q σ .start else pure false

/-! ## The honest participant's programs and the game -/

/-- The oracles of the honest participant's programs: uniform sampling and the random oracle. -/
abbrev RSpec (d π : ℕ) (F G Ctx M : Type) := unifSpec + HSpec d π F G Ctx M

section Game

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

/-- A random-oracle query inside a program. -/
def ro (x : HDom d π F G Ctx M) : OracleComp (RSpec d π F G Ctx M) F :=
  liftM ((RSpec d π F G Ctx M).query (Sum.inr x))

/-- A uniform sample inside a program. -/
def samp (α : Type) [SampleableType α] : OracleComp (RSpec d π F G Ctx M) α :=
  liftComp ($ᵗ α) (RSpec d π F G Ctx M)

/-- The participants other than `h`, in index order. -/
def others (h : Fin (d + 1)) : List (Fin (d + 1)) :=
  (List.finRange (d + 1)).filter (· ≠ h)

variable (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1))

/-- The honest participant's Lagrange coefficient `λₕ` over the signing set (everyone). -/
noncomputable def lam : F :=
  lagrangeAtZero Finset.univ S.pt h

/-- KeyGen round 1 for the honest participant (Fig. 1): sample the polynomial and the proof
nonce, query the proof challenge, broadcast. -/
def kg1Prog (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Round1Msg (d + 1) F G × HState d π F G M) := do
  let a ← samp (Fin (d + 1) → F)
  let k ← samp F
  let c ← ro (.kg h S.ctx (a 0 • S.g) (k • S.g))
  let msg : Round1Msg (d + 1) F G := ⟨commit S.g a, ⟨k • S.g, k + a 0 * c⟩⟩
  pure (msg, { s with coeffs := a, bcast := fun _ => msg })

/-- KeyGen round 1, step 5: verify every corrupted proof; on success, store the broadcasts and
release the honest shares (`0` at `h`). -/
def kg2Prog (bc : Fin (d + 1) → Round1Msg (d + 1) F G) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option (Fin (d + 1) → F) × HState d π F G M) := do
  let bc' := Function.update bc h (s.bcast h)
  let ok ← (others h).allM fun l => do
    let c ← ro (.kg l S.ctx ((bc' l).commitment 0) (bc' l).proof.commitment)
    pure (decide ((bc' l).proof.response • S.g =
      (bc' l).proof.commitment + c • (bc' l).commitment 0))
  if ok then
    pure (some fun j => if j = h then 0 else evalCoeffs s.coeffs (S.pt j), { s with bcast := bc' })
  else pure (none, s)

/-- KeyGen round 2: verify the corrupted shares against their commitments; on success, derive
`sₕ`, `Y` and `Yₕ`. -/
def kg3Prog (sh : Fin (d + 1) → F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Bool × HState d π F G M) :=
  let ok := decide (∀ l, l ≠ h → ShareValid S.g (s.bcast l).commitment (S.pt h) (sh l))
  pure (ok, if ok then { s with
      ready := true
      share := evalCoeffs s.coeffs (S.pt h) + ∑ l, (if l = h then 0 else sh l)
      Y := ∑ l, (s.bcast l).commitment 0
      Yh := ∑ l, evalExp (s.bcast l).commitment (S.pt h) } else s)

/-- The honest batch's round-1 hash input. -/
def batchK (pub : Fin π → PubTuple G) (k : Fin π → F × F) : Fin π → KTuple G :=
  fun j => ⟨pub j, (k j).1 • S.g, (k j).2 • S.g⟩

/-- Preprocessing round 1 (Fig. 4): sample the batch and the proof nonces, hash the batch. -/
def prep1Prog (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M) := do
  let r ← samp (Fin π → F × F × F × F)
  let k ← samp (Fin π → F × F)
  let sec : Fin π → NonceSecrets F := fun j => ⟨(r j).1, (r j).2.1, (r j).2.2.1, (r j).2.2.2, 0, 0⟩
  let hpub : Fin π → PubTuple G := fun j => (sec j).pub S.g
  let Kh ← ro (.three (batchK S hpub k))
  pure (Kh, { s with pend := some ⟨sec, k, hpub, fun _ => Kh, 0⟩ })

/-- Preprocessing round 2 (Fig. 4): `Φ = H₃(K₁, …, Kₙ)`, `cₕ = H₄(h, Φ)`, and the honest
`(Lₕ, Jₕ)`. -/
def prep2Prog (Ks : Fin (d + 1) → F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M)
      (((Fin π → PubTuple G) × (Fin π → F × F)) × HState d π F G M) :=
  match s.pend with
  | none => pure ((fun _ => ⟨0, 0, 0, 0⟩, fun _ => (0, 0)), s)
  | some p => do
    let Ks' := Function.update Ks h (p.Ks h)
    let Φ ← ro (.phi Ks')
    let c ← ro (.four h Φ)
    pure ((p.hpub,
      fun j => ((p.k j).1 + (p.sec j).a * c, (p.k j).2 + (p.sec j).b * c)),
      { s with pend := some { p with Ks := Ks', Φ := Φ } })

/-- The corrupted tuples of a batch are in `G*`. -/
def NonZero (L : Fin π → PubTuple G) : Prop :=
  ∀ j, (L j).D ≠ 0 ∧ (L j).E ≠ 0 ∧ (L j).A ≠ 0 ∧ (L j).B ≠ 0

instance (L : Fin π → PubTuple G) : Decidable (NonZero L) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Preprocessing verification (Fig. 4, round 2 steps 3–5): every corrupted tuple is in `G*` and
the recomputed batch hashes to the round-1 value; on success the batch becomes usable. -/
def prep3Prog (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (s : HState d π F G M) : OracleComp (RSpec d π F G Ctx M) (Bool × HState d π F G M) :=
  match s.pend with
  | none => pure (false, s)
  | some p => do
    let ok ← (others h).allM fun l => do
      let c ← ro (.four l p.Φ)
      let K ← ro (.three fun j => recompute S.g ((LJ l).1 j) ((LJ l).2 j) c)
      pure (decide (NonZero (LJ l).1 ∧ K = p.Ks l))
    pure (ok, { s with
      pend := none
      slots := if ok then s.slots ++ List.ofFn (fun j : Fin π =>
        (⟨p.sec j, fun i => if i = h then p.hpub j else (LJ i).1 j⟩ : Slot d F G))
        else s.slots })

/-- Signing round 1 (Fig. 5): take the next available tuple, `ρₕ = a + b · H_ρ(m, B)`. -/
def sign1Prog (m : M) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M) :=
  match s.slots[s.next]? with
  | none => pure (none, s)
  | some sl => do
    let hρ ← ro (.rho m (commitList sl.pub))
    pure (some (sl.sec.a + sl.sec.b * hρ), { s with
      next := s.next + 1
      sessions := s.sessions ++ [⟨m, s.next, hρ, true⟩]
      signed := m :: s.signed })

/-- The session `sid` and its tuple, if both exist. -/
def sessionSlot (s : HState d π F G M) (sid : ℕ) : Option (Session F M × Slot d F G) :=
  s.sessions[sid]?.bind fun ss => (s.slots[ss.slot]?).map fun sl => (ss, sl)

/-- Close session `sid`. -/
def closeSession (s : HState d π F G M) (sid : ℕ) (ss : Session F M) : HState d π F G M :=
  { s with sessions := s.sessions.set sid { ss with isOpen := false } }

/-- Signing round 2 (Fig. 5): check the corrupted `ρₗ`, compute `R` and `c = H₂(R, Y, m)`, and
respond `zₕ = d + e ρₕ + λₕ sₕ c`. The session closes either way. -/
noncomputable def sign2Prog (sid : ℕ) (ρ : Fin (d + 1) → F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M) :=
  match sessionSlot s sid with
  | none => pure (none, s)
  | some (ss, sl) =>
    if ss.isOpen then
      let ρh := sl.sec.a + sl.sec.b * ss.hρ
      if decide (∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)) then do
        let c ← ro (.two (groupCommit sl.pub (Function.update ρ h ρh)) s.Y ss.m)
        pure (some (sl.sec.d + sl.sec.e * ρh + lam S h * s.share * c), closeSession s sid ss)
      else pure (none, closeSession s sid ss)
    else pure (none, s)

/-- The forgery check: KeyGen succeeded, `m` was never signed, and `z • g = R + H₂(R, Y, m) • Y`. -/
def finalProg (m : M) (R : G) (z : F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Bool × HState d π F G M) :=
  if s.ready ∧ m ∉ s.signed then do
    let c ← ro (.two R s.Y m)
    pure (decide (z • S.g = R + c • s.Y), s)
  else pure (false, s)

/-- The honest participant's program for each interaction (KeyGen steps only before KeyGen has
finished, the others only after). -/
noncomputable def realProg (x : GQuery d π F G M) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M) :=
  match x with
  | .kg1 => if s.ready then pure (⟨fun _ => 0, ⟨0, 0⟩⟩, s) else kg1Prog S h s
  | .kg2 bc => if s.ready then pure (none, s) else kg2Prog S h bc s
  | .kg3 sh => if s.ready then pure (false, s) else kg3Prog S h sh s
  | .prep1 => if s.ready then prep1Prog S s else pure ((0 : F), s)
  | .prep2 Ks =>
    if s.ready then prep2Prog h Ks s else pure ((fun _ => ⟨0, 0, 0, 0⟩, fun _ => (0, 0)), s)
  | .prep3 LJ => if s.ready then prep3Prog S h LJ s else pure (false, s)
  | .sign1 m => if s.ready then sign1Prog m s else pure (none, s)
  | .sign2 sid ρ => if s.ready then sign2Prog S h sid ρ s else pure (none, s)
  | .final m R z => finalProg S m R z s

/-- The game state: the random-oracle cache and the honest state. -/
abbrev GState (d π : ℕ) (F G Ctx M : Type) := (HSpec d π F G Ctx M).QueryCache × HState d π F G M

/-- Run an honest program on the game state: the random oracle on the cache (`romImpl`), the
honest state passed through the program. -/
def runProg {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) :
    StateT (GState d π F G Ctx M) ProbComp α := fun st => do
  let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (p st.2)).run st.1
  pure (z.1.1, (z.2, z.1.2))

/-- The forger's random-oracle queries, on the game state. -/
def roImpl : QueryImpl (HSpec d π F G Ctx M) (StateT (GState d π F G Ctx M) ProbComp) :=
  fun x st => do
    let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1
    pure (z.1, (z.2, st.2))

/-- The game handler for a family of honest programs. -/
def gameImpl (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M)) :
    QueryImpl (Spec d π F G Ctx M) (StateT (GState d π F G Ctx M) ProbComp) :=
  (roImpl (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) +
    fun x => runProg (prog x)

/-- **The EUF-CMA game of FROST-Interactive** in the lazy random-oracle model, against the forger
`A` controlling every participant but `h`: the probability of `true` is the forger's advantage. -/
noncomputable def realGame (A : Forger d π F G Ctx M) : ProbComp Bool :=
  (simulateQ (gameImpl (realProg S h)) A.toComp).run' (∅, HState.init)

end Game

end Frost.ROM.Interactive
