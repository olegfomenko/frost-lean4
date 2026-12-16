import Frost.ROM.Theorem1DlogFree

/-!
  # Fewer corruptions in KG20's Theorem 1 model: the game with several honest participants

  `Frost.ROM.Interactive.realGame` (Phase 3) has `n = t = d + 1` participants, exactly one of
  them (`h`) honest. This module defines the same game with an arbitrary honest set `H ∋ h`; the
  forger corrupts the `d + 1 − |H|` others.

  **Model.**
  * Every honest participant `i ∈ H` is an independent copy of Phase 3's honest participant: it
    runs `realProg S i` (KeyGen, preprocessing, signing, exactly as in `Frost.ROM.Interactive`) on
    its own state `HState`, with its own random coins, against the one lazily sampled random
    oracle shared by everyone.
  * **The forger controls the network**, as in Phases 5–6: every message between participants,
    honest-to-honest ones included, passes through it, and it chooses what each honest
    participant receives (`… → Fin (d + 1) → …`: first index the recipient). In particular
    honest-to-honest KeyGen shares travel in the clear and honest participants need not agree on
    the broadcasts (KG20 assumes secure channels and a broadcast channel; dropping them only
    strengthens the forger). Outputs of honest participants are returned to the forger indexed
    by participant; entries of corrupted participants are dummies.
  * **Rounds are run in lockstep**, in the order of Phase 3's forger: KeyGen rounds 1 and 2,
    then at most `q` main steps, each a preprocessing batch (both rounds and the verification,
    rushing), a signing round 1 (`sign1 ms`: honest `i` is asked to sign `ms i`, or is skipped),
    a signing round 2 (`sign2 ss`: honest `i` answers session `(ss i).1` with the binding
    factors `(ss i).2`, or is skipped), or the forgery. Within a round the honest participants
    act one after another, `h` first, then the others in index order (`honL`); their programs are
    local, so the order only fixes the order of random-oracle queries.
  * **Win.** The forgery `(m, (R, z))` must verify under `h`'s view of the group key `Y`, `h`
    must have finished KeyGen, and `m` must never have been submitted to `h`'s signing round 1
    (`finalProg S m R z` on `h`'s state, as in Phase 3). The game ends with a loss as soon as `h`
    aborts KeyGen (as in Phase 3). So `h` is the participant whose key is attacked; the theorem
    holds for every `h ∈ H`, and a forgery under any honest participant's key is covered by a
    union bound over `H`.

  With `H = {h}` this is Phase 3's game, up to the forger's interface (values indexed by
  participant).

  **Tape version.** `realGamePT` is the same game with the coins of the honest participants other
  than `h` read from a tape (`TapeP`): their KeyGen coins from `kg`, and the coins of the `b`-th
  preprocessing batch from the `b`-th entry of `batches` (they sample afresh once the list is
  exhausted). It is the bridge to the wrapper reduction, whose wrapper is a deterministic Phase 3
  forger and so gets the coins of the participants it plays from a tape.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Fewer.ROM

open Frost.DKG Frost.ROM.Interactive

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}

/-! ## The forger -/

/-- A preprocessing round-2 message `(L, J)`. -/
abbrev LJT (π : ℕ) (F G : Type) := (Fin π → PubTuple G) × (Fin π → F × F)

/-- What the forger learns before a main step: the outputs of every honest participant for the
previous request (dummies for corrupted participants and for skipped honest ones). -/
inductive RespP (d : ℕ) (F : Type)
  /-- KeyGen finished; the KeyGen round-2 verdict of each honest participant. -/
  | start (ok : Fin (d + 1) → Bool)
  /-- A preprocessing batch finished; each honest participant's verdict. -/
  | prepDone (ok : Fin (d + 1) → Bool)
  /-- Each honest participant's `ρ` (or an abort). -/
  | rho (ρ : Fin (d + 1) → Option F)
  /-- Each honest participant's `z` (or an abort). -/
  | resp (z : Fin (d + 1) → Option F)

/-- What the forger asks for at a main step. -/
inductive ReqP (d : ℕ) (F G M : Type)
  /-- Run a preprocessing batch at every honest participant. -/
  | prep
  /-- Signing round 1: honest `i` signs `m i` (skipped if `none`). -/
  | sign1 (m : Fin (d + 1) → Option M)
  /-- Signing round 2: honest `i` answers session `(s i).1` with the binding factors `(s i).2`
  (skipped if `none`). -/
  | sign2 (s : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F)))
  /-- Output the forgery `(m, (R, z))` and stop. -/
  | forge (m : M) (R : G) (z : F)

/-- A deterministic, stage-structured forger against several honest participants (the Phase 3
`Forger` with every honest-participant value indexed by participant, and every message it
delivers indexed by recipient). -/
structure ForgerP (d π : ℕ) (F G Ctx M : Type) [Field F] [AddCommGroup G] [Module F G] where
  /-- The forger's state. -/
  St : Type
  /-- KeyGen round 1 (rushing): from the honest broadcasts, the broadcasts each honest
  participant receives (`bc i l`: `l`'s broadcast as delivered to `i`). -/
  kg1 : (Fin (d + 1) → Round1Msg (d + 1) F G) →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → Fin (d + 1) → Round1Msg (d + 1) F G))
  /-- KeyGen round 2: from each honest participant's shares (or abort), the shares each honest
  participant receives (`sh i l`: from `l` to `i`). -/
  kg2 : St → (Fin (d + 1) → Option (Fin (d + 1) → F)) →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → Fin (d + 1) → F))
  /-- A main step: the next request. -/
  next : St → RespP d F → OracleComp (HSpec d π F G Ctx M) (St × ReqP d F G M)
  /-- Preprocessing round 1 (rushing): from the honest `K`s, the `K`s each honest participant
  receives. -/
  prep1 : St → (Fin (d + 1) → F) →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → Fin (d + 1) → F))
  /-- Preprocessing round 2 (rushing): from the honest `(L, J)`s, the `(L, J)`s each honest
  participant receives. -/
  prep2 : St → (Fin (d + 1) → LJT π F G) →
    OracleComp (HSpec d π F G Ctx M) (St × (Fin (d + 1) → Fin (d + 1) → LJT π F G))
  /-- The number of main steps. -/
  q : ℕ

/-- **A forger whose every stage makes at most `qA` hash queries.** -/
structure ForgerP.Bounded (A : ForgerP d π F G Ctx M) (qA : ℕ) : Prop where
  /-- KeyGen round 1. -/
  kg1 : ∀ hb, (A.kg1 hb).IsQueryBoundP (fun _ => True) qA
  /-- KeyGen round 2. -/
  kg2 : ∀ σ sh, (A.kg2 σ sh).IsQueryBoundP (fun _ => True) qA
  /-- A main step. -/
  next : ∀ σ r, (A.next σ r).IsQueryBoundP (fun _ => True) qA
  /-- Preprocessing round 1. -/
  prep1 : ∀ σ K, (A.prep1 σ K).IsQueryBoundP (fun _ => True) qA
  /-- Preprocessing round 2. -/
  prep2 : ∀ σ x, (A.prep2 σ x).IsQueryBoundP (fun _ => True) qA

/-! ## Game interactions -/

/-- The forger's interactions with the honest participants (lockstep rounds). -/
inductive GQueryP (d π : ℕ) (F G M : Type)
  | kg1
  | kg2 (bc : Fin (d + 1) → Fin (d + 1) → Round1Msg (d + 1) F G)
  | kg3 (sh : Fin (d + 1) → Fin (d + 1) → F)
  | prep1
  | prep2 (Ks : Fin (d + 1) → Fin (d + 1) → F)
  | prep3 (LJ : Fin (d + 1) → Fin (d + 1) → LJT π F G)
  | sign1 (m : Fin (d + 1) → Option M)
  | sign2 (s : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F)))
  | final (m : M) (R : G) (z : F)

/-- The answer type of each interaction. -/
@[reducible] def GQueryP.Range : GQueryP d π F G M → Type
  | .kg1 => Fin (d + 1) → Round1Msg (d + 1) F G
  | .kg2 _ => Fin (d + 1) → Option (Fin (d + 1) → F)
  | .kg3 _ => Fin (d + 1) → Bool
  | .prep1 => Fin (d + 1) → F
  | .prep2 _ => Fin (d + 1) → LJT π F G
  | .prep3 _ => Fin (d + 1) → Bool
  | .sign1 _ => Fin (d + 1) → Option F
  | .sign2 _ => Fin (d + 1) → Option F
  | .final _ _ _ => Bool

/-- The game oracle. -/
abbrev GSpecP (d π : ℕ) (F G M : Type) : OracleSpec (GQueryP d π F G M) :=
  OracleSpec.ofFn GQueryP.Range

/-- All oracles available to the forger's composed run. -/
abbrev SpecP (d π : ℕ) (F G Ctx M : Type) := HSpec d π F G Ctx M + GSpecP d π F G M

/-- A query to the game oracle. -/
def gqP (x : GQueryP d π F G M) : OracleComp (SpecP d π F G Ctx M) (GQueryP.Range x) :=
  liftM ((SpecP d π F G Ctx M).query (Sum.inr x))

/-- A forger stage, lifted into the composed run. -/
def liftHP {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    OracleComp (SpecP d π F G Ctx M) α :=
  liftComp oa (SpecP d π F G Ctx M)

variable (A : ForgerP d π F G Ctx M)

/-- The main loop: at most `k` more steps. -/
def ForgerP.loop : ℕ → A.St → RespP d F → OracleComp (SpecP d π F G Ctx M) Bool
  | 0, _, _ => pure false
  | k + 1, σ, r => do
    let (σ, req) ← liftHP (A.next σ r)
    match req with
    | .prep => do
      let K ← gqP (Ctx := Ctx) (GQueryP.prep1 (d := d) (π := π) (F := F) (G := G) (M := M))
      let (σ, Ks) ← liftHP (A.prep1 σ K)
      let LJh ← gqP (Ctx := Ctx) (GQueryP.prep2 (π := π) (G := G) (M := M) Ks)
      let (σ, LJ) ← liftHP (A.prep2 σ LJh)
      let ok ← gqP (Ctx := Ctx) (GQueryP.prep3 (F := F) (M := M) LJ)
      ForgerP.loop k σ (.prepDone ok)
    | .sign1 m => do
      let ρ ← gqP (Ctx := Ctx) (GQueryP.sign1 (d := d) (π := π) (F := F) (G := G) m)
      ForgerP.loop k σ (.rho ρ)
    | .sign2 s => do
      let z ← gqP (Ctx := Ctx) (GQueryP.sign2 (π := π) (G := G) (M := M) s)
      ForgerP.loop k σ (.resp z)
    | .forge m R z => gqP (Ctx := Ctx) (GQueryP.final (d := d) (π := π) m R z)

/-- **The forger's composed run** against the honest set with distinguished participant `h`:
KeyGen (the run ends with a loss if `h` aborts), then at most `q` main steps. Returns whether the
forger won. -/
def ForgerP.run (h : Fin (d + 1)) : OracleComp (SpecP d π F G Ctx M) Bool := do
  let hb ← gqP (Ctx := Ctx) (GQueryP.kg1 (d := d) (π := π) (F := F) (G := G) (M := M))
  let (σ, bc) ← liftHP (A.kg1 hb)
  let sh? ← gqP (Ctx := Ctx) (GQueryP.kg2 (π := π) (M := M) bc)
  match sh? h with
  | none => pure false
  | some _ => do
    let (σ, cs) ← liftHP (A.kg2 σ sh?)
    let ok ← gqP (Ctx := Ctx) (GQueryP.kg3 (π := π) (G := G) (M := M) cs)
    if ok h then A.loop A.q σ (.start ok) else pure false

/-! ## The honest participants and the game -/

section Game

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

/-- The honest participants in the order they act within a round: `h`, then the others in index
order. -/
def honL (H : Finset (Fin (d + 1))) (h : Fin (d + 1)) : List (Fin (d + 1)) :=
  h :: (List.finRange (d + 1)).filter fun i => decide (i ∈ H ∧ i ≠ h)

/-- Run the program `p i` of every participant `i` of `L`, in order, each on its own state;
collect the outputs (`dflt` for participants not in `L`). -/
def runAll {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) :
    List (Fin (d + 1)) → (Fin (d + 1) → HState d π F G M) →
      OracleComp (RSpec d π F G Ctx M) ((Fin (d + 1) → β) × (Fin (d + 1) → HState d π F G M))
  | [], hs => pure (fun _ => dflt, hs)
  | i :: L, hs => do
    let z ← p i (hs i)
    let w ← runAll dflt p L (Function.update hs i z.2)
    pure (Function.update w.1 i z.1, w.2)

variable (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))

/-- The dummy KeyGen broadcast. -/
def dummyMsg : Round1Msg (d + 1) F G := ⟨fun _ => 0, ⟨0, 0⟩⟩

/-- The dummy preprocessing round-2 message. -/
def dummyLJ : LJT π F G := (fun _ => ⟨0, 0, 0, 0⟩, fun _ => (0, 0))

/-- The honest participants' programs for one interaction, given the program `kgP i` each runs
for KeyGen round 1 and `prepP i` for preprocessing round 1 (every other program is Phase 3's
`realProg S i`). -/
noncomputable def progWith
    (kgP : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (Round1Msg (d + 1) F G × HState d π F G M))
    (prepP : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M))
    (x : GQueryP d π F G M) (hs : Fin (d + 1) → HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (GQueryP.Range x × (Fin (d + 1) → HState d π F G M)) :=
  match x with
  | .kg1 => runAll dummyMsg kgP (honL H h) hs
  | .kg2 bc => runAll none (fun i s => realProg S i (.kg2 (bc i)) s) (honL H h) hs
  | .kg3 sh => runAll false (fun i s => realProg S i (.kg3 (sh i)) s) (honL H h) hs
  | .prep1 => runAll (0 : F) prepP (honL H h) hs
  | .prep2 Ks => runAll dummyLJ (fun i s => realProg S i (.prep2 (Ks i)) s) (honL H h) hs
  | .prep3 LJ => runAll false (fun i s => realProg S i (.prep3 (LJ i)) s) (honL H h) hs
  | .sign1 m => runAll none (fun i s => match m i with
      | none => pure (none, s)
      | some mi => realProg S i (.sign1 mi) s) (honL H h) hs
  | .sign2 σ => runAll none (fun i s => match σ i with
      | none => pure (none, s)
      | some p => realProg S i (.sign2 p.1 p.2) s) (honL H h) hs
  | .final m R z => do
    let z' ← realProg S h (.final m R z) (hs h)
    pure (z'.1, Function.update hs h z'.2)

/-- **The honest participants' programs**: every honest participant runs Phase 3's `realProg`. -/
noncomputable def progP (x : GQueryP d π F G M) (hs : Fin (d + 1) → HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (GQueryP.Range x × (Fin (d + 1) → HState d π F G M)) :=
  progWith S H h (fun i s => realProg S i .kg1 s) (fun i s => realProg S i .prep1 s) x hs

/-- Run a program on a state carrying the random-oracle cache: the random oracle on the cache
(`romImpl`), the rest of the state passed through the program. -/
def runProgP {σ α : Type} (p : σ → OracleComp (RSpec d π F G Ctx M) (α × σ)) :
    StateT ((HSpec d π F G Ctx M).QueryCache × σ) ProbComp α := fun st => do
  let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (p st.2)).run st.1
  pure (z.1.1, (z.2, z.1.2))

/-- The forger's random-oracle queries, on a state carrying the cache. -/
def roImplP {σ : Type} :
    QueryImpl (HSpec d π F G Ctx M) (StateT ((HSpec d π F G Ctx M).QueryCache × σ) ProbComp) :=
  fun x st => do
    let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1
    pure (z.1, (z.2, st.2))

/-- The game handler for a family of programs on the state `σ`. -/
def gameImplP {σ : Type}
    (prog : (x : GQueryP d π F G M) → σ →
      OracleComp (RSpec d π F G Ctx M) (GQueryP.Range x × σ)) :
    QueryImpl (SpecP d π F G Ctx M) (StateT ((HSpec d π F G Ctx M).QueryCache × σ) ProbComp) :=
  (roImplP (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) (σ := σ)) +
    (fun x => runProgP (prog x) : QueryImpl (GSpecP d π F G M) _)

/-- **The EUF-CMA game of FROST-Interactive with honest set `H`**, against the forger `A`
controlling every participant outside `H` and the network, attacking `h`'s key. -/
noncomputable def realGameP (A : ForgerP d π F G Ctx M) : ProbComp Bool :=
  (simulateQ (gameImplP (progP S H h)) (A.run h)).run' (∅, fun _ => HState.init)

/-! ## The tape version -/

/-- KeyGen round-1 coins: the polynomial and the proof nonce. -/
abbrev KGC (d : ℕ) (F : Type) := (Fin (d + 1) → F) × F

/-- Preprocessing round-1 coins of one batch: the nonces `(d, e, a, b)` and the proof nonces. -/
abbrev BC (π : ℕ) (F : Type) := (Fin π → F × F × F × F) × (Fin π → F × F)

/-- A tape of coins for the honest participants other than `h`. Each coin is used once. -/
structure TapeP (d π : ℕ) (F : Type) where
  /-- KeyGen coins, by participant (`none` once used). -/
  kg : Option (Fin (d + 1) → KGC d F)
  /-- Preprocessing coins, by batch, then by participant (the head is used, then dropped). -/
  batches : List (Fin (d + 1) → BC π F)

/-- KeyGen round 1 with given coins (`kg1Prog` after its two samples). -/
def kg1ProgC (i : Fin (d + 1)) (c : KGC d F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Round1Msg (d + 1) F G × HState d π F G M) := do
  let a := c.1
  let k := c.2
  let ch ← ro (.kg i S.ctx (a 0 • S.g) (k • S.g))
  let msg : Round1Msg (d + 1) F G := ⟨commit S.g a, ⟨k • S.g, k + a 0 * ch⟩⟩
  pure (msg, { s with coeffs := a, bcast := fun _ => msg })

/-- Preprocessing round 1 with given coins (`prep1Prog` after its two samples). -/
def prep1ProgC (c : BC π F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M) := do
  let r := c.1
  let k := c.2
  let sec : Fin π → NonceSecrets F := fun j => ⟨(r j).1, (r j).2.1, (r j).2.2.1, (r j).2.2.2, 0, 0⟩
  let hpub : Fin π → PubTuple G := fun j => (sec j).pub S.g
  let Kh ← ro (.three (batchK S hpub k))
  pure (Kh, { s with pend := some ⟨sec, k, hpub, fun _ => Kh, 0⟩ })

/-- KeyGen round 1 of `realProg`, with given coins. -/
noncomputable def kgProgC (i : Fin (d + 1)) (c : KGC d F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Round1Msg (d + 1) F G × HState d π F G M) :=
  if s.ready then pure (dummyMsg, s) else kg1ProgC S i c s

/-- Preprocessing round 1 of `realProg`, with given coins. -/
noncomputable def prepProgC (c : BC π F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M) :=
  if s.ready then prep1ProgC S c s else pure ((0 : F), s)

/-- **The honest participants' programs, tape version**: as `progP`, but the participants other
than `h` take their KeyGen coins from the tape, and their preprocessing coins from the head of
the batch list; a used coin is removed from the tape, and once the tape has no coin for a round
they sample afresh. -/
noncomputable def progT (x : GQueryP d π F G M)
    (st : (Fin (d + 1) → HState d π F G M) × TapeP d π F) :
    OracleComp (RSpec d π F G Ctx M)
      (GQueryP.Range x × ((Fin (d + 1) → HState d π F G M) × TapeP d π F)) :=
  match x with
  | .kg1 =>
    match st.2.kg with
    | some c =>
      (fun z => (z.1, (z.2, { st.2 with kg := none }))) <$>
        progWith S H h (fun i s => if i = h then realProg S i .kg1 s else kgProgC S i (c i) s)
          (fun i s => realProg S i .prep1 s) .kg1 st.1
    | none => (fun z => (z.1, (z.2, st.2))) <$> progP S H h .kg1 st.1
  | .prep1 =>
    match st.2.batches with
    | b :: bs =>
      (fun z => (z.1, (z.2, { st.2 with batches := bs }))) <$>
        progWith S H h (fun i s => realProg S i .kg1 s)
          (fun i s => if i = h then realProg S i .prep1 s else prepProgC S (b i) s) .prep1 st.1
    | [] => (fun z => (z.1, (z.2, st.2))) <$> progP S H h .prep1 st.1
  | x => (fun z => (z.1, (z.2, st.2))) <$> progP S H h x st.1

/-- **The game with the other honest participants' coins on the tape `τ`.** -/
noncomputable def realGamePT (A : ForgerP d π F G Ctx M) (τ : TapeP d π F) : ProbComp Bool :=
  (simulateQ (gameImplP (progT S H h)) (A.run h)).run' (∅, (fun _ => HState.init, τ))

/-- A uniformly random list of `L` values. -/
def unifList (α : Type) [SampleableType α] : ℕ → ProbComp (List α)
  | 0 => pure []
  | L + 1 => do
    let x ← $ᵗ α
    let xs ← unifList α L
    pure (x :: xs)

/-- **The tape distribution**: uniform KeyGen coins and `L` uniform batches. -/
def tapeDist (L : ℕ) : ProbComp (TapeP d π F) := do
  let kg ← $ᵗ (Fin (d + 1) → KGC d F)
  let bs ← unifList (Fin (d + 1) → BC π F) L
  pure ⟨some kg, bs⟩

end Game

end Frost.Fewer.ROM
