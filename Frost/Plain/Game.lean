import Frost.Plain.Eager
import Frost.DKG.Party
import Frost.Shamir.Lagrange
import VCVio.OracleComp.SimSemantics.Append

/-!
  # Plain FROST (FROST1) and its unforgeability game, for any threshold

  The two-round FROST signing protocol of KG20 (Figs. 2–3), whose binding factors are
  `ρₗ = H₁(ℓ, m, B)`, called FROST1 by Bellare, Crites, Komlo, Maller, Tessaro and Zhu
  (CRYPTO 2022). Keys come from a **trusted dealer**, the setting of that paper's proof; KG20's
  PedPoP key generation is reduced to this game in `Frost/Plain/PedPoP/`.

  **Model.**
  * `n` participants with public points `pt`, threshold `t = d + 1`. The forger statically
    corrupts the `d = t - 1` participants `e 0, …, e (d-1)` (`e` injective); every other
    participant is honest. The forger is also the signature aggregator.
  * The dealer samples a polynomial `f` of degree `≤ d`; participant `i` gets `sᵢ = f(pt i)`, the
    group key is `Y = f(0) • g`. The forger gets the corrupted shares and every `Yᵢ = sᵢ • g`.
  * One random oracle on the tagged domain `PD`: `H₁(ℓ, m, B)` (left) and `H₂(R, Y, m)` (right).
    A commitment list `B : CL n G` gives `(Dₗ, Eₗ)` for each member `ℓ` of the signing set `S`
    (`B ℓ = some _`) and `none` for the others; the forger chooses `S` per request.
  * Preprocessing: on request `prep i` the honest participant `i` publishes its next `π` nonce
    commitment pairs; it has `K` pairs in all.
  * Signing: on `sign i m B` the honest participant `i` checks that `B i` is one of its published,
    unused pairs and that every listed commitment is non-zero; it computes `ρₗ = H₁(ℓ, m, B)` for
    `ℓ ∈ S`, `R = ∑_{ℓ ∈ S} (Dₗ + ρₗ • Eₗ)`, `c = H₂(R, Y, m)` and answers
    `zᵢ = dⱼ + eⱼ ρᵢ + λᵢ,S sᵢ c`, marking the pair used. It does not check `|S| ≥ t` (answering for
    a smaller set is extra oracle power, so this only helps the forger).
  * **Win condition (strong):** the forgery `(m, R, z)` is valid, `z • g = R + H₂(R, Y, m) • Y`,
    and no honest participant answered a signing request on `m` whose group commitment was `R`.
    This implies KG20's notion (a message never submitted for signing).
  * **Key offset** (`setOff`, an analysis interface used by the PedPoP reduction): before its
    first signing session the forger may fix a known offset `Δ` of the key and offsets `δ i` of the
    honest shares; signing then uses `sᵢ + δ i` and `Y + Δ • g`, and the forgery is checked
    against that key. A forger that never uses it plays the game above.
  * The forger has an explicit random tape. Hash domains are finite (`Fintype G`, `Fintype M`), so
    the analysis can draw the oracle eagerly.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-- A commitment list: `(Dₗ, Eₗ)` for each member of the signing set. -/
abbrev CL (n : ℕ) (G : Type) := Fin n → Option (G × G)

/-- The hash domain: `H₁(ℓ, m, B)` on the left, `H₂(R, Y, m)` on the right. -/
abbrev PD (n : ℕ) (G M : Type) := (Fin n × M × CL n G) ⊕ (G × G × M)

/-- Equality on the hash domain is decidable (instance search does not find it unaided). -/
instance instDecEqPD [DecidableEq G] [DecidableEq M] : DecidableEq (PD n G M) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The random oracle. -/
abbrev PH (n : ℕ) (F G M : Type) := PD n G M →ₒ F

/-- The forger's requests to the honest participants. -/
inductive PQ (n π : ℕ) (F G M : Type)
  /-- Participant `i` publishes its next `π` nonce commitment pairs. -/
  | prep (i : Fin n)
  /-- Participant `i` signs `m` with commitment list `B`. -/
  | sign (i : Fin n) (m : M) (B : CL n G)
  /-- **Key offset** (an interface of the analysis, not a protocol message): before the first
  signing session, fix a known offset `Δ` of the group key and `δ i` of each honest share. Ignored
  once an offset is fixed or a session has been signed. -/
  | setOff (Δ : F) (δ : Fin n → F)

/-- The answer type of each request. -/
@[reducible] def PQ.Range : PQ n π F G M → Type
  | .prep _ => Option (Fin π → G × G)
  | .sign _ _ _ => Option F
  | .setOff _ _ => Unit

/-- The honest participants as an oracle. -/
abbrev PGS (n π : ℕ) (F G M : Type) : OracleSpec (PQ n π F G M) := OracleSpec.ofFn PQ.Range

/-- The forger's oracles. -/
abbrev PSp (n π : ℕ) (F G M : Type) := PH n F G M + PGS n π F G M

/-- A forger with an explicit random tape: from its tape, the corrupted shares (`0` elsewhere),
the group key and the verification shares, a forgery `(m, R, z)`. -/
structure PForger (n π : ℕ) (F G M : Type) where
  /-- The forger's random tape. -/
  Tape : Type
  /-- The tape's distribution. -/
  gen : ProbComp Tape
  /-- The forger's computation, deterministic given the tape. -/
  main : Tape → (Fin n → F) → G → (Fin n → G) → OracleComp (PSp n π F G M) (M × G × F)

/-- A signing session answered by an honest participant. -/
structure Rec (n : ℕ) (F G M : Type) where
  /-- The participant. -/
  i : Fin n
  /-- Its nonce pair used. -/
  j : ℕ
  /-- The message. -/
  m : M
  /-- The commitment list. -/
  B : CL n G
  /-- The binding factor `ρᵢ`. -/
  ρ : F
  /-- The challenge. -/
  c : F
  /-- The response. -/
  z : F
  /-- The share offset in force. -/
  δ : F
  /-- The group commitment. -/
  R : G

/-- The honest participants' state. -/
structure PSt (n : ℕ) (F G M : Type) where
  /-- Number of published nonce pairs of each participant. -/
  pub : Fin n → ℕ
  /-- Used nonce pairs. -/
  used : List (Fin n × ℕ)
  /-- Answered sessions, in order. -/
  recs : List (Rec n F G M)
  /-- The key and share offsets `(Δ, δ)`. -/
  off : F × (Fin n → F)
  /-- The offsets are fixed (set, or a session was signed). -/
  fix : Bool

/-- The initial state. -/
def PSt.init : PSt n F G M := ⟨fun _ => 0, [], [], (0, fun _ => 0), false⟩

/-- The key-offset request. -/
def setOffH (st : PSt n F G M) (Δ : F) (δ : Fin n → F) : PSt n F G M :=
  if st.fix then st else { st with off := (Δ, δ), fix := true }

/-- The result of a game run. -/
structure PRes (n : ℕ) (F G M : Type) where
  /-- Forgery message. -/
  m : M
  /-- Forgery commitment. -/
  R : G
  /-- Forgery response. -/
  z : F
  /-- Final honest state. -/
  st : PSt n F G M
  /-- `H₂(R, Y, m)`. -/
  c : F
  /-- Group key (with the offset). -/
  Y : G

section Game

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The corrupted participants. -/
def corrSet : Finset (Fin n) := Finset.univ.map e

/-- The signing set of a commitment list. -/
def sset (B : CL n G) : Finset (Fin n) := Finset.univ.filter fun l => (B l).isSome

/-- `λᵢ,S` for the signing set of `B`. -/
noncomputable def lamS (B : CL n G) (i : Fin n) : F := lagrangeAtZero (sset B) S.pt i

/-- The `j`-th nonce pair of participant `i`. -/
def nonce (ns : Fin n → Fin K → F × F) (i : Fin n) (j : ℕ) : F × F :=
  if hj : j < K then ns i ⟨j, hj⟩ else (0, 0)

/-- The `j`-th commitment pair of participant `i`. -/
def cpair (ns : Fin n → Fin K → F × F) (i : Fin n) (j : ℕ) : G × G :=
  ((nonce ns i j).1 • S.g, (nonce ns i j).2 • S.g)

/-- The first published, unused pair of `i` whose commitments (given by `cp`) are `B i`. -/
def findPair (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (i : Fin n) (B : CL n G) : Option ℕ :=
  (List.range (st.pub i)).find? fun j => decide ((i, j) ∉ st.used ∧ B i = some (cp i j))

/-- A listed commitment pair is non-zero. -/
def okC (o : Option (G × G)) : Bool :=
  match o with
  | none => true
  | some p => decide (p.1 ≠ 0 ∧ p.2 ≠ 0)

/-- Every listed commitment is non-zero (in `G*`). -/
def NZ (B : CL n G) : Prop := ∀ l, okC (B l) = true

instance (B : CL n G) : Decidable (NZ B) := inferInstanceAs (Decidable (∀ _, _))

/-- The group commitment `R = ∑_{ℓ ∈ S} (Dₗ + ρₗ • Eₗ)`, binding factors listed by participant. -/
def groupR (B : CL n G) (ρs : List F) : G :=
  ∑ l : Fin n, (B l).elim 0 fun p => p.1 + ρs.getD l 0 • p.2

/-- A random-oracle query. -/
def hq (x : PD n G M) : OracleComp (PH n F G M) F :=
  liftM (OracleSpec.query (spec := PH n F G M) x)

/-- The binding factor of `ℓ` (`0` outside the signing set). -/
def rq (m : M) (B : CL n G) (l : Fin n) : OracleComp (PH n F G M) F :=
  if (B l).isSome then hq (.inl (l, m, B)) else pure 0

/-- All binding factors, in participant order. -/
def rhoList (m : M) (B : CL n G) : OracleComp (PH n F G M) (List F) :=
  (List.finRange n).mapM fun l => rq (F := F) m B l

/-- Preprocessing: the honest participant `i` publishes its next `π` pairs. -/
def prepH (K : ℕ) (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (i : Fin n) :
    Option (Fin π → G × G) × PSt n F G M :=
  if i ∉ corrSet e ∧ st.pub i + π ≤ K then
    (some fun k => cp i (st.pub i + k), { st with pub := Function.update st.pub i (st.pub i + π) })
  else (none, st)

/-- Signing by the honest participant `i`, with shares `sh` plus the offset in force. -/
noncomputable def signH (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) (i : Fin n) (m : M)
    (B : CL n G) (st : PSt n F G M) : OracleComp (PH n F G M) (Option F × PSt n F G M) :=
  if i ∈ corrSet e then pure (none, st) else
  match findPair (cpair S ns) st i B with
  | none => pure (none, st)
  | some j =>
    if NZ B then do
      let ρs ← rhoList m B
      let c ← hq (.inr (groupR B ρs, Y + st.off.1 • S.g, m))
      let z := (nonce ns i j).1 + (nonce ns i j).2 * ρs.getD i 0 +
        lamS S B i * (sh i + st.off.2 i) * c
      pure (some z, { st with
        used := (i, j) :: st.used
        recs := st.recs ++ [⟨i, j, m, B, ρs.getD i 0, c, z, st.off.2 i, groupR B ρs⟩]
        fix := true })
    else pure (none, st)

/-- The honest participants' answers. -/
noncomputable def honestImpl (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) :
    QueryImpl (PGS n π F G M) (StateT (PSt n F G M) (OracleComp (PH n F G M))) := fun q =>
  match q with
  | .prep i => fun st => pure (prepH e (π := π) K (cpair S ns) st i)
  | .sign i m B => signH S e sh Y ns i m B
  | .setOff Δ δ => fun st => pure ((), setOffH st Δ δ)

/-- The game's oracles: the forger's hash queries go to the random oracle. -/
noncomputable def gameImpl (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) :
    QueryImpl (PSp n π F G M) (StateT (PSt n F G M) (OracleComp (PH n F G M))) :=
  (fun x => (liftM (hq (n := n) (F := F) (G := G) (M := M) x) :
      StateT (PSt n F G M) (OracleComp (PH n F G M)) F)) +
    honestImpl S e (π := π) (M := M) sh Y ns

/-- The corrupted shares as the forger sees them (`0` for honest participants). -/
def corrupt (sh : Fin n → F) : Fin n → F := fun i => if i ∈ corrSet e then sh i else 0

/-- **A game run** as a random-oracle computation, for the forger's tape `ω`, the shares `sh`, the
group key `Y` and the honest nonce pairs `ns`: the forger runs against the honest participants,
then the game queries `H₂(R, Y', m)` for the forgery, `Y' = Y + Δ • g` the key with the offset. -/
noncomputable def oaGame (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) : OracleComp (PH n F G M) (PRes n F G M) := do
  let z ← (simulateQ (gameImpl S e sh Y ns) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run PSt.init
  let c ← hq (.inr (z.1.2.1, Y + z.2.off.1 • S.g, z.1.1))
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, c, Y + z.2.off.1 • S.g⟩

/-- **The forgery wins** with challenge `v`: it is valid, and no honest participant answered a
signing request on its message with its group commitment. -/
def Win (r : PRes n F G M) (v : F) : Prop :=
  (∀ q ∈ r.st.recs, ¬ (q.m = r.m ∧ q.R = r.R)) ∧ r.z • S.g = r.R + v • r.Y

instance (r : PRes n F G M) (v : F) : Decidable (Win S r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The forgery's hash point. -/
def tgtP (r : PRes n F G M) : PD n G M := .inr (r.R, r.Y, r.m)

variable [SampleableType F] [Fintype G] [Fintype M]

/-- **The unforgeability game of plain FROST** with threshold `d + 1`, the corrupted
participants `e`, and `K` nonce pairs per participant: the dealer's polynomial, the nonces and
the forger's tape are drawn, then the run uses the lazily sampled random oracle. -/
noncomputable def realGame (A : PForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).run' ∅
  pure (decide (Win S r r.c))

end Game

end Frost.Plain
