import Frost.Fig5.InvProof
import Frost.Inter.Lazy
import Frost.Plain.PedPoP.Valid

/-!
  # FROST-Interactive, exact Fig. 5: the OMDL reduction

  The reduction gets `m + 1` challenges: `X` (the group key) and one challenge per honest nonce
  (`d` or `e`) of a fresh honest tuple. It runs the hybrid `G1` itself: it samples the random oracle
  lazily on every point but the honest nonces, and answers a nonce point
  `Hs(i, b, Ks', k, d | e)` by its **position** among the nonce points seen so far (`seedStep`
  over the naturals): the nonce commitment is the challenge at that position. Each completed
  session costs one discrete-log
  query at `D + ρ E + (λ c) • shareG X σ i`. It runs the forger twice (local fork at the forgery's
  `H₂` point), the second run continuing the position assignment of the first, and solves every
  challenge.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter
open Frost.Plain.PedPoP (seedStep runSeed runSeed_pure runSeed_query_bind runSeed_bind)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The reduction's oracles: the lazily sampled points and the discrete-log oracle. -/
abbrev RSp (n π NB : ℕ) (F G M : Type) := CSpecD (Oth n π NB F G M) F G

/-- The position state of the honest nonce points. -/
abbrev PS (n π NB : ℕ) (F : Type) := Frost.ROM.SeedState (DEp n π NB F) ℕ

/-- The challenge at position `t` (challenge `t + 1`; `0` past the end). -/
def chalAt {m : ℕ} (chal : Fin (m + 1) → G) (t : ℕ) : G :=
  if h : t + 1 < m + 1 then chal ⟨t + 1, h⟩ else 0

/-- The logarithm at position `t`. -/
def xsAt {m : ℕ} (xs : Fin (m + 1) → F) (t : ℕ) : F :=
  if h : t + 1 < m + 1 then xs ⟨t + 1, h⟩ else 0

/-- A lazily sampled point. -/
def roR (o : Oth n π NB F G M) : OracleComp (RSp n π NB F G M) F := roD o

/-- The reduction's state. -/
abbrev RSt (n π NB : ℕ) (F G M : Type) := St1 n π NB F G M × PS n π NB F

/-- A point of `Oth`: a hash point of the real game. -/
def oF (x : D5 n π F G M) : Oth n π NB F G M := .inl x
/-- A point of `Oth`: the round-1 value `Hk(i, b)` of batch `b` of participant `i`. -/
def oK (i : Fin n) (b : Fin NB) : Oth n π NB F G M := .inr (.inl (i, b))
/-- A point of `Oth`: a batch secret `Hs(i, b, K, k, c)` other than the two nonces (the VRF keys
and the proof nonces, `c : Fin 4`). -/
def oO (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (c : Fin 4) : Oth n π NB F G M :=
  .inr (.inr (i, b, K, k, c))

/-- The public tuple and proof nonces of a tuple, from its nonce commitments and other secrets. -/
abbrev SecR (F G : Type) := (G × G × F × F) × (F × F)

/-- Its public tuple. -/
def pubR (s : G × G × F × F) : PT G := (s.1, s.2.1, s.2.2.1 • S.g, s.2.2.2 • S.g)

/-- The batch hashed in round 1. -/
def batchR (sec : Fin π → SecR F G) : Fin π → KT G := fun k => ktOf S (pubR S (sec k).1) (sec k).2

/-- A list of tuples as a function. -/
def secFnR (l : List (SecR F G)) : Fin π → SecR F G := fun k => l.getD k ((0, 0, 0, 0), (0, 0))

section red

variable {Lc : ℕ} (chal : Fin (Lc + 1) → G) (σ : Fin d → F)

/-- The batch secrets: positions of the nonces, the other secrets sampled. -/
def secRL (i : Fin n) (b : Fin NB) (K : Fin n → F) :
    List (Fin π) → PS n π NB F → OracleComp (RSp n π NB F G M) (List (SecR F G) × PS n π NB F)
  | [], ss => pure ([], ss)
  | k :: ks, ss => do
    let a ← roR (G := G) (M := M) (oO i b K k 0)
    let b' ← roR (G := G) (M := M) (oO i b K k 1)
    let ka ← roR (G := G) (M := M) (oO i b K k 2)
    let kb ← roR (G := G) (M := M) (oO i b K k 3)
    let r ← secRL i b K ks (seedStep (i, b, K, k, 1) (seedStep (i, b, K, k, 0) ss).2).2
    pure (((chalAt chal (seedStep (i, b, K, k, 0) ss).1,
      chalAt chal (seedStep (i, b, K, k, 1) (seedStep (i, b, K, k, 0) ss).2).1, a, b'), (ka, kb))
      :: r.1, r.2)

/-- A slot's nonce commitments and VRF keys. -/
def secTR (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) (ss : PS n π NB F) :
    OracleComp (RSp n π NB F G M) ((G × G × F × F) × PS n π NB F) := do
  let a ← roR (G := G) (M := M) (oO i t.1 t.2.1 t.2.2 0)
  let b ← roR (G := G) (M := M) (oO i t.1 t.2.1 t.2.2 1)
  pure ((chalAt chal (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).1,
    chalAt chal (seedStep (i, t.1, t.2.1, t.2.2, 1) (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).2).1,
    a, b), (seedStep (i, t.1, t.2.1, t.2.2, 1) (seedStep (i, t.1, t.2.1, t.2.2, 0) ss).2).2)

/-- The answer at a point of the game's domain. -/
def valR (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    OracleComp (RSp n π NB F G M) F :=
  match x with
  | .inr (.inr (.inl Kb)) =>
    match progOf prog Kb with
    | some v => pure v
    | none => roR (oF x)
  | _ => roR (oF x)

/-- The point whose logarithm is the response of `i` with nonce commitments `(D, E)`. -/
noncomputable def ptR (i : Fin n) (D E : G) (B : CL n G) (ρ c : F) : G :=
  D + ρ • E + (lam5 S B i * c) • shareG S e (chal 0) σ i

/-- **The reduction's handler** for one run of the forger. -/
noncomputable def implR (ro : Oth n π NB F G M → OracleComp (RSp n π NB F G M) F) :
    QueryImpl (S5 n π F G M) (StateT (RSt n π NB F G M) (OracleComp (RSp n π NB F G M)))
  | .inl x => fun s => do
    let v ← match x with
      | .inr (.inr (.inl Kb)) =>
        match progOf s.1.prog Kb with
        | some v => pure v
        | none => ro (oF x)
      | _ => ro (oF x)
    pure (v, s)
  | .inr (.prep1 i) => fun s =>
    if h : i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < NB then do
      let Kh ← ro (oK i ⟨s.1.nxt i, h.2.2⟩)
      pure (some Kh, ({ s.1 with
        nxt := Function.update s.1.nxt i (s.1.nxt i + 1)
        pend := Function.update s.1.pend i
          (some ⟨⟨s.1.nxt i, h.2.2⟩, Kh, none, fun _ => 0⟩) }, s.2))
    else pure (none, s)
  | .inr (.prep2 i Ks) => fun s =>
    match s.1.pend i with
    | some p =>
      if p.Φ = none then do
        let z ← secRL chal i p.b (Function.update Ks i p.Kh) (List.finRange π) s.2
        let Φ ← ro (oF (qPhi (Function.update Ks i p.Kh)))
        let c ← ro (oF (qFour i Φ))
        pure (some (fun k => pubR S (secFnR z.1 k).1,
            fun k => ((secFnR z.1 k).2.1 + (secFnR z.1 k).1.2.2.1 * c,
              (secFnR z.1 k).2.2 + (secFnR z.1 k).1.2.2.2 * c)),
          ({ s.1 with
            pend := Function.update s.1.pend i (some { p with
              Φ := some Φ
              Ks := Function.update Ks i p.Kh })
            prog := s.1.prog ++ [(batchR S (secFnR z.1), p.Kh)] }, z.2))
      else pure (none, s)
    | none => pure (none, s)
  | .inr (.prep3 i LJ) => fun s =>
    match s.1.pend i with
    | some p =>
      match p.Φ with
      | some Φ => do
        let ok ← (othersI i).allM fun l => do
          let c ← ro (oF (qFour l Φ))
          let Kl ← (match qThree (n := n) (F := F) (M := M) (fun k => recomp S ((LJ l).1 k)
              ((LJ l).2 k) c) with
            | .inr (.inr (.inl Kb)) =>
              match progOf s.1.prog Kb with
              | some v => pure v
              | none => ro (oF (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c))
            | _ => ro (oF (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)))
          pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))
        let z ← secRL chal i p.b p.Ks (List.finRange π) s.2
        pure (ok, ({ s.1 with
          pend := Function.update s.1.pend i none
          slots := if ok then Function.update s.1.slots i (s.1.slots i ++ List.ofFn fun k =>
            ⟨fun l => if l = i then pubR S (secFnR z.1 k).1 else (LJ l).1 k, (p.b, p.Ks, k)⟩)
            else s.1.slots }, z.2))
      | none => pure (false, s)
    | none => pure (false, s)
  | .inr (.sign1 i m B) => fun s =>
    if i ∈ corrSet e then pure (none, s) else
    match (s.1.slots i)[s.1.next i]? with
    | none => pure (none, s)
    | some sl =>
      if RowOk1 i sl B then do
        let z ← secTR chal i sl.tag s.2
        let hρ ← ro (oF (qRho m B))
        pure (some (z.1.2.2.1 + z.1.2.2.2 * hρ), ({ s.1 with
          next := Function.update s.1.next i (s.1.next i + 1)
          sess := Function.update s.1.sess i (Function.update (s.1.sess i) (s.1.next i)
            (some (m, B, hρ))) }, z.2))
      else pure (none, s)
  | .inr (.sign2 i j ρs) => fun s =>
    match s.1.sess i j, (s.1.slots i)[j]? with
    | some (m, B, hρ), some sl =>
      if Vrf5 S i sl.row B hρ ρs then do
        let w ← secTR chal i sl.tag s.2
        let c ← ro (oF (qTwo (gR5 B (Function.update ρs i (w.1.2.2.1 + w.1.2.2.2 * hρ)))
          (chal 0 + s.1.off.1 • S.g) m))
        let zr ← dlD (D := Oth n π NB F G M)
          (ptR S e chal σ i w.1.1 w.1.2.1 B (w.1.2.2.1 + w.1.2.2.2 * hρ) c)
        pure (some (zr + lam5 S B i * s.1.off.2 i * c), ({ close1 s.1 i j with
          recs := s.1.recs ++ [⟨i, j, m, B, hρ, w.1.2.2.1 + w.1.2.2.2 * hρ, c,
            zr + lam5 S B i * s.1.off.2 i * c, s.1.off.2 i,
            gR5 B (Function.update ρs i (w.1.2.2.1 + w.1.2.2.2 * hρ)), sl.row, sl.tag⟩]
          fix := true }, w.2))
      else pure (none, (close1 s.1 i j, s.2))
    | _, _ => pure (none, s)
  | .inr (.setOff Δ δ) => fun s => pure ((), (setOff1 s.1 Δ δ, s.2))

/-! ### Two runs and the solving -/

/-- The answers with the one at `x` replaced by `c'`. -/
def ovR (x : Oth n π NB F G M) (c' : F) : QueryImpl (RSp n π NB F G M)
    (OracleComp (RSp n π NB F G M))
  | .inl y => if y = x then pure c' else roD y
  | .inr P => dlD P

/-- The record of honest tuple `(i, t)`, if any. -/
def findR5 (L : List (Rec1 n π NB F G M)) (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π) :
    Option (Rec1 n π NB F G M) :=
  L.find? fun r => decide (r.i = i ∧ r.tag = t)

/-- `w = z - λ c (s + δ)` for `log X = y`. -/
noncomputable def wOf5 (y : F) (r : Rec1 n π NB F G M) : F :=
  r.z - lam5 S r.B r.i * r.c * (shareF S e y σ r.i + r.δ)

/-- Solving the nonce at position `t` (`log` the nonce points in order of first appearance, `pos`
their positions), with discrete-log queries. -/
noncomputable def solve5 (y : F) (L₁ L₂ : List (Rec1 n π NB F G M))
    (log : List (DEp n π NB F)) (pos : DEp n π NB F → ℕ) (t : ℕ) :
    OracleComp (RSp n π NB F G M) F :=
  match log[t]? with
  | none => dlD (chalAt chal t)
  | some (i, b, K, k, c) =>
    match findR5 L₁ i (b, K, k), findR5 L₂ i (b, K, k) with
    | none, none => dlD (chalAt chal t)
    | some a, some r =>
      if a.ρ ≠ r.ρ then
        pure (if c = 0 then wOf5 S e σ y a - a.ρ * ((wOf5 S e σ y a - wOf5 S e σ y r) / (a.ρ - r.ρ))
          else (wOf5 S e σ y a - wOf5 S e σ y r) / (a.ρ - r.ρ))
      else do
        let ee ← dlD (chalAt chal (pos (i, b, K, k, 1)))
        pure (if c = 0 then wOf5 S e σ y a - a.ρ * ee else ee)
    | some a, none => do
        let ee ← dlD (chalAt chal (pos (i, b, K, k, 1)))
        pure (if c = 0 then wOf5 S e σ y a - a.ρ * ee else ee)
    | none, some r => do
        let ee ← dlD (chalAt chal (pos (i, b, K, k, 1)))
        pure (if c = 0 then wOf5 S e σ y r - r.ρ * ee else ee)

/-- The answer vector: `y`, then the nonce at each position. -/
def assemble5 (y : F) (sol : ℕ → F) : Fin (Lc + 1) → F := fun idx =>
  if idx.val = 0 then y else sol (idx.val - 1)

/-- **The reduction's computation**: both runs of the forger, then the solving. -/
noncomputable def core5 (A : Forger5 n π F G M) (ω : A.Tape) (c' : F) :
    OracleComp (RSp n π NB F G M) (Fin (Lc + 1) → F) := do
  let z₁ ← (simulateQ (implR S e chal σ roR) (A.main ω (csB e σ) (chal 0)
    (shareG S e (chal 0) σ))).run (St1.init, (∅, List.range Lc, []))
  let x : Oth n π NB F G M := oF (qTwo z₁.1.2.1 (chal 0 + z₁.2.1.off.1 • S.g) z₁.1.1)
  let hx ← roR x
  let z₂ ← simulateQ (ovR x c') ((simulateQ (implR S e chal σ roR) (A.main ω (csB e σ) (chal 0)
    (shareG S e (chal 0) σ))).run (St1.init, z₁.2.2))
  let y := (z₁.1.2.2 - z₂.1.2.2) / (hx - c') - z₁.2.1.off.1
  let sols ← (List.range Lc).mapM fun t =>
    solve5 S e chal σ y z₁.2.1.recs z₂.2.1.recs z₂.2.2.2.2 (fun p => (z₂.2.2.1 p).getD 0) t
  pure (assemble5 y fun t => sols.getD t 0)

end red

variable [SampleableType F]

/-- **The OMDL adversary** with `Lc + 1` challenges: it draws the forger's tape, the corrupted
shares and the second answer, samples every point but the honest nonces lazily, and runs
`core5`. -/
noncomputable def red5 {Lc : ℕ} (A : Forger5 n π F G M) : Frost.Plain.OMDLAdv F G Lc :=
  fun chal => do
  let ω ← liftComp A.gen (OSpec F G)
  let σ ← liftComp ($ᵗ (Fin d → F)) (OSpec F G)
  let c' ← liftComp ($ᵗ F) (OSpec F G)
  (simulateQ (lazyID (D := Oth n π NB F G M) (G := G)) (core5 S e (NB := NB) chal σ A ω c')).run' ∅

end Frost.Fig5
