import Frost.Fig5.Over

/-!
  # FROST-Interactive, exact Fig. 5: the intermediate game G2

  G2 runs G0's honest code, but `prep1` draws `Kᵢ` fresh instead of querying `H₃(batch)`, `prep2`
  appends `(batch, Kᵢ)` to a list of programmed batches, and every query of the game's domain is
  answered programmed-first (`valRO`). Read through `f2` (G0's cache = programmed batches, then
  pending batches, then G2's cache), G2 dominates G0 until `bad2`: a batch point (programmed or
  pending) is cached, two batch points collide, or some `nxt i` reaches `π · NB`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- G2's state: G0's honest state, the cache, the programmed batches. -/
abbrev S2 (n π : ℕ) (F G M : Type) :=
  St5 n π F G M × C5 n π F G M × List ((Fin π → KT G) × F)

/-- The pending batches (round 2 not run) with their round-1 values. -/
def pendPts (st : St5 n π F G M) : List ((Fin π → KT G) × F) :=
  (List.finRange n).filterMap fun i => match st.pend i with
    | some p => if p.Φ = none then some (batch5 S p.sec, p.Kh) else none
    | none => none

/-- The batch programmed by `prep2 i` from `st`. -/
def newProg (st : St5 n π F G M) (i : Fin n) : List ((Fin π → KT G) × F) :=
  match st.pend i with
  | some p => if p.Φ = none then [(batch5 S p.sec, p.Kh)] else []
  | none => []

/-- G0's state read from G2's. -/
def f2 (s : S2 n π F G M) : St5 n π F G M × C5 n π F G M :=
  (s.1, ovl s.2.2 (progv (pendPts S s.1)) s.2.1)

/-- **G2's bad event.** -/
def bad2 (NB : ℕ) (s : S2 n π F G M) : Prop :=
  hitC s.2.2 (progv (pendPts S s.1)) s.2.1 ∨ ¬ ((s.2.2 ++ pendPts S s.1).map Prod.fst).Nodup ∨
    ∃ i, π * NB ≤ s.1.nxt i

variable [SampleableType F]

/-- Run an honest program on G2's state, programmed-first. -/
noncomputable def run2 {α : Type}
    (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M)) :
    StateT (S2 n π F G M) ProbComp α := fun s => do
  let z ← (simulateQ (valRO s.2.2) (p s.1)).run s.2.1
  pure (z.1.1, (z.1.2, z.2, s.2.2))

/-- G2's round 1: fresh secrets and a fresh round-1 value. -/
noncomputable def prep1G2 (NB : ℕ) (i : Fin n) : StateT (S2 n π F G M) ProbComp (Option F) :=
  fun s =>
    if i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < π * NB then do
      let sec ← ($ᵗ (Fin π → Sec F) : ProbComp _)
      let Kh ← ($ᵗ F : ProbComp F)
      pure (some Kh, ({ s.1 with
        nxt := Function.update s.1.nxt i (s.1.nxt i + π)
        pend := Function.update s.1.pend i (some ⟨s.1.nxt i, sec, Kh, none, fun _ => 0⟩) },
        s.2.1, s.2.2))
    else pure (none, s)

/-- G2's round 2: G0's round 2, then the batch is programmed. -/
noncomputable def prep2G2 (i : Fin n) (Ks : Fin n → F) :
    StateT (S2 n π F G M) ProbComp (Option ((Fin π → PT G) × (Fin π → F × F))) := fun s => do
  let z ← run2 (prep2G S i Ks) s
  pure (z.1, (z.2.1, z.2.2.1, s.2.2 ++ newProg S s.1 i))

/-- G2 on the honest participants. -/
noncomputable def honest2 (NB : ℕ) (sh : Fin n → F) (Y : G) :
    QueryImpl (G5S n π F G M) (StateT (S2 n π F G M) ProbComp) := fun q =>
  match q with
  | .prep1 i => prep1G2 e (π := π) (M := M) NB i
  | .prep2 i Ks => prep2G2 S i Ks
  | q => run2 (honest5 S e sh Y q).run

/-- **G2 as one handler.** -/
noncomputable def impl2 (NB : ℕ) (sh : Fin n → F) (Y : G) :
    QueryImpl (SF5 n π F G M) (StateT (S2 n π F G M) ProbComp)
  | .inl (.inl x) => run2 fun st => (fun c => (c, st)) <$> hq5 x
  | .inl (.inr q) => honest2 S e NB sh Y q
  | .inr mR => run2 fun st => (fun c => (c, st)) <$> hq5 (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)

end Frost.Fig5
