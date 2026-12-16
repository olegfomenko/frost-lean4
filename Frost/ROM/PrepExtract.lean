import Frost.ROM.PoKSim
import Frost.ROM.SeedFacts
import Frost.ROM.KGExtract

/-!
  # Extracting the corrupted participants' VRF keys from a preprocessing batch (R4)

  A batch with the honest proof simulated (`prepCompP`) is a random-oracle computation with one
  programming query. Corrupted participant `ℓ`'s batch proof has challenge `cₗ = H₄(ℓ, Φ)` and
  commitment `Kₗ = H₃(recomputed batch)`. The extractor rewinds the batch at `H₄(ℓ, Φ)`
  (`Extract.lean`) and computes, for every tuple `j`, a candidate key from the two responses. It
  **checks** each candidate against the published key, trying the standard special-soundness
  formula `(μ - μ') / (c - c')` and, for a batch copied from the honest one, the adjusted formula
  `(μ - μ') / ((c - c') - (cₕ - cₕ'))`. So the extracted keys are correct by construction
  (`prepSecrets_spec`); `PrepExtractFail.lean` bounds the probability of failure.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- An observation of a batch run. -/
abbrev PObs (d π : ℕ) (F G Ctx M St : Type) := Obs (PrepRes d π F G St) (HDom d π F G Ctx M) F

/-- The recomputed batch point of participant `l` for challenge `c`. -/
def recPt (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (l : Fin (d + 1))
    (c : F) : HDom d π F G Ctx M :=
  .three fun j => recompute S.g ((LJ l).1 j) ((LJ l).2 j) c

/-- The target of `l`'s batch proof: `H₄(l, Φ)`. -/
def prepTgt (l : Fin (d + 1)) (r : PrepRes d π F G A.St) : HDom d π F G Ctx M := .four l r.Φ

/-- `l`'s batch proof is valid in an observation, with challenge `c`. -/
def prepValid (l : Fin (d + 1)) (o : PObs d π F G Ctx M A.St) (c : F) : Prop :=
  o.2.1 (.phi o.1.Ks) = some o.1.Φ ∧ o.2.1 (.four h o.1.Φ) = some o.1.ch ∧
    o.2.1 (recPt (Ctx := Ctx) (M := M) S o.1.LJ l c) = some (o.1.Ks l)

instance (l : Fin (d + 1)) (o : PObs d π F G Ctx M A.St) (c : F) :
    Decidable (prepValid S h A l o c) := by
  unfold prepValid; infer_instance

/-- A checked candidate discrete logarithm of `X` from the response difference `m - m'`: first
with denominator `den`, then with `alt`. -/
def candW (X : G) (m m' den alt : F) : Option F :=
  if ((m - m') / den) • S.g = X then some ((m - m') / den)
  else if ((m - m') / alt) • S.g = X then some ((m - m') / alt) else none

omit [DecidableEq F] [DecidableEq Ctx] [SampleableType F] in
theorem candW_spec {X : G} {m m' den alt w : F} (hw : candW S X m m' den alt = some w) :
    w • S.g = X := by
  unfold candW at hw
  split_ifs at hw with h1 h2
  · cases hw; exact h1
  · cases hw; exact h2

/-- All entries of a finite family are present. -/
def optAll {α : Type} {n : ℕ} (f : Fin n → Option α) : Option (Fin n → α) :=
  if hf : ∀ j, (f j).isSome then some fun j => (f j).get (hf j) else none

theorem optAll_spec {α : Type} {n : ℕ} {f : Fin n → Option α} {g : Fin n → α}
    (h : optAll f = some g) (j : Fin n) : f j = some (g j) := by
  unfold optAll at h
  split_ifs at h with hf
  cases h
  simp

/-- `optAll f` is defined when every entry of `f` is. -/
theorem optAll_isSome {α : Type} {n : ℕ} {f : Fin n → Option α} (hf : ∀ j, (f j).isSome) :
    (optAll f).isSome := by
  simp [optAll, hf]

/-- The keys of corrupted participant `l` from the original run `z` and a rerun `b`. -/
def prepKeys (z b : PObs d π F G Ctx M A.St) (l : Fin (d + 1)) : Option (Fin π → F × F) :=
  let c := (chalOf (prepTgt (Ctx := Ctx) (M := M) A) l z).getD 0
  let c' := (chalOf (prepTgt (Ctx := Ctx) (M := M) A) l b).getD 0
  optAll fun j =>
    match candW S ((z.1.LJ l).1 j).A ((z.1.LJ l).2 j).1 ((b.1.LJ l).2 j).1 (c - c')
        ((c - c') - (z.1.ch - b.1.ch)),
      candW S ((z.1.LJ l).1 j).B ((z.1.LJ l).2 j).2 ((b.1.LJ l).2 j).2 (c - c')
        ((c - c') - (z.1.ch - b.1.ch)) with
    | some a, some b => some (a, b)
    | _, _ => none

omit [DecidableEq F] [DecidableEq M] [DecidableEq Ctx] [SampleableType F] in
theorem prepKeys_spec {z b : PObs d π F G Ctx M A.St} {l : Fin (d + 1)}
    {ks : Fin π → F × F} (hk : prepKeys S A z b l = some ks) (j : Fin π) :
    (ks j).1 • S.g = ((z.1.LJ l).1 j).A ∧ (ks j).2 • S.g = ((z.1.LJ l).1 j).B := by
  classical
  have := optAll_spec hk j
  revert this
  split
  · next a b' ha hb =>
    intro e
    have e' : ks j = (a, b') := (Option.some.inj e).symm
    rw [e']
    exact ⟨candW_spec S ha, candW_spec S hb⟩
  · intro e; cases e

variable (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)

/-- Rewinding for every corrupted participant (none for the honest one). -/
def prepRewind (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ) (u : List F)
    (z : PObs d π F G Ctx M A.St) : ProbComp (List (Option (PObs d π F G Ctx M A.St))) :=
  (List.finRange (d + 1)).mapM fun l =>
    if l = h then pure none else
      extractOne (prepTgt A) (prepValid S h A) (prepCompP S h A σ hpub Kh μh) c₀ Q N l u z

/-- The extracted keys of every corrupted participant, if all succeeded. -/
def prepSecrets (z : PObs d π F G Ctx M A.St) (es : List (Option (PObs d π F G Ctx M A.St))) :
    Option (Fin (d + 1) → Fin π → F × F) :=
  optAll fun l => if l = h then some fun _ => (0, 0) else
    (es[l.1]?).join.bind fun b => prepKeys S A z b l

omit [DecidableEq F] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- **Correctness by construction**: extracted keys are discrete logarithms of the corrupted
participants' published VRF key commitments. -/
theorem prepSecrets_spec {z : PObs d π F G Ctx M A.St}
    {es : List (Option (PObs d π F G Ctx M A.St))} {sec : Fin (d + 1) → Fin π → F × F}
    (hs : prepSecrets S h A z es = some sec) (l : Fin (d + 1)) (hl : l ≠ h) (j : Fin π) :
    (sec l j).1 • S.g = ((z.1.LJ l).1 j).A ∧ (sec l j).2 • S.g = ((z.1.LJ l).1 j).B := by
  classical
  have := optAll_spec hs l
  simp only [hl, ite_false] at this
  obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.1 this
  exact prepKeys_spec S A hb j

/-- **Preprocessing extraction**: the seeded batch run, then rewinding for every corrupted
participant. -/
def prepExtract (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ) :
    ProbComp (PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) := do
  let u ← unifList F Q
  let z ← seedObs <$> (simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])
  let es ← prepRewind S h A σ hpub Kh μh c₀ Q N u z
  pure (z, prepSecrets S h A z es)

end Frost.ROM.Interactive
