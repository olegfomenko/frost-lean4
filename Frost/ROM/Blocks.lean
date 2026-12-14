import Frost.ROM.Interactive

/-!
  # The game with forger blocks (R4)

  To rewind the forger, a reduction must run some of the forger's stages itself: KeyGen round 1
  (to extract the corrupted participants' secrets) and each preprocessing batch (to extract their
  VRF keys). This module restates the forger's composed run with those parts as single
  interactions, *blocks*, which carry the forger's state, and shows that a game handler extended by
  the simulation of each block gives the same run (`run_toComp_eq_toCompB`).
-/

open OracleComp OracleSpec

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}

/-- The block interactions, for a forger with state type `St`. -/
inductive BQuery (St : Type)
  /-- KeyGen round 1: the honest broadcast, the forger's round-1 stage, and the honest
  verification of the corrupted proofs. -/
  | kg
  /-- A preprocessing batch, from the forger's state before it. -/
  | prep (σ : St)

/-- The answers of the blocks: the forger's new state, and the honest shares (if the corrupted
proofs were accepted) or whether the batch succeeded. -/
@[reducible] def BQuery.Range (d : ℕ) (F G : Type) {St : Type} : BQuery St → Type
  | .kg => St × Option (Fin (d + 1) → F)
  | .prep _ => St × Bool

/-- The block oracle. -/
abbrev BSpec (d : ℕ) (F G St : Type) : OracleSpec (BQuery St) :=
  OracleSpec.ofFn (BQuery.Range d F G)

/-- All interactions of the block form of the run. -/
abbrev SpecB (d π : ℕ) (F G Ctx M St : Type) :=
  HSpec d π F G Ctx M + (GSpec d π F G M + BSpec d F G St)

variable (A : Forger d π F G Ctx M)

/-- A game query in the block form. -/
def gqB (x : GQuery d π F G M) : OracleComp (SpecB d π F G Ctx M A.St) (GQuery.Range x) :=
  liftM ((SpecB d π F G Ctx M A.St).query (Sum.inr (Sum.inl x)))

/-- A block query. -/
def bq (b : BQuery A.St) : OracleComp (SpecB d π F G Ctx M A.St) (BQuery.Range d F G b) :=
  liftM ((SpecB d π F G Ctx M A.St).query (Sum.inr (Sum.inr b)))

/-- A forger stage in the block form. -/
def liftHB {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    OracleComp (SpecB d π F G Ctx M A.St) α :=
  liftComp oa (SpecB d π F G Ctx M A.St)

/-- KeyGen round 1 as a segment of the original run. -/
def Forger.kgSeg : OracleComp (Spec d π F G Ctx M) (A.St × Option (Fin (d + 1) → F)) := do
  let hb ← gq (Ctx := Ctx) (GQuery.kg1 (d := d) (π := π) (F := F) (G := G) (M := M))
  let (σ, bc) ← liftH (A.kg1 hb)
  let sh? ← gq (Ctx := Ctx) (GQuery.kg2 (π := π) (M := M) bc)
  pure (σ, sh?)

/-- The rest of the original run after the KeyGen block. -/
def Forger.afterKG (p : A.St × Option (Fin (d + 1) → F)) : OracleComp (Spec d π F G Ctx M) Bool :=
  match p.2 with
  | none => pure false
  | some sh => do
    let (σ, cs) ← liftH (A.kg2 p.1 sh)
    let ok ← gq (Ctx := Ctx) (GQuery.kg3 (π := π) (G := G) (M := M) cs)
    if (show Bool from ok) then A.loop A.q σ .start else pure false

/-- A preprocessing batch as a segment of the original run. -/
def Forger.prepSeg (σ : A.St) : OracleComp (Spec d π F G Ctx M) (A.St × Bool) := do
  let Kh ← gq (Ctx := Ctx) (GQuery.prep1 (d := d) (π := π) (G := G) (M := M))
  let (σ, Ks) ← liftH (A.prep1 σ Kh)
  let LJh ← gq (Ctx := Ctx) (GQuery.prep2 (π := π) (G := G) (M := M) Ks)
  let (σ, LJ) ← liftH (A.prep2 σ LJh)
  let ok ← gq (Ctx := Ctx) (GQuery.prep3 (F := F) (M := M) LJ)
  pure (σ, ok)

/-- The main loop in the block form. -/
def Forger.loopB : ℕ → A.St → Resp F → OracleComp (SpecB d π F G Ctx M A.St) Bool
  | 0, _, _ => pure false
  | k + 1, σ, r => do
    let (σ, req) ← liftHB A (A.next σ r)
    match req with
    | .prep => do
      let (σ, ok) ← bq A (.prep σ)
      Forger.loopB k σ (.prepDone ok)
    | .sign1 m => do
      let ρ ← gqB (Ctx := Ctx) A (GQuery.sign1 (d := d) (π := π) (F := F) (G := G) m)
      Forger.loopB k σ (.rho ρ)
    | .sign2 sid ρ => do
      let z ← gqB (Ctx := Ctx) A (GQuery.sign2 (π := π) (G := G) (M := M) sid ρ)
      Forger.loopB k σ (.resp z)
    | .forge m R z => gqB (Ctx := Ctx) A (GQuery.final (d := d) (π := π) m R z)

/-- **The forger's run in block form.** -/
def Forger.toCompB : OracleComp (SpecB d π F G Ctx M A.St) Bool := do
  let (σ, sh?) ← bq A .kg
  match sh? with
  | none => pure false
  | some sh => do
    let (σ, cs) ← liftHB A (A.kg2 σ sh)
    let ok ← gqB (Ctx := Ctx) A (GQuery.kg3 (π := π) (G := G) (M := M) cs)
    if (show Bool from ok) then A.loopB A.q σ .start else pure false

variable {σS : Type}

/-- Extend a game handler to blocks: a block is answered by simulating its segment. -/
def blockImpl (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp)) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT σS ProbComp) := fun t =>
  match t with
  | .inl x => impl (.inl x)
  | .inr (.inl q) => impl (.inr q)
  | .inr (.inr .kg) => simulateQ impl A.kgSeg
  | .inr (.inr (.prep σ)) => simulateQ impl (A.prepSeg σ)

end Frost.ROM.Interactive

namespace Frost.ROM.Interactive

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  (A : Forger d π F G Ctx M) {σS : Type}

theorem simulateQ_liftHB (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp))
    {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    simulateQ (blockImpl A impl) (liftHB A oa) = simulateQ impl (liftH oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftHB, liftH]
  | query_bind t k ih =>
    simp only [liftHB, liftH, liftComp_bind, simulateQ_bind] at ih ⊢
    congr 1
    funext u; exact ih u

theorem simulateQ_gqB (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp))
    (x : GQuery d π F G M) :
    simulateQ (blockImpl A impl) (gqB (Ctx := Ctx) A x) = simulateQ impl (gq (Ctx := Ctx) x) := by
  simp [gqB, gq, blockImpl]

theorem simulateQ_bq_prep (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp))
    (σ : A.St) :
    simulateQ (blockImpl A impl) (bq A (.prep σ)) = simulateQ impl (A.prepSeg σ) := by
  simp [bq, blockImpl]

theorem simulateQ_bq_kg (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp)) :
    simulateQ (blockImpl A impl) (bq A .kg) = simulateQ impl A.kgSeg := by
  simp [bq, blockImpl]

theorem simulateQ_loopB (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp)) :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F),
      simulateQ (blockImpl A impl) (A.loopB k σ r) = simulateQ impl (A.loop k σ r)
  | 0, σ, r => by simp [Forger.loopB, Forger.loop]
  | k + 1, σ, r => by
    simp only [Forger.loopB, Forger.loop, simulateQ_bind, simulateQ_liftHB]
    congr 1; funext p
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      have hseg : ∀ σ'' : A.St, (do
          let Kh ← gq (Ctx := Ctx) (GQuery.prep1 (d := d) (π := π) (G := G) (M := M))
          let (σ, Ks) ← liftH (A.prep1 σ'' Kh)
          let LJh ← gq (Ctx := Ctx) (GQuery.prep2 (π := π) (G := G) (M := M) Ks)
          let (σ, LJ) ← liftH (A.prep2 σ LJh)
          let ok ← gq (Ctx := Ctx) (GQuery.prep3 (F := F) (M := M) LJ)
          A.loop k σ (.prepDone ok)) =
          A.prepSeg σ'' >>= fun p => A.loop k p.1 (.prepDone p.2) := fun σ'' => by
        simp [Forger.prepSeg]
      change simulateQ (blockImpl A impl) (bq A (.prep σ') >>= fun p =>
          A.loopB k p.1 (.prepDone p.2)) = simulateQ impl (_ : OracleComp _ Bool)
      rw [hseg, simulateQ_bind, simulateQ_bind, simulateQ_bq_prep]
      congr 1; funext p
      exact simulateQ_loopB impl k _ _
    | sign1 m =>
      simp only [simulateQ_bind]
      congr 1; funext ρ; exact simulateQ_loopB impl k _ _
    | sign2 sid ρ =>
      simp only [simulateQ_bind]
      congr 1; funext z; exact simulateQ_loopB impl k _ _
    | forge m R z => exact simulateQ_gqB A impl _

/-- **The block form is the same game**: for every handler, simulating the block form with the
handler extended to blocks is simulating the original run. -/
theorem simulateQ_toCompB (impl : QueryImpl (Spec d π F G Ctx M) (StateT σS ProbComp)) :
    simulateQ (blockImpl A impl) A.toCompB = simulateQ impl A.toComp := by
  have hc : A.toComp = A.kgSeg >>= A.afterKG := by
    simp only [Forger.toComp, Forger.kgSeg, bind_assoc, pure_bind, Forger.afterKG]
    congr 1; funext hb; congr 1; funext p; congr 1; funext sh?
    cases sh? <;> rfl
  rw [hc, Forger.toCompB, simulateQ_bind, simulateQ_bind, simulateQ_bq_kg]
  congr 1; funext p
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => rfl
  | some sh =>
    simp only [Forger.afterKG, simulateQ_bind, simulateQ_liftHB]
    congr 1; funext p
    rcases p with ⟨σ', cs⟩
    simp only [simulateQ_bind, simulateQ_gqB]
    congr 1; funext ok
    split_ifs
    · exact simulateQ_loopB A impl _ _ _
    · rfl

end Frost.ROM.Interactive
