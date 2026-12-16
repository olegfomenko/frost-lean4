import Frost.ROM.DLRed

/-!
  # The forger's run up to its forgery request (R6)

  `toCompF` is the block-form run that stops at the forgery request and returns it; the block-form
  run is `toCompF` followed by the forgery check (`toCompB_eq_F`). The reduction reads the forgery
  off `toCompF`'s result.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] (A : Forger d π F G Ctx M)

/-- The main loop up to the forgery request. -/
def Forger.loopF : ℕ → A.St → Resp F → OracleComp (SpecB d π F G Ctx M A.St) (Option (M × G × F))
  | 0, _, _ => pure none
  | k + 1, σ, r => do
    let (σ, req) ← liftHB A (A.next σ r)
    match req with
    | .prep => do
      let (σ, ok) ← bq A (.prep σ)
      Forger.loopF k σ (.prepDone ok)
    | .sign1 m => do
      let ρ ← gqB (Ctx := Ctx) A (GQuery.sign1 (d := d) (π := π) (F := F) (G := G) m)
      Forger.loopF k σ (.rho ρ)
    | .sign2 sid ρ => do
      let z ← gqB (Ctx := Ctx) A (GQuery.sign2 (π := π) (G := G) (M := M) sid ρ)
      Forger.loopF k σ (.resp z)
    | .forge m R z => pure (some (m, R, z))

/-- The run after the KeyGen block, up to the forgery request. -/
def Forger.restF (p : A.St × Option (Fin (d + 1) → F)) :
    OracleComp (SpecB d π F G Ctx M A.St) (Option (M × G × F)) :=
  match p.2 with
  | none => pure none
  | some sh => do
    let (σ, cs) ← liftHB A (A.kg2 p.1 sh)
    let ok ← gqB (Ctx := Ctx) A (GQuery.kg3 (π := π) (G := G) (M := M) cs)
    if (show Bool from ok) then A.loopF A.q σ .start else pure none

/-- **The run up to the forgery request.** -/
def Forger.toCompF : OracleComp (SpecB d π F G Ctx M A.St) (Option (M × G × F)) :=
  bq A .kg >>= A.restF

/-- The forgery check. -/
def finQ (o : Option (M × G × F)) : OracleComp (SpecB d π F G Ctx M A.St) Bool :=
  match o with
  | none => pure false
  | some (m, R, z) => gqB (Ctx := Ctx) A (GQuery.final (d := d) (π := π) m R z)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem loopB_eq_F : ∀ (k : ℕ) (σ : A.St) (r : Resp F),
    A.loopB k σ r = A.loopF k σ r >>= finQ A
  | 0, σ, r => by simp [Forger.loopB, Forger.loopF, finQ]
  | k + 1, σ, r => by
    simp only [Forger.loopB, Forger.loopF, bind_assoc]
    congr 1; funext p
    rcases p with ⟨σ', req⟩
    cases req with
    | prep => simp only [bind_assoc]; congr 1; funext q; exact loopB_eq_F k _ _
    | sign1 m => simp only [bind_assoc]; congr 1; funext q; exact loopB_eq_F k _ _
    | sign2 sid ρ => simp only [bind_assoc]; congr 1; funext q; exact loopB_eq_F k _ _
    | forge m R z => simp [finQ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem restB_eq_F (p : A.St × Option (Fin (d + 1) → F)) :
    A.restB p = A.restF p >>= finQ A := by
  classical
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => simp [Forger.restB, Forger.restF, finQ]
  | some sh =>
    simp only [Forger.restB, Forger.restF, bind_assoc]
    congr 1; funext p; congr 1; funext ok
    split_ifs
    · exact loopB_eq_F A _ _ _
    · simp [finQ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- The block-form run `toCompB` is the run up to the forgery request, `toCompF`, followed by the
forgery check `finQ`. -/
theorem toCompB_eq_F : A.toCompB = A.toCompF >>= finQ A := by
  classical
  rw [toCompB_eq, Forger.toCompF, bind_assoc]
  congr 1; funext p; exact restB_eq_F A p

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in open scoped Classical in
theorem isQueryBoundP_loopF_polyQ :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F), (A.loopF k σ r).IsQueryBoundP (PolyQ (A := A)) 0
  | 0, σ, r => by simp [Forger.loopF]
  | k + 1, σ, r => by
    simp only [Forger.loopF]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => ?_).mono (by omega)
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [bq, PolyQ]) fun _ _ =>
        isQueryBoundP_loopF_polyQ k _ _).mono (by omega)
    | sign1 m =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun _ _ =>
        isQueryBoundP_loopF_polyQ k _ _).mono (by omega)
    | sign2 sid ρ =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun _ _ =>
        isQueryBoundP_loopF_polyQ k _ _).mono (by omega)
    | forge m R z => simp

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- After the KeyGen block, the run up to the forgery request makes no polynomial-sensitive query
(`PolyQ`): no KeyGen block and no standalone release of the honest shares. -/
theorem isQueryBoundP_restF_polyQ (p : A.St × Option (Fin (d + 1) → F)) :
    (A.restF p).IsQueryBoundP (PolyQ (A := A)) 0 := by
  classical
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => simp [Forger.restF]
  | some sh =>
    simp only [Forger.restF]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun ok _ => ?_).mono
        (by omega)).mono (by omega)
    split_ifs
    · exact isQueryBoundP_loopF_polyQ A _ _ _
    · simp

end Frost.ROM.Interactive
