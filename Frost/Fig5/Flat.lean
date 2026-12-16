import Frost.Fig5.G1Bound
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
  # FROST-Interactive, exact Fig. 5: the games as flat stateful handlers

  Both the exact game G0 (`realGame5`) and the hybrid G1 (eagerly, `Acc (oaS1 s)`) are runs of the
  forger against one handler with state `(honest state, random-oracle cache)` (`impl0`, `implG1`),
  over the forger's oracles plus a final oracle `fin (m, R)` answering `H₂(R, Y', m)` with the
  key `Y'` in force (`oaF`). `realGame5_eq`, `g1_eq`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The forger's oracles and the final `H₂` query. -/
abbrev SF5 (n π : ℕ) (F G M : Type) := S5 n π F G M + ((M × G) →ₒ F)

/-- The forger's oracles inside `SF5`. -/
def embF : QueryImpl (S5 n π F G M) (OracleComp (SF5 n π F G M)) := fun t =>
  liftM (OracleSpec.query (spec := SF5 n π F G M) (.inl t))

/-- The forger's run followed by the final query. -/
def oaF (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    OracleComp (SF5 n π F G M) ((M × G × F) × F) := do
  let r ← simulateQ embF (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))
  let c ← liftM (OracleSpec.query (spec := SF5 n π F G M) (.inr (r.1, r.2.1)))
  pure (r, c)

/-! ## G0 -/

section g0

variable [SampleableType F]

/-- The cache of G0's oracle. -/
abbrev C5 (n π : ℕ) (F G M : Type) := (H5 n π F G M).QueryCache

/-- Run an honest program on G0's state. -/
noncomputable def run0 {α : Type}
    (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M)) :
    StateT (St5 n π F G M × C5 n π F G M) ProbComp α := fun s => do
  let z ← (simulateQ (H5 n π F G M).romImpl (p s.1)).run s.2
  pure (z.1.1, (z.1.2, z.2))

/-- G0 on the forger's oracles. -/
noncomputable def impl0L (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × C5 n π F G M) ProbComp) := fun t =>
  run0 (game5 S e (π := π) (M := M) sh Y t).run

/-- G0's final query. -/
noncomputable def fin0 (Y : G) :
    QueryImpl ((M × G) →ₒ F) (StateT (St5 n π F G M × C5 n π F G M) ProbComp) := fun mR =>
  run0 fun st => (fun c => (c, st)) <$> hq5 (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)

/-- **G0 as one handler.** -/
noncomputable def impl0 (sh : Fin n → F) (Y : G) :
    QueryImpl (SF5 n π F G M) (StateT (St5 n π F G M × C5 n π F G M) ProbComp)
  | .inl t => impl0L (π := π) (M := M) S e sh Y t
  | .inr mR => fin0 S (π := π) (M := M) Y mR

theorem flat0 (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ st c, (simulateQ (H5 n π F G M).romImpl ((simulateQ (game5 S e sh Y) oa).run st)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (impl0L S e sh Y) oa).run (st, c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st c; simp
  | query_bind t k ih =>
    intro st c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have h1 : (impl0L S e sh Y t).run (st, c) = (do
        let z ← (simulateQ (H5 n π F G M).romImpl ((game5 S e sh Y t).run st)).run c
        pure (z.1.1, (z.1.2, z.2))) := rfl
    rw [h1, bind_assoc]
    simp only [pure_bind]
    refine bind_congr fun z => ?_
    exact ih _ _ _

/-- The game's result from a flat run. -/
def res5 (Y : G) (S' : G) (z : ((M × G × F) × F) × (St5 n π F G M × C5 n π F G M)) :
    Res5 n π F G M :=
  ⟨z.1.1.1, z.1.1.2.1, z.1.1.2.2, z.2.1, z.1.2, Y + z.2.1.off.1 • S'⟩

theorem oa5_flat (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    (simulateQ (H5 n π F G M).romImpl (oa5 S e A ω sh Y)).run' ∅ =
      (fun z => res5 Y S.g z) <$> (simulateQ (impl0 S e sh Y) (oaF S e A ω sh Y)).run
        (St5.init, ∅) := by
  unfold oa5 oaF
  rw [StateT.run'_eq]
  simp only [simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query, map_bind, simulateQ_pure, StateT.run_pure]
  have hl : simulateQ (impl0 S e sh Y)
      (simulateQ embF (A.main ω (corrupt e sh) Y fun i => sh i • S.g)) =
      simulateQ (impl0L S e sh Y) (A.main ω (corrupt e sh) Y fun i => sh i • S.g) :=
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
      simp only [embF, simulateQ_spec_query]; rfl) _
  rw [hl, flat0]
  simp only [bind_map_left, map_pure]
  refine bind_congr fun z => ?_
  have h2 : ((impl0 S e sh Y) (Sum.inr (z.1.1, z.1.2.1))).run z.2 =
      (do
        let w ← (simulateQ (H5 n π F G M).romImpl
          (hq5 (qTwo z.1.2.1 (Y + z.2.1.off.1 • S.g) z.1.1))).run z.2.2
        pure (w.1, (z.2.1, w.2))) := by
    change (run0 (fun st => (fun c => (c, st)) <$> hq5 (qTwo z.1.2.1 (Y + st.off.1 • S.g) z.1.1))
      z.2) = _
    unfold run0
    simp [simulateQ_map]
  rw [h2]
  simp only [bind_assoc, pure_bind]
  rfl

/-- **G0 as a flat run.** The success probability of `realGame5` is the probability that the flat
run of `oaF` against the handler `impl0`, from the initial state and the empty cache, ends in a
result `res5` that satisfies `Win5` with the answer of the final query. -/
theorem realGame5_eq [Finite G] [Finite M] (A : Forger5 n π F G M) :
    Pr{let b ← realGame5 S e A}[b = true] =
      Pr{let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _); let ω ← A.gen;
          let z ← (simulateQ (impl0 S e (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
            (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St5.init, ∅)}[
        Win5 S (res5 (f 0 • S.g) S.g z) z.1.2] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  unfold realGame5
  simp only [oa5_flat, bind_map_left]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, decide_eq_true_eq]
  rfl

end g0


/-! ## G1 -/

section g1

variable [SampleableType F]

/-- The cache of G1's oracle. -/
abbrev C1 (n π NB : ℕ) (F G M : Type) := (H1 n π NB F G M).QueryCache

/-- Run a hybrid program on G1's state. -/
noncomputable def run1 {α : Type}
    (p : St1 n π NB F G M → OracleComp (H1 n π NB F G M) (α × St1 n π NB F G M)) :
    StateT (St1 n π NB F G M × C1 n π NB F G M) ProbComp α := fun s => do
  let z ← (simulateQ (H1 n π NB F G M).randomOracle (p s.1)).run s.2
  pure (z.1.1, (z.1.2, z.2))

/-- G1 on the forger's oracles. -/
noncomputable def implG1L (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St1 n π NB F G M × C1 n π NB F G M) ProbComp) := fun t =>
  run1 (game1 S e (NB := NB) sh Y t).run

/-- G1's final query. -/
noncomputable def finG1 (Y : G) :
    QueryImpl ((M × G) →ₒ F) (StateT (St1 n π NB F G M × C1 n π NB F G M) ProbComp) := fun mR =>
  run1 fun st => (fun c => (c, st)) <$> q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1))

/-- **G1 as one handler.** -/
noncomputable def implG1 (sh : Fin n → F) (Y : G) :
    QueryImpl (SF5 n π F G M) (StateT (St1 n π NB F G M × C1 n π NB F G M) ProbComp)
  | .inl t => implG1L S e (NB := NB) sh Y t
  | .inr mR => finG1 S (π := π) (NB := NB) (M := M) Y mR

theorem flat1 (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ st c, (simulateQ (H1 n π NB F G M).randomOracle
        ((simulateQ (game1 S e (NB := NB) sh Y) oa).run st)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implG1L S e (NB := NB) sh Y) oa).run (st, c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st c; simp
  | query_bind t k ih =>
    intro st c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have h1 : (implG1L S e (NB := NB) sh Y t).run (st, c) = (do
        let z ← (simulateQ (H1 n π NB F G M).randomOracle ((game1 S e sh Y t).run st)).run c
        pure (z.1.1, (z.1.2, z.2))) := rfl
    rw [h1, bind_assoc]
    simp only [pure_bind]
    refine bind_congr fun z => ?_
    exact ih _ _ _

/-- The hybrid's result from a flat run. -/
def res1 (Y : G) (S' : G)
    (z : ((M × G × F) × F) × (St1 n π NB F G M × C1 n π NB F G M)) : Res1 n π NB F G M :=
  ⟨z.1.1.1, z.1.1.2.1, z.1.1.2.2, z.2.1, z.1.2, Y + z.2.1.off.1 • S'⟩

theorem oa1_flat (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    (simulateQ (H1 n π NB F G M).randomOracle (oa1 S e (NB := NB) A ω sh Y)).run' ∅ =
      (fun z => res1 Y S.g z) <$> (simulateQ (implG1 S e (NB := NB) sh Y)
        (oaF S e A ω sh Y)).run (St1.init, ∅) := by
  unfold oa1 oaF
  rw [StateT.run'_eq]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind, simulateQ_pure,
    StateT.run_pure]
  have hl : simulateQ (implG1 S e (NB := NB) sh Y)
      (simulateQ embF (A.main ω (corrupt e sh) Y fun i => sh i • S.g)) =
      simulateQ (implG1L S e (NB := NB) sh Y) (A.main ω (corrupt e sh) Y fun i => sh i • S.g) :=
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
      simp only [embF, simulateQ_spec_query]; rfl) _
  rw [hl, flat1]
  simp only [bind_map_left, map_pure]
  refine bind_congr fun z => ?_
  have h2 : ((implG1 S e (NB := NB) sh Y) (Sum.inr (z.1.1, z.1.2.1))).run z.2 =
      (do
        let w ← (simulateQ (H1 n π NB F G M).randomOracle
          (q1 (fwd (qTwo z.1.2.1 (Y + z.2.1.off.1 • S.g) z.1.1)))).run z.2.2
        pure (w.1, (z.2.1, w.2))) := by
    change (run1 (fun st => (fun c => (c, st)) <$>
      q1 (fwd (qTwo z.1.2.1 (Y + st.off.1 • S.g) z.1.1))) z.2) = _
    unfold run1
    simp [simulateQ_map]
  rw [h2, bind_assoc]
  simp only [pure_bind]
  rfl

variable [Fintype F] [Fintype G] [Fintype M]

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
theorem acc_oaS1 (A : Forger5 n π F G M) (s : (Fin (d + 1) → F) × A.Tape)
    (H : D1 n π NB F G M → F) :
    Plain.Acc (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H ↔
      Win1 S (outH H (oaS1 S e (NB := NB) A s)) (outH H (oaS1 S e (NB := NB) A s)).c := by
  unfold Plain.Acc
  have : (outH H (oaS1 S e (NB := NB) A s)).c = H (tgt1 (outH H (oaS1 S e (NB := NB) A s))) := by
    unfold oaS1; rw [oa1_out]; rfl
  rw [this]

/-- **G1's eager acceptance is its flat lazy run's.** -/
theorem g1_eq (A : Forger5 n π F G M) :
    Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)}[
        Plain.Acc (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H] =
      Pr{let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _); let ω ← A.gen;
          let z ← (simulateQ (implG1 S e (NB := NB) (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
            (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St1.init, ∅)}[
        Win1 S (res1 (f 0 • S.g) S.g z) z.1.2] := by
  have e : ∀ f ω, ((($ᵗ (D1 n π NB F G M → F) : ProbComp _) >>= fun H =>
      (pure (Plain.Acc (oaS1 S e (NB := NB) A (f, ω)) tgt1 (Win1 S) H) : ProbComp Prop)) =ᵈ
      ((simulateQ (implG1 S e (NB := NB) (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
        (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St1.init, ∅) >>= fun z =>
        (pure (Win1 S (res1 (f 0 • S.g) S.g z) z.1.2) : ProbComp Prop))) := by
    intro f ω
    have h := (lazy_eq_eager (oaS1 S e (NB := NB) A (f, ω))).bind_left
      (fun r => (pure (Win1 S r r.c) : ProbComp Prop))
    unfold oaS1 at h
    rw [oa1_flat, bind_map_left, bind_map_left] at h
    simp only [acc_oaS1]
    exact h.symm.trans (by rfl)
  have e2 := (EvalDistEq.bind_right ($ᵗ (Fin (d + 1) → F) : ProbComp _) fun f =>
    EvalDistEq.bind_right A.gen fun ω => e f ω).prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at e2 ⊢
  simp only [secS1, bind_assoc, pure_bind]
  exact e2

end g1

end Frost.Fig5
