import Frost.ROM.PoKSim

/-!
  # The simulator with the honest preprocessing proofs simulated (R4, completion plan step 4)

  `simPImpl` is the signing simulator (`simImpl`) on the block form of the run, in which every
  preprocessing batch (after KeyGen) is played with the honest batch proof of knowledge
  **simulated** (`prepCompP`): `Kₕ` and the responses are uniform, and the honest batch point is
  programmed once the challenge is known. A failed programming raises `badP`.

  `sim_le_simP`: every event of the simulator's run is at most the same event, or `badP`, in the
  run of `simPImpl` (domination until bad, from `prepCompP_le_R` for each batch).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M)

/-- Bookkeeping of the analysis games after the signing simulation. -/
structure Aux where
  /-- A preprocessing batch failed to program the honest batch point. -/
  badP : Bool
  /-- The number of handler calls so far. -/
  steps : ℕ

/-- The state of the analysis games: the simulator's state and the bookkeeping. -/
abbrev PState (d π : ℕ) (F G Ctx M : Type) := XState d π F G Ctx M × Aux

/-- Lift a step on the simulator's state, counting it. -/
def liftAux {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α) :
    StateT (PState d π F G Ctx M) ProbComp α := fun st => do
  let z ← m.run st.1
  pure (z.1, (z.2, ⟨st.2.badP, st.2.steps + 1⟩))

/-- The programmed batch block from a simulator state after KeyGen. -/
noncomputable def progBlock (σ : A.St) (st : PState d π F G Ctx M) :
    ProbComp ((A.St × Bool) × PState d π F G Ctx M) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  let z ← (simulateQ lazyP (prepCompP S h A σ (simPub S st.1.1.2.Yh r cb) Kh μ)).run st.1.1.1
  pure ((z.1.σ, z.1.ok), (((z.2, prepUpd h A st.1.1.2 (simSec r cb)
    (simPub S st.1.1.2.Yh r cb) z.1), st.1.2), ⟨st.2.badP || !z.1.fresh, st.2.steps + 1⟩))

/-- **The simulator with simulated honest preprocessing proofs**, on the block form. -/
noncomputable def simPImpl :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (PState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.2.ready then progBlock S h A σ st
    else (liftAux (blockImpl A (simImpl S h hg) (.inr (.inr (.prep σ))))).run st
  | t => liftAux (blockImpl A (simImpl S h hg) t)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- A lifted step `liftAux m` runs `m` on the simulator's state, keeps `badP` and adds one to
the step counter. Holds by unfolding. -/
theorem liftAux_run {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : PState d π F G Ctx M) :
    (liftAux m).run st = (do
      let z ← m.run st.1
      pure (z.1, (z.2, ⟨st.2.badP, st.2.steps + 1⟩))) := rfl

/-- `badP` never resets. -/
theorem simPImpl_preserves_badP :
    QueryImpl.PreservesInv (simPImpl S h hg A) (fun st => st.2.badP = true) := by
  intro t st hb z hz
  rcases t with x | q | b
  · rw [show (simPImpl S h hg A (.inl x)).run st = _ from liftAux_run _ st] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hb
  · rw [show (simPImpl S h hg A (.inr (.inl q))).run st = _ from liftAux_run _ st] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; exact hb
  · cases b with
    | kg =>
      rw [show (simPImpl S h hg A (.inr (.inr .kg))).run st = _ from liftAux_run _ st] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; exact hb
    | prep σ =>
      change z ∈ support (if st.1.1.2.ready then progBlock S h A σ st else _) at hz
      split_ifs at hz
      · simp only [progBlock, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hz
        simp [hb]
      · rw [liftAux_run] at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; exact hb

theorem simPImpl_inl (x : HDom d π F G Ctx M) :
    simPImpl S h hg A (.inl x) = liftAux (blockImpl A (simImpl S h hg) (.inl x)) := rfl

theorem simPImpl_inr_inl (q : GQuery d π F G M) :
    simPImpl S h hg A (.inr (.inl q)) = liftAux (blockImpl A (simImpl S h hg) (.inr (.inl q))) :=
  rfl

theorem simPImpl_kg :
    simPImpl S h hg A (.inr (.inr .kg)) =
        liftAux (blockImpl A (simImpl S h hg) (.inr (.inr .kg))) :=
  rfl

/-- A batch step of `simPImpl`: after KeyGen it is the programmed batch block `progBlock`, before
KeyGen the batch block of the signing simulator `simImpl`, counted as one step. -/
theorem simPImpl_prep_run (σ : A.St) (st : PState d π F G Ctx M) :
    (simPImpl S h hg A (.inr (.inr (.prep σ)))).run st =
      if st.1.1.2.ready then progBlock S h A σ st
      else (liftAux (blockImpl A (simImpl S h hg) (.inr (.inr (.prep σ))))).run st := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] in
theorem liftAux_dominated {α : Type} (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : PState d π F G Ctx M) (B : PState d π F G Ctx M → Prop)
    (Q : α × XState d π F G Ctx M → Prop) :
    Pr{let z ← (liftAux m).run st}[Q (z.1, z.2.1) ∧ B z.2] ≤ Pr{let z ← m.run st.1}[Q z] := by
  classical
  rw [liftAux_run]
  simp only [prEvent_norm]
  refine prEvent_mono _ _ _ fun z hz => hz.1

/-- **The simulator is dominated by its programmed-proof variant until `badP`.** -/
theorem simPImpl_dominated :
    QueryImpl.DominatedUntilBad (simPImpl S h hg A) (blockImpl A (simImpl S h hg)) Prod.fst
      (fun _ => True) (fun st => st.2.badP = true) := by
  intro t
  rcases t with x | q | (_ | σ) <;> intro st _ hb Q <;> beta_reduce
  · rw [simPImpl_inl]
    exact liftAux_dominated (blockImpl A (simImpl S h hg) (.inl x)) st
      (fun st => ¬st.2.badP = true) Q
  · rw [simPImpl_inr_inl]
    exact liftAux_dominated (blockImpl A (simImpl S h hg) (.inr (.inl q))) st
      (fun st => ¬st.2.badP = true) Q
  · rw [simPImpl_kg]
    exact liftAux_dominated (blockImpl A (simImpl S h hg) (.inr (.inr .kg))) st
      (fun st => ¬st.2.badP = true) Q
  · rw [simPImpl_prep_run]
    split_ifs with hr
    · have hb' : st.2.badP = false := by simpa using hb
      change _ ≤ Pr{let z ← (simulateQ (simImpl S h hg) (A.prepSeg σ)).run st.1}[Q z]
      rw [simImpl_prepSeg_run S h A hg σ st.1 hr]
      simp only [progBlock, hb', Bool.false_or]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r => ?_
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun cb => ?_
      have key := prepCompP_le_R S h A σ (simPub S st.1.1.2.Yh r cb) (simSec r cb)
        (fun j => rfl) (fun j => rfl) st.1.1.1 (fun z => Q ((z.1.σ, z.1.ok),
          ((z.2, prepUpd h A st.1.1.2 (simSec r cb) (simPub S st.1.1.2.Yh r cb) z.1), st.1.2)))
      simp only [prEvent_norm] at key ⊢
      refine le_trans (le_of_eq ?_) key
      congr 1
      refine bind_congr fun Kh => bind_congr fun μ => ?_
      congr 1; funext z
      simp
    · exact liftAux_dominated (blockImpl A (simImpl S h hg) (.inr (.inr (.prep σ)))) st
        (fun st => ¬st.2.badP = true) Q

/-- The initial state of the analysis games. -/
def PState.init : PState d π F G Ctx M := (XState.init, ⟨false, 0⟩)

/-- **The simulator is at most its programmed-proof variant, or a programming failure.** -/
theorem sim_le_simP (P : Bool × XState d π F G Ctx M → Prop) :
    Pr{let z ← (simulateQ (simImpl S h hg) A.toComp).run XState.init}[P z] ≤
      Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[
        P (z.1, z.2.1) ∨ z.2.2.badP = true] := by
  rw [← simulateQ_toCompB A (simImpl S h hg)]
  exact (simPImpl_dominated S h hg A).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (simPImpl_preserves_badP S h hg A) A.toCompB PState.init trivial P

end Frost.ROM.Interactive
