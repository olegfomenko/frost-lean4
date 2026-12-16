import Frost.ROM.DLQuery

/-!
  # The game-hopping chain of KG20 Theorem 1 (R4–R6)

  `real_le_chain`: the forger's advantage in the real FROST-Interactive game is at most

  * its probability of winning the `ω`-game without extraction failure (→ DL, `W_dlog_bounded`),
  * plus the probability of a programming collision there without extraction failure (→ CDH),
  * plus the probability that a simulated batch proof cannot be programmed (`badP`),
  * plus twice the probability of an extraction failure.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-- **The game-hopping chain.** -/
theorem real_le_chain [Finite F] :
    Pr{let x ← realGame S h A}[x = true] ≤
      Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.1 = true ∧ z.2.2.fail = false] +
        Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.2.1.1.2.bad = true ∧ z.2.2.fail = false] +
        Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[z.2.2.badP = true] +
        2 * Pr{let z ← (simulateQ (extImpl S h hg A Q N) A.toCompB).run EState.init}[
          z.2.2.fail = true] := by
  have := Fintype.ofFinite F
  set W := (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init
  set E := (simulateQ (extImpl S h hg A Q N) A.toCompB).run EState.init
  set P : Bool × XState d π F G Ctx M → Prop := fun z => z.1 = true ∨ z.2.2.bad = true
  -- real ≤ sim ≤ simP
  have h1 := realGame_le_sim S h hg A
  have h2 := sim_le_simP S h hg A P
  have h3 : Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[
      P (z.1, z.2.1) ∨ z.2.2.badP = true] ≤
      Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[P (z.1, z.2.1)] +
      Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[z.2.2.badP = true] :=
    prEvent_or_le _ _ _
  -- simP = ext (projection)
  have h4 : Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[P (z.1, z.2.1)] =
      Pr{let z ← E}[P (z.1, z.2.1.1)] := by
    have := ((ext_run_proj S h hg A Q N A.toCompB EState.init).symm).prEvent_eq
      (fun z : Bool × PState d π F G Ctx M => P (z.1, z.2.1))
    rw [prEvent_map] at this
    exact this.symm ▸ rfl
  -- split on extraction failure
  have h5 : Pr{let z ← E}[P (z.1, z.2.1.1)] ≤
      Pr{let z ← E}[P (z.1, z.2.1.1) ∧ z.2.2.fail = false] + Pr{let z ← E}[z.2.2.fail = true] := by
    refine (prEvent_mono_of_support _ _ _ fun z _ hz => ?_).trans (prEvent_or_le _ _ _)
    cases hf : z.2.2.fail
    · exact Or.inl ⟨hz, rfl⟩
    · exact Or.inr rfl
  -- ext ≤ extK
  have h6 := ext_le_extK S h hg A Q N A.toCompB
    (fun z => P (z.1, z.2.1.1) ∧ z.2.2.fail = false)
  -- extK = extK0 = W (after forgetting the honest polynomial)
  have h7 : Pr{let z ← (simulateQ (extImplK S h hg A Q N) A.toCompB).run EState.init}[
      P (z.1, z.2.1.1) ∧ z.2.2.fail = false] =
      Pr{let z ← W}[P (z.1, z.2.1.1) ∧ z.2.2.fail = false] := by
    rw [(extK_eq_extK0 S h hg A Q N A.toCompB EState.init).prEvent_eq]
    have := (extK0_eq_W S h hg A Q N).prEvent_eq
      (fun z : Bool × EState d π F G Ctx M => P (z.1, z.2.1.1) ∧ z.2.2.fail = false)
    rw [prEvent_map, prEvent_map] at this
    exact this
  -- split the W event
  have h8 : Pr{let z ← W}[P (z.1, z.2.1.1) ∧ z.2.2.fail = false] ≤
      Pr{let z ← W}[z.1 = true ∧ z.2.2.fail = false] +
        Pr{let z ← W}[z.2.1.1.2.bad = true ∧ z.2.2.fail = false] := by
    refine (prEvent_mono_of_support _ _ _ fun z _ hz => ?_).trans (prEvent_or_le _ _ _)
    rcases hz with ⟨hz | hz, hf⟩
    · exact Or.inl ⟨hz, hf⟩
    · exact Or.inr ⟨hz, hf⟩
  have key : Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[
      P (z.1, z.2.1)] ≤
      Pr{let z ← W}[z.1 = true ∧ z.2.2.fail = false] +
        Pr{let z ← W}[z.2.1.1.2.bad = true ∧ z.2.2.fail = false] +
        Pr{let z ← E}[z.2.2.fail = true] + Pr{let z ← E}[z.2.2.fail = true] := by
    rw [h4]
    refine h5.trans (add_le_add ?_ le_rfl)
    refine h6.trans (add_le_add ?_ le_rfl)
    rw [h7]
    exact h8
  refine h1.trans (h2.trans (h3.trans ((add_le_add key le_rfl).trans (le_of_eq ?_))))
  generalize Pr{let z ← W}[z.1 = true ∧ z.2.2.fail = false] = a
  generalize Pr{let z ← W}[z.2.1.1.2.bad = true ∧ z.2.2.fail = false] = b
  generalize Pr{let z ← E}[z.2.2.fail = true] = c
  generalize Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[
    z.2.2.badP = true] = e
  ring

end Frost.ROM.Interactive
