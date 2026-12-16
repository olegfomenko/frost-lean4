import Frost
import Tests.Vectors

/-!
  # The headline theorems on a concrete instance

  Each security theorem is stated for arbitrary `F`, `G`, `M` under a list of instance and
  hypothesis arguments. This file applies the main ones to the toy setup of `Tests/Vectors.lean`
  (`F = G = ZMod 101`, generator `1`, three participants, messages `Bool`) and to a forger that
  asks nothing and outputs a fixed triple. So for each theorem below the instance arguments can be
  found, the hypotheses (injectivity or generator, query bounds, an honest participant) hold for
  at least one setup and one adversary, and the conclusion is a closed inequality between two
  probabilities.

  This is a satisfiability check of the hypotheses, not a security statement: the group is far
  too small, and an idle forger wins with probability about `1/|F|`.
-/

namespace Tests.Instances

open Frost Frost.DKG Tests.Vectors OracleComp

/-- Uniform sampling from `ZMod 101`, which is `Fin 101`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 101))

/-- `x ↦ x • 1` is injective on `ZMod 101`. -/
theorem hinj : Function.Injective (· • setup.g : F → F) := fun a b h => by
  simpa [setup] using h

/-- `1` generates `ZMod 101`. -/
theorem hgen : IsGenerator F setup.g := by
  change Function.Bijective fun x : F => x • (1 : F)
  simp only [smul_eq_mul, mul_one]
  exact Function.bijective_id

/-- Participant `0` is corrupted (threshold `2`, so `t − 1 = 1` corruption). -/
def corr : Fin 1 ↪ Fin 3 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Participant `1` is honest. -/
theorem honest1 : (1 : Fin 3) ∉ Plain.corrSet corr := by decide

/-! ## Plain FROST, trusted dealer (`plainFrost_omdl`) -/

/-- A forger that asks nothing. -/
def idle : Plain.PForger 3 2 F F Bool := ⟨Unit, pure (), fun _ _ _ _ => pure (false, 0, 0)⟩

example := Plain.plainFrost_omdl (K := 2) setup corr hinj idle (qH := 0) (qS := 0)
  (fun _ _ _ _ => isQueryBoundP_pure _ _ _) (fun _ _ _ _ => isQueryBoundP_pure _ _ _)

/-! ## FROST-Interactive variant, trusted dealer (`frostInter_omdl`) -/

/-- A forger that asks nothing. -/
def idleI : Inter.IForger 3 2 F F Bool := ⟨Unit, pure (), fun _ _ _ _ => pure (false, 0, 0)⟩

example := Inter.frostInter_omdl (K := 2) setup corr hinj idleI (qH := 0) (qO := 0)
  (fun _ _ _ _ => isQueryBoundP_pure _ _ _) (fun _ _ _ _ => isQueryBoundP_pure _ _ _)

/-! ## FROST-Interactive, exact Figs. 4–5, trusted dealer (`frostFig5_omdl`) -/

/-- A forger that asks nothing. -/
def idle5 : Fig5.Forger5 3 2 F F Bool := ⟨Unit, pure (), fun _ _ _ _ => pure (false, 0, 0)⟩

example := Fig5.frostFig5_omdl setup corr idle5 (qH := 0) (qO := 0)
  (fun _ _ _ _ => isQueryBoundP_pure _ _ _) (fun _ _ _ _ => isQueryBoundP_pure _ _ _) hinj
  (by decide)

/-! ## Plain FROST with PedPoP key generation (`plainFrostPedPoP_omdl`) -/

/-- A PedPoP forger that asks nothing and sends zero messages. -/
def idlePP : Plain.PedPoP.PPForger 3 1 2 F F Bool where
  Tape := Unit
  gen := pure ()
  St := Unit
  kg1 := fun _ _ => pure ((), fun _ => ⟨fun _ => 0, ⟨0, 0⟩⟩)
  kg2 := fun _ _ => pure ((), fun _ _ => 0)
  main := fun _ => pure (false, 0, 0)

example := Plain.PedPoP.plainFrostPedPoP_omdl (K := 2) setup corr 1 honest1 hinj idlePP
  (q₁ := 0) (q₂ := 0) (qM := 0) (qS := 0)
  ⟨fun _ _ => isQueryBoundP_pure _ _ _, fun _ _ => isQueryBoundP_pure _ _ _,
    fun _ => isQueryBoundP_pure _ _ _, fun _ => isQueryBoundP_pure _ _ _⟩ 1

/-! ## KG20 Theorem 1, `n = t = 3` (`theorem1_dlogFree`) -/

/-- A stage-structured forger that asks nothing and outputs a fixed forgery at its first step. -/
def idle1 : ROM.Interactive.Forger 2 1 F F ℕ Bool where
  St := Unit
  kg1 := fun _ => pure ((), fun _ => ⟨fun _ => 0, ⟨0, 0⟩⟩)
  kg2 := fun _ _ => pure ((), fun _ => 0)
  next := fun _ _ => pure ((), .forge false 0 0)
  prep1 := fun _ _ => pure ((), fun _ => 0)
  prep2 := fun _ _ => pure ((), fun _ => (fun _ => ⟨0, 0, 0, 0⟩, fun _ => (0, 0)))
  q := 1

example := ROM.Interactive.theorem1_dlogFree setup 1 idle1 8 1 hgen (by decide) (qA := 0)
  ⟨fun _ => isQueryBoundP_pure _ _ _, fun _ _ => isQueryBoundP_pure _ _ _,
    fun _ _ => isQueryBoundP_pure _ _ _, fun _ _ => isQueryBoundP_pure _ _ _,
    fun _ _ => isQueryBoundP_pure _ _ _⟩ (by decide)

end Tests.Instances
