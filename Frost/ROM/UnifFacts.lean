import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
  # Marginals of uniform samples (R6 statistics)
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

/-- A coordinate of a uniform function is uniform. -/
theorem prEvent_uniform_pi_apply {ι β : Type} [Finite ι] [Finite β]
    [SampleableType (ι → β)] [SampleableType β] (i : ι) (p : β → Prop) :
    Pr{let r ← ($ᵗ (ι → β) : ProbComp (ι → β))}[p (r i)] =
      Pr{let x ← ($ᵗ β : ProbComp β)}[p x] := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite β
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have e : (Finset.univ.filter fun r : ι → β => p (r i)).card =
      (Finset.univ.filter p).card * Fintype.card ({j // j ≠ i} → β) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeEquiv (q := fun y : β × ({j // j ≠ i} → β) => p y.1)
      (Equiv.piSplitAt i (fun _ => β)) (fun r => by simp [Equiv.piSplitAt_apply])).trans ?_
    exact Equiv.prodSubtypeFstEquivSubtypeProd
  have hc : Fintype.card (ι → β) = Fintype.card β * Fintype.card ({j // j ≠ i} → β) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.piSplitAt i (fun _ => β))
  rw [e, hc]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card ({j // j ≠ i} → β)) with h0 | hpos
  · have : IsEmpty β := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨b⟩ := hne
      have : 0 < Fintype.card ({j // j ≠ i} → β) := Fintype.card_pos_iff.mpr ⟨fun _ => b⟩
      omega
    simp [Fintype.card_eq_zero]
  · rw [mul_comm ((Finset.univ.filter p).card : ℝ≥0∞), mul_comm (Fintype.card β : ℝ≥0∞),
      ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)]

/-- The first component of a uniform pair is uniform. -/
theorem prEvent_uniform_fst {α β : Type} [Finite α] [Finite β] [Nonempty β]
    [SampleableType (α × β)]
    [SampleableType α] (p : α → Prop) :
    Pr{let x ← ($ᵗ (α × β) : ProbComp (α × β))}[p x.1] =
      Pr{let a ← ($ᵗ α : ProbComp α)}[p a] := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have e : (Finset.univ.filter fun x : α × β => p x.1).card =
      (Finset.univ.filter p).card * Fintype.card β := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    exact Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd
  rw [e, Fintype.card_prod]
  push_cast
  have hpos : 0 < Fintype.card β := Fintype.card_pos
  rw [ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)]

/-- A uniform field element equals a given one with probability `1/|F|`. -/
theorem prEvent_uniform_eq_le {α : Type} [Fintype α] [SampleableType α] (a : α) :
    Pr{let x ← ($ᵗ α : ProbComp α)}[x = a] ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have : (Finset.univ.filter fun x : α => x = a).card = 1 := by
    rw [Finset.filter_eq' Finset.univ a]; simp
  rw [this]; simp

end Frost.ROM
