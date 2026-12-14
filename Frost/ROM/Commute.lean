import VCVio.OracleComp.QueryTracking.RandomOracle.Commute
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
  # Commuting computations in the lazy random-oracle model

  VCVio proves that queries to the lazy random oracle commute
  (`randomOracle.evalDist_run_bind_simulateQ_run_swap`). The honest participant's programs also
  sample uniformly, so they run under `romImpl = unifFwdImpl + randomOracle`. This module extends
  the commutation to that runtime: two computations run one after the other against the same
  lazily sampled oracle give the same joint distribution of outputs and final cache in either
  order.

  Checked claims:

  * `romImpl_step_swap`: two single steps commute.
  * `romImpl_step_comp_swap`: a single step commutes with a whole computation.
  * `romImpl_comp_swap`: two whole computations commute.
-/

open OracleComp OracleSpec MeasureTheory

namespace Frost.ROM

variable {ι : Type} [DecidableEq ι] {H : OracleSpec.{0, 0} ι}
  [∀ t : H.Domain, SampleableType (H.Range t)]

/-- Two single steps of the ROM runtime commute. -/
theorem romImpl_step_swap {γ : Type} [MeasurableSpace γ] (t t' : (unifSpec + H).Domain)
    (cache : H.QueryCache)
    (f : (unifSpec + H).Range t → (unifSpec + H).Range t' → H.QueryCache → ProbComp γ) :
    𝒟[(H.romImpl t).run cache >>= fun z ↦ (H.romImpl t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(H.romImpl t').run cache >>= fun y ↦ (H.romImpl t).run y.2 >>= fun z ↦ f z.1 y.1 z.2] := by
  rcases t with n | x
  · -- a uniform sample leaves the cache alone, so it commutes with anything
    rw [roSim.run_apply_inl]
    simp only [bind_map_left]
    rw [OracleComp.evalDist_bind_bind_swap]
    refine evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ?_
    rw [roSim.run_apply_inl, bind_map_left]
  · rcases t' with n' | x'
    · rw [roSim.run_apply_inl]
      simp only [bind_map_left]
      rw [OracleComp.evalDist_bind_bind_swap]
      refine evalDist_bind_congr_of_support _ _ _ fun z _ ↦ ?_
      rw [roSim.run_apply_inl, bind_map_left]
    · exact randomOracle.evalDist_run_bind_run_swap x x' cache f

/-- A single step of the ROM runtime commutes with any computation run in it. -/
theorem romImpl_step_comp_swap {α γ : Type} [MeasurableSpace γ] (t : (unifSpec + H).Domain)
    (oa : OracleComp (unifSpec + H) α) (cache : H.QueryCache)
    (f : (unifSpec + H).Range t → α → H.QueryCache → ProbComp γ) :
    𝒟[(H.romImpl t).run cache >>= fun z ↦
        (simulateQ H.romImpl oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ H.romImpl oa).run cache >>= fun w ↦
        (H.romImpl t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [romImpl_step_swap t t' cache fun u u' c ↦
      (simulateQ H.romImpl (k u')).run c >>= fun w ↦ f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ih y.1 y.2

/-- **Two computations in the ROM runtime commute**: running `oa` then `ob`, or `ob` then `oa`,
against the same lazily sampled oracle gives the same joint distribution of both outputs and the
final cache. -/
theorem romImpl_comp_swap {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + H) α) (ob : OracleComp (unifSpec + H) β)
    (cache : H.QueryCache) (f : α → β → H.QueryCache → ProbComp γ) :
    𝒟[(simulateQ H.romImpl oa).run cache >>= fun z ↦
        (simulateQ H.romImpl ob).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ H.romImpl ob).run cache >>= fun w ↦
        (simulateQ H.romImpl oa).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    calc _ = 𝒟[(H.romImpl t).run cache >>= fun y ↦
            (simulateQ H.romImpl ob).run y.2 >>= fun w ↦
              (simulateQ H.romImpl (k y.1)).run w.2 >>= fun z ↦ f z.1 w.1 z.2] :=
          evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ih y.1 y.2
      _ = _ := romImpl_step_comp_swap t ob cache fun u b c ↦
          (simulateQ H.romImpl (k u)).run c >>= fun z ↦ f z.1 b z.2

end Frost.ROM
