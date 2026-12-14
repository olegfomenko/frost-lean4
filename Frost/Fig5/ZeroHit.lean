import Frost.Plain.Eager

/-!
  # A logged point answered `0`

  `zeroHit`: against a uniform function, a run logging at most `q` points logs a point of a given
  kind answered `0` with probability at most `q / |F|` (resampling the answer at each position).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain

variable {D F α σ : Type} [DecidableEq D] [Field F] [Fintype D] [SampleableType F] [Fintype F]

theorem zero_pos (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (P : D → Prop)
    [DecidablePred P] (k : ℕ) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[∃ b, (logH H (oa s))[k]? = some b ∧ P b ∧
      H b = 0] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have e := resample_evalDistEq' S oa k (fun s H => (pure (∃ b, (logH H (oa s))[k]? = some b ∧
      P b ∧ H b = 0) : ProbComp Prop))
  have := e.prEvent_eq (fun x => x)
  simp only [id_map'] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [← this]
  have h2 := prEvent_some_eq_uniform_le (pairS S)
    (fun z => if ∃ b, (logH z.2 (oa z.1))[k]? = some b ∧ P b then some (0 : F) else none)
  simp only [pairS, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h2
  refine le_trans ?_ h2
  have hm := prEvent_mono (S >>= fun s => ($ᵗ (D → F) : ProbComp _) >>= fun H =>
      ($ᵗ F : ProbComp F) >>= fun c => pure (s, H, c))
    (fun w => ∃ b, (logH (rs (oa w.1) k w.2.1 w.2.2) (oa w.1))[k]? = some b ∧ P b ∧
      rs (oa w.1) k w.2.1 w.2.2 b = 0)
    (fun w => (if ∃ b, (logH w.2.1 (oa w.1))[k]? = some b ∧ P b then some (0 : F) else none) =
      some w.2.2) (fun w hw => ?_)
  · simp only [map_bind, map_pure, bind_assoc, pure_bind] at hm
    exact hm
  obtain ⟨s, H, c⟩ := w
  obtain ⟨b, hb, hP, h0⟩ := hw
  simp only at hb hP h0 ⊢
  cases hk : (logH H (oa s))[k]? with
  | none => rw [rs_of_none _ hk, hk] at hb; exact absurd hb (by simp)
  | some b' =>
    rw [rs_of_some _ hk] at hb h0
    rw [logH_update_prefix _ hk c k le_rfl, hk] at hb
    obtain rfl := Option.some.inj hb
    rw [Function.update_self] at h0
    rw [if_pos ⟨_, rfl, hP⟩, h0]

/-- **A logged point of kind `P` answered `0`** has probability at most `q / |F|`. -/
theorem zeroHit (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (P : D → Prop)
    [DecidablePred P] (q : ℕ) (hq : ∀ s H, (logH H (oa s)).length ≤ q) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[∃ b ∈ logH H (oa s), P b ∧ H b = 0] ≤
      (q : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [pr2_eq]
  refine le_trans (prEvent_mono (pairS S) _ (fun z => ∃ k ∈ Finset.range q, ∃ b,
      (logH z.2 (oa z.1))[k]? = some b ∧ P b ∧ z.2 b = 0) fun z hz => ?_) ?_
  · obtain ⟨b, hb, hP, h0⟩ := hz
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
    exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le hk (hq _ _)), b,
      List.getElem?_eq_some_iff.mpr ⟨hk, hkb⟩, hP, h0⟩
  · refine (prEvent_exists_finset_le (Finset.range q) (pairS S) _).trans ?_
    calc ∑ k ∈ Finset.range q, Pr{let z ← pairS S}[∃ b, (logH z.2 (oa z.1))[k]? = some b ∧ P b ∧
          z.2 b = 0]
        ≤ ∑ _k ∈ Finset.range q, (Fintype.card F : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := zero_pos S oa P k
          rw [pr2_eq] at this
          exact this
      _ = (q : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by simp

end Frost.Plain
