import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.QueryTracking.SeededOracle

/-!
  # Rewinding with retries (R4 core)

  KG20's simulator extracts the corrupted participants' secrets by rewinding the forger: it
  reruns the forger from the query whose answer the forger's proof uses, with a fresh answer, and
  combines the two transcripts. A single rerun succeeds only with the forking-lemma probability,
  so the simulator retries. This module proves the probability bound behind that: if the
  original run succeeds with conditional probability `p` given the common prefix, and the `N`
  reruns are independent copies of the continuation, the probability that the original run
  succeeds but all reruns fail is `E[p (1 - p)^N] ≤ 1/(N + 1)`.

  Checked claims:

  * `mul_one_sub_pow_le`: `q (1 - q)^N ≤ 1/(N + 1)` for `q ≤ 1`.
  * `prEvent_reps_all_not`: `N` independent runs all miss an event with probability
    `Pr[miss]^N`.
  * `prEvent_main_reps_le`: one run hitting the event while `N` independent reruns all miss it has
    probability at most `1/(N + 1)`, also after any common draw (`prEvent_source_main_reps_le`).
-/

open OracleComp
open scoped ENNReal

namespace Frost.ROM

/-- The real core: `r (1 - r)^N (N + 1) ≤ 1` on `[0, 1]`. -/
theorem real_mul_one_sub_pow_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) :
    r * (1 - r) ^ N * ((N : ℝ) + 1) ≤ 1 := by
  have hb : (1 - r) ^ N * (1 + N * r) ≤ 1 := by
    have h1 : 1 + (N : ℝ) * r ≤ (1 + r) ^ N := one_add_mul_le_pow (by linarith) N
    calc (1 - r) ^ N * (1 + N * r) ≤ (1 - r) ^ N * (1 + r) ^ N :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
      _ = (1 - r ^ 2) ^ N := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : r * ((N : ℝ) + 1) ≤ 1 + N * r := by nlinarith
  calc r * (1 - r) ^ N * ((N : ℝ) + 1) = (1 - r) ^ N * (r * ((N : ℝ) + 1)) := by ring
    _ ≤ (1 - r) ^ N * (1 + N * r) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
    _ ≤ 1 := hb

/-- `q (1 - q)^N ≤ 1/(N + 1)` on `[0, 1]`. -/
theorem mul_one_sub_pow_le (q : ℝ≥0∞) (hq : q ≤ 1) (N : ℕ) :
    q * (1 - q) ^ N ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  set r := q.toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hq' : q = ENNReal.ofReal r := (ENNReal.ofReal_toReal hqt).symm
  have h1q : 1 - q = ENNReal.ofReal (1 - r) := by
    rw [hq', ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hr0]
  have hN : ((N : ℝ≥0∞) + 1) = ENNReal.ofReal ((N : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [ENNReal.le_inv_iff_mul_le, h1q, hN, hq', ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_one.2 (real_mul_one_sub_pow_le r hr0 hr1 N)


section Retry

variable {ι : Type} {spec : OracleSpec ι} [OracleSpec.AnswerMeasure spec]

/-- `N` independent runs of `f`. -/
def reps {β : Type} (f : OracleComp spec β) : ℕ → OracleComp spec (List β)
  | 0 => pure []
  | N + 1 => do
    let b ← f
    let bs ← reps f N
    pure (b :: bs)

/-- `N` independent runs all miss an event with probability `Pr[miss]^N`. -/
theorem prEvent_reps_all_not {β : Type} (f : OracleComp spec β) (p : β → Prop) (N : ℕ) :
    Pr{let bs ← reps f N}[∀ b ∈ bs, ¬ p b] = Pr{let b ← f}[¬ p b] ^ N := by
  induction N with
  | zero => simp [reps]
  | succ N ih =>
    have := prEvent_bind_and_eq_mul f (fun _ => reps f N) (fun bs => ∀ b ∈ bs, ¬ p b)
      (fun b => ¬ p b) (fun _ => ih)
    rw [pow_succ, ← this]
    simp only [prEvent_norm, reps, List.forall_mem_cons, and_comm]

/-- One run hitting an event while `N` independent reruns all miss it: probability at most
`1/(N + 1)`. -/
theorem prEvent_main_reps_le {β : Type} (f : OracleComp spec β) (p : β → Prop) (N : ℕ) :
    Pr{let a ← f; let bs ← reps f N}[p a ∧ ∀ b ∈ bs, ¬ p b] ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
  have h := prEvent_bind_and_eq_mul f (fun _ => reps f N) (fun bs => ∀ b ∈ bs, ¬ p b) p
    (fun _ => prEvent_reps_all_not f p N)
  have hsplit := prEvent_add_prEvent_not_eq_prEvent_true f p
  rw [prEvent_true_eq_one] at hsplit
  have hp1 : Pr{let b ← f}[p b] ≤ 1 := prEvent_le_one _
  have hnot : Pr{let b ← f}[¬ p b] = 1 - Pr{let b ← f}[p b] := by
    rw [← hsplit, ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)]
  calc Pr{let a ← f; let bs ← reps f N}[p a ∧ ∀ b ∈ bs, ¬ p b]
      = Pr{let a ← f; let bs ← reps f N}[(∀ b ∈ bs, ¬ p b) ∧ p a] := by
        simp only [and_comm]
    _ = Pr{let b ← f}[¬ p b] ^ N * Pr{let b ← f}[p b] := h
    _ = Pr{let b ← f}[p b] * (1 - Pr{let b ← f}[p b]) ^ N := by rw [hnot, mul_comm]
    _ ≤ _ := mul_one_sub_pow_le _ hp1 N

/-- The same bound after any common draw. -/
theorem prEvent_source_main_reps_le {α β : Type} (source : OracleComp spec α) (f : α → OracleComp spec β)
    (p : β → Prop) (N : ℕ) :
    Pr{let x ← source; let a ← f x; let bs ← reps (f x) N}[p a ∧ ∀ b ∈ bs, ¬ p b] ≤
      ((N : ℝ≥0∞) + 1)⁻¹ := by
  have := prEvent_bind_le_of_forall_le source
    (fun x => do let a ← f x; let bs ← reps (f x) N; pure (a, bs))
    (fun r => p r.1 ∧ ∀ b ∈ r.2, ¬ p b) fun x => by
      simpa only [prEvent_norm, bind_assoc, pure_bind] using prEvent_main_reps_le (f x) p N
  simpa only [prEvent_norm, bind_assoc, pure_bind] using this


/-- A union bound over `N` independent runs. -/
theorem prEvent_reps_exists_le {β : Type} (f : OracleComp spec β) (q : β → Prop) (N : ℕ) :
    Pr{let bs ← reps f N}[∃ b ∈ bs, q b] ≤ N * Pr{let b ← f}[q b] := by
  induction N with
  | zero => simp [reps]
  | succ N ih =>
    let c : OracleComp spec (β × List β) := do
      let b ← f
      let bs ← reps f N
      pure (b, bs)
    have e0 : Pr{let bs ← reps f (N + 1)}[∃ b ∈ bs, q b] =
        Pr{let r ← c}[q r.1 ∨ ∃ b ∈ r.2, q b] := by
      simp only [c, reps, prEvent_norm, List.mem_cons, exists_eq_or_imp]
    have h1 := prEvent_bind_and_eq_mul f (fun _ => reps f N) (fun _ => True) q
      (fun _ => prEvent_true_eq_one _)
    have h2 := prEvent_bind_and_eq_mul f (fun _ => reps f N) (fun bs => ∃ b ∈ bs, q b)
      (fun _ => True) (fun _ => rfl)
    have e1 : Pr{let r ← c}[q r.1] = Pr{let b ← f}[q b] := by
      simpa [c, prEvent_norm] using h1
    have e2 : Pr{let r ← c}[∃ b ∈ r.2, q b] = Pr{let bs ← reps f N}[∃ b ∈ bs, q b] := by
      simpa [c, prEvent_norm] using h2
    rw [e0]
    refine (prEvent_or_le _ _ _).trans ?_
    rw [e1, e2, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add_left ih _

end Retry


section Seeded

open OracleSpec

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
  [∀ i, SampleableType (spec.Range i)] [unifSpec ⊂ₒ spec] [unifSpec ˡ⊂ₒ spec]
  [OracleSpec.UniformAnswerMeasure spec]

/-- `N` reruns of `main` from a seed truncated after its `s`-th answer at oracle `i`, each with
a fresh answer there. -/
def seedReruns {α : Type} (main : OracleComp spec α) (σ : QuerySeed spec) (i : ι) (s N : ℕ) :
    OracleComp spec (List α) :=
  reps (do
    let u ← liftComp ($ᵗ spec.Range i) spec
    (simulateQ seededOracle main).run' ((σ.takeAtIndex i s).addValue i u)) N

omit [DecidableEq ι] [∀ i, SampleableType (spec.Range i)] [unifSpec ⊂ₒ spec]
  [unifSpec ˡ⊂ₒ spec] in
theorem reps_evalDistEq {α : Type} (f g : OracleComp spec α) (h : f =ᵈ g) (N : ℕ) :
    reps f N =ᵈ reps g N := by
  induction N with
  | zero => exact EvalDistEq.refl _
  | succ N ih =>
    simp only [reps]
    exact (EvalDistEq.bind_left h _).trans
      (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_left ih _)

/-- The seeded original run together with `N` seeded reruns. -/
def seedFork {α : Type} (main : OracleComp spec α) (qb : ι → ℕ) (js : List ι) (i : ι)
    (s N : ℕ) : OracleComp spec (α × List α) := do
  let σ ← liftComp (generateSeed spec qb js) spec
  let a ← (simulateQ seededOracle main).run' σ
  let bs ← seedReruns main σ i s N
  pure (a, bs)

/-- **Retry bound for seeded replay.** Run `main` on a uniform seed; rerun it `N` times from the
seed truncated after the `s`-th answer at `i`, with fresh answers there. The probability that the
original run satisfies `P` while every rerun misses it is at most `1/(N + 1)`. -/
theorem prEvent_seedFork_le {α : Type} (main : OracleComp spec α) (qb : ι → ℕ)
    (js : List ι) (i : ι) (s N : ℕ) (P : α → Prop) :
    Pr{let r ← seedFork main qb js i s N}[P r.1 ∧ ∀ b ∈ r.2, ¬ P b] ≤
      ((N : ℝ≥0∞) + 1)⁻¹ := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace (QuerySeed spec × α) := ⊤
  let : MeasurableSpace (α × List α) := ⊤
  let run : QuerySeed spec → OracleComp spec α := fun σ => (simulateQ seededOracle main).run' σ
  let tail : QuerySeed spec × α → OracleComp spec (α × List α) := fun w => do
    let bs ← reps (run w.1) N
    pure (w.2, bs)
  have h1 : seedFork main qb js i s N =ᵈ (do
      let σ ← liftComp (generateSeed spec qb js) spec
      let z ← run σ
      return (σ.takeAtIndex i s, z)) >>= tail := by
    simp only [seedFork, tail, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun σ => EvalDistEq.bind_right _ fun a => ?_
    exact EvalDistEq.bind_left (reps_evalDistEq _ _ (EvalDistEq.of_evalDist_eq
      (seededOracle.evalDist_liftComp_uniformSample_bind_simulateQ_run'_addValue _ i main)) N) _
  have h2 : (do
      let σ ← liftComp (generateSeed spec qb js) spec
      let z ← run σ
      return (σ.takeAtIndex i s, z)) >>= tail =ᵈ (do
      let σ ← liftComp (generateSeed spec qb js) spec
      let z ← run (σ.takeAtIndex i s)
      return (σ.takeAtIndex i s, z)) >>= tail :=
    EvalDistEq.bind_left (EvalDistEq.of_evalDist_eq
      (seededOracle.evalDistEq_liftComp_generateSeed_takeAtIndex_run' qb js i s main)) tail
  rw [(h1.trans h2).prEvent_eq]
  have := prEvent_source_main_reps_le
    (liftComp (generateSeed spec qb js) spec >>= fun σ => pure (σ.takeAtIndex i s)) run P N
  simpa only [tail, prEvent_norm, bind_assoc, pure_bind] using this

end Seeded

end Frost.ROM
