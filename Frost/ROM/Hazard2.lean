import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
  # A size-indexed hazard bound (R6 statistics)

  `prEvent_bad_run_le`: if, from every good state, each step of a handler makes a bad state with
  probability at most `ε (size s)` and grows `size` by at most `K`, then a run of `n` queries
  ends bad with probability at most `n * ε (size s + n * K)` (`ε` monotone). Unlike VCVio's
  hazard lemma, the size is any function of the state (here: the number of cached points), and
  only the queries of a chosen kind need the per-step hypotheses.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

/-- A query bound for the predicate `p` is also a bound for any predicate `q` that implies `p`:
fewer queries are counted. -/
theorem isQueryBoundP_mono_pred {ι : Type} {spec : OracleSpec ι} {α : Type} {p q : ι → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ t, q t → p t) {oa : OracleComp spec α} {n : ℕ}
    (h : oa.IsQueryBoundP p n) : oa.IsQueryBoundP q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    by_cases hp : p t
    · by_cases hq : q t
      · simp only [hp, hq, ite_true] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · simp only [hp, hq, ite_true, ite_false] at h ⊢
        exact ⟨Or.inl not_false, fun u => (ih u (h.2 u)).mono (Nat.sub_le _ _)⟩
    · have hq : ¬q t := fun h' => hp (hpq t h')
      simp only [hp, hq, ite_false] at h ⊢
      exact ⟨Or.inl not_false, fun u => ih u (h.2 u)⟩


theorem prEvent_bad_run_le {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (good : ι → Prop) [DecidablePred good]
    (inv : σ → Prop) (size : σ → ℕ∞) (bad : σ → Prop) (K : ℕ∞) (ε : ℕ∞ → ℝ≥0∞)
    (hε : Monotone ε)
    (hinv : ∀ t, good t → ∀ s, inv s → ¬bad s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsize : ∀ t, good t → ∀ s, inv s → ¬bad s → ∀ z ∈ support ((impl t).run s),
      size z.2 ≤ size s + K)
    (hbad : ∀ t, good t → ∀ s, inv s → ¬bad s → Pr{let z ← (impl t).run s}[bad z.2] ≤ ε (size s))
    {α : Type} (oa : OracleComp spec α) :
    ∀ (n : ℕ), oa.IsQueryBoundP (fun _ => True) n → oa.IsQueryBoundP (fun t => ¬good t) 0 →
      ∀ s, inv s → ¬bad s →
        Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤ n * ε (size s + n * K) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ s _ hb
    simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
      rw [mem_support_pure_iff] at hz
      exact hz ▸ hb]
    exact bot_le
  | query_bind t k ih =>
    intro n hn hg s hi hb
    rw [isQueryBoundP_query_bind_iff] at hn hg
    simp only [ite_true, not_true_eq_false, false_or] at hn
    have ht : good t := by
      by_contra ht
      simp [ht] at hg
    simp only [ht, not_true_eq_false, ite_false] at hg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn.1
    simp only [Nat.zero_add, Nat.add_sub_cancel] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun q => bad q.2) _
      (ε := m * ε (size s + K + m * K)) fun q hq hbq => ?_).trans ?_
    · refine (ih q.1 m (hn.2 q.1) (hg.2 q.1) q.2 (hinv t ht s hi hb q hq) hbq).trans ?_
      gcongr
      exact hε (by
        have := hsize t ht s hi hb q hq
        calc size q.2 + m * K ≤ size s + K + m * K := add_le_add this le_rfl)
    · calc Pr{let a ← (impl t).run s}[bad a.2] + m * ε (size s + K + m * K)
          ≤ ε (size s + ↑(m + 1) * K) + m * ε (size s + ↑(m + 1) * K) := by
            have e : size s + K + ↑m * K = size s + ↑(m + 1) * K := by push_cast; ring
            rw [e]
            exact add_le_add ((hbad t ht s hi hb).trans (hε le_self_add)) le_rfl
        _ = ↑(m + 1) * ε (size s + ↑(m + 1) * K) := by push_cast; ring
        _ ≤ _ := by rw [Nat.zero_add]

/-- **The hazard bound with free queries**: only `charged` queries are counted; the others must
keep the state good and its size. -/
theorem prEvent_bad_run_le' {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (good charged : ι → Prop) [DecidablePred good]
    [DecidablePred charged] (inv : σ → Prop) (size : σ → ℕ∞) (bad : σ → Prop) (K : ℕ∞)
    (ε : ℕ∞ → ℝ≥0∞) (hε : Monotone ε)
    (hinv : ∀ t, good t → ∀ s, inv s → ¬bad s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hfree : ∀ t, good t → ¬charged t → ∀ s, inv s → ¬bad s → ∀ z ∈ support ((impl t).run s),
      ¬bad z.2 ∧ size z.2 ≤ size s)
    (hsize : ∀ t, good t → charged t → ∀ s, inv s → ¬bad s → ∀ z ∈ support ((impl t).run s),
      size z.2 ≤ size s + K)
    (hbad : ∀ t, good t → charged t → ∀ s, inv s → ¬bad s →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ ε (size s))
    {α : Type} (oa : OracleComp spec α) :
    ∀ (n : ℕ), oa.IsQueryBoundP charged n → oa.IsQueryBoundP (fun t => ¬good t) 0 →
      ∀ s, inv s → ¬bad s →
        Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤ n * ε (size s + n * K) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ _ s _ hb
    simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
      rw [mem_support_pure_iff] at hz
      exact hz ▸ hb]
    exact bot_le
  | query_bind t k ih =>
    intro n hn hg s hi hb
    rw [isQueryBoundP_query_bind_iff] at hn hg
    have ht : good t := by
      by_contra ht
      simp [ht] at hg
    simp only [ht, not_true_eq_false, ite_false] at hg
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases hc : charged t
    · simp only [hc, ite_true, not_true_eq_false, false_or] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn.1
      simp only [Nat.zero_add, Nat.add_sub_cancel] at hn
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun q => bad q.2) _
        (ε := m * ε (size s + K + m * K)) fun q hq hbq => ?_).trans ?_
      · refine (ih q.1 m (hn.2 q.1) (hg.2 q.1) q.2 (hinv t ht s hi hb q hq) hbq).trans ?_
        gcongr
        exact hε (add_le_add (hsize t ht hc s hi hb q hq) le_rfl)
      · calc Pr{let a ← (impl t).run s}[bad a.2] + m * ε (size s + K + m * K)
            ≤ ε (size s + ↑(m + 1) * K) + m * ε (size s + ↑(m + 1) * K) := by
              have e : size s + K + ↑m * K = size s + ↑(m + 1) * K := by push_cast; ring
              rw [e]
              exact add_le_add ((hbad t ht hc s hi hb).trans (hε le_self_add)) le_rfl
          _ = ↑(m + 1) * ε (size s + ↑(m + 1) * K) := by push_cast; ring
          _ ≤ _ := by rw [Nat.zero_add]
    · simp only [hc, ite_false] at hn
      refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun q => bad q.2) _
        (ε := n * ε (size s + n * K)) fun q hq hbq => ?_).trans ?_
      · refine (ih q.1 n (hn.2 q.1) (hg.2 q.1) q.2 (hinv t ht s hi hb q hq) hbq).trans ?_
        gcongr
        exact hε (add_le_add (hfree t ht hc s hi hb q hq).2 le_rfl)
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun q hq => (hfree t ht hc s hi hb q hq).1,
          zero_add]

/-- **Size growth of a run.** -/
theorem size_run_le {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charged : ι → Prop) [DecidablePred charged]
    (size : σ → ℕ∞) (K : ℕ∞)
    (hfree : ∀ t, ¬charged t → ∀ s, ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s)
    (hsize : ∀ t, charged t → ∀ s, ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + K)
    {α : Type} (oa : OracleComp spec α) :
    ∀ (n : ℕ), oa.IsQueryBoundP charged n → ∀ s, ∀ z ∈ support ((simulateQ impl oa).run s),
      size z.2 ≤ size s + n * K := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_self_add
  | query_bind t k ih =>
    intro n hn s z hz
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    by_cases hc : charged t
    · simp only [hc, ite_true, not_true_eq_false, false_or] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn.1
      simp only [Nat.zero_add, Nat.add_sub_cancel] at hn
      calc size z.2 ≤ size q.2 + m * K := ih q.1 m (hn.2 q.1) q.2 z hz
        _ ≤ size s + K + m * K := add_le_add (hsize t hc s q hq) le_rfl
        _ = size s + ↑(0 + m + 1) * K := by push_cast; ring
    · simp only [hc, ite_false] at hn
      calc size z.2 ≤ size q.2 + n * K := ih q.1 n (hn.2 q.1) q.2 z hz
        _ ≤ size s + n * K := add_le_add (hfree t hc s q hq) le_rfl

end Frost.ROM
