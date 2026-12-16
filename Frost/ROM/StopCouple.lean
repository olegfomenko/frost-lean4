import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
  # Games that agree until a stopping point (R6, CDH reduction)

  `prEvent_eq_until_stop`: two handlers, related by a map `p` of states, that agree (read through
  `p`) on every step from a non-stopped state — except stopping steps, which only need to give
  the same probability to an event `Ev` — and after which `Ev` never changes, give the same
  probability to `Ev` at the end of every run.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

/-- A computation whose outputs all satisfy `P` exactly when `c` has the probability of `c`. -/
theorem prEvent_const_of_support {α : Type} (mx : ProbComp α) (P : α → Prop) (c : Prop)
    (h : ∀ z ∈ support mx, P z ↔ c) : Pr{let z ← mx}[P z] = Pr{let _ ← mx}[c] :=
  prEvent_congr_of_support _ _ _ h

variable {ι : Type} {spec : OracleSpec ι} {σA σB : Type}
  (implA : QueryImpl spec (StateT σA ProbComp)) (implB : QueryImpl spec (StateT σB ProbComp))
  (p : σA → σB) (good : ι → Prop) [DecidablePred good] (invA : σA → Prop) (stop : σB → Prop)
  (Ev : σB → Prop)

theorem frozen_run {σ : Type} (impl : QueryImpl spec (StateT σ ProbComp)) (stop' : σ → Prop)
    (Ev' : σ → Prop)
    (hfrozen : ∀ t, good t → ∀ s, stop' s → ∀ z ∈ support ((impl t).run s), stop' z.2 ∧
        (Ev' z.2 ↔ Ev' s))
    {α : Type} (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP (fun t => ¬good t) 0) :
    ∀ s, stop' s → ∀ z ∈ support ((simulateQ impl oa).run s), stop' z.2 ∧ (Ev' z.2 ↔ Ev' s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨hs, Iff.rfl⟩
  | query_bind t k ih =>
    intro s hs z hz
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : good t := by by_contra ht; simp [ht] at hoa
    simp only [ht, not_true_eq_false, ite_false] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hw1, hw2⟩ := hfrozen t ht s hs w hw
    obtain ⟨h1, h2⟩ := ih w.1 (hoa.2 w.1) w.2 hw1 z hz
    exact ⟨h1, h2.trans hw2⟩

/-- Binds with continuations of equal event probability on the support. -/
theorem prEvent_bind_congr' {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[P y] = Pr{let y ← g a}[Q y]) :
    Pr{let y ← mx >>= f}[P y] = Pr{let y ← mx >>= g}[Q y] :=
  le_antisymm (prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun a ha => (h a ha).le)
    (prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun a ha => (h a ha).ge)

/-- A continuation whose event is decided by the draw. -/
theorem prEvent_bind_decided {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (P : β → Prop) (Q : α → Prop) (h : ∀ a ∈ support mx, ∀ y ∈ support (f a), P y ↔ Q a) :
    Pr{let y ← mx >>= f}[P y] = Pr{let a ← mx}[Q a] := by
  classical
  have e : Pr{let a ← mx}[Q a] = Pr{let y ← mx >>= fun a => (pure a : ProbComp α)}[Q y] := by
    rw [bind_pure]
  rw [e]
  refine prEvent_bind_congr' _ _ _ _ _ fun a ha => ?_
  rw [prEvent_const_of_support _ _ _ (h a ha), prEvent_pure]
  by_cases hq : Q a
  · simp [hq, prEvent_true_eq_one]
  · simp [hq]

/-- **Agreement until stopping.** -/
theorem prEvent_eq_until_stop
    (hinvA : ∀ t, good t → ∀ s, invA s → ¬stop (p s) → ∀ z ∈ support ((implA t).run s), invA z.2)
    (hfrozenA : ∀ t, good t → ∀ s, stop (p s) → ∀ z ∈ support ((implA t).run s),
      stop (p z.2) ∧ (Ev (p z.2) ↔ Ev (p s)))
    (hfrozenB : ∀ t, good t → ∀ s, stop s → ∀ z ∈ support ((implB t).run s),
      stop z.2 ∧ (Ev z.2 ↔ Ev s))
    (hstep : ∀ t, good t → ∀ s, invA s → ¬stop (p s) →
      ((fun z => (z.1, p z.2)) <$> (implA t).run s =ᵈ (implB t).run (p s)) ∨
      ((∀ z ∈ support ((implA t).run s), stop (p z.2)) ∧
        (∀ z ∈ support ((implB t).run (p s)), stop z.2) ∧
        Pr{let z ← (implA t).run s}[Ev (p z.2)] = Pr{let z ← (implB t).run (p s)}[Ev z.2]))
    {α : Type} (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP (fun t => ¬good t) 0) :
    ∀ s, invA s →
      Pr{let z ← (simulateQ implA oa).run s}[Ev (p z.2)] =
        Pr{let z ← (simulateQ implB oa).run (p s)}[Ev z.2] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s _
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    intro s hi
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : good t := by by_contra ht; simp [ht] at hoa
    simp only [ht, not_true_eq_false, ite_false] at hoa
    have hk : ∀ u, (k u).IsQueryBoundP (fun t => ¬good t) 0 := hoa.2
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases hs : stop (p s)
    · -- both runs are frozen
      rw [prEvent_bind_decided _ _ _ (fun _ => Ev (p s)) fun q hq z hz =>
          ((frozen_run good implA (fun s => stop (p s)) (fun s => Ev (p s)) hfrozenA (k q.1)
            (hk q.1) q.2 (hfrozenA t ht s hs q hq).1 z hz).2.trans (hfrozenA t ht s hs q hq).2),
        prEvent_bind_decided _ _ _ (fun _ => Ev (p s)) fun q hq z hz =>
          ((frozen_run good implB stop Ev hfrozenB (k q.1) (hk q.1) q.2
            (hfrozenB t ht (p s) hs q hq).1 z hz).2.trans (hfrozenB t ht (p s) hs q hq).2)]
      by_cases he : Ev (p s) <;> simp [he, prEvent_true_eq_one]
    · rcases hstep t ht s hi hs with heq | ⟨hsA, hsB, hpr⟩
      · -- the steps agree; continue by induction
        have e1 : Pr{let z ← (implA t).run s >>= fun q => (simulateQ implA (k q.1)).run q.2}[
            Ev (p z.2)] =
            Pr{let z ← (implA t).run s >>= fun q => (simulateQ implB (k q.1)).run (p q.2)}[
                Ev z.2] :=
          prEvent_bind_congr' _ _ _ _ _ fun q hq =>
            ih q.1 (hk q.1) q.2 (hinvA t ht s hi hs q hq)
        rw [e1]
        have e2 : ((implA t).run s >>= fun q => (simulateQ implB (k q.1)).run (p q.2)) =
            ((fun z => (z.1, p z.2)) <$> (implA t).run s >>= fun q =>
              (simulateQ implB (k q.1)).run q.2) := by
          rw [bind_map_left]
        rw [e2]
        exact ((heq.bind_left _).prEvent_eq _)
      · -- a stopping step: the rest is frozen
        rw [prEvent_bind_decided _ _ _ (fun q => Ev (p q.2)) fun q hq z hz =>
            (frozen_run good implA (fun s => stop (p s)) (fun s => Ev (p s)) hfrozenA (k q.1)
              (hk q.1) q.2 (hsA q hq) z hz).2,
          prEvent_bind_decided _ _ _ (fun q => Ev q.2) fun q hq z hz =>
            (frozen_run good implB stop Ev hfrozenB (k q.1) (hk q.1) q.2 (hsB q hq) z hz).2]
        exact hpr

end Frost.ROM
