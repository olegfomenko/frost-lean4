import Frost.Plain.Eager

/-!
  # Fewer corruptions: generic tools for the wrapper reduction

  A forger corrupting fewer than `t − 1` participants becomes a forger corrupting `t − 1`: the
  wrapper corrupts `m` more participants (the *anchors*), plays them honestly itself, and forwards
  everything else. These are the game-independent facts the per-game wrappers use.

  * `sim_wrap`: a step-wise relation between a run against one pure handler and the wrapped run
    against another pure handler holds for whole runs, with equal outputs.
  * `sim_fwd_pure`: a random-oracle computation, forwarded into a larger oracle and run against a
    pure handler that answers the random oracle with `H`, is its run against `H`.
  * `isQueryBoundP_simulateQ_two`: query bounds through a stateful simulation whose steps make at
    most `a` (respectively `b`) target queries for each source query of one (respectively the
    other) kind.
  * `unif_mix_evalDistEq`: a uniform function equals, in distribution, the mix of two independent
    uniform functions (one on a set of indices, the other elsewhere).

  Checked claims: `sim_wrap`, `sim_fwd_pure`, `isQueryBoundP_simulateQ_two`,
  `unif_mix_evalDistEq`.
-/

open OracleComp OracleSpec

namespace Frost.Fewer

/-! ## Simulations against pure handlers -/

section sim

variable {ι ι' σ₁ σ₂ σ₃ : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- **The wrapper simulation.** If one step of the handler `I₁` and the wrapper step `W` run
against `I₃` give equal answers and keep `R`, so does every run. -/
theorem sim_wrap (I₁ : QueryImpl spec (StateT σ₁ Id))
    (W : QueryImpl spec (StateT σ₂ (OracleComp spec'))) (I₃ : QueryImpl spec' (StateT σ₃ Id))
    (R : σ₁ → σ₂ → σ₃ → Prop)
    (hstep : ∀ t s₁ s₂ s₃, R s₁ s₂ s₃ →
      ((I₁ t).run s₁ : Id _).1 = ((simulateQ I₃ ((W t).run s₂)).run s₃ : Id _).1.1 ∧
      R ((I₁ t).run s₁ : Id _).2 ((simulateQ I₃ ((W t).run s₂)).run s₃ : Id _).1.2
        ((simulateQ I₃ ((W t).run s₂)).run s₃ : Id _).2)
    {α : Type} (oa : OracleComp spec α) :
    ∀ s₁ s₂ s₃, R s₁ s₂ s₃ →
      ((simulateQ I₁ oa).run s₁ : Id _).1 =
          ((simulateQ I₃ ((simulateQ W oa).run s₂)).run s₃ : Id _).1.1 ∧
        R ((simulateQ I₁ oa).run s₁ : Id _).2
          ((simulateQ I₃ ((simulateQ W oa).run s₂)).run s₃ : Id _).1.2
          ((simulateQ I₃ ((simulateQ W oa).run s₂)).run s₃ : Id _).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s₁ s₂ s₃ h; exact ⟨rfl, h⟩
  | query_bind t k ih =>
    intro s₁ s₂ s₃ hR
    obtain ⟨h1, h2⟩ := hstep t s₁ s₂ s₃ hR
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e1 : ∀ {β : Type} (x : Id β) (f : β → Id (α × σ₁)), (x >>= f) = f x := fun _ _ => rfl
    have e2 : ∀ {β : Type} (x : Id β) (f : β → Id ((α × σ₂) × σ₃)), (x >>= f) = f x :=
      fun _ _ => rfl
    rw [e1, e2]
    have := ih ((I₁ t).run s₁ : Id _).1 _ _ _ h2
    rw [h1] at this ⊢
    exact this

variable {D ι₂ σ : Type} [DecidableEq D] {F : Type} {spec₂ : OracleSpec ι₂}

/-- Forward random-oracle queries into the left part of a sum of oracles. -/
def fwdL : QueryImpl (D →ₒ F) (OracleComp ((D →ₒ F) + spec₂)) := fun x =>
  liftM (OracleSpec.query (spec := (D →ₒ F) + spec₂) (.inl x))

/-- **A forwarded random-oracle computation** run against a pure handler answering the random
oracle with `H` is its run against `H`; the handler's state is untouched. -/
theorem sim_fwd_pure (H : D → F) (I : QueryImpl ((D →ₒ F) + spec₂) (StateT σ Id))
    (hI : ∀ x s, ((I (.inl x)).run s : Id _) = (H x, s)) {α : Type}
    (X : OracleComp (D →ₒ F) α) :
    ∀ (s : σ) (L : List D),
      ((simulateQ I (simulateQ (fwdL (spec₂ := spec₂)) X)).run s : Id _) =
        ((Plain.runH H X L).1, s) := by
  induction X using OracleComp.inductionOn with
  | pure a => intro s L; rfl
  | query_bind x k ih =>
    intro s L
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fwdL]
    rw [Plain.runH_query_bind]
    have e1 : ∀ {β : Type} (y : Id β) (f : β → Id (α × σ)), (y >>= f) = f y := fun _ _ => rfl
    rw [e1, hI]
    exact ih (H x) s _

end sim

/-! ## Query bounds through a simulation -/

section bound

variable {ι ι' σ α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- **Query bounds through a stateful simulation.** If `oa` makes at most `n₁` queries of kind
`p₁` and `n₂` of kind `p₂`, every query is of one of the two kinds, and a step makes at most `a`
target queries of kind `q` for a `p₁`-query and `b` for a `p₂`-query, the simulation makes at
most `a n₁ + b n₂`. -/
theorem isQueryBoundP_simulateQ_two {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {q : ι' → Prop} [DecidablePred q] (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (a b : ℕ) (hcov : ∀ t, p₁ t ∨ p₂ t)
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q
      ((if p₁ t then a else 0) + (if p₂ t then b else 0)))
    (oa : OracleComp spec α) :
    ∀ n₁ n₂ s, IsQueryBoundP oa p₁ n₁ → IsQueryBoundP oa p₂ n₂ →
      IsQueryBoundP ((simulateQ impl oa).run s) q (a * n₁ + b * n₂) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _; trivial
  | query_bind t k ih =>
    intro n₁ n₂ s h₁ h₂
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hb := isQueryBoundP_bind (hstep t s) (fun x _ =>
      ih x.1 (if p₁ t then n₁ - 1 else n₁) (if p₂ t then n₂ - 1 else n₂) x.2 (h₁.2 x.1) (h₂.2 x.1))
    refine hb.mono ?_
    have hsplit : ∀ x y : ℕ, 0 < y → x * y = x + x * (y - 1) := fun x y hy => by
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_lt hy
      simp [Nat.mul_succ, Nat.add_comm]
    rcases hcov t with ht | ht
    · have hn : 0 < n₁ := h₁.1.resolve_left (not_not.mpr ht)
      by_cases ht2 : p₂ t
      · have hn2 : 0 < n₂ := h₂.1.resolve_left (not_not.mpr ht2)
        simp only [ht, ht2, ite_true]
        have e1 : a * n₁ = a + a * (n₁ - 1) := hsplit a n₁ (by omega)
        have e2 : b * n₂ = b + b * (n₂ - 1) := hsplit b n₂ (by omega)
        omega
      · simp only [ht, ht2, ite_true, ite_false]
        have e1 : a * n₁ = a + a * (n₁ - 1) := hsplit a n₁ (by omega)
        omega
    · have hn2 : 0 < n₂ := h₂.1.resolve_left (not_not.mpr ht)
      by_cases ht1 : p₁ t
      · have hn : 0 < n₁ := h₁.1.resolve_left (not_not.mpr ht1)
        simp only [ht, ht1, ite_true]
        have e1 : a * n₁ = a + a * (n₁ - 1) := hsplit a n₁ (by omega)
        have e2 : b * n₂ = b + b * (n₂ - 1) := hsplit b n₂ (by omega)
        omega
      · simp only [ht, ht1, ite_true, ite_false]
        have e2 : b * n₂ = b + b * (n₂ - 1) := hsplit b n₂ (by omega)
        omega

end bound

/-! ## Mixing uniform functions -/

section mix

variable {ι X β : Type}

/-- `b` on the indices in `P`, `a` elsewhere. -/
def mixF (P : ι → Prop) [DecidablePred P] (a b : ι → X) : ι → X :=
  fun i => if P i then b i else a i

theorem mixF_involutive (P : ι → Prop) [DecidablePred P] :
    Function.Involutive (fun p : (ι → X) × (ι → X) => (mixF P p.1 p.2, mixF P p.2 p.1)) := by
  rintro ⟨a, b⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases h : P i <;> simp [mixF, h]

theorem bind_const_evalDistEqF {γ : Type} (Y : ProbComp β) (c : ProbComp γ) :
    (Y >>= fun _ => c) =ᵈ c := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)

/-- **Mixing two independent uniform functions gives a uniform function.** -/
theorem unif_mix_evalDistEq [SampleableType (ι → X)] (P : ι → Prop) [DecidablePred P]
    (k : (ι → X) → ProbComp β) :
    (($ᵗ (ι → X) : ProbComp _) >>= k) =ᵈ
      (($ᵗ (ι → X) : ProbComp _) >>= fun a => ($ᵗ (ι → X) : ProbComp _) >>= fun b =>
        k (mixF P a b)) := by
  have e := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (mixF_involutive (X := X) P).bijective).bind_left (fun p => k p.1)
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e
  simp only [bind_assoc, pure_bind] at e
  refine EvalDistEq.trans ?_ e.symm
  exact (EvalDistEq.bind_right _ fun a => (bind_const_evalDistEqF _ _)).symm

end mix

end Frost.Fewer
