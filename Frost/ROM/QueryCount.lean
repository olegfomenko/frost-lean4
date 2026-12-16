import Frost.ROM.Couple
import Frost.ROM.Hazard2

/-!
  # Counting the external queries of mirrored computations (R6)

  * `isQueryBoundP_simulateQ_run_uniform`: a run of `n` queries through a handler whose every
    step makes at most `K` queries of a kind makes at most `n * K` of them.
  * `isQueryBoundP_mirrorRom`, `isQueryBoundP_seedROM`: mirroring never adds hash queries: each
    hash query of the program becomes at most one external hash query.
-/

open OracleComp OracleSpec

namespace Frost.ROM

/-- **Uniform per-step bound.** -/
theorem isQueryBoundP_simulateQ_run_uniform {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {σ : Type} (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (p : ι' → Prop) [DecidablePred p] (K : ℕ)
    (himpl : ∀ t s, ((impl t).run s).IsQueryBoundP p K) {α : Type} (oa : OracleComp spec α) :
    ∀ n, oa.IsQueryBoundP (fun _ => True) n → ∀ s,
      ((simulateQ impl oa).run s).IsQueryBoundP p (n * K) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ s; simp
  | query_bind t k ih =>
    intro n hn s
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [ite_true, not_true_eq_false, false_or] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine (isQueryBoundP_bind (himpl t s) fun q _ => ih q.1 (n - 1) (hn.2 q.1) q.2).mono ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn.1
    simp only [Nat.zero_add, Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

variable {D D' R : Type} [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R]
  (emb : D → D')

omit [DecidableEq D'] [SampleableType R] [DecidableEq R] in
/-- **Mirroring never adds hash queries.** -/
theorem isQueryBoundP_mirrorRom {α : Type} (p : OracleComp (unifSpec + (D →ₒ R)) α) :
    ∀ n, p.IsQueryBoundP (fun t => t.isRight) n → ∀ M,
      ((simulateQ (mirrorRom emb) p).run M).IsQueryBoundP (fun t => t.isRight) n := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n _ M; simp
  | query_bind t k ih =>
    intro n hn M
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with i | x
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hn
      change ((unifPass (D := D) (D' := D') (R := R) i).run M >>= _).IsQueryBoundP _ n
      simp only [unifPass, StateT.run, bind_assoc, pure_bind]
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
      exact ⟨Or.inl (by simp), fun u => ih u n (hn.2 u) M⟩
    · simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hn
      change ((mirrorRO (R := R) emb x).run M >>= _).IsQueryBoundP _ n
      simp only [mirrorRO, StateT.run]
      cases hM : M x with
      | some v =>
        simp only [pure_bind]
        exact (ih v (n - 1) (hn.2 v) M).mono (Nat.sub_le _ _)
      | none =>
        simp only [xq, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inr, ite_true]
        exact ⟨Or.inr hn.1, fun v => ih v (n - 1) (hn.2 v) _⟩

omit [DecidableEq D'] [SampleableType R] in
/-- **Seeded mirroring never adds hash queries** (programming queries are free). -/
theorem isQueryBoundP_seedROM {α : Type} (oa : OracleComp (PSpec D R) α) :
    ∀ n, oa.IsQueryBoundP (fun t => t.isLeft) n → ∀ st,
      ((simulateQ (seedROM emb) oa).run st).IsQueryBoundP (fun t => t.isRight) n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ st; simp
  | query_bind t k ih =>
    intro n hn st
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with x | pr
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hn
      change ((seedROM (R := R) emb (.inl x)).run st >>= _).IsQueryBoundP _ n
      simp only [seedROM, StateT.run]
      cases hM : st.1 x with
      | some v =>
        simp only [pure_bind]
        exact (ih v (n - 1) (hn.2 v) st).mono (Nat.sub_le _ _)
      | none =>
        simp only [xq, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inr, ite_true]
        exact ⟨Or.inr hn.1, fun v => ih v (n - 1) (hn.2 v) _⟩
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hn
      change ((seedROM (R := R) emb (.inr pr)).run st >>= _).IsQueryBoundP _ n
      simp only [seedROM, StateT.run, pure_bind]
      exact ih _ n (hn.2 _) _

omit [DecidableEq D'] [SampleableType R] [DecidableEq R] in
/-- Sampling lifted to the external oracles makes no external hash query. -/
theorem isQueryBoundP_liftComp_X {α : Type} (oa : ProbComp α) :
    (liftComp oa (XSpec D' R)).IsQueryBoundP (fun t => t.isRight) 0 := by
  rw [liftComp_eq_liftM]; exact isQueryBoundP_liftM_isRight oa

end Frost.ROM
