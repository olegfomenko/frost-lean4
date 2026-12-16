import Frost.Plain.Theorem

/-!
  # Plain FROST: the query complexity of the OMDL reduction

  `redBL` runs `core` against a lazily sampled oracle. `core` runs the forger's `main` twice (by
  definition) and, for a forger making at most `q_H` hash queries and `q_S` signing requests:

  * `core_hash_bound`: at most `2 (q_H + (n + 1) q_S) + 1` hash queries;
  * `core_dl_bound`: at most `2 q_S + 2 n K` discrete-log queries (before the cache of `cached`,
    which only lowers the count).

  Together with the forger's own running time, this bounds the reduction's cost in the query
  model. Lean has no cost semantics for the remaining field and group arithmetic (Lagrange
  coefficients, the verification shares `shareG` in the exponent, the per-request group
  commitments and the final solving), which is polynomial in `n`, `d`, `K` and `q_S`; this is an
  estimate, not a proved statement.
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem roC_bound (y : PD n G M) :
    (roC (F := F) y).IsQueryBoundP (fun t => t.isLeft = true) 1 ∧
      (roC (F := F) y).IsQueryBoundP (fun t => t.isRight = true) 0 := by
  unfold roC
  constructor
  · rw [show (liftM ((CSpec n F G M).query (.inl y)) : OracleComp (CSpec n F G M) F) =
      liftM ((CSpec n F G M).query (.inl y)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]; simp
  · rw [show (liftM ((CSpec n F G M).query (.inl y)) : OracleComp (CSpec n F G M) F) =
      liftM ((CSpec n F G M).query (.inl y)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]; simp

omit [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem dlC_bound (P : G) :
    (dlC (n := n) (M := M) (F := F) P).IsQueryBoundP (fun t => t.isLeft = true) 0 ∧
      (dlC (n := n) (M := M) (F := F) P).IsQueryBoundP (fun t => t.isRight = true) 1 := by
  unfold dlC
  constructor
  · rw [show (liftM ((CSpec n F G M).query (.inr P)) : OracleComp (CSpec n F G M) F) =
      liftM ((CSpec n F G M).query (.inr P)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]; simp
  · rw [show (liftM ((CSpec n F G M).query (.inr P)) : OracleComp (CSpec n F G M) F) =
      liftM ((CSpec n F G M).query (.inr P)) >>= pure from (bind_pure _).symm,
      isQueryBoundP_query_bind_iff]; simp

/-- A hash oracle for the reduction's runs: one hash query, no discrete-log query. -/
def RoOK (ro : PD n G M → OracleComp (CSpec n F G M) F) : Prop :=
  ∀ y, (ro y).IsQueryBoundP (fun t => t.isLeft = true) 1 ∧
    (ro y).IsQueryBoundP (fun t => t.isRight = true) 0

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem roOK_roC : RoOK (n := n) (G := G) (M := M) (roC (F := F)) := by
  classical
  exact fun y => roC_bound y

omit [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] in
theorem roOK_ovRo (x : PD n G M) (c' : F) : RoOK (ovRo x c') := fun y => by
  unfold ovRo; split_ifs
  · exact ⟨trivial, trivial⟩
  · exact roC_bound y

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem rhoC_bound (ro : PD n G M → OracleComp (CSpec n F G M) F) (hro : RoOK ro) (m : M)
    (B : CL n G) (xs : List (Fin n)) :
    (xs.mapM fun l => if (B l).isSome then ro (.inl (l, m, B)) else pure 0).IsQueryBoundP
        (fun t => t.isLeft = true) xs.length ∧
      (xs.mapM fun l => if (B l).isSome then ro (.inl (l, m, B)) else pure 0).IsQueryBoundP
        (fun t => t.isRight = true) 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.mapM_cons]
    have ha : ((if (B a).isSome then ro (.inl (a, m, B)) else pure 0) :
        OracleComp (CSpec n F G M) F).IsQueryBoundP (fun t => t.isLeft = true) 1 ∧
        ((if (B a).isSome then ro (.inl (a, m, B)) else pure 0) :
          OracleComp (CSpec n F G M) F).IsQueryBoundP (fun t => t.isRight = true) 0 := by
      split_ifs
      · exact hro _
      · exact ⟨trivial, trivial⟩
    constructor
    · refine (isQueryBoundP_bind ha.1 fun _ _ =>
        isQueryBoundP_bind ih.1 fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
      simp; omega
    · exact (isQueryBoundP_bind ha.2 fun _ _ =>
        isQueryBoundP_bind ih.2 fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)

omit [DecidableEq M] [DecidableEq F] in
/-- One step of a reduction run: at most `n + 1` hash queries and one discrete-log query for a
signing request, one hash query for a hash query, none otherwise. -/
theorem implC_step_bound (ro : PD n G M → OracleComp (CSpec n F G M) F) (hro : RoOK ro)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (t : (PSp n π F G M).Domain)
    (st : PSt n F G M) :
    ((implC S e ro chal σ t).run st).IsQueryBoundP (fun t => t.isLeft = true)
        (if t.isLeft = true then 1 else if isSignQ t = true then n + 1 else 0) ∧
      ((implC S e ro chal σ t).run st).IsQueryBoundP (fun t => t.isRight = true)
        (if isSignQ t = true then 1 else 0) := by
  classical
  rcases t with y | q
  · change OracleComp.IsQueryBoundP ((liftM (ro y) : StateT (PSt n F G M)
      (OracleComp (CSpec n F G M)) F).run st) _ _ ∧ OracleComp.IsQueryBoundP ((liftM (ro y) :
        StateT (PSt n F G M) (OracleComp (CSpec n F G M)) F).run st) _ _
    rw [StateT.run_monadLift]
    simp only [monadLift_self, Sum.isLeft_inl, ite_true, isSignQ, Bool.false_eq_true, ite_false]
    exact ⟨(isQueryBoundP_bind (hro y).1 fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega),
      (isQueryBoundP_bind (hro y).2 fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)⟩
  · cases q with
    | prep i => exact ⟨trivial, trivial⟩
    | setOff Δ δ => exact ⟨trivial, trivial⟩
    | sign i m B =>
      simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, isSignQ, ite_true]
      change OracleComp.IsQueryBoundP (implC S e ro chal σ (.inr (.sign i m B)) st) _ _ ∧
        OracleComp.IsQueryBoundP (implC S e ro chal σ (.inr (.sign i m B)) st) _ _
      simp only [implC]
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact ⟨trivial, trivial⟩
      rw [ite_eq_right hc]
      split
      · exact ⟨trivial, trivial⟩
      · by_cases hnz : NZ B
        · rw [ite_eq_left hnz]
          obtain ⟨h1, h2⟩ := rhoC_bound ro hro m B (List.finRange n)
          rw [List.length_finRange] at h1
          constructor
          · exact (isQueryBoundP_bind h1 fun _ _ => isQueryBoundP_bind (hro _).1 fun _ _ =>
              isQueryBoundP_bind (dlC_bound _).1 fun _ _ => isQueryBoundP_pure _ _ 0).mono
              (by omega)
          · exact (isQueryBoundP_bind h2 fun _ _ => isQueryBoundP_bind (hro _).2 fun _ _ =>
              isQueryBoundP_bind (dlC_bound _).2 fun _ _ => isQueryBoundP_pure _ _ 0).mono
              (by omega)
        · rw [ite_eq_right hnz]; exact ⟨trivial, trivial⟩

omit [DecidableEq M] [DecidableEq F] in
/-- A reduction run: at most `q_H + (n + 1) q_S` hash queries and `q_S` discrete-log queries. -/
theorem implC_run_bound (ro : PD n G M → OracleComp (CSpec n F G M) F) (hro : RoOK ro)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) {α : Type}
    (oa : OracleComp (PSp n π F G M) α) :
    ∀ nH nS, oa.IsQueryBoundP (fun t => t.isLeft = true) nH →
      oa.IsQueryBoundP (fun t => isSignQ t = true) nS → ∀ st,
        ((simulateQ (implC S e ro chal σ) oa).run st).IsQueryBoundP (fun t => t.isLeft = true)
          (nH + (n + 1) * nS) ∧
        ((simulateQ (implC S e ro chal σ) oa).run st).IsQueryBoundP (fun t => t.isRight = true)
          nS := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | query_bind t k ih =>
    intro nH nS hH hS st
    rw [isQueryBoundP_query_bind_iff] at hH hS
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    obtain ⟨s1, s2⟩ := implC_step_bound S e ro hro chal σ t st
    by_cases hl : t.isLeft = true
    · have hs : isSignQ t = false := by rcases t with y | q <;> simp_all [isSignQ]
      simp only [hl, ite_true, hs, Bool.false_eq_true, ite_false] at s1 s2 hH hS
      have hpos := hH.1.resolve_left (by simp)
      constructor
      · exact (isQueryBoundP_bind s1 fun p _ => (ih p.1 (nH - 1) nS (hH.2 _) (hS.2 _) p.2).1).mono
          (by omega)
      · exact (isQueryBoundP_bind s2 fun p _ => (ih p.1 (nH - 1) nS (hH.2 _) (hS.2 _) p.2).2).mono
          (by omega)
    · simp only [hl, Bool.false_eq_true, ite_false] at s1 hH
      by_cases hsg : isSignQ t = true
      · simp only [hsg, ite_true] at s1 s2 hS
        have hpos := hS.1.resolve_left (by simp)
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hpos
        constructor
        · refine (isQueryBoundP_bind s1 fun p _ =>
            (ih p.1 nH m' (hH.2 _) (by simpa using hS.2 _) p.2).1).mono ?_
          ring_nf; omega
        · exact (isQueryBoundP_bind s2 fun p _ =>
            (ih p.1 nH m' (hH.2 _) (by simpa using hS.2 _) p.2).2).mono (by omega)
      · simp only [hsg, Bool.false_eq_true, ite_false] at s1 s2 hS
        constructor
        · exact (isQueryBoundP_bind s1 fun p _ => (ih p.1 nH nS (hH.2 _) (hS.2 _) p.2).1).mono
            (by omega)
        · exact (isQueryBoundP_bind s2 fun p _ => (ih p.1 nH nS (hH.2 _) (hS.2 _) p.2).2).mono
            (by omega)

omit [DecidableEq G] [DecidableEq M] in
theorem solveC_bound (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) :
    (solveC S e chal y σ r₁ r₂ i j).IsQueryBoundP (fun t => t.isLeft = true) 0 ∧
      (solveC S e chal y σ r₁ r₂ i j).IsQueryBoundP (fun t => t.isRight = true) 2 := by
  classical
  rcases r₁ with _ | a <;> rcases r₂ with _ | b
  · simp only [solveC]
    exact ⟨isQueryBoundP_bind (dlC_bound _).1 fun _ _ => isQueryBoundP_bind (dlC_bound _).1
        fun _ _ => isQueryBoundP_pure _ _ 0,
      (isQueryBoundP_bind (dlC_bound _).2 fun _ _ => isQueryBoundP_bind (dlC_bound _).2
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)⟩
  all_goals first
    | (simp only [solveC]
       exact ⟨isQueryBoundP_bind (dlC_bound _).1 fun _ _ => isQueryBoundP_pure _ _ 0,
        (isQueryBoundP_bind (dlC_bound _).2 fun _ _ => isQueryBoundP_pure _ _ 0).mono
          (by omega)⟩)
    | (simp only [solveC]
       split_ifs
       · exact ⟨trivial, trivial⟩
       · exact ⟨isQueryBoundP_bind (dlC_bound _).1 fun _ _ => isQueryBoundP_pure _ _ 0,
          (isQueryBoundP_bind (dlC_bound _).2 fun _ _ => isQueryBoundP_pure _ _ 0).mono
            (by omega)⟩)

omit [DecidableEq G] [DecidableEq M] in
theorem solveAll_bound (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (L₁ L₂ : List (Rec n F G M)) :
    (solveAll S e chal y σ L₁ L₂).IsQueryBoundP (fun t => t.isLeft = true) 0 ∧
      (solveAll S e chal y σ L₁ L₂).IsQueryBoundP (fun t => t.isRight = true) (2 * (n * K)) := by
  classical
  unfold solveAll
  have : ∀ xs : List (Fin n × ℕ),
      (xs.mapM fun p => solveC S e chal y σ (findR L₁ p.1 p.2) (findR L₂ p.1 p.2) p.1 p.2 >>=
        fun s => pure (p, s)).IsQueryBoundP (fun t => t.isLeft = true) 0 ∧
      (xs.mapM fun p => solveC S e chal y σ (findR L₁ p.1 p.2) (findR L₂ p.1 p.2) p.1 p.2 >>=
        fun s => pure (p, s)).IsQueryBoundP (fun t => t.isRight = true) (2 * xs.length) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.mapM_cons]
      obtain ⟨b1, b2⟩ := solveC_bound S e chal y σ (findR L₁ a.1 a.2) (findR L₂ a.1 a.2) a.1 a.2
      constructor
      · exact isQueryBoundP_bind (isQueryBoundP_bind b1 fun _ _ => isQueryBoundP_pure _ _ 0)
          fun _ _ => isQueryBoundP_bind ih.1 fun _ _ => isQueryBoundP_pure _ _ 0
      · refine (isQueryBoundP_bind (isQueryBoundP_bind b2 fun _ _ => isQueryBoundP_pure _ _ 0)
          fun _ _ => isQueryBoundP_bind ih.2 fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
        simp; omega
  have hlen : ((List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j)).length =
      n * K := by
    simp [List.length_flatMap, List.sum_replicate]
  obtain ⟨h1, h2⟩ := this ((List.finRange n).flatMap fun i => (List.range K).map fun j => (i, j))
  rw [hlen] at h2
  exact ⟨h1, h2⟩

/-- **Query complexity of the reduction's core.** -/
theorem core_bound (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS)
    (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (c' : F) :
    (core S e A ω chal σ c').IsQueryBoundP (fun t => t.isLeft = true)
        (2 * (qH + (n + 1) * qS) + 1) ∧
      (core S e A ω chal σ c').IsQueryBoundP (fun t => t.isRight = true)
        (2 * qS + 2 * (n * K)) := by
  unfold core
  constructor
  · refine (isQueryBoundP_bind (implC_run_bound S e roC (roOK_roC) chal σ _ qH qS
      (hH _ _ _ _) (hS _ _ _ _) _).1 fun z₁ _ => isQueryBoundP_bind (roC_bound _).1 fun hx _ =>
      isQueryBoundP_bind (implC_run_bound S e _ (roOK_ovRo _ c') chal σ _ qH qS (hH _ _ _ _)
        (hS _ _ _ _) _).1 fun z₂ _ => isQueryBoundP_bind (solveAll_bound S e chal _ σ _ _).1
          fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
    omega
  · refine (isQueryBoundP_bind (implC_run_bound S e roC (roOK_roC) chal σ _ qH qS
      (hH _ _ _ _) (hS _ _ _ _) _).2 fun z₁ _ => isQueryBoundP_bind (roC_bound _).2 fun hx _ =>
      isQueryBoundP_bind (implC_run_bound S e _ (roOK_ovRo _ c') chal σ _ qH qS (hH _ _ _ _)
        (hS _ _ _ _) _).2 fun z₂ _ => isQueryBoundP_bind (solveAll_bound S e chal _ σ _ _).2
          fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
    omega

end Frost.Plain
