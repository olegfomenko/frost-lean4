import Frost.Plain.PedPoP.Seed
import Frost.Plain.PedPoP.Hop

/-!
  # Seeds by position

  * `runSeed_relab`: a run whose oracle answers by position (fresh points take the next natural
    number, read through `u`) is the run seeded by `u` itself, as long as `u` lasts.
  * `unif_vec_list`: the entries of a uniform vector are a uniform list.
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

variable {D F α : Type} [DecidableEq D] [Zero F]

/-- Answer a point through its position. -/
def relab (u : List F) : QueryImpl (D →ₒ F) (OracleComp (D →ₒ ℕ)) := fun p =>
  (fun t => u.getD t 0) <$> liftM (OracleSpec.query (spec := D →ₒ ℕ) p)

/-- **Positions read through `u` are the seed `u`.** -/
theorem runSeed_relab (u : List F) (oa : OracleComp (D →ₒ F) α) :
    ∀ q, oa.IsQueryBoundP (fun _ => True) q →
    ∀ (Cp : (D →ₒ ℕ).QueryCache) (Cv : (D →ₒ F).QueryCache) (log : List D) (k : ℕ),
      (∀ p, Cv p = (Cp p).map (fun t => u.getD t 0)) → k + q ≤ u.length →
      (runSeed (simulateQ (relab u) oa) (Cp, List.range' k (u.length - k), log)).1 =
        (runSeed oa (Cv, u.drop k, log)).1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _ _ _ _; rfl
  | query_bind x kk ih =>
    intro q hq Cp Cv log k hC hk
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [ite_true, not_true_eq_false, false_or] at hq
    have hq1 := hq.1
    rw [simulateQ_bind, simulateQ_spec_query, runSeed_query_bind]
    rw [show relab u x = (liftM (OracleSpec.query (spec := D →ₒ ℕ) x) >>= fun t =>
      pure (u.getD t 0)) from by
        simp [relab, map_eq_bind_pure_comp], bind_assoc, runSeed_query_bind]
    simp only [pure_bind]
    rcases hp : Cp x with _ | t
    · have hv : Cv x = none := by rw [hC, hp]; rfl
      have hlen : u.length - k = (u.length - (k + 1)) + 1 := by omega
      have hku : k < u.length := by omega
      unfold seedStep
      rw [hp, hv]
      simp only
      rw [hlen, List.range'_succ]
      simp only
      rw [List.drop_eq_getElem_cons hku]
      simp only
      have hget : u.getD k 0 = u[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku]; rfl
      rw [hget]
      refine ih u[k] (q - 1) (hq.2 _) (Cp.cacheQuery x k) (Cv.cacheQuery x u[k]) (log ++ [x])
        (k + 1) (fun p => ?_) (by omega)
      by_cases hpx : p = x
      · subst hpx
        rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
        simp only [Option.map_some]
        rw [hget]
      · have h1 : (Cv.cacheQuery x u[k]).toFn p = Cv.toFn p := QueryCache.cacheQuery_of_ne _ _ hpx
        have h2 : (Cp.cacheQuery x k).toFn p = Cp.toFn p := QueryCache.cacheQuery_of_ne _ _ hpx
        rw [h1, h2, hC]
    · have hv : Cv x = some (u.getD t 0) := by rw [hC, hp]; rfl
      unfold seedStep
      rw [hp, hv]
      exact ih _ q (by
        have := hq.2 (u.getD t 0)
        exact this.mono (by omega)) _ _ _ k hC (by omega)

section unif

variable {F : Type} [SampleableType F]

omit [SampleableType F] in
theorem cons_bijective (L : ℕ) :
    Function.Bijective (fun p : F × (Fin L → F) => (Fin.cons p.1 p.2 : Fin (L + 1) → F)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun w => (w 0, Fin.tail w), fun p => ?_, fun w => ?_⟩
  · simp
  · simp

/-- A uniform vector splits into its first entry and the rest. -/
theorem unif_cons {β : Type} (L : ℕ) (k : (Fin (L + 1) → F) → ProbComp β) :
    (($ᵗ (Fin (L + 1) → F) : ProbComp _) >>= k) =ᵈ
      (($ᵗ F : ProbComp F) >>= fun v => ($ᵗ (Fin L → F) : ProbComp _) >>= fun w =>
        k (Fin.cons v w)) := by
  have e1 :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (cons_bijective (F := F) L)).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  exact e1.symm

/-- **The entries of a uniform vector are a uniform list.** -/
theorem unif_vec_list {β : Type} (L : ℕ) (k : List F → ProbComp β) :
    (($ᵗ (Fin L → F) : ProbComp _) >>= fun w => k (List.ofFn w)) =ᵈ
        (Frost.ROM.unifList F L >>= k) := by
  induction L generalizing k with
  | zero =>
    simp only [List.ofFn_zero, Frost.ROM.unifList, pure_bind]
    exact bind_const_evalDistEq' _ _
  | succ L ih =>
    refine (unif_cons L _).trans ?_
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Frost.ROM.unifList, bind_assoc]
    refine EvalDistEq.bind_right _ fun v => ?_
    have := ih (fun vs => k (v :: vs))
    simp only [pure_bind]
    exact this

end unif

end Frost.Plain.PedPoP
