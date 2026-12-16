import Frost.Inter.PedPoP.Bound

/-!
  # FROST-Interactive with PedPoP: a successful run has extractable proofs

  `pp_valid`: when the seeded PedPoP run succeeds, every corrupted proof is valid and its
  challenge was among the first `Q` fresh answers, the precondition of the extraction bound.
  It follows from facts about the deterministic seeded oracle (answers stay cached; a point
  cached since the start is logged; the log grows by at most one entry per query), which are
  proved in `Frost/Plain/PedPoP/Valid.lean` and imported here.

  Checked claims: `kgVerify_valid`, `pp_valid`, `extFail_of_pp`.
-/

open OracleComp OracleSpec

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {D F α : Type} [DecidableEq D] [Zero F]

end Frost.Inter.PedPoP

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}
  [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq M] in
/-- **An accepting verification caches valid challenges** for every corrupted proof. -/
theorem kgVerify_valid (Hp : IDom n π F G M → F) (bc : Fin n → Round1Msg (d + 1) F G)
    (xs : List (Fin n)) :
    ∀ st : SeedState (KD n G) F,
      (runSeed (subP Hp (xs.allM fun l => do
        let c ← kq (M := M) (kgPt bc l)
        pure (decide (kgOk S.g bc l c)))) st).1 = true →
      ∀ l ∈ xs, ∃ c, (runSeed (subP Hp (xs.allM fun l => do
        let c ← kq (M := M) (kgPt bc l)
        pure (decide (kgOk S.g bc l c)))) st).2.1 (kgPt bc l) = some c ∧ kgOk S.g bc l c := by
  induction xs with
  | nil => intro st _ l hl; simp at hl
  | cons x xs ih =>
    intro st hok
    rw [List.allM_cons] at hok ⊢
    simp only [kq, bind_assoc, pure_bind] at hok ⊢
    rw [subP_query_inl, runSeed_query_bind] at hok ⊢
    set st1 := (seedStep (kgPt bc x) st).2
    set c1 := (seedStep (kgPt bc x) st).1
    by_cases hx : kgOk S.g bc x c1
    · simp only [hx, decide_true, ite_true] at hok ⊢
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨c1, runSeed_cache_mono _ st1 (seedStep_cache_self _ st), hx⟩
      · exact ih st1 hok l hl
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false] at hok
      exact absurd hok (by simp)

end Frost.Inter.PedPoP

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F] [Inhabited M]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [SampleableType F] [Inhabited M] in
/-- **A successful seeded PedPoP run has extractable proofs.** -/
theorem pp_valid {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS)
    (Q : ℕ) (hQ : q₁ + d ≤ Q) (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (τ : BTape A)
    (Hp : IDom n π F G M → F) (hpp : ppSeed S e h A f ns ks τ Hp = true) (l : Fin n)
        (hl : l ∈ corrSet e) :
    ValidObs (kgTgt (A := A)) (kgValid S A) l
        (zOf S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) τ.u) ∧
      ∃ s < Q, posOf (kgTgt (A := A)) l
        (zOf S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) τ.u) = some s := by
  unfold ppSeed ppBody at hpp
  rw [subP_bind, runSeed_bind] at hpp
  set R1 := runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, []) with hR1
  have hok : R1.1.2.2 = true := by
    by_contra hc
    rw [ite_eq_right hc] at hpp
    exact absurd hpp (by simp)
  set R0 := runSeed (subP Hp (A.kg1 τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, []) with hR0
  set Rv := runSeed (subP Hp (kgVerify S e (M := M) R0.1.2)) R0.2 with hRv
  have hdec : R1 = ((R0.1.1, R0.1.2, Rv.1), Rv.2) := by
    rw [hR1]; unfold kgComp
    rw [subP_bind, runSeed_bind, subP_bind, runSeed_bind]
    rfl
  rw [hdec] at hok
  have hmem : l ∈ corrL e := by simp [corrL, hl]
  obtain ⟨c, hc, hkc⟩ := kgVerify_valid S Hp R0.1.2 (corrL e) R0.2 hok l hmem
  have hz : zOf S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) τ.u = seedObs R1 := rfl
  rw [hz, hdec]
  refine ⟨⟨c, hc, hkc⟩, ?_⟩
  -- the target is logged
  have hI : LogInv (c0T S e h f τ) ((c0T S e h f τ, τ.u, []) : SeedState (KD n G) F) := by
    intro y hy hc0
    simp only at hy
    rw [hc0] at hy
    cases hy
  have hI' := logInv_runSeed _ (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) _ hI
  rw [← hR1, hdec] at hI'
  have hnot : c0T S e h f τ (kgPt R0.1.2 l) = none := by
    unfold c0T c0B
    simp [QueryCache.ofFn_apply, kgPt, hl]
  have hlog : kgPt R0.1.2 l ∈ Rv.2.2.2 := hI' _ (Option.isSome_iff_exists.2 ⟨c, hc⟩) hnot
  have hlen := runSeed_log_length _ (q₁ + d)
    (subP_bound Hp _ _ (kgComp_boundL (S := S) (e := e) hA τ.ω (hbT S e h f τ)))
    (c0T S e h f τ, τ.u, [])
  rw [← hR1, hdec] at hlen
  simp only [List.length_nil, zero_add] at hlen
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hlog)
  obtain ⟨hsl, -, -⟩ := List.idxOf?_eq_some_iff.1 hs
  exact ⟨s, by omega, hs⟩

/-- **A PedPoP success without correct extraction is an extraction failure.** -/
theorem extFail_of_pp {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS)
    (Q N : ℕ) (hQ : q₁ + d ≤ Q) (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (τ : BTape A)
    (Hp : IDom n π F G M → F) (hu : τ.u.length = Q) (hvs : ∀ v ∈ τ.vs, v.length = Q)
    (hpp : ppSeed S e h A f ns ks τ Hp = true) (hext : ¬ ExtOK S e h A Q N f τ Hp) :
    ExtFail S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u τ.vs := by
  refine ⟨fun l hl => pp_valid S e h hA Q hQ f ns ks τ Hp hpp l hl, fun hall => hext ?_⟩
  exact extOK_of_all S e h A Q N (q₁ + d) f τ Hp
    (subP_bound Hp _ _ (kgComp_boundL (S := S) (e := e) hA τ.ω (hbT S e h f τ)))
    (by omega) (by omega) (fun v hv => by rw [hvs v hv]; omega) hall

end Frost.Inter.PedPoP
