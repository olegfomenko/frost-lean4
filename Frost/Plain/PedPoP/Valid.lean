import Frost.Plain.PedPoP.Bound

/-!
  # Plain FROST with PedPoP: a successful run has extractable proofs

  Facts about the deterministic seeded oracle (answers stay cached; a point cached since the
  start is logged; the log grows by at most one entry per query), and their consequence
  `pp_valid`: when the seeded PedPoP run succeeds, every corrupted proof is valid and its
  challenge was among the first `Q` fresh answers, the precondition of the extraction bound.
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {D F α : Type} [DecidableEq D] [Zero F]

/-- A seeded step keeps every cached answer. -/
theorem seedStep_cache_mono (x : D) (st : SeedState D F) {y : D} {v : F} (hy : st.1 y = some v) :
    (seedStep x st).2.1 y = some v := by
  unfold seedStep
  cases hx : st.1 x with
  | some w => exact hy
  | none =>
    have hne : y ≠ x := fun e => by rw [e, hx] at hy; cases hy
    cases st.2.1 with
    | nil => simp [QueryCache.cacheQuery_of_ne _ _ hne, hy]
    | cons w rest => simp [QueryCache.cacheQuery_of_ne _ _ hne, hy]

/-- After a seeded step at `x`, the cache holds at `x` the answer that the step returned. -/
theorem seedStep_cache_self (x : D) (st : SeedState D F) :
    (seedStep x st).2.1 x = some (seedStep x st).1 := by
  unfold seedStep
  cases hx : st.1 x with
  | some w => exact hx
  | none =>
    cases st.2.1 with
    | nil => simp
    | cons w rest => simp

/-- A seeded run keeps every cached answer. -/
theorem runSeed_cache_mono (oa : OracleComp (D →ₒ F) α) :
    ∀ (st : SeedState D F) {y : D} {v : F}, st.1 y = some v → (runSeed oa st).2.1 y = some v := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st y v hy; exact hy
  | query_bind x k ih =>
    intro st y v hy
    rw [runSeed_query_bind]
    exact ih _ _ (seedStep_cache_mono x st hy)

/-- Every point cached and not in the starting cache `c0` is logged. -/
def LogInv (c0 : (D →ₒ F).QueryCache) (st : SeedState D F) : Prop :=
  ∀ y, (st.1 y).isSome → c0 y = none → y ∈ st.2.2

/-- A seeded step preserves `LogInv c0`. -/
theorem logInv_seedStep (c0 : (D →ₒ F).QueryCache) (x : D) (st : SeedState D F)
    (hI : LogInv c0 st) : LogInv c0 (seedStep x st).2 := by
  rcases st with ⟨cache, seed, lg⟩
  intro y hy hc
  unfold seedStep at hy ⊢
  simp only at hy hI ⊢
  cases hx : cache x with
  | some w => simp only [hx] at hy ⊢; exact hI y hy hc
  | none =>
    simp only [hx] at hy ⊢
    by_cases hyx : y = x
    · subst hyx
      cases seed <;> simp
    · cases seed with
      | nil =>
        simp only [QueryCache.cacheQuery_of_ne _ _ hyx] at hy ⊢
        exact List.mem_append_left _ (hI y hy hc)
      | cons w rest =>
        simp only [QueryCache.cacheQuery_of_ne _ _ hyx] at hy ⊢
        exact List.mem_append_left _ (hI y hy hc)

/-- A seeded run preserves `LogInv c0`: every point cached at its end and not in `c0` is in the
final log, if this held at its start. -/
theorem logInv_runSeed (c0 : (D →ₒ F).QueryCache) (oa : OracleComp (D →ₒ F) α) :
    ∀ st, LogInv c0 st → LogInv c0 (runSeed oa st).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st h; exact h
  | query_bind x k ih =>
    intro st hI
    rw [runSeed_query_bind]
    exact ih _ _ (logInv_seedStep c0 x st hI)

/-- A seeded step extends the log by at most one point. -/
theorem seedStep_log_length (x : D) (st : SeedState D F) :
    (seedStep x st).2.2.2.length ≤ st.2.2.length + 1 := by
  unfold seedStep
  cases st.1 x with
  | some w => simp
  | none => cases st.2.1 <;> simp

/-- A seeded run of a computation making at most `n` queries extends the log by at most `n`
points. -/
theorem runSeed_log_length (oa : OracleComp (D →ₒ F) α) :
    ∀ n, oa.IsQueryBoundP (fun _ => True) n → ∀ st : SeedState D F,
      (runSeed oa st).2.2.2.length ≤ st.2.2.length + n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ st; simp
  | query_bind x k ih =>
    intro n hn st
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [not_true_eq_false, false_or, ite_true] at hn
    rw [runSeed_query_bind]
    have := ih (seedStep x st).1 (n - 1) (hn.2 _) (seedStep x st).2
    have := seedStep_log_length x st
    omega

end Frost.Plain.PedPoP

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}
  [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq M] in
/-- **An accepting verification caches valid challenges** for every corrupted proof. -/
theorem kgVerify_valid (Hp : PD n G M → F) (bc : Fin n → Round1Msg (d + 1) F G)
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

end Frost.Plain.PedPoP

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F] [Inhabited M]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq F] [SampleableType F] [Inhabited M] in
/-- **A successful seeded PedPoP run has extractable proofs.** -/
theorem pp_valid {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS)
    (Q : ℕ) (hQ : q₁ + d ≤ Q) (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F) (τ : BTape A)
    (Hp : PD n G M → F) (hpp : ppSeed S e h A f ns τ Hp = true) (l : Fin n) (hl : l ∈ corrSet e) :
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
    (Q N : ℕ) (hQ : q₁ + d ≤ Q) (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F) (τ : BTape A)
    (Hp : PD n G M → F) (hu : τ.u.length = Q) (hvs : ∀ v ∈ τ.vs, v.length = Q)
    (hpp : ppSeed S e h A f ns τ Hp = true) (hext : ¬ ExtOK S e h A Q N f τ Hp) :
    ExtFail S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u τ.vs := by
  refine ⟨fun l hl => pp_valid S e h hA Q hQ f ns τ Hp hpp l hl, fun hall => hext ?_⟩
  exact extOK_of_all S e h A Q N (q₁ + d) f τ Hp
    (subP_bound Hp _ _ (kgComp_boundL (S := S) (e := e) hA τ.ω (hbT S e h f τ)))
    (by omega) (by omega) (fun v hv => by rw [hvs v hv]; omega) hall

end Frost.Plain.PedPoP
