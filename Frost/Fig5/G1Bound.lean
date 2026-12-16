import Frost.Fig5.Prob
import Frost.Fig5.Bound

/-!
  # FROST-Interactive, exact Fig. 5: the hybrid G1 under OMDL

  `g1_omdl`: for the hybrid `G1` (`oa1`, eager random oracle on all its points), a forger making
  at most `q_H` hash queries and `q_O` requests, success probability `ε` and
  `q = q_H + q_O · reqCost n π 1 1 + 1`, the named OMDL adversary `cached (red5 S e A)` against
  `L + 1` challenges, `L = 2 q_O (2π + 2)`, succeeds with probability at least
  `ε (ε / q - 1/|F|) - (2q)² / |F| - q / |F|`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter Frost.Plain.PedPoP

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## Counting for the runs of the analysis -/

section count

variable (A : Forger5 n π F G M) {qH qO : ℕ}
  (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
  (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)

/-- The nonce points of one run. -/
abbrev qd5 (n π qO : ℕ) : ℕ := qO * reqCost n π 0 1

/-- The challenges of the reduction, less one. -/
abbrev Lc5 (n π qO : ℕ) : ℕ := 2 * qd5 n π qO

/-- All points of one run. -/
abbrev q5 (n π qH qO : ℕ) : ℕ := qH + qO * reqCost n π 1 1 + 1

omit [DecidableEq M] in
include hH hO in
theorem gameRun_boundD (sh : Fin n → F) (Y : G) (ω : A.Tape) (cs : Fin n → F) (Ys : Fin n → G) :
    ((simulateQ (game1 S e (NB := NB) sh Y) (A.main ω cs Y Ys)).run St1.init).IsQueryBoundP
      (fun t => t.isRight = true) (qd5 n π qO) := by
  classical
  have := gameRun1_bound S e (fun t : D1 n π NB F G M => t.isRight = true) 0 1
    (fun o h => by simp at h) (fun _ _ => Nat.one_pos) sh Y (A.main ω cs Y Ys) qH qO
    (hH _ _ _ _) (hO _ _ _ _) St1.init
  simpa using this

omit [DecidableEq M] in
include hH hO in
theorem oa1_boundD (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    (oa1 S e (NB := NB) A ω sh Y).IsQueryBoundP (fun t => t.isRight = true) (qd5 n π qO) := by
  classical
  unfold oa1
  refine (isQueryBoundP_bind (gameRun_boundD S e A hH hO sh Y ω _ _) fun _ _ =>
    isQueryBoundP_bind (show (q1 _).IsQueryBoundP _ 0 by
      unfold q1; rw [isQueryBoundP_query_iff]; simp [fwd]) fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by omega)

omit [DecidableEq M] in
include hH hO in
theorem oa1_boundT (ω : A.Tape) (sh : Fin n → F) (Y : G) :
    (oa1 S e (NB := NB) A ω sh Y).IsQueryBoundP (fun _ => True) (q5 n π qH qO) := by
  classical
  unfold oa1
  have := gameRun1_bound S e (fun _ : D1 n π NB F G M => True) 1 1 (fun _ _ => Nat.one_pos)
    (fun _ _ => Nat.one_pos) sh Y (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) qH qO
    (hH _ _ _ _) (hO _ _ _ _) St1.init
  refine (isQueryBoundP_bind this fun _ _ =>
    isQueryBoundP_bind (show (q1 _).IsQueryBoundP _ 1 by
      unfold q1; rw [isQueryBoundP_query_iff]; simp) fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by simp)

include hH hO in
theorem oa1_log_le (ω : A.Tape) (sh : Fin n → F) (Y : G) (H : D1 n π NB F G M → F) :
    (logH H (oa1 S e (NB := NB) A ω sh Y)).length ≤ q5 n π qH qO := by
  simpa [logH] using runH_log_length H _ _ (oa1_boundT S e A hH hO ω sh Y) []

theorem oa1_tgt_logged (ω : A.Tape) (sh : Fin n → F) (Y : G) (H : D1 n π NB F G M → F) :
    tgt1 (outH H (oa1 S e (NB := NB) A ω sh Y)) ∈ logH H (oa1 S e (NB := NB) A ω sh Y) := by
  unfold outH logH oa1
  rw [runH_bind, runH_bind]
  obtain ⟨-, hm⟩ := runH_q_fst H (fwd (qTwo (runH H ((simulateQ (game1 S e (NB := NB) sh Y)
    (A.main ω (corrupt e sh) Y fun i => sh i • S.g)).run St1.init) []).1.1.2.1
    (Y + (runH H ((simulateQ (game1 S e (NB := NB) sh Y) (A.main ω (corrupt e sh) Y
      fun i => sh i • S.g)).run St1.init) []).1.2.off.1 • S.g)
    (runH H ((simulateQ (game1 S e (NB := NB) sh Y) (A.main ω (corrupt e sh) Y
      fun i =>
        sh i • S.g)).run St1.init) []).1.1.1)) (runH H ((simulateQ (game1 S e (NB := NB) sh Y)
    (A.main ω (corrupt e sh) Y fun i => sh i • S.g)).run St1.init) []).2
  rw [runH_pure]
  exact (hm _).mpr (Or.inr rfl)

end count

/-! ## The reduction wins on the good event -/

section red

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype F] [Fintype G] [Fintype M] in
/-- Monotonicity of an event over five independent draws: if `P` implies `Q` pointwise, the
probability of `P` is at most that of `Q`. Used in `omdl_ge5` to pass from the good event to the
reduction's success. -/
theorem prEvent_mono5 {α₁ α₂ α₃ α₄ α₅ : Type} (m₁ : ProbComp α₁) (m₂ : ProbComp α₂)
    (m₃ : ProbComp α₃) (m₄ : ProbComp α₄) (m₅ : ProbComp α₅)
    (P Q : α₁ → α₂ → α₃ → α₄ → α₅ → Prop) (hPQ : ∀ a b c d e, P a b c d e → Q a b c d e) :
    Pr{let a ← m₁; let b ← m₂; let c ← m₃; let d ← m₄; let e ← m₅}[P a b c d e] ≤
      Pr{let a ← m₁; let b ← m₂; let c ← m₃; let d ← m₄; let e ← m₅}[Q a b c d e] := by
  have := prEvent_mono (m₁ >>= fun a => m₂ >>= fun b => m₃ >>= fun c => m₄ >>= fun d =>
      m₅ >>= fun e => pure (a, b, c, d, e))
    (fun w => P w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
    (fun w => Q w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
    (fun w hw => hPQ _ _ _ _ _ hw)
  simp only [map_bind, map_pure] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact this

variable (A : Forger5 n π F G M) {qH qO : ℕ}
  (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
  (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)

include hH hO in
/-- **The reduction wins on the good event of its analysis.** -/
theorem omdl_ge5 (hinj : Function.Injective (· • S.g : F → G)) :
    Pr{let xs ← ($ᵗ (Fin (Lc5 n π qO + 1) → F) : ProbComp _); let ω ← A.gen;
        let σ ← ($ᵗ (Fin d → F) : ProbComp _); let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _);
        let c' ← ($ᵗ F : ProbComp F)}[Good5 S e (NB := NB) A ω xs σ (hR S e Kf xs σ A ω c') c'] ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := NB) A))}[b = true] := by
  rw [omdlExp_cached]
  unfold omdlDist
  have eB := EvalDistEq.bind_right ($ᵗ (Fin (Lc5 n π qO + 1) → F) : ProbComp _) fun xs =>
    (red5_sim S e (NB := NB) hinj A xs).bind_left (fun z =>
      (pure (decide (z.1 = xs ∧ z.2.card ≤ Lc5 n π qO)) : ProbComp Bool))
  rw [eB.prEvent_eq (fun b => b = true)]
  simp only [bind_assoc, pure_bind]
  have hm := prEvent_mono5 ($ᵗ (Fin (Lc5 n π qO + 1) → F) : ProbComp _) A.gen
    ($ᵗ (Fin d → F) : ProbComp _) ($ᵗ (Oth n π NB F G M → F) : ProbComp _) ($ᵗ F : ProbComp F)
    (fun xs ω σ Kf c' => Good5 S e (NB := NB) A ω xs σ (hR S e Kf xs σ A ω c') c')
    (fun xs ω σ Kf c' => (outB5 S e Kf xs σ A ω c').1 = xs ∧
      (outB5 S e Kf xs σ A ω c').2.card ≤ Lc5 n π qO)
    (fun xs ω σ Kf c' hw => outB5_good S e hinj A ω xs σ Kf c'
      (by rw [mainR_eq]; exact gameRun_boundD S e A hH hO _ _ ω _ _) le_rfl hw)
  refine le_trans hm (le_of_eq ?_)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, decide_eq_true_eq]

end red

/-! ## The good event as an eager experiment on the hybrid -/

section eager

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M] (A : Forger5 n π F G M)

/-- The dealer's polynomial and the forger's tape. -/
noncomputable def secS1 : ProbComp ((Fin (d + 1) → F) × A.Tape) := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ω ← A.gen
  pure (f, ω)

/-- The hybrid run for a dealer's polynomial and a tape. -/
noncomputable def oaS1 (s : (Fin (d + 1) → F) × A.Tape) :
    OracleComp (H1 n π NB F G M) (Res1 n π NB F G M) :=
  oa1 S e (NB := NB) A s.2 (fun i => evalCoeffs s.1 (S.pt i)) (s.1 0 • S.g)

/-- The good event of a run. -/
def GoodE (oa : OracleComp (H1 n π NB F G M) (Res1 n π NB F G M)) (H : D1 n π NB F G M → F)
    (c : F) : Prop :=
  ForkOK oa tgt1 (Win1 S) H c ∧ ¬ CrossD tgt1 oa H c ∧ ¬ BadB H (logH H oa)

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] [DecidableEq M] in
theorem oaGx_eq (ω : A.Tape) (σ : Fin d → F) (x0 : F) :
    oaGx S e (NB := NB) A ω σ x0 = oaS1 S e (NB := NB) A (polyOf S e x0 σ, ω) := by
  unfold oaGx oaS1
  simp only
  rw [polyOf_zero]
  congr 1
  funext i
  exact shareF_eq_eval S e _ _ _

omit [Fintype F] [Fintype G] [Fintype M] in
theorem good5_eq [Finite M] [Finite G] [Finite F] {Lc : ℕ} (ω : A.Tape) (xs : Fin (Lc + 1) → F)
    (σ : Fin d → F)
    (Kf : Oth n π NB F G M → F) (c' : F) :
    Good5 S e (NB := NB) A ω xs σ (hR S e Kf xs σ A ω c') c' =
      GoodOut S c' (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1 := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [runPos_combL]
  exact propext (good_iff S e A ω σ _ (xs 0) c').symm

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
theorem combL_boundD {qd : ℕ} (ω : A.Tape) (σ : Fin d → F) (x0 c' : F)
    (h : (oaGx S e (NB := NB) A ω σ x0).IsQueryBoundP (fun t => t.isRight = true) qd) :
    (combL S e (NB := NB) A ω σ x0 c').IsQueryBoundP (fun t => t.isRight = true) (2 * qd) := by
  unfold combL withLog
  exact (isQueryBoundP_bind (withLog_bound _ _ qd h []) fun _ _ =>
    isQueryBoundP_bind (ovImpl_bound _ _ _ _ qd (withLog_bound _ _ qd h [])) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)

omit [Fintype G] [Fintype M] in
theorem inner_eager [Finite M] [Finite G] {Lc qd : ℕ} (ω : A.Tape) (σ : Fin d → F)
    (Kf : Oth n π NB F G M → F) (c' : F)
    (h : ∀ x0, (oaGx S e (NB := NB) A ω σ x0).IsQueryBoundP (fun t => t.isRight = true) qd)
    (hL : 2 * qd ≤ Lc) :
    (do
      let xs ← ($ᵗ (Fin (Lc + 1) → F) : ProbComp _)
      pure (GoodOut S c' (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1)) =ᵈ
    (do
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  have e1 := (runPos_eager Kf Lc (fun x0 => combL S e (NB := NB) A ω σ x0 c')
    (fun x0 => combL_boundD S e A ω σ x0 c' (h x0)) hL).bind_left
    (fun z => (pure (GoodOut S c' z.2) : ProbComp Prop))
  simp only [bind_assoc, pure_bind] at e1
  refine e1.trans ?_
  simp only [good_iff]
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [Fintype F] in
/-- A uniform function on a sum is a pair of uniform functions. -/
theorem unif_sum {α β γ : Type} [Fintype α] [Fintype β]
    (k : (α ⊕ β → F) → ProbComp γ) :
    (do
      let f ← ($ᵗ (α → F) : ProbComp _)
      let g ← ($ᵗ (β → F) : ProbComp _)
      k (Sum.elim f g)) =ᵈ (($ᵗ (α ⊕ β → F) : ProbComp _) >>= k) := by
  classical
  have hb : Function.Bijective (fun p : (α → F) × (β → F) => Sum.elim p.1 p.2) :=
    (Equiv.sumArrowEquivProdArrow α β F).symm.bijective
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  exact e1

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype G] [Fintype M] [Fintype F] in
theorem unif_poly {β : Type} (k : (Fin (d + 1) → F) → ProbComp β) :
    (do
      let x0 ← ($ᵗ F : ProbComp F)
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      k (polyOf S e x0 σ)) =ᵈ (($ᵗ (Fin (d + 1) → F) : ProbComp _) >>= k) := by
  have e1 :=
      (SampleableType.map_uniformSample_evalDistEq_of_bijective (polyB_bijective S e)).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  exact e1

/-- **The reduction's good event is the hybrid's eager good event.** -/
theorem good_prob_eq {Lc qd : ℕ}
    (h : ∀ ω σ x0, (oaGx S e (NB := NB) A ω σ x0).IsQueryBoundP (fun t => t.isRight = true) qd)
    (hL : 2 * qd ≤ Lc) :
    Pr{let xs ← ($ᵗ (Fin (Lc + 1) → F) : ProbComp _); let ω ← A.gen;
        let σ ← ($ᵗ (Fin d → F) : ProbComp _); let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _);
        let c' ← ($ᵗ F : ProbComp F)}[Good5 S e (NB := NB) A ω xs σ (hR S e Kf xs σ A ω c') c'] =
      Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _);
          let c ← ($ᵗ F : ProbComp F)}[GoodE S (oaS1 S e (NB := NB) A s) H c] := by
  simp only [good5_eq]
  have s1 : (do
      let xs ← ($ᵗ (Fin (Lc + 1) → F) : ProbComp _)
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodOut S c' (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1)) =ᵈ
    (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      let xs ← ($ᵗ (Fin (Lc + 1) → F) : ProbComp _)
      pure (GoodOut S c' (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1)) := by
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ω => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun σ => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun Kf => ?_)
    exact EvalDistEq.bind_bind_swap _ _ _
  have s2 : (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      let xs ← ($ᵗ (Fin (Lc + 1) → F) : ProbComp _)
      pure (GoodOut S c' (runPos Kf xs (combL S e (NB := NB) A ω σ (xs 0) c') (ps0 Lc)).1)) =ᵈ
    (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) :=
    EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ =>
      EvalDistEq.bind_right _ fun Kf => EvalDistEq.bind_right _ fun c' =>
        inner_eager S e A ω σ Kf c' (h ω σ) hL
  have s3 : (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) =ᵈ
    (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) := by
    refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ =>
      EvalDistEq.bind_right _ fun Kf => ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun x0 => ?_)
    exact EvalDistEq.bind_bind_swap _ _ _
  have s4 : (do
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let x0 ← ($ᵗ F : ProbComp F)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) =ᵈ
    (do
      let x0 ← ($ᵗ F : ProbComp F)
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) := by
    refine (EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ =>
      EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_bind_swap _ _ _
  have s5 : (do
      let x0 ← ($ᵗ F : ProbComp F)
      let ω ← A.gen
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let Kf ← ($ᵗ (Oth n π NB F G M → F) : ProbComp _)
      let Hde ← ($ᵗ (DEp n π NB F → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaGx S e (NB := NB) A ω σ x0) (Sum.elim Kf Hde) c')) =ᵈ
    (do
      let x0 ← ($ᵗ F : ProbComp F)
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaS1 S e (NB := NB) A (polyOf S e x0 σ, ω)) H c')) := by
    refine EvalDistEq.bind_right _ fun x0 => ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun σ =>
      EvalDistEq.bind_right _ fun ω => ?_)
    simp only [oaGx_eq]
    exact unif_sum (fun H => do
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaS1 S e (NB := NB) A (polyOf S e x0 σ, ω)) H c'))
  have s6 : (do
      let x0 ← ($ᵗ F : ProbComp F)
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaS1 S e (NB := NB) A (polyOf S e x0 σ, ω)) H c')) =ᵈ
    (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
      let c ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaS1 S e (NB := NB) A (f, ω)) H c)) :=
    unif_poly S e (fun f => do
      let ω ← A.gen
      let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
      let c' ← ($ᵗ F : ProbComp F)
      pure (GoodE S (oaS1 S e (NB := NB) A (f, ω)) H c'))
  have chain := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have := chain.prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
  simp only [secS1, bind_assoc, pure_bind]
  exact this

end eager

/-! ## The bound for the hybrid -/

section thm

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
  [Fintype F] [Fintype G] [Fintype M] in
theorem prEvent_const3 {α β γ : Type} (m₁ : ProbComp α) (m₂ : ProbComp β) (m₃ : ProbComp γ)
    (Q : α → β → Prop) :
    Pr{let a ← m₁; let b ← m₂; let _c ← m₃}[Q a b] = Pr{let a ← m₁; let b ← m₂}[Q a b] := by
  have e1 : (do let a ← m₁; let b ← m₂; let _c ← m₃; pure (Q a b) : ProbComp Prop) =ᵈ
      (do let a ← m₁; let b ← m₂; pure (Q a b)) :=
    EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b =>
      bind_const_evalDistEq' m₃ (pure (Q a b))
  have := e1.prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
  exact this

variable (A : Forger5 n π F G M) {qH qO : ℕ}
  (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
  (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)

include hH hO in
/-- **The hybrid `G1` is secure under OMDL.** For a forger making at most `q_H` hash queries and
`q_O` requests with eager acceptance probability `ε` in `G1` and `q = q5 n π q_H q_O`, the named
OMDL adversary `cached (red5 S e A)` against `Lc5 n π q_O + 1` challenges succeeds with
probability at least `ε (ε / q - 1/|F|) - (2q)² / |F| - q / |F|`. -/
theorem g1_omdl (hinj : Function.Injective (· • S.g : F → G)) :
    Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)}[
        Acc (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H] *
        (Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)}[
          Acc (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H] / (q5 n π qH qO : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
      (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := NB) A))}[b = true] := by
  classical
  set q := q5 n π qH qO with hqdef
  have hq : ∀ s H, (logH H (oaS1 S e (NB := NB) A s)).length ≤ q := fun s H =>
    oa1_log_le S e A hH hO _ _ _ H
  have hfork := localFork (secS1 A) (oaS1 S e (NB := NB) A) tgt1 (Win1 S) q hq
    (fun s H _ => oa1_tgt_logged S e A _ _ _ H)
  have hcross := crossCollision (secS1 A) (oaS1 S e (NB := NB) A) tgt1 q hq
  have hzero := zeroHit (secS1 A) (oaS1 S e (NB := NB) A)
    (fun x : D1 n π NB F G M => ∃ i b K k, x = oPt i b K k 1) q hq
  have hge := omdl_ge5 S e (NB := NB) A hH hO hinj
  rw [good_prob_eq S e A (qd := qd5 n π qO) (fun ω σ x0 => oa1_boundD S e A hH hO ω _ _) le_rfl]
    at hge
  have hs1 := prEvent_split3 (secS1 A) ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) (fun s H c => ForkOK (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H c)
    (fun s H c => CrossD tgt1 (oaS1 S e (NB := NB) A s) H c)
  have hs2 := prEvent_split3 (secS1 A) ($ᵗ (D1 n π NB F G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) (fun s H c => ForkOK (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H c ∧
      ¬ CrossD tgt1 (oaS1 S e (NB := NB) A s) H c)
    (fun s H _ => BadB H (logH H (oaS1 S e (NB := NB) A s)))
  have hb : Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _);
                let _c ← ($ᵗ F : ProbComp F)}[BadB H (logH H (oaS1 S e (NB := NB) A s))] ≤
      (q : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hbe : ∀ (H : D1 n π NB F G M → F) (L : List (D1 n π NB F G M)), BadB H L =
        ∃ x ∈ L, (∃ i b K k, x = oPt i b K k 1) ∧ H x = 0 := fun H L => propext
      ⟨fun ⟨i, b, K, k, hm, h0⟩ => ⟨_, hm, ⟨i, b, K, k, rfl⟩, h0⟩,
        fun ⟨_, hm, ⟨i, b, K, k, hx⟩, h0⟩ => ⟨i, b, K, k, hx ▸ hm, hx ▸ h0⟩⟩
    rw [prEvent_const3]
    simp only [hbe]
    exact hzero
  have hg : Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _);
                let c ← ($ᵗ F : ProbComp F)}[(ForkOK (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H c ∧
        ¬ CrossD tgt1 (oaS1 S e (NB := NB) A s) H c) ∧
        ¬ BadB H (logH H (oaS1 S e (NB := NB) A s))] =
      Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _);
          let c ← ($ᵗ F : ProbComp F)}[GoodE S (oaS1 S e (NB := NB) A s) H c] := by
    simp only [and_assoc]; rfl
  rw [hg] at hs2
  rw [tsub_le_iff_right, tsub_le_iff_right]
  calc _ ≤ _ := hfork
    _ ≤ _ := hs1
    _ ≤ _ := add_le_add hs2 le_rfl
    _ ≤ Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := NB) A))}[b = true] +
          (q : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ +
          ((2 * q : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
      refine add_le_add (add_le_add hge hb) ?_
      refine le_trans hcross (le_of_eq ?_)
      push_cast; ring

end thm

end Frost.Fig5
