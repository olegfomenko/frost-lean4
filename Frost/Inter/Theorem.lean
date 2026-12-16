import Frost.Inter.Core
import Frost.Plain.Theorem

/-!
  # FROST-Interactive is unforgeable under OMDL (random-oracle model), any threshold

  `frostInter_omdl`: for `n` participants, threshold `d + 1`, the `d` corrupted participants `e`,
  `K` tuples per participant, a forger making at most `q_H` hash queries and `q_O` requests to the
  honest participants with success probability `ε` in `realGameI` (strong win condition `WinI`),
  and `q = q_H + 2n q_O + 1`, the named OMDL adversary `cached (redI S e A)` against `2nK + 1`
  challenges succeeds with probability at least `ε (ε / q - 1/|F|) - (2q)² / |F|`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Inter

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-! ## Query counting -/

section bounds

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem iq_bound (x : IDom n π F G M) : (iq (F := F) x).IsQueryBoundP (fun _ => True) 1 := by
  simp [iq]

omit [DecidableEq M] in
theorem allM_boundI (Φ : F) (Ks : Fin n → F) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (xs : List (Fin n)) :
    (xs.allM fun l => do
        let c ← iq (G := G) (M := M) (pFour l Φ)
        let Kl ← iq (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))).IsQueryBoundP (fun _ => True)
      (2 * xs.length) := by
  classical
  induction xs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons x xs ih =>
    rw [List.allM_cons]
    refine (isQueryBoundP_bind (isQueryBoundP_bind (iq_bound _) fun _ _ =>
      isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0) fun b _ => ?_).mono
      (show 1 + (1 + 0) + 2 * xs.length ≤ 2 * (x :: xs).length by simp; omega)
    cases b
    · exact isQueryBoundP_pure _ _ _
    · exact ih

/-- The list `othersI i` of the participants other than `i` has at most `n` entries (a coarse
bound). It gives the `2n` hash queries counted for a `prep3` request in `gameStepI_bound`. -/
theorem othersI_length (i : Fin n) : (othersI i).length ≤ n := by
  unfold othersI
  exact (List.length_filter_le _ _).trans (by simp)

omit [DecidableEq M] in
/-- One step: one hash query for a hash query, at most `2n` for a request. -/
theorem gameStepI_bound (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (t : (ISp n π F G M).Domain) (st : ISt n F G M) :
    ((gameI S e sh Y ns ks t).run st).IsQueryBoundP (fun _ => True)
      (if t.isLeft = true then 1 else 2 * n) := by
  classical
  rcases t with x | q
  · change ((liftM (iq (F := F) x) : StateT (ISt n F G M) (OracleComp (IH n π F G M)) F)).run st
      |>.IsQueryBoundP _ _
    rw [StateT.run_monadLift]
    simp only [monadLift_self, Sum.isLeft_inl, ite_true]
    exact (isQueryBoundP_bind (iq_bound x) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep1 i =>
      change (prep1I S e (π := π) ns ks i st).IsQueryBoundP _ _
      unfold prep1I
      split_ifs
      · exact (isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
          (by have := i.pos; omega)
      · exact isQueryBoundP_pure _ _ _
    | prep2 i Ks =>
      change (prep2I S (π := π) ns ks i Ks st).IsQueryBoundP _ _
      unfold prep2I
      split
      · split_ifs
        · exact (isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_bind (iq_bound _)
            fun _ _ => isQueryBoundP_pure _ _ 0).mono (by have := i.pos; omega)
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | prep3 i LJ =>
      change (prep3I S i LJ st).IsQueryBoundP _ _
      unfold prep3I
      split
      · split
        · exact (isQueryBoundP_bind (allM_boundI S _ _ LJ (othersI i)) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono (by have := othersI_length i; omega)
        · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    | sign1 i m B =>
      change (sign1I S e (π := π) ns i m B st).IsQueryBoundP _ _
      unfold sign1I
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact isQueryBoundP_pure _ _ _
      · rw [ite_eq_right hc]
        split
        · exact isQueryBoundP_pure _ _ _
        · by_cases hnz : NZL i B
          · rw [ite_eq_left hnz]
            exact (isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
              (by have := i.pos; omega)
          · rw [ite_eq_right hnz]; exact isQueryBoundP_pure _ _ _
    | sign2 i j ρs =>
      change (sign2I S (π := π) sh Y ns i j ρs st).IsQueryBoundP _ _
      unfold sign2I
      split
      · exact isQueryBoundP_pure _ _ _
      · split_ifs
        · exact (isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
            (by have := i.pos; omega)
        · exact isQueryBoundP_pure _ _ _
    | setOff Δ δ => exact isQueryBoundP_pure _ _ _

omit [DecidableEq M] in
theorem gameRunI_bound (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) {α : Type} (oa : OracleComp (ISp n π F G M) α) :
    ∀ nH nO, oa.IsQueryBoundP (fun t => t.isLeft = true) nH →
      oa.IsQueryBoundP (fun t => t.isRight = true) nO → ∀ st,
        ((simulateQ (gameI S e sh Y ns ks) oa).run st).IsQueryBoundP (fun _ => True)
          (nH + 2 * n * nO) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro nH nO hH hO st
    rw [isQueryBoundP_query_bind_iff] at hH hO
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hs := gameStepI_bound S e sh Y ns ks t st
    rcases t with x | q
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hH hs
      simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hO
      exact (isQueryBoundP_bind hs fun p _ => ih p.1 (nH - 1) nO (hH.2 _) (hO.2 _) p.2).mono
        (by omega)
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hH hs
      simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hO
      refine (isQueryBoundP_bind hs fun p _ => ih p.1 nH (nO - 1) (hH.2 _) (hO.2 _) p.2).mono ?_
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hO.1
      simp only [Nat.zero_add, Nat.add_sub_cancel]
      ring_nf; omega

/-- A game run logs at most `q_H + 2n q_O + 1` points. -/
theorem oaI_log_le (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (ω : A.Tape) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (H : IDom n π F G M → F) :
    (logH H (oaI S e A ω sh Y ns ks)).length ≤ qH + 2 * n * qO + 1 := by
  have hb : (oaI S e A ω sh Y ns ks).IsQueryBoundP (fun _ => True) (qH + 2 * n * qO + 1) := by
    unfold oaI
    exact isQueryBoundP_bind (gameRunI_bound S e sh Y ns ks _ qH qO (hH _ _ _ _) (hO _ _ _ _) _)
      fun _ _ => isQueryBoundP_bind (iq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0
  simpa [logH] using runH_log_length H _ _ hb []

end bounds

/-! ## The real game as an eager experiment -/

section real

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

/-- The dealer's polynomial, the honest secrets and the proof nonces. -/
noncomputable def secSI0 :
    ProbComp ((Fin (d + 1) → F) × (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)) := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
  let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  pure (f, ns, ks)

/-- The secrets and the forger's tape. -/
noncomputable def secSI (A : IForger n π F G M) :
    ProbComp (((Fin (d + 1) → F) × (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)) ×
      A.Tape) := do
  let s ← secSI0 (n := n) (d := d) (K := K)
  let ω ← A.gen
  pure (s, ω)

/-- The game run for given secrets and tape. -/
noncomputable def oaSI (A : IForger n π F G M)
    (s : ((Fin (d + 1) → F) × (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)) ×
      A.Tape) : OracleComp (IH n π F G M) (IRes n F G M) :=
  oaI S e A s.2 (fun i => evalCoeffs s.1.1 (S.pt i)) (s.1.1 0 • S.g) s.1.2.1 s.1.2.2

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
theorem winI_eq_acc (A : IForger n π F G M)
    (s : ((Fin (d + 1) → F) × (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)) ×
      A.Tape) (H : IDom n π F G M → F) :
    WinI S (outH H (oaSI S e A s)) (outH H (oaSI S e A s)).c ↔
      Plain.Acc (oaSI S e A s) tgtI (WinI S) H := by
  unfold Plain.Acc oaSI
  rw [oaI_out]
  rfl

/-- **The real game's success probability** is the eager acceptance probability. -/
theorem realGameI_eq (A : IForger n π F G M) :
    Pr{let b ← realGameI (K := K) S e A}[b = true] =
      Pr{let s ← secSI (K := K) A; let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)}[
        Plain.Acc (oaSI S e A s) tgtI (WinI S) H] := by
  have e1 : realGameI (K := K) S e A =ᵈ (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
      pure (decide (WinI S (outH H (oaSI S e A ((f, ns, ks), ω)))
        (outH H (oaSI S e A ((f, ns, ks), ω))).c))) := by
    unfold realGameI
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
      EvalDistEq.bind_right _ fun ks => EvalDistEq.bind_right _ fun ω => ?_
    have := (lazy_eq_eager (oaSI S e A ((f, ns, ks), ω))).bind_left
      (fun r => (pure (decide (WinI S r r.c)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  rw [e1.prEvent_eq (fun b => b = true)]
  simp only [secSI, secSI0, bind_assoc, pure_bind, decide_eq_true_eq,
    winI_eq_acc, map_eq_bind_pure_comp, Function.comp_def]

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [SampleableType F] [DecidableEq F]
  [Fintype F] in
/-- The reduction's draws determine the dealer's polynomial and the honest secrets,
bijectively. -/
theorem phiI_bijective [Finite F] :
    Function.Bijective (fun p : (Fin (2 * (n * K) + 1) → F) × (Fin d → F) ×
        (Fin n → Fin K → F × F) => (polyOf S e (p.1 0) p.2.1, nsI p.1 p.2.2)) := by
  classical
  have := Fintype.ofFinite F
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hpq
    obtain ⟨hpoly, hns⟩ := hpq
    have hb := (polyB_bijective S e).1 (show polyOf S e (p.1 0, p.2.1).1 (p.1 0, p.2.1).2 =
      polyOf S e (q.1 0, q.2.1).1 (q.1 0, q.2.1).2 from hpoly)
    simp only [Prod.mk.injEq] at hb
    have h1 : nsOf (n := n) (K := K) p.1 = nsOf q.1 := by
      funext i j
      have := congrFun (congrFun hns i) j
      simp only [nsI, Prod.mk.injEq] at this
      exact Prod.ext this.1 this.2.1
    have h2 : p.2.2 = q.2.2 := by
      funext i j
      have := congrFun (congrFun hns i) j
      simp only [nsI, Prod.mk.injEq] at this
      exact Prod.ext this.2.2.1 this.2.2.2
    exact Prod.ext (nsOf_injective _ _ hb.1 h1) (Prod.ext hb.2 h2)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [DecidableEq F] [Fintype F] in
/-- **Change of variables**: the reduction's draws give a uniform dealer polynomial and uniform
honest secrets. -/
theorem secretsI_evalDistEq [Finite F] {β : Type}
    (k : (Fin (d + 1) → F) × (Fin n → Fin K → F × F × F × F) → ProbComp β) :
    (do
      let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      let τ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      k (polyOf S e (xs 0) σ, nsI xs τ)) =ᵈ (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      k (f, ns)) := by
  classical
  have := Fintype.ofFinite F
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective (phiI_bijective S e
    (K := K))).bind_left k
  rw [bind_map_left] at e1
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind] at e1
  exact e1

omit [Fintype F] [Fintype G] [Fintype M] [DecidableEq M] [SampleableType F] in
theorem oaRI_eq (A : IForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) :
    oaRI S e A ω xs σ τ κ = oaSI S e A ((polyOf S e (xs 0) σ, nsI xs τ, κ), ω) := by
  unfold oaRI oaSI
  simp only
  rw [polyOf_zero]
  congr 1
  funext i
  exact shareF_eq_eval S e _ _ _

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype F] [Fintype G] [Fintype M] in
theorem prEvent_mono7 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ : Type} (m₁ : ProbComp α₁) (m₂ : ProbComp α₂)
    (m₃ : ProbComp α₃) (m₄ : ProbComp α₄) (m₅ : ProbComp α₅) (m₆ : ProbComp α₆)
    (m₇ : ProbComp α₇) (P Q : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Prop)
    (hPQ : ∀ a b c d e f g, P a b c d e f g → Q a b c d e f g) :
    Pr{let a ← m₁; let b ← m₂; let c ← m₃; let d ← m₄; let e ← m₅; let f ← m₆; let g ← m₇}[
        P a b c d e f g] ≤
      Pr{let a ← m₁; let b ← m₂; let c ← m₃; let d ← m₄; let e ← m₅; let f ← m₆; let g ← m₇}[
        Q a b c d e f g] := by
  have := prEvent_mono (m₁ >>= fun a => m₂ >>= fun b => m₃ >>= fun c => m₄ >>= fun d =>
      m₅ >>= fun e => m₆ >>= fun f => m₇ >>= fun g => pure (a, b, c, d, e, f, g))
    (fun w => P w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2)
    (fun w => Q w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2)
    (fun w hw => hPQ _ _ _ _ _ _ _ hw)
  simp only [map_bind, map_pure] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact this

/-- **The reduction wins whenever the local fork succeeds without cross collisions.** -/
theorem omdl_geI (hinj : Function.Injective (· • S.g : F → G)) (A : IForger n π F G M) :
    Pr{let s ← secSI (K := K) A; let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _);
        let c ← ($ᵗ F : ProbComp F)}[ForkOK (oaSI S e A s) tgtI (WinI S) H c ∧
          ¬ CrossD tgtI (oaSI S e A s) H c] ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e A))}[b = true] := by
  rw [omdlExp_cached]
  unfold omdlDist
  have eB := EvalDistEq.bind_right ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) fun xs =>
    (redI_sim S e A (fun i => xs i • S.g)).bind_left (fun z =>
      (pure (decide (z.1 = xs ∧ z.2.card ≤ 2 * (n * K))) : ProbComp Bool))
  rw [eB.prEvent_eq (fun b => b = true)]
  simp only [bind_assoc, pure_bind]
  -- the event in terms of the reduction's draws
  set P : (Fin (2 * (n * K) + 1) → F) → A.Tape → (Fin d → F) → (Fin n → Fin K → F × F) →
      (Fin n → Fin K → F × F) → (IDom n π F G M → F) → F → Prop :=
    fun xs ω σ τ κ H c => ForkOK (oaRI S e A ω xs σ τ κ) tgtI (WinI S) H c ∧
      ¬ CrossD tgtI (oaRI S e A ω xs σ τ κ) H c with hP
  have hm := prEvent_mono7 ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) A.gen
    ($ᵗ (Fin d → F) : ProbComp _) ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
    ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) ($ᵗ (IDom n π F G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) P
    (fun xs ω σ τ κ H c' => (outBI S e A ω (fun i => xs i • S.g) σ τ κ H c').1 = xs ∧
      (outBI S e A ω (fun i => xs i • S.g) σ τ κ H c').2.card ≤ 2 * (n * K))
    (fun xs ω σ τ κ H c' hw => outBI_good S e hinj A ω xs σ τ κ H c' hw.1 hw.2)
  refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
  · -- reorder the draws and change variables
    have hsw : (do
          let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
          let ω ← A.gen
          let σ ← ($ᵗ (Fin d → F) : ProbComp _)
          let τ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
          let κ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
          let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
          let c ← ($ᵗ F : ProbComp F)
          pure (P xs ω σ τ κ H c)) =ᵈ (do
          let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
          let σ ← ($ᵗ (Fin d → F) : ProbComp _)
          let τ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
          let κ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
          let ω ← A.gen
          let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
          let c ← ($ᵗ F : ProbComp F)
          pure (P xs ω σ τ κ H c)) := by
      refine EvalDistEq.bind_right _ fun xs => ?_
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun σ => ?_)
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun τ => ?_)
      exact EvalDistEq.bind_bind_swap _ _ _
    have hsec := secretsI_evalDistEq S e (K := K) (fun s => (do
        let κ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        let ω ← A.gen
        let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
        let c ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaSI S e A ((s.1, s.2, κ), ω)) tgtI (WinI S) H c ∧
          ¬ CrossD tgtI (oaSI S e A ((s.1, s.2, κ), ω)) H c) : ProbComp Prop))
    have e' := (hsw.trans (by simp only [hP, oaRI_eq]; exact hsec)).prEvent_eq (fun b => b)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at e' ⊢
    simp only [secSI, secSI0, bind_assoc, pure_bind]
    exact e'.symm
  · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      decide_eq_true_eq]

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
theorem oaSI_tgt_logged (A : IForger n π F G M) (s) (H : IDom n π F G M → F) :
    tgtI (outH H (oaSI (K := K) S e A s)) ∈ logH H (oaSI S e A s) :=
  oaI_tgt_logged S e A _ _ _ _ _ H

end real

/-! ## The theorem -/

/-- **FROST-Interactive is unforgeable under OMDL in the random-oracle model**, for any
threshold `d + 1 ≤ n` with the `d` corrupted participants `e` and a trusted dealer, under the
strong win condition `WinI` (no honest participant completed a session on the forgery's message
with its group commitment). For a forger making at most `q_H` hash queries and `q_O` requests to
the honest participants, with `K` tuples per participant, success probability `ε` and
`q = q_H + 2n q_O + 1`, the named OMDL adversary `cached (redI S e A)` computes all `2nK + 1`
discrete logarithms with at most `2nK` oracle queries with probability at least
`ε (ε / q - 1/|F|) - (2q)² / |F|`. -/
theorem frostInter_omdl [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
    (e : Fin d ↪ Fin n) [SampleableType F] [Fintype F] [Finite G] [Finite M]
    (hinj : Function.Injective (· • S.g : F → G)) (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    Pr{let b ← realGameI (K := K) S e A}[b = true] *
        (Pr{let b ← realGameI (K := K) S e A}[b = true] / ((qH + 2 * n * qO + 1 : ℕ) : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + 2 * n * qO + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e A))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  set q := qH + 2 * n * qO + 1 with hqdef
  have hq : ∀ s H, (logH H (oaSI (K := K) S e A s)).length ≤ q := fun s H =>
    oaI_log_le S e A hH hO _ _ _ _ _ H
  have hfork := localFork (secSI (K := K) A) (oaSI S e A) tgtI (WinI S) q hq
    (fun s H _ => oaSI_tgt_logged S e A s H)
  have hcross := crossCollision (secSI (K := K) A) (oaSI S e A) tgtI q hq
  have hge := omdl_geI (K := K) S e hinj A
  have hsplit := prEvent_split3 (secSI (K := K) A) ($ᵗ (IDom n π F G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) (fun s H c => ForkOK (oaSI S e A s) tgtI (WinI S) H c)
    (fun s H c => CrossD tgtI (oaSI S e A s) H c)
  rw [realGameI_eq, tsub_le_iff_right]
  exact hfork.trans (hsplit.trans (add_le_add hge hcross))

end Frost.Inter
