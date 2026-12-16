import Frost.Plain.Lazy
import Frost.ROM.QueryCount

/-!
  # Plain FROST is unforgeable under OMDL (random-oracle model), any threshold

  `plainFrost_omdl`: for `n` participants, threshold `d + 1`, the `d` corrupted participants `e`,
  `K` nonce pairs per participant, a forger making at most `q_H` hash queries and `q_S` signing
  requests with success probability `ε` in `realGame` (strong win condition, `Frost.Plain.Win`),
  and `q = q_H + (n + 1) q_S + 1`, the named OMDL adversary `cached (redBL S e A)` against
  `2nK + 1` challenges succeeds with probability at least `ε (ε / q - 1/|F|) - (2q)² / |F|`. The
  reduction samples the random oracle lazily, draws the forger's tape and the corrupted shares, and
  runs the forger twice. Forgers may use the key-offset request `setOff` (`Frost.Plain.Game`); one
  that never does plays the standard trusted-dealer game.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain

open Frost.DKG Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-! ## Query counting -/

omit [Field F] in
/-- A run against a fixed function of a computation making at most `m` queries extends the log by
at most `m` points. -/
theorem runH_log_length {D α : Type} [DecidableEq D] (H : D → F) (oa : OracleComp (D →ₒ F) α) :
    ∀ m, oa.IsQueryBoundP (fun _ => True) m → ∀ L, (runH H oa L).2.length ≤ L.length + m := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro m _ L; simp
  | query_bind x k ih =>
    intro m hm L
    rw [isQueryBoundP_query_bind_iff] at hm
    simp only [ite_true, not_true_eq_false, false_or] at hm
    rw [runH_query_bind]
    refine (ih (H x) (m - 1) (hm.2 _) _).trans ?_
    split_ifs <;> simp ; omega

section bounds

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem hq_bound (x : PD n G M) : (hq (F := F) x).IsQueryBoundP (fun _ => True) 1 := by
  simp [hq]

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem rq_bound (m : M) (B : CL n G) (l : Fin n) :
    (rq (F := F) m B l).IsQueryBoundP (fun _ => True) 1 := by
  classical
  unfold rq; split_ifs
  · exact hq_bound _
  · trivial

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
theorem rhoList_bound (m : M) (B : CL n G) :
    (rhoList (F := F) m B).IsQueryBoundP (fun _ => True) n := by
  classical
  unfold rhoList
  have : ∀ xs : List (Fin n),
      (xs.mapM fun l => rq (F := F) m B l).IsQueryBoundP (fun _ => True) xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      rw [List.mapM_cons]
      refine (isQueryBoundP_bind (rq_bound m B a) fun _ _ =>
        isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
      simp; omega
  simpa using this (List.finRange n)

omit [DecidableEq M] in
theorem gameStep_bound (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (PSp n π F G M).Domain) (st : PSt n F G M) :
    ((gameImpl S e sh Y ns t).run st).IsQueryBoundP (fun _ => True) (n + 1) := by
  classical
  rcases t with x | q
  · change ((liftM (hq (F := F) x) : StateT (PSt n F G M) (OracleComp (PH n F G M)) F)).run st
      |>.IsQueryBoundP _ _
    rw [StateT.run_monadLift]
    simp only [monadLift_self]
    exact (isQueryBoundP_bind (hq_bound x) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · cases q with
    | prep i => exact isQueryBoundP_pure _ _ _
    | setOff Δ δ => exact isQueryBoundP_pure _ _ _
    | sign i m B =>
      change (signH S e sh Y ns i m B st).IsQueryBoundP _ _
      unfold signH
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact isQueryBoundP_pure _ _ _
      rw [ite_eq_right hc]
      split
      · exact isQueryBoundP_pure _ _ _
      · by_cases hnz : NZ B
        · rw [ite_eq_left hnz]
          exact (isQueryBoundP_bind (rhoList_bound m B) fun _ _ => isQueryBoundP_bind
            (hq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
        · rw [ite_eq_right hnz]; exact isQueryBoundP_pure _ _ _

/-- Signing requests. -/
def isSignQ : (PSp n π F G M).Domain → Bool
  | .inr (.sign _ _ _) => true
  | _ => false

omit [DecidableEq M] in
theorem gameRun_bound (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) {α : Type}
    (oa : OracleComp (PSp n π F G M) α) :
    ∀ nH nS, oa.IsQueryBoundP (fun t => t.isLeft = true) nH →
      oa.IsQueryBoundP (fun t => isSignQ t = true) nS → ∀ st,
        ((simulateQ (gameImpl S e sh Y ns) oa).run st).IsQueryBoundP (fun _ => True)
          (nH + (n + 1) * nS) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro nH nS hH hS st
    rw [isQueryBoundP_query_bind_iff] at hH hS
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with x | q
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hH
      simp only [isSignQ, Bool.false_eq_true, ite_false] at hS
      have h1 : ((gameImpl S e (π := π) sh Y ns (Sum.inl x)).run st).IsQueryBoundP
          (fun _ => True) 1 := by
        change ((liftM (hq (F := F) x) : StateT (PSt n F G M) (OracleComp (PH n F G M)) F)).run st
          |>.IsQueryBoundP _ _
        rw [StateT.run_monadLift]
        simp only [monadLift_self]
        exact (isQueryBoundP_bind (hq_bound x) fun _ _ => isQueryBoundP_pure _ _ 0).mono
          (by omega)
      refine (isQueryBoundP_bind h1 fun p _ => ih p.1 (nH - 1) nS (hH.2 _) (hS.2 _) p.2).mono ?_
      omega
    · cases q with
      | prep i =>
        simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hH
        simp only [isSignQ, Bool.false_eq_true, ite_false] at hS
        exact (isQueryBoundP_bind (isQueryBoundP_pure _ _ 0) fun p _ =>
          ih p.1 nH nS (hH.2 _) (hS.2 _) p.2).mono (by omega)
      | setOff Δ δ =>
        simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hH
        simp only [isSignQ, Bool.false_eq_true, ite_false] at hS
        exact (isQueryBoundP_bind (isQueryBoundP_pure _ _ 0) fun p _ =>
          ih p.1 nH nS (hH.2 _) (hS.2 _) p.2).mono (by omega)
      | sign i m B =>
        simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hH
        simp only [isSignQ, ite_true, not_true_eq_false, false_or] at hS
        refine (isQueryBoundP_bind (gameStep_bound S e sh Y ns _ st) fun p _ =>
          ih p.1 nH (nS - 1) (hH.2 _) (hS.2 _) p.2).mono ?_
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hS.1
        simp only [Nat.zero_add, Nat.add_sub_cancel]
        ring_nf; omega

/-- A game run logs at most `q_H + (n + 1) q_S + 1` points when the forger makes at most `q_H`
hash queries and `q_S` signing requests. -/
theorem oaGame_log_le (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS)
    (ω : A.Tape) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    (logH H (oaGame S e A ω sh Y ns)).length ≤ qH + (n + 1) * qS + 1 := by
  have hb : (oaGame S e A ω sh Y ns).IsQueryBoundP (fun _ => True) (qH + (n + 1) * qS + 1) := by
    unfold oaGame
    exact isQueryBoundP_bind (gameRun_bound S e sh Y ns _ qH qS (hH _ _ _ _) (hS _ _ _ _) _)
      fun _ _ => isQueryBoundP_bind (hq_bound _) fun _ _ => isQueryBoundP_pure _ _ 0
  simpa [logH] using runH_log_length H _ _ hb []

end bounds

/-! ## The real game as an eager experiment -/

section real

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

/-- The dealer's polynomial and the nonce pairs. -/
noncomputable def secS0 : ProbComp ((Fin (d + 1) → F) × (Fin n → Fin K → F × F)) := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  pure (f, ns)

/-- The secrets and the forger's tape. -/
noncomputable def secS (A : PForger n π F G M) :
    ProbComp (((Fin (d + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) := do
  let s ← secS0 (n := n) (d := d) (K := K)
  let ω ← A.gen
  pure (s, ω)

/-- The game run for given secrets and tape. -/
noncomputable def oaS (A : PForger n π F G M)
    (s : ((Fin (d + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) :
    OracleComp (PH n F G M) (PRes n F G M) :=
  oaGame S e A s.2 (fun i => evalCoeffs s.1.1 (S.pt i)) (s.1.1 0 • S.g) s.1.2

omit [DecidableEq F] [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
theorem win_eq_acc (A : PForger n π F G M)
    (s : ((Fin (d + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) (H : PD n G M → F) :
    Win S (outH H (oaS S e A s)) (outH H (oaS S e A s)).c ↔ Acc (oaS S e A s) tgtP (Win S) H := by
  unfold Acc oaS
  rw [oaGame_out]
  rfl

omit [DecidableEq F] [Fintype F] in
/-- **The real game's success probability** is the eager acceptance probability. -/
theorem realGame_eq [Finite F] (A : PForger n π F G M) :
    Pr{let b ← realGame (K := K) S e A}[b = true] =
      Pr{let s ← secS (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaS S e A s) tgtP (Win S) H] := by
  classical
  have := Fintype.ofFinite F
  have e1 : realGame (K := K) S e A =ᵈ (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      pure
          (decide
            (Win S (outH H (oaS S e A ((f, ns), ω))) (outH H (oaS S e A ((f, ns), ω))).c))) := by
    unfold realGame
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
      EvalDistEq.bind_right _ fun ω => ?_
    have := (lazy_eq_eager (oaS S e A ((f, ns), ω))).bind_left
      (fun r => (pure (decide (Win S r r.c)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  rw [e1.prEvent_eq (fun b => b = true)]
  simp only [secS, secS0, bind_assoc, pure_bind, decide_eq_true_eq,
    win_eq_acc, map_eq_bind_pure_comp, Function.comp_def]

omit [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype G] [Fintype M] [Field F]
  [DecidableEq F] [Fintype F] in
/-- The challenge vector is determined by its first entry and the nonce pairs. -/
theorem nsOf_injective (xs ys : Fin (2 * (n * K) + 1) → F) (h0 : xs 0 = ys 0)
    (hns : nsOf (n := n) (K := K) xs = nsOf ys) : xs = ys := by
  funext idx
  by_cases hi : idx.val = 0
  · have : idx = 0 := Fin.ext hi
    subst this; exact h0
  · have hKpos : 0 < K := Nat.pos_of_ne_zero fun hK => by
      subst hK; have := idx.isLt; simp at this; omega
    have hp : (idx.val - 1) / 2 / K < n := by
      have := idx.isLt
      rw [Nat.div_lt_iff_lt_mul hKpos]; omega
    have hj : (idx.val - 1) / 2 % K < K := Nat.mod_lt _ hKpos
    have := congrFun (congrFun hns ⟨_, hp⟩) ⟨_, hj⟩
    simp only [nsOf, Prod.mk.injEq] at this
    have hdm := Nat.div_add_mod ((idx.val - 1) / 2) K
    rw [mul_comm] at hdm
    rcases Nat.mod_two_eq_zero_or_one (idx.val - 1) with hpar | hpar
    · have e' : idx = ⟨2 * ((idx.val - 1) / 2 / K * K + (idx.val - 1) / 2 % K) + 1, by
          have := idx.isLt; omega⟩ := Fin.ext (by simp only; omega)
      rw [e']; exact this.1
    · have e' : idx = ⟨2 * ((idx.val - 1) / 2 / K * K + (idx.val - 1) / 2 % K) + 2, by
          have := idx.isLt; omega⟩ := Fin.ext (by simp only; omega)
      rw [e']; exact this.2

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [SampleableType F] [DecidableEq F]
  [Fintype F] in
/-- The reduction's draws determine the dealer's polynomial and the nonces, bijectively. -/
theorem phi_bijective [Finite F] :
    Function.Bijective (fun p : (Fin (2 * (n * K) + 1) → F) × (Fin d → F) =>
      (polyOf S e (p.1 0) p.2, nsOf (n := n) (K := K) p.1)) := by
  classical
  have := Fintype.ofFinite F
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hpq
    obtain ⟨hpoly, hns⟩ := hpq
    have hb := (polyB_bijective S e).1 (show polyOf S e (p.1 0, p.2).1 (p.1 0, p.2).2 =
      polyOf S e (q.1 0, q.2).1 (q.1 0, q.2).2 from hpoly)
    simp only [Prod.mk.injEq] at hb
    exact Prod.ext (nsOf_injective _ _ hb.1 hns) hb.2
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [SampleableType F] [Fintype F] [Fintype G]
  [Fintype M] in
/-- Two uniform samplers of a type have the same distribution. -/
theorem unif_inst_evalDistEq {α : Type} (i₁ i₂ : SampleableType α) :
    (@uniformSample α i₁) =ᵈ (@uniformSample α i₂) := by
  let : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [@SampleableType.evalDist_uniformSample α i₁, @SampleableType.evalDist_uniformSample α i₂]

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [DecidableEq F] [Fintype F] in
/-- **Change of variables**: the reduction's draws give a uniform dealer polynomial and uniform
nonces. -/
theorem secrets_evalDistEq [Finite F] {β : Type}
    (k : (Fin (d + 1) → F) × (Fin n → Fin K → F × F) → ProbComp β) :
    (do
      let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
      let σ ← ($ᵗ (Fin d → F) : ProbComp _)
      k (polyOf S e (xs 0) σ, nsOf xs)) =ᵈ (secS0 (n := n) (d := d) (K := K) >>= k) := by
  classical
  have := Fintype.ofFinite F
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective (phi_bijective S e
    (K := K))).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind,
    SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  refine EvalDistEq.trans ?_ (e1.trans ?_)
  · exact EvalDistEq.refl _
  · simp only [secS0, bind_assoc, pure_bind]
    exact EvalDistEq.refl _

omit [Fintype F] [Fintype G] [Fintype M] [DecidableEq M] [DecidableEq F] [SampleableType F] in
theorem oaR_eq (A : PForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) :
    oaR S e A ω xs σ = oaS S e A ((polyOf S e (xs 0) σ, nsOf xs), ω) := by
  unfold oaR oaS
  simp only
  rw [polyOf_zero]
  congr 1
  funext i
  exact shareF_eq_eval S e _ _ _

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype F] [Fintype G] [Fintype M] in
/-- Monotonicity of the probability over five draws (the second may depend on the first): if `P`
implies `Q` at every outcome, then `Pr[P] ≤ Pr[Q]`. -/
theorem prEvent_mono5 {α β γ δ ε : Type} (m₁ : ProbComp α) (m₂ : α → ProbComp β)
    (m₃ : ProbComp γ) (m₄ : ProbComp δ) (m₅ : ProbComp ε) (P Q : α → β → γ → δ → ε → Prop)
    (hPQ : ∀ a b c e f, P a b c e f → Q a b c e f) :
    Pr{let a ← m₁; let b ← m₂ a; let c ← m₃; let e ← m₄; let f ← m₅}[P a b c e f] ≤
      Pr{let a ← m₁; let b ← m₂ a; let c ← m₃; let e ← m₄; let f ← m₅}[Q a b c e f] := by
  have := prEvent_mono (m₁ >>= fun a => m₂ a >>= fun b => m₃ >>= fun c => m₄ >>= fun e =>
      m₅ >>= fun f => pure (a, b, c, e, f))
    (fun w => P w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
    (fun w => Q w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) (fun w hw => hPQ _ _ _ _ _ hw)
  simp only [map_bind, map_pure] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact this

omit [Fintype F] in
/-- **The reduction wins whenever the local fork succeeds without cross collisions.** -/
theorem omdl_ge [Finite F] (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) :
    Pr{let s ← secS (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _);
        let c ← ($ᵗ F : ProbComp F)}[ForkOK (oaS S e A s) tgtP (Win S) H c ∧
          ¬ Cross tgtP (oaS S e A s) H c] ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e A))}[b = true] := by
  have := Fintype.ofFinite F
  rw [omdlExp_cached]
  unfold omdlDist
  have eB := EvalDistEq.bind_right ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) fun xs =>
    (redBL_sim S e A (fun i => xs i • S.g)).bind_left (fun z =>
      (pure (decide (z.1 = xs ∧ z.2.card ≤ 2 * (n * K))) : ProbComp Bool))
  rw [eB.prEvent_eq (fun b => b = true)]
  simp only [bind_assoc, pure_bind]
  have hsw : (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
        let ω ← A.gen
        let σ ← ($ᵗ (Fin d → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaR S e A ω xs σ) tgtP (Win S) H c ∧ ¬ Cross tgtP (oaR S e A ω xs σ) H c))
      =ᵈ (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
        let σ ← ($ᵗ (Fin d → F) : ProbComp _)
        let ω ← A.gen
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaS S e A ((polyOf S e (xs 0) σ, nsOf xs), ω)) tgtP (Win S) H c ∧
          ¬ Cross tgtP (oaS S e A ((polyOf S e (xs 0) σ, nsOf xs), ω)) H c)) := by
    simp only [oaR_eq]
    exact EvalDistEq.bind_right _ fun xs => EvalDistEq.bind_bind_swap _ _ _
  have hsec := (secrets_evalDistEq S e (K := K) (fun s => (do
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      let c ← ($ᵗ F : ProbComp F)
      pure (ForkOK (oaS S e A (s, ω)) tgtP (Win S) H c ∧ ¬ Cross tgtP (oaS S e A (s, ω)) H c) :
        ProbComp Prop)))
  have hm := prEvent_mono5 ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) (fun _ => A.gen)
    ($ᵗ (Fin d → F) : ProbComp _) ($ᵗ (PD n G M → F) : ProbComp _) ($ᵗ F : ProbComp F)
    (fun xs ω σ H c' => ForkOK (oaR S e A ω xs σ) tgtP (Win S) H c' ∧
      ¬ Cross tgtP (oaR S e A ω xs σ) H c')
    (fun xs ω σ H c' => (outB S e A ω (fun i => xs i • S.g) σ H c').1 = xs ∧
      (outB S e A ω (fun i => xs i • S.g) σ H c').2.card ≤ 2 * (n * K))
    (fun xs ω σ H c' hw => outB_good S e hinj A ω xs σ H c' hw.1 hw.2)
  refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
  · have e' := (hsw.trans hsec).prEvent_eq (fun b => b)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at e' ⊢
    simp only [secS, bind_assoc, pure_bind]
    exact e'.symm
  · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      decide_eq_true_eq]

omit [DecidableEq F] [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
/-- The forgery's hash point is queried by the game. -/
theorem oaGame_tgt_logged (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    tgtP (outH H (oaGame S e A ω sh Y ns)) ∈ logH H (oaGame S e A ω sh Y ns) := by
  unfold outH logH oaGame
  rw [runH_bind, runH_bind, runH_hq, runH_pure]
  simp only [tgtP]
  split_ifs with hx
  · exact hx
  · simp

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype F] [Fintype G] [Fintype M] in
/-- Splitting an event over three draws along a second event `Q`:
`Pr[P] ≤ Pr[P ∧ ¬ Q] + Pr[Q]`. -/
theorem prEvent_split3 {α β γ : Type} (m₁ : ProbComp α) (m₂ : ProbComp β) (m₃ : ProbComp γ)
    (P Q : α → β → γ → Prop) :
    Pr{let a ← m₁; let b ← m₂; let c ← m₃}[P a b c] ≤
      Pr{let a ← m₁; let b ← m₂; let c ← m₃}[P a b c ∧ ¬ Q a b c] +
        Pr{let a ← m₁; let b ← m₂; let c ← m₃}[Q a b c] := by
  have h1 := prEvent_or_le (do let a ← m₁; let b ← m₂; let c ← m₃; pure (a, b, c))
    (fun w => P w.1 w.2.1 w.2.2 ∧ ¬ Q w.1 w.2.1 w.2.2) (fun w => Q w.1 w.2.1 w.2.2)
  have h2 := prEvent_mono (do let a ← m₁; let b ← m₂; let c ← m₃; pure (a, b, c))
    (fun w => P w.1 w.2.1 w.2.2)
    (fun w => (P w.1 w.2.1 w.2.2 ∧ ¬ Q w.1 w.2.1 w.2.2) ∨ Q w.1 w.2.1 w.2.2)
    (fun w hw => by by_cases hq : Q w.1 w.2.1 w.2.2 <;> simp_all)
  simp only [map_bind, map_pure] at h1 h2
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact h2.trans h1

end real

/-! ## Forgers that never use the key offset -/

section noOff

variable [DecidableEq G] [DecidableEq M] (e : Fin d ↪ Fin n)

/-- Key-offset requests. -/
def isSetOff : (PSp n π F G M).Domain → Bool
  | .inr (.setOff _ _) => true
  | _ => false

omit [DecidableEq M] in
/-- **A forger that never requests an offset leaves the offsets at zero**: every state of the
run has `off = (0, 0)`, so the honest participants sign with the dealer's shares under `Y` and the
forgery is checked against `Y`, i.e. the run is the standard trusted-dealer game. -/
theorem implP_off_zero (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) {α : Type}
    (oa : OracleComp (PSp n π F G M) α) (hoa : oa.IsQueryBoundP (fun t => isSetOff t = true) 0) :
    ∀ st : PSt n F G M, st.off = (0, fun _ => 0) →
      ((simulateQ (implP e (K := K) g H cp resp Y) oa).run st : Id _).2.off = (0, fun _ => 0) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st h; exact h
  | query_bind t k ih =>
    intro st hst
    rw [isQueryBoundP_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hk : isSetOff t = false → ∀ u, (k u).IsQueryBoundP (fun t => isSetOff t = true) 0 :=
      fun ht u => by
        have := hoa.2 u
        rwa [ite_eq_right (by simp [ht])] at this
    rcases t with x | q
    · exact ih _ (hk rfl _) _ hst
    · cases q with
      | prep i =>
        refine ih _ (hk rfl _) _ ?_
        change (prepH e (π := π) K cp st i).2.off = _
        unfold prepH; split_ifs <;> exact hst
      | sign i m B =>
        refine ih _ (hk rfl _) _ ?_
        change (signP e g H cp resp Y i m B st).2.off = _
        unfold signP
        by_cases hc : i ∈ corrSet e
        · rw [ite_eq_left hc]; exact hst
        rw [ite_eq_right hc]
        split
        · exact hst
        · by_cases hnz : NZ B
          · rw [ite_eq_left hnz]; exact hst
          · rw [ite_eq_right hnz]; exact hst
      | setOff Δ δ =>
        exfalso
        rcases hoa.1 with h1 | h1
        · exact h1 rfl
        · exact absurd h1 (lt_irrefl 0)

/-- The forgery of a forger that never requests an offset is checked against the dealer's key. -/
theorem oaGame_noOff (S : Setup n F G Ctx) (A : PForger n π F G M) (ω : A.Tape)
    (hA : ∀ cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSetOff t = true) 0)
    (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    (outH H (oaGame S e A ω sh Y ns)).st.off = (0, fun _ => 0) ∧
      (outH H (oaGame S e A ω sh Y ns)).Y = Y := by
  rw [oaGame_out]
  have h0 := implP_off_zero e (K := K) S.g H (cpair S ns) (respR S ns sh) Y _
    (hA (corrupt e sh) Y (fun i => sh i • S.g)) PSt.init rfl
  refine ⟨h0, ?_⟩
  change Y + (gameP e (K := K) S.g A ω H (cpair S ns) (respR S ns sh) (corrupt e sh) Y
    (fun i => sh i • S.g)).2.off.1 • S.g = Y
  unfold gameP
  rw [h0]; simp

end noOff

/-! ## The theorem -/

/-- **Plain FROST (FROST1) is unforgeable under OMDL in the random-oracle model**, for any
threshold `d + 1 ≤ n` with the `d` corrupted participants `e` and a trusted dealer, under the
strong win condition `Win` (no honest participant answered a request on the forgery's message
with its group commitment). For a forger making at most `q_H` hash queries and `q_S` signing
requests, with `K` nonce pairs per participant, success probability `ε` and
`q = q_H + (n + 1) q_S + 1`, the named OMDL adversary `cached (redBL S e A)` computes all
`2nK + 1` discrete logarithms with at most `2nK` oracle queries with probability at least
`ε (ε / q - 1/|F|) - (2q)² / |F|`. -/
theorem plainFrost_omdl [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
    (e : Fin d ↪ Fin n) [SampleableType F] [Fintype F] [Finite G] [Finite M]
    (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    Pr{let b ← realGame (K := K) S e A}[b = true] *
        (Pr{let b ← realGame (K := K) S e A}[b = true] / ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e A))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  set q := qH + (n + 1) * qS + 1 with hqdef
  have hq : ∀ s H, (logH H (oaS (K := K) S e A s)).length ≤ q := fun s H =>
    oaGame_log_le S e A hH hS _ _ _ _ H
  have hfork := localFork (secS (K := K) A) (oaS S e A) tgtP (Win S) q hq
    (fun s H _ => oaGame_tgt_logged S e A _ _ _ _ H)
  have hcross := crossCollision (secS (K := K) A) (oaS S e A) tgtP q hq
  have hge := omdl_ge (K := K) S e hinj A
  have hsplit := prEvent_split3 (secS (K := K) A) ($ᵗ (PD n G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) (fun s H c => ForkOK (oaS S e A s) tgtP (Win S) H c)
    (fun s H c => Cross tgtP (oaS S e A s) H c)
  rw [realGame_eq, tsub_le_iff_right]
  exact hfork.trans (hsplit.trans (add_le_add hge hcross))

end Frost.Plain
