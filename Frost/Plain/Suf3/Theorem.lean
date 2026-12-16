import Frost.Plain.Suf3.LazyB

/-!
  # Plain FROST is TS-SUF-3u secure under OMDL (random-oracle model)

  `tsSuf3uGame`: the trusted-dealer game of plain FROST (corrupted participants `e : Fin c ↪ Fin n`,
  threshold `T + 1`) won by a TS-SUF-3u forgery (`WinSUF3u`, `Suf3/Defs.lean`).

  `plainFrost_tsSuf3u` (with `c = T = d`, i.e. `t − 1` corruptions): for a forger making at most
  `q_H` hash queries and `q_S` signing requests and `q = q_H + (n + 1) q_S + 1`,

  * `Pr[TS-SUF-3u] ≤ Pr[realGame] + ε_B`, where `realGame` is the strong-win game of
    `plainFrost_omdl` and `ε_B` the probability of the second case of `win3u_split`;
  * `ε_B (ε_B / q − 1/|F|) ≤ Pr[the OMDL adversary cached (redBLB S e A) wins]`, against
    `2nK + 1` challenges with at most `2nK` queries;

  and `plainFrost_omdl` bounds `Pr[realGame]` by the OMDL advantage of `cached (redBL S e A)`.
  So both parts of a TS-SUF-3u forger's success are bounded by OMDL advantages of named,
  efficient reductions.

  Checked claims: `tsSuf3u_eq`, `tsSuf3u_split`, `secretsB_evalDistEq`, `omdl_geB`,
  `plainFrost_tsSuf3u`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain

open Frost.DKG Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π K T : ℕ}

section game

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  [SampleableType F] [Fintype G] [Fintype M]

open Classical in
/-- **The TS-SUF-3u game of plain FROST** (trusted dealer, corrupted participants `e`, threshold
`T + 1`). -/
noncomputable def tsSuf3uGame (A : PForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (shOf S f) (f 0 • S.g) ns)).run' ∅
  pure (decide (WinSUF3u e S T (cpair S ns) r r.c))

open Classical in
omit [DecidableEq F] in
/-- The TS-SUF-3u game as an eager experiment. -/
theorem tsSuf3u_eq (A : PForger n π F G M) :
    Pr{let b ← tsSuf3uGame (K := K) (T := T) S e A}[b = true] =
      Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        WinSUF3u e S T (cpair S s.1.2) (outH H (oaSC S e A s)) (outH H (oaSC S e A s)).c] := by
  have e1 : tsSuf3uGame (K := K) (T := T) S e A =ᵈ (do
      let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      pure (decide (WinSUF3u e S T (cpair S ns) (outH H (oaSC S e A ((f, ns), ω)))
        (outH H (oaSC S e A ((f, ns), ω))).c))) := by
    unfold tsSuf3uGame
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
      EvalDistEq.bind_right _ fun ω => ?_
    have := (lazy_eq_eager (oaSC S e A ((f, ns), ω))).bind_left
      (fun r => (pure (decide (WinSUF3u e S T (cpair S ns) r r.c)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  rw [e1.prEvent_eq (fun b => b = true)]
  simp only [secSC, secSC0, bind_assoc, pure_bind, decide_eq_true_eq,
    map_eq_bind_pure_comp, Function.comp_def]

omit [DecidableEq F] in
/-- **The split** (with `c = T`): the TS-SUF-3u success is at most the strong-win success plus the
acceptance probability of the second case. -/
theorem tsSuf3u_split (hcT : c = T) (A : PForger n π F G M) :
    Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        WinSUF3u e S T (cpair S s.1.2) (outH H (oaSC S e A s)) (outH H (oaSC S e A s)).c] ≤
      Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Win S (outH H (oaSC S e A s)) (outH H (oaSC S e A s)).c] +
      Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H] := by
  classical
  have hor := prEvent_or_le (secSC (T := T) (K := K) A >>= fun s =>
      ($ᵗ (PD n G M → F) : ProbComp _) >>= fun H => pure (s, H))
    (fun w => Win S (outH w.2 (oaSC S e A w.1)) (outH w.2 (oaSC S e A w.1)).c)
    (fun w => Acc (oaSB S e A w.1) (tgtB' e) (WinB' S e) w.2)
  have hm := prEvent_mono (secSC (T := T) (K := K) A >>= fun s =>
      ($ᵗ (PD n G M → F) : ProbComp _) >>= fun H => pure (s, H))
    (fun w => WinSUF3u e S T (cpair S w.1.1.2) (outH w.2 (oaSC S e A w.1))
      (outH w.2 (oaSC S e A w.1)).c)
    (fun w => Win S (outH w.2 (oaSC S e A w.1)) (outH w.2 (oaSC S e A w.1)).c ∨
      Acc (oaSB S e A w.1) (tgtB' e) (WinB' S e) w.2)
    (fun w hw => by
      have hout : outH w.2 (oaSC S e A w.1) = resP S.g w.2 (w.1.1.1 0 • S.g)
          (gameP e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
            (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
            (fun i => shOf S w.1.1.1 i • S.g)) := by
        unfold oaSC; rw [oaGame_out]
      have hI := gameP_recInv e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
        (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
        (fun i => shOf S w.1.1.1 i • S.g)
      rw [← show (outH w.2 (oaSC S e A w.1)).st = (gameP e (K := K) S.g A w.1.2 w.2
          (cpair S w.1.1.2) (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1))
          (w.1.1.1 0 • S.g) (fun i => shOf S w.1.1.1 i • S.g)).2 by rw [hout]; rfl] at hI
      rcases win3u_split S e S.g w.2 (cpair S w.1.1.2) _ _ hcT _ hI hw with h | h
      · exact Or.inl h
      · right
        unfold Acc WinB'
        unfold oaSB
        rw [outH_map]
        exact h)
  simp only [map_bind, map_pure] at hor hm
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hor hm ⊢
  exact hm.trans hor

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype G] [Fintype M] in
/-- A draw whose value is not used can be dropped: `X >>= fun _ => pure y` is distributed as
`pure y`. -/
theorem bind_const_pureB {β γ : Type} (X : ProbComp β) (y : γ) :
    (X >>= fun _ => pure y) =ᵈ (pure y : ProbComp γ) := by
  let : MeasurableSpace γ := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [show (X >>= fun _ => (pure y : ProbComp γ)) = (fun _ => y) <$> X by
    simp [map_eq_bind_pure_comp]]
  rw [OracleComp.evalDist_map_const]; simp

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype G] [Fintype M] in
/-- The same before any computation `c`: `X >>= fun _ => c` is distributed as `c`. -/
theorem bind_const_evalDistEqB {β γ : Type} (X : ProbComp β) (c : ProbComp γ) :
    (X >>= fun _ => c) =ᵈ c := by
  have e1 : (X >>= fun _ => c) = (X >>= fun _ => c >>= fun y => pure y) := by simp
  rw [e1]
  refine (EvalDistEq.bind_bind_swap X c (fun _ y => pure y)).trans ?_
  refine (EvalDistEq.bind_right c fun y => bind_const_pureB X y).trans ?_
  rw [bind_pure]

variable [Fintype F]

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [SampleableType F] [DecidableEq F]
  [Fintype F] [Field F] in
/-- The challenge vector determines its first entry and the nonce pairs, bijectively. -/
theorem psi_bijective [Finite F] :
    Function.Bijective
        (fun xs : Fin (2 * (n * K) + 1) → F => (xs 0, nsOf (n := n) (K := K) xs)) := by
  classical
  have := Fintype.ofFinite F
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hpq
    exact nsOf_injective _ _ hpq.1 hpq.2
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

omit [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] [DecidableEq F] [Fintype F]
  [Field F] in
/-- **Change of variables**: the reduction's draws give a uniform polynomial and uniform nonces. -/
theorem secretsB_evalDistEq [Finite F] {β : Type}
    (k : (Fin (T + 1) → F) × (Fin n → Fin K → F × F) → ProbComp β) :
    (do
      let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
      let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
      k (f, nsOf xs)) =ᵈ (secSC0 (n := n) (T := T) (K := K) >>= k) := by
  classical
  have := Fintype.ofFinite F
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [secSC0, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun f => ?_
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective (psi_bijective
    (n := n) (K := K) (F := F))).bind_left (fun p => k (f, p.2))
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  refine e1.trans ?_
  exact bind_const_evalDistEqB _ _

omit [Fintype F] in
/-- **The reduction of the second case wins whenever its local fork succeeds.** -/
theorem omdl_geB [Finite F] (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) :
    Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _);
        let c ← ($ᵗ F : ProbComp F)}[ForkOK (oaSB S e A s) (tgtB' e) (WinB' S e) H c] ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBLB S e (T := T) A))}[b = true] := by
  have := Fintype.ofFinite F
  rw [omdlExp_cached]
  unfold omdlDist
  have eB := EvalDistEq.bind_right ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) fun xs =>
    (redBLB_sim S e (T := T) A (fun i => xs i • S.g)).bind_left (fun z =>
      (pure (decide (z.1 = xs ∧ z.2.card ≤ 2 * (n * K))) : ProbComp Bool))
  rw [eB.prEvent_eq (fun b => b = true)]
  simp only [bind_assoc, pure_bind]
  have hsw : (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
        let ω ← A.gen
        let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaSB S e A ((f, nsOf xs), ω)) (tgtB' e) (WinB' S e) H c))
      =ᵈ (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _)
        let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
        let ω ← A.gen
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let c ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaSB S e A ((f, nsOf xs), ω)) (tgtB' e) (WinB' S e) H c)) :=
    EvalDistEq.bind_right _ fun xs => EvalDistEq.bind_bind_swap _ _ _
  have hsec := secretsB_evalDistEq (n := n) (K := K) (T := T) (F := F) (fun s => (do
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      let c ← ($ᵗ F : ProbComp F)
      pure (ForkOK (oaSB S e A (s, ω)) (tgtB' e) (WinB' S e) H c) : ProbComp Prop))
  have hm := prEvent_mono5 ($ᵗ (Fin (2 * (n * K) + 1) → F) : ProbComp _) (fun _ => A.gen)
    ($ᵗ (Fin (T + 1) → F) : ProbComp _) ($ᵗ (PD n G M → F) : ProbComp _) ($ᵗ F : ProbComp F)
    (fun xs ω f H c' => ForkOK (oaSB S e A ((f, nsOf xs), ω)) (tgtB' e) (WinB' S e) H c')
    (fun xs ω f H c' => (outBB S e A ω (fun i => xs i • S.g) f H c').1 = xs ∧
      (outBB S e A ω (fun i => xs i • S.g) f H c').2.card ≤ 2 * (n * K))
    (fun xs ω f H c' hw => outBB_good S e hinj A ω xs f H c' hw)
  refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
  · have e' := (hsw.trans hsec).prEvent_eq (fun b => b)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at e' ⊢
    simp only [secSC, bind_assoc, pure_bind]
    exact e'.symm
  · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      decide_eq_true_eq]

/-- **The second case, bounded**: with `ε_B` its acceptance probability and every run logging at
most `q` points, `ε_B (ε_B / q − 1/|F|)` is at most the OMDL advantage of `cached (redBLB S e A)`.
-/
theorem caseB_omdl (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H] *
      (Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
          Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H] / ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) -
        (Fintype.card F : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBLB S e (T := T) A))}[b = true] := by
  have hq : ∀ s H, (logH H (oaSB (T := T) (K := K) S e A s)).length ≤ qH + (n + 1) * qS + 1 :=
    fun s H => by
      unfold oaSB; rw [logH_map]
      exact oaGame_log_le S e A hH hS _ _ _ _ H
  exact (localFork (secSC (T := T) (K := K) A) (oaSB S e A) (tgtB' e) (WinB' S e) _ hq
    (fun s H h => tgtB_logged S e A s H h)).trans (omdl_geB S e hinj A)

end game

/-! ## The theorem -/

/-- **Plain FROST (FROST1) is TS-SUF-3u secure under OMDL in the random-oracle model** (trusted
dealer, `t − 1 = d` static corruptions, any `t ≤ n`). For a forger making at most `q_H` hash
queries and `q_S` signing requests, with `q = q_H + (n + 1) q_S + 1`: its TS-SUF-3u success is at
most `Pr[realGame] + ε_B`; `Pr[realGame]` is bounded by `plainFrost_omdl` (the OMDL adversary
`cached (redBL S e A)`), and `ε_B (ε_B / q − 1/|F|)` by the OMDL advantage of
`cached (redBLB S e A)`, which forks at the binding factor of an honest member that holds an
unused token in the forged request and did not answer it. -/
theorem plainFrost_tsSuf3u {d : ℕ} [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) [SampleableType F] [Fintype F] [Fintype G]
    [Fintype M] (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    let εB := Pr{let s ← secSC (T := d) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H]
    Pr{let b ← tsSuf3uGame (K := K) (T := d) S e A}[b = true] ≤
        Pr{let b ← realGame (K := K) S e A}[b = true] + εB ∧
      εB * (εB / ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) ≤
        Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBLB S e (T := d) A))}[b = true] := by
  intro εB
  refine ⟨?_, caseB_omdl S e hinj A hH hS⟩
  rw [tsSuf3u_eq, realGame_eq]
  refine (tsSuf3u_split S e rfl A).trans (le_of_eq ?_)
  congr 1
  simp only [secSC, secSC0, secS, secS0, oaS, oaSC]
  congr
  funext s
  congr
  funext H
  unfold Acc
  rw [oaGame_out, oaGame_out]
  rfl

end Frost.Plain
