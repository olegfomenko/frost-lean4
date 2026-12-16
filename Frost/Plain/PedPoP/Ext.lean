import Frost.Plain.PedPoP.Crux

/-!
  # Plain FROST with PedPoP: the rewinding extraction

  * `kgWit_spec` (special soundness): two accepted transcripts of the same proof with distinct
    challenges give `aₗ₀` with `aₗ₀ • g = φₗ₀`.
  * `extOK_of_all`: when every corrupted secret was extracted, the extraction is correct
    (`ExtOK`), for seeds at least as long as the query bound of KeyGen round 1.
  * `prEvent_extFail_le`: with uniform seeds, the probability that every corrupted proof is valid
    with its challenge among the first `Q` seed entries, yet some secret is not extracted, is at
    most `d Q (1/(N+1) + N/|F|)` (from `Frost.ROM.prEvent_extractOne_fail_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F] in
/-- **Special soundness for KeyGen proofs.** -/
theorem kgWit_spec (A : PPForger n d π F G M) (l : Fin n) (z b : Obs (KGR A) (KD n G) F)
    (hz : ValidObs (kgTgt (A := A)) (kgValid S A) l z)
    (hb : ValidObs (kgTgt (A := A)) (kgValid S A) l b)
    (ht : kgTgt (A := A) l z.1 = kgTgt l b.1)
    (hc : chalOf (kgTgt (A := A)) l b ≠ chalOf kgTgt l z) :
    kgWit l z b • S.g = (z.1.2.1 l).commitment 0 := by
  obtain ⟨cz, hcz, hvz⟩ := hz
  obtain ⟨cb, hcb, hvb⟩ := hb
  simp only [kgTgt, kgPt, Prod.mk.injEq] at ht
  obtain ⟨-, hφ, hR⟩ := ht
  unfold kgValid kgOk at hvz hvb
  rw [← hφ, ← hR] at hvb
  have hne : cz - cb ≠ 0 := sub_ne_zero.2 fun e => hc (by rw [hcb, hcz, e])
  simp only [kgWit, hcz, hcb, Option.getD_some]
  rw [div_eq_inv_mul, mul_smul, sub_smul, hvz, hvb]
  rw [show (z.1.2.1 l).proof.commitment + cz • (z.1.2.1 l).commitment 0 -
      ((z.1.2.1 l).proof.commitment + cb • (z.1.2.1 l).commitment 0) =
      (cz - cb) • (z.1.2.1 l).commitment 0 by rw [sub_smul]; abel]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The KeyGen round-1 computation with the signing hashes fixed, as a seeded computation. -/
def kgO (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (PSpec (KD n G) F) (KGR A) :=
  liftComp (subP Hp (kgComp S e A ω hb)) (PSpec (KD n G) F)

omit [DecidableEq M] [Finite F] in
/-- **A returned rerun gives the secret.** -/
theorem extractD_spec (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N nq : ℕ) (u : List F)
    (vs : List (List F)) (hn : (subP Hp (kgComp S e A ω hb)).IsQueryBoundP (fun _ => True) nq)
    (hu : nq ≤ u.length) (hQ : Q ≤ u.length) (hvs : ∀ v ∈ vs, nq ≤ v.length) (l : Fin n)
    {b : Obs (KGR A) (KD n G) F}
    (he : extractD S e Hp A ω hb c0 Q N u vs
      (seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u, []))) l = some b) :
    kgWit l (seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u, []))) b • S.g =
      ((runSeed (subP Hp (kgComp S e A ω hb)) (c0, u, [])).1.2.1 l).commitment 0 := by
  classical
  set z := runSeed (subP Hp (kgComp S e A ω hb)) (c0, u, [])
  unfold extractD at he
  split_ifs at he with hv
  cases hp : posOf (kgTgt (A := A)) l (seedObs z) with
  | none => rw [hp] at he; cases he
  | some s =>
    rw [hp] at he
    simp only at he
    split_ifs at he with hs
    have hmem := List.mem_of_find?_eq_some he
    have hgood : Good (kgTgt (A := A)) (kgValid S A) l (seedObs z) b := by
      simpa using List.find?_some he
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hmem
    have hvlen : nq ≤ v.length := hvs v (List.mem_of_mem_take hv')
    have hz : z ∈ support ((simulateQ seedRO (kgO S e Hp A ω hb)).run (c0, u, [])) := by
      rw [kgO, seedRO_lift_det _ nq hn _ hu]; simp [z]
    have hb' : runSeed (subP Hp (kgComp S e A ω hb)) (c0, u.take s ++ v, []) ∈
        support ((simulateQ seedRO (kgO S e Hp A ω hb)).run (c0, u.take s ++ v, [])) := by
      rw [kgO, seedRO_lift_det _ nq hn _ (by simp; omega)]; simp
    have ht := tgt_eq_of_pos (kgTgt (A := A)) (show s ≤ u.length by omega) hz hb' hp
      (hgood.2.1.trans hp)
    exact kgWit_spec S A l _ _ hv hgood.1 ht hgood.2.2

omit [DecidableEq M] in
/-- **Correctness of the extraction** once every corrupted secret was extracted. -/
theorem extOK_of_all [Inhabited M] (A : PPForger n d π F G M) (Q N nq : ℕ) (f : Fin (d + 1) → F)
    (τ : BTape A) (Hp : PD n G M → F)
    (hn : (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))).IsQueryBoundP (fun _ => True) nq)
    (hu : nq ≤ τ.u.length) (hQ : Q ≤ τ.u.length) (hvs : ∀ v ∈ τ.vs, nq ≤ v.length)
    (hall : ∀ l, l ∈ corrSet e → (extractD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u
      τ.vs (seedObs (R1T S e h A f τ Hp)) l).isSome) :
    ExtOK S e h A Q N f τ Hp := by
  classical
  unfold ExtOK offC
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ corrSet e
  · simp only [hl, ite_true]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hall l hl)
    have he : (extractAllD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u τ.vs
        (seedObs (R1T S e h A f τ Hp)))[l.1]?.join = some b := by
      unfold extractAllD
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)]
      simp [hl, hb]
    rw [he]
    exact extractD_spec S e Hp A τ.ω _ _ Q N nq τ.u τ.vs hn hu hQ hvs l hb
  · simp [hl]

omit [Field F] [DecidableEq F] [Finite F] [SampleableType F] in
/-- Every outcome of `reps X N` is a list of length `N`. -/
theorem length_of_mem_support_reps {β : Type} {X : ProbComp β} {N : ℕ} {bs : List β}
    (hbs : bs ∈ support (reps X N)) : bs.length = N := by
  induction N generalizing bs with
  | zero => simp [reps] at hbs; simp [hbs]
  | succ N ih =>
    simp only [reps, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbs
    obtain ⟨_, _, bs', hbs', rfl⟩ := hbs
    simp [ih hbs']

omit [Field F] [DecidableEq F] [Finite F] [SampleableType F] in
/-- If `Y` is distributed as `g <$> X`, then `N` independent runs of `Y` are distributed as `g`
mapped over `N` independent runs of `X`. -/
theorem reps_map_evalDistEq {β γ : Type} (X : ProbComp β) (Y : ProbComp γ) (g : β → γ)
    (hY : Y =ᵈ g <$> X) (N : ℕ) : reps Y N =ᵈ (List.map g) <$> reps X N := by
  induction N with
  | zero => simp [reps]
  | succ N ih =>
    simp only [reps]
    refine (hY.bind_left _).trans ?_
    refine (EvalDistEq.bind_right _ fun b => ih.bind_left _).trans ?_
    simp only [map_bind, map_pure, bind_map_left, List.map_cons]
    exact EvalDistEq.refl _

omit [Field F] [DecidableEq F] [Finite F] [SampleableType F] in
/-- A draw whose value is not used can be dropped: `X >>= fun _ => pure c` is distributed as
`pure c`. -/
theorem bind_const_evalDistEq {β γ : Type} (X : ProbComp β) (c : γ) :
    (X >>= fun _ => pure c) =ᵈ (pure c : ProbComp γ) := by
  let : MeasurableSpace γ := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [show (X >>= fun _ => (pure c : ProbComp γ)) = (fun _ => c) <$> X by
    simp [map_eq_bind_pure_comp]]
  rw [OracleComp.evalDist_map_const]; simp

/-- The seeded observation of KeyGen round 1. -/
noncomputable def zOf (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (u : List F) :
    Obs (KGR A) (KD n G) F :=
  seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u, []))

/-- The extraction experiment for `l`: uniform seeds, then the deterministic rewinding. -/
noncomputable def extExpD (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (l : Fin n) :
    ProbComp (Obs (KGR A) (KD n G) F × Option (Obs (KGR A) (KD n G) F)) := do
  let u ← unifList F Q
  let vs ← reps (unifList F Q) N
  pure (zOf S e Hp A ω hb c0 u, extractD S e Hp A ω hb c0 Q N u vs (zOf S e Hp A ω hb c0 u) l)

omit [DecidableEq M] [Finite F] in
/-- **The deterministic rewinding over uniform seeds is Phase 3's extraction experiment.** -/
theorem extExpD_evalDistEq (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N nq : ℕ)
    (hn : (subP Hp (kgComp S e A ω hb)).IsQueryBoundP (fun _ => True) nq) (hnQ : nq ≤ Q)
    (l : Fin n) :
    extExpD S e Hp A ω hb c0 Q N l =ᵈ
      extractExp (kgTgt (A := A)) (kgValid S A) (kgO S e Hp A ω hb) c0 Q N l := by
  unfold extExpD extractExp
  refine EvalDistEq.bind_congr_of_support _ fun u hu => ?_
  have hlen := length_of_mem_support_unifList hu
  rw [kgO, seedRO_lift_det _ nq hn _ (by simp; omega), map_pure, pure_bind, ← kgO]
  change _ =ᵈ (extractOne (kgTgt (A := A)) (kgValid S A) (kgO S e Hp A ω hb) c0 Q N l
    u (zOf S e Hp A ω hb c0 u) >>= fun eo => pure (zOf S e Hp A ω hb c0 u, eo))
  unfold extractOne extractD
  split_ifs with hv
  · cases hp : posOf (kgTgt (A := A)) l (zOf S e Hp A ω hb c0 u) with
    | none =>
      simp only [pure_bind]
      exact bind_const_evalDistEq _ _
    | some s =>
      simp only
      split_ifs with hs
      · simp only [bind_assoc, pure_bind]
        have hre : seedRerun (kgO S e Hp A ω hb) c0 Q (u.take s) =ᵈ
            (fun v => seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u.take s ++ v, []))) <$>
              unifList F Q := by
          unfold seedRerun
          rw [map_eq_bind_pure_comp]
          refine EvalDistEq.bind_congr_of_support _ fun v hv => ?_
          have hvl := length_of_mem_support_unifList hv
          rw [kgO, seedRO_lift_det _ nq hn _ (by simp; omega), map_pure]
          exact EvalDistEq.refl _
        refine EvalDistEq.trans ?_ (((reps_map_evalDistEq _ _ _ hre N).symm).bind_left _)
        simp only [bind_map_left]
        refine EvalDistEq.bind_congr_of_support _ fun vs hvs => ?_
        rw [List.take_of_length_le (le_of_eq (length_of_mem_support_reps hvs))]
      · simp only [pure_bind]
        exact bind_const_evalDistEq _ _
  · simp only [pure_bind]
    exact bind_const_evalDistEq _ _

/-- The extraction fails while every corrupted proof is valid with its challenge among the first
`Q` seed entries. -/
def ExtFail (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) : Prop :=
  (∀ l, l ∈ corrSet e → ValidObs (kgTgt (A := A)) (kgValid S A) l (zOf S e Hp A ω hb c0 u) ∧
    ∃ s < Q, posOf (kgTgt (A := A)) l (zOf S e Hp A ω hb c0 u) = some s) ∧
  ¬ ∀ l, l ∈ corrSet e → (extractD S e Hp A ω hb c0 Q N u vs (zOf S e Hp A ω hb c0 u) l).isSome

omit [DecidableEq M] [Finite F] in
/-- **Failure of the extraction**: at most `d Q (1/(N+1) + N/|F|)`. -/
theorem prEvent_extFail_le [Fintype F] (Hp : PD n G M → F) (A : PPForger n d π F G M)
    (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N nq : ℕ)
    (hn : (subP Hp (kgComp S e A ω hb)).IsQueryBoundP (fun _ => True) nq) (hnQ : nq ≤ Q) :
    Pr{let u ← unifList F Q; let vs ← reps (unifList F Q) N}[
        ExtFail S e Hp A ω hb c0 Q N u vs] ≤
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  classical
  classical
  set P : ProbComp (List F × List (List F)) := do
    let u ← unifList F Q
    let vs ← reps (unifList F Q) N
    pure (u, vs) with hP
  have e0 : Pr{let u ← unifList F Q; let vs ← reps (unifList F Q) N}[
      ExtFail S e Hp A ω hb c0 Q N u vs] =
      Pr{let r ← P}[ExtFail S e Hp A ω hb c0 Q N r.1 r.2] := by
    simp [hP, map_eq_bind_pure_comp]
  rw [e0]
  have hmono : Pr{let r ← P}[ExtFail S e Hp A ω hb c0 Q N r.1 r.2] ≤
      Pr{let r ← P}[∃ l ∈ corrSet e,
        ValidObs (kgTgt (A := A)) (kgValid S A) l (zOf S e Hp A ω hb c0 r.1) ∧
        (∃ s < Q, posOf (kgTgt (A := A)) l (zOf S e Hp A ω hb c0 r.1) = some s) ∧
        extractD S e Hp A ω hb c0 Q N r.1 r.2 (zOf S e Hp A ω hb c0 r.1) l = none] := by
    refine prEvent_mono _ _ _ fun r hr => ?_
    obtain ⟨hall, hnot⟩ := hr
    push Not at hnot
    obtain ⟨l, hl, hns⟩ := hnot
    exact ⟨l, hl, (hall l hl).1, (hall l hl).2, by simpa using hns⟩
  refine hmono.trans ((prEvent_exists_finset_le _ _ _).trans ?_)
  have hcard : (corrSet e).card = d := by simp [corrSet]
  calc _ ≤ ∑ _l ∈ corrSet e,
        (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hm : extExpD S e Hp A ω hb c0 Q N l = (fun r => (zOf S e Hp A ω hb c0 r.1,
            extractD S e Hp A ω hb c0 Q N r.1 r.2 (zOf S e Hp A ω hb c0 r.1) l)) <$> P := by
          simp [extExpD, hP, map_bind]
        have := prEvent_extractOne_fail_le (kgTgt (A := A)) (kgValid S A) (kgO S e Hp A ω hb)
          c0 Q N l
        rw [← (extExpD_evalDistEq S e Hp A ω hb c0 Q N nq hn hnQ l).prEvent_eq, hm,
          prEvent_map] at this
        exact this
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

end Frost.Plain.PedPoP
