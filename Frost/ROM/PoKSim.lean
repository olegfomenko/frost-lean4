import Frost.ROM.PrepBlock
import Frost.ROM.Fill

/-!
  # Simulating the honest preprocessing proof of knowledge (R4, CDH part)

  The honest participant proves knowledge of its one-time VRF keys `(aⱼ, bⱼ)` with a batched
  Schnorr proof whose commitment is the hash `Kₕ = H₃(Kₕ₁, …, Kₕπ)`. KG20's simulator does not
  know these keys; it publishes a uniform `Kₕ`, takes uniform responses `μ`, and **programs** the
  batch point once the challenge `cₕ = H₄(h, Φ)` is known (`prepCompP`).

  `prepCompP_le_R`: for every event, the programmed batch, restricted to a successful programming
  (`fresh`), is at most as likely as the real batch (`prepCompR`). The proof: the responses `μ` are
  uniform exactly when the real nonces `k = μ - (a, b) cₕ` are, which gives the same batch point;
  the forger's queries before the programming are dominated by the run in which the point is
  already filled (`lazyP_fill_le`); and from there the programming is a no-op
  (`lazyP_run_bind_prog`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- The part of a batch before the honest round-2 response: the forger's round 1, `Φ`, `cₕ`. -/
def prepPre (σ : A.St) (Kh : F) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (A.St × (Fin (d + 1) → F) × F × F) := do
  let (σ, Ks) ← bstage (A.prep1 σ Kh)
  let Ks' := Function.update Ks h Kh
  let Φ ← bro (π := π) (Ctx := Ctx) (M := M) (.phi Ks')
  let c ← bro (π := π) (Ctx := Ctx) (M := M) (.four h Φ)
  pure (σ, Ks', Φ, c)

/-- The part of a batch after the honest response `μ` (and the programming answer `fr`). -/
def prepTail (hpub : Fin π → PubTuple G) (μ : Fin π → F × F)
    (x : A.St × (Fin (d + 1) → F) × F × F) (fr : Bool) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (PrepRes d π F G A.St) := do
  let (σ, LJ) ← bstage (A.prep2 x.1 (hpub, μ))
  let ok ← prepVerify S h LJ x.2.2.1 x.2.1
  pure ⟨σ, ok, x.2.1, x.2.2.1, x.2.2.2, LJ, fr⟩

/-- The programmed batch point for responses `μ` and challenge `c`. -/
def progPt (hpub : Fin π → PubTuple G) (μ : Fin π → F × F) (c : F) : HDom d π F G Ctx M :=
  .three (batchKR hpub fun j => ((μ j).1 • S.g - c • (hpub j).A, (μ j).2 • S.g - c • (hpub j).B))

/-- The real responses `μ = k + (a, b) c`. -/
def resp (sec : Fin π → NonceSecrets F) (k : Fin π → F × F) (c : F) : Fin π → F × F :=
  fun j => ((k j).1 + (sec j).a * c, (k j).2 + (sec j).b * c)

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- The programmed batch `prepCompP`, split at its programming query: `prepPre` (the forger's
round 1, `Φ` and `cₕ`), then the programming of the batch point `progPt` to `Kh`, then
`prepTail`. -/
theorem prepCompP_eq (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F) :
    prepCompP S h A σ hpub Kh μ = prepPre h A σ Kh >>= fun x =>
      bprog (π := π) (Ctx := Ctx) (M := M) (progPt S hpub μ x.2.2.2) Kh >>= fun fr =>
        prepTail S h A hpub μ x fr := by
  simp [prepCompP, prepPre, prepTail, progPt, bind_assoc]

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem prepCompR_eq (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (k : Fin π → F × F) :
    prepCompR S h A σ hpub sec k = bro (π := π) (Ctx := Ctx) (M := M) (.three (batchK S hpub k)) >>=
      fun Kh => prepPre h A σ Kh >>= fun x => prepTail S h A hpub (resp sec k x.2.2.2) x true := by
  simp [prepCompR, prepPre, prepTail, bind_assoc]
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem progPt_resp (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (hA : ∀ j, (hpub j).A = (sec j).a • S.g) (hB : ∀ j, (hpub j).B = (sec j).b • S.g)
    (k : Fin π → F × F) (c : F) :
    progPt (Ctx := Ctx) (M := M) S hpub (resp sec k c) c = .three (batchK S hpub k) := by
  unfold progPt batchKR batchK resp
  congr 1; funext j
  simp only [hA, hB, add_smul, smul_smul, mul_comm (sec j).a, mul_comm (sec j).b,
    add_sub_cancel_right]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem resp_bijective (sec : Fin π → NonceSecrets F) (c : F) :
    Function.Bijective fun k => resp sec k c := by
  refine ⟨fun k k' e => ?_, fun μ => ⟨fun j => ((μ j).1 - (sec j).a * c, (μ j).2 - (sec j).b * c),
    by funext j; simp [resp]⟩⟩
  funext j
  have := congrFun e j
  simp only [resp, Prod.mk.injEq, add_left_inj] at this
  exact Prod.ext this.1 this.2

/-- **Resampling the responses as nonces.** The programmed batch with uniform `μ` is the batch with
uniform nonces `k`, responses `k + (a, b) cₕ`, and the batch point of `k`. -/
theorem prepCompP_resample (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (hA : ∀ j, (hpub j).A = (sec j).a • S.g) (hB : ∀ j, (hpub j).B = (sec j).b • S.g)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    (do
      let Kh ← ($ᵗ F : ProbComp F)
      let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
      (simulateQ lazyP (prepCompP S h A σ hpub Kh μ)).run c₀) =ᵈ
    (do
      let k ← ($ᵗ (Fin π → F × F) : ProbComp _)
      let Kh ← ($ᵗ F : ProbComp F)
      (simulateQ lazyP (prepPre h A σ Kh >>= fun x =>
        bprog (π := π) (Ctx := Ctx) (M := M) (.three (batchK S hpub k)) Kh >>= fun fr =>
          prepTail S h A hpub (resp sec k x.2.2.2) x fr)).run c₀) := by
  let : MeasurableSpace (PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [prepCompP_eq, simulateQ_bind, StateT.run_bind]
  let post : (Fin π → F × F) → F → A.St × (Fin (d + 1) → F) × F × F →
      (HSpec d π F G Ctx M).QueryCache → ProbComp (PrepRes d π F G A.St ×
        (HSpec d π F G Ctx M).QueryCache) := fun μ Kh x c =>
    (simulateQ lazyP (bprog (π := π) (Ctx := Ctx) (M := M) (progPt S hpub μ x.2.2.2) Kh)).run c >>=
      fun p => (simulateQ lazyP (prepTail S h A hpub μ x p.1)).run p.2
  have hR : ∀ (k : Fin π → F × F) Kh (x : A.St × (Fin (d + 1) → F) × F × F) c,
      ((simulateQ lazyP (bprog (π := π) (Ctx := Ctx) (M := M) (.three (batchK S hpub k)) Kh)).run c
        >>= fun p => (simulateQ lazyP (prepTail S h A hpub (resp sec k x.2.2.2) x p.1)).run p.2) =
      post (resp sec k x.2.2.2) Kh x c := by
    intro k Kh x c
    simp only [post, progPt_resp S hpub sec hA hB]
  simp only [hR]
  calc 𝒟[($ᵗ F : ProbComp F) >>= fun Kh => ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun μ =>
        (simulateQ lazyP (prepPre h A σ Kh)).run c₀ >>= fun y => post μ Kh y.1 y.2]
      = 𝒟[($ᵗ F : ProbComp F) >>= fun Kh => (simulateQ lazyP (prepPre h A σ Kh)).run c₀ >>= fun y =>
        ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun μ => post μ Kh y.1 y.2] := by
        refine evalDist_bind_congr_of_support _ _ _ fun Kh _ => ?_
        exact OracleComp.evalDist_bind_bind_swap _ _ _
    _ = 𝒟[($ᵗ F : ProbComp F) >>= fun Kh => (simulateQ lazyP (prepPre h A σ Kh)).run c₀ >>= fun y =>
        ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun k => post (resp sec k y.1.2.2.2) Kh y.1 y.2] := by
        refine evalDist_bind_congr_of_support _ _ _ fun Kh _ => ?_
        refine evalDist_bind_congr_of_support _ _ _ fun y _ => ?_
        have hb := (SampleableType.map_uniformSample_evalDistEq_of_bijective
          (resp_bijective sec y.1.2.2.2)).symm.bind_left fun μ => post μ Kh y.1 y.2
        rw [hb.evalDist_eq, bind_map_left]
    _ = 𝒟[($ᵗ F : ProbComp F) >>= fun Kh => ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun k =>
        (simulateQ lazyP (prepPre h A σ Kh)).run c₀ >>= fun y =>
          post (resp sec k y.1.2.2.2) Kh y.1 y.2] := by
        refine evalDist_bind_congr_of_support _ _ _ fun Kh _ => ?_
        exact (OracleComp.evalDist_bind_bind_swap _ _ _).symm
    _ = _ := OracleComp.evalDist_bind_bind_swap _ _ _

/-- The batch with fixed nonces `k` and the honest batch point programmed to `Kₕ`. -/
def bodyP (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (k : Fin π → F × F) (Kh : F) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (PrepRes d π F G A.St) :=
  prepPre h A σ Kh >>= fun x =>
    bprog (π := π) (Ctx := Ctx) (M := M) (.three (batchK S hpub k)) Kh >>= fun fr =>
      prepTail S h A hpub (resp sec k x.2.2.2) x fr

/-- The real batch after its first query (`Kₕ` given). -/
def bodyR (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (k : Fin π → F × F) (Kh : F) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (PrepRes d π F G A.St) :=
  prepPre h A σ Kh >>= fun x => prepTail S h A hpub (resp sec k x.2.2.2) x true

theorem prepTail_fresh {hpub : Fin π → PubTuple G} {μ : Fin π → F × F}
    {x : A.St × (Fin (d + 1) → F) × F × F} {fr : Bool} {c : (HSpec d π F G Ctx M).QueryCache}
    {z : PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache}
    (hz : z ∈ support ((simulateQ lazyP (prepTail S h A hpub μ x fr)).run c)) : z.1.fresh = fr := by
  simp only [prepTail, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

/-- After a successful programming, the batch point holds `Kₕ`. -/
theorem bodyP_fresh {σ : A.St} {hpub : Fin π → PubTuple G} {sec : Fin π → NonceSecrets F}
    {k : Fin π → F × F} {Kh : F} {c : (HSpec d π F G Ctx M).QueryCache}
    {z : PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache}
    (hz : z ∈ support ((simulateQ lazyP (bodyP S h A σ hpub sec k Kh)).run c))
    (hf : z.1.fresh = true) : z.2 (.three (batchK S hpub k)) = some Kh := by
  simp only [bodyP, bprog, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, _, w, hw, hz⟩ := hz
  have hfr := prepTail_fresh S h A hz
  rw [show simulateQ (lazyP (D := HDom d π F G Ctx M) (R := F))
      (liftM ((PSpec (HDom d π F G Ctx M) F).query (.inr (.three (batchK S hpub k), Kh))) :
        OracleComp (PSpec (HDom d π F G Ctx M) F) Bool) =
      lazyP (.inr (.three (batchK S hpub k), Kh)) by simp, lazyP_run_inr] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  dsimp only at hfr hz ⊢
  have hok : progOk y.2 (.three (batchK S hpub k), Kh) = true := hfr ▸ hf
  refine lazyP_run_mono _ _ z hz ?_
  cases hy : y.2 (.three (batchK S hpub k)) with
  | none =>
    rw [progC_of_none (p := ((HDom.three (batchK S hpub k) : HDom d π F G Ctx M), Kh)) hy]
    simp
  | some w =>
    simp only [progOk, hy, decide_eq_true_eq] at hok
    subst hok
    rw [progC_of_some (p := ((HDom.three (batchK S hpub k) : HDom d π F G Ctx M), w)) hy, hy]

/-- **Programming dominated by the real batch, for fixed nonces.** -/
theorem bodyP_le_R (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (k : Fin π → F × F) (c₀ : (HSpec d π F G Ctx M).QueryCache)
    (Q : PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache → Prop) :
    Pr{let z ← ($ᵗ F : ProbComp F) >>= fun Kh =>
        (simulateQ lazyP (bodyP S h A σ hpub sec k Kh)).run c₀}[Q z ∧ z.1.fresh = true] ≤
      Pr{let z ← (simulateQ lazyP (prepCompR S h A σ hpub sec k)).run c₀}[Q z] := by
  classical
  set X : HDom d π F G Ctx M := .three (batchK S hpub k) with hX
  have key : ∀ Kh : F,
      Pr{let z ← (simulateQ lazyP (bodyP S h A σ hpub sec k Kh)).run c₀}[Q z ∧ z.1.fresh = true] ≤
        if c₀ X = none ∨ c₀ X = some Kh then
          Pr{let z ← (simulateQ lazyP (bodyR S h A σ hpub sec k Kh)).run (progC c₀ (X, Kh))}[Q z]
        else 0 := by
    intro Kh
    by_cases hbad : BadAt X Kh c₀
    · obtain ⟨w, hw, hne⟩ := hbad
      refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => ?_))
        zero_le
      have h1 := bodyP_fresh S h A hz hq.2
      have h2 := lazyP_run_mono _ c₀ z hz hw
      rw [h1] at h2
      exact hne (Option.some.inj h2).symm
    · have hc : c₀ X = none ∨ c₀ X = some Kh := by
        cases hcx : c₀ X with
        | none => exact Or.inl rfl
        | some w =>
          refine Or.inr ?_
          by_contra hne
          exact hbad ⟨w, hcx, fun e => hne (by rw [e])⟩
      rw [ite_eq_left hc]
      have hfill : (progC c₀ (X, Kh)) X = some Kh := by
        rcases hc with hc | hc
        · rw [progC_of_none (p := (X, Kh)) hc]; simp
        · rw [progC_of_some (p := (X, Kh)) hc, hc]
      calc _ ≤ Pr{let z ← (simulateQ lazyP (bodyP S h A σ hpub sec k Kh)).run c₀}[
              Q (z.1, progC z.2 (X, Kh)) ∧ ¬BadAt X Kh z.2] := by
            refine prEvent_mono_of_support _ _ _ fun z hz hq => ?_
            have h1 := bodyP_fresh S h A hz hq.2
            refine ⟨?_, fun ⟨w, hw, hne⟩ => hne ?_⟩
            · rw [progC_of_some (p := (X, Kh)) h1]; exact hq.1
            · rw [h1] at hw; exact (Option.some.inj hw).symm
        _ ≤ Pr{let z ← (simulateQ lazyP (bodyP S h A σ hpub sec k Kh)).run (progC c₀ (X, Kh))}[
            Q z] :=
            lazyP_fill_le _ c₀ X Kh Q
        _ = _ := by
            have := lazyP_run_bind_prog (prepPre h A σ Kh) X Kh
              (fun x fr => prepTail S h A hpub (resp sec k x.2.2.2) x fr) _ hfill
            exact this.prEvent_eq (fun z => Q z)
  rw [prepCompR_eq]
  cases hcx : c₀ X with
  | none =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyP_bro]
    rw [show (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M) X).run c₀ =
      (lazyP (D := HDom d π F G Ctx M) (R := F) (.inl X)).run c₀ by simp [lazyP],
      lazyP_run_inl_none hcx]
    simp only [bind_assoc, pure_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun Kh => ?_
    refine (key Kh).trans (le_of_eq ?_)
    rw [ite_eq_left (Or.inl hcx), progC_of_none (p := (X, Kh)) hcx]
    simp [bodyR, simulateQ_bind, StateT.run_bind]
  | some w =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyP_bro]
    rw [show (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M) X).run c₀ =
      (lazyP (D := HDom d π F G Ctx M) (R := F) (.inl X)).run c₀ by simp [lazyP],
      lazyP_run_inl_some hcx, pure_bind]
    apply prEvent_bind_le_of_forall_le
    intro Kh
    refine (key Kh).trans ?_
    split_ifs with hc
    · rcases hc with hc | hc
      · rw [hcx] at hc; exact absurd hc (by simp)
      · rw [hcx] at hc
        obtain rfl := Option.some.inj hc
        rw [progC_of_some (p := (X, w)) hcx]
        simp [bodyR, simulateQ_bind, StateT.run_bind]
    · exact zero_le

/-- **The simulated honest proof, per batch.** The batch with uniform `Kₕ` and responses `μ` and
the programmed batch point, restricted to a successful programming, puts on every event at most
the mass of the real batch with uniform nonces. -/
theorem prepCompP_le_R (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (hA : ∀ j, (hpub j).A = (sec j).a • S.g) (hB : ∀ j, (hpub j).B = (sec j).b • S.g)
    (c₀ : (HSpec d π F G Ctx M).QueryCache)
    (Q : PrepRes d π F G A.St × (HSpec d π F G Ctx M).QueryCache → Prop) :
    Pr{let z ← ($ᵗ F : ProbComp F) >>= fun Kh => ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun μ =>
        (simulateQ lazyP (prepCompP S h A σ hpub Kh μ)).run c₀}[Q z ∧ z.1.fresh = true] ≤
      Pr{let z ← ($ᵗ (Fin π → F × F) : ProbComp _) >>= fun k =>
        (simulateQ lazyP (prepCompR S h A σ hpub sec k)).run c₀}[Q z] := by
  rw [(prepCompP_resample S h A σ hpub sec hA hB c₀).prEvent_eq (fun z => Q z ∧ z.1.fresh = true)]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun k => ?_
  exact bodyP_le_R S h A σ hpub sec k c₀ Q

end Frost.ROM.Interactive
