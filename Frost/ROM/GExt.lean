import Frost.ROM.SimP
import Frost.ROM.KGBlock
import Frost.ROM.PrepExtractFail

/-!
  # The extraction game (R4, completion plan step 5)

  `extImpl` plays `simPImpl` and, at the KeyGen block and at every preprocessing batch, runs the
  block with a seeded random oracle and **rewinds** it to extract the corrupted participants'
  KeyGen secrets and VRF keys (`kgExtract`, `prepExtract`). The extracted values are recorded
  (`ExtRec`); a failed extraction on an accepted block raises `fail`.

  `ext_proj`: forgetting the record, every step of `extImpl` has the distribution of the step of
  `simPImpl`, because a seeded run with a uniform seed is a lazy run and the rewinding only feeds
  the record. Hence the whole game projects to the programmed-proof game (`ext_run_proj`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-- What the extraction game records. -/
structure ExtRec (d : ℕ) (F : Type) where
  /-- The KeyGen block was extracted. -/
  kgDone : Bool
  /-- The corrupted participants' KeyGen secrets. -/
  kgSec : Fin (d + 1) → F
  /-- The corrupted participants' VRF keys, one entry per usable tuple, in order. -/
  vrf : List (Fin (d + 1) → F × F)
  /-- An extraction failed on an accepted block. -/
  fail : Bool

/-- Nothing extracted yet. -/
def ExtRec.init : ExtRec d F := ⟨false, fun _ => 0, [], false⟩

/-- The state of the extraction game. -/
abbrev EState (d π : ℕ) (F G Ctx M : Type) := PState d π F G Ctx M × ExtRec d F

/-- Lift a step of the programmed-proof game, keeping the record. -/
def liftExt {α : Type} (m : StateT (PState d π F G Ctx M) ProbComp α) :
    StateT (EState d π F G Ctx M) ProbComp α := fun st => do
  let z ← m.run st.1
  pure (z.1, (z.2, st.2))

/-- The KeyGen block with extraction (before KeyGen has finished). -/
noncomputable def extKG (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let k ← ($ᵗ F : ProbComp F)
  let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
    (.kg h S.ctx (a 0 • S.g) (k • S.g))).run st.1.1.1.1
  let x ← kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N
  pure ((x.1.1.1, kgSh S h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) x.1.1),
    ((((x.1.2.1, kgUpd h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) x.1.1), st.1.1.2),
      ⟨st.1.2.badP, st.1.2.steps + 1⟩),
      if st.2.kgDone then st.2 else
        { st.2 with
          kgDone := true
          kgSec := x.2.getD fun _ => 0
          fail := st.2.fail || (x.1.1.2.2 && x.2.isNone) }))

/-- A preprocessing batch with extraction (after KeyGen). -/
noncomputable def extPrep (σ : A.St) (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Bool) × EState d π F G Ctx M) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  let x ← prepExtract S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1 Q N
  pure ((x.1.1.σ, x.1.1.ok), ((((x.1.2.1, prepUpd h A st.1.1.1.2 (simSec r cb)
    (simPub S st.1.1.1.2.Yh r cb) x.1.1), st.1.1.2),
      ⟨st.1.2.badP || !x.1.1.fresh, st.1.2.steps + 1⟩),
    { st.2 with
      vrf := if x.1.1.ok then st.2.vrf ++ List.ofFn (fun j : Fin π => fun i =>
        (x.2.getD fun _ _ => (0, 0)) i j) else st.2.vrf
      fail := st.2.fail || (x.1.1.ok && x.2.isNone) }))

/-- The honest steps that the block form never issues on their own (they belong to blocks). -/
def Standalone : GQuery d π F G M → Prop
  | .kg1 | .kg2 _ | .prep1 | .prep2 _ | .prep3 _ => True
  | _ => False

instance (q : GQuery d π F G M) : Decidable (Standalone q) := by
  cases q <;> simp only [Standalone] <;> infer_instance

/-- A step that marks the extraction as failed. -/
def failExt {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α) :
    StateT (EState d π F G Ctx M) ProbComp α := fun st => do
  let z ← m.run st
  pure (z.1, (z.2.1, { z.2.2 with fail := true }))

/-- **The extraction game.** (A standalone honest step, which the block form never issues, marks
the extraction as failed.) -/
noncomputable def extImpl :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
    else extKG S h A Q N st
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrep S h A Q N σ st
    else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st
  | .inr (.inl q) => if Standalone q then failExt (liftExt (simPImpl S h hg A (.inr (.inl q))))
    else liftExt (simPImpl S h hg A (.inr (.inl q)))
  | t => liftExt (simPImpl S h hg A t)

/-! ## Projection -/

/-- A seeded run with a uniform seed, read on its output and cache, is a lazy run. -/
theorem seeded_lazy {D R α : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]
    (oa : OracleComp (PSpec D R) α) (n : ℕ) (c : (D →ₒ R).QueryCache) :
    (do
      let u ← unifList R n
      let z ← seedObs <$> (simulateQ seedRO oa).run (c, u, [])
      pure (z.1, z.2.1)) =ᵈ (simulateQ lazyP oa).run c := by
  have h1 := (seedRO_append_evalDist oa n c [] []).bind_left
    fun z => (pure (z.1, z.2.1) : ProbComp (α × (D →ₒ R).QueryCache))
  rw [← seedRO_nil_run oa c []]
  simp only [List.nil_append, bind_assoc] at h1
  convert h1 using 1
  simp [seedObs, map_eq_bind_pure_comp]

/-- **Projection of whole runs.** If every step of `impl₁`, read through `proj`, has the
distribution of the step of `impl₂` from the projected state, so do whole runs. -/
theorem simulateQ_proj_evalDistEq {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (proj : σ₁ → σ₂)
    (h : ∀ t s, (fun z => (z.1, proj z.2)) <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    {α : Type} (oa : OracleComp spec α) :
    ∀ s, (fun z => (z.1, proj z.2)) <$> (simulateQ impl₁ oa).run s =ᵈ
      (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.refl _
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have e1 : ((impl₁ t).run s >>= fun p =>
        (fun z => (z.1, proj z.2)) <$> (simulateQ impl₁ (k p.1)).run p.2) =ᵈ
        ((impl₁ t).run s >>= fun p => (simulateQ impl₂ (k p.1)).run (proj p.2)) :=
      EvalDistEq.bind_right _ fun p => ih p.1 p.2
    have e2 : ((impl₁ t).run s >>= fun p => (simulateQ impl₂ (k p.1)).run (proj p.2)) =
        (((fun z => (z.1, proj z.2)) <$> (impl₁ t).run s) >>= fun q =>
          (simulateQ impl₂ (k q.1)).run q.2) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    rw [e2] at e1
    exact e1.trans ((h t s).bind_left _)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
theorem liftExt_proj {α : Type} (m : StateT (PState d π F G Ctx M) ProbComp α)
    (st : EState d π F G Ctx M) :
    (fun z => (z.1, z.2.1)) <$> (liftExt m).run st = m.run st.1 := by
  simp [liftExt, StateT.run]

/-- Dropping a side computation whose result is discarded. -/
theorem drop_side {α β γ : Type} (m : ProbComp α) (side : α → ProbComp β) (f : α → γ) :
    (m >>= fun a => side a >>= fun _ => pure (f a)) =ᵈ (m >>= fun a => pure (f a)) := by
  let : MeasurableSpace γ := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  refine evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
  exact OracleComp.evalDist_bind_const _ _

theorem ext_kg_proj (st : EState d π F G Ctx M) (hr : st.1.1.1.2.ready = false) :
    (fun z => (z.1, z.2.1)) <$> extKG S h A Q N st =ᵈ
      (simPImpl S h hg A (.inr (.inr .kg))).run st.1 := by
  rw [show (simPImpl S h hg A (.inr (.inr .kg))).run st.1 = _ from liftAux_run _ st.1]
  change _ =ᵈ ((simulateQ (simImpl S h hg) A.kgSeg).run st.1.1 >>= _)
  rw [simImpl_kgSeg_run S h A hg _ hr]
  simp only [extKG, kgExtract, map_bind, bind_assoc, map_pure, pure_bind]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun zc => ?_
  have h1 := EvalDistEq.bind_right (unifList F Q) fun u =>
    drop_side (seedObs <$> (simulateQ seedRO (kgComp S h A (kgMsg S a k zc.1))).run (zc.2, u, []))
      (kgRewind S h A zc.2 (kgMsg S a k zc.1) Q N u)
      (fun z => ((z.1.1, kgSh S h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) z.1),
        ((((z.2.1, kgUpd h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) z.1), st.1.1.2),
          (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)))))
  refine h1.trans ?_
  have h2 := (seeded_lazy (kgComp S h A (kgMsg S a k zc.1)) Q zc.2).bind_left
    fun w => (pure ((w.1.1, kgSh S h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) w.1),
      ((((w.2, kgUpd h A (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) w.1), st.1.1.2),
        (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)))) : ProbComp _)
  simp only [bind_assoc, pure_bind] at h2
  exact h2

theorem ext_prep_proj (σ : A.St) (st : EState d π F G Ctx M) :
    (fun z => (z.1, z.2.1)) <$> extPrep S h A Q N σ st =ᵈ progBlock S h A σ st.1 := by
  simp only [extPrep, progBlock, prepExtract, map_bind, bind_assoc, map_pure, pure_bind]
  refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun cb =>
    EvalDistEq.bind_right _ fun Kh => EvalDistEq.bind_right _ fun μ => ?_
  have h1 := EvalDistEq.bind_right (unifList F Q) fun u =>
    drop_side (seedObs <$> (simulateQ seedRO (prepCompP S h A σ (simPub S st.1.1.1.2.Yh r cb)
        Kh μ)).run (st.1.1.1.1, u, []))
      (prepRewind S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1 Q N u)
      (fun z => ((z.1.σ, z.1.ok), (((z.2.1, prepUpd h A st.1.1.1.2 (simSec r cb)
        (simPub S st.1.1.1.2.Yh r cb) z.1), st.1.1.2),
          (⟨st.1.2.badP || !z.1.fresh, st.1.2.steps + 1⟩ : Aux))))
  refine h1.trans ?_
  have h2 := (seeded_lazy (prepCompP S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ) Q
    st.1.1.1.1).bind_left fun w => (pure ((w.1.σ, w.1.ok), (((w.2, prepUpd h A st.1.1.1.2
      (simSec r cb) (simPub S st.1.1.1.2.Yh r cb) w.1), st.1.1.2),
        (⟨st.1.2.badP || !w.1.fresh, st.1.2.steps + 1⟩ : Aux))) : ProbComp _)
  simp only [bind_assoc, pure_bind] at h2
  exact h2

/-- A KeyGen block step of the extraction game `extImpl`: before KeyGen has finished it is the
block with extraction `extKG`, afterwards the KeyGen step of `simPImpl`, lifted. -/
theorem extImpl_kg_run (st : EState d π F G Ctx M) :
    (extImpl S h hg A Q N (.inr (.inr .kg))).run st =
      if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
      else extKG S h A Q N st := rfl

/-- A batch step of the extraction game `extImpl`: after KeyGen it is the batch with extraction
`extPrep`, before KeyGen the batch step of `simPImpl`, lifted. -/
theorem extImpl_prep_run (σ : A.St) (st : EState d π F G Ctx M) :
    (extImpl S h hg A Q N (.inr (.inr (.prep σ)))).run st =
      if st.1.1.1.2.ready then extPrep S h A Q N σ st
      else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st := rfl

/-- **Each step of the extraction game projects to the programmed-proof game.** -/
theorem ext_step_proj (t : (SpecB d π F G Ctx M A.St).Domain) (st : EState d π F G Ctx M) :
    (fun z => (z.1, z.2.1)) <$> (extImpl S h hg A Q N t).run st =ᵈ
      (simPImpl S h hg A t).run st.1 := by
  rcases t with x | q | (_ | σ)
  · rw [show (extImpl S h hg A Q N (.inl x)).run st = (liftExt (simPImpl S h hg A (.inl x))).run st
      from rfl, liftExt_proj]
  · by_cases hq : Standalone q
    · rw [show (extImpl S h hg A Q N (.inr (.inl q))).run st =
        (failExt (liftExt (simPImpl S h hg A (.inr (.inl q))))).run st by
          simp [extImpl, hq]]
      have := liftExt_proj (simPImpl S h hg A (.inr (.inl q))) st
      rw [← this]
      simp [failExt, StateT.run, map_eq_bind_pure_comp]
    · rw [show (extImpl S h hg A Q N (.inr (.inl q))).run st =
        (liftExt (simPImpl S h hg A (.inr (.inl q)))).run st by simp [extImpl, hq], liftExt_proj]
  · rw [extImpl_kg_run]
    split_ifs with hr
    · rw [liftExt_proj]
    · exact ext_kg_proj S h hg A Q N st (by simpa using hr)
  · rw [extImpl_prep_run, simPImpl_prep_run]
    split_ifs with hr
    · exact ext_prep_proj S h A Q N σ st
    · rw [liftExt_proj, simPImpl_prep_run, ite_eq_right hr]

/-- The initial state of the extraction game. -/
def EState.init : EState d π F G Ctx M := (PState.init, ExtRec.init)

/-- **The extraction game projects to the programmed-proof game.** -/
theorem ext_run_proj {α : Type} (oa : OracleComp (SpecB d π F G Ctx M A.St) α)
    (st : EState d π F G Ctx M) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (extImpl S h hg A Q N) oa).run st =ᵈ
      (simulateQ (simPImpl S h hg A) oa).run st.1 :=
  simulateQ_proj_evalDistEq _ _ Prod.fst (ext_step_proj S h hg A Q N) oa st

end Frost.ROM.Interactive
