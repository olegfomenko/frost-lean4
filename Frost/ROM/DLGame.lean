import Frost.ROM.Extract0

/-!
  # The extracted-keys game with lazily logged block runs (R6 preparation)

  `extImplK0` is `extImplK` with every block's original run made against an empty seed (a lazy run
  that logs its fresh points) and the rewinding seeded by the logged answers. Every step has the
  same distribution (`extK_eq_extK0`), by `kgExtract_eq0` and `prepExtract_eq0`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-- The KeyGen block after the honest round 1, from the extraction's result. -/
def kgFinish (st : EState d π F G Ctx M) (hs₁ : HState d π F G M)
    (x : Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)) :
    (A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M :=
  ((x.1.1.1, kgSh S h A hs₁ x.1.1),
    ((((x.1.2.1, kgUpd h A hs₁ x.1.1), st.1.1.2), ⟨st.1.2.badP, st.1.2.steps + 1⟩),
      (if st.2.kgDone then st.2 else
        { st.2 with
          kgDone := true
          kgSec := x.2.getD fun _ => 0
          fail := st.2.fail || (x.1.1.2.2 && x.2.isNone) })))

/-- The batch block, from the extraction's result. -/
def prepFinish (st : EState d π F G Ctx M) (r : Fin π → F × F × F × F) (cb : Fin π → F)
    (x : PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) :
    (A.St × Bool) × EState d π F G Ctx M :=
  ((x.1.1.σ, x.1.1.ok), ((((x.1.2.1, prepUpd h A st.1.1.1.2 (simSec r cb)
    (simPub S st.1.1.1.2.Yh r cb) x.1.1), st.1.1.2),
      ⟨st.1.2.badP || !x.1.1.fresh, st.1.2.steps + 1⟩),
    { st.2 with
      vrf := (if x.1.1.ok then st.2.vrf ++ List.ofFn (fun j : Fin π => fun i =>
        (x.2.getD fun _ _ => (0, 0)) i j) else st.2.vrf)
      fail := st.2.fail || (x.1.1.ok && x.2.isNone) }))

omit [Inhabited F] in
/-- The KeyGen block with extraction, `extKG`, written with `kgFinish`: sample the honest
polynomial and proof nonce, query the honest proof challenge, run `kgExtract`, and finish from its
result. Holds by unfolding. -/
theorem extKG_eq (st : EState d π F G Ctx M) :
    extKG S h A Q N st = (do
      let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let k ← ($ᵗ F : ProbComp F)
      let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
        (.kg h S.ctx (a 0 • S.g) (k • S.g))).run st.1.1.1.1
      let x ← kgExtract S h A zc.2 (kgMsg S a k zc.1) Q N
      pure (kgFinish S h A st (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) x)) := rfl

omit [Inhabited F] in
/-- The batch block with extraction, `extPrep`, written with `prepFinish`: sample the honest
values, run `prepExtract`, and finish from its result. Holds by unfolding. -/
theorem extPrep_eq (σ : A.St) (st : EState d π F G Ctx M) :
    extPrep S h A Q N σ st = (do
      let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
      let cb ← ($ᵗ (Fin π → F) : ProbComp _)
      let Kh ← ($ᵗ F : ProbComp F)
      let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
      let x ← prepExtract S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1 Q N
      pure (prepFinish S h A st r cb x)) := rfl

/-- The KeyGen block with the empty-seed extraction. -/
noncomputable def extKG0 (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let k ← ($ᵗ F : ProbComp F)
  let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
    (.kg h S.ctx (a 0 • S.g) (k • S.g))).run st.1.1.1.1
  let x ← kgExtract0 S h A zc.2 (kgMsg S a k zc.1) Q N
  pure (kgFinish S h A st (kgHs st.1.1.1.2 a (kgMsg S a k zc.1)) x)

/-- The batch block with the empty-seed extraction. -/
noncomputable def extPrep0 (σ : A.St) (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Bool) × EState d π F G Ctx M) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  let x ← prepExtract0 S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1 Q N
  pure (prepFinish S h A st r cb x)

/-- **The extracted-keys game with empty-seed block runs.** -/
noncomputable def extImplK0 :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
    else extKG0 S h A Q N st
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrep0 S h A Q N σ st
    else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st
  | t => extImplK S h hg A Q N t

theorem extK_step_eq0 (t : (SpecB d π F G Ctx M A.St).Domain) (st : EState d π F G Ctx M) :
    (extImplK S h hg A Q N t).run st =ᵈ (extImplK0 S h hg A Q N t).run st := by
  rcases t with x | q | (_ | σ)
  · exact EvalDistEq.refl _
  · exact EvalDistEq.refl _
  · change (extImpl S h hg A Q N (.inr (.inr .kg))).run st =ᵈ
      (if st.1.1.1.2.ready then _ else extKG0 S h A Q N st)
    rw [extImpl_kg_run]
    split_ifs
    · exact EvalDistEq.refl _
    · rw [extKG_eq]
      refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
        EvalDistEq.bind_right _ fun zc => ?_
      exact (kgExtract_eq0 S h A _ _ Q N).bind_left _
  · change (extImpl S h hg A Q N (.inr (.inr (.prep σ)))).run st =ᵈ
      (if st.1.1.1.2.ready then extPrep0 S h A Q N σ st else _)
    rw [extImpl_prep_run]
    split_ifs
    · rw [extPrep_eq]
      refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun cb =>
        EvalDistEq.bind_right _ fun Kh => EvalDistEq.bind_right _ fun μ => ?_
      exact (prepExtract_eq0 S h A _ _ _ _ _ Q N).bind_left _
    · exact EvalDistEq.refl _

/-- **The empty-seed game is the extracted-keys game.** -/
theorem extK_eq_extK0 {α : Type} (oa : OracleComp (SpecB d π F G Ctx M A.St) α)
    (st : EState d π F G Ctx M) :
    (simulateQ (extImplK S h hg A Q N) oa).run st =ᵈ
      (simulateQ (extImplK0 S h hg A Q N) oa).run st := by
  have := simulateQ_proj_evalDistEq (extImplK S h hg A Q N) (extImplK0 S h hg A Q N) id
    (fun t s => by simpa using extK_step_eq0 S h hg A Q N t s) oa st
  simpa using this

end Frost.ROM.Interactive
