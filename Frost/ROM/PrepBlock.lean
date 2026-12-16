import Frost.ROM.SignHopsD
import Frost.ROM.Blocks
import Frost.ROM.KGExtract

/-!
  # A preprocessing batch as one random-oracle computation (R4)

  In the simulator's game (`simImpl`), a preprocessing batch is a block of five steps: the honest
  round 1, the forger's round 1, the honest round 2, the forger's round 2, and the honest
  verification. Once the honest participant's randomness is sampled, the rest of the block is a
  pure random-oracle computation (`prepCompR`). This module defines it, its variant in which the
  honest batch proof of knowledge is **simulated** by programming `H₃` (`prepCompP`), and shows
  that the simulator's block is the sampling followed by a lazy run of `prepCompR`
  (`simImpl_prepSeg_run`).

  The programmed variant (KG20's simulation of the honest preprocessing proof): `Kₕ` is uniform and
  not a hash; at round 2, once `cₕ = H₄(h, Φ)` is known, the responses `μ` are uniform and the
  commitments `R = μ • g - cₕ • (A, B)` are defined from them; the batch point
  `H₃(Kₕ₁, …, Kₕπ)` is then programmed to `Kₕ`. The programming fails (`fresh = false`) only if the
  point is already cached.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- The simulator's honest secrets of a batch from its samples `r = (z̄, e, a, b)` and `c̄`. -/
def simSec (r : Fin π → F × F × F × F) (cb : Fin π → F) : Fin π → NonceSecrets F :=
  fun j => ⟨0, (r j).2.1, (r j).2.2.1, (r j).2.2.2, (r j).1, cb j⟩

/-- The simulator's honest public tuples: `D = z̄ • g - c̄ • Yₕ`. -/
def simPub (Yh : G) (r : Fin π → F × F × F × F) (cb : Fin π → F) : Fin π → PubTuple G :=
  fun j => ⟨(r j).1 • S.g - cb j • Yh, (r j).2.1 • S.g, (r j).2.2.1 • S.g, (r j).2.2.2 • S.g⟩

/-- The honest verification of the corrupted batches (the queries of `prep3Prog`, in order). -/
def prepVerify (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (Φ : F)
    (Ks : Fin (d + 1) → F) : OracleComp (PSpec (HDom d π F G Ctx M) F) Bool :=
  (others h).allM fun l => do
    let c ← bro (π := π) (Ctx := Ctx) (M := M) (.four l Φ)
    let K ← bro (Ctx := Ctx) (M := M) (.three fun j => recompute S.g ((LJ l).1 j) ((LJ l).2 j) c)
    pure (decide (NonZero (LJ l).1 ∧ K = Ks l))

/-- What a batch block produces. -/
structure PrepRes (d π : ℕ) (F G St : Type) where
  /-- The forger's state after the block. -/
  σ : St
  /-- The corrupted batches were accepted. -/
  ok : Bool
  /-- The round-1 values `(K₁, …, Kₙ)` (honest entry included). -/
  Ks : Fin (d + 1) → F
  /-- `Φ = H₃(K₁, …, Kₙ)`. -/
  Φ : F
  /-- The honest challenge `cₕ = H₄(h, Φ)`. -/
  ch : F
  /-- The corrupted round-2 messages. -/
  LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)
  /-- The honest batch point was fresh when programmed (always `true` for the real block). -/
  fresh : Bool

/-- The honest round-1 hash input from explicit proof commitments. -/
def batchKR (hpub : Fin π → PubTuple G) (R : Fin π → G × G) : Fin π → KTuple G :=
  fun j => ⟨hpub j, (R j).1, (R j).2⟩

/-- **The real batch** after the honest sampling, as a random-oracle computation. -/
def prepCompR (σ : A.St) (hpub : Fin π → PubTuple G) (sec : Fin π → NonceSecrets F)
    (k : Fin π → F × F) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (PrepRes d π F G A.St) := do
  let Kh ← bro (π := π) (Ctx := Ctx) (M := M) (.three (batchK S hpub k))
  let (σ, Ks) ← bstage (A.prep1 σ Kh)
  let Ks' := Function.update Ks h Kh
  let Φ ← bro (π := π) (Ctx := Ctx) (M := M) (.phi Ks')
  let c ← bro (π := π) (Ctx := Ctx) (M := M) (.four h Φ)
  let (σ, LJ) ← bstage (A.prep2 σ
    (hpub, fun j => ((k j).1 + (sec j).a * c, (k j).2 + (sec j).b * c)))
  let ok ← prepVerify S h LJ Φ Ks'
  pure ⟨σ, ok, Ks', Φ, c, LJ, true⟩

/-- **The batch with the honest proof of knowledge simulated**: `Kₕ` and the responses `μ` are
inputs (uniform in the game), and the honest batch point is programmed at round 2. -/
def prepCompP (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μ : Fin π → F × F) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) (PrepRes d π F G A.St) := do
  let (σ, Ks) ← bstage (A.prep1 σ Kh)
  let Ks' := Function.update Ks h Kh
  let Φ ← bro (π := π) (Ctx := Ctx) (M := M) (.phi Ks')
  let c ← bro (π := π) (Ctx := Ctx) (M := M) (.four h Φ)
  let fr ← bprog (π := π) (Ctx := Ctx) (M := M) (.three (batchKR hpub fun j =>
    ((μ j).1 • S.g - c • (hpub j).A, (μ j).2 • S.g - c • (hpub j).B))) Kh
  let (σ, LJ) ← bstage (A.prep2 σ (hpub, μ))
  let ok ← prepVerify S h LJ Φ Ks'
  pure ⟨σ, ok, Ks', Φ, c, LJ, fr⟩

/-- The honest state after a batch. -/
def prepUpd (hs : HState d π F G M) (sec : Fin π → NonceSecrets F) (hpub : Fin π → PubTuple G)
    (res : PrepRes d π F G A.St) : HState d π F G M :=
  { hs with
    pend := none
    slots := if res.ok then hs.slots ++ List.ofFn (fun j : Fin π =>
      (⟨sec j, fun i => if i = h then hpub j else (res.LJ i).1 j⟩ : Slot d F G))
      else hs.slots }

/-! ## Lifting lemmas -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A forger stage inside a block computation, run with `lazyP`, is the stage run with the lazy
random oracle. -/
theorem simulateQ_lazyP_bstage {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    simulateQ lazyP (bstage oa) =
        simulateQ (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [bstage]
  | query_bind x k ih =>
    simp only [bstage, liftComp_bind, simulateQ_bind] at ih ⊢
    congr 1
    funext u; simpa [bstage] using ih u

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A random-oracle query of a block computation, run with `lazyP`, is a lazy random-oracle
query. -/
theorem simulateQ_lazyP_bro (x : HDom d π F G Ctx M) :
    simulateQ lazyP (bro (π := π) (Ctx := Ctx) (M := M) x) =
      (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x := by
  simp [bro, lazyP]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem simulateQ_lazyP_bprog (x : HDom d π F G Ctx M) (v : F) :
    simulateQ lazyP (bprog (π := π) (Ctx := Ctx) (M := M) x v) =
      (fun c => pure (progOk c (x, v), progC c (x, v)) :
        StateT (HSpec d π F G Ctx M).QueryCache ProbComp Bool) := by
  simp only [lazyP, bprog, simulateQ_query, OracleQuery.input_query, add_apply_inr,
      OracleQuery.cont_query, QueryImpl.add_apply_inr, id_map]
  funext c
  simp [progLazy]

/-! ## The simulator's batch block, factored -/

section Factor

variable (hg : IsGenerator F S.g)

/-- The random oracle acting on the cache component of an analysis state. -/
def roX : QueryImpl (HSpec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  fun x st => do
    let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1.1
    pure (z.1, ((z.2, st.1.2), st.2))

omit [Field F] [AddCommGroup G] [Module F G] in
theorem roX_apply_run (x : HDom d π F G Ctx M) (st : XState d π F G Ctx M) :
    (roX x).run st = (do
      let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1.1
      pure (z.1, ((z.2, st.1.2), st.2))) := rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem roX_run {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) (st : XState d π F G Ctx M) :
    (simulateQ roX oa).run st = (do
      let z ← (simulateQ (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) oa).run st.1.1
      pure (z.1, ((z.2, st.1.2), st.2))) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind x k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih, roX_apply_run,
      bind_assoc, pure_bind]

theorem simImpl_liftH {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    simulateQ (simImpl S h hg) (liftH oa) = simulateQ roX oa := by
  refine QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun x => ?_) oa
  funext st
  change (simImpl S h hg (.inl x)).run st = (roX x).run st
  rw [simImpl, hybridImpl_run_inl, progStep_ro, roX_apply_run]

/-- The simulator runs a forger stage `liftH oa` by answering its hash queries with the lazy
random oracle on the cache; the honest state and the ghost are unchanged. -/
theorem simImpl_liftH_run {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (st : XState d π F G Ctx M) :
    (simulateQ (simImpl S h hg) (liftH oa)).run st = (do
      let z ← (simulateQ (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) oa).run st.1.1
      pure (z.1, ((z.2, st.1.2), st.2))) := by
  rw [simImpl_liftH, roX_run]

/-- `simulateQ` commutes with `List.allM`. -/
theorem simulateQ_allM {ι' : Type} {spec : OracleSpec ι'} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {β : Type} (f : β → OracleComp spec Bool) :
    ∀ L : List β, simulateQ impl (L.allM f) = L.allM fun x => simulateQ impl (f x)
  | [] => by simp [List.allM]
  | x :: L => by
    simp only [List.allM, simulateQ_bind]
    congr 1; funext b
    cases b
    · simp
    · exact simulateQ_allM impl f L

/-- The honest verification as a stateful random-oracle computation. -/
def vfyS (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (Φ : F)
    (Ks : Fin (d + 1) → F) : StateT (HSpec d π F G Ctx M).QueryCache ProbComp Bool :=
  (others h).allM fun l => do
    let c ← (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) (.four l Φ)
    let K ← (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
      (.three fun j => recompute S.g ((LJ l).1 j) ((LJ l).2 j) c)
    pure (decide (NonZero (LJ l).1 ∧ K = Ks l))

theorem simulateQ_lazyP_prepVerify (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (Φ : F) (Ks : Fin (d + 1) → F) :
    simulateQ lazyP (prepVerify (Ctx := Ctx) (M := M) S h LJ Φ Ks) = vfyS S h LJ Φ Ks := by
  rw [prepVerify, simulateQ_allM, vfyS]
  congr 1

theorem simulateQ_romImpl_prep3 (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (Φ : F) (Ks : Fin (d + 1) → F) :
    simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) ((others h).allM fun l => do
      let c ← ro (π := π) (Ctx := Ctx) (M := M) (.four l Φ)
      let K ← ro (Ctx := Ctx) (M := M) (.three fun j => recompute S.g ((LJ l).1 j) ((LJ l).2 j) c)
      pure (decide (NonZero (LJ l).1 ∧ K = Ks l))) = vfyS S h LJ Φ Ks := by
  rw [simulateQ_allM, vfyS]
  congr 1

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A random-oracle query `ro x` of an honest program, run with `romImpl`, is a lazy
random-oracle query at `x`. -/
theorem simulateQ_romImpl_ro (x : HDom d π F G Ctx M) :
    simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (ro (π := π) (Ctx := Ctx) (M := M) x) =
      (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x := by
  simp [ro]

/-- On a game query `q` other than signing round 1, the simulator's run is `progStep` of its
program for `q`. -/
theorem simImpl_gq_run (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m)
    (st : XState d π F G Ctx M) :
    (simulateQ (simImpl S h hg) (gq (Ctx := Ctx) q)).run st =
      progStep (progWith S h (simPrep1Prog S) (simSign2Prog S h) q) st := by
  rw [show simulateQ (simImpl S h hg) (gq (Ctx := Ctx) q) = simImpl S h hg (.inr q) by simp [gq]]
  exact hybridImpl_run_inr _ _ q hq st

/-- **The simulator's batch block, factored**: from a state after KeyGen, the block is the honest
sampling followed by a lazy run of `prepCompR` and the honest update. -/
theorem simImpl_prepSeg_run (σ : A.St) (st : XState d π F G Ctx M) (hr : st.1.2.ready = true) :
    (simulateQ (simImpl S h hg) (A.prepSeg σ)).run st = (do
      let r ← $ᵗ (Fin π → F × F × F × F)
      let cb ← $ᵗ (Fin π → F)
      let k ← $ᵗ (Fin π → F × F)
      let z ← (simulateQ lazyP (prepCompR S h A σ (simPub S st.1.2.Yh r cb) (simSec r cb) k)).run
        st.1.1
      pure ((z.1.σ, z.1.ok), ((z.2, prepUpd h A st.1.2 (simSec r cb)
        (simPub S st.1.2.Yh r cb) z.1), st.2))) := by
  simp only [Forger.prepSeg, simulateQ_bind, StateT.run_bind]
  rw [simImpl_gq_run S h hg _ (by simp)]
  simp only [progStep, progWith, hr, ite_true, simPrep1Prog, simulateQ_bind, StateT.run_bind,
    run_samp, bind_assoc, bind_map_left, pure_bind]
  refine bind_congr fun r => bind_congr fun cb => bind_congr fun k => ?_
  simp only [prepCompR, simulateQ_bind, StateT.run_bind, simulateQ_lazyP_bro,
    simulateQ_lazyP_bstage, simulateQ_lazyP_prepVerify, simulateQ_pure, StateT.run_pure,
    pure_bind, bind_assoc, simImpl_liftH_run, simulateQ_romImpl_ro]
  refine bind_congr (m := ProbComp) fun z₁ => ?_
  refine bind_congr (m := ProbComp) fun z₂ => ?_
  rw [simImpl_gq_run S h hg _ (by simp)]
  simp only [progStep, progWith, realProg, ite_true, prep2Prog, simulateQ_bind,
    StateT.run_bind, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
    simulateQ_romImpl_ro]
  refine bind_congr (m := ProbComp) fun z₃ => ?_
  refine bind_congr (m := ProbComp) fun z₄ => ?_
  refine bind_congr (m := ProbComp) fun z₅ => ?_
  rw [simImpl_gq_run S h hg _ (by simp)]
  simp only [progStep, progWith, realProg, ite_true, prep3Prog, simulateQ_bind,
    StateT.run_bind, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
    simulateQ_romImpl_prep3]
  refine bind_congr (m := ProbComp) fun z₆ => ?_
  obtain ⟨⟨c, hs⟩, gh⟩ := st
  cases hs
  simp only at hr
  subst hr
  rfl

end Factor

end Frost.ROM.Interactive
