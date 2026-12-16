import Frost.ROM.DLGame
import Frost.DKG.SimKeyGen

/-!
  # The honest KeyGen participant simulated from `ω` (R6)

  `extKGW` plays the KeyGen block with the honest participant simulated from `ω = x • g` as in
  KG20 App. A.1 (Phase 1's `simView`): uniform shares for the corrupted participants, commitments
  by interpolation in the exponent, and the proof `(z • g - c • ω, z)` with `H(h, Φ, ω, R) := c`
  programmed. From the initial state (empty cache) it has the distribution of the real KeyGen
  block, up to forgetting the honest polynomial (`extKG0_init_eq_W`).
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

/-- The corrupted participants' points, as Phase 1's `Points`. -/
def ptsOf : Frost.DKG.Sim.Points d F :=
  ⟨fun i => S.pt (h.succAbove i), S.pt_injective.comp (Fin.succAbove_right_injective),
    fun _ => S.pt_ne_zero _⟩

/-- Forget the honest polynomial and the honest share. -/
def forgetH (hs : HState d π F G M) : HState d π F G M :=
  { hs with coeffs := fun _ => 0, share := 0 }

/-- Forget the honest polynomial in a game state. -/
def forgetE (st : EState d π F G Ctx M) : EState d π F G Ctx M :=
  ((((st.1.1.1.1, forgetH st.1.1.1.2), st.1.1.2), st.1.2), st.2)

/-- The KeyGen block (after the honest broadcast) from shares and the honest state. -/
def kgFinishW (st : EState d π F G Ctx M) (hs₁ : HState d π F G M) (sh : Fin (d + 1) → F)
    (x : Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)) :
    (A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M :=
  ((x.1.1.1, if x.1.1.2.2 then some sh else none),
    ((((x.1.2.1, kgUpd h A hs₁ x.1.1), st.1.1.2), ⟨st.1.2.badP, st.1.2.steps + 1⟩),
      (if st.2.kgDone then st.2 else
        { st.2 with
          kgDone := true
          kgSec := x.2.getD fun _ => 0
          fail := st.2.fail || (x.1.1.2.2 && x.2.isNone) })))

/-- The KeyGen block from a view of the honest participant `(C, shares, R, c, z)` of secret
`x`: program the proof point, run the forger's round 1 with extraction, finish. -/
noncomputable def kgFromView (st : EState d π F G Ctx M) (x : F)
    (v : Frost.DKG.Sim.View d F G) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let msg : Round1Msg (d + 1) F G := ⟨v.1, ⟨v.2.2.1, v.2.2.2.2⟩⟩
  let c₁ := st.1.1.1.1.cacheQuery (.kg h S.ctx (x • S.g) v.2.2.1) v.2.2.2.1
  let r ← kgExtract0 S h A c₁ msg Q N
  pure (kgFinishW h A st (forgetH (kgHs st.1.1.1.2 (fun _ => 0) msg))
    (Fin.insertNth h 0 v.2.1) r)

/-- **The simulated KeyGen block** (KG20 App. A.1): `x` uniform, then `SimKeyGen` on `x • g`. -/
noncomputable def extKGW (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let x ← ($ᵗ F : ProbComp F)
  let v ← Frost.DKG.Sim.simView S.g (ptsOf S h) (x • S.g)
  kgFromView S h A Q N st x v

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem shares_insertNth (a : Fin (d + 1) → F) :
    (fun j => if j = h then 0 else evalCoeffs a (S.pt j)) =
      Fin.insertNth h 0 (Frost.DKG.Sim.sharesOf (ptsOf S h) (a 0) (Fin.tail a)) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove h j with rfl | ⟨i, rfl⟩
  · simp
  · simp only [Fin.succAbove_ne, ite_false, Fin.insertNth_apply_succAbove,
      Frost.DKG.Sim.sharesOf, ptsOf, Fin.cons_self_tail]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem forgetH_kgUpd (hs : HState d π F G M) (r : KGRes A) :
    forgetH (kgUpd h A hs r) = kgUpd h A (forgetH hs) r := by
  unfold kgUpd forgetH; split_ifs <;> rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem forgetH_kgHs (hs : HState d π F G M) (a a' : Fin (d + 1) → F)
    (msg : Round1Msg (d + 1) F G) : forgetH (kgHs hs a msg) = forgetH (kgHs hs a' msg) := rfl

/-- **The KeyGen block simulated from `ω`, from an empty cache.** -/
theorem extKG0_eq_W [Finite F] (st : EState d π F G Ctx M) (hc : st.1.1.1.1 = ∅) :
    (fun z => (z.1, forgetE z.2)) <$> extKG0 S h A Q N st =ᵈ extKGW S h A Q N st := by
  -- the real block as a function of the real view
  have hfin : ∀ (a : Fin (d + 1) → F) (k c : F)
      (x : Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)),
      (fun z => (z.1, forgetE z.2)) (kgFinish S h A st (kgHs st.1.1.1.2 a (kgMsg S a k c)) x) =
        kgFinishW h A st (forgetH (kgHs st.1.1.1.2 (fun _ => 0) (kgMsg S a k c)))
          (Fin.insertNth h 0 (Frost.DKG.Sim.sharesOf (ptsOf S h) (a 0) (Fin.tail a))) x := by
    intro a k c x
    simp only [kgFinish, kgFinishW, forgetE, forgetH_kgUpd, kgSh, kgHs]
    rw [← shares_insertNth S h a]
    rfl
  have hRO : ∀ pt : HDom d π F G Ctx M,
      ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) pt).run st.1.1.1.1 =
        (($ᵗ F : ProbComp F) >>= fun c =>
          pure (c, (∅ : (HSpec d π F G Ctx M).QueryCache).cacheQuery pt c)) := by
    intro pt
    rw [hc, QueryImpl.withCaching_run_none _ (by simp)]
    simp [uniformSampleImpl_apply]
  let view : F → (Fin d → F) × F × F → Frost.DKG.Sim.View d F G := fun x p =>
    (commit S.g (Fin.cons x p.1), Frost.DKG.Sim.sharesOf (ptsOf S h) x p.1, p.2.1 • S.g, p.2.2,
      p.2.1 + x * p.2.2)
  -- the real block, as a continuation of the coefficients and the proof nonce
  have e1 : (fun z => (z.1, forgetE z.2)) <$> extKG0 S h A Q N st = (do
      let a ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let k ← ($ᵗ F : ProbComp F)
      let c ← ($ᵗ F : ProbComp F)
      kgFromView S h A Q N st (a 0) (view (a 0) (Fin.tail a, k, c))) := by
    simp only [extKG0, map_bind, hRO, bind_assoc, pure_bind, map_pure]
    refine bind_congr fun a => bind_congr fun k => bind_congr fun c => ?_
    simp only [kgFromView, hc, view, Fin.cons_self_tail]
    refine bind_congr fun x => ?_
    exact congrArg pure (hfin a k c x)
  rw [e1]
  have h1 := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (α := F) (β := Fin d → F) (f := fun x tail => (Fin.cons x tail : Fin (d + 1) → F))
    (Fin.consEquiv (fun _ : Fin (d + 1) => F)).bijective).symm
  refine EvalDistEq.trans (h1.bind_left _) ?_
  simp only [bind_assoc, pure_bind, Fin.cons_zero, Fin.tail_cons]
  unfold extKGW
  refine EvalDistEq.bind_right _ fun x => ?_
  have h2 := (Frost.DKG.Sim.realView_evalDistEq_simView S.g (ptsOf S h) x).bind_left
    (kgFromView S h A Q N st x)
  refine EvalDistEq.trans ?_ h2
  unfold Frost.DKG.Sim.realView
  rw [bind_map_left]
  have h3 := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (α := Fin d → F) (β := F × F) (f := Prod.mk) Function.bijective_id).bind_left
      fun p => kgFromView S h A Q N st x (view x p)
  simp only [bind_assoc, pure_bind] at h3
  refine EvalDistEq.trans ?_ h3
  refine EvalDistEq.bind_right _ fun tail => ?_
  have h4 := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (α := F) (β := F) (f := Prod.mk) Function.bijective_id).bind_left
      fun kc => kgFromView S h A Q N st x (view x (tail, kc))
  simp only [bind_assoc, pure_bind] at h4
  exact h4

/-! ## The rest of the game never reads the honest polynomial -/

/-- Forget the honest polynomial in an analysis state. -/
def forgetX (x : XState d π F G Ctx M) : XState d π F G Ctx M := ((x.1.1, forgetH x.1.2), x.2)

/-- A program that never reads the honest polynomial or share. -/
def NoPoly {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) :
    Prop :=
  ∀ hs, Prod.map id forgetH <$> p (forgetH hs) = Prod.map id forgetH <$> p hs

omit [AddCommGroup G] [Module F G] [Inhabited F] in
theorem progStep_map_forget {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (y : XState d π F G Ctx M) :
    (fun z => (z.1, forgetX z.2)) <$> progStep p y =
      (fun w => (w.1.1, ((w.2, w.1.2), y.2))) <$>
        (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (Prod.map id forgetH <$> p y.1.2)).run
          y.1.1 := by
  simp only [progStep, forgetX, simulateQ_map, StateT.run_map, map_bind, map_pure, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  rfl

omit [AddCommGroup G] [Module F G] [Inhabited F] in
theorem progStep_noPoly {α : Type}
    {p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)}
    (hp : NoPoly p) (x : XState d π F G Ctx M) :
    (fun z => (z.1, forgetX z.2)) <$> progStep p (forgetX x) =
      (fun z => (z.1, forgetX z.2)) <$> progStep p x := by
  rw [progStep_map_forget, progStep_map_forget, show (forgetX x).1.2 = forgetH x.1.2 from rfl, hp]
  rfl

omit [DecidableEq Ctx] [Inhabited F] in
theorem noPoly_realProg (q : GQuery d π F G M) (hq : ∀ bc, q ≠ .kg2 bc)
    (hq2 : ∀ sid ρ, q ≠ .sign2 sid ρ) :
    NoPoly (realProg (Ctx := Ctx) S h q) := by
  intro hs
  have hready : (forgetH hs).ready = hs.ready := rfl
  cases q with
  | kg2 bc => exact absurd rfl (hq bc)
  | kg3 sh' =>
    unfold realProg
    rw [hready]
    split_ifs
    · simp only [map_pure]; rfl
    · simp only [kg3Prog, map_pure, Prod.map_apply, id_eq]
      rw [apply_ite forgetH, apply_ite forgetH]
      congr 2
  | kg1 =>
    obtain ⟨co, bc, rd, sh, Y, Yh, pd, sl, nx, ss, sg⟩ := hs
    cases rd <;> simp [realProg, forgetH, kg1Prog, map_bind]
  | prep1 =>
    obtain ⟨co, bc, rd, sh, Y, Yh, pd, sl, nx, ss, sg⟩ := hs
    cases rd <;> simp [realProg, forgetH, prep1Prog, map_bind]
  | prep2 Ks =>
    obtain ⟨co, bc, rd, sh, Y, Yh, pd, sl, nx, ss, sg⟩ := hs
    cases rd <;> cases pd <;> simp [realProg, forgetH, prep2Prog, map_bind]
  | prep3 LJ =>
    obtain ⟨co, bc, rd, sh, Y, Yh, pd, sl, nx, ss, sg⟩ := hs
    cases rd <;> cases pd <;> simp [realProg, forgetH, prep3Prog]
  | sign1 m =>
    unfold realProg
    rw [hready]
    split_ifs
    · simp only [sign1Prog]
      rw [show (forgetH hs).slots = hs.slots from rfl, show (forgetH hs).next = hs.next from rfl]
      cases hs.slots[hs.next]? <;> simp <;> rfl
    · simp only [map_pure]; rfl
  | sign2 sid ρ => exact absurd rfl (hq2 sid ρ)
  | final m R z =>
    simp only [realProg, finalProg]
    rw [hready, show (forgetH hs).signed = hs.signed from rfl, show (forgetH hs).Y = hs.Y from rfl]
    by_cases hc : hs.ready = true ∧ m ∉ hs.signed
    · rw [ite_eq_left hc, ite_eq_left hc]; simp only [map_bind, map_pure]; rfl
    · rw [ite_eq_right hc, ite_eq_right hc, map_pure, map_pure]; rfl

omit [DecidableEq F] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem noPoly_simSign2 (sid : ℕ) (ρ : Fin (d + 1) → F) :
    NoPoly (Ctx := Ctx) (simSign2Prog (π := π) (M := M) S h sid ρ) := by
  intro hs
  have hss : sessionSlot (forgetH hs) sid = sessionSlot hs sid := rfl
  unfold simSign2Prog
  rw [hss]
  cases sessionSlot hs sid with
  | none => simp only [map_pure]; rfl
  | some x =>
    obtain ⟨ss, sl⟩ := x
    simp only
    split_ifs
    · simp only [map_bind, map_pure]; rfl
    · simp only [map_pure]; rfl
    · simp only [map_pure]; rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Inhabited F] in
theorem noPoly_simPrep1 : NoPoly (Ctx := Ctx) (simPrep1Prog (π := π) (M := M) S) := by
  intro hs
  simp only [simPrep1Prog, map_bind, map_pure]
  rfl

omit [DecidableEq Ctx] [Inhabited F] in
theorem noPoly_progWith (q : GQuery d π F G M) (hq : ∀ bc, q ≠ .kg2 bc) :
    NoPoly (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q) := by
  classical
  intro hs
  have hready : (forgetH hs).ready = hs.ready := rfl
  cases q with
  | prep1 =>
    simp only [progWith]; rw [hready]
    split_ifs
    · exact noPoly_simPrep1 S hs
    · simp only [map_pure]; rfl
  | sign2 sid ρ =>
    simp only [progWith]; rw [hready]
    split_ifs
    · exact noPoly_simSign2 S h sid ρ hs
    · simp only [map_pure]; rfl
  | kg2 bc => exact absurd rfl (hq bc)
  | kg1 => exact noPoly_realProg S h .kg1 (by simp) (by simp) hs
  | kg3 sh => exact noPoly_realProg S h (.kg3 sh) (by simp) (by simp) hs
  | prep2 Ks => exact noPoly_realProg S h (.prep2 Ks) (by simp) (by simp) hs
  | prep3 LJ => exact noPoly_realProg S h (.prep3 LJ) (by simp) (by simp) hs
  | sign1 m => exact noPoly_realProg S h (.sign1 m) (by simp) (by simp) hs
  | final m R z => exact noPoly_realProg S h (.final m R z) (by simp) (by simp) hs

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem noPoly_ro (x : HDom d π F G Ctx M) :
    NoPoly
        (fun hs : HState d π F G M =>
      (fun v => (v, hs)) <$> ro (π := π) (Ctx := Ctx) (M := M) x) := by
  intro hs; simp only [Functor.map_map]; rfl

omit [Inhabited F] in
/-- **Simulator steps never read the honest polynomial** (except KeyGen's share release). -/
theorem simImpl_forget (t : (Spec d π F G Ctx M).Domain) (ht : ∀ bc, t ≠ .inr (.kg2 bc))
    (x : XState d π F G Ctx M) :
    (fun z => (z.1, forgetX z.2)) <$> (simImpl S h hg t).run (forgetX x) =
      (fun z => (z.1, forgetX z.2)) <$> (simImpl S h hg t).run x := by
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl, hybridImpl_run_inl]
    exact progStep_noPoly (noPoly_ro y) x
  · by_cases h1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := h1
      rw [simImpl, hybridImpl_run_sign1, progSign1, sign1With_run, sign1With_run]
      have e1 : (forgetX x).1.2.ready = x.1.2.ready := rfl
      have e2 : (forgetX x).1.2.slots = x.1.2.slots := rfl
      have e3 : (forgetX x).1.2.next = x.1.2.next := rfl
      have e4 : (forgetX x).1.2.Y = x.1.2.Y := rfl
      simp only [e1, e2, e3, e4]
      split_ifs
      · cases x.1.2.slots[x.1.2.next]? with
        | none => simp only [map_pure]; rfl
        | some sl =>
          simp only [map_bind]
          refine bind_congr fun a => ?_
          simp only [forgetX]
          split_ifs with h1 h2 h2
          · simp only [pure_bind, map_pure, forgetH]; congr
          · exact absurd h1 h2
          · exact absurd h2 h1
          · simp only [pure_bind, map_pure, forgetH]; congr
      · simp only [map_pure]; rfl
    · push Not at h1
      rw [simImpl, hybridImpl_run_inr _ _ q h1, hybridImpl_run_inr _ _ q h1]
      exact progStep_noPoly (noPoly_progWith S h q fun bc e => ht bc (by rw [e])) x

/-- Runs whose queries all avoid a projection-breaking set project the same way from a state and
from its projection. -/
theorem simulateQ_proj_eq_of_good {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (proj : σ → σ) (hidem : ∀ s, proj (proj s) = proj s)
    (good : ι → Prop) [DecidablePred good]
    (h : ∀ t, good t → ∀ s, (fun z => (z.1, proj z.2)) <$> (impl t).run (proj s) =
      (fun z => (z.1, proj z.2)) <$> (impl t).run s)
    (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP (fun t => ¬good t) 0) :
    ∀ s, (fun z => (z.1, proj z.2)) <$> (simulateQ impl oa).run (proj s) =
      (fun z => (z.1, proj z.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; simp [hidem]
  | query_bind t k ih =>
    intro s
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : good t := by
      rcases hoa.1 with h' | h'
      · simpa using h'
      · omega
    have hk : ∀ u, (k u).IsQueryBoundP (fun t => ¬good t) 0 := fun u => by
      have := hoa.2 u; simpa [ht] using this
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have key : ∀ s', ((impl t).run s' >>= fun p =>
        (fun z => (z.1, proj z.2)) <$> (simulateQ impl (k p.1)).run p.2) =
        (((fun z => (z.1, proj z.2)) <$> (impl t).run s') >>= fun q =>
          (fun z => (z.1, proj z.2)) <$> (simulateQ impl (k q.1)).run q.2) := by
      intro s'
      simp only [bind_map_left]
      refine bind_congr fun p => ?_
      exact (ih p.1 (hk p.1) p.2).symm
    rw [key, key, h t ht s]

/-- The queries after which the honest polynomial may matter: the KeyGen block, and a standalone
release of the honest shares. -/
def PolyQ : (SpecB d π F G Ctx M A.St).Domain → Prop
  | .inr (.inr .kg) => True
  | .inr (.inl (.kg2 _)) => True
  | _ => False

instance : DecidablePred (PolyQ (A := A)) := fun t => by
  rcases t with _ | q | b
  · exact isFalse id
  · cases q <;> simp only [PolyQ] <;> infer_instance
  · cases b <;> simp only [PolyQ] <;> infer_instance

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem forgetE_idem (st : EState d π F G Ctx M) : forgetE (forgetE st) = forgetE st := rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem liftExt_liftAux_forget {α : Type}
    (m : StateT (XState d π F G Ctx M) ProbComp α)
    (hm : ∀ x, (fun z => (z.1, forgetX z.2)) <$> m.run (forgetX x) =
      (fun z => (z.1, forgetX z.2)) <$> m.run x) (st : EState d π F G Ctx M) :
    (fun z => (z.1, forgetE z.2)) <$> (liftExt (liftAux m)).run (forgetE st) =
      (fun z => (z.1, forgetE z.2)) <$> (liftExt (liftAux m)).run st := by
  have := congrArg (fun c => c >>= fun w => (pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ :
    Aux)), st.2)) : ProbComp _)) (hm st.1.1)
  simp only [bind_map_left] at this
  simp only [liftExt, liftAux, StateT.run, bind_assoc, pure_bind, map_bind, map_pure, forgetE]
  convert this using 2 <;> rfl

omit [Inhabited F] in
theorem sign1K_forget (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M) :
    (fun z => (z.1, forgetX z.2)) <$> (sign1K S h ks m).run (forgetX x) =
      (fun z => (z.1, forgetX z.2)) <$> (sign1K S h ks m).run x := by
  have e1 : (forgetX x).1.2.ready = x.1.2.ready := rfl
  have e2 : (forgetX x).1.2.slots = x.1.2.slots := rfl
  have e3 : (forgetX x).1.2.next = x.1.2.next := rfl
  have e4 : (forgetX x).1.2.Y = x.1.2.Y := rfl
  unfold sign1K
  simp only [StateT.run, e1, e2, e3, e4]
  split_ifs
  · cases x.1.2.slots[x.1.2.next]? with
    | none => simp only [map_pure]; rfl
    | some sl =>
      simp only [map_bind]
      refine bind_congr fun a => ?_
      simp only [forgetX]
      split_ifs with h1 h2 h2
      · simp only [pure_bind, map_pure, forgetH]; congr
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp only [pure_bind, map_pure, forgetH]; congr
  · simp only [map_pure]; rfl

/-- The standalone release of the honest shares. -/
def IsKg2 : (Spec d π F G Ctx M).Domain → Prop
  | .inr (.kg2 _) => True
  | _ => False

instance : DecidablePred (IsKg2 (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by
    rcases t with _ | q
    · exact isFalse id
    · cases q <;> simp only [IsKg2] <;> infer_instance

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem not_isKg2 {t : (Spec d π F G Ctx M).Domain} (ht : ¬IsKg2 t) : ∀ bc, t ≠ .inr (.kg2 bc) := by
  intro bc e; subst e; exact ht trivial

omit [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem isQueryBoundP_prepSeg_kg2 (σ : A.St) :
    (A.prepSeg σ).IsQueryBoundP (fun t => ¬¬IsKg2 t) 0 := by
  classical
  unfold Forger.prepSeg
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsKg2])) fun _ _ =>
    (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [IsKg2])) fun _ _ =>
      (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsKg2])) fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [IsKg2]))
          fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
            (isQueryBoundP_gq _ _ (by simp [IsKg2])) fun _ _ =>
              isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
                (by omega)).mono (by omega)).mono (by omega)

/-- A batch step of the empty-seed game `extImplK0`: after KeyGen it is the batch block
`extPrep0`, before KeyGen it is the batch step of `simPImpl`, lifted. -/
theorem extImplK0_prep_run (σ : A.St) (st : EState d π F G Ctx M) :
    (extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st =
      if st.1.1.1.2.ready then extPrep0 S h A Q N σ st
      else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st := rfl

omit [Inhabited F] in
/-- Before KeyGen has finished (`ready = false`), the batch step of `simPImpl` is the signing
simulator `simImpl` run on the forger's batch segment `A.prepSeg σ`, counted as one step. -/
theorem liftExt_simP_prep_notReady (σ : A.St) (st : EState d π F G Ctx M)
    (hr : ¬st.1.1.1.2.ready = true) :
    (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st =
      (liftExt (liftAux (simulateQ (simImpl S h hg) (A.prepSeg σ)))).run st := by
  simp only [liftExt, StateT.run]
  rw [show simPImpl S h hg A (.inr (.inr (.prep σ))) st.1 =
    (simPImpl S h hg A (.inr (.inr (.prep σ)))).run st.1 from rfl, simPImpl_prep_run,
        ite_eq_right hr]
  rfl

/-- On an honest step `q` other than signing round 1, the empty-seed game `extImplK0` runs the
signing simulator `simImpl`, counted as one step; if `q` is `Standalone` it also marks the
extraction as failed. -/
theorem extImplK0_inr_inl (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) :
    extImplK0 S h hg A Q N (.inr (.inl q)) =
      if Standalone q then failExt (liftExt (liftAux (simImpl S h hg (.inr q))))
      else liftExt (liftAux (simImpl S h hg (.inr q))) := by
  cases q <;> first | exact absurd rfl (hq _) | rfl

/-- **Steps of the empty-seed game never read the honest polynomial**, except the
polynomial-sensitive ones. -/
theorem extK0_forget (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬PolyQ (A := A) t)
    (st : EState d π F G Ctx M) :
    (fun z => (z.1, forgetE z.2)) <$> (extImplK0 S h hg A Q N t).run (forgetE st) =
      (fun z => (z.1, forgetE z.2)) <$> (extImplK0 S h hg A Q N t).run st := by
  rcases t with x | q | (_ | σ)
  · exact liftExt_liftAux_forget (simImpl S h hg (.inl x))
      (simImpl_forget S h hg (.inl x) (by simp)) st
  · by_cases h1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := h1
      change (fun z => (z.1, forgetE z.2)) <$> (do
          let w ← (sign1K S h (nextKeys (forgetE st)) m).run (forgetE st).1.1
          pure (w.1, ((w.2, (⟨(forgetE st).1.2.badP, (forgetE st).1.2.steps + 1⟩ : Aux)),
            (forgetE st).2))) =
        (fun z => (z.1, forgetE z.2)) <$> (do
          let w ← (sign1K S h (nextKeys st) m).run st.1.1
          pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2)))
      have hk : nextKeys (forgetE st) = nextKeys st := rfl
      have :=
          congrArg (fun c => c >>= fun w => (pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ :
        Aux)), st.2)) : ProbComp _)) (sign1K_forget S h (nextKeys st) m st.1.1)
      simp only [bind_map_left] at this
      rw [hk]
      simp only [map_bind, map_pure, forgetE]
      convert this using 2 <;> rfl
    · push Not at h1
      have hq2 : ∀ bc, q ≠ .kg2 bc := fun bc e => ht (by subst e; trivial)
      have hsim := simImpl_forget S h hg (.inr q) (fun bc e => hq2 bc (by cases e; rfl))
      by_cases hs : Standalone q
      · rw [extImplK0_inr_inl S h hg A Q N q h1, ite_eq_left hs]
        have hf : ∀ st', (fun z => (z.1, forgetE z.2)) <$>
            (failExt (liftExt (liftAux (simImpl S h hg (.inr q))))).run st' =
            (fun z : GQuery.Range q × EState d π F G Ctx M =>
              (z.1, (z.2.1, { z.2.2 with fail := true }))) <$>
              ((fun z : GQuery.Range q × EState d π F G Ctx M => (z.1, forgetE z.2)) <$>
                (liftExt (liftAux (simImpl S h hg (.inr q)))).run st') := by
          intro st'
          simp only [failExt, StateT.run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            Function.comp]
          rfl
        erw [hf, hf, liftExt_liftAux_forget (simImpl S h hg (.inr q)) hsim st]
        rfl
      · rw [extImplK0_inr_inl S h hg A Q N q h1, ite_eq_right hs]
        exact liftExt_liftAux_forget (simImpl S h hg (.inr q)) hsim st
  · exact absurd trivial ht
  · rw [extImplK0_prep_run, extImplK0_prep_run,
      show (forgetE st).1.1.1.2.ready = st.1.1.1.2.ready from rfl]
    split_ifs
    · simp only [extPrep0, map_bind]; rfl
    · rw [liftExt_simP_prep_notReady S h hg A σ _ (by assumption),
        liftExt_simP_prep_notReady S h hg A σ _ (by assumption)]
      refine liftExt_liftAux_forget (simulateQ (simImpl S h hg) (A.prepSeg σ)) (fun x => ?_) st
      exact simulateQ_proj_eq_of_good (simImpl S h hg) forgetX (fun _ => rfl)
        (fun t => ¬IsKg2 t) (fun t ht x => simImpl_forget S h hg t (not_isKg2 ht) x)
        (A.prepSeg σ) (isQueryBoundP_prepSeg_kg2 A σ) x

/-- **The game with the honest KeyGen participant simulated from `ω`.** -/
noncomputable def extImplW :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
    else extKGW S h A Q N st
  | t => extImplK0 S h hg A Q N t

/-- Two handlers that agree on every query satisfying `good` simulate alike any computation that
makes only `good` queries. -/
theorem simulateQ_congr_good {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (good : ι → Prop) [DecidablePred good]
    (h : ∀ t, good t → impl₁ t = impl₂ t) (oa : OracleComp spec α)
    (hoa : oa.IsQueryBoundP (fun t => ¬good t) 0) : simulateQ impl₁ oa = simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : good t := by
      rcases hoa.1 with h' | h'
      · simpa using h'
      · omega
    simp only [simulateQ_bind, simulateQ_spec_query, h t ht]
    congr 1; funext u
    exact ih u (by have := hoa.2 u; simpa [ht] using this)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- A forger stage lifted into the block form makes only hash queries, so it makes no query
satisfying a predicate `p` that no hash query satisfies. -/
theorem isQueryBoundP_liftHB {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (p : (SpecB d π F G Ctx M A.St).Domain → Prop) [DecidablePred p] (hp : ∀ x, ¬p (.inl x)) :
    (liftHB A oa).IsQueryBoundP p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftHB]
  | query_bind x k ih =>
    simp only [liftHB, liftComp_bind] at ih ⊢
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun u _ => ih u).mono (by omega)
    rw [liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]
    simp [hp]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in open scoped Classical in
theorem isQueryBoundP_loopB_polyQ :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F), (A.loopB k σ r).IsQueryBoundP (PolyQ (A := A)) 0
  | 0, σ, r => by simp [Forger.loopB]
  | k + 1, σ, r => by
    simp only [Forger.loopB]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => ?_).mono (by omega)
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [bq, PolyQ]) fun _ _ =>
        isQueryBoundP_loopB_polyQ k _ _).mono (by omega)
    | sign1 m =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun _ _ =>
        isQueryBoundP_loopB_polyQ k _ _).mono (by omega)
    | sign2 sid ρ =>
      refine (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun _ _ =>
        isQueryBoundP_loopB_polyQ k _ _).mono (by omega)
    | forge m R z => simp [gqB, PolyQ]

/-- The rest of the block-form run after the KeyGen block. -/
def Forger.restB (p : A.St × Option (Fin (d + 1) → F)) :
    OracleComp (SpecB d π F G Ctx M A.St) Bool :=
  match p.2 with
  | none => pure false
  | some sh => do
    let (σ, cs) ← liftHB A (A.kg2 p.1 sh)
    let ok ← gqB (Ctx := Ctx) A (GQuery.kg3 (π := π) (G := G) (M := M) cs)
    if (show Bool from ok) then A.loopB A.q σ .start else pure false

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- The block-form run `toCompB` is the KeyGen block followed by `restB`. -/
theorem toCompB_eq : A.toCompB = bq A .kg >>= A.restB := by
  simp only [Forger.toCompB]
  congr 1

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- After the KeyGen block, the block-form run makes no polynomial-sensitive query (`PolyQ`): no
KeyGen block and no standalone release of the honest shares. -/
theorem isQueryBoundP_restB_polyQ (p : A.St × Option (Fin (d + 1) → F)) :
    (A.restB p).IsQueryBoundP (PolyQ (A := A)) 0 := by
  classical
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => simp [Forger.restB]
  | some sh =>
    simp only [Forger.restB]
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftHB A _ _ fun x => id)
      fun p _ => (isQueryBoundP_bind (n := 0) (m := 0) (by simp [gqB, PolyQ]) fun ok _ => ?_).mono
        (by omega)).mono (by omega)
    split_ifs
    · exact isQueryBoundP_loopB_polyQ A _ _ _
    · simp

/-- **The honest KeyGen participant can be simulated from `ω`.** Forgetting the honest
polynomial, the empty-seed game and the `ω` game have the same distribution of runs. -/
theorem extK0_eq_W [Finite F] :
    (fun z => (z.1, forgetE z.2)) <$>
        (simulateQ (extImplK0 S h hg A Q N) A.toCompB).run EState.init =ᵈ
      (fun z => (z.1, forgetE z.2)) <$> (simulateQ (extImplW S h hg A Q N) A.toCompB).run
        EState.init := by
  rw [toCompB_eq]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  have hk0 : (simulateQ (extImplK0 S h hg A Q N) (bq A .kg)).run EState.init =
      extKG0 S h A Q N EState.init := by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  have hkW : (simulateQ (extImplW S h hg A Q N) (bq A .kg)).run EState.init =
      extKGW S h A Q N EState.init := by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  rw [hk0, hkW]
  have hW : ∀ p, simulateQ (extImplW S h hg A Q N) (A.restB p) =
      simulateQ (extImplK0 S h hg A Q N) (A.restB p) := fun p =>
    simulateQ_congr_good _ _ (fun t => ¬PolyQ (A := A) t) (fun t ht => by
      rcases t with _ | _ | (_ | _)
      · rfl
      · rfl
      · exact absurd trivial ht
      · rfl) _ (by simpa using isQueryBoundP_restB_polyQ A p)
  simp only [hW]
  have hproj : ∀ p : (A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M,
      (fun z => (z.1, forgetE z.2)) <$> (simulateQ (extImplK0 S h hg A Q N) (A.restB p.1)).run p.2 =
      (fun z => (z.1, forgetE z.2)) <$> (simulateQ (extImplK0 S h hg A Q N) (A.restB p.1)).run
        (forgetE p.2) :=
    fun p => (simulateQ_proj_eq_of_good (extImplK0 S h hg A Q N) forgetE (forgetE_idem)
      (fun t => ¬PolyQ (A := A) t) (fun t ht s => extK0_forget S h hg A Q N t ht s) (A.restB p.1)
      (by simpa using isQueryBoundP_restB_polyQ A p.1) p.2).symm
  simp only [hproj]
  have e : (extKG0 S h A Q N EState.init >>= fun p =>
      (fun z => (z.1, forgetE z.2)) <$> (simulateQ (extImplK0 S h hg A Q N) (A.restB p.1)).run
        (forgetE p.2)) =
      ((fun z => (z.1, forgetE z.2)) <$> extKG0 S h A Q N EState.init) >>= fun q =>
        (fun z => (z.1, forgetE z.2)) <$> (simulateQ (extImplK0 S h hg A Q N) (A.restB q.1)).run
          q.2 := by
    rw [bind_map_left]
  rw [e]
  refine ((extKG0_eq_W S h A Q N EState.init rfl).bind_left _).trans ?_
  refine EvalDistEq.bind_right _ fun q => ?_
  rw [hproj q]

end Frost.ROM.Interactive
