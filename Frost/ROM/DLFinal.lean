import Frost.ROM.DLForge
import Frost.ROM.SchnorrAdapter

/-!
  # The DL reduction, end to end (R6)

  * `InvF`: in the `pk`-game, after an accepted KeyGen block and without extraction failure, the
    honest broadcast has constant term `pk` and every corrupted constant term is `kgSecₗ • g`;
    once ready, `Y` is the sum of the constant terms. It holds whenever the forger reaches its
    forgery request (`runF_invF`).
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

/-- The KeyGen relation for the honest key `pk`. -/
def InvF (pk : G) (st : EState d π F G Ctx M) : Prop :=
  KInv st.1.1.1.2 ∧ (st.2.fail = false → (st.1.1.1.2.bcast h).commitment 0 = pk ∧
    ∀ l, l ≠ h → (st.1.1.1.2.bcast l).commitment 0 = st.2.kgSec l • S.g)

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem progStep_supp {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) :
    ∀ z ∈ support (progStep p st), ∃ w ∈ support (p st.1.2), z.2.1.2 = w.2 ∧ z.2.2 = st.2 := by
  intro z hz
  simp only [progStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w.1, mem_support_of_mem_support_simulateQ_run _ _ _ hw, rfl, rfl⟩

omit [Inhabited F] in
theorem sign1P_frame (pt : G → M → Slot d F G → F → HDom d π F G Ctx M) (m : M)
    (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((sign1P S h pt m).run x), z.2.1.2.bcast = x.1.2.bcast ∧
      z.2.1.2.ready = x.1.2.ready ∧ z.2.1.2.Y = x.1.2.Y := by
  change ∀ z ∈ support (sign1P S h pt m x), _
  unfold sign1P
  split_ifs
  · split
    · exact allSupp_pure ⟨rfl, rfl, rfl⟩
    · apply allSupp_bind; intro w
      exact allSupp_pure ⟨rfl, rfl, rfl⟩
  · exact allSupp_pure ⟨rfl, rfl, rfl⟩

/-- The KeyGen steps that may rewrite the broadcasts, as simulator queries. -/
def KG12Q : (Spec d π F G Ctx M).Domain → Prop
  | .inr q => KG12 q
  | .inl _ => False

instance : DecidablePred (KG12Q (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by
    rcases t with _ | q
    · exact isFalse id
    · cases q <;> simp only [KG12Q, KG12] <;> infer_instance

omit [Inhabited F] in
theorem simImpl_frame (t : (Spec d π F G Ctx M).Domain) (ht : ¬KG12Q t) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((simImpl S h hg t).run x),
      (KInv x.1.2 → KInv z.2.1.2) ∧ z.2.1.2.bcast = x.1.2.bcast := by
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl]
    intro z hz
    obtain ⟨w, hw, e1, -⟩ := progStep_supp _ x z hz
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, -, rfl⟩ := hw
    rw [e1]; exact ⟨id, rfl⟩
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change ∀ z ∈ support ((progSign1 S h hg m).run x), _
      rw [progSign1_eq_sign1P]
      intro z hz
      obtain ⟨e1, e2, e3⟩ := sign1P_frame S h _ m x z hz
      refine ⟨fun hk hr => ?_, e1⟩
      rw [e3, e1]; exact hk (e2 ▸ hr)
    · push Not at hq
      rw [simImpl, hybridImpl_run_inr _ _ q hq]
      intro z hz
      obtain ⟨w, hw, e1, -⟩ := progStep_supp _ x z hz
      obtain ⟨-, hk, hb⟩ := progWith_frame S h q x.1.2 w hw
      rw [e1]; exact ⟨hk, hb ht⟩

omit [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem isQueryBoundP_prepSeg_kg12 (σ : A.St) :
    (A.prepSeg σ).IsQueryBoundP (fun t => ¬¬KG12Q t) 0 := by
  classical
  unfold Forger.prepSeg
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KG12Q, KG12]))
    fun _ _ =>
    (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [KG12Q])) fun _ _ =>
      (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KG12Q, KG12]))
        fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftH _ _ (by simp [KG12Q]))
          fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
            (isQueryBoundP_gq _ _ (by simp [KG12Q, KG12])) fun _ _ =>
              isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
                (by omega)).mono (by omega)).mono (by omega)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem invF_of_frame {pk : G} {st z : EState d π F G Ctx M} (hI : InvF S h pk st)
    (hk : KInv st.1.1.1.2 → KInv z.1.1.1.2)
    (hb : z.2.fail = false → z.1.1.1.2.bcast = st.1.1.1.2.bcast ∧ z.2.kgSec = st.2.kgSec ∧
      st.2.fail = false) : InvF S h pk z := by
  refine ⟨hk hI.1, fun hf => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hb hf
  rw [e1, e2]
  exact hI.2 e3

/-- **The `pk`-game keeps the KeyGen relation** at every step after the KeyGen block. -/
theorem WP_step_invF (pk : G) (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬PolyQ (A := A) t)
    (st : EState d π F G Ctx M) (hI : InvF S h pk st) :
    ∀ z ∈ support ((extImplWP S h hg A Q N pk t).run st), InvF S h pk z.2 := by
  rcases t with x | q | (_ | σ)
  · intro z hz
    change z ∈ support (do
      let v ← (do
        let w ← (simImpl S h hg (.inl x)).run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v.1, (v.2, st.2))) at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := simImpl_frame S h hg (.inl x) (by simp [KG12Q]) st.1.1 w hw
    exact invF_of_frame S h hI h1 fun hf => ⟨h2, rfl, hf⟩
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      intro z hz
      change z ∈ support (do
        let w ← (sign1K S h (nextKeys st) m).run st.1.1
        pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) at hz
      rw [sign1K_eq_sign1P] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨e1, e2, e3⟩ := sign1P_frame S h _ m st.1.1 w hw
      refine invF_of_frame S h hI (fun hk hr => ?_) fun hf => ⟨e1, rfl, hf⟩
      change w.2.1.2.Y = _
      rw [e3, e1]; exact hk (e2 ▸ hr)
    · push Not at hq
      have eA : extImplWP S h hg A Q N pk (.inr (.inl q)) =
          extImplK0 S h hg A Q N (.inr (.inl q)) :=
        rfl
      rw [eA, extImplK0_inr_inl S h hg A Q N q hq]
      have hstep : ∀ w ∈ support ((simImpl S h hg (.inr q)).run st.1.1),
          (KInv st.1.1.1.2 → KInv w.2.1.2) ∧ (¬KG12 q → w.2.1.2.bcast = st.1.1.1.2.bcast) := by
        intro w hw
        rw [simImpl, hybridImpl_run_inr _ _ q hq] at hw
        obtain ⟨u, hu, e1, -⟩ := progStep_supp _ st.1.1 w hw
        obtain ⟨-, hk, hb⟩ := progWith_frame S h q st.1.1.1.2 u hu
        rw [e1]; exact ⟨hk, hb⟩
      split_ifs with hs
      · intro z hz
        change z ∈ support (do
          let y ← (do
            let v ← (do
              let w ← (simImpl S h hg (.inr q)).run st.1.1
              pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
            pure (v.1, (v.2, st.2)))
          pure (y.1, (y.2.1, { y.2.2 with fail := true }))) at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨y, ⟨v, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := hz
        exact ⟨(hstep w hw).1 hI.1, fun hf => absurd hf (by simp)⟩
      · intro z hz
        change z ∈ support (do
          let v ← (do
            let w ← (simImpl S h hg (.inr q)).run st.1.1
            pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
          pure (v.1, (v.2, st.2))) at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := hz
        have hq12 : ¬KG12 q := by cases q <;> simp_all [KG12, Standalone]
        exact invF_of_frame S h hI (hstep w hw).1 fun hf => ⟨(hstep w hw).2 hq12, rfl, hf⟩
  · exact absurd trivial ht
  · change ∀ z ∈ support ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st), _
    rw [extImplK0_prep_run]
    split_ifs with hr
    · intro z hz
      simp only [extPrep0, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨r, -, cb, -, Kh, -, μ, -, x, -, rfl⟩ := hz
      refine invF_of_frame S h hI (fun hk => hk) fun hf => ⟨rfl, rfl, ?_⟩
      simp only [prepFinish, Bool.or_eq_false_iff] at hf
      exact hf.1
    · rw [liftExt_simP_prep_notReady S h hg A σ st hr]
      intro z hz
      change z ∈ support (do
        let y ← (do
          let w ← (simulateQ (simImpl S h hg) (A.prepSeg σ)).run st.1.1
          pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
        pure (y.1, (y.2, st.2))) at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨y, ⟨w, hw, rfl⟩, rfl⟩ := hz
      have := simulateQ_run_inv_of_good (simImpl S h hg) (fun t => ¬KG12Q t)
        (fun x => (KInv st.1.1.1.2 → KInv x.1.2) ∧ x.1.2.bcast = st.1.1.1.2.bcast)
        (fun t ht x hx z hz => by
          obtain ⟨h1, h2⟩ := simImpl_frame S h hg t ht x z hz
          exact ⟨fun hk => h1 (hx.1 hk), h2.trans hx.2⟩)
        (A.prepSeg σ) (isQueryBoundP_prepSeg_kg12 A σ) st.1.1 ⟨id, rfl⟩ w hw
      exact invF_of_frame S h hI this.1 fun hf => ⟨this.2, rfl, hf⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [Inhabited F] in
theorem simView_fst_zero {pk : G} {v : Frost.DKG.Sim.View d F G}
    [Finite F]
    (hv : v ∈ support (Frost.DKG.Sim.simView S.g (ptsOf S h) pk)) : v.1 0 = pk := by
  simp only [Frost.DKG.Sim.simView, support_map, Set.mem_image] at hv
  obtain ⟨p, -, rfl⟩ := hv
  exact Frost.DKG.Sim.simCommit_zero (F := F) (G := G) S.g (ptsOf S h) pk p.1

/-- **The KeyGen block establishes the KeyGen relation** when it accepts. -/
theorem extKGP_invF (pk : G) :
    ∀ z ∈ support (extKGP S h A Q N pk EState.init), z.1.2.isSome → InvF S h pk z.2 := by
  intro z hz hsome
  simp only [extKGP, kgFromViewP, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨v, hv, r, hr, rfl⟩ := hz
  have acc : r.1.1.2.2 = true := by
    by_contra hc
    simp [kgFinishW, hc] at hsome
  refine ⟨fun hrd => ?_, fun hf => ?_⟩
  · simp [kgFinishW, kgUpd, kgHs, forgetH, acc, EState.init, PState.init, XState.init,
      HState.init] at hrd
  · simp only [kgFinishW, EState.init, ExtRec.init, Bool.false_eq_true, ite_false, acc,
      Bool.true_and, Bool.false_or] at hf
    obtain ⟨sec, hsec⟩ := Option.isSome_iff_exists.mp (by simpa using hf)
    rw [← support_eq_of_evalDistEq (kgExtract_eq0 S h A _ _ Q N)] at hr
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [kgFinishW, kgUpd, acc, ite_true, Function.update_self, forgetH, kgHs]
      exact simView_fst_zero S h hv
    · simp only [kgFinishW, kgUpd, acc, ite_true, Function.update_of_ne hl, EState.init,
        ExtRec.init, Bool.false_eq_true, ite_false, hsec, Option.getD_some]
      exact (kgExtract_correct S h A _ _ Q N hr hsec l hl).symm

/-- The run of the `pk`-game up to the forgery request. -/
noncomputable def runF (pk : G) :
    ProbComp (Option (M × G × F) × EState d π F G Ctx M) :=
  (simulateQ (extImplWP S h hg A Q N pk) A.toCompF).run EState.init

/-- **Whenever the forger reaches its forgery request, the KeyGen relation holds.** -/
theorem runF_invF (pk : G) :
    ∀ z ∈ support (runF S h hg A Q N pk), z.1.isSome → InvF S h pk z.2 := by
  intro z hz hsome
  simp only [runF, Forger.toCompF, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  have hkg : (simulateQ (extImplWP S h hg A Q N pk) (bq A .kg)).run EState.init =
      extKGP S h A Q N pk EState.init := by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  rw [hkg] at hp
  rcases p with ⟨⟨σ, sh?⟩, st⟩
  cases sh? with
  | none =>
    simp only [Forger.restF, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz; simp at hsome
  | some sh =>
    have h0 := extKGP_invF S h A Q N pk _ hp rfl
    exact simulateQ_run_inv_of_good (extImplWP S h hg A Q N pk) (fun t => ¬PolyQ (A := A) t)
      (InvF S h pk) (fun t ht x hx w hw => WP_step_invF S h hg A Q N pk t ht x hx w hw)
      (A.restF _) (by simpa using isQueryBoundP_restF_polyQ A _) st h0 z hz

/-- The game's forgery check, read on its verdict and the extraction record. -/
theorem final_run_proj (pk : G) (m : M) (R : G) (z : F) (st : EState d π F G Ctx M) :
    (fun y => (y.1, y.2.2)) <$>
        (simulateQ (extImplWP S h hg A Q N pk) (finQ A (some (m, R, z)))).run st =
      if st.1.1.1.2.ready ∧ m ∉ st.1.1.1.2.signed then
        (fun w => (decide (z • S.g = R + w.1 • st.1.1.1.2.Y), st.2)) <$>
          (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
            (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1
      else pure (false, st.2) := by
  have e1 : (simulateQ (extImplWP S h hg A Q N pk) (finQ A (some (m, R, z)))).run st =
      (extImplK0 S h hg A Q N (.inr (.inl (.final m R z)))).run st := by
    simp only [finQ, gqB, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rfl
  rw [e1, extImplK0_inr_inl S h hg A Q N _ (by simp)]
  simp only [Standalone, ite_false]
  change (fun y => (y.1, y.2.2)) <$> (do
      let v ← (do
        let w ← (simImpl S h hg (.inr (.final m R z))).run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v.1, (v.2, st.2))) = _
  rw [simImpl, hybridImpl_run_inr _ _ _ (by simp)]
  simp only [progStep, progWith, realProg, finalProg]
  split_ifs
  · simp
  · simp

/-! ## The reduction -/

/-- The sum of the extracted corrupted constant terms. -/
def KSum (st : EState d π F G Ctx M) : F := ∑ l, if l = h then 0 else st.2.kgSec l

/-- A placeholder output. -/
def dummyOut : HDom d π F G Ctx M × (G × F) := (.four h 0, (0, 0))

/-- **Converting the forgery**: query `H₂(R, Y, m)` through the mirror, and output the Schnorr
forgery `((0, Y, m), (R, z - c K))` under the honest key. -/
noncomputable def convB (o : Option (M × G × F)) (st : EState d π F G Ctx M) :
    MB d π F G Ctx M (HDom d π F G Ctx M × (G × F)) :=
  match o with
  | none => pure (dummyOut h)
  | some (m, R, z) =>
    if st.1.1.1.2.ready ∧ m ∉ st.1.1.1.2.signed then do
      let w ← (simulateQ (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx)
        (M := M))) (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1
      pure (.two 0 st.1.1.1.2.Y m, (R, z - w.1 * KSum h st))
    else pure (dummyOut h)

/-- **The reduction's body**: run the mirrored `pk`-game up to the forgery request, convert. -/
noncomputable def bodyB (pk : G) : MB d π F G Ctx M (HDom d π F G Ctx M × (G × F)) := do
  let q ← (simulateQ (extImplWB S h hg A Q N pk) A.toCompF).run EState.init
  convB h q.1 q.2

/-- The Schnorr verification of an output under `pk`. -/
def verX (pk : G) (out : HDom d π F G Ctx M × (G × F)) : MB d π F G Ctx M Bool := do
  let c ← xq (R := F) (out.1, out.2.1)
  pure (decide (out.2.2 • S.g = out.2.1 + c • pk))

omit [Module F G] [Inhabited F] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
theorem JE_init : JE (EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) ∅ := by
  classical
  exact ⟨MInv.empty _, fun _ _ h => by simp [EState.init, PState.init, XState.init] at h⟩

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem runX_xq_hit {Sc : (HDom d π F G Ctx M × G →ₒ F).QueryCache} {e : HDom d π F G Ctx M × G}
    {v : F} (he : Sc e = some v) :
    runX (xq (R := F) e) Sc = pure (v, Sc) := by
  unfold runX xq
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
  exact QueryImpl.withCaching_run_some _ he

/-- **The conversion succeeds** when the game's forgery check passes. -/
theorem conv_le (pk : G) (m : M) (R : G) (z : F) (st : EState d π F G Ctx M)
    (Sc : (HDom d π F G Ctx M × G →ₒ F).QueryCache) (hJ : JE st Sc) (hI : InvF S h pk st) :
    Pr{let y ← (fun y => (y.1, y.2.2)) <$>
        (simulateQ (extImplWP S h hg A Q N pk) (finQ A (some (m, R, z)))).run st}[
        y.1 = true ∧ y.2.fail = false] ≤
      Pr{let y ← (fun r => r.1) <$> runX (convB h (some (m, R, z)) st >>= verX S pk) Sc}[
        y = true] := by
  rw [final_run_proj]
  simp only [convB]
  split_ifs with hc
  · have hcm : Couple ((simulateQ (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G)
          (Ctx := Ctx) (M := M))) (ro (π := π) (Ctx := Ctx) (M := M)
          (.two R st.1.1.1.2.Y m))).run st.1.1.1.1)
        ((simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
          (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1)
        (fun Sc => JInv embS (SignedOK st.1.1.1.2.signed) st.1.1.1.1 Sc ∧ True)
        (fun w Sc => (JInv embS (SignedOK st.1.1.1.2.signed) w.2 Sc ∧ True) ∧
          w ∈ support ((simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
            (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1)) :=
      (Couple.mirror embS_injective _ _ _ (Q := fun _ => True) (fun _ _ _ _ => trivial)).and_support
    have e1 : ((fun w => (decide (z • S.g = R + w.1 • st.1.1.1.2.Y), st.2)) <$>
        (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
          (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1) =
        ((simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
          (ro (π := π) (Ctx := Ctx) (M := M) (.two R st.1.1.1.2.Y m))).run st.1.1.1.1 >>= fun w =>
            (pure (decide (z • S.g = R + w.1 • st.1.1.1.2.Y), st.2) : ProbComp _)) := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [e1, bind_assoc]
    refine hcm.prEvent_le ⟨hJ, trivial⟩
      (fun w => (pure (decide (z • S.g = R + w.1 • st.1.1.1.2.Y), st.2) : ProbComp _))
      (fun w => (pure (HDom.two 0 st.1.1.1.2.Y m, (R, z - w.1 * KSum h st)) >>= verX S pk :
        MB d π F G Ctx M Bool))
      (fun y => y.1 = true ∧ y.2.fail = false) (fun y => y = true) fun w Sc' hw _ => ?_
    simp only [pure_bind, prEvent_pure]
    split_ifs with hev
    · obtain ⟨⟨⟨-, hrev⟩, -⟩, hws⟩ := hw
      have hc1 : w.2 (.two R st.1.1.1.2.Y m) = some w.1 := by
        rw [simulateQ_romImpl_ro] at hws
        exact QueryImpl.withCaching_run_caches _ _ _ _ hws
      have hext : Sc' (.two 0 st.1.1.1.2.Y m, R) = some w.1 := by
        rcases hrev _ _ hc1 with h' | h'
        · exact absurd h' (by simpa [SignedOK] using hc.2)
        · simpa [embS] using h'
      simp only [verX, Couple.runX_bind, runX_xq_hit hext, pure_bind]
      simp only [runX, simulateQ_pure, StateT.run_pure, map_pure]
      have hY : st.1.1.1.2.Y = pk + KSum h st • S.g := by
        obtain ⟨hk, hb⟩ := hI
        obtain ⟨hh, hcor⟩ := hb hev.2
        rw [hk hc.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ h), hh]
        congr 1
        simp only [KSum, Finset.sum_smul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
        simp only [ite_true, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [ite_eq_right_iff.mpr (fun e => absurd e (Finset.ne_of_mem_erase hl)),
          hcor _ (Finset.ne_of_mem_erase hl)]
      have hv : (z - w.1 * KSum h st) • S.g = R + w.1 • pk := by
        have h1 : z • S.g = R + w.1 • st.1.1.1.2.Y := by simpa using hev.1
        rw [sub_smul, h1, hY, smul_add, mul_smul]
        abel
      simp [hv]
    · exact bot_le
  · simp

/-- **The `pk`-game against the reduction.** The forger wins the `pk`-game without extraction
failure at most as often as the reduction's output verifies as a Schnorr forgery under `pk`. -/
theorem WP_le_B (pk : G) :
    Pr{let z ← (simulateQ (extImplWP S h hg A Q N pk) A.toCompB).run EState.init}[
        z.1 = true ∧ z.2.2.fail = false] ≤
      Pr{let z ← runX (bodyB S h hg A Q N pk >>= verX S pk) ∅}[z.1 = true] := by
  have hrun := Couple.run (extImplWB S h hg A Q N pk) (extImplWP S h hg A Q N pk) JE
    (extImplWB_couple S h hg A Q N pk) A.toCompF EState.init
  have eL : Pr{let z ← (simulateQ (extImplWP S h hg A Q N pk) A.toCompB).run EState.init}[
        z.1 = true ∧ z.2.2.fail = false] =
      Pr{let y ← (runF S h hg A Q N pk >>= fun q => (fun y => (y.1, y.2.2)) <$>
        (simulateQ (extImplWP S h hg A Q N pk) (finQ A q.1)).run q.2)}[
        y.1 = true ∧ y.2.fail = false] := by
    rw [toCompB_eq_F, simulateQ_bind, StateT.run_bind, runF]
    simp only [← map_bind]
    rw [prEvent_map]
  have eR : Pr{let z ← runX (bodyB S h hg A Q N pk >>= verX S pk) ∅}[z.1 = true] =
      Pr{let y ← ((fun r => r.1) <$> runX
        ((simulateQ (extImplWB S h hg A Q N pk) A.toCompF).run EState.init >>= fun q =>
          convB h q.1 q.2 >>= verX S pk) ∅)}[y = true] := by
    rw [prEvent_map, bodyB, bind_assoc]
  rw [eL, eR]
  refine hrun.prEvent_le JE_init _ _ _ _ fun a Sc' hJ ha => ?_
  rcases a with ⟨o, st⟩
  cases o with
  | none =>
    simp only [finQ, simulateQ_pure, StateT.run_pure, map_pure]
    simp
  | some f =>
    obtain ⟨m, R, z⟩ := f
    exact conv_le S h hg A Q N pk m R z st Sc' hJ (runF_invF S h hg A Q N pk _ ha rfl)

/-- The `ω`-game is the `pk`-game for a uniform honest key `pk = x • g`. -/
theorem W_eq_WP :
    (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init = (do
      let x ← ($ᵗ F : ProbComp F)
      (simulateQ (extImplWP S h hg A Q N (x • S.g)) A.toCompB).run EState.init) := by
  rw [toCompB_eq]
  simp only [simulateQ_bind, StateT.run_bind]
  have hkW : (simulateQ (extImplW S h hg A Q N) (bq A .kg)).run EState.init =
      extKGW S h A Q N EState.init := by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  have hkP : ∀ pk, (simulateQ (extImplWP S h hg A Q N pk) (bq A .kg)).run EState.init =
      extKGP S h A Q N pk EState.init := fun pk => by
    simp only [bq, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]; rfl
  have hrest : ∀ pk p, simulateQ (extImplW S h hg A Q N) (A.restB p) =
      simulateQ (extImplWP S h hg A Q N pk) (A.restB p) := fun pk p =>
    simulateQ_congr_good _ _ (fun t => ¬PolyQ (A := A) t) (fun t ht => by
      rcases t with _ | _ | (_ | _)
      · rfl
      · rfl
      · exact absurd trivial ht
      · rfl) _ (by simpa using isQueryBoundP_restB_polyQ A p)
  simp only [hkW, hkP, extKGW_eq, bind_assoc]
  refine bind_congr fun x => bind_congr fun p => ?_
  rw [hrest (x • S.g) p.1]

/-- **The `ω`-game against the reduction.** -/
theorem W_le_B :
    Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.1 = true ∧ z.2.2.fail = false] ≤
      Pr{let z ← runX (expX S.g (bodyB S h hg A Q N)) ∅}[z.1 = true] := by
  rw [W_eq_WP]
  have eR : runX (expX S.g (bodyB S h hg A Q N)) ∅ = (do
      let x ← ($ᵗ F : ProbComp F)
      runX (bodyB S h hg A Q N (x • S.g) >>= verX S (x • S.g)) ∅) := by
    simp only [expX, Couple.runX_bind, Couple.runX_liftComp, bind_map_left]
    refine bind_congr fun x => ?_
    simp only [verX, Couple.runX_bind]
  rw [eR]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun x _ => WP_le_B S h hg A Q N _

/-- **The DL reduction for the `ω`-game** (KG20 Theorem 1, the final step): if the reduction's
body makes at most `qH` hash queries, the forger's winning probability without extraction
failure, `ε`, gives a discrete-logarithm solver with success at least
`ε (ε / (qH + 1) - 1/|F|)` (VCVio's Schnorr theorem with no signing query). -/
theorem W_dlog [Fintype F] [SampleableType G] (hgb : Function.Bijective (· • S.g : F → G)) {qH : ℕ}
    (hb : ∀ pk, (bodyB S h hg A Q N pk).IsQueryBoundP (fun t => t.isRight) qH) :
    let eps := Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.1 = true ∧ z.2.2.fail = false]
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB S h hg A Q N)) qH))}[
        x = true] := by
  intro eps
  have hle := W_le_B S h hg A Q N
  refine le_trans ?_ (advX_dlog S.g hgb (bodyB S h hg A Q N) hb)
  exact mul_le_mul' hle (tsub_le_tsub_right (ENNReal.div_le_div_right hle _) _)

end Frost.ROM.Interactive
