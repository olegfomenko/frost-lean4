import Frost.ROM.SignHops
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # Hop (c): pre-sampled effective challenges (R5)

  Between the early-query game (`earlyImpl`) and the game in which every honest tuple carries a
  uniform effective challenge `c̄` sampled at preprocessing, and round 1 programs
  `H₂(R, Y, m) := c̄ / λₕ` (`cbarImpl`). This is deferred sampling: `fillC` assigns each tuple's
  `c̄`, as `λₕ` times the cached answer at its session point if that session was programmed, and
  as a fresh uniform value otherwise; it intertwines the two games.
-/

open OracleComp OracleSpec MeasureTheory

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-! ## The deferred-sampling fill -/

/-- The effective challenge that tuple `j` must carry because its session was programmed. -/
noncomputable def derivedC (st : XState d π F G Ctx M) (j : ℕ) : Option F :=
  match st.2.ses[j]? with
  | some g => if g.prog then some (lam S h * ((st.1.1 g.pt).getD 0)) else none
  | none => none

/-- Extend a finite sample to `ℕ` (by `0`). -/
def extC {n : ℕ} (cs : Fin n → F) (j : ℕ) : F :=
  if hj : j < n then cs ⟨j, hj⟩ else 0

/-- Set the `c̄` fields: tuple `j` of the slots gets `D j` if defined, else `cs j`; pending tuple
`j` gets `cp j`. -/
def setC (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F) (cp : Fin π → F) :
    HState d π F G M :=
  { hs with
    slots := hs.slots.mapIdx fun j sl =>
      { sl with sec := { sl.sec with cbar := (D j).getD (cs j) } }
    pend := hs.pend.map fun p => { p with sec := fun j => { p.sec j with cbar := cp j } } }

/-- The fill with a given number of slots and derived values. -/
def fillCn (n : ℕ) (D : ℕ → Option F) (st : XState d π F G Ctx M) :
    ProbComp (XState d π F G Ctx M) := do
  let cs ← $ᵗ (Fin n → F)
  let cp ← $ᵗ (Fin π → F)
  pure ((st.1.1, setC D st.1.2 (extC cs) cp), st.2)

/-- **The deferred-sampling fill.** -/
noncomputable def fillC (st : XState d π F G Ctx M) : ProbComp (XState d π F G Ctx M) :=
  fillCn st.1.2.slots.length (derivedC S h st) st


omit [AddCommGroup G] [Module F G] in
/-- The fill commutes with a program step that commutes with setting the `c̄` fields. -/
theorem fillCn_progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (n : ℕ) (D : ℕ → Option F) (st : XState d π F G Ctx M)
    (hcomm : ∀ hs cs cp, p (setC D hs cs cp) =
      Prod.map id (fun hs' => setC D hs' cs cp) <$> p hs) :
    (progStep p st >>= fun z ↦ fillCn n D z.2 >>= fun s' ↦ pure (z.1, s')) =ᵈ
      (fillCn n D st >>= fun s' ↦ progStep p s') := by
  let : MeasurableSpace (α × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [progStep, fillCn, hcomm, simulateQ_map, StateT.run_map, bind_assoc, pure_bind,
    bind_map_left]
  rw [OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
  rw [OracleComp.evalDist_bind_bind_swap]
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] in
theorem fillC_eq_fillCn (st z : XState d π F G Ctx M)
    (hlen : z.1.2.slots.length = st.1.2.slots.length) (hD : derivedC S h z = derivedC S h st) :
    fillC S h z = fillCn st.1.2.slots.length (derivedC S h st) z := by
  simp only [fillC, hlen, hD]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- The derived values only depend on the ghost and on the cache at programmed points. -/
theorem derivedC_eq_of_le (st z : XState d π F G Ctx M) (hgh : z.2 = st.2)
    (hle : st.1.1 ≤ z.1.1)
    (hcached : ∀ g ∈ st.2.ses, g.prog = true → (st.1.1 g.pt).isSome) :
    derivedC S h z = derivedC S h st := by
  funext j
  unfold derivedC
  rw [hgh]
  cases hj : st.2.ses[j]? with
  | none => rfl
  | some g =>
    by_cases hp : g.prog = true
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hcached g (List.mem_of_getElem? hj) hp)
      simp [hp, hv, hle hv]
    · simp [hp]

/-! ## Setting the `c̄` fields commutes with the real programs -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_ready (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).ready = hs.ready := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_pend (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).pend =
      hs.pend.map fun p => { p with sec := fun j => { p.sec j with cbar := cp j } } := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_coeffs (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).coeffs = hs.coeffs := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_bcast (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).bcast = hs.bcast := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_share (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).share = hs.share := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_Y (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).Y = hs.Y := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_Yh (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).Yh = hs.Yh := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_next (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).next = hs.next := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_sessions (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).sessions = hs.sessions := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
@[simp] theorem setC_signed (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) : (setC D hs cs cp).signed = hs.signed := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem sessionSlot_setC (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) (sid : ℕ) :
    sessionSlot (setC D hs cs cp) sid = (sessionSlot hs sid).map fun x =>
      (x.1, { x.2 with sec := { x.2.sec with cbar := (D x.1.slot).getD (cs x.1.slot) } }) := by
  unfold sessionSlot setC
  simp only
  cases hss : hs.sessions[sid]? with
  | none => rfl
  | some ss =>
    simp only [Option.bind_some, List.getElem?_mapIdx]
    cases hs.slots[ss.slot]? <;> rfl

omit [DecidableEq Ctx] in
theorem realProg_setC (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) (hq1 : q ≠ .prep1)
    (hq3 : ∀ LJ, q ≠ .prep3 LJ) (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) :
    realProg (Ctx := Ctx) S h q (setC D hs cs cp) =
      Prod.map id (fun hs' => setC D hs' cs cp) <$> realProg (Ctx := Ctx) S h q hs := by
  cases q with
  | kg1 =>
    by_cases hr : hs.ready
    · simp [realProg, hr, setC]
    · simp [realProg, hr, setC, kg1Prog]
  | kg2 bc =>
    by_cases hr : hs.ready
    · simp [realProg, hr, setC]
    · simp only [realProg, hr, setC, kg2Prog, Bool.false_eq_true, ite_false, map_bind]
      refine bind_congr fun ok => ?_
      split_ifs <;> simp [hr]
  | kg3 sh =>
    by_cases hr : hs.ready
    · simp [realProg, hr, setC]
    · simp only [realProg, hr, setC, kg3Prog, Bool.false_eq_true, ite_false]
      split_ifs <;> simp [hr]
  | prep1 => exact absurd rfl hq1
  | prep2 Ks =>
    by_cases hr : hs.ready
    · simp only [realProg, setC_ready, hr, ite_true, prep2Prog, setC_pend]
      cases hp : hs.pend with
      | none => simp [setC, hp]
      | some p =>
        simp only [Option.map_some, map_bind]
        refine bind_congr fun Φ => ?_
        simp [setC, hp]
    · simp [realProg, hr, setC]
  | prep3 LJ => exact absurd rfl (hq3 LJ)
  | sign1 m => exact absurd rfl (hq m)
  | sign2 sid ρ =>
    by_cases hr : hs.ready
    · simp only [realProg, setC_ready, hr, ite_true, sign2Prog, sessionSlot_setC]
      cases hss : sessionSlot hs sid with
      | none => simp [setC]
      | some x =>
        obtain ⟨ss, sl⟩ := x
        simp only [Option.map_some]
        split_ifs <;> simp [closeSession, setC]
    · simp [realProg, hr, setC]
  | final m R z =>
    simp only [realProg, finalProg]
    split_ifs with h1 h2 h2
    · simp only [map_bind, map_pure]; rfl
    · exact absurd h1 (by simpa [setC] using h2)
    · exact absurd (by simpa [setC] using h2) h1
    · simp [setC]


omit [DecidableEq Ctx] in
/-- A real honest program other than signing round 1, preprocessing round 1 and the
preprocessing verification (`prep3`) leaves the list of usable tuples unchanged. -/
theorem realProg_slots (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) (hq1 : q ≠ .prep1)
    (hq3 : ∀ LJ, q ≠ .prep3 LJ) (hs : HState d π F G M) :
    ∀ w ∈ support (realProg (Ctx := Ctx) S h q hs), w.2.slots = hs.slots := by
  intro w hw
  cases q with
  | kg1 =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ↓reduceIte, kg1Prog, bind_pure_comp,
        MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hw
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hw; rfl
  | kg2 bc =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ite_false, kg2Prog, mem_support_bind_iff] at hw
      obtain ⟨ok, _, hw⟩ := hw
      split_ifs at hw <;> simp at hw <;> simp [hw]
  | kg3 sh =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ite_false, kg3Prog, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw; split_ifs <;> rfl
  | prep1 => exact absurd rfl hq1
  | prep2 Ks =>
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true, prep2Prog] at hw
      cases hp : hs.pend with
      | none => simp [hp] at hw; simp [hw]
      | some p =>
        simp only [hp, mem_support_bind_iff] at hw
        obtain ⟨_, _, _, _, hw⟩ := hw
        simp at hw; simp [hw]
    · simp [realProg, hr] at hw; simp [hw]
  | prep3 LJ => exact absurd rfl (hq3 LJ)
  | sign1 m => exact absurd rfl (hq m)
  | sign2 sid ρ =>
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true, sign2Prog] at hw
      cases hss : sessionSlot hs sid with
      | none => simp [hss] at hw; simp [hw]
      | some x =>
        obtain ⟨ss, sl⟩ := x
        simp only [hss] at hw
        split_ifs at hw
        · simp only [mem_support_bind_iff] at hw
          obtain ⟨_, _, hw⟩ := hw
          simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw]
    · simp [realProg, hr] at hw; simp [hw]
  | final m R z =>
    simp only [realProg, finalProg] at hw
    split_ifs at hw
    · simp only [mem_support_bind_iff] at hw
      obtain ⟨_, _, hw⟩ := hw
      simp at hw; simp [hw]
    · simp at hw; simp [hw]

/-! ## Hop (c) for program steps that keep the tuples -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- What a program step can change: the cache grows, the ghost is unchanged, and the honest state
is the program's output. -/
theorem progStep_support {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) {z : α × XState d π F G Ctx M}
    (hz : z ∈ support (progStep p st)) :
    z.2.2 = st.2 ∧ st.1.1 ≤ z.2.1.1 ∧ (z.1, z.2.1.2) ∈ support (p st.1.2) := by
  simp only [progStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨rfl, ?_, ?_⟩
  · exact OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hw
  · exact mem_support_of_mem_support_simulateQ_run _ _ _ hw

/-- Programmed session points are cached. -/
def ProgCached (st : XState d π F G Ctx M) : Prop :=
  ∀ g ∈ st.2.ses, g.prog = true → (st.1.1 g.pt).isSome

/-- **Hop (c) for a program step that keeps the tuples and ignores `c̄`.** -/
theorem fillC_progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (hcomm : ∀ D hs cs cp, p (setC D hs cs cp) =
      Prod.map id (fun hs' => setC D hs' cs cp) <$> p hs)
    (hslots : ∀ hs, ∀ w ∈ support (p hs), w.2.slots = hs.slots)
    (st : XState d π F G Ctx M) (hst : ProgCached st) :
    (progStep p st >>= fun z ↦ fillC S h z.2 >>= fun s' ↦ pure (z.1, s')) =ᵈ
      (fillC S h st >>= fun s' ↦ progStep p s') := by
  let : MeasurableSpace (α × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  calc _ = 𝒟[progStep p st >>= fun z ↦
        fillCn st.1.2.slots.length (derivedC S h st) z.2 >>= fun s' ↦ pure (z.1, s')] := by
        refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
        obtain ⟨hgh, hle, hw⟩ := progStep_support p st hz
        rw [fillC_eq_fillCn S h st z.2 (by rw [hslots _ _ hw])
          (derivedC_eq_of_le S h st z.2 hgh hle hst)]
    _ = _ := (fillCn_progStep p _ _ st (hcomm _)).evalDist_eq

/-! ## Hop (c) for preprocessing round 1 -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A uniform sample `samp X` of an honest program, run with `romImpl`, is a uniform sample and
leaves the cache unchanged. -/
theorem run_samp (X : Type) [SampleableType X] (c : (HSpec d π F G Ctx M).QueryCache) :
    (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (samp X)).run c =
      (fun x => (x, c)) <$> ($ᵗ X) := by
  rw [samp, roSim.simulateQ_liftComp]
  exact unifFwdImpl.simulateQ_run _ c

/-- Set the pending batch's `c̄` fields. -/
def setPendC (hs : HState d π F G M) (cb : Fin π → F) : HState d π F G M :=
  { hs with pend := hs.pend.map fun p => { p with sec := fun j => { p.sec j with cbar := cb j } } }

/-- The analysis preprocessing is the real one followed by a fresh `c̄` for the new batch. -/
theorem cbarPrep1_run {γ : Type} [MeasurableSpace γ] (hs : HState d π F G M)
    (c : (HSpec d π F G Ctx M).QueryCache)
    (f : (F × HState d π F G M) × (HSpec d π F G Ctx M).QueryCache → ProbComp γ) :
    𝒟[(simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (cbarPrep1Prog S hs)).run c >>= f] =
      𝒟[$ᵗ (Fin π → F) >>= fun cb =>
        (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (prep1Prog S hs)).run c >>= fun w =>
          f ((w.1.1, setPendC w.1.2 cb), w.2)] := by
  simp only [cbarPrep1Prog, prep1Prog, simulateQ_bind, StateT.run_bind, run_samp, bind_assoc,
    bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind]
  rw [OracleComp.evalDist_bind_bind_swap]
  rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] in
theorem prep1Prog_setC (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) :
    prep1Prog (M := M) (Ctx := Ctx) S (setC D hs cs cp) =
      Prod.map id (fun hs' => setC D hs' cs fun _ => 0) <$> prep1Prog S hs := by
  simp only [prep1Prog, map_bind, map_pure]
  rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem setPendC_setC (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp cb : Fin π → F) : setPendC (setC D hs cs cp) cb = setC D hs cs cb := by
  simp only [setPendC, setC, Option.map_map]
  rfl

theorem prep1_step (st : XState d π F G Ctx M) (hst : ProgCached st) :
    ((earlyImpl S h hg (.inr .prep1)).run st >>= fun z ↦ fillC S h z.2 >>= fun s' ↦
        pure (z.1, s')) =ᵈ
      (fillC S h st >>= fun s' ↦ (cbarImpl S h hg (.inr .prep1)).run s') := by
  let : MeasurableSpace (F × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := F × XState d π F G Ctx M) ?_
  simp only [earlyImpl, cbarImpl, hybridImpl_run_inr _ _ GQuery.prep1 (by simp)]
  calc _ = 𝒟[progStep (realProg (Ctx := Ctx) S h .prep1) st >>= fun z ↦
        fillCn st.1.2.slots.length (derivedC S h st) z.2 >>= fun s' ↦ pure (z.1, s')] := by
        refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
        obtain ⟨hgh, hle, hw⟩ := progStep_support _ st hz
        have hslots : z.2.1.2.slots = st.1.2.slots := by
          by_cases hr : st.1.2.ready
          · simp only [realProg, hr, ite_true, prep1Prog, mem_support_bind_iff] at hw
            obtain ⟨_, _, _, _, _, _, hw⟩ := hw
            simp only [MonadAttach.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
            rw [hw.2]
          · simp only [realProg, hr, Bool.false_eq_true, ↓reduceIte, MonadAttach.support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hw
            rw [hw.2]
        rw [fillC_eq_fillCn S h st z.2 (by rw [hslots])
          (derivedC_eq_of_le S h st z.2 hgh hle hst)]
    _ = _ := by
      by_cases hr : st.1.2.ready
      · simp only [progStep, fillCn, fillC, realProg, progWith, setC_ready, hr, ite_true,
          bind_assoc, pure_bind]
        set P := (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (prep1Prog S st.1.2)).run
          st.1.1
        calc _ = 𝒟[$ᵗ (Fin st.1.2.slots.length → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp =>
              P >>= fun w => pure (w.1.1, ((w.2, setC (derivedC S h st) w.1.2 (extC cs) cp),
                st.2))] := by
              rw [OracleComp.evalDist_bind_bind_swap]
              refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
              rw [OracleComp.evalDist_bind_bind_swap]
          _ = _ := by
              refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
              symm
              calc _ = 𝒟[$ᵗ (Fin π → F) >>= fun _ => $ᵗ (Fin π → F) >>= fun cb =>
                    P >>= fun w => pure (w.1.1, ((w.2, setC (derivedC S h st) w.1.2 (extC cs) cb),
                      st.2))] := by
                    refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
                    rw [cbarPrep1_run]
                    refine evalDist_bind_congr_of_support _ _ _ fun cb _ => ?_
                    rw [prep1Prog_setC, simulateQ_map, StateT.run_map, bind_map_left]
                    simp only [Prod.map, id, setPendC_setC]
                    rfl
                _ = _ := OracleComp.evalDist_bind_const _ _
      · simp [progStep, fillCn, fillC, realProg, progWith, hr]

/-! ## Hop (c) for the preprocessing verification -/

/-- The slot samples `cs` below `n`, then the pending samples `cp` at `n, …, n + π - 1`. -/
def combine (n : ℕ) (cs : ℕ → F) (cp : Fin π → F) : ℕ → F := fun j =>
  if j < n then cs j else if hj : j - n < π then cp ⟨j - n, hj⟩ else 0

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [SampleableType F] in
theorem setC_slots_congr (D : ℕ → Option F) (sl : List (Slot d F G)) (cs cs' : ℕ → F)
    (h : ∀ j < sl.length, cs j = cs' j) :
    sl.mapIdx (fun j s => { s with sec := { s.sec with cbar := (D j).getD (cs j) } }) =
      sl.mapIdx (fun j s => { s with sec := { s.sec with cbar := (D j).getD (cs' j) } }) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_mapIdx]
  rw [h j (by simpa using h1)]

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem prep3Prog_setC (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F) (cp : Fin π → F)
    (hD : ∀ j, hs.slots.length ≤ j → D j = none) :
    prep3Prog (Ctx := Ctx) S h LJ (setC D hs cs cp) =
      Prod.map id (fun hs' => setC D hs' (combine hs.slots.length cs cp) fun _ => 0) <$>
        prep3Prog S h LJ hs := by
  classical
  unfold prep3Prog
  rw [setC_pend]
  cases hp : hs.pend with
  | none =>
    simp only [Option.map_none, map_pure, Prod.map, id]
    congr 2
    simp only [setC, hp, Option.map_none]
    congr 1
    exact setC_slots_congr D _ _ _ fun j hj => by simp [combine, hj]
  | some p =>
    simp only [Option.map_some, map_bind, map_pure, Prod.map, id]
    refine bind_congr fun ok => ?_
    congr 2
    cases ok
    · simp only [Bool.false_eq_true, ite_false, setC]
      congr 1
      exact setC_slots_congr D _ _ _ fun j hj => by simp [combine, hj]
    · simp only [ite_true, setC, List.mapIdx_append]
      congr 1
      congr 1
      · exact setC_slots_congr D _ _ _ fun j hj => by simp [combine, hj]
      · apply List.ext_getElem (by simp)
        intro j h1 h2
        simp only [List.getElem_ofFn, List.getElem_mapIdx, List.length_ofFn] at h1 ⊢
        have hD' := hD (j + hs.slots.length) (by omega)
        simp [hD', combine, h1]


omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem setC_of_pend_none (D : ℕ → Option F) (hs : HState d π F G M) (hp : hs.pend = none)
    (cs : ℕ → F) (cp cp' : Fin π → F) : setC D hs cs cp = setC D hs cs cp' := by
  simp [setC, hp]

omit [DecidableEq M] [DecidableEq F] [DecidableEq G] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem setC_congr_slots (D : ℕ → Option F) (hs : HState d π F G M) (cs cs' : ℕ → F)
    (cp : Fin π → F) (h : ∀ j < hs.slots.length, cs j = cs' j) :
    setC D hs cs cp = setC D hs cs' cp := by
  classical
  simp only [setC]
  rw [setC_slots_congr D _ cs cs' h]

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [DecidableEq M] [AddCommGroup G]
  [Module F G] in
/-- With no pending batch and `n` slots, the fill's slot samples can be split as `combine`. -/
theorem fillCn_eq_combine {γ : Type} [MeasurableSpace γ] (D : ℕ → Option F) (n : ℕ)
    (st : XState d π F G Ctx M) (hpn : st.1.2.pend = none) (hlen : st.1.2.slots.length = n)
    (g : XState d π F G Ctx M → ProbComp γ) :
    𝒟[fillCn n D st >>= g] = 𝒟[$ᵗ (Fin n → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp =>
      g ((st.1.1, setC D st.1.2 (combine n (extC cs) cp) fun _ => 0), st.2)] := by
  classical
  simp only [fillCn, bind_assoc, pure_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
  rw [setC_of_pend_none D _ hpn _ cp (fun _ => 0),
    setC_congr_slots D _ (extC cs) (combine n (extC cs) cp) _ fun j hj => by
      simp [combine, hlen ▸ hj]]

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [DecidableEq M] [AddCommGroup G]
  [Module F G] in
/-- With no pending batch and `n + π` slots, the fill's slot samples split as `combine`. -/
theorem fillCn_add_eq_combine {γ : Type} [MeasurableSpace γ] (D : ℕ → Option F) (n : ℕ)
    (st : XState d π F G Ctx M) (hpn : st.1.2.pend = none) (hlen : st.1.2.slots.length = n + π)
    (g : XState d π F G Ctx M → ProbComp γ) :
    𝒟[fillCn (n + π) D st >>= g] = 𝒟[$ᵗ (Fin n → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp =>
      g ((st.1.1, setC D st.1.2 (combine n (extC cs) cp) fun _ => 0), st.2)] := by
  classical
  simp only [fillCn, bind_assoc, pure_bind]
  have hbij : Function.Bijective (Function.uncurry
      (Fin.append : (Fin n → F) → (Fin π → F) → Fin (n + π) → F)) := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      simp only [Function.uncurry_apply_pair] at hab
      have h1 : a = a' := funext fun i => by
        simpa [Fin.append_left] using congrFun hab (Fin.castAdd π i)
      have h2 : b = b' := funext fun i => by
        simpa [Fin.append_right] using congrFun hab (Fin.natAdd n i)
      rw [h1, h2]
    · intro c
      exact ⟨(fun i => c (Fin.castAdd π i), fun i => c (Fin.natAdd n i)),
        by simp [Fin.append_castAdd_natAdd]⟩
  have hpair := SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij
  calc _ = 𝒟[$ᵗ (Fin (n + π) → F) >>= fun cs =>
        g ((st.1.1, setC D st.1.2 (extC cs) fun _ => 0), st.2)] := by
        refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
        rw [← OracleComp.evalDist_bind_const ($ᵗ (Fin π → F))
          (g ((st.1.1, setC D st.1.2 (extC cs) fun _ => 0), st.2))]
        refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
        rw [setC_of_pend_none D _ hpn _ cp (fun _ => 0)]
    _ = 𝒟[($ᵗ (Fin n → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp => pure (Fin.append cs cp))
        >>= fun cs => g ((st.1.1, setC D st.1.2 (extC cs) fun _ => 0), st.2)] :=
        (hpair.bind_left _).evalDist_eq.symm
    _ = _ := by
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
        refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
        rw [setC_congr_slots D _ (extC (Fin.append cs cp)) (combine n (extC cs) cp) _
          fun j hj => ?_]
        rw [hlen] at hj
        simp only [extC, combine, hj, dite_true]
        by_cases hjn : j < n
        · simp [hjn, Fin.append, Fin.addCases]
        · have : j - n < π := by omega
          simp [hjn, this, Fin.append, Fin.addCases, Fin.subNat]


/-- The invariant of the early game used by hop (c): programmed points are cached, and there is
one ghost record per used tuple. -/
def InvC (st : XState d π F G Ctx M) : Prop :=
  ProgCached st ∧ st.2.ses.length = st.1.2.next ∧ st.1.2.next ≤ st.1.2.slots.length

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem derivedC_eq_none (st : XState d π F G Ctx M) (hinv : InvC st) (j : ℕ)
    (hj : st.1.2.slots.length ≤ j) : derivedC S h st j = none := by
  unfold derivedC
  rw [List.getElem?_eq_none (by have := hinv.2.1; have := hinv.2.2; omega)]

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem prep3Prog_support (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (hs : HState d π F G M) (w : Bool × HState d π F G M)
    (hw : w ∈ support (prep3Prog (Ctx := Ctx) S h LJ hs)) :
    w.2.pend = none ∧ (w.2.slots.length = hs.slots.length ∨
      w.2.slots.length = hs.slots.length + π) := by
  unfold prep3Prog at hw
  cases hp : hs.pend with
  | none =>
    simp only [hp, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hp, Or.inl rfl⟩
  | some p =>
    simp only [hp, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨ok, _, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    cases ok <;> simp

theorem prep3_step (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F))
    (st : XState d π F G Ctx M) (hinv : InvC st) :
    ((earlyImpl S h hg (.inr (.prep3 LJ))).run st >>= fun z ↦ fillC S h z.2 >>= fun s' ↦
        pure (z.1, s')) =ᵈ
      (fillC S h st >>= fun s' ↦ (cbarImpl S h hg (.inr (.prep3 LJ))).run s') := by
  let : MeasurableSpace (Bool × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := Bool × XState d π F G Ctx M) ?_
  simp only [earlyImpl, cbarImpl, hybridImpl_run_inr _ _ (GQuery.prep3 LJ) (by simp)]
  change 𝒟[progStep (realProg (Ctx := Ctx) S h (.prep3 LJ)) st >>= _] =
    𝒟[fillC S h st >>= fun s' => progStep (realProg (Ctx := Ctx) S h (.prep3 LJ)) s']
  set n := st.1.2.slots.length
  set D := derivedC S h st
  by_cases hr : st.1.2.ready
  · calc _ = 𝒟[progStep (realProg (Ctx := Ctx) S h (.prep3 LJ)) st >>= fun z =>
          $ᵗ (Fin n → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp =>
            pure (z.1, ((z.2.1.1, setC D z.2.1.2 (combine n (extC cs) cp) fun _ => 0),
              z.2.2))] := by
          refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
          obtain ⟨hgh, hle, hw⟩ := progStep_support _ st hz
          simp only [realProg, hr, ite_true] at hw
          obtain ⟨hpn, hlen⟩ := prep3Prog_support S h LJ st.1.2 _ hw
          have hD : derivedC S h z.2 = D := derivedC_eq_of_le S h st z.2 hgh hle hinv.1
          rcases hlen with hlen | hlen
          · rw [fillC, hD, hlen]
            exact fillCn_eq_combine D n z.2 hpn hlen _
          · rw [fillC, hD, hlen]
            exact fillCn_add_eq_combine D n z.2 hpn hlen _
      _ = 𝒟[$ᵗ (Fin n → F) >>= fun cs => $ᵗ (Fin π → F) >>= fun cp =>
          progStep (realProg (Ctx := Ctx) S h (.prep3 LJ)) st >>= fun z =>
            pure (z.1, ((z.2.1.1, setC D z.2.1.2 (combine n (extC cs) cp) fun _ => 0),
              z.2.2))] := by
          rw [OracleComp.evalDist_bind_bind_swap]
          refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
          rw [OracleComp.evalDist_bind_bind_swap]
      _ = _ := by
          simp only [fillC, fillCn, bind_assoc, pure_bind]
          refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
          refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
          simp only [progStep, realProg, setC_ready, hr, ite_true]
          rw [prep3Prog_setC S h LJ D st.1.2 (extC cs) cp (derivedC_eq_none S h st hinv),
            simulateQ_map, StateT.run_map, bind_map_left]
          simp only [bind_assoc, pure_bind, Prod.map, id]
          rfl
  · simp only [progStep, fillC, fillCn, realProg, setC_ready, hr, Bool.false_eq_true, ite_false,
      simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]

/-! ## Hop (c) for signing round 1 -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- The honest Lagrange coefficient is nonzero: identifiers are nonzero and distinct. -/
theorem lam_ne_zero : lam S h ≠ 0 := by
  unfold lam lagrangeAtZero
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjh : j ≠ h := Finset.ne_of_mem_erase hj
  exact div_ne_zero (S.pt_ne_zero j) (sub_ne_zero.2 fun e => hjh (S.pt_injective e))


omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- The derived values after a signing round 1 that records `⟨x, !col⟩`. -/
theorem derivedC_snoc (st : XState d π F G Ctx M) (hinv : InvC st)
    (c' : (HSpec d π F G Ctx M).QueryCache) (hle : st.1.1 ≤ c') (hs' : HState d π F G M)
    (x : HDom d π F G Ctx M) (col : Bool) (b : Bool) :
    derivedC S h ((c', hs'), (⟨st.2.ses ++ [⟨x, !col⟩], b⟩ : Ghost d π F G Ctx M)) =
      Function.update (derivedC S h st) st.1.2.next
        (if col then none else some (lam S h * ((c' x).getD 0))) := by
  funext j
  obtain ⟨hcached, hlen, -⟩ := hinv
  by_cases hj : j = st.1.2.next
  · subst hj
    simp only [Function.update_self, derivedC]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    cases col <;> simp
  · rw [Function.update_of_ne hj]
    unfold derivedC
    by_cases hjl : j < st.2.ses.length
    · rw [List.getElem?_append_left hjl]
      cases hg : st.2.ses[j]? with
      | none => rfl
      | some g =>
        by_cases hp : g.prog = true
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
            (hcached g (List.mem_of_getElem? hg) hp)
          simp [hp, hv, hle hv]
        · simp [hp]
    · rw [List.getElem?_append_right (by omega),
        List.getElem?_eq_none (by have := hlen; simp; omega)]
      rw [List.getElem?_eq_none (by omega)]


omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem setC_slots_getElem? (D : ℕ → Option F) (hs : HState d π F G M) (cs : ℕ → F)
    (cp : Fin π → F) (j : ℕ) :
    (setC D hs cs cp).slots[j]? = hs.slots[j]?.map fun sl =>
      { sl with sec := { sl.sec with cbar := (D j).getD (cs j) } } := by
  simp [setC, List.getElem?_mapIdx]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem magicRho_cbar (sl : Slot d F G) (v : F) (hρ : F) :
    magicRho S h hg { sl with sec := { sl.sec with cbar := v } } hρ = magicRho S h hg sl hρ := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem sessPt_cbar (Y : G) (m : M) (sl : Slot d F G) (v hρ : F) :
    sessPt (π := π) (Ctx := Ctx) S h hg Y m { sl with sec := { sl.sec with cbar := v } } hρ =
      sessPt S h hg Y m sl hρ := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem derivedC_next (st : XState d π F G Ctx M) (hinv : InvC st) :
    derivedC S h st st.1.2.next = none := by
  unfold derivedC
  rw [List.getElem?_eq_none (by rw [hinv.2.1])]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- Move a third independent computation to the front. -/
theorem evalDist_swap3 {α β ζ γ : Type} [MeasurableSpace γ] (A : ProbComp α) (B : ProbComp β)
    (C : ProbComp ζ) (f : α → β → ζ → ProbComp γ) :
    𝒟[A >>= fun a => B >>= fun b => C >>= fun z => f a b z] =
      𝒟[C >>= fun z => A >>= fun a => B >>= fun b => f a b z] := by
  calc _ = 𝒟[A >>= fun a => C >>= fun z => B >>= fun b => f a b z] :=
        evalDist_bind_congr_of_support _ _ _ fun a _ => OracleComp.evalDist_bind_bind_swap _ _ _
    _ = _ := OracleComp.evalDist_bind_bind_swap _ _ _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem setC_congr (D D' : ℕ → Option F) (hs : HState d π F G M) (cs cs' : ℕ → F)
    (cp : Fin π → F) (h : ∀ j < hs.slots.length, (D j).getD (cs j) = (D' j).getD (cs' j)) :
    setC D hs cs cp = setC D' hs cs' cp := by
  simp only [setC]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_mapIdx]
  rw [h j (by simpa using h1)]

omit [DecidableEq F] [SampleableType F] in
theorem extC_update {n : ℕ} (cs : Fin n → F) (t : Fin n) (v : F) (j : ℕ) :
    extC (Function.update cs t v) j = if j = t.1 then v else extC cs j := by
  unfold extC
  by_cases hj : j < n
  · simp only [hj, dite_true]
    by_cases hjt : j = t.1
    · subst hjt; simp
    · rw [Function.update_of_ne (fun e => hjt (by rw [← e])), ite_eq_right hjt]
  · simp only [hj, dite_false]
    rw [ite_eq_right (by omega)]

theorem sign1_step [Finite F] (m : M) (st : XState d π F G Ctx M) (hinv : InvC st) :
    ((earlyImpl S h hg (.inr (.sign1 m))).run st >>= fun z ↦ fillC S h z.2 >>= fun s' ↦
        pure (z.1, s')) =ᵈ
      (fillC S h st >>= fun s' ↦ (cbarImpl S h hg (.inr (.sign1 m))).run s') := by
  have := Fintype.ofFinite F
  let : MeasurableSpace (Option F × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := Option F × XState d π F G Ctx M) ?_
  simp only [earlyImpl, cbarImpl, hybridImpl_run_sign1, earlySign1, progSign1]
  rw [sign1With_run]
  simp only [fillC, fillCn, bind_assoc, pure_bind]
  conv_rhs => enter [1, 2, cs, 2, cp]; rw [sign1With_run]
  by_cases hr : st.1.2.ready
  · simp only [hr, ite_true]
    cases hsl : st.1.2.slots[st.1.2.next]? with
    | none =>
      simp only [setC_ready, setC_next, setC_slots_getElem?, hsl, hr, Option.map_none, ite_true,
        pure_bind]
    | some sl =>
      simp only [setC_ready, setC_next, setC_slots_getElem?, hsl, hr, Option.map_some, ite_true,
        derivedC_next S h st hinv, Option.getD_none, sessPt_cbar, bind_assoc, setC_coeffs,
        setC_bcast, setC_share, setC_Y, setC_Yh, setC_sessions, setC_signed, pure_bind]
      have hn : st.1.2.next < st.1.2.slots.length := (List.getElem?_eq_some_iff.1 hsl).1
      symm
      rw [evalDist_swap3]
      refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
      have hcz : st.1.1 ≤ z.2 := QueryImpl.withCaching_cache_le _ _ _ _ hz
      by_cases hcol : Collides z.2 st.2 (sessPt (π := π) (Ctx := Ctx) S h hg st.1.2.Y m sl z.1)
      · simp only [hcol, decide_true, ite_true, pure_bind, Bool.not_true, Bool.or_true]
        refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
        refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
        have hupd : Function.update (derivedC S h st) st.1.2.next none = derivedC S h st := by
          rw [← derivedC_next S h st hinv]; exact Function.update_eq_self _ _
        have hdc := derivedC_snoc S h st hinv z.2 hcz
          { st.1.2 with
            ready := true
            next := st.1.2.next + 1
            sessions := st.1.2.sessions ++
                [{ m := m, slot := st.1.2.next, hρ := z.1, isOpen := true }]
            signed := m :: st.1.2.signed }
          (sessPt S h hg st.1.2.Y m sl z.1) true true
        simp only [Bool.not_true, ite_true, hupd] at hdc
        rw [hdc]
        rfl
      · have hnone : z.2 (sessPt (π := π) (Ctx := Ctx) S h hg st.1.2.Y m sl z.1) = none := by
          by_contra hc
          exact hcol (Or.inl (Option.ne_none_iff_isSome.1 hc))
        simp only [hcol, decide_false, Bool.false_eq_true, ite_false, Bool.not_false,
          Bool.or_false, QueryImpl.withCaching_run_none _ hnone, uniformSampleImpl_apply,
          bind_map_left, bind_assoc, pure_bind]
        set X : HDom d π F G Ctx M := sessPt (π := π) (Ctx := Ctx) S h hg st.1.2.Y m sl z.1
          with hX
        set n := st.1.2.slots.length with hnn
        let t : Fin n := ⟨st.1.2.next, hn⟩
        set hs₁ : HState d π F G M := { st.1.2 with
            ready := true
            next := st.1.2.next + 1
            sessions := st.1.2.sessions ++
                [{ m := m, slot := st.1.2.next, hρ := z.1, isOpen := true }]
            signed := m :: st.1.2.signed } with hhs₁
        let gh₁ : Ghost d π F G Ctx M := ⟨st.2.ses ++ [⟨X, true⟩], st.2.bad⟩
        let f : (Fin n → F) → ProbComp (Option F × XState d π F G Ctx M) := fun cs =>
          $ᵗ (Fin π → F) >>= fun cp => pure (some (sl.sec.a + sl.sec.b * z.1),
            ((z.2.cacheQuery X (extC cs st.1.2.next / lam S h),
              setC (derivedC S h st) hs₁ (extC cs) cp), gh₁))
        have hlam := lam_ne_zero S h
        let : MeasurableSpace F := ⊤
        have hvalue : 𝒟[(fun u => lam S h * u) <$> ($ᵗ F : ProbComp F)] =
            ProbabilityTheory.uniformOn Set.univ := by
          rw [(SampleableType.map_uniformSample_evalDistEq_of_bijective
            (f := fun u : F => lam S h * u) ⟨mul_right_injective₀ hlam, fun v =>
              ⟨v / lam S h, by field_simp⟩⟩).evalDist_eq, SampleableType.evalDist_uniformSample]
        have htable : 𝒟[($ᵗ (Fin n → F) : ProbComp (Fin n → F))] =
            ProbabilityTheory.uniformOn Set.univ := SampleableType.evalDist_uniformSample
        have key := evalDist_bind_bind_update ((fun u => lam S h * u) <$> ($ᵗ F : ProbComp F))
          ($ᵗ (Fin n → F)) hvalue htable t f
        calc _ = 𝒟[$ᵗ (Fin n → F) >>= f] := rfl
          _ = _ := key.symm
          _ = _ := by
            rw [bind_map_left]
            refine evalDist_bind_congr_of_support _ _ _ fun u _ => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun cs _ => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun cp _ => ?_
            have hle' : st.1.1 ≤ z.2.cacheQuery X u :=
              le_trans hcz (QueryCache.le_cacheQuery _ hnone)
            have hdc := derivedC_snoc S h st hinv (z.2.cacheQuery X u) hle' hs₁ X false st.2.bad
            simp only [Bool.not_false, Bool.false_eq_true, ite_false,
              QueryCache.cacheQuery_self, Option.getD_some] at hdc
            rw [hdc]
            have hext : extC (Function.update cs t (lam S h * u)) st.1.2.next = lam S h * u := by
              rw [extC_update]; simp [t]
            simp only [hext, mul_div_cancel_left₀ u hlam]
            congr 2
            refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
            apply setC_congr
            intro j hj
            rw [extC_update]
            by_cases hjn : j = st.1.2.next
            · subst hjn
              simp [t, derivedC_next S h st hinv]
            · simp [t, hjn]
  · simp [hr]

/-! ## The early game preserves the invariant `InvC` -/

omit [DecidableEq Ctx] in
/-- With the real signing round 2 (`sign2Prog`), `progWith` differs from the real programs only at
preprocessing round 1: for `q ≠ .prep1` it is `realProg S h q`. -/
theorem progWith_sign2
    (p1 : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M))
    (q : GQuery d π F G M) (hq : q ≠ .prep1) :
    progWith S h p1 (sign2Prog S h) q = realProg S h q := by
  funext hs
  cases q <;> first | exact absurd rfl hq | rfl

omit [DecidableEq Ctx] in
/-- Every non-signing-round-1 program keeps `next` and does not shrink the tuples. -/
theorem realProg_next (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) (hs : HState d π F G M) :
    ∀ w ∈ support (realProg (Ctx := Ctx) S h q hs),
      w.2.next = hs.next ∧ hs.slots.length ≤ w.2.slots.length := by
  classical
  intro w hw
  by_cases h1 : q = .prep1
  · subst h1
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true, prep1Prog, mem_support_bind_iff] at hw
      obtain ⟨_, _, _, _, _, _, hw⟩ := hw
      simp at hw; simp [hw]
    · simp [realProg, hr] at hw; simp [hw]
  by_cases h3 : ∃ LJ, q = .prep3 LJ
  · obtain ⟨LJ, rfl⟩ := h3
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true] at hw
      unfold prep3Prog at hw
      cases hp : hs.pend with
      | none => simp [hp] at hw; simp [hw]
      | some p =>
        simp only [hp, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨ok, _, rfl⟩ := hw
        cases ok <;> simp
    · simp [realProg, hr] at hw; simp [hw]
  push Not at h3
  have hsl := realProg_slots S h q hq h1 h3 hs w hw
  refine ⟨?_, by rw [hsl]⟩
  cases q with
  | kg1 =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ↓reduceIte, kg1Prog, bind_pure_comp,
        MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hw
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hw; rfl
  | kg2 bc =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ite_false, kg2Prog, mem_support_bind_iff] at hw
      obtain ⟨ok, _, hw⟩ := hw
      split_ifs at hw <;> simp at hw <;> simp [hw]
  | kg3 sh =>
    by_cases hr : hs.ready
    · simp [realProg, hr] at hw; simp [hw]
    · simp only [realProg, hr, Bool.false_eq_true, ite_false, kg3Prog, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw; split_ifs <;> rfl
  | prep1 => exact absurd rfl h1
  | prep2 Ks =>
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true, prep2Prog] at hw
      cases hp : hs.pend with
      | none => simp [hp] at hw; simp [hw]
      | some p =>
        simp only [hp, mem_support_bind_iff] at hw
        obtain ⟨_, _, _, _, hw⟩ := hw
        simp at hw; simp [hw]
    · simp [realProg, hr] at hw; simp [hw]
  | prep3 LJ => exact absurd rfl (h3 LJ)
  | sign1 m => exact absurd rfl (hq m)
  | sign2 sid ρ =>
    by_cases hr : hs.ready
    · simp only [realProg, hr, ite_true, sign2Prog] at hw
      cases hss : sessionSlot hs sid with
      | none => simp [hss] at hw; simp [hw]
      | some x =>
        obtain ⟨ss, sl⟩ := x
        simp only [hss] at hw
        split_ifs at hw
        · simp only [mem_support_bind_iff] at hw
          obtain ⟨_, _, hw⟩ := hw
          simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw, closeSession]
        · simp at hw; simp [hw]
    · simp [realProg, hr] at hw; simp [hw]
  | final m R z =>
    simp only [realProg, finalProg] at hw
    split_ifs at hw
    · simp only [mem_support_bind_iff] at hw
      obtain ⟨_, _, hw⟩ := hw
      simp at hw; simp [hw]
    · simp at hw; simp [hw]


omit [Field F] [AddCommGroup G] [Module F G] in
theorem invC_progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (hp : ∀ hs, ∀ w ∈ support (p hs), w.2.next = hs.next ∧ hs.slots.length ≤ w.2.slots.length)
    (st : XState d π F G Ctx M) (hinv : InvC st) (z : α × XState d π F G Ctx M)
    (hz : z ∈ support (progStep p st)) : InvC z.2 := by
  obtain ⟨hgh, hle, hw⟩ := progStep_support p st hz
  obtain ⟨hnext, hlen⟩ := hp _ _ hw
  simp only at hnext hlen
  obtain ⟨hc, hses, hnl⟩ := hinv
  refine ⟨fun g hg hpg => ?_, ?_, ?_⟩
  · rw [hgh] at hg
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hc g hg hpg)
    rw [hle hv]; rfl
  · rw [hgh, hses, hnext]
  · rw [hnext]; omega

/-- **The early game preserves the hop-(c) invariant.** -/
theorem invC_earlyImpl : QueryImpl.PreservesInv (earlyImpl S h hg)
    (InvC (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) := by
  intro t st hinv z hz
  rcases t with x | q
  · rw [earlyImpl, hybridImpl_run_inl] at hz
    refine invC_progStep _ (fun hs w hw => ?_) st hinv z hz
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact ⟨rfl, le_rfl⟩
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      rw [earlyImpl, hybridImpl_run_sign1, earlySign1, sign1With_run] at hz
      obtain ⟨hc, hses, hnl⟩ := hinv
      split_ifs at hz with hr
      · cases hsl : st.1.2.slots[st.1.2.next]? with
        | none => simp only [hsl, support_pure, Set.mem_singleton_iff] at hz; subst hz
                  exact ⟨hc, hses, hnl⟩
        | some sl =>
          have hn : st.1.2.next < st.1.2.slots.length := (List.getElem?_eq_some_iff.1 hsl).1
          simp only [hsl, mem_support_bind_iff] at hz
          obtain ⟨w, hw, hz⟩ := hz
          have hcw : st.1.1 ≤ w.2 := QueryImpl.withCaching_cache_le _ _ _ _ hw
          by_cases hcol : Collides w.2 st.2 (sessPt (π := π) (Ctx := Ctx) S h hg st.1.2.Y m sl w.1)
          · simp only [hcol, decide_true, ite_true, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            refine ⟨fun g hg hpg => ?_, by simp [hses], by simp; omega⟩
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with hg | rfl
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hc g hg hpg)
              rw [hcw hv]; rfl
            · simp at hpg
          · simp only [hcol, decide_false, Bool.false_eq_true, ite_false, bind_map_left,
              mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨y, hy, rfl⟩ := hz
            have hwy : w.2 ≤ y.2 := QueryImpl.withCaching_cache_le _ _ _ _ hy
            refine ⟨fun g hg hpg => ?_, by simp [hses], by simp; omega⟩
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with hg | rfl
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hc g hg hpg)
              rw [hwy (hcw hv)]; rfl
            · simp [QueryImpl.withCaching_run_caches _ _ _ _ hy]
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
        exact ⟨hc, hses, hnl⟩
    · push Not at hq
      rw [earlyImpl, hybridImpl_run_inr _ _ q hq] at hz
      exact invC_progStep _ (realProg_next S h q hq) st hinv z hz

/-! ## Hop (c) -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- On an honest step `q` other than signing round 1, the handler `hybridImpl prog sign1` is
`progStep (prog q)` (`hybridImpl_run_inr` as an equation of handlers). -/
theorem hybridImpl_inr_eq (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F))
    (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) :
    hybridImpl prog sign1 (.inr q) = fun st => progStep (prog q) st := by
  funext st
  exact hybridImpl_run_inr prog sign1 q hq st

/-- **Hop (c), step-wise**: the deferred-sampling fill intertwines the early game with the game
whose challenges are pre-sampled at preprocessing. -/
theorem intertwines_early_cbar [Finite F] :
    QueryImpl.IntertwinesOn (InvC (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M))
      (fillC S h) (earlyImpl S h hg) (cbarImpl S h hg) := by
  have := Fintype.ofFinite F
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t st hinv => ?_
  rcases t with x | q
  · simp only [earlyImpl, cbarImpl, hybridImpl_run_inl]
    refine fillC_progStep S h _ (fun D hs cs cp => by simp) (fun hs w hw => ?_) st hinv.1
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨_, _, rfl⟩ := hw
    rfl
  · cases q with
    | sign1 m => exact sign1_step S h hg m st hinv
    | prep1 => exact prep1_step S h hg st hinv.1
    | prep3 LJ => exact prep3_step S h hg LJ st hinv
    | kg1 | kg2 _ | kg3 _ | prep2 _ | sign2 _ _ | final _ _ _ =>
      simp only [earlyImpl, cbarImpl]
      rw [hybridImpl_inr_eq _ _ _ (by simp), hybridImpl_inr_eq _ _ _ (by simp),
        progWith_sign2 S h _ _ (by simp)]
      exact fillC_progStep S h _ (fun D hs cs cp =>
        realProg_setC S h _ (by simp) (by simp) (by simp) D hs cs cp)
        (realProg_slots S h _ (by simp) (by simp) (by simp)) st hinv.1


/-- **Hop (c)**: from a state with no tuples (and the hop-(c) invariant), the early game and the
pre-sampled-challenge game give the same joint distribution of the output and the ghost
bookkeeping. -/
theorem early_cbar_evalDist [Finite F] {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α)
    (st : XState d π F G Ctx M) (hinv : InvC st) (hsl : st.1.2.slots = [])
    (hpn : st.1.2.pend = none) :
    (fun z => (z.1, z.2.2)) <$> (simulateQ (earlyImpl S h hg) oa).run st =ᵈ
      (fun z => (z.1, z.2.2)) <$> (simulateQ (cbarImpl S h hg) oa).run st := by
  have := Fintype.ofFinite F
  let : MeasurableSpace (α × Ghost d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  have key := (intertwines_early_cbar S h hg).evalDist_simulateQ_run (invC_earlyImpl S h hg)
    oa st hinv (γ := α × Ghost d π F G Ctx M) (fun a s' => pure (a, s'.2))
  have hL : 𝒟[(simulateQ (earlyImpl S h hg) oa).run st >>= fun z =>
      fillC S h z.2 >>= fun s' => (pure (z.1, s'.2) : ProbComp _)] =
      𝒟[(simulateQ (earlyImpl S h hg) oa).run st >>= fun z => pure (z.1, z.2.2)] := by
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    simp only [fillC, fillCn, bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
  have hR : 𝒟[fillC S h st >>= fun s' => (simulateQ (cbarImpl S h hg) oa).run s' >>= fun z =>
      (pure (z.1, z.2.2) : ProbComp _)] =
      𝒟[(simulateQ (cbarImpl S h hg) oa).run st >>= fun z => pure (z.1, z.2.2)] := by
    have hset : ∀ (cs : Fin st.1.2.slots.length → F) (cp : Fin π → F),
        setC (derivedC S h st) st.1.2 (extC cs) cp = st.1.2 := fun cs cp => by
      simp only [setC, hsl, hpn, List.mapIdx_nil, Option.map_none]
      rw [← hsl, ← hpn]
    simp only [fillC, fillCn, bind_assoc, pure_bind, hset]
    rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]
  rw [hL, hR] at key
  simpa [map_eq_bind_pure_comp] using key

end Frost.ROM.Interactive
