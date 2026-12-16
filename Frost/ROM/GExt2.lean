import Frost.ROM.GExt
import Frost.ROM.SlotFacts

/-!
  # The simulator with extracted keys (R4, completion plan step 6)

  `extImplK` is the extraction game in which signing round 1 computes the session point from the
  **extracted** VRF keys of the corrupted participants instead of their discrete logarithms. From
  a state where no extraction failed and the recorded keys are correct, the two games take the same
  steps, so they agree until `fail` (`ext_le_extK`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-! ## Signing round 1 from recorded keys and the game `extImplK` -/

/-- Every participant's `ρ` from the corrupted participants' keys `ks`. -/
def rhoK (ks : Fin (d + 1) → F × F) (sl : Slot d F G) (hρ : F) : Fin (d + 1) → F := fun i =>
  if i = h then sl.sec.a + sl.sec.b * hρ else (ks i).1 + (ks i).2 * hρ

/-- The session point from keys. -/
def sessPtK (Y : G) (m : M) (ks : Fin (d + 1) → F × F) (sl : Slot d F G) (hρ : F) :
    HDom d π F G Ctx M :=
  .two (groupCommit sl.pub (rhoK h ks sl hρ)) Y m

/-- Signing round 1 programming the session point computed from keys `ks`. -/
noncomputable def sign1K (ks : Fin (d + 1) → F × F) (m : M) :
    StateT (XState d π F G Ctx M) ProbComp (Option F) := fun st =>
  if st.1.2.ready then
    match st.1.2.slots[st.1.2.next]? with
    | none => pure (none, st)
    | some sl => do
      let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
        (.rho m (commitList sl.pub))).run st.1.1
      let x := sessPtK (π := π) (Ctx := Ctx) h st.1.2.Y m ks sl z.1
      let col := decide (Collides z.2 st.2 x)
      let c ← if col then pure z.2 else
        (pure (z.2.cacheQuery x (sl.sec.cbar / lam S h)) : ProbComp _)
      pure (some (sl.sec.a + sl.sec.b * z.1), ((c, { st.1.2 with
        next := st.1.2.next + 1
        sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
        signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
  else pure (none, st)

/-- The keys recorded for the next tuple. -/
def nextKeys (st : EState d π F G Ctx M) : Fin (d + 1) → F × F :=
  (st.2.vrf[st.1.1.1.2.next]?).getD fun _ => (0, 0)

/-- **The extraction game with extracted keys at signing round 1.** -/
noncomputable def extImplK :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inl (.sign1 m)) => fun st => do
    let w ← (sign1K S h (nextKeys st) m).run st.1.1
    pure (w.1, ((w.2, ⟨st.1.2.badP, st.1.2.steps + 1⟩), st.2))
  | t => extImpl S h hg A Q N t

/-! ## Correct keys give the simulator's signing round 1 -/

/-- The recorded keys are correct for every usable tuple. -/
def KeysOk (st : EState d π F G Ctx M) : Prop :=
  st.2.vrf.length = st.1.1.1.2.slots.length ∧
    ∀ n (hn : n < st.2.vrf.length) (hn' : n < st.1.1.1.2.slots.length) i, i ≠ h →
      (st.2.vrf[n] i).1 • S.g = (st.1.1.1.2.slots[n].pub i).A ∧
      (st.2.vrf[n] i).2 • S.g = (st.1.1.1.2.slots[n].pub i).B

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [SampleableType F] in
theorem rhoK_eq_magicRho {ks : Fin (d + 1) → F × F} {sl : Slot d F G}
    (hks : ∀ i, i ≠ h → (ks i).1 • S.g = (sl.pub i).A ∧ (ks i).2 • S.g = (sl.pub i).B) (hρ : F) :
    rhoK h ks sl hρ = magicRho S h hg sl hρ := by
  funext i
  unfold rhoK magicRho
  split_ifs with hi
  · rfl
  · obtain ⟨ha, hb⟩ := hks i hi
    rw [← ha, ← hb, hg.dlog_smul, hg.dlog_smul]

/-- Signing round 1 with correct keys is the simulator's round 1. -/
theorem sign1K_run_eq (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M)
    (hks : ∀ sl, x.1.2.slots[x.1.2.next]? = some sl →
      ∀ i, i ≠ h → (ks i).1 • S.g = (sl.pub i).A ∧ (ks i).2 • S.g = (sl.pub i).B) :
    (sign1K S h ks m).run x = (simImpl S h hg (.inr (.sign1 m))).run x := by
  rw [simImpl, hybridImpl_run_sign1, progSign1, sign1With_run]
  change (if x.1.2.ready then _ else _) = _
  split_ifs with hr
  · cases hsl : x.1.2.slots[x.1.2.next]? with
    | none => rfl
    | some sl =>
      have e : sessPtK (π := π) (Ctx := Ctx) h x.1.2.Y m ks sl = sessPt S h hg x.1.2.Y m sl := by
        funext hρ
        simp only [sessPtK, sessPt, rhoK_eq_magicRho S h hg (hks sl hsl)]
      dsimp only
      rw [e]
  · rfl

/-! ## Steps append matching tuples and keys -/

/-- What a step of the extraction game does to the tuples and the recorded keys: either the
extraction fails, or matching tuples and keys are appended. -/
def StepKeys (st z : EState d π F G Ctx M) : Prop :=
  z.2.fail = true ∨ ∃ X Y, z.1.1.1.2.slots = st.1.1.1.2.slots ++ X ∧ z.2.vrf = st.2.vrf ++ Y ∧
    X.length = Y.length ∧ ∀ n (hn : n < Y.length) (hn' : n < X.length) i, i ≠ h →
      (Y[n] i).1 • S.g = (X[n].pub i).A ∧ (Y[n] i).2 • S.g = (X[n].pub i).B

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem stepKeys_same {st z : EState d π F G Ctx M}
    (hs : z.1.1.1.2.slots = st.1.1.1.2.slots) (hv : z.2.vrf = st.2.vrf) : StepKeys S h st z :=
  Or.inr ⟨[], [], by simp [hs], by simp [hv], rfl, fun n hn => by simp at hn⟩

theorem ext_step_keys (t : (SpecB d π F G Ctx M A.St).Domain) (st : EState d π F G Ctx M) :
    ∀ z ∈ support ((extImpl S h hg A Q N t).run st),
      (st.2.fail = true → z.2.2.fail = true) ∧ StepKeys S h st z.2 := by
  intro z hz
  -- a lifted simulator step
  have lifted : ∀ (m : StateT (XState d π F G Ctx M) ProbComp ((SpecB d π F G Ctx M A.St).Range t)),
      (∀ x, ∀ w ∈ support (m.run x), w.2.1.2.slots = x.1.2.slots) →
      z ∈ support ((liftExt (liftAux m)).run st) →
      (st.2.fail = true → z.2.2.fail = true) ∧ StepKeys S h st z.2 := by
    intro m hm hz'
    simp only [liftExt, liftAux, StateT.run, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz'
    obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hz'
    exact ⟨id, stepKeys_same S h (hm _ _ hw') rfl⟩
  rcases t with x | q | (_ | σ)
  · rw [show extImpl S h hg A Q N (.inl x) = liftExt (liftAux (simImpl S h hg (.inl x))) from rfl]
      at hz
    exact lifted _ (fun y w hw => simImpl_slots S h hg (.inl x) trivial y w hw) hz
  · by_cases hq : Standalone q
    · rw [show (extImpl S h hg A Q N (.inr (.inl q))).run st =
        (failExt (liftExt (simPImpl S h hg A (.inr (.inl q))))).run st by
          simp [extImpl, hq]] at hz
      simp only [failExt, StateT.run, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact ⟨fun _ => rfl, Or.inl rfl⟩
    · rw [show (extImpl S h hg A Q N (.inr (.inl q))).run st =
        (liftExt (liftAux (simImpl S h hg (.inr q)))).run st by simp [extImpl, hq]; rfl] at hz
      have hn : NotPrep3 (Sum.inr q : (Spec d π F G Ctx M).Domain) := by
        cases q <;> first | exact trivial | exact absurd trivial hq
      exact lifted _ (fun y w hw => simImpl_slots S h hg (.inr q) hn y w hw) hz
  · rw [extImpl_kg_run] at hz
    split_ifs at hz with hr
    · rw [show simPImpl S h hg A (.inr (.inr .kg)) =
        liftAux (simulateQ (simImpl S h hg) A.kgSeg) from rfl] at hz
      exact lifted _ (fun y w hw => kgSeg_slots S h hg A y w hw) hz
    · simp only [extKG, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨a, _, k, _, zc, _, x, _, rfl⟩ := hz
      refine ⟨fun hf => ?_, stepKeys_same S h ?_ ?_⟩
      · split_ifs <;> simp [hf]
      · simp only [kgUpd, kgHs]; split_ifs <;> rfl
      · split_ifs <;> rfl
  · rw [extImpl_prep_run] at hz
    split_ifs at hz with hr
    · simp only [extPrep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨r, _, cb, _, Kh, _, μ, _, x, hx, rfl⟩ := hz
      refine ⟨fun hf => by simp [hf], ?_⟩
      cases hok : x.1.1.ok
      · exact stepKeys_same S h (by simp [prepUpd, hok]) (by simp)
      · cases hsec : x.2 with
        | none => exact Or.inl (by simp)
        | some sec =>
          right
          refine ⟨List.ofFn (fun j : Fin π => (⟨simSec r cb j, fun i => if i = h then
              simPub S st.1.1.1.2.Yh r cb j else (x.1.1.LJ i).1 j⟩ : Slot d F G)),
            List.ofFn (fun j : Fin π => fun i => sec i j), by simp [prepUpd, hok],
            by simp, by simp, fun n hn hn' i hi => ?_⟩
          simp only [List.getElem_ofFn, hi, ite_false]
          simp only [prepExtract, mem_support_bind_iff, support_map, Set.mem_image, support_pure,
            Set.mem_singleton_iff] at hx
          obtain ⟨u, _, z, _, es, _, rfl⟩ := hx
          exact prepSecrets_spec S h A hsec i hi _
    · rw [show simPImpl S h hg A (.inr (.inr (.prep σ))) = fun st =>
        if st.1.1.2.ready then progBlock S h A σ st
        else (liftAux (simulateQ (simImpl S h hg) (A.prepSeg σ))).run st from rfl] at hz
      simp only [liftExt, StateT.run, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [ite_eq_right hr] at hw
      simp only [liftAux, StateT.run, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨id, stepKeys_same S h
        (prepSeg_slots_notReady S h hg A σ _ (by simpa using hr) w' hw') rfl⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem keysOk_of_append {st z : EState d π F G Ctx M} {X : List (Slot d F G)}
    {Y : List (Fin (d + 1) → F × F)} (hs : z.1.1.1.2.slots = st.1.1.1.2.slots ++ X)
    (hv : z.2.vrf = st.2.vrf ++ Y) (hXY : X.length = Y.length) (hz : KeysOk S h z) :
    KeysOk S h st := by
  obtain ⟨hlen, hm⟩ := hz
  rw [hs, hv] at hlen
  simp only [List.length_append] at hlen
  refine ⟨by omega, fun n hn hn' i hi => ?_⟩
  have h1 : n < z.2.vrf.length := by rw [hv]; simp; omega
  have h2 : n < z.1.1.1.2.slots.length := by rw [hs]; simp; omega
  have := hm n h1 h2 i hi
  have e1 : z.2.vrf[n] = st.2.vrf[n] := by simp [hv, List.getElem_append_left hn]
  have e2 : z.1.1.1.2.slots[n] = st.1.1.1.2.slots[n] := by
    simp [hs, List.getElem_append_left hn']
  rwa [e1, e2] at this

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem keysOk_append {st z : EState d π F G Ctx M} {X : List (Slot d F G)}
    {Y : List (Fin (d + 1) → F × F)} (hs : z.1.1.1.2.slots = st.1.1.1.2.slots ++ X)
    (hv : z.2.vrf = st.2.vrf ++ Y) (hXY : X.length = Y.length)
    (hm : ∀ n (hn : n < Y.length) (hn' : n < X.length) i, i ≠ h →
      (Y[n] i).1 • S.g = (X[n].pub i).A ∧ (Y[n] i).2 • S.g = (X[n].pub i).B)
    (hst : KeysOk S h st) : KeysOk S h z := by
  obtain ⟨hlen, hm'⟩ := hst
  refine ⟨by rw [hs, hv]; simp [hlen, hXY], fun n hn hn' i hi => ?_⟩
  rw [hv] at hn; rw [hs] at hn'
  simp only [List.length_append] at hn hn'
  by_cases hlt : n < st.2.vrf.length
  · have := hm' n hlt (by omega) i hi
    have e1 : z.2.vrf[n] = st.2.vrf[n] := by simp [hv, List.getElem_append_left hlt]
    have e2 : z.1.1.1.2.slots[n] = st.1.1.1.2.slots[n] := by
      simp [hs, List.getElem_append_left (show n < st.1.1.1.2.slots.length by omega)]
    rw [e1, e2]; exact this
  · have := hm (n - st.2.vrf.length) (by omega) (by omega) i hi
    have e1 : z.2.vrf[n] = Y[n - st.2.vrf.length] := by
      simp [hv, List.getElem_append_right (show st.2.vrf.length ≤ n by omega)]
    have e2 : z.1.1.1.2.slots[n] = X[n - st.2.vrf.length] := by
      simp only [hs, List.getElem_append_right (show st.1.1.1.2.slots.length ≤ n by omega)]
      congr 1; omega
    rw [e1, e2]; exact this

/-! ## The two extraction games agree until a failure -/

/-- The bad event of the key substitution: a failed extraction or incorrect recorded keys. -/
def KBad (st : EState d π F G Ctx M) : Prop := st.2.fail = true ∨ ¬KeysOk S h st

theorem ext_preserves_kbad :
    QueryImpl.PreservesInv (extImpl S h hg A Q N) (KBad S h) := by
  intro t st hb z hz
  obtain ⟨hf, hk⟩ := ext_step_keys S h hg A Q N t st z hz
  rcases hb with hb | hb
  · exact Or.inl (hf hb)
  · rcases hk with hk | ⟨X, Y, hs, hv, hXY, -⟩
    · exact Or.inl hk
    · exact Or.inr fun hz' => hb (keysOk_of_append S h hs hv hXY hz')

theorem ext_preserves_ok :
    QueryImpl.PreservesInv (extImpl S h hg A Q N) (fun st => st.2.fail = true ∨ KeysOk S h st) := by
  intro t st hb z hz
  obtain ⟨hf, hk⟩ := ext_step_keys S h hg A Q N t st z hz
  rcases hb with hb | hb
  · exact Or.inl (hf hb)
  · rcases hk with hk | ⟨X, Y, hs, hv, hXY, hm⟩
    · exact Or.inl hk
    · exact Or.inr (keysOk_append S h hs hv hXY hm hb)

/-- **The two extraction games agree until a failure.** -/
theorem ext_agree_extK :
    QueryImpl.AgreeUntilBad (extImpl S h hg A Q N) (extImplK S h hg A Q N) (KBad S h) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq fun t st hb => ?_
  rcases t with x | q | b
  · rfl
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      have hok : KeysOk S h st := by
        unfold KBad at hb; push Not at hb; exact hb.2
      have hks : ∀ sl, st.1.1.1.2.slots[st.1.1.1.2.next]? = some sl →
          ∀ i, i ≠ h → (nextKeys st i).1 • S.g = (sl.pub i).A ∧
            (nextKeys st i).2 • S.g = (sl.pub i).B := by
        intro sl hsl i hi
        obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.1 hsl
        have hn' : st.1.1.1.2.next < st.2.vrf.length := by rw [hok.1]; exact hn
        have := hok.2 _ hn' hn i hi
        simp only [nextKeys, List.getElem?_eq_getElem hn', Option.getD_some]
        rw [← he]; exact this
      change (liftExt (liftAux (simImpl S h hg (.inr (.sign1 m))))).run st = _
      simp only [liftExt, liftAux, StateT.run, bind_assoc, pure_bind]
      change _ = (do
        let w ← (sign1K S h (nextKeys st) m).run st.1.1
        pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2)))
      rw [sign1K_run_eq S h hg _ m _ hks]
      rfl
    · push Not at hq
      cases q <;> first | rfl | exact absurd rfl (hq _)
  · rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem keysOk_init : KeysOk S h (EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx)
    (M := M)) := ⟨rfl, fun n hn => by simp [EState.init, ExtRec.init] at hn⟩

/-- **Substituting the extracted keys costs at most the extraction failure.** -/
theorem ext_le_extK {α : Type} (oa : OracleComp (SpecB d π F G Ctx M A.St) α)
    (P : α × EState d π F G Ctx M → Prop) :
    Pr{let z ← (simulateQ (extImpl S h hg A Q N) oa).run EState.init}[P z] ≤
      Pr{let z ← (simulateQ (extImplK S h hg A Q N) oa).run EState.init}[P z] +
        Pr{let z ← (simulateQ (extImpl S h hg A Q N) oa).run EState.init}[z.2.2.fail = true] := by
  refine ((ext_agree_extK S h hg A Q N).prEvent_simulateQ_run_le_add_bad_left
    (ext_preserves_kbad S h hg A Q N) oa EState.init P).trans (add_le_add le_rfl ?_)
  refine prEvent_mono_of_support _ _ _ fun z hz hb => ?_
  have hinv := OracleComp.simulateQ_run_preservesInv (extImpl S h hg A Q N)
    (fun st => st.2.fail = true ∨ KeysOk S h st) (ext_preserves_ok S h hg A Q N) oa EState.init
    (Or.inr (keysOk_init S h)) z hz
  rcases hb with hb | hb
  · exact hb
  · exact hinv.resolve_right hb

end Frost.ROM.Interactive
