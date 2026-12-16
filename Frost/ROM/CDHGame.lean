import Frost.ROM.Theorem1
import Frost.ROM.StopCouple

/-!
  # The CDH reduction's games (R6)

  The honest tuple that becomes slot `k` is embedded with secrets shifted by `(u, v)`. `subK`
  subtracts the shift from slot `k`'s secrets; honest steps that do not read slot `k`'s secrets
  commute with it (`Comm`).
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

/-- Shift a slot's secrets `(a, e)` down by `(u, v)`. -/
def shiftSl (u v : F) (sl : Slot d F G) : Slot d F G :=
  { sl with sec := { sl.sec with a := sl.sec.a - u, e := sl.sec.e - v } }

/-- Shift the secrets of slot `k`. -/
def subK (k : ℕ) (u v : F) (hs : HState d π F G M) : HState d π F G M :=
  { hs with slots := hs.slots.modify k (shiftSl u v) }

/-- Shift the secrets of slot `k` in a simulator state. -/
def subX (k : ℕ) (u v : F) (x : XState d π F G Ctx M) : XState d π F G Ctx M :=
  ((x.1.1, subK k u v x.1.2), x.2)

/-- Shift the secrets of slot `k` in an extraction-game state. -/
def subE (k : ℕ) (u v : F) (st : EState d π F G Ctx M) : EState d π F G Ctx M :=
  ((subX k u v st.1.1, st.1.2), st.2)

/-- A program commutes with the shift. -/
def Comm {α : Type} (k : ℕ) (u v : F)
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (hs : HState d π F G M) : Prop :=
  p (subK k u v hs) = Prod.map id (subK k u v) <$> p hs

omit [AddCommGroup G] [Module F G] [Inhabited F] in
theorem progStep_comm {α : Type} {k : ℕ} {u v : F}
    {p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)}
    (x : XState d π F G Ctx M) (hp : Comm k u v p x.1.2) :
    progStep p (subX k u v x) = (fun z => (z.1, subX k u v z.2)) <$> progStep p x := by
  simp only [progStep, subX]
  rw [hp, simulateQ_map, StateT.run_map]
  simp only [map_bind, map_pure, bind_map_left, Prod.map_fst, Prod.map_snd, id_eq]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem comm_ro (k : ℕ) (u v : F) (x : HDom d π F G Ctx M) (hs : HState d π F G M) :
    Comm k u v (fun hs => (fun c => (c, hs)) <$> ro (π := π) (Ctx := Ctx) (M := M) x) hs := by
  simp [Comm, Functor.map_map]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
/-- The slots of the shifted state `subK k u v hs`: slot `k` is shifted by `shiftSl u v`, the
other slots are unchanged. -/
theorem subK_slots (k : ℕ) (u v : F) (hs : HState d π F G M) :
    (subK k u v hs).slots = hs.slots.modify k (shiftSl u v) := rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem subK_with (k : ℕ) (u v : F) (hs : HState d π F G M) :
    subK k u v hs = { hs with slots := hs.slots.modify k (shiftSl u v) } := rfl

omit [DecidableEq Ctx] [Inhabited F] in
theorem comm_kg3 (k : ℕ) (u v : F) (sh : Fin (d + 1) → F) (hs : HState d π F G M) :
    Comm (Ctx := Ctx) k u v (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.kg3 sh)) hs := by
  simp only [Comm, progWith, realProg]
  rw [show (subK k u v hs).ready = hs.ready from rfl]
  split_ifs
  · simp
  · simp only [kg3Prog, map_pure, Prod.map_apply, id_eq]
    rw [show (subK k u v hs).bcast = hs.bcast from rfl, show (subK k u v hs).coeffs =
        hs.coeffs from rfl]
    congr 2
    split_ifs <;> rfl

omit [DecidableEq Ctx] [Inhabited F] in
theorem comm_final (k : ℕ) (u v : F) (m : M) (R : G) (z : F) (hs : HState d π F G M) :
    Comm (Ctx := Ctx) k u v
        (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.final m R z)) hs := by
  simp only [Comm, progWith, realProg, finalProg]
  rw [show (subK k u v hs).ready = hs.ready from rfl, show (subK k u v hs).signed =
      hs.signed from rfl,
    show (subK k u v hs).Y = hs.Y from rfl]
  split_ifs
  · simp
  · simp

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G]
  [SampleableType F] [Inhabited F] in
theorem sessionSlot_subK (k : ℕ) (u v : F) (hs : HState d π F G M) (sid : ℕ)
    (hk : ∀ ss, hs.sessions[sid]? = some ss → ss.slot ≠ k) :
    sessionSlot (subK k u v hs) sid = sessionSlot hs sid := by
  classical
  unfold sessionSlot
  rw [show (subK k u v hs).sessions = hs.sessions from rfl]
  cases hss : hs.sessions[sid]? with
  | none => rfl
  | some ss =>
    simp only [Option.bind_some]
    rw [subK_slots, List.getElem?_modify]
    have hne : ¬k = ss.slot := fun e => hk ss hss e.symm
    simp [hne]

omit [DecidableEq Ctx] [Inhabited F] in
theorem comm_sign2 (k : ℕ) (u v : F) (sid : ℕ) (ρ : Fin (d + 1) → F) (hs : HState d π F G M)
    (hk : ∀ ss, hs.sessions[sid]? = some ss → ss.slot ≠ k) :
    Comm (Ctx := Ctx) k u v
        (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.sign2 sid ρ)) hs := by
  simp only [Comm, progWith]
  rw [show (subK k u v hs).ready = hs.ready from rfl]
  split_ifs
  · simp only [simSign2Prog]
    rw [sessionSlot_subK k u v hs sid hk, show (subK k u v hs).Y = hs.Y from rfl]
    cases sessionSlot hs sid with
    | none => simp
    | some x =>
      obtain ⟨ss, sl⟩ := x
      simp only
      split_ifs
      · simp [closeSession, subK]
      · simp [closeSession, subK]
      · simp
  · simp

omit [Inhabited F] in
theorem sign1K_comm (k : ℕ) (u v : F) (ks : Fin (d + 1) → F × F) (m : M)
    (x : XState d π F G Ctx M) (hk : x.1.2.next ≠ k) :
    (sign1K (π := π) (Ctx := Ctx) S h ks m).run (subX k u v x) =
      (fun z => (z.1, subX k u v z.2)) <$> (sign1K S h ks m).run x := by
  change sign1K S h ks m (subX k u v x) = _ <$> sign1K S h ks m x
  have hsl : (subX k u v x).1.2.slots[(subX k u v x).1.2.next]? = x.1.2.slots[x.1.2.next]? := by
    simp only [subX, subK_slots, List.getElem?_modify]
    rw [show (subK k u v x.1.2).next = x.1.2.next from rfl]
    have : ¬k = x.1.2.next := fun e => hk e.symm
    simp [this]
  unfold sign1K
  rw [show (subX k u v x).1.2.ready = x.1.2.ready from rfl, hsl]
  split_ifs
  · cases x.1.2.slots[x.1.2.next]? with
    | none => simp [subX]
    | some sl =>
      simp only [map_bind]
      refine bind_congr fun z => ?_
      rw [show (subX k u v x).2 = x.2 from rfl, show (subX k u v x).1.2.Y = x.1.2.Y from rfl]
      by_cases hcol : Collides z.2 x.2 (sessPtK (π := π) (Ctx := Ctx) h x.1.2.Y m ks sl z.1)
      · simp [hcol, subX, subK]
      · simp [hcol, subX, subK]
  · simp [subX]

/-- The steps of a segment on which the simulator commutes with the shift. -/
def SegOk (x : XState d π F G Ctx M) (t : (Spec d π F G Ctx M).Domain) : Prop :=
  match t with
  | .inl _ => True
  | .inr .kg1 => x.1.2.ready = true
  | .inr (.kg2 _) => x.1.2.ready = true
  | .inr .prep1 => x.1.2.ready = false
  | .inr (.prep2 _) => x.1.2.ready = false
  | .inr (.prep3 _) => x.1.2.ready = false
  | _ => False

omit [Inhabited F] in
theorem simImpl_comm_seg (k : ℕ) (u v : F) (t : (Spec d π F G Ctx M).Domain)
    (x : XState d π F G Ctx M) (ht : SegOk x t) :
    (simImpl S h hg t).run (subX k u v x) =
      (fun z => (z.1, subX k u v z.2)) <$> (simImpl S h hg t).run x ∧
    ∀ z ∈ support ((simImpl S h hg t).run x), z.2.1.2.ready = x.1.2.ready := by
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl, hybridImpl_run_inl]
    refine ⟨progStep_comm x (comm_ro k u v y _), fun z hz => ?_⟩
    obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨c, -, rfl⟩ := hw
    rw [e1]
  · cases q with
    | kg1 =>
      simp only [SegOk] at ht
      rw [simImpl, hybridImpl_run_inr _ _ _ (by simp), hybridImpl_run_inr _ _ _ (by simp)]
      have hp : Comm (Ctx := Ctx) k u v (progWith S h (simPrep1Prog S) (simSign2Prog S h) .kg1)
          x.1.2 := by
        simp only [Comm, progWith, realProg]
        rw [show (subK k u v x.1.2).ready = x.1.2.ready from rfl, ht]; simp
      refine ⟨progStep_comm x hp, fun z hz => ?_⟩
      obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
      simp only [progWith, realProg, ht, ite_true, support_pure, Set.mem_singleton_iff] at hw
      rw [e1, hw]
    | kg2 bc =>
      simp only [SegOk] at ht
      rw [simImpl, hybridImpl_run_inr _ _ _ (by simp), hybridImpl_run_inr _ _ _ (by simp)]
      have hp : Comm (Ctx := Ctx) k u v (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.kg2 bc))
          x.1.2 := by
        simp only [Comm, progWith, realProg]
        rw [show (subK k u v x.1.2).ready = x.1.2.ready from rfl, ht]; simp
      refine ⟨progStep_comm x hp, fun z hz => ?_⟩
      obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
      simp only [progWith, realProg, ht, ite_true, support_pure, Set.mem_singleton_iff] at hw
      rw [e1, hw]
    | prep1 =>
      simp only [SegOk] at ht
      rw [simImpl, hybridImpl_run_inr _ _ _ (by simp), hybridImpl_run_inr _ _ _ (by simp)]
      have hp : Comm (Ctx := Ctx) k u v (progWith S h (simPrep1Prog S) (simSign2Prog S h) .prep1)
          x.1.2 := by
        simp only [Comm, progWith]
        rw [show (subK k u v x.1.2).ready = x.1.2.ready from rfl, ht]; simp
      refine ⟨progStep_comm x hp, fun z hz => ?_⟩
      obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
      simp only [progWith, ht, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      rw [e1, hw]
    | prep2 Ks =>
      simp only [SegOk] at ht
      rw [simImpl, hybridImpl_run_inr _ _ _ (by simp), hybridImpl_run_inr _ _ _ (by simp)]
      have hp : Comm (Ctx := Ctx) k u v
          (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.prep2 Ks))
          x.1.2 := by
        simp only [Comm, progWith, realProg]
        rw [show (subK k u v x.1.2).ready = x.1.2.ready from rfl, ht]; simp
      refine ⟨progStep_comm x hp, fun z hz => ?_⟩
      obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
      simp only [progWith, realProg, ht, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      rw [e1, hw]
    | prep3 LJ =>
      simp only [SegOk] at ht
      rw [simImpl, hybridImpl_run_inr _ _ _ (by simp), hybridImpl_run_inr _ _ _ (by simp)]
      have hp : Comm (Ctx := Ctx) k u v
          (progWith S h (simPrep1Prog S) (simSign2Prog S h) (.prep3 LJ))
          x.1.2 := by
        simp only [Comm, progWith, realProg]
        rw [show (subK k u v x.1.2).ready = x.1.2.ready from rfl, ht]; simp
      refine ⟨progStep_comm x hp, fun z hz => ?_⟩
      obtain ⟨w, hw, e1, -⟩ := Frost.ROM.Interactive.progStep_supp _ x z hz
      simp only [progWith, realProg, ht, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      rw [e1, hw]
    | kg3 sh => exact absurd ht (by simp [SegOk])
    | sign1 m => exact absurd ht (by simp [SegOk])
    | sign2 sid ρ => exact absurd ht (by simp [SegOk])
    | final m R z => exact absurd ht (by simp [SegOk])

theorem simulateQ_run_comm {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (f : σ → σ) (J : σ → Prop) (QOk : ι → Prop)
    [DecidablePred QOk]
    (hstep : ∀ t, QOk t → ∀ s, J s →
      (impl t).run (f s) = (fun z => (z.1, f z.2)) <$> (impl t).run s ∧
        ∀ z ∈ support ((impl t).run s), J z.2)
    {α : Type} (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP (fun t => ¬QOk t) 0) :
    ∀ s, J s → (simulateQ impl oa).run (f s) =ᵈ
      (fun z => (z.1, f z.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _; simp
  | query_bind t k ih =>
    intro s hs
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : QOk t := by by_contra ht; simp [ht] at hoa
    simp only [ht, not_true_eq_false, ite_false] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    obtain ⟨e, hJ⟩ := hstep t ht s hs
    rw [e, bind_map_left, map_bind]
    let : MeasurableSpace (α × σ) := ⊤
    exact EvalDistEq.of_evalDist_eq (evalDist_bind_congr_of_support _ _ _ fun q hq =>
      (ih q.1 (hoa.2 q.1) q.2 (hJ q hq)).evalDist_eq)

/-- The queries of the KeyGen segment. -/
def KgSegQ : (Spec d π F G Ctx M).Domain → Prop
  | .inl _ => True
  | .inr .kg1 => True
  | .inr (.kg2 _) => True
  | _ => False

/-- The queries of a batch segment. -/
def PrepSegQ : (Spec d π F G Ctx M).Domain → Prop
  | .inl _ => True
  | .inr .prep1 => True
  | .inr (.prep2 _) => True
  | .inr (.prep3 _) => True
  | _ => False

instance : DecidablePred (KgSegQ (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by
    rcases t with _ | q
    · exact isTrue trivial
    · cases q <;> simp only [KgSegQ] <;> infer_instance

instance : DecidablePred (PrepSegQ (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by
    rcases t with _ | q
    · exact isTrue trivial
    · cases q <;> simp only [PrepSegQ] <;> infer_instance

omit [Inhabited F] in
theorem kgSeg_comm (k : ℕ) (u v : F) (x : XState d π F G Ctx M) (hr : x.1.2.ready = true) :
    (simulateQ (simImpl S h hg) A.kgSeg).run (subX k u v x) =ᵈ
      (fun z => (z.1, subX k u v z.2)) <$> (simulateQ (simImpl S h hg) A.kgSeg).run x := by
  refine simulateQ_run_comm _ _ (fun y => y.1.2.ready = true) KgSegQ (fun t ht y hy => ?_) _ ?_ x hr
  · have hok : SegOk y t := by
      rcases t with _ | q
      · trivial
      · cases q <;> simp_all [KgSegQ, SegOk]
    obtain ⟨e, hr'⟩ := simImpl_comm_seg S h hg k u v t y hok
    exact ⟨e, fun z hz => (hr' z hz).trans hy⟩
  · unfold Forger.kgSeg
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KgSegQ]))
      fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
        (isQueryBoundP_liftH _ _ (by simp [KgSegQ])) fun _ _ =>
          (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [KgSegQ]))
            fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono (by omega)

omit [Inhabited F] in
theorem prepSeg_comm (k : ℕ) (u v : F) (σ : A.St) (x : XState d π F G Ctx M)
    (hr : x.1.2.ready = false) :
    (simulateQ (simImpl S h hg) (A.prepSeg σ)).run (subX k u v x) =ᵈ
      (fun z => (z.1, subX k u v z.2)) <$> (simulateQ (simImpl S h hg) (A.prepSeg σ)).run x := by
  refine simulateQ_run_comm _ _ (fun y => y.1.2.ready = false) PrepSegQ (fun t ht y hy => ?_) _ ?_ x
    hr
  · have hok : SegOk y t := by
      rcases t with _ | q
      · trivial
      · cases q <;> simp_all [PrepSegQ, SegOk]
    obtain ⟨e, hr'⟩ := simImpl_comm_seg S h hg k u v t y hok
    exact ⟨e, fun z hz => (hr' z hz).trans hy⟩
  · unfold Forger.prepSeg
    refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [PrepSegQ]))
      fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
        (isQueryBoundP_liftH _ _ (by simp [PrepSegQ])) fun _ _ =>
          (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [PrepSegQ]))
            fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
              (isQueryBoundP_liftH _ _ (by simp [PrepSegQ])) fun _ _ =>
                (isQueryBoundP_bind (n := 0) (m := 0)
                  (isQueryBoundP_gq _ _ (by simp [PrepSegQ])) fun _ _ =>
                    isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
                      (by omega)).mono (by omega)).mono (by omega)

theorem extKGW_comm (k : ℕ) (u v : F) (st : EState d π F G Ctx M) :
    extKGW S h A Q N (subE k u v st) = (fun z => (z.1, subE k u v z.2)) <$>
        extKGW S h A Q N st := by
  simp only [extKGW, kgFromView, map_bind, map_pure]
  refine bind_congr fun x => bind_congr fun v' => bind_congr fun r => ?_
  simp only [kgFinishW, subE, subX, subK, kgUpd, forgetH, kgHs]
  by_cases h1 : r.1.1.2.2 = true <;> by_cases h2 : st.2.kgDone = true <;> simp [h1, h2]

/-! ## Embedding the challenge into the batch that produces slot `k` -/

/-- The position of slot `k` in the next batch, if the next batch produces it. -/
def embIdx (k : ℕ) (hs : HState d π F G M) : Option (Fin π) :=
  if hk : hs.slots.length ≤ k ∧ k < hs.slots.length + π then
    some ⟨k - hs.slots.length, by omega⟩
  else none

/-- Shift tuple `j`'s `(e, a)` by `(v, u)`. -/
def embedR (u v : F) (j : Fin π) (r : Fin π → F × F × F × F) : Fin π → F × F × F × F :=
  Function.update r j ((r j).1, (r j).2.1 + v, (r j).2.2.1 + u, (r j).2.2.2)

/-- The honest values of the next batch, shifted at slot `k`'s position. -/
def embedAt (u v : F) (k : ℕ) (hs : HState d π F G M) (r : Fin π → F × F × F × F) :
    Fin π → F × F × F × F :=
  match embIdx k hs with
  | some j => embedR u v j r
  | none => r

omit [DecidableEq F] [SampleableType F] [Inhabited F] in
theorem embedR_bijective (u v : F) (j : Fin π) : Function.Bijective (embedR u v j) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨embedR (-u) (-v) j, fun r => ?_, fun r => ?_⟩ <;>
  · funext i
    by_cases hij : i = j
    · subst hij; simp [embedR]
    · simp [embedR, Function.update_of_ne hij]

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
  [SampleableType F] [Inhabited F] in
/-- `embedAt u v k hs` is a bijection on the honest values of a batch: it shifts one tuple by
fixed amounts, or is the identity. With `extPrepF_bij`, embedding the shift does not change the
batch's distribution. -/
theorem embedAt_bijective (u v : F) (k : ℕ) (hs : HState d π F G M) :
    Function.Bijective (embedAt u v k hs) := by
  classical
  unfold embedAt
  split
  · exact embedR_bijective u v _
  · exact Function.bijective_id

/-- The reduction's public batch: slot `k`'s `(E, A)` shifted by `(V, U)`. -/
def simPubU (U V : G) (k : ℕ) (hs : HState d π F G M) (r : Fin π → F × F × F × F)
    (cb : Fin π → F) : Fin π → PubTuple G := fun j' =>
  match embIdx k hs with
  | some j => if j' = j then ⟨(r j).1 • S.g - cb j • hs.Yh, (r j).2.1 • S.g + V,
      (r j).2.2.1 • S.g + U, (r j).2.2.2 • S.g⟩ else simPub S hs.Yh r cb j'
  | none => simPub S hs.Yh r cb j'

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem simPubU_eq (u v : F) (k : ℕ) (hs : HState d π F G M) (r : Fin π → F × F × F × F)
    (cb : Fin π → F) :
    simPubU S (u • S.g) (v • S.g) k hs r cb = simPub S hs.Yh (embedAt u v k hs r) cb := by
  funext j'
  unfold simPubU embedAt
  split
  · rename_i j _
    by_cases hj : j' = j
    · subst hj; simp [simPub, embedR, add_smul]
    · simp [hj, simPub, embedR]
  · rfl

theorem modify_append {α : Type} (l₁ l₂ : List α) (k : ℕ) (f : α → α) :
    (l₁ ++ l₂).modify k f =
      if k < l₁.length then l₁.modify k f ++ l₂ else l₁ ++ l₂.modify (k - l₁.length) f := by
  refine List.ext_getElem? fun i => ?_
  by_cases hk : k < l₁.length
  · rw [ite_eq_left hk]
    by_cases hi : i < l₁.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_modify,
        List.getElem?_modify, List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_modify,
        List.getElem?_append_right (by omega)]
      have : k ≠ i := by omega
      simp [this]
  · rw [ite_eq_right hk]
    by_cases hi : i < l₁.length
    · rw [List.getElem?_append_left hi, List.getElem?_modify, List.getElem?_append_left hi]
      have : k ≠ i := by omega
      simp [this]
    · rw [List.getElem?_append_right (by omega), List.getElem?_modify,
        List.getElem?_append_right (by omega), List.getElem?_modify]
      by_cases hki : k = i
      · subst hki; simp
      · have : k - l₁.length ≠ i - l₁.length := by omega
        simp [hki, this]

theorem modify_of_le {α : Type} (l : List α) (k : ℕ) (f : α → α) (hk : l.length ≤ k) :
    l.modify k f = l := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_modify]
  by_cases hki : k = i
  · subst hki; simp [List.getElem?_eq_none hk]
  · simp [hki]

theorem modify_ofFn' {α : Type} {n : ℕ} (g : Fin n → α) (i : ℕ) (f : α → α) :
    (List.ofFn g).modify i f = List.ofFn (fun j' => if (j' : ℕ) = i then f (g j') else g j') := by
  refine List.ext_getElem? fun i' => ?_
  rw [List.getElem?_modify]
  by_cases hi : i' < n
  · simp only [List.getElem?_ofFn, hi, dite_true]
    by_cases hij : i = i'
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · simp [hi]

theorem modify_ofFn {α : Type} {n : ℕ} (g : Fin n → α) (j : Fin n) (f : α → α) :
    (List.ofFn g).modify j f = List.ofFn (fun j' => if j' = j then f (g j) else g j') := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_modify]
  by_cases hi : i < n
  · simp only [List.getElem?_ofFn, hi, dite_true]
    by_cases hij : (j : ℕ) = i
    · have : (⟨i, hi⟩ : Fin n) = j := Fin.ext hij.symm
      simp [hij, this]
    · have : (⟨i, hi⟩ : Fin n) ≠ j := fun e => hij (by rw [← e])
      simp [hij, this]
  · simp [hi]

/-- The batch finish from explicit honest secrets and public tuples. -/
def prepFinishG (st : EState d π F G Ctx M) (sec : Fin π → NonceSecrets F)
    (hpub : Fin π → PubTuple G)
    (x : PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) :
    (A.St × Bool) × EState d π F G Ctx M :=
  ((x.1.1.σ, x.1.1.ok), ((((x.1.2.1, prepUpd h A st.1.1.1.2 sec hpub x.1.1), st.1.1.2),
      ⟨st.1.2.badP || !x.1.1.fresh, st.1.2.steps + 1⟩),
    { st.2 with
      vrf := (if x.1.1.ok then st.2.vrf ++ List.ofFn (fun j : Fin π => fun i =>
        (x.2.getD fun _ _ => (0, 0)) i j) else st.2.vrf)
      fail := st.2.fail || (x.1.1.ok && x.2.isNone) }))

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem prepFinish_eq_G (st : EState d π F G Ctx M) (r : Fin π → F × F × F × F) (cb : Fin π → F)
    (x : PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) :
    prepFinish S h A st r cb x = prepFinishG h A st (simSec r cb) (simPub S st.1.1.1.2.Yh r cb) x :=
        rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [SampleableType F]
  [Inhabited F] in
theorem shiftSl_simSec (u v : F) (j : Fin π) (r : Fin π → F × F × F × F) (cb : Fin π → F)
    (pub : Fin (d + 1) → PubTuple G) :
    shiftSl u v (⟨simSec (embedR u v j r) cb j, pub⟩ : Slot d F G) = ⟨simSec r cb j, pub⟩ := by
  simp [shiftSl, simSec, embedR]

omit [DecidableEq Ctx] [DecidableEq M] [DecidableEq F] [DecidableEq G] [SampleableType F]
  [Inhabited F] in
/-- **Finishing an embedded batch, then shifting, is finishing with the unshifted secrets.** -/
theorem subE_prepFinish (k : ℕ) (u v : F) (st : EState d π F G Ctx M) (r : Fin π → F × F × F × F)
    (cb : Fin π → F) (hpub : Fin π → PubTuple G)
    (x : PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) :
    (fun z => (z.1, subE k u v z.2))
      (prepFinishG h A st (simSec (embedAt u v k st.1.1.1.2 r) cb) hpub x) =
      prepFinishG h A (subE k u v st) (simSec r cb) hpub x := by
  classical
  simp only [prepFinishG, subE, subX, subK, prepUpd]
  congr 4
  split_ifs with hok
  · rw [modify_append]
    set n := st.1.1.1.2.slots.length
    by_cases hk1 : k < n
    · have he : embIdx (π := π) k st.1.1.1.2 = none := by
        unfold embIdx; rw [dite_eq_right (by omega)]
      simp only [embedAt, he, ite_eq_left hk1]
    · rw [ite_eq_right hk1, modify_of_le st.1.1.1.2.slots k _ (by omega)]
      by_cases hk2 : k < n + π
      · have he : embIdx (π := π) k st.1.1.1.2 = some ⟨k - n, by omega⟩ := by
          unfold embIdx
          have hc : n ≤ k ∧ k < n + π := ⟨by omega, hk2⟩
          simp only [Option.dite_none_right_eq_some, exists_prop, and_true, n] at hc ⊢
          exact ⟨hc.1, hc.2⟩
        simp only [embedAt, he]
        congr 1
        rw [modify_ofFn']
        congr 1
        refine congrArg (st.1.1.1.2.slots ++ ·) (congrArg List.ofFn ?_)
        funext j'
        split_ifs with hj
        · have hj' : j' = ⟨k - n, by omega⟩ := Fin.ext hj
          rw [hj']
          exact shiftSl_simSec u v _ r cb _
        · have hj' : j' ≠ ⟨k - n, by omega⟩ := fun e => hj (by rw [e])
          simp [simSec, embedR, Function.update_of_ne hj']
      · have he : embIdx (π := π) k st.1.1.1.2 = none := by
          unfold embIdx; rw [dite_eq_right (by omega)]
        simp only [embedAt, he]
        rw [modify_of_le _ _ _ (by simp; omega)]
  · rfl

/-! ## The batch steps of the two games -/

/-- A batch with the honest values transformed by `f`. -/
noncomputable def extPrepF (f : (Fin π → F × F × F × F) → Fin π → F × F × F × F) (σ : A.St)
    (st : EState d π F G Ctx M) : ProbComp ((A.St × Bool) × EState d π F G Ctx M) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  let x ← prepExtract0 S h A σ (simPub S st.1.1.1.2.Yh (f r) cb) Kh μ st.1.1.1.1 Q N
  pure (prepFinish S h A st (f r) cb x)

/-- The extraction game's batch block `extPrep0` is `extPrepF` with the honest values left as
sampled (`f = id`). -/
theorem extPrep0_eq_F (σ : A.St) (st : EState d π F G Ctx M) :
    extPrep0 S h A Q N σ st = extPrepF S h A Q N id σ st := rfl

/-- A bijective transformation of the honest values does not change the batch's distribution. -/
theorem extPrepF_bij (f : (Fin π → F × F × F × F) → Fin π → F × F × F × F)
    (hf : Function.Bijective f) (σ : A.St) (st : EState d π F G Ctx M) :
    extPrepF S h A Q N f σ st =ᵈ extPrepF S h A Q N id σ st := by
  unfold extPrepF
  have e := (SampleableType.map_uniformSample_evalDistEq_of_bijective (f := f) hf)
  have := e.bind_left (fun r => (do
    let cb ← ($ᵗ (Fin π → F) : ProbComp _)
    let Kh ← ($ᵗ F : ProbComp F)
    let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
    let x ← prepExtract0 S h A σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1 Q N
    pure (prepFinish S h A st r cb x)))
  simpa [bind_map_left] using this

/-- The reduction's batch: slot `k`'s `(E, A)` shifted by the challenge, the stored secrets
unshifted. -/
noncomputable def extPrepU (U V : G) (k : ℕ) (σ : A.St) (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Bool) × EState d π F G Ctx M) := do
  let r ← ($ᵗ (Fin π → F × F × F × F) : ProbComp _)
  let cb ← ($ᵗ (Fin π → F) : ProbComp _)
  let Kh ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ (Fin π → F × F) : ProbComp _)
  let x ← prepExtract0 S h A σ (simPubU S U V k st.1.1.1.2 r cb) Kh μ st.1.1.1.1 Q N
  pure (prepFinishG h A st (simSec r cb) (simPubU S U V k st.1.1.1.2 r cb) x)

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem embIdx_subK (k : ℕ) (u v : F) (hs : HState d π F G M) :
    embIdx (π := π) k (subK k u v hs) = embIdx k hs := by
  simp [embIdx, subK_slots, List.length_modify]

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem simPubU_subK (U V : G) (k : ℕ) (u v : F) (hs : HState d π F G M)
    (r : Fin π → F × F × F × F) (cb : Fin π → F) :
    simPubU S U V k (subK k u v hs) r cb = simPubU S U V k hs r cb := by
  classical
  funext j'
  simp only [simPubU, embIdx_subK]
  rfl

/-- **The embedded batch, shifted, is the reduction's batch.** -/
theorem extPrepF_comm (k : ℕ) (u v : F) (σ : A.St) (st : EState d π F G Ctx M) :
    (fun z => (z.1, subE k u v z.2)) <$>
        extPrepF S h A Q N (embedAt u v k st.1.1.1.2) σ st =
      extPrepU S h A Q N (u • S.g) (v • S.g) k σ (subE k u v st) := by
  simp only [extPrepF, extPrepU, map_bind, map_pure]
  refine bind_congr fun r => bind_congr fun cb => bind_congr fun Kh => bind_congr fun μ => ?_
  have e1 : simPubU S (u • S.g) (v • S.g) k (subE k u v st).1.1.1.2 r cb =
      simPub S st.1.1.1.2.Yh (embedAt u v k st.1.1.1.2 r) cb := by
    rw [show (subE k u v st).1.1.1.2 = subK k u v st.1.1.1.2 from rfl, simPubU_subK, simPubU_eq]
  rw [e1, show (subE k u v st).1.1.1.1 = st.1.1.1.1 from rfl]
  refine bind_congr fun x => ?_
  rw [prepFinish_eq_G]
  exact congrArg pure (subE_prepFinish h A k u v st r cb _ x)

/-! ## Signing round 1 through its `H_ρ` answer -/

/-- Signing round 1 after the `H_ρ` answer `z` (with its cache). -/
noncomputable def sign1Post (ks : Fin (d + 1) → F × F) (m : M) (sl : Slot d F G)
    (x : XState d π F G Ctx M) (z : F × (HSpec d π F G Ctx M).QueryCache) :
    Option F × XState d π F G Ctx M :=
  let xp := sessPtK (π := π) (Ctx := Ctx) h x.1.2.Y m ks sl z.1
  let col := decide (Collides z.2 x.2 xp)
  (some (sl.sec.a + sl.sec.b * z.1),
    (((if col then z.2 else z.2.cacheQuery xp (sl.sec.cbar / lam S h)), { x.1.2 with
      next := x.1.2.next + 1
      sessions := x.1.2.sessions ++ [⟨m, x.1.2.next, z.1, true⟩]
      signed := m :: x.1.2.signed }), ⟨x.2.ses ++ [⟨xp, !col⟩], x.2.bad || col⟩))

omit [Inhabited F] in
/-- After KeyGen (`ready`), with `sl` the next available slot, signing round 1 `sign1K` is one
random-oracle query at the `H_ρ` point `.rho m (commitList sl.pub)` followed by the pure
`sign1Post`. -/
theorem sign1K_post (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M)
    (sl : Slot d F G) (hr : x.1.2.ready = true) (hsl : x.1.2.slots[x.1.2.next]? = some sl) :
    (sign1K (π := π) (Ctx := Ctx) S h ks m).run x =
      ((HSpec d π F G Ctx M).randomOracle (.rho m (commitList sl.pub))).run x.1.1 >>= fun z =>
        pure (sign1Post S h ks m sl x z) := by
  change sign1K S h ks m x = _
  unfold sign1K
  rw [ite_eq_left hr, hsl]
  simp only
  refine bind_congr fun z => ?_
  by_cases hcol : Collides z.2 x.2 (sessPtK (π := π) (Ctx := Ctx) h x.1.2.Y m ks sl z.1)
  · simp [hcol, sign1Post]
  · simp [hcol, sign1Post]

/-! ## Candidate guesses -/

/-- The cached points, as a list (empty if infinitely many). Caches reached by a run are finite,
so the empty case never occurs there. The list is obtained classically (`Set.Finite.toFinset`); a
real CDH adversary would keep its query log as a list instead, which lists the same points. -/
noncomputable def domList (c : (HSpec d π F G Ctx M).QueryCache) : List (HDom d π F G Ctx M) := by
  classical
  exact if hfin : {x | (c x).isSome}.Finite then hfin.toFinset.toList else []

/-- The commitment of a signature-challenge point. -/
def twoR : HDom d π F G Ctx M → Option G
  | .two R _ _ => some R
  | _ => none

/-- The candidate commitments: of the cached challenge points and of the programmed sessions. -/
noncomputable def cands (c : (HSpec d π F G Ctx M).QueryCache) (gh : Ghost d π F G Ctx M) :
    List G :=
  (domList c).filterMap twoR ++ gh.ses.filterMap fun g => twoR g.pt

/-- The CDH guess from a candidate commitment `R'`. -/
def guessF (U : G) (ks : Fin (d + 1) → F × F) (sl : Slot d F G) (hρ : F) (R' : G) : G :=
  R' - groupCommit sl.pub (rhoK h ks sl hρ) - sl.sec.e • U

/-- The recorded guesses at session `k`'s round 1. -/
noncomputable def recF (U : G) (st : EState d π F G Ctx M) (ks : Fin (d + 1) → F × F)
    (sl : Slot d F G) (z : F × (HSpec d π F G Ctx M).QueryCache) : List G :=
  (cands z.2 st.1.1.2).map (guessF h U ks sl z.1)

/-! ## The two games -/

/-- The recording state: the guesses, once recorded. -/
abbrev Rec (G : Type) := Option (List G)

/-- Session `k`'s round 1 is about to run, nothing recorded yet. -/
def EnterCond (k : ℕ) (s : EState d π F G Ctx M × Rec G) : Prop :=
  s.2 = none ∧ s.1.1.1.1.2.next = k ∧ s.1.1.1.1.2.ready = true ∧ (s.1.1.1.1.2.slots[k]?).isSome

instance (k : ℕ) (s : EState d π F G Ctx M × Rec G) : Decidable (EnterCond k s) := by
  unfold EnterCond; infer_instance

/-- Lift a step, keeping the record. -/
def liftR {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α) :
    StateT (EState d π F G Ctx M × Rec G) ProbComp α := fun s =>
  (fun z => (z.1, (z.2, s.2))) <$> m.run s.1

/-- The `ω`-game with slot `k`'s tuple embedded by `(u, v)`. -/
noncomputable def implW' (u v : F) (k : ℕ) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrepF S h A Q N (embedAt u v k st.1.1.1.2) σ st
    else (extImplW S h hg A Q N (.inr (.inr (.prep σ)))).run st
  | t => extImplW S h hg A Q N t

/-- Session `k`'s round 1, recording the guesses (with the slot read through `slF`). -/
noncomputable def enterGen (k : ℕ) (U : G) (slF : Slot d F G → Slot d F G) (m : M)
    (s : EState d π F G Ctx M × Rec G) : ProbComp (Option F × (EState d π F G Ctx M × Rec G)) :=
  match s.1.1.1.1.2.slots[k]? with
  | none => pure (none, s)
  | some sl => do
    let z ← ((HSpec d π F G Ctx M).randomOracle (.rho m (commitList sl.pub))).run s.1.1.1.1.1
    let w := sign1Post S h (nextKeys s.1) m sl s.1.1.1 z
    pure (w.1, (((w.2, ⟨s.1.1.2.badP, s.1.1.2.steps + 1⟩), s.1.2),
      some (recF h U s.1 (nextKeys s.1) (slF sl) z)))

/-- **Game A**: the embedded `ω`-game, recording the guesses at session `k`. -/
noncomputable def implA (u v : F) (k : ℕ) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M × Rec G) ProbComp) :=
  fun t => match t with
  | .inr (.inl (.sign1 m)) => fun s =>
    if EnterCond k s then enterGen S h k (u • S.g) (shiftSl u v) m s
    else (liftR (implW' S h hg A Q N u v k (.inr (.inl (.sign1 m))))).run s
  | t => liftR (implW' S h hg A Q N u v k t)

/-- **Game B**: the reduction's game, from the challenge `(U, V)` only. -/
noncomputable def implB (U V : G) (k : ℕ) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M × Rec G) ProbComp) :=
  fun t => match t with
  | .inr (.inr (.prep σ)) => fun s =>
    if s.1.1.1.1.2.ready then (fun z => (z.1, (z.2, s.2))) <$> extPrepU S h A Q N U V k σ s.1
    else (liftR (extImplW S h hg A Q N (.inr (.inr (.prep σ))))).run s
  | .inr (.inl (.sign1 m)) => fun s =>
    if EnterCond k s then enterGen S h k U id m s
    else (liftR (extImplW S h hg A Q N (.inr (.inl (.sign1 m))))).run s
  | t => liftR (extImplW S h hg A Q N t)

/-! ## The `ω`-game commutes with the shift away from slot `k` -/

/-- The standalone honest steps (never issued by the block form). -/
def StandQ : (SpecB d π F G Ctx M A.St).Domain → Prop
  | .inr (.inl q) => Standalone q
  | _ => False

instance : DecidablePred (StandQ (A := A)) := fun t => by
  rcases t with _ | q | b
  · exact isFalse id
  · cases q <;> simp only [StandQ, Standalone] <;> infer_instance
  · exact isFalse id

/-- A step that does not read slot `k`'s secrets. -/
def SafeK (k : ℕ) : (SpecB d π F G Ctx M A.St).Domain → EState d π F G Ctx M → Prop
  | .inr (.inl (.sign1 _)), st =>
    ¬(st.1.1.1.2.next = k ∧ st.1.1.1.2.ready = true ∧ (st.1.1.1.2.slots[k]?).isSome)
  | .inr (.inl (.sign2 sid _)), st => ∀ ss, st.1.1.1.2.sessions[sid]? = some ss → ss.slot ≠ k
  | .inr (.inr (.prep _)), st => st.1.1.1.2.ready = false
  | _, _ => True

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem wrap_comm {α : Type} (k : ℕ) (u v : F) (m : StateT (XState d π F G Ctx M) ProbComp α)
    (st : EState d π F G Ctx M)
    (hm : m.run (subX k u v st.1.1) =ᵈ (fun z => (z.1, subX k u v z.2)) <$> m.run st.1.1) :
    (liftExt (liftAux m)).run (subE k u v st) =ᵈ
      (fun z => (z.1, subE k u v z.2)) <$> (liftExt (liftAux m)).run st := by
  change (do
      let v' ← (do
        let w ← m.run (subX k u v st.1.1)
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v'.1, (v'.2, st.2))) =ᵈ (fun z => (z.1, subE k u v z.2)) <$> (do
      let v' ← (do
        let w ← m.run st.1.1
        pure (w.1, (w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux))))
      pure (v'.1, (v'.2, st.2)))
  simp only [bind_assoc, pure_bind, map_bind, map_pure]
  have :=
      hm.bind_left (fun w => (pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2)) :
    ProbComp _))
  simpa [bind_map_left, subE] using this

omit [Inhabited F] in
theorem simImpl_comm (k : ℕ) (u v : F) (q : GQuery d π F G M) (x : XState d π F G Ctx M)
    (hq : (∃ sh, q = .kg3 sh) ∨ (∃ m R z, q = .final m R z) ∨
      (∃ sid ρ, q = .sign2 sid ρ ∧ ∀ ss, x.1.2.sessions[sid]? = some ss → ss.slot ≠ k)) :
    (simImpl S h hg (.inr q)).run (subX k u v x) =
      (fun z => (z.1, subX k u v z.2)) <$> (simImpl S h hg (.inr q)).run x := by
  have hq1 : ∀ m, q ≠ .sign1 m := by
    rintro m rfl
    rcases hq with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h', _⟩ <;> cases h'
  rw [simImpl, hybridImpl_run_inr _ _ q hq1, hybridImpl_run_inr _ _ q hq1]
  refine progStep_comm x ?_
  rcases hq with ⟨sh, rfl⟩ | ⟨m, R, z, rfl⟩ | ⟨sid, ρ, rfl, hk⟩
  · exact comm_kg3 S h k u v sh _
  · exact comm_final S h k u v m R z _
  · exact comm_sign2 S h k u v sid ρ _ hk

/-- **Every safe step of the `ω`-game commutes with the shift.** -/
theorem W_comm (k : ℕ) (u v : F) (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬StandQ (A := A) t)
    (st : EState d π F G Ctx M) (hs : SafeK (A := A) k t st) :
    (extImplW S h hg A Q N t).run (subE k u v st) =ᵈ
      (fun z => (z.1, subE k u v z.2)) <$> (extImplW S h hg A Q N t).run st := by
  rcases t with x | q | (_ | σ)
  · change (liftExt (liftAux (simImpl S h hg (.inl x)))).run (subE k u v st) =ᵈ
      (fun z => (z.1, subE k u v z.2)) <$> (liftExt (liftAux (simImpl S h hg (.inl x)))).run st
    refine wrap_comm k u v _ st ?_
    rw [simImpl, hybridImpl_run_inl, hybridImpl_run_inl, progStep_comm _ (comm_ro k u v x _)]
    exact EvalDistEq.refl _
  · by_cases hs1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hs1
      simp only [SafeK] at hs
      have e : ∀ st' : EState d π F G Ctx M,
          (extImplW S h hg A Q N (.inr (.inl (.sign1 m)))).run st' = (do
            let w ← (sign1K S h (nextKeys st') m).run st'.1.1
            pure (w.1, ((w.2, (⟨st'.1.2.badP, st'.1.2.steps + 1⟩ : Aux)), st'.2))) := fun _ => rfl
      rw [e, e]
      have hk : (nextKeys (subE k u v st)) = nextKeys st := rfl
      rw [hk, show (subE k u v st).1.1 = subX k u v st.1.1 from rfl,
        show (subE k u v st).1.2 = st.1.2 from rfl, show (subE k u v st).2 = st.2 from rfl]
      have hc : (sign1K (π := π) (Ctx := Ctx) S h (nextKeys st) m).run (subX k u v st.1.1) =
          (fun z => (z.1, subX k u v z.2)) <$> (sign1K S h (nextKeys st) m).run st.1.1 := by
        by_cases hn : st.1.1.1.2.next = k
        · -- not ready, or no slot `k`: nothing happens
          have hns : ¬(st.1.1.1.2.ready = true ∧ (st.1.1.1.2.slots[k]?).isSome) :=
            fun h' => hs ⟨hn, h'⟩
          change sign1K S h _ m _ = _ <$> sign1K S h _ m _
          unfold sign1K
          rw [show (subX k u v st.1.1).1.2.ready = st.1.1.1.2.ready from rfl]
          by_cases hr : st.1.1.1.2.ready = true
          · have hsl : st.1.1.1.2.slots[st.1.1.1.2.next]? = none := by
              rw [hn]; simpa [hr] using hns
            have hsl' : (subX k u v st.1.1).1.2.slots[(subX k u v st.1.1).1.2.next]? = none := by
              simp only [subX, subK_slots, List.getElem?_modify]
              rw [show (subK k u v st.1.1.1.2).next = st.1.1.1.2.next from rfl, hsl]; rfl
            rw [ite_eq_left hr, ite_eq_left hr, hsl, hsl']
            simp [subX]
          · rw [ite_eq_right hr, ite_eq_right hr]; simp [subX]
        · exact sign1K_comm S h k u v _ m st.1.1 hn
      rw [hc]
      simp only [map_bind, map_pure, bind_map_left]
      exact EvalDistEq.refl _
    · push Not at hs1
      have e : extImplW S h hg A Q N (.inr (.inl q)) = extImplK0 S h hg A Q N (.inr (.inl q)) := rfl
      rw [e, extImplK0_inr_inl S h hg A Q N q hs1, ite_eq_right (show ¬Standalone q from ht)]
      refine wrap_comm k u v _ st ?_
      cases q with
      | kg3 sh =>
        rw [simImpl_comm S h hg k u v _ _ (Or.inl ⟨sh, rfl⟩)]; exact EvalDistEq.refl _
      | final m R z =>
        rw [simImpl_comm S h hg k u v _ _ (Or.inr (Or.inl ⟨m, R, z, rfl⟩))]; exact EvalDistEq.refl _
      | sign2 sid ρ =>
        rw [simImpl_comm S h hg k u v _ _ (Or.inr (Or.inr ⟨sid, ρ, rfl, hs⟩))]
        exact EvalDistEq.refl _
      | sign1 m => exact absurd rfl (hs1 m)
      | kg1 => exact absurd trivial ht
      | kg2 bc => exact absurd trivial ht
      | prep1 => exact absurd trivial ht
      | prep2 Ks => exact absurd trivial ht
      | prep3 LJ => exact absurd trivial ht
  · change (if (subE k u v st).1.1.1.2.ready then
        (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run (subE k u v st)
        else extKGW S h A Q N (subE k u v st)) =ᵈ _ <$> (if st.1.1.1.2.ready then
        (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st else extKGW S h A Q N st)
    rw [show (subE k u v st).1.1.1.2.ready = st.1.1.1.2.ready from rfl]
    split_ifs with hr
    · exact wrap_comm k u v _ st (kgSeg_comm S h hg A k u v st.1.1 hr)
    · rw [extKGW_comm]; exact EvalDistEq.refl _
  · simp only [SafeK] at hs
    change (extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run (subE k u v st) =ᵈ
      _ <$> (extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st
    rw [extImplK0_prep_run, extImplK0_prep_run,
      show (subE k u v st).1.1.1.2.ready = st.1.1.1.2.ready from rfl, hs]
    simp only [Bool.false_eq_true, ite_false]
    rw [liftExt_simP_prep_notReady S h hg A σ _
        (by rw [show (subE k u v st).1.1.1.2.ready = st.1.1.1.2.ready from rfl, hs]; simp),
      liftExt_simP_prep_notReady S h hg A σ _ (by rw [hs]; simp)]
    exact wrap_comm k u v _ st (prepSeg_comm S h hg A k u v σ st.1.1 hs)

/-! ## Frame facts -/

/-- An honest step that keeps the counter, the slots and the sessions' slots. -/
def HF (hs hs' : HState d π F G M) : Prop :=
  hs'.next = hs.next ∧ hs'.slots = hs.slots ∧ ∀ ss' ∈ hs'.sessions, ∃ ss ∈ hs.sessions, ss'.slot =
      ss.slot

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem HF.refl' (hs : HState d π F G M) : HF hs hs := ⟨rfl, rfl, fun ss h' => ⟨ss, h', rfl⟩⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem HF.trans' {a b c : HState d π F G M} (h1 : HF a b) (h2 : HF b c) : HF a c := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun ss hss => ?_⟩
  obtain ⟨ss1, h1', e1⟩ := h2.2.2 ss hss
  obtain ⟨ss0, h0, e0⟩ := h1.2.2 ss1 h1'
  exact ⟨ss0, h0, e1.trans e0⟩

/-- A simulator-state step that keeps the ghost and is an `HF` step on the honest state. -/
def XF (x x' : XState d π F G Ctx M) : Prop := x'.2 = x.2 ∧ HF x.1.2 x'.1.2

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] in
theorem progStep_XF {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (x : XState d π F G Ctx M) (hp : ∀ w ∈ support (p x.1.2), HF x.1.2 w.2) :
    ∀ z ∈ support (progStep p x), XF x z.2 := by
  intro z hz
  obtain ⟨w, hw, e1, e2⟩ := Frost.ROM.Interactive.progStep_supp p x z hz
  exact ⟨e2, e1 ▸ hp w hw⟩

omit [DecidableEq Ctx] [Inhabited F] in
theorem HF_kg3 (sh : Fin (d + 1) → F) (hs : HState d π F G M) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) (.kg3 sh) hs),
      HF hs w.2 := by
  simp only [progWith, realProg]
  split_ifs
  · exact allSupp_pure (HF.refl' hs)
  · unfold kg3Prog
    refine allSupp_pure ?_
    split_ifs
    · exact ⟨rfl, rfl, fun ss h' => ⟨ss, h', rfl⟩⟩
    · exact HF.refl' hs

omit [DecidableEq Ctx] [Inhabited F] in
theorem HF_final (m : M) (R : G) (z : F) (hs : HState d π F G M) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) (.final m R z) hs),
      HF hs w.2 := by
  simp only [progWith, realProg, finalProg]
  split_ifs
  · apply allSupp_bind; intro _; exact allSupp_pure (HF.refl' hs)
  · exact allSupp_pure (HF.refl' hs)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem HF_closeSession (hs : HState d π F G M) (sid : ℕ) (ss : Session F M)
    (hss : hs.sessions[sid]? = some ss) : HF hs (closeSession hs sid ss) := by
  refine ⟨rfl, rfl, fun ss' h' => ?_⟩
  simp only [closeSession] at h'
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h'
  rw [List.getElem_set] at e
  split_ifs at e with hie
  · subst hie
    exact ⟨ss, List.mem_of_getElem? hss, by rw [← e]⟩
  · exact ⟨_, List.getElem_mem (by simpa using hi), by rw [← e]⟩

omit [DecidableEq Ctx] [Inhabited F] in
theorem HF_sign2 (sid : ℕ) (ρ : Fin (d + 1) → F) (hs : HState d π F G M) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) (.sign2 sid ρ) hs),
      HF hs w.2 := by
  simp only [progWith]
  split_ifs
  · unfold simSign2Prog
    cases hsl : sessionSlot hs sid with
    | none => exact allSupp_pure (HF.refl' hs)
    | some x =>
      obtain ⟨ss, sl⟩ := x
      have hss : hs.sessions[sid]? = some ss := by
        unfold sessionSlot at hsl
        cases h' : hs.sessions[sid]? with
        | none => simp [h'] at hsl
        | some ss0 =>
          simp only [h', Option.bind_some, Option.map_eq_some_iff] at hsl
          obtain ⟨_, -, e⟩ := hsl
          cases e; rfl
      simp only
      split_ifs
      · apply allSupp_bind; intro _; exact allSupp_pure (HF_closeSession hs sid ss hss)
      · exact allSupp_pure (HF_closeSession hs sid ss hss)
      · exact allSupp_pure (HF.refl' hs)
  · exact allSupp_pure (HF.refl' hs)

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
theorem XF.refl' (x : XState d π F G Ctx M) : XF x x := by
  classical
  exact ⟨rfl, HF.refl' _⟩

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
theorem XF.trans' {a b c : XState d π F G Ctx M} (h1 : XF a b) (h2 : XF b c) : XF a c := by
  classical
  exact ⟨h2.1.trans h1.1, h1.2.trans' h2.2⟩

omit [Inhabited F] in
/-- A step of the signing simulator `simImpl` is an `XF` step (it keeps the ghost, the slot
counter, the slots and the sessions' slots) when the query is a hash query, `kg3`, `final`,
`sign2`, or a segment step allowed by `SegOk`. -/
theorem simImpl_XF (t : (Spec d π F G Ctx M).Domain) (x : XState d π F G Ctx M)
    (ht : (∃ y, t = .inl y) ∨ (∃ sh, t = .inr (.kg3 sh)) ∨ (∃ m R z, t = .inr (.final m R z)) ∨
      (∃ sid ρ, t = .inr (.sign2 sid ρ)) ∨ SegOk x t) :
    ∀ z ∈ support ((simImpl S h hg t).run x), XF x z.2 := by
  rcases t with y | q
  · rw [simImpl, hybridImpl_run_inl]
    refine progStep_XF _ x (fun w hw => ?_)
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨c, -, rfl⟩ := hw
    exact HF.refl' _
  · have hseg : SegOk x (.inr q) ∨ (∃ sh, q = .kg3 sh) ∨ (∃ m R z, q = .final m R z) ∨
        (∃ sid ρ, q = .sign2 sid ρ) := by
      rcases ht with ⟨_, h'⟩ | ⟨sh, h'⟩ | ⟨m, R, z, h'⟩ | ⟨sid, ρ, h'⟩ | h'
      · cases h'
      · cases h'; exact Or.inr (Or.inl ⟨sh, rfl⟩)
      · cases h'; exact Or.inr (Or.inr (Or.inl ⟨m, R, z, rfl⟩))
      · cases h'; exact Or.inr (Or.inr (Or.inr ⟨sid, ρ, rfl⟩))
      · exact Or.inl h'
    have hq1 : ∀ m, q ≠ .sign1 m := by
      rintro m rfl
      rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
      · simp [SegOk] at h'
      all_goals cases h'
    rw [simImpl, hybridImpl_run_inr _ _ q hq1]
    refine progStep_XF _ x (fun w hw => ?_)
    cases q with
    | kg3 sh => exact HF_kg3 S h sh _ w hw
    | final m R z => exact HF_final S h m R z _ w hw
    | sign2 sid ρ => exact HF_sign2 S h sid ρ _ w hw
    | sign1 m => exact absurd rfl (hq1 m)
    | kg1 =>
      have hr : x.1.2.ready = true := by
        rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
        · exact h'
        all_goals cases h'
      simp only [progWith, realProg, hr, ite_true, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact HF.refl' _
    | kg2 bc =>
      have hr : x.1.2.ready = true := by
        rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
        · exact h'
        all_goals cases h'
      simp only [progWith, realProg, hr, ite_true, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact HF.refl' _
    | prep1 =>
      have hr : x.1.2.ready = false := by
        rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
        · exact h'
        all_goals cases h'
      simp only [progWith, hr, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw; exact HF.refl' _
    | prep2 Ks =>
      have hr : x.1.2.ready = false := by
        rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
        · exact h'
        all_goals cases h'
      simp only [progWith, realProg, hr, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw; exact HF.refl' _
    | prep3 LJ =>
      have hr : x.1.2.ready = false := by
        rcases hseg with h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩
        · exact h'
        all_goals cases h'
      simp only [progWith, realProg, hr, Bool.false_eq_true, ite_false, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw; exact HF.refl' _

omit [Inhabited F] in
/-- A KeyGen or batch segment keeps the ghost, the counter, the slots and the sessions. -/
theorem seg_XF {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α) (r₀ : Bool)
    (hoa : oa.IsQueryBoundP (fun t => ¬(if r₀ then KgSegQ t else PrepSegQ t)) 0)
    (x : XState d π F G Ctx M) (hx : x.1.2.ready = r₀) :
    ∀ z ∈ support ((simulateQ (simImpl S h hg) oa).run x), XF x z.2 := by
  have := simulateQ_run_inv_of_good (simImpl S h hg)
    (fun t => if r₀ then KgSegQ t else PrepSegQ t)
    (fun y => XF x y ∧ y.1.2.ready = r₀)
    (fun t ht y hy z hz => by
      have hok : SegOk y t := by
        rcases t with _ | q
        · trivial
        · cases r₀ <;> cases q <;> simp_all [KgSegQ, PrepSegQ, SegOk]
      have h1 := simImpl_XF S h hg t y (Or.inr (Or.inr (Or.inr (Or.inr hok)))) z hz
      have h2 := (simImpl_comm_seg S h hg 0 0 0 t y hok).2 z hz
      exact ⟨hy.1.trans' h1, h2.trans hy.2⟩) oa hoa x ⟨XF.refl' x, hx⟩
  exact fun z hz => (this z hz).1

end Frost.ROM.Interactive
