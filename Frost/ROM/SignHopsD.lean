import Frost.ROM.SignHopsC
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
  # Hop (d): the efficient signing simulator (R5)

  The pre-sampled-challenge game (`cbarImpl`) answers signing round 2 honestly,
  `zₕ = d + e ρₕ + λₕ sₕ c`; the simulator (`simImpl`, KG20 Algorithm 4) answers `z̄ + e ρₕ` and
  publishes `D = z̄ • g - c̄ • Yₕ`. Through the map `d := z̄ - c̄ sₕ` the two games agree step by
  step as long as no programming collision happened (`bad`), because then every session's point
  holds the programmed `c̄ / λₕ`.
-/

open OracleComp OracleSpec MeasureTheory

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-! ## The state map `toCbar` -/

/-- The honest secrets of the analysis game corresponding to the simulator's: `d = z̄ - c̄ s`. -/
def toCbarSec (s : F) (x : NonceSecrets F) : NonceSecrets F :=
  { x with d := x.zbar - x.cbar * s, zbar := 0 }

/-- The analysis-game honest state corresponding to a simulator honest state. -/
def toCbarH (hs : HState d π F G M) : HState d π F G M :=
  { hs with
    slots := hs.slots.map fun sl => { sl with sec := toCbarSec hs.share sl.sec }
    pend := hs.pend.map fun p => { p with sec := fun j => toCbarSec hs.share (p.sec j) } }

/-- The analysis-game state corresponding to a simulator state. -/
def toCbar (st : XState d π F G Ctx M) : XState d π F G Ctx M :=
  ((st.1.1, toCbarH st.1.2), st.2)

/-- No tuples before KeyGen has finished. -/
def EmptyBeforeReady (hs : HState d π F G M) : Prop :=
  hs.ready = false → hs.slots = [] ∧ hs.pend = none ∧ hs.sessions = []

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem toCbarH_of_empty (hs : HState d π F G M) (hsl : hs.slots = []) (hp : hs.pend = none) :
    toCbarH hs = hs := by
  simp only [toCbarH, hsl, hp, List.map_nil, Option.map_none]
  rw [← hsl, ← hp]

/-! ## The real programs and signing round 1 commute with the state map -/

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem sessionSlot_toCbarH (hs : HState d π F G M) (sid : ℕ) :
    sessionSlot (toCbarH hs) sid = (sessionSlot hs sid).map fun x =>
      (x.1, { x.2 with sec := toCbarSec hs.share x.2.sec }) := by
  unfold sessionSlot toCbarH
  simp only
  cases hss : hs.sessions[sid]? with
  | none => rfl
  | some ss =>
    simp only [Option.bind_some, List.getElem?_map]
    cases hs.slots[ss.slot]? <;> rfl

omit [DecidableEq Ctx] in
theorem realProg_toCbarH (q : GQuery d π F G M) (hq1 : q ≠ .prep1)
    (hq2 : ∀ sid ρ, q ≠ .sign2 sid ρ) (hq3 : ∀ m, q ≠ .sign1 m) (hs : HState d π F G M)
    (he : EmptyBeforeReady hs) :
    realProg (Ctx := Ctx) S h q (toCbarH hs) =
      Prod.map id toCbarH <$> realProg (Ctx := Ctx) S h q hs := by
  by_cases hr : hs.ready
  · have hr' : (toCbarH hs).ready = true := hr
    cases q with
    | kg1 => simp [realProg, hr, toCbarH]
    | kg2 bc => simp [realProg, hr, toCbarH]
    | kg3 sh => simp [realProg, hr, toCbarH]
    | prep1 => exact absurd rfl hq1
    | prep2 Ks =>
      simp only [realProg, hr, hr', ite_true, prep2Prog]
      cases hp : hs.pend with
      | none => simp [toCbarH, hp]
      | some p =>
        have : (toCbarH hs).pend =
            some { p with sec := fun j => toCbarSec hs.share (p.sec j) } := by
          simp [toCbarH, hp]
        simp only [this, map_bind, map_pure]
        refine bind_congr fun Φ => ?_
        simp [toCbarH, hp, toCbarSec]
    | prep3 LJ =>
      simp only [realProg, hr, hr', ite_true, prep3Prog]
      cases hp : hs.pend with
      | none => simp [toCbarH, hp]
      | some p =>
        have : (toCbarH hs).pend =
            some { p with sec := fun j => toCbarSec hs.share (p.sec j) } := by
          simp [toCbarH, hp]
        simp only [this, map_bind, map_pure]
        refine bind_congr fun ok => ?_
        cases ok <;> simp [toCbarH, hp]; rfl
    | sign1 m => exact absurd rfl (hq3 m)
    | sign2 sid ρ => exact absurd rfl (hq2 sid ρ)
    | final m R z =>
      simp only [realProg, finalProg]
      split_ifs with h1 h2 h2
      · simp only [map_bind, map_pure]; rfl
      · exact absurd h1 (by simpa [toCbarH] using h2)
      · exact absurd (by simpa [toCbarH] using h2) h1
      · simp [toCbarH]
  · obtain ⟨hsl, hp, -⟩ := he (by simpa using hr)
    rw [toCbarH_of_empty hs hsl hp]
    cases q with
    | kg1 =>
      simp only [realProg, hr, Bool.false_eq_true, ite_false, kg1Prog, map_bind, map_pure]
      refine bind_congr fun a => bind_congr fun k => bind_congr fun c => ?_
      simp [toCbarH_of_empty, hsl, hp]
    | kg2 bc =>
      simp only [realProg, hr, Bool.false_eq_true, ite_false, kg2Prog, map_bind]
      refine bind_congr fun ok => ?_
      split_ifs <;> simp [toCbarH_of_empty, hsl, hp]
    | kg3 sh =>
      simp only [realProg, hr, Bool.false_eq_true, ite_false, kg3Prog, map_pure]
      split_ifs <;> simp [toCbarH_of_empty, hsl, hp]
    | prep1 => exact absurd rfl hq1
    | prep2 Ks => simp [realProg, hr, toCbarH_of_empty, hsl, hp]
    | prep3 LJ => simp [realProg, hr, toCbarH_of_empty, hsl, hp]
    | sign1 m => exact absurd rfl (hq3 m)
    | sign2 sid ρ => exact absurd rfl (hq2 sid ρ)
    | final m R z => simp [realProg, finalProg, hr, toCbarH_of_empty, hsl, hp]


omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem toCbarH_slots_getElem? (hs : HState d π F G M) (j : ℕ) :
    (toCbarH hs).slots[j]? = hs.slots[j]?.map fun sl =>
      { sl with sec := toCbarSec hs.share sl.sec } := by
  simp [toCbarH]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem magicRho_toCbar (s : F) (sl : Slot d F G) (hρ : F) :
    magicRho S h hg { sl with sec := toCbarSec s sl.sec } hρ = magicRho S h hg sl hρ := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem sessPt_toCbar (Y : G) (m : M) (s : F) (sl : Slot d F G) (hρ : F) :
    sessPt (π := π) (Ctx := Ctx) S h hg Y m { sl with sec := toCbarSec s sl.sec } hρ =
      sessPt S h hg Y m sl hρ := rfl

/-- Signing round 1 (the same in both games) commutes with the state map. -/
theorem progSign1_toCbar (m : M) (st : XState d π F G Ctx M) :
    (progSign1 S h hg m).run (toCbar st) =
      (fun z => (z.1, toCbar z.2)) <$> (progSign1 S h hg m).run st := by
  simp only [progSign1, sign1With_run]
  have hr : (toCbar st).1.2.ready = st.1.2.ready := rfl
  have hn : (toCbar st).1.2.next = st.1.2.next := rfl
  rw [hr, hn]
  by_cases hrd : st.1.2.ready
  · simp only [hrd, ite_true]
    rw [show (toCbar st).1.2.slots[st.1.2.next]? = _ from toCbarH_slots_getElem? _ _]
    cases hsl : st.1.2.slots[st.1.2.next]? with
    | none => simp [toCbar]
    | some sl =>
      simp only [Option.map_some, map_bind]
      refine bind_congr fun z => ?_
      simp only [sessPt_toCbar]
      have hY : (toCbar st).1.2.Y = st.1.2.Y := rfl
      split_ifs with h1 h2 h2
      · simp only [map_pure, toCbar, pure_bind]; rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp only [map_pure, toCbar, pure_bind]; rfl
  · simp [hrd, toCbar]

/-! ## Preprocessing round 1: the change of variables `d = z̄ - c̄ sₕ` -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- Relabelling a uniform pair by a bijection does not change any continuation's distribution. -/
theorem evalDist_pair_bij {α β γ : Type} [SampleableType α] [SampleableType β] [MeasurableSpace γ]
    (Φ : α × β → α × β) (hΦ : Function.Bijective Φ) (f : α × β → ProbComp γ) :
    𝒟[$ᵗ α >>= fun a => $ᵗ β >>= fun b => f (Φ (a, b))] =
      𝒟[$ᵗ α >>= fun a => $ᵗ β >>= fun b => f (a, b)] := by
  have h1 := SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := fun a b => Φ (a, b)) (hΦ.comp (by exact Function.bijective_id))
  have h2 := SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (α := α) (β := β) (f := Prod.mk) Function.bijective_id
  have e1 := (h1.bind_left f).evalDist_eq
  have e2 := (h2.bind_left f).evalDist_eq
  simp only [bind_assoc, pure_bind] at e1 e2
  rw [e1, e2]

/-- The change of variables `(z̄, c̄) ↦ (z̄ - c̄ s, c̄)` on a batch. -/
def zbarToD (s : F) (p : (Fin π → F × F × F × F) × (Fin π → F)) :
    (Fin π → F × F × F × F) × (Fin π → F) :=
  (fun j => ((p.1 j).1 - p.2 j * s, (p.1 j).2), p.2)

omit [DecidableEq F] [SampleableType F] in
theorem zbarToD_bijective (s : F) : Function.Bijective (zbarToD (π := π) s) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun p => (fun j => ((p.1 j).1 + p.2 j * s, (p.1 j).2), p.2), fun p => ?_, fun p => ?_⟩
  · simp [zbarToD]
  · simp [zbarToD]


/-- **Preprocessing round 1 of hop (d)**: through the state map, the simulator's preprocessing has
the distribution of the analysis game's, provided `Yₕ = sₕ • g`. -/
theorem prep1_dom (st : XState d π F G Ctx M)
    (hY : st.1.2.ready = true → st.1.2.Yh = st.1.2.share • S.g) :
    (fun z => (z.1, toCbar z.2)) <$> (simImpl S h hg (.inr .prep1)).run st =ᵈ
      (cbarImpl S h hg (.inr .prep1)).run (toCbar st) := by
  let : MeasurableSpace (F × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := F × XState d π F G Ctx M) ?_
  simp only [simImpl, cbarImpl, hybridImpl_run_inr _ _ GQuery.prep1 (by simp)]
  have hr : (toCbar st).1.2.ready = st.1.2.ready := rfl
  by_cases hrd : st.1.2.ready
  · simp only [progStep, progWith, hr, hrd, ite_true, simPrep1Prog, cbarPrep1Prog,
      simulateQ_bind, StateT.run_bind, run_samp, bind_assoc, bind_map_left, simulateQ_pure,
      StateT.run_pure, pure_bind, map_bind, map_pure]
    set s := st.1.2.share
    let f : (Fin π → F × F × F × F) × (Fin π → F) → ProbComp (F × XState d π F G Ctx M) :=
      fun p => $ᵗ (Fin π → F × F) >>= fun k =>
        (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
          (ro (.three (batchK S (fun j => NonceSecrets.pub S.g
            ⟨(p.1 j).1, (p.1 j).2.1, (p.1 j).2.2.1, (p.1 j).2.2.2, 0, p.2 j⟩) k)))).run st.1.1 >>=
          fun w => pure (w.1, ((w.2, { toCbarH st.1.2 with
            ready := true
            pend := some ⟨fun j => ⟨(p.1 j).1, (p.1 j).2.1, (p.1 j).2.2.1, (p.1 j).2.2.2, 0, p.2 j⟩,
              k, fun j => NonceSecrets.pub S.g
                ⟨(p.1 j).1, (p.1 j).2.1, (p.1 j).2.2.1, (p.1 j).2.2.2, 0, p.2 j⟩,
              fun _ => w.1, 0⟩ }), st.2))
    calc _ = 𝒟[$ᵗ (Fin π → F × F × F × F) >>= fun r => $ᵗ (Fin π → F) >>= fun cb =>
          f (zbarToD s (r, cb))] := by
          refine evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
          refine evalDist_bind_congr_of_support _ _ _ fun cb _ => ?_
          have hpub : (fun j => (⟨(r j).1 • S.g - cb j • st.1.2.Yh, (r j).2.1 • S.g,
              (r j).2.2.1 • S.g, (r j).2.2.2 • S.g⟩ : PubTuple G)) = fun j => NonceSecrets.pub S.g
              ⟨((zbarToD s (r, cb)).1 j).1, ((zbarToD s (r, cb)).1 j).2.1,
                ((zbarToD s (r, cb)).1 j).2.2.1, ((zbarToD s (r, cb)).1 j).2.2.2, 0,
                (zbarToD s (r, cb)).2 j⟩ := by
            funext j
            simp only [zbarToD, NonceSecrets.pub, hY hrd, sub_smul, mul_smul, s]
          simp only [f, hpub]
          rfl
      _ = 𝒟[$ᵗ (Fin π → F × F × F × F) >>= fun r => $ᵗ (Fin π → F) >>= fun cb => f (r, cb)] :=
          evalDist_pair_bij _ (zbarToD_bijective s) f
      _ = _ := rfl
  · have hr' : (toCbarH st.1.2).ready = false := by simpa [toCbarH] using hrd
    simp [progStep, progWith, hr', hrd, toCbar]

/-! ## The invariant `InvD` and signing round 2 -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [SampleableType F] in
/-- Verified corrupted `ρₗ` are the ones determined by the VRF keys. -/
theorem rho_eq_magicRho (sl : Slot d F G) (hρ : F) (ρ : Fin (d + 1) → F)
    (hver : ∀ l, l ≠ h → RhoOk S.g (sl.pub l) hρ (ρ l)) :
    Function.update ρ h (sl.sec.a + sl.sec.b * hρ) = magicRho S h hg sl hρ := by
  funext l
  by_cases hl : l = h
  · subst hl; simp [magicRho]
  · rw [Function.update_of_ne hl]
    simp only [magicRho, hl, ite_false]
    apply hg.smul_gen_injective_iff.1
    rw [hver l hl, add_smul, mul_comm, mul_smul, hg.dlog_smul_gen, hg.dlog_smul_gen]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem toCbarH_closeSession (hs : HState d π F G M) (sid : ℕ) (ss : Session F M) :
    toCbarH (closeSession hs sid ss) = closeSession (toCbarH hs) sid ss := rfl

/-- The hop-(d) invariant on simulator states. -/
def InvD (st : XState d π F G Ctx M) : Prop :=
  EmptyBeforeReady st.1.2 ∧
  (st.1.2.ready = true → st.1.2.Yh = st.1.2.share • S.g) ∧
  (st.1.2.bcast h).commitment = commit S.g st.1.2.coeffs ∧
  st.2.ses.length = st.1.2.sessions.length ∧
  (∀ (i : ℕ) (ss : Session F M) (g : GhostSess d π F G Ctx M), st.1.2.sessions[i]? = some ss →
    st.2.ses[i]? = some g → g.prog = true →
    ∃ sl, st.1.2.slots[ss.slot]? = some sl ∧ g.pt = sessPt S h hg st.1.2.Y ss.m sl ss.hρ ∧
      st.1.1 g.pt = some (sl.sec.cbar / lam S h)) ∧
  (∀ g ∈ st.2.ses, g.prog = false → st.2.bad = true)

/-- **Signing round 2 of hop (d)**: with no collision, the simulator's answer is the honest one. -/
theorem sign2_dom (sid : ℕ) (ρ : Fin (d + 1) → F) (st : XState d π F G Ctx M)
    (hinv : InvD S h hg st) (hbad : st.2.bad = false) :
    (fun z => (z.1, toCbar z.2)) <$> (simImpl S h hg (.inr (.sign2 sid ρ))).run st =ᵈ
      (cbarImpl S h hg (.inr (.sign2 sid ρ))).run (toCbar st) := by
  let : MeasurableSpace (Option F × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := Option F × XState d π F G Ctx M) ?_
  congr 1
  simp only [simImpl, cbarImpl, hybridImpl_run_inr _ _ (GQuery.sign2 sid ρ) (by simp)]
  have hr : (toCbarH st.1.2).ready = st.1.2.ready := rfl
  simp only [progStep, progWith, toCbar, hr, map_bind, map_pure]
  by_cases hrd : st.1.2.ready
  · simp only [hrd, ite_true, simSign2Prog, sign2Prog, sessionSlot_toCbarH]
    cases hss : sessionSlot st.1.2 sid with
    | none => simp [toCbarH]
    | some x =>
      obtain ⟨ss, sl⟩ := x
      simp only [Option.map_some]
      by_cases ho : ss.isOpen
      · simp only [ho, ite_true]
        by_cases hv : ∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)
        · have hv' : decide (∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)) = true := by
            simpa using hv
          simp only [hv', ite_true]
          obtain ⟨-, -, -, hlen, hprog, hbadp⟩ := hinv
          have hss' := hss
          unfold sessionSlot at hss'
          cases hsi : st.1.2.sessions[sid]? with
          | none => simp [hsi] at hss'
          | some ss0 =>
            simp only [hsi, Option.bind_some] at hss'
            cases hsl : st.1.2.slots[ss0.slot]? with
            | none => simp [hsl] at hss'
            | some sl0 =>
              simp only [hsl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hss'
              obtain ⟨h1, h2⟩ := hss'
              subst ss0; subst sl0
              have hsid : sid < st.2.ses.length := by
                rw [hlen]; exact (List.getElem?_eq_some_iff.1 hsi).1
              obtain ⟨g, hg'⟩ : ∃ g, st.2.ses[sid]? = some g :=
                ⟨_, List.getElem?_eq_getElem hsid⟩
              have hgp : g.prog = true := by
                by_contra hc
                have := hbadp g (List.mem_of_getElem? hg') (by simpa using hc)
                rw [hbad] at this; exact absurd this (by simp)
              obtain ⟨sl1, hsl1, hpt, hcache⟩ := hprog sid ss g hsi hg' hgp
              rw [hsl] at hsl1
              obtain rfl := Option.some.inj hsl1
              have hx : HDom.two
                  (groupCommit sl.pub (Function.update ρ h (sl.sec.a + sl.sec.b * ss.hρ)))
                  st.1.2.Y ss.m =
                      g.pt (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) := by
                rw [hpt, sessPt, rho_eq_magicRho S h hg sl ss.hρ ρ hv]
              have hro : ∀ (c : (HSpec d π F G Ctx M).QueryCache), c g.pt =
                  some (sl.sec.cbar / lam S h) →
                  (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (ro g.pt)).run c =
                    pure (sl.sec.cbar / lam S h, c) := fun c hc => by
                have e : (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (ro g.pt)).run c =
                    ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) g.pt).run c := by
                  simp [ro]
                rw [e]
                exact QueryImpl.withCaching_run_some uniformSampleImpl hc
              simp only [toCbarSec, toCbarH, simulateQ_bind, StateT.run_bind, hx, hro _ hcache,
                pure_bind, simulateQ_pure, StateT.run_pure]
              congr 3
              have hl := lam_ne_zero S h
              field_simp
              ring
        · have hv' : decide (∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)) = false := by
            simpa using hv
          simp [hv', toCbarH_closeSession]
      · simp [ho, toCbarH]
  · simp [hrd]

/-! ## The simulator preserves the invariant -/

/-- What a session contributes to the invariant: its tuple, message and binding hash. -/
def Session.key (ss : Session F M) : ℕ × M × F := (ss.slot, ss.m, ss.hρ)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- **Frame lemma for the hop-(d) invariant**: a step that grows the cache, keeps the ghost and the
KeyGen fields, keeps every session's key and only appends tuples preserves the invariant. -/
theorem invD_frame (st : XState d π F G Ctx M) (hinv : InvD S h hg st)
    (c' : (HSpec d π F G Ctx M).QueryCache) (hle : st.1.1 ≤ c') (hs' : HState d π F G M)
    (hready : hs'.ready = st.1.2.ready) (hY : hs'.Y = st.1.2.Y) (hYh : hs'.Yh = st.1.2.Yh)
    (hshare : hs'.share = st.1.2.share) (hco : hs'.coeffs = st.1.2.coeffs)
    (hbc : hs'.bcast = st.1.2.bcast)
    (hses : ∀ i : ℕ, (hs'.sessions[i]?).map Session.key = (st.1.2.sessions[i]?).map Session.key)
    (hslots : ∀ (j : ℕ) (sl : Slot d F G), st.1.2.slots[j]? = some sl → hs'.slots[j]? = some sl)
    (hemp : hs'.ready = false → hs'.slots = [] ∧ hs'.pend = none) :
    InvD S h hg ((c', hs'), st.2) := by
  obtain ⟨hE, hYs, hK, hL, hP, hB⟩ := hinv
  have hlen : hs'.sessions.length = st.1.2.sessions.length := by
    apply Nat.le_antisymm
    · by_contra hc
      push Not at hc
      have := hses st.1.2.sessions.length
      rw [List.getElem?_eq_getElem hc, List.getElem?_eq_none (le_refl _)] at this
      simp at this
    · by_contra hc
      push Not at hc
      have := hses hs'.sessions.length
      rw [List.getElem?_eq_none (le_refl _), List.getElem?_eq_getElem hc] at this
      simp at this
  refine ⟨fun hr => ?_, fun hr => ?_, ?_, ?_, ?_, hB⟩
  · obtain ⟨h1, h2⟩ := hemp hr
    refine ⟨h1, h2, ?_⟩
    have := (hE (hready ▸ hr)).2.2
    exact List.eq_nil_of_length_eq_zero (by rw [hlen, this]; rfl)
  · simp only [hYh, hshare]; exact hYs (hready ▸ hr)
  · simp only [hbc, hco]; exact hK
  · simp only [hlen]; exact hL
  · intro i ss g hss hg hp
    have hkey := hses i
    rw [hss] at hkey
    obtain ⟨ss0, hss0, hk⟩ : ∃ ss0, st.1.2.sessions[i]? = some ss0 ∧ ss0.key = ss.key := by
      cases h0 : st.1.2.sessions[i]? with
      | none => simp [h0] at hkey
      | some ss0 => exact ⟨ss0, rfl, by simpa [h0] using hkey.symm⟩
    obtain ⟨sl, hsl, hpt, hc⟩ := hP i ss0 g hss0 hg hp
    simp only [Session.key, Prod.mk.injEq] at hk
    obtain ⟨hk1, hk2, hk3⟩ := hk
    refine ⟨sl, ?_, ?_, ?_⟩
    · rw [← hk1]; exact hslots _ _ hsl
    · rw [hpt, hY, hk2, hk3]
    · exact hle hc


omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- After a successful share check, the honest verification share is `sₕ • g`. -/
theorem kg3_Yh (bcast : Fin (d + 1) → Round1Msg (d + 1) F G) (coeffs : Fin (d + 1) → F)
    (sh : Fin (d + 1) → F) (hK : (bcast h).commitment = commit S.g coeffs)
    (hok : ∀ l, l ≠ h → ShareValid S.g (bcast l).commitment (S.pt h) (sh l)) :
    ∑ l, evalExp (bcast l).commitment (S.pt h) =
      (evalCoeffs coeffs (S.pt h) + ∑ l, (if l = h then 0 else sh l)) • S.g := by
  rw [add_smul, Finset.sum_smul]
  have : ∀ l, evalExp (bcast l).commitment (S.pt h) =
      (if l = h then evalCoeffs coeffs (S.pt h) • S.g else 0) +
        (if l = h then (0 : F) else sh l) • S.g := by
    intro l
    by_cases hl : l = h
    · subst hl; simp [hK, evalExp_commit]
    · simp only [hl, ite_false, zero_add]
      exact (hok l hl).symm
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp


/-- The frame conditions of `invD_frame` between an honest state and its successor. -/
def Frame (hs hs' : HState d π F G M) : Prop :=
  hs'.ready = hs.ready ∧ hs'.Y = hs.Y ∧ hs'.Yh = hs.Yh ∧ hs'.share = hs.share ∧
    hs'.coeffs = hs.coeffs ∧ hs'.bcast = hs.bcast ∧
    (∀ i : ℕ, (hs'.sessions[i]?).map Session.key = (hs.sessions[i]?).map Session.key) ∧
    (∀ (j : ℕ) (sl : Slot d F G), hs.slots[j]? = some sl → hs'.slots[j]? = some sl) ∧
    (hs'.ready = false → hs'.slots = [] ∧ hs'.pend = none)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem frame_refl (hs : HState d π F G M) (he : EmptyBeforeReady hs) : Frame hs hs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ h => h,
    fun hr => ⟨(he hr).1, (he hr).2.1⟩⟩

theorem invD_of_progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) (hinv : InvD S h hg st) (z : α × XState d π F G Ctx M)
    (hz : z ∈ support (progStep p st))
    (hframe : ∀ w ∈ support (p st.1.2), Frame st.1.2 w.2) : InvD S h hg z.2 := by
  obtain ⟨hgh, hle, hw⟩ := progStep_support p st hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hframe _ hw
  have := invD_frame S h hg st hinv z.2.1.1 hle z.2.1.2 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [← hgh] at this
  exact this


omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem keys_closeSession (hs : HState d π F G M) (sid : ℕ) (ss : Session F M)
    (hss : hs.sessions[sid]? = some ss) (i : ℕ) :
    ((closeSession hs sid ss).sessions[i]?).map Session.key =
        (hs.sessions[i]?).map Session.key := by
  simp only [closeSession, List.getElem?_set]
  split_ifs with h1 h2
  · subst h1; simp [hss, Session.key]
  · simp [List.getElem?_eq_none (by omega : hs.sessions.length ≤ i)] at h2 ⊢
  · rfl

omit [DecidableEq Ctx] in
/-- Frame facts for the simulator's programs other than KeyGen and signing round 1, once KeyGen
has finished. -/
theorem frame_simProg (q : GQuery d π F G M) (hq1 : ∀ m, q ≠ .sign1 m)
    (hs : HState d π F G M) (hr : hs.ready = true) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q hs),
      Frame hs w.2 := by
  have he : EmptyBeforeReady hs := fun h' => by simp [hr] at h'
  intro w hw
  cases q with
  | kg1 =>
    simp only [progWith, realProg, hr, ↓reduceIte, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hw
    subst hw
    exact frame_refl hs he
  | kg2 bc =>
    simp only [progWith, realProg, hr, ↓reduceIte, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hw
    subst hw
    exact frame_refl hs he
  | kg3 sh =>
    simp only [progWith, realProg, hr, ↓reduceIte, MonadAttach.support_pure,
        Set.mem_singleton_iff] at hw
    subst hw
    exact frame_refl hs he
  | prep1 =>
    simp only [progWith, hr, ite_true, simPrep1Prog, mem_support_bind_iff] at hw
    obtain ⟨_, _, _, _, _, _, _, _, hw⟩ := hw
    simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw; subst hw
    exact ⟨by simp [hr], rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ h => h, by simp⟩
  | prep2 Ks =>
    simp only [progWith, realProg, hr, ite_true, prep2Prog] at hw
    cases hp : hs.pend with
    | none =>
      simp only [hp, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact frame_refl hs he
    | some p =>
      simp only [hp, mem_support_bind_iff] at hw
      obtain ⟨_, _, _, _, hw⟩ := hw
      simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw; subst hw
      exact ⟨by simp [hr], rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ h => h, by simp⟩
  | prep3 LJ =>
    simp only [progWith, realProg, hr, ite_true, prep3Prog] at hw
    cases hp : hs.pend with
    | none =>
      simp only [hp, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact frame_refl hs he
    | some p =>
      simp only [hp, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨ok, _, rfl⟩ := hw
      refine ⟨by simp [hr], rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun j sl hj => ?_, by simp⟩
      cases ok
      · simpa using hj
      · simp only [ite_true]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]
        exact hj
  | sign1 m => exact absurd rfl (hq1 m)
  | sign2 sid ρ =>
    simp only [progWith, hr, ite_true, simSign2Prog] at hw
    cases hss : sessionSlot hs sid with
    | none =>
      simp only [hss, MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact frame_refl hs he
    | some x =>
      obtain ⟨ss, sl⟩ := x
      have hss0 : hs.sessions[sid]? = some ss := by
        unfold sessionSlot at hss
        cases h0 : hs.sessions[sid]? with
        | none => simp [h0] at hss
        | some s0 =>
          simp only [h0, Option.bind_some] at hss
          cases h1 : hs.slots[s0.slot]? with
          | none => simp [h1] at hss
          | some s1 =>
            simp only [h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hss
            rw [hss.1]
      simp only [hss] at hw
      have hcl : Frame hs (closeSession hs sid ss) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, keys_closeSession hs sid ss hss0, fun _ _ h => h,
          by simp [closeSession, hr]⟩
      split_ifs at hw
      · simp only [mem_support_bind_iff] at hw
        obtain ⟨_, _, hw⟩ := hw
        simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw; rw [hw]; exact hcl
      · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw; rw [hw]; exact hcl
      · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact frame_refl hs he
  | final m R z =>
    simp only [progWith, realProg, finalProg] at hw
    split_ifs at hw
    · simp only [mem_support_bind_iff] at hw
      obtain ⟨_, _, hw⟩ := hw
      simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact frame_refl hs he
    · simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact frame_refl hs he


/-- KeyGen steps before KeyGen has finished preserve the invariant. -/
theorem invD_kg (q : GQuery d π F G M) (hq : q = .kg1 ∨ (∃ bc, q = .kg2 bc) ∨ ∃ sh, q = .kg3 sh)
    (st : XState d π F G Ctx M) (hinv : InvD S h hg st) (hr : st.1.2.ready = false)
    (z : GQuery.Range q × XState d π F G Ctx M)
    (hz : z ∈ support (progStep (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q)
      st)) : InvD S h hg z.2 := by
  obtain ⟨hgh, -, hw⟩ := progStep_support _ st hz
  obtain ⟨hE, hYs, hK, hL, hP, hB⟩ := hinv
  obtain ⟨hsl, hpn, hses⟩ := hE hr
  have hses0 : st.2.ses = [] := List.eq_nil_of_length_eq_zero (by rw [hL, hses]; rfl)
  -- the successor keeps the (empty) tuples and sessions
  suffices H : z.2.1.2.slots = [] ∧ z.2.1.2.pend = none ∧ z.2.1.2.sessions = [] ∧
      (z.2.1.2.ready = true → z.2.1.2.Yh = z.2.1.2.share • S.g) ∧
      (z.2.1.2.bcast h).commitment = commit S.g z.2.1.2.coeffs by
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    refine ⟨fun _ => ⟨h1, h2, h3⟩, h4, h5, by rw [hgh, hses0, h3]; rfl, ?_, ?_⟩
    · intro i ss g hss; rw [h3] at hss; simp at hss
    · rw [hgh]; exact hB
  rcases hq with rfl | ⟨bc, rfl⟩ | ⟨sh, rfl⟩
  · simp only [progWith, realProg, hr, Bool.false_eq_true, ite_false, kg1Prog,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨a, _, k, _, c, _, hw⟩ := hw
    rw [(Prod.mk.inj hw).2]
    exact ⟨hsl, hpn, hses, fun h' => by simp at h', rfl⟩
  · simp only [progWith, realProg, hr, Bool.false_eq_true, ite_false, kg2Prog,
      mem_support_bind_iff] at hw
    obtain ⟨ok, _, hw⟩ := hw
    split_ifs at hw
    · simp only [support_pure, Set.mem_singleton_iff] at hw
      rw [(Prod.mk.inj hw).2]
      exact ⟨hsl, hpn, hses, fun h' => by simp at h', by simpa using hK⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hw
      rw [(Prod.mk.inj hw).2]
      exact ⟨hsl, hpn, hses, fun h' => by simp [hr] at h', hK⟩
  · simp only [progWith, realProg, hr, Bool.false_eq_true, ite_false, kg3Prog,
      support_pure, Set.mem_singleton_iff] at hw
    rw [(Prod.mk.inj hw).2]
    split_ifs with hok
    · refine ⟨hsl, hpn, hses, fun _ => ?_, hK⟩
      exact kg3_Yh S h _ _ _ hK (by simpa using hok)
    · exact ⟨hsl, hpn, hses, fun h' => by simp [hr] at h', hK⟩


/-- Signing round 1 (programming) preserves the invariant. -/
theorem invD_sign1 (m : M) (st : XState d π F G Ctx M) (hinv : InvD S h hg st)
    (z : Option F × XState d π F G Ctx M) (hz : z ∈ support ((progSign1 S h hg m).run st)) :
    InvD S h hg z.2 := by
  rw [progSign1, sign1With_run] at hz
  split_ifs at hz with hr
  · cases hsl : st.1.2.slots[st.1.2.next]? with
    | none =>
      simp only [hsl, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hinv
    | some sl =>
      have hn : st.1.2.next < st.1.2.slots.length := (List.getElem?_eq_some_iff.1 hsl).1
      simp only [hsl, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hcw : st.1.1 ≤ w.2 := QueryImpl.withCaching_cache_le _ _ _ _ hw
      obtain ⟨hE, hYs, hK, hL, hP, hB⟩ := hinv
      set x : HDom d π F G Ctx M := sessPt S h hg st.1.2.Y m sl w.1
      -- the common part, for a cache `c'` above `w.2` and a collision flag `col`
      have key : ∀ (c' : (HSpec d π F G Ctx M).QueryCache) (col : Bool), w.2 ≤ c' →
          (col = false → c' x = some (sl.sec.cbar / lam S h)) →
          InvD S h hg ((c', { st.1.2 with
            next := st.1.2.next + 1
            sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, w.1, true⟩]
            signed := m :: st.1.2.signed }), (⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩ :
              Ghost d π F G Ctx M)) := by
        intro c' col hwc hprog
        refine ⟨fun h' => by simp [hr] at h', hYs, hK, by simp [hL], ?_, ?_⟩
        · intro i ss g hss hg hp
          by_cases hi : i < st.1.2.sessions.length
          · rw [List.getElem?_append_left hi] at hss
            rw [List.getElem?_append_left (by rw [hL]; exact hi)] at hg
            obtain ⟨sl', hsl', hpt, hc⟩ := hP i ss g hss hg hp
            exact ⟨sl', hsl', hpt, hwc (hcw hc)⟩
          · have hi' : i = st.1.2.sessions.length := by
              have := (List.getElem?_eq_some_iff.1 hss).1
              simp at this; omega
            subst hi'
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hss
            rw [List.getElem?_append_right (by rw [hL]), hL, Nat.sub_self] at hg
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hss hg
            subst hss hg
            have hcol : col = false := by simpa using hp
            exact ⟨sl, hsl, rfl, hprog hcol⟩
        · intro g hg hp
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · simp [hB g hg hp]
          · simp at hp; simp [hp]
      by_cases hcol : Collides w.2 st.2 x
      · simp only [hcol, decide_true, ite_true, pure_bind, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        simpa using key w.2 true le_rfl (by simp)
      · simp only [hcol, decide_false, Bool.false_eq_true, ite_false, pure_bind, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        have hnone : w.2 x = none := by
          by_contra hc; exact hcol (Or.inl (Option.ne_none_iff_isSome.1 hc))
        simpa using key _ false (QueryCache.le_cacheQuery _ hnone) (fun _ => by simp)
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hinv


omit [DecidableEq Ctx] in
theorem frame_simProg_notReady (q : GQuery d π F G M) (hq1 : ∀ m, q ≠ .sign1 m)
    (hkg : q ≠ .kg1 ∧ (∀ bc, q ≠ .kg2 bc) ∧ ∀ sh, q ≠ .kg3 sh)
    (hs : HState d π F G M) (hr : hs.ready = false) (he : EmptyBeforeReady hs) :
    ∀ w ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q hs),
      Frame hs w.2 := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := hkg
  cases q with
  | kg1 => exact absurd rfl h1
  | kg2 bc => exact absurd rfl (h2 bc)
  | kg3 sh => exact absurd rfl (h3 sh)
  | sign1 m => exact absurd rfl (hq1 m)
  | final m R z =>
    simp only [progWith, realProg, finalProg, hr, Bool.false_eq_true, false_and, ↓reduceIte,
        MonadAttach.support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact frame_refl hs he
  | _ =>
    simp only [progWith, hr, Bool.false_eq_true, ↓reduceIte, MonadAttach.support_pure,
        Set.mem_singleton_iff, realProg] at hw
    rw [hw]
    exact frame_refl hs he

/-- **The simulator preserves the hop-(d) invariant.** -/
theorem invD_simImpl : QueryImpl.PreservesInv (simImpl S h hg)
    (InvD (π := π) (Ctx := Ctx) (M := M) S h hg) := by
  intro t st hinv z hz
  rcases t with x | q
  · rw [simImpl, hybridImpl_run_inl] at hz
    refine invD_of_progStep S h hg _ st hinv z hz fun w hw => ?_
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact frame_refl _ hinv.1
  · by_cases hq1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq1
      exact invD_sign1 S h hg m st hinv z hz
    push Not at hq1
    rw [simImpl, hybridImpl_run_inr _ _ q hq1] at hz
    by_cases hr : st.1.2.ready
    · exact invD_of_progStep S h hg _ st hinv z hz (frame_simProg S h q hq1 st.1.2 hr)
    · have hr' : st.1.2.ready = false := by simpa using hr
      by_cases hkg : q = .kg1 ∨ (∃ bc, q = .kg2 bc) ∨ ∃ sh, q = .kg3 sh
      · exact invD_kg S h hg q hkg st hinv hr' z hz
      · push Not at hkg
        exact invD_of_progStep S h hg _ st hinv z hz
          (frame_simProg_notReady S h q hq1 hkg st.1.2 hr' hinv.1)

/-- The collision flag never clears. -/
theorem bad_simImpl : QueryImpl.PreservesInv (simImpl S h hg)
    (fun st : XState d π F G Ctx M => st.2.bad = true) := by
  intro t st hbad z hz
  rcases t with x | q
  · rw [simImpl, hybridImpl_run_inl] at hz
    rw [(progStep_support _ st hz).1]; exact hbad
  · by_cases hq1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq1
      rw [simImpl, hybridImpl_run_sign1, progSign1, sign1With_run] at hz
      split_ifs at hz
      · cases hsl : st.1.2.slots[st.1.2.next]? with
        | none => simp only [hsl, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hbad
        | some sl =>
          simp only [hsl, mem_support_bind_iff] at hz
          obtain ⟨w, _, hz⟩ := hz
          split_ifs at hz <;>
            · simp only [support_pure, Set.mem_singleton_iff, pure_bind] at hz
              subst hz; simp [hbad]
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hbad
    · push Not at hq1
      rw [simImpl, hybridImpl_run_inr _ _ q hq1] at hz
      rw [(progStep_support _ st hz).1]; exact hbad

/-! ## Hop (d): domination until a programming collision -/

omit [DecidableEq Ctx] in
theorem progWith_sim_eq (q : GQuery d π F G M) (hq1 : q ≠ .prep1)
    (hq2 : ∀ sid ρ, q ≠ .sign2 sid ρ) :
    progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q = realProg S h q := by
  funext hs
  cases q <;> first | exact absurd rfl hq1 | exact absurd rfl (hq2 _ _) | rfl

omit [AddCommGroup G] [Module F G] in
theorem progStep_toCbar_comm {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) (hp : p (toCbarH st.1.2) = Prod.map id toCbarH <$> p st.1.2) :
    (fun z => (z.1, toCbar z.2)) <$> progStep p st = progStep p (toCbar st) := by
  simp only [progStep, toCbar, hp, simulateQ_map, StateT.run_map, bind_map_left, map_bind,
    map_pure]
  rfl

/-- **Hop (d), step-wise**: through `toCbar`, the simulator is dominated by the
pre-sampled-challenge game until a programming collision. -/
theorem dominated_sim_cbar :
    QueryImpl.DominatedUntilBad (simImpl S h hg) (cbarImpl S h hg) toCbar
      (InvD (π := π) (Ctx := Ctx) (M := M) S h hg)
      (fun st : XState d π F G Ctx M => st.2.bad = true) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t st hinv hbad => Or.inl ?_
  have hbad' : st.2.bad = false := by simpa using hbad
  rcases t with x | q
  · simp only [simImpl, cbarImpl, hybridImpl_run_inl]
    rw [progStep_toCbar_comm _ st (by simp)]
  · by_cases hq1 : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq1
      simp only [simImpl, cbarImpl, hybridImpl_run_sign1]
      rw [progSign1_toCbar]
      exact EvalDistEq.refl _
    push Not at hq1
    by_cases hp1 : q = .prep1
    · subst hp1; exact prep1_dom S h hg st hinv.2.1
    by_cases hs2 : ∃ sid ρ, q = .sign2 sid ρ
    · obtain ⟨sid, ρ, rfl⟩ := hs2
      exact sign2_dom S h hg sid ρ st hinv hbad'
    push Not at hs2
    simp only [simImpl, cbarImpl]
    rw [hybridImpl_run_inr _ _ q hq1, hybridImpl_inr_eq _ _ q hq1, progWith_sim_eq S h q hp1 hs2,
      progWith_sign2 S h _ q hp1]
    change _ =ᵈ progStep (realProg S h q) (toCbar st)
    rw [← progStep_toCbar_comm _ st (realProg_toCbarH S h q hp1 hs2 hq1 st.1.2 hinv.1)]
    exact EvalDistEq.refl _

/-- **Hop (d)**: from a state satisfying the invariant, with no collision yet, any event of the
pre-sampled-challenge game run from the mapped state is at most the same event, read through
`toCbar`, or a collision, in the simulator's run. -/
theorem cbar_le_sim {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α)
    (st : XState d π F G Ctx M) (hinv : InvD S h hg st)
    (P : α × XState d π F G Ctx M → Prop) :
    Pr{let z ← (simulateQ (cbarImpl S h hg) oa).run (toCbar st)}[P z] ≤
      Pr{let z ← (simulateQ (simImpl S h hg) oa).run st}[P (z.1, toCbar z.2) ∨ z.2.2.bad = true] :=
  (dominated_sim_cbar S h hg).prEvent_simulateQ_run_le_map_or_bad (invD_simImpl S h hg)
    (bad_simImpl S h hg) oa st hinv P

end Frost.ROM.Interactive

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-! ## The signing simulation from the initial state -/

/-- The initial analysis state. -/
def XState.init : XState d π F G Ctx M := ((∅, HState.init), Ghost.init)

omit [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem toCbar_init : toCbar
    (XState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) =
    XState.init := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem invD_init : InvD S h hg (XState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx)
    (M := M)) := by
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h' => by simp [XState.init, HState.init] at h', ?_, rfl,
    fun i ss g hss => by simp [XState.init, HState.init] at hss,
    fun g hg => by simp [XState.init, Ghost.init] at hg⟩
  funext i
  simp [XState.init, HState.init, commit]

omit [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] in
theorem invC_init : InvC (XState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  ⟨fun g hg => by simp [XState.init, Ghost.init] at hg, rfl, le_rfl⟩

/-- **The signing simulation (R5).** The forger's winning probability in the real
FROST-Interactive game is at most the probability that, in the game in which the honest
participant signs without its secret share (`simImpl`, KG20 Algorithm 4), the forger wins or a
programming collision happens. (KeyGen is still the real one here; the corrupted participants'
VRF keys are discrete logarithms in `simImpl`, see the module header of `SignSim`.) -/
theorem realGame_le_sim [Finite F] (A : Forger d π F G Ctx M) :
    Pr{let x ← realGame S h A}[x = true] ≤
      Pr{let z ← (simulateQ (simImpl S h hg) A.toComp).run XState.init}[
        z.1 = true ∨ z.2.2.bad = true] := by
  have := Fintype.ofFinite F
  let : MeasurableSpace (Bool × Ghost d π F G Ctx M) := ⊤
  have hA : Pr{let x ← realGame S h A}[x = true] =
      Pr{let w ← (fun z => (z.1, z.2.2)) <$>
        (simulateQ (ghostImpl S h hg) A.toComp).run XState.init}[w.1 = true] := by
    rw [prEvent_map, realGame, ← real_eq_ghost S h hg A.toComp (∅, HState.init) Ghost.init,
      StateT.run'_eq, prEvent_map]
    rfl
  have hB := (ghost_early_evalDist S h hg A.toComp XState.init rfl).prEvent_eq
    (fun w : Bool × Ghost d π F G Ctx M => w.1 = true)
  have hC := (early_cbar_evalDist S h hg A.toComp XState.init (invC_init) rfl rfl).prEvent_eq
    (fun w : Bool × Ghost d π F G Ctx M => w.1 = true)
  have hD := cbar_le_sim S h hg A.toComp XState.init (invD_init S h hg)
    (fun z => z.1 = true)
  rw [toCbar_init] at hD
  rw [hA, hB, hC, prEvent_map]
  exact hD

end Frost.ROM.Interactive
