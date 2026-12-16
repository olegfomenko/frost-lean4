import Frost.ROM.SignSim
import Frost.ROM.Commute
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
  # The signing-simulation hops (R5)

  The hops between the real FROST-Interactive game and the signing simulator of
  `Frost/ROM/SignSim.lean`, proved with VCVio's stateful-handler tools.

  * Hop (a): the ghost game is a passive extension of the real game (`real_eq_ghost`).
  * Hop (b): querying the session point early does not change the forger's view
    (`ghost_early_evalDist`). Step-wise, `fillEarly` (query every programmed session's point)
    intertwines the two games (`intertwines_ghost_early`); the commutations rest on
    `Frost.ROM.romImpl_comp_swap`.

  Checked claims: `real_eq_ghost`, `intertwines_ghost_early`, `ghost_early_evalDist`, and the
  lemmas they use.
-/

open OracleComp OracleSpec MeasureTheory

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-! ## The early fill and program steps -/

/-- The points of the programmed sessions. -/
def progPts (gh : Ghost d π F G Ctx M) : List (HDom d π F G Ctx M) :=
  (gh.ses.filter (·.prog)).map (·.pt)

/-- Query each point of a list (answers discarded). -/
def queryPts : List (HDom d π F G Ctx M) → OracleComp (RSpec d π F G Ctx M) Unit
  | [] => pure ()
  | x :: xs => do let _ ← ro x; queryPts xs

/-- Run a program on the cache component of an analysis state. -/
def onCache {α : Type} (p : OracleComp (RSpec d π F G Ctx M) α) (st : XState d π F G Ctx M) :
    ProbComp (α × XState d π F G Ctx M) := do
  let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) p).run st.1.1
  pure (z.1, ((z.2, st.1.2), st.2))

/-- The early-query fill: query every programmed session's point. -/
def fillEarly (st : XState d π F G Ctx M) : ProbComp (XState d π F G Ctx M) :=
  Prod.snd <$> onCache (queryPts (progPts st.2)) st

/-- A step that runs a program on the cache, updating the honest state from the program's output
and leaving the ghost alone. -/
def progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) : ProbComp (α × XState d π F G Ctx M) := do
  let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (p st.1.2)).run st.1.1
  pure (z.1.1, ((z.2, z.1.2), st.2))

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The early fill commutes with every step of the form `progStep`. -/
theorem fillEarly_progStep {α : Type} (p : HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) :
    (progStep p st >>= fun z ↦ fillEarly z.2 >>= fun s' ↦ pure (z.1, s')) =ᵈ
      (fillEarly st >>= fun s' ↦ progStep p s') := by
  let : MeasurableSpace (α × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [progStep, fillEarly, onCache, bind_assoc, pure_bind, map_bind, map_pure]
  exact romImpl_comp_swap (p st.1.2) (queryPts (progPts st.2)) st.1.1
    fun z _ c ↦ pure (z.1, ((c, z.2), st.2))

/-! ## The handlers, one step at a time -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- `progStep` of the one-query program `ro x` is a lazy random-oracle query at `x` on the cache;
the honest state and the ghost are unchanged. -/
theorem progStep_ro (x : HDom d π F G Ctx M) (st : XState d π F G Ctx M) :
    progStep (fun hs => (fun v => (v, hs)) <$> ro x) st = (do
      let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1.1
      pure (z.1, ((z.2, st.1.2), st.2))) := by
  simp [progStep, ro]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem roImpl_run (x : HDom d π F G Ctx M) (st : GState d π F G Ctx M) :
    (roImpl x).run st = (do
      let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run st.1
      pure (z.1, (z.2, st.2))) := rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runProg_run {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : GState d π F G Ctx M) :
    (runProg p).run st = (do
      let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (p st.2)).run st.1
      pure (z.1.1, (z.2, z.1.2))) := rfl

theorem ghostImpl_run (t : (Spec d π F G Ctx M).Domain) (st : XState d π F G Ctx M) :
    (ghostImpl S h hg t).run st = (do
      let z ← (gameImpl (realProg S h) t).run st.1
      pure (z.1, (z.2, ghostAux S h hg t st.1 z.1 z.2 st.2))) := rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem gameImpl_run_inr
    (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (q : GQuery d π F G M) (st : GState d π F G Ctx M) :
    (gameImpl prog (.inr q)).run st = (runProg (prog q)).run st := rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem gameImpl_run_inl
    (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (x : HDom d π F G Ctx M) (st : GState d π F G Ctx M) :
    (gameImpl prog (.inl x)).run st = (roImpl x).run st := rfl

theorem ghostImpl_run_inl (x : HDom d π F G Ctx M) (st : XState d π F G Ctx M) :
    (ghostImpl S h hg (.inl x)).run st = progStep (fun hs => (fun v => (v, hs)) <$> ro x) st := by
  rw [progStep_ro, ghostImpl_run, gameImpl_run_inl, roImpl_run]
  simp [ghostAux]

theorem ghostImpl_run_inr (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m)
    (st : XState d π F G Ctx M) :
    (ghostImpl S h hg (.inr q)).run st = progStep (realProg S h q) st := by
  rw [ghostImpl_run, gameImpl_run_inr, runProg_run]
  cases q <;> first | exact absurd rfl (hq _) | simp [ghostAux, progStep]


omit [Field F] [AddCommGroup G] [Module F G] in
/-- On a hash query `x`, an analysis-game handler `hybridImpl prog sign1` is `progStep` of the
one-query program `ro x`. -/
theorem hybridImpl_run_inl (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F))
    (x : HDom d π F G Ctx M) (st : XState d π F G Ctx M) :
    (hybridImpl prog sign1 (.inl x)).run st =
      progStep (fun hs => (fun v => (v, hs)) <$> ro x) st := by
  rw [progStep_ro]
  change (do
    let z ← (roImpl x).run st.1
    pure (z.1, (z.2, st.2))) = _
  simp [roImpl_run]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- On an honest step `q` other than signing round 1, `hybridImpl prog sign1` is `progStep` of
the program `prog q`. -/
theorem hybridImpl_run_inr (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F))
    (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m) (st : XState d π F G Ctx M) :
    (hybridImpl prog sign1 (.inr q)).run st = progStep (prog q) st := by
  have key : (hybridImpl prog sign1 (.inr q)).run st = (do
      let z ← (runProg (prog q)).run st.1
      pure (z.1, (z.2, st.2))) := by
    cases q <;> first | exact absurd rfl (hq _) | rfl
  rw [key, runProg_run]
  simp [progStep]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- On signing round 1, `hybridImpl prog sign1` is `sign1 m`. -/
theorem hybridImpl_run_sign1 (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F)) (m : M) :
    hybridImpl prog sign1 (.inr (.sign1 m)) = sign1 m := rfl

/-! ## Cached points after the fill; collisions -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- After a random-oracle query at `x`, the cached points are the old ones and `x`. -/
theorem ro_run_isSome (x : HDom d π F G Ctx M) (c : (HSpec d π F G Ctx M).QueryCache)
    {z : F × (HSpec d π F G Ctx M).QueryCache}
    (hz : z ∈ support (((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run c))
    (y : HDom d π F G Ctx M) : (z.2 y).isSome ↔ (c y).isSome ∨ y = x := by
  by_cases hy : y = x
  · subst hy
    simp [QueryImpl.withCaching_run_caches _ _ _ _ hz]
  · rw [randomOracle.run_apply_of_ne (Ne.symm hy) c hz]
    simp [hy]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- After querying a list of points, the cached points are the old ones and the list's. -/
theorem queryPts_run_isSome (xs : List (HDom d π F G Ctx M))
    (c : (HSpec d π F G Ctx M).QueryCache) {z : Unit × (HSpec d π F G Ctx M).QueryCache}
    (hz : z ∈ support ((simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (queryPts xs)).run c))
    (y : HDom d π F G Ctx M) : (z.2 y).isSome ↔ (c y).isSome ∨ y ∈ xs := by
  induction xs generalizing c with
  | nil =>
    simp only [queryPts, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz]
  | cons x xs ih =>
    simp only [queryPts, simulateQ_bind, StateT.run_bind, ro, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' : w ∈ support (((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run c) := by
      simpa using hw
    rw [ih w.2 hz, ro_run_isSome x c hw' y]
    simp only [List.mem_cons]
    tauto


omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
theorem queryPts_append (xs ys : List (HDom d π F G Ctx M)) :
    queryPts (xs ++ ys) = (queryPts xs >>= fun _ => queryPts ys) := by
  induction xs with
  | nil => simp [queryPts]
  | cons x xs ih => simp [queryPts, ih]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
theorem progPts_snoc (gh : Ghost d π F G Ctx M) (x : HDom d π F G Ctx M) (b : Bool)
    (bad : Bool) :
    progPts (⟨gh.ses ++ [⟨x, b⟩], bad⟩ : Ghost d π F G Ctx M) =
      progPts gh ++ (if b then [x] else []) := by
  cases b <;> simp [progPts]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
theorem collides_iff (c : (HSpec d π F G Ctx M).QueryCache) (gh : Ghost d π F G Ctx M)
    (x : HDom d π F G Ctx M) : Collides c gh x ↔ (c x).isSome ∨ x ∈ progPts gh := by
  unfold Collides progPts
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro (hc | ⟨g, hg, hp, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨g, ⟨hg, hp⟩, rfl⟩
  · rintro (hc | ⟨g, ⟨hg, hp⟩, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨g, hg, hp, rfl⟩

/-! ## Signing round 1 under the early fill -/

/-- The ghost game's signing round 1, unfolded. -/
theorem ghostImpl_run_sign1 (m : M) (st : XState d π F G Ctx M) :
    (ghostImpl S h hg (.inr (.sign1 m))).run st =
      if st.1.2.ready then
        match st.1.2.slots[st.1.2.next]? with
        | none => pure (none, st)
        | some sl => do
          let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
            (.rho m (commitList sl.pub))).run st.1.1
          let x := sessPt S h hg st.1.2.Y m sl z.1
          let col := decide (Collides z.2 st.2 x)
          pure (some (sl.sec.a + sl.sec.b * z.1), ((z.2, { st.1.2 with
            next := st.1.2.next + 1
            sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
            signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
      else pure (none, st) := by
  rw [ghostImpl_run, gameImpl_run_inr, runProg_run]
  by_cases hr : st.1.2.ready
  · simp only [hr, ite_true, realProg]
    cases hsl : st.1.2.slots[st.1.2.next]? with
    | none =>
      simp [sign1Prog, hsl, ghostAux, ghostSign1Aux, hr]
    | some sl =>
      simp [sign1Prog, hsl, ghostAux, ghostSign1Aux, hr, ro]
  · simp [hr, realProg, ghostAux, ghostSign1Aux]


omit [Field F] [AddCommGroup G] [Module F G] in
theorem run_queryPts_snoc (xs : List (HDom d π F G Ctx M)) (x : HDom d π F G Ctx M) (b : Bool)
    (c : (HSpec d π F G Ctx M).QueryCache) :
    (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
        (queryPts (xs ++ (if b then [x] else [])))).run c = (do
      let w ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (queryPts xs)).run c
      if b then do
        let v ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run w.2
        pure ((), v.2)
      else pure ((), w.2)) := by
  rw [queryPts_append, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun w => ?_
  cases b <;> simp [queryPts, ro]

/-- Signing round 1 with bookkeeping, `sign1With`, unfolded: after KeyGen and with a tuple
available, query `H_ρ`, compute the session point, apply `act` to the cache unless the point
collides, open the session and append the ghost record. -/
theorem sign1With_run
    (act : (HSpec d π F G Ctx M).QueryCache → Slot d F G → HDom d π F G Ctx M →
      ProbComp (HSpec d π F G Ctx M).QueryCache) (m : M) (st : XState d π F G Ctx M) :
    (sign1With S h hg act m).run st =
      if st.1.2.ready then
        match st.1.2.slots[st.1.2.next]? with
        | none => pure (none, st)
        | some sl => do
          let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
            (.rho m (commitList sl.pub))).run st.1.1
          let x := sessPt S h hg st.1.2.Y m sl z.1
          let col := decide (Collides z.2 st.2 x)
          let c ← if col then pure z.2 else act z.2 sl x
          pure (some (sl.sec.a + sl.sec.b * z.1), ((c, { st.1.2 with
            next := st.1.2.next + 1
            sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
            signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
      else pure (none, st) := rfl

/-- **The early fill intertwines the ghost game's signing round 1 with the early game's.** -/
theorem fillEarly_sign1 (m : M) (st : XState d π F G Ctx M) :
    ((ghostImpl S h hg (.inr (.sign1 m))).run st >>= fun z ↦
        fillEarly z.2 >>= fun s' ↦ pure (z.1, s')) =ᵈ
      (fillEarly st >>= fun s' ↦ (earlySign1 S h hg m).run s') := by
  let : MeasurableSpace (Option F × XState d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq (α := Option F × XState d π F G Ctx M) ?_
  rw [ghostImpl_run_sign1]
  simp only [fillEarly, onCache, earlySign1, sign1With_run, bind_assoc, pure_bind, map_bind,
    map_pure]
  by_cases hr : st.1.2.ready
  · simp only [hr, ite_true]
    cases hsl : st.1.2.slots[st.1.2.next]? with
    | none => simp
    | some sl =>
      dsimp only
      set c := st.1.1 with hc
      set gh := st.2 with hgh
      set hs := st.1.2 with hhs
      let X : F → HDom d π F G Ctx M := fun u => sessPt S h hg hs.Y m sl u
      let newHs : F → HState d π F G M := fun u => { hs with
        next := hs.next + 1
        sessions := hs.sessions ++ [⟨m, hs.next, u, true⟩]
        signed := m :: hs.signed }
      let K : F → (HSpec d π F G Ctx M).QueryCache →
          ProbComp (Option F × XState d π F G Ctx M) := fun u c₂ =>
        if decide (Collides c₂ gh (X u)) = true then
          pure (some (sl.sec.a + sl.sec.b * u), ((c₂, newHs u),
            ⟨gh.ses ++ [⟨X u, !decide (Collides c₂ gh (X u))⟩],
              gh.bad || decide (Collides c₂ gh (X u))⟩))
        else do
          let c' ← Prod.snd <$> ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
            (X u)).run c₂
          pure (some (sl.sec.a + sl.sec.b * u), ((c', newHs u),
            ⟨gh.ses ++ [⟨X u, !decide (Collides c₂ gh (X u))⟩],
              gh.bad || decide (Collides c₂ gh (X u))⟩))
      let ρpt : HDom d π F G Ctx M := .rho m (commitList sl.pub)
      calc _ = 𝒟[do
            let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) ρpt).run c
            let w ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
              (queryPts (progPts gh))).run z.2
            K z.1 w.2] := by
            simp only [bind_assoc, pure_bind]
            refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
            rw [progPts_snoc, run_queryPts_snoc, bind_assoc]
            refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
            have hiff : Collides z.2 gh (X z.1) ↔ Collides w.2 gh (X z.1) := by
              rw [collides_iff, collides_iff, queryPts_run_isSome _ _ hw]; tauto
            by_cases hcw : Collides w.2 gh (X z.1)
            · have hcz := hiff.2 hcw
              simp only [X] at hcw hcz
              simp [K, hcw, hcz, X, newHs, hr]
            · have hcz : ¬ Collides z.2 gh (X z.1) := fun h' => hcw (hiff.1 h')
              simp only [X] at hcw hcz
              simp [K, hcw, hcz, X, newHs, hr]
        _ = 𝒟[do
            let w ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
              (queryPts (progPts gh))).run c
            let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) ρpt).run w.2
            K z.1 z.2] :=
          romImpl_step_comp_swap (H := HSpec d π F G Ctx M) (.inr ρpt) (queryPts (progPts gh)) c
            fun u _ c₂ => K u c₂
        _ = _ := by simp only [K, newHs, X, ρpt, hr]
  · simp [hr]

/-! ## Hop (b): the ghost game and the early game -/

/-- **Hop (b), step-wise**: the early fill intertwines the ghost game with the early game. -/
theorem intertwines_ghost_early :
    QueryImpl.IntertwinesOn (fun _ => True) (fillEarly (d := d) (π := π) (F := F) (G := G)
      (Ctx := Ctx) (M := M)) (ghostImpl S h hg) (earlyImpl S h hg) := by
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t st _ => ?_
  rcases t with x | q
  · rw [ghostImpl_run_inl]
    simp only [earlyImpl]
    simp only [hybridImpl_run_inl]
    exact fillEarly_progStep _ st
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      exact fillEarly_sign1 S h hg m st
    · push Not at hq
      rw [ghostImpl_run_inr S h hg q hq]
      simp only [earlyImpl]
      simp only [hybridImpl_run_inr _ _ q hq]
      exact fillEarly_progStep _ st

omit [Field F] [AddCommGroup G] [Module F G] in
theorem fillEarly_of_progPts_nil (st : XState d π F G Ctx M) (hst : progPts st.2 = []) :
    fillEarly st = pure st := by
  simp [fillEarly, onCache, hst, queryPts]

/-- **Hop (b)**: from a state with no programmed session, the ghost game and the early game give
the same joint distribution of the output and the ghost bookkeeping. -/
theorem ghost_early_evalDist {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α)
    (st : XState d π F G Ctx M) (hst : progPts st.2 = []) :
    (fun z => (z.1, z.2.2)) <$> (simulateQ (ghostImpl S h hg) oa).run st =ᵈ
      (fun z => (z.1, z.2.2)) <$> (simulateQ (earlyImpl S h hg) oa).run st := by
  let : MeasurableSpace (α × Ghost d π F G Ctx M) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  have key := (intertwines_ghost_early S h hg).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa st trivial (γ := α × Ghost d π F G Ctx M)
    (fun a s' => pure (a, s'.2))
  rw [fillEarly_of_progPts_nil st hst, pure_bind] at key
  have hfill : 𝒟[do
      let z ← (simulateQ (ghostImpl S h hg) oa).run st
      let s' ← fillEarly z.2
      pure (z.1, s'.2)] = 𝒟[do
      let z ← (simulateQ (ghostImpl S h hg) oa).run st
      pure (z.1, z.2.2)] := by
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    simp only [fillEarly, onCache, map_bind, bind_assoc, map_pure, pure_bind]
    exact OracleComp.evalDist_bind_const _ _
  rw [hfill] at key
  simpa [map_eq_bind_pure_comp] using key

/-! ## Hop (a): the real game and the ghost game -/

/-- **Hop (a)**: the ghost bookkeeping is passive, so the ghost game has the real game's output
distribution. -/
theorem real_eq_ghost {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α)
    (st : GState d π F G Ctx M) (gh : Ghost d π F G Ctx M) :
    (simulateQ (ghostImpl S h hg) oa).run' (st, gh) =
      (simulateQ (gameImpl (realProg S h)) oa).run' st :=
  OracleComp.extendState_run'_eq _ _ oa st gh

end Frost.ROM.Interactive
