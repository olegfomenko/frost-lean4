import Frost.Fig5.G2Dom

/-!
  # FROST-Interactive, exact Fig. 5: G1 intertwines with G2

  `fill12 s`: G2's state read from G1's, the secrets of each pending batch (round 2 not run)
  drawn fresh (`g`), every other batch's secrets read from G1's cache at their `Hs` points.
  On the invariant `Inv12` (the `Hk` points and the `Hs` points of pending and future batches are
  uncached, those of the other batches are cached), `fill12` intertwines G1 with G2.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

variable [SampleableType F]

/-- A cached answer (`0` if absent). -/
def cv (c : C1 n π NB F G M) (x : D1 n π NB F G M) : F := (c x).getD 0

/-- The batch secrets cached at their `Hs` points. -/
def secC (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) : Fin π → Sec F :=
  secOf (cv c) i b Ks

/-- G0's honest state read from G1's, with the secrets `g i` of `i`'s pending batch. -/
def toSt5 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (g : Fin n → Fin π → Sec F) :
    St5 n π F G M where
  nxt := fun i => π * st.nxt i
  pend := fun i => (st.pend i).map fun p =>
    ⟨π * p.b, if p.Φ = none then g i else secC c i p.b p.Ks, p.Kh, p.Φ, p.Ks⟩
  slots := fun i => (st.slots i).map fun sl => ⟨(secC c i sl.tag.1 sl.tag.2.1 sl.tag.2.2).1, sl.row⟩
  next := st.next
  sess := st.sess
  recs := st.recs.map fun r => ⟨r.i, r.j, r.m, r.B, r.hρ, r.ρ, r.c, r.z, r.δ, r.R⟩
  off := st.off
  fix := st.fix

/-- G1's cache on the game's domain. -/
def c5of (c : C1 n π NB F G M) : C5 n π F G M := QueryCache.ofFn fun x => c (fwd x)

/-- G2's state read from G1's, given the pending secrets. -/
def h12 (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F) : S2 n π F G M :=
  (toSt5 s.1 s.2 g, c5of s.2, s.1.prog)

/-- **The fill**: draw the pending secrets. -/
noncomputable def fill12 (s : St1 n π NB F G M × C1 n π NB F G M) : ProbComp (S2 n π F G M) :=
  (fun g => h12 s g) <$> ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _)

/-- All `Hs` points of a batch. -/
def hsPts (i : Fin n) (b : Fin NB) (Ks : Fin n → F) : List (D1 n π NB F G M) :=
  (List.finRange π).flatMap fun k =>
    [dePt i b Ks k 0, dePt i b Ks k 1, oPt i b Ks k 0, oPt i b Ks k 1, oPt i b Ks k 2,
      oPt i b Ks k 3]

/-- **The invariant.** -/
structure Inv12 (s : St1 n π NB F G M × C1 n π NB F G M) : Prop where
  /-- future `Hk` points are free -/
  hk : ∀ i (b : Fin NB), s.1.nxt i ≤ b → s.2 (kPt i b) = none
  /-- the `Hs` points of future and pending batches are free -/
  hs : ∀ i (b : Fin NB) Ks, (s.1.nxt i ≤ b ∨ ∃ p, s.1.pend i = some p ∧ p.b = b ∧ p.Φ = none) →
    ∀ x ∈ hsPts (M := M) (G := G) i b Ks, s.2 x = none
  /-- a pending batch is the last one -/
  pb : ∀ i p, s.1.pend i = some p → p.b.1 + 1 = s.1.nxt i
  /-- the `Hs` points of a batch past round 2 are cached -/
  cp : ∀ i p, s.1.pend i = some p → p.Φ ≠ none → ∀ x ∈ hsPts (M := M) (G := G) i p.b p.Ks,
    (s.2 x).isSome
  /-- the `Hs` points of a slot are cached -/
  cs : ∀ i sl, sl ∈ s.1.slots i → ∀ x ∈ hsPts (M := M) (G := G) i sl.tag.1 sl.tag.2.1,
    (s.2 x).isSome
  /-- slots come from past batches -/
  sb : ∀ i sl, sl ∈ s.1.slots i → sl.tag.1.1 < s.1.nxt i

/-! ## The generic step -/

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] [DecidableEq F] in
/-- **From an exact step to an intertwined one.** If for every choice `g` of pending secrets the
step `A` from `s`, with its final state read through `h12 · g`, is distributed as `B` from
`h12 s g`, then `A` followed by the fill is distributed as the fill of `s` followed by `B`. -/
theorem step12_of_exact {β : Type} (A : ProbComp (β × (St1 n π NB F G M × C1 n π NB F G M)))
    (B : S2 n π F G M → ProbComp (β × S2 n π F G M)) (s : St1 n π NB F G M × C1 n π NB F G M)
    (h : ∀ g, (fun z => (z.1, h12 z.2 g)) <$> A =ᵈ B (h12 s g)) :
    (A >>= fun z => fill12 z.2 >>= fun s' => pure (z.1, s')) =ᵈ (fill12 s >>= fun s' => B s') := by
  unfold fill12
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun g => ?_)
  refine EvalDistEq.trans ?_ (h g)
  simp [map_eq_bind_pure_comp]

/-! ## The random oracle on the game's points -/

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem c5of_cacheQuery (c : C1 n π NB F G M) (x : D5 n π F G M) (u : F) :
    c5of (c.cacheQuery (fwd x) u) = (c5of c).cacheQuery x u := by
  ext y : 1
  by_cases hy : y = x
  · subst hy; simp [c5of]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    simp only [c5of, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (fun h => hy (by simpa [fwd] using h))]

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem cv_cacheQuery_fwd (c : C1 n π NB F G M) (x : D5 n π F G M) (u : F) (y : D1 n π NB F G M)
    (hy : y ≠ fwd x) : cv (c.cacheQuery (fwd x) u) y = cv c y := by
  simp [cv, QueryCache.cacheQuery_of_ne _ _ hy]

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secC_cacheQuery_fwd (c : C1 n π NB F G M) (x : D5 n π F G M) (u : F) :
    secC (c.cacheQuery (fwd x) u) = secC c := by
  funext i b Ks k
  simp only [secC, secOf]
  rw [cv_cacheQuery_fwd _ _ _ _ (by simp [dePt, fwd]),
      cv_cacheQuery_fwd _ _ _ _ (by simp [dePt, fwd]),
    cv_cacheQuery_fwd _ _ _ _ (by simp [oPt, fwd]), cv_cacheQuery_fwd _ _ _ _ (by simp [oPt, fwd]),
    cv_cacheQuery_fwd _ _ _ _ (by simp [oPt, fwd]), cv_cacheQuery_fwd _ _ _ _ (by simp [oPt, fwd])]

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem toSt5_cacheQuery_fwd (st : St1 n π NB F G M) (c : C1 n π NB F G M) (x : D5 n π F G M)
    (u : F) (g : Fin n → Fin π → Sec F) :
    toSt5 st (c.cacheQuery (fwd x) u) g = toSt5 st c g := by
  simp only [toSt5, secC_cacheQuery_fwd]

omit [AddCommGroup G] [Module F G] in
/-- One query at a game point: G1 against G2. -/
theorem ro_fwd (st : St1 n π NB F G M) (c : C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (x : D5 n π F G M) :
    (fun w => (w.1, (toSt5 st w.2 g, c5of w.2))) <$>
        ((H1 n π NB F G M).randomOracle (fwd x)).run c =
      (fun w => (w.1, (toSt5 st c g, w.2))) <$> ((H5 n π F G M).randomOracle x).run (c5of c) := by
  rw [randomOracle.run_eq, randomOracle.run_eq]
  have hc : (c5of c) x = c (fwd x) := by simp [c5of]
  rw [hc]
  rcases c (fwd x) with _ | v
  · simp only [map_bind, map_pure]
    refine bind_congr fun u => ?_
    rw [toSt5_cacheQuery_fwd, c5of_cacheQuery]
  · simp

/-! ## Programs on the game's points -/

/-- A query of G0's runtime, asked by G1 (coins are never asked). -/
def tau (prog : List ((Fin π → KT G) × F)) :
    QueryImpl (RS5 n π F G M) (OracleComp (H1 n π NB F G M))
  | .inl m => pure (0 : Fin (m + 1))
  | .inr x => valM prog x

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
/-- G1's answer `valM` at a point of the game's domain, by cases on `progv`: the programmed value
if there is one, else the oracle query `q1 (fwd x)`. This is the shape of `valRO`, G2's answer. -/
theorem valM_progv (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    valM (NB := NB) prog x = match progv prog x with
      | some v => pure v
      | none => q1 (fwd x) := by
  rcases x with a | b | Kb | c | f <;> rfl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **A program on the game's points**, run by G1 and by G2. -/
theorem sim_fwd (prog : List ((Fin π → KT G) × F)) {α γ : Type}
    (p : OracleComp (RS5 n π F G M) α)
    (hp : p.IsQueryBoundP (fun t => t.isLeft = true) 0)
    (Fo : α → C1 n π NB F G M → γ) (hF : ∀ a c x u, Fo a (c.cacheQuery (fwd x) u) = Fo a c) :
    ∀ c, (fun w => (Fo w.1 w.2, c5of w.2)) <$>
        (simulateQ (H1 n π NB F G M).randomOracle (simulateQ (tau prog) p)).run c =
      (fun w => (Fo w.1 c, w.2)) <$> (simulateQ (valRO prog) p).run (c5of c) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro c; simp
  | query_bind t k ih =>
    intro c
    rw [isQueryBoundP_query_bind_iff] at hp
    rcases t with u | x
    · simp at hp
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hp
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      have h1 : tau (NB := NB) prog (.inr x) = valM prog x := rfl
      have h2 : valRO prog (.inr x) = (match progv prog x with
          | some v => pure v
          | none => (H5 n π F G M).romImpl (.inr x) : StateT _ ProbComp F) := rfl
      rw [h1, h2, valM_progv]
      rcases hpx : progv prog x with _ | v
      · simp only [q1, simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
        rw [randomOracle.run_eq, randomOracle.run_eq]
        have hc : (c5of c) x = c (fwd x) := by simp [c5of]
        rw [hc]
        rcases c (fwd x) with _ | v
        · simp only [bind_assoc, pure_bind]
          refine bind_congr fun u => ?_
          have := ih u (hp.2 u) (c.cacheQuery (fwd x) u)
          rw [c5of_cacheQuery] at this
          rw [this]
          simp only [hF]
        · simp only [pure_bind]
          exact ih v (hp.2 v) c
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact ih v (hp.2 v) c

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem toSt5_cq (st : St1 n π NB F G M) (g : Fin n → Fin π → Sec F) (c : C1 n π NB F G M)
    (x : D5 n π F G M) (u : F) : toSt5 st (c.cacheQuery (fwd x) u) g = toSt5 st c g :=
  toSt5_cacheQuery_fwd st c x u g

omit [AddCommGroup G] [Module F G] in
/-- **An ordinary step**: G1's program reads cached secrets and then asks game points only. -/
theorem ord_step {β : Type}
    (code1 : St1 n π NB F G M → OracleComp (H1 n π NB F G M) (β × St1 n π NB F G M))
    (code2 : St5 n π F G M → OracleComp (RS5 n π F G M) (β × St5 n π F G M))
    (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (p5 : OracleComp (RS5 n π F G M) (β × St1 n π NB F G M))
    (hp5 : p5.IsQueryBoundP (fun t => t.isLeft = true) 0)
    (h1 : (simulateQ (H1 n π NB F G M).randomOracle (code1 s.1)).run s.2 =ᵈ
      (simulateQ (H1 n π NB F G M).randomOracle (simulateQ (tau s.1.prog) p5)).run s.2)
    (h2 : code2 (toSt5 s.1 s.2 g) = (fun y => (y.1, toSt5 y.2 s.2 g)) <$> p5)
    (hprog : ∀ y ∈ support p5, y.2.prog = s.1.prog) :
    (fun z => (z.1, h12 z.2 g)) <$> (run1 code1) s =ᵈ (run2 code2) (h12 s g) := by
  have e1 : (fun z => (z.1, h12 z.2 g)) <$> (run1 code1) s =
      (fun w => (w.1.1, (w.1.2.1, w.2, w.1.2.2))) <$> ((fun w =>
        ((w.1.1, (toSt5 w.1.2 w.2 g, w.1.2.prog)), c5of w.2)) <$>
        (simulateQ (H1 n π NB F G M).randomOracle (code1 s.1)).run s.2) := by
    simp [run1, h12, map_eq_bind_pure_comp]
  rw [e1]
  have hmap : ∀ {X Y : ProbComp ((β × St1 n π NB F G M) × C1 n π NB F G M)}, X =ᵈ Y →
      ∀ {γ : Type} (f : (β × St1 n π NB F G M) × C1 n π NB F G M → γ), f <$> X =ᵈ f <$> Y := by
    intro X Y h γ f
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact h.bind_left (pure ∘ f)
  rw [Functor.map_map]
  refine (hmap h1 _).trans ?_
  have hs := congrArg (fun Z => (fun w : (β × (St5 n π F G M × List ((Fin π → KT G) × F))) ×
      C5 n π F G M => (w.1.1, (w.1.2.1, w.2, w.1.2.2))) <$> Z)
    (sim_fwd s.1.prog p5 hp5 (fun y c => (y.1, (toSt5 y.2 c g, y.2.prog)))
      (fun a c x u => by simp only [toSt5_cq]) s.2)
  simp only [Functor.map_map] at hs
  refine EvalDistEq.trans (by rw [show _ = _ from hs]) ?_
  have e2 : (run2 code2) (h12 s g) = (fun z => (z.1.1, (toSt5 z.1.2 s.2 g, z.2, s.1.prog))) <$>
      (simulateQ (valRO s.1.prog) p5).run (c5of s.2) := by
    change (do
      let z ← (simulateQ (valRO s.1.prog) (code2 (toSt5 s.1 s.2 g))).run (c5of s.2)
      pure (z.1.1, (z.1.2, z.2, s.1.prog))) = _
    rw [h2, simulateQ_map, StateT.run_map]
    simp [map_eq_bind_pure_comp]
  rw [e2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have := hprog z.1 (mem_support_run_fst _ _ _ z hz)
  simp [this]

/-! ## Cached secrets -/

omit [AddCommGroup G] [Module F G] in
theorem ro1_cached (c : C1 n π NB F G M) (x : D1 n π NB F G M) (h : (c x).isSome) :
    (simulateQ (H1 n π NB F G M).randomOracle (q1 x)).run c = pure (cv c x, c) := by
  simp only [q1, simulateQ_spec_query]
  rw [randomOracle.run_eq]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv]
  simp [cv, hv]

omit [AddCommGroup G] [Module F G] in
theorem ro1_cached_bind {β : Type} (c : C1 n π NB F G M) (x : D1 n π NB F G M) (h : (c x).isSome)
    (k : F → OracleComp (H1 n π NB F G M) β) :
    (simulateQ (H1 n π NB F G M).randomOracle (q1 x >>= k)).run c =
      (simulateQ (H1 n π NB F G M).randomOracle (k (cv c x))).run c := by
  rw [simulateQ_bind, StateT.run_bind, ro1_cached c x h, pure_bind]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem mem_hsPts (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) :
    dePt i b Ks k 0 ∈ hsPts (M := M) (G := G) i b Ks ∧ dePt i b Ks k 1 ∈
        hsPts (M := M) (G := G) i b Ks ∧
    oPt i b Ks k 0 ∈ hsPts (M := M) (G := G) i b Ks ∧ oPt i b Ks k 1 ∈
        hsPts (M := M) (G := G) i b Ks ∧
    oPt i b Ks k 2 ∈ hsPts (M := M) (G := G) i b Ks ∧ oPt i b Ks k 3 ∈
        hsPts (M := M) (G := G) i b Ks := by
  simp only [hsPts, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩, ⟨k, ?_⟩, ⟨k, ?_⟩, ⟨k, ?_⟩, ⟨k, ?_⟩⟩ <;> simp

omit [AddCommGroup G] [Module F G] in
theorem secQ_cached {β : Type} (c : C1 n π NB F G M) (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π)
    (h : ∀ x ∈ hsPts (M := M) (G := G) i t.1 t.2.1, (c x).isSome)
    (k : F × F × F × F → OracleComp (H1 n π NB F G M) β) :
    (simulateQ (H1 n π NB F G M).randomOracle (secQ i t >>= k)).run c =
      (simulateQ (H1 n π NB F G M).randomOracle (k (secC c i t.1 t.2.1 t.2.2).1)).run c := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := mem_hsPts (M := M) (G := G) i t.1 t.2.1 t.2.2
  unfold secQ
  simp only [bind_assoc, pure_bind]
  rw [ro1_cached_bind c _ (h _ h0), ro1_cached_bind c _ (h _ h1), ro1_cached_bind c _ (h _ h2),
    ro1_cached_bind c _ (h _ h3)]
  rfl

omit [AddCommGroup G] [Module F G] in
theorem secM_cached {β : Type} (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (h : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, (c x).isSome)
    (k : List (Sec F) → OracleComp (H1 n π NB F G M) β) :
    (simulateQ (H1 n π NB F G M).randomOracle (secM i b Ks >>= k)).run c =
      (simulateQ (H1 n π NB F G M).randomOracle
        (k ((List.finRange π).map (secC c i b Ks)))).run c := by
  unfold secM
  suffices hl : ∀ (L : List (Fin π)) (k : List (Sec F) → OracleComp (H1 n π NB F G M) β),
      (simulateQ (H1 n π NB F G M).randomOracle ((L.mapM fun k => do
        let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
        let e ← q1 (dePt i b Ks k 1)
        let a ← q1 (oPt i b Ks k 0)
        let b' ← q1 (oPt i b Ks k 1)
        let ka ← q1 (oPt i b Ks k 2)
        let kb ← q1 (oPt i b Ks k 3)
        pure ((d, e, a, b'), (ka, kb))) >>= k)).run c =
      (simulateQ (H1 n π NB F G M).randomOracle (k (L.map (secC c i b Ks)))).run c from hl _ k
  intro L
  induction L with
  | nil => intro k; simp
  | cons a L ih =>
    intro k
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_hsPts (M := M) (G := G) i b Ks a
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    rw [ro1_cached_bind c _ (h _ h0), ro1_cached_bind c _ (h _ h1), ro1_cached_bind c _ (h _ h2),
      ro1_cached_bind c _ (h _ h3), ro1_cached_bind c _ (h _ h4), ro1_cached_bind c _ (h _ h5)]
    rw [ih]
    rfl

omit [DecidableEq F] [SampleableType F] in
theorem secFn_map (f : Fin π → Sec F) : secFn ((List.finRange π).map f) = f := by
  funext k
  simp [secFn, List.getD_eq_getElem?_getD]

/-! ## Ordinary steps -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
/-- A hash query `hq5 x` of G0's runtime, translated by `tau`, is G1's answer `valM prog x`. -/
theorem simulateQ_tau_hq5 (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M) :
    simulateQ (tau (NB := NB) prog) (hq5 x) = valM prog x := by
  simp [hq5, tau]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem nocoin_hq5 {β : Type} (x : D5 n π F G M) (f : F → β) :
    (f <$> hq5 x).IsQueryBoundP (fun t => t.isLeft = true) 0 := by
  rw [map_eq_bind_pure_comp]
  unfold hq5
  rw [isQueryBoundP_query_bind_iff]
  simp

variable (sh : Fin n → F) (Y : G)

/-- A hash query of the forger is an exact step: for every `g`, G1's handler `implG1` from `s`,
with its final state read through `h12 · g`, is distributed as G2's handler `impl2` from
`h12 s g`. No invariant is needed. -/
theorem exact_hash (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (x : D5 n π F G M) :
    (fun z => (z.1, h12 z.2 g)) <$> (implG1 S e (NB := NB) sh Y (.inl (.inl x))).run s =ᵈ
      (impl2 S e NB sh Y (.inl (.inl x))).run (h12 s g) := by
  refine ord_step (fun st => do let v ← valM st.prog x; pure (v, st))
    (fun st => (fun c => (c, st)) <$> hq5 x) s g ((fun v => (v, s.1)) <$> hq5 x)
    (nocoin_hq5 x _) ?_ ?_ ?_
  · have : simulateQ (tau (NB := NB) s.1.prog) ((fun v => (v, s.1)) <$> hq5 x) =
        (do let v ← valM s.1.prog x; pure (v, s.1)) := by
      rw [simulateQ_map, simulateQ_tau_hq5, map_eq_bind_pure_comp]; rfl
    rw [this]
  · simp [Functor.map_map]
  · intro y hy
    rw [support_map, Set.mem_image] at hy
    obtain ⟨_, -, rfl⟩ := hy; rfl

/-- The final `H₂` query is an exact step: for every `g`, `implG1` from `s`, read through
`h12 · g`, is distributed as `impl2` from `h12 s g`. No invariant is needed. -/
theorem exact_fin (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (mR : M × G) :
    (fun z => (z.1, h12 z.2 g)) <$> (implG1 S e (NB := NB) sh Y (.inr mR)).run s =ᵈ
      (impl2 S e NB sh Y (.inr mR)).run (h12 s g) := by
  refine ord_step (fun st => (fun c => (c, st)) <$> q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)))
    (fun st => (fun c => (c, st)) <$> hq5 (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)) s g
    ((fun v => (v, s.1)) <$> hq5 (qTwo mR.2 (Y + s.1.off.1 • S.g) mR.1))
    (nocoin_hq5 _ _) ?_ ?_ ?_
  · simp only [simulateQ_map, simulateQ_tau_hq5]
    rfl
  · simp [Functor.map_map, toSt5]
  · intro y hy
    rw [support_map, Set.mem_image] at hy
    obtain ⟨_, -, rfl⟩ := hy; rfl

/-- The key-offset request `setOff Δ δ` is an exact step: for every `g`, `implG1` from `s`, read
through `h12 · g`, is distributed as `impl2` from `h12 s g`. No invariant is needed. -/
theorem exact_setOff (s : St1 n π NB F G M × C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (Δ : F) (δ : Fin n → F) :
    (fun z => (z.1, h12 z.2 g)) <$>
        (implG1 S e (NB := NB) sh Y (.inl (.inr (.setOff Δ δ)))).run s =ᵈ
      (impl2 S e NB sh Y (.inl (.inr (.setOff Δ δ)))).run (h12 s g) := by
  refine ord_step (fun st => pure ((), setOff1 st Δ δ)) (fun st => pure ((), setOff5 st Δ δ)) s g
    (pure ((), setOff1 s.1 Δ δ)) (by simp) ?_ ?_ ?_
  · simp
  · simp only [map_pure]
    congr 2
    unfold setOff1 setOff5
    by_cases hf : s.1.fix <;> simp [hf, toSt5]
  · intro y hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    unfold setOff1
    split_ifs <;> rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
theorem RowOk_iff (i : Fin n) (sl : Slot1 n π NB F G) (sec : F × F × F × F) (B : CL n G) :
    RowOk i (⟨sec, sl.row⟩ : Slot5 n F G) B ↔ RowOk1 i sl B := Iff.rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem slots_toSt5 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (i : Fin n) (j : ℕ) :
    ((toSt5 st c g).slots i)[j]? = ((st.slots i)[j]?).map
      fun sl => ⟨(secC c i sl.tag.1 sl.tag.2.1 sl.tag.2.2).1, sl.row⟩ := by
  simp [toSt5]

/-- On the invariant, `sign1 i m B` is an exact step: for every `g`, `implG1` from `s`, read
through `h12 · g`, is distributed as `impl2` from `h12 s g`. The slot's secrets, which G1 queries
at their `Hs` points, are cached by `Inv12.cs`. -/
theorem exact_sign1 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (g : Fin n → Fin π → Sec F) (i : Fin n) (m : M) (B : CL n G) :
    (fun z => (z.1, h12 z.2 g)) <$>
        (implG1 S e (NB := NB) sh Y (.inl (.inr (.sign1 i m B)))).run s =ᵈ
      (impl2 S e NB sh Y (.inl (.inr (.sign1 i m B)))).run (h12 s g) := by
  by_cases hc : i ∈ corrSet e
  · refine ord_step (sign1O e i m B) (sign1G e i m B) s g (pure (none, s.1)) (by simp) ?_ ?_ ?_
    · simp [sign1O, hc]
    · simp [sign1G, hc]
    · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
  · rcases hsl : (s.1.slots i)[s.1.next i]? with _ | sl
    · refine ord_step (sign1O e i m B) (sign1G e i m B) s g (pure (none, s.1)) (by simp) ?_ ?_ ?_
      · simp [sign1O, hc, hsl]
      · simp [sign1G, hc, hsl, toSt5]
      · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · have hmem : sl ∈ s.1.slots i := List.mem_of_getElem? hsl
      by_cases hr : RowOk1 i sl B
      · set sc := (secC s.2 i sl.tag.1 sl.tag.2.1 sl.tag.2.2).1 with hsc
        refine ord_step (sign1O e i m B) (sign1G e i m B) s g
          ((fun hρ => (some (sc.2.2.1 + sc.2.2.2 * hρ), { s.1 with
            next := Function.update s.1.next i (s.1.next i + 1)
            sess := Function.update s.1.sess i (Function.update (s.1.sess i) (s.1.next i)
              (some (m, B, hρ))) })) <$> hq5 (qRho m B)) (nocoin_hq5 _ _) ?_ ?_ ?_
        · simp only [sign1O, hc, ite_false, hsl, hr, ite_true]
          rw [secQ_cached s.2 i sl.tag (hs.cs i sl hmem)]
          rw [simulateQ_map, simulateQ_tau_hq5, map_eq_bind_pure_comp]
          rfl
        · simp only [sign1G, hc, ite_false, slots_toSt5,
            show (toSt5 s.1 s.2 g).next = s.1.next from rfl, hsl, Option.map_some]
          rw [ite_eq_left ((RowOk_iff i sl _ B).mpr hr)]
          simp only [map_eq_bind_pure_comp]
          rfl
        · intro y hy
          rw [support_map, Set.mem_image] at hy
          obtain ⟨_, -, rfl⟩ := hy; rfl
      · refine ord_step (sign1O e i m B) (sign1G e i m B) s g (pure (none, s.1)) (by simp) ?_ ?_ ?_
        · simp [sign1O, hc, hsl, hr]
        · simp only [sign1G, hc, ite_false, slots_toSt5,
            show (toSt5 s.1 s.2 g).next = s.1.next from rfl, hsl, Option.map_some]
          rw [ite_eq_right (fun h => hr ((RowOk_iff i sl _ B).mp h))]
          simp
        · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem toSt5_close1 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (g : Fin n → Fin π → Sec F)
    (i : Fin n) (j : ℕ) : toSt5 (close1 st i j) c g = close5 (toSt5 st c g) i j := rfl

/-- On the invariant, `sign2 i j ρs` is an exact step: for every `g`, `implG1` from `s`, read
through `h12 · g`, is distributed as `impl2` from `h12 s g`. The slot's secrets, which G1 queries
at their `Hs` points, are cached by `Inv12.cs`. -/
theorem exact_sign2 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (g : Fin n → Fin π → Sec F) (i : Fin n) (j : ℕ) (ρs : Fin n → F) :
    (fun z => (z.1, h12 z.2 g)) <$>
        (implG1 S e (NB := NB) sh Y (.inl (.inr (.sign2 i j ρs)))).run s =ᵈ
      (impl2 S e NB sh Y (.inl (.inr (.sign2 i j ρs)))).run (h12 s g) := by
  have hsess : (toSt5 s.1 s.2 g).sess = s.1.sess := rfl
  rcases hse : s.1.sess i j with _ | ⟨m, B, hρ⟩
  · refine ord_step (sign2O S sh Y i j ρs) (sign2G S sh Y i j ρs) s g (pure (none, s.1)) (by simp)
      ?_ ?_ ?_
    · simp [sign2O, hse]
    · simp [sign2G, hsess, hse]
    · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
  · rcases hsl : (s.1.slots i)[j]? with _ | sl
    · refine ord_step (sign2O S sh Y i j ρs) (sign2G S sh Y i j ρs) s g (pure (none, s.1))
        (by simp) ?_ ?_ ?_
      · simp [sign2O, hse, hsl]
      · simp [sign2G, hsess, hse, slots_toSt5, hsl]
      · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · have hmem : sl ∈ s.1.slots i := List.mem_of_getElem? hsl
      by_cases hv : Vrf5 S i sl.row B hρ ρs
      · set sc := (secC s.2 i sl.tag.1 sl.tag.2.1 sl.tag.2.2).1 with hsc
        refine ord_step (sign2O S sh Y i j ρs) (sign2G S sh Y i j ρs) s g
          ((fun c => (some (sc.1 + sc.2.1 * (sc.2.2.1 + sc.2.2.2 * hρ) +
              lam5 S B i * (sh i + s.1.off.2 i) * c),
            { close1 s.1 i j with
              recs := s.1.recs ++ [⟨i, j, m, B, hρ, sc.2.2.1 + sc.2.2.2 * hρ, c,
                sc.1 + sc.2.1 * (sc.2.2.1 + sc.2.2.2 * hρ) + lam5 S B i * (sh i + s.1.off.2 i) * c,
                s.1.off.2 i, gR5 B (Function.update ρs i (sc.2.2.1 + sc.2.2.2 * hρ)),
                sl.row, sl.tag⟩]
              fix := true })) <$>
            hq5 (qTwo (gR5 B (Function.update ρs i (sc.2.2.1 + sc.2.2.2 * hρ)))
              (Y + s.1.off.1 • S.g) m)) (nocoin_hq5 _ _) ?_ ?_ ?_
        · simp only [sign2O, hse, hsl, hv, ite_true]
          rw [secQ_cached s.2 i sl.tag (hs.cs i sl hmem)]
          rw [simulateQ_map, simulateQ_tau_hq5, map_eq_bind_pure_comp]
          rfl
        · simp only [sign2G, hsess, hse, slots_toSt5, hsl, Option.map_some]
          rw [ite_eq_left hv]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
            show (toSt5 s.1 s.2 g).off = s.1.off from rfl, hsc]
          refine bind_congr fun c => ?_
          simp [toSt5, close1, close5]
        · intro y hy
          rw [support_map, Set.mem_image] at hy
          obtain ⟨_, -, rfl⟩ := hy; rfl
      · refine ord_step (sign2O S sh Y i j ρs) (sign2G S sh Y i j ρs) s g
          (pure (none, close1 s.1 i j)) (by simp) ?_ ?_ ?_
        · simp [sign2O, hse, hsl, hv]
        · simp only [sign2G, hsess, hse, slots_toSt5, hsl, Option.map_some]
          rw [ite_eq_right hv]
          simp [toSt5_close1]
        · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl

/-! ## Round 3 -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- `simulateQ` commutes with `List.allM`: simulating the short-circuiting conjunction of the
checks `f a` is the conjunction of the simulated checks. Used for the batch checks of round 3. -/
theorem simulateQ_allM {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {α : Type}
    (impl : QueryImpl spec (OracleComp spec')) (l : List α) (f : α → OracleComp spec Bool) :
    simulateQ impl (l.allM f) = l.allM fun a => simulateQ impl (f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.allM_cons, List.allM_cons, simulateQ_bind]
    congr 1
    funext b
    cases b
    · simp
    · simpa using ih

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A run keeps every cached answer. -/
theorem ro1_keeps {α : Type} (p : OracleComp (H1 n π NB F G M) α) :
    ∀ c, ∀ z ∈ support ((simulateQ (H1 n π NB F G M).randomOracle p).run c), ∀ x v,
      c x = some v → z.2 x = some v := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro c z hz x v hv
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hv
  | query_bind t k ih =>
    intro c z hz x v hv
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    refine ih w.1 w.2 z hz x v ?_
    rw [randomOracle.run_eq] at hw
    rcases hct : c t with _ | u
    · rw [hct] at hw
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
      obtain ⟨u, -, rfl⟩ := hw
      by_cases hxt : x = t
      · subst hxt; rw [hct] at hv; cases hv
      · rw [QueryCache.cacheQuery_of_ne _ _ hxt]; exact hv
    · rw [hct] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact hv

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem secC_keep (c c' : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (h : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, (c x).isSome)
    (hk : ∀ x v, c x = some v → c' x = some v) : secC c' i b Ks = secC c i b Ks := by
  classical
  funext k
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_hsPts (M := M) (G := G) i b Ks k
  have key : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, cv c' x = cv c x := by
    intro x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h x hx)
    simp [cv, hv, hk x v hv]
  simp only [secC, secOf]
  rw [key _ h0, key _ h1, key _ h2, key _ h3, key _ h4, key _ h5]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem valM_qFour (prog : List ((Fin π → KT G) × F)) (l : Fin n) (Φ : F) :
    valM (NB := NB) (M := M) prog (qFour l Φ) = q1 (fwd (qFour l Φ)) := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- A hash query `hq5 x` followed by a continuation that asks no coin (a query of the `unifSpec`
part of `RS5`) asks no coin. Used for the no-coin hypothesis `hp5` of `ord_step`. -/
theorem nocoin_hq5_bind {β : Type} (x : D5 n π F G M) (k : F → OracleComp (RS5 n π F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun t => t.isLeft = true) 0) :
    (hq5 x >>= k).IsQueryBoundP (fun t => t.isLeft = true) 0 := by
  unfold hq5
  rw [isQueryBoundP_query_bind_iff]
  simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, not_false_eq_true, true_or, true_and]
  exact hk

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- `List.allM` over checks that make no query satisfying `P` makes no query satisfying `P`. -/
theorem nocoin_allM {ι : Type} {spec : OracleSpec ι} {α : Type} (P : ι → Prop) [DecidablePred P]
    (l : List α) (f : α → OracleComp spec Bool) (hf : ∀ a, (f a).IsQueryBoundP P 0) :
    (l.allM f).IsQueryBoundP P 0 := by
  induction l with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons a l ih =>
    rw [List.allM_cons]
    refine (isQueryBoundP_bind (m := 0) (hf a) fun b _ => ?_).mono (by simp)
    cases b
    · exact isQueryBoundP_pure _ _ _
    · exact ih

/-- On the invariant, `prep3 i LJ` is an exact step: for every `g`, `implG1` from `s`, read
through `h12 · g`, is distributed as `impl2` from `h12 s g`. The batch's secrets, which G1 queries
at their `Hs` points for the new slots, are cached by `Inv12.cp`. -/
theorem exact_prep3 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (g : Fin n → Fin π → Sec F) (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) :
    (fun z => (z.1, h12 z.2 g)) <$>
        (implG1 S e (NB := NB) sh Y (.inl (.inr (.prep3 i LJ)))).run s =ᵈ
      (impl2 S e NB sh Y (.inl (.inr (.prep3 i LJ)))).run (h12 s g) := by
  have hpend : ∀ i, (toSt5 s.1 s.2 g).pend i = (s.1.pend i).map fun p =>
      ⟨π * p.b, if p.Φ = none then g i else secC s.2 i p.b p.Ks, p.Kh, p.Φ, p.Ks⟩ := fun _ => rfl
  rcases hp : s.1.pend i with _ | p
  · refine ord_step (prep3O S i LJ) (prep3G S i LJ) s g (pure (false, s.1)) (by simp) ?_ ?_ ?_
    · simp [prep3O, hp]
    · simp [prep3G, hpend, hp]
    · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
  · rcases hΦ : p.Φ with _ | Φ
    · refine ord_step (prep3O S i LJ) (prep3G S i LJ) s g (pure (false, s.1)) (by simp) ?_ ?_ ?_
      · simp [prep3O, hp, hΦ]
      · simp [prep3G, hpend, hp, hΦ]
      · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · have hcached := hs.cp i p hp (by simp [hΦ])
      set chk : Fin n → OracleComp (RS5 n π F G M) Bool := fun l => do
        let c ← hq5 (qFour l Φ)
        let Kl ← hq5 (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l)) with hchk
      refine ord_step (prep3O S i LJ) (prep3G S i LJ) s g
        ((othersI i).allM chk >>= fun ok => pure (ok, { s.1 with
          pend := Function.update s.1.pend i none
          slots := if ok then Function.update s.1.slots i (s.1.slots i ++ List.ofFn fun k =>
            ⟨row5 S i (secC s.2 i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩) else s.1.slots })) ?_ ?_ ?_ ?_
      · refine (isQueryBoundP_bind (nocoin_allM _ _ _ fun l =>
          nocoin_hq5_bind _ _ fun c => nocoin_hq5_bind _ _ fun K => isQueryBoundP_pure _ _ _)
          fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
      · have e1 : simulateQ (tau (NB := NB) s.1.prog) ((othersI i).allM chk >>= fun ok =>
            pure (ok, { s.1 with
              pend := Function.update s.1.pend i none
              slots := if ok then Function.update s.1.slots i (s.1.slots i ++ List.ofFn fun k =>
                (⟨row5 S i (secC s.2 i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩ : Slot1 n π NB F G))
                else s.1.slots })) =
            ((othersI i).allM fun l => do
              let c ← q1 (fwd (qFour l Φ))
              let Kl ← valM s.1.prog (qThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
              pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))) >>= fun ok =>
            pure (ok, { s.1 with
              pend := Function.update s.1.pend i none
              slots := if ok then Function.update s.1.slots i (s.1.slots i ++ List.ofFn fun k =>
                (⟨row5 S i (secC s.2 i p.b p.Ks) LJ k, (p.b, p.Ks, k)⟩ : Slot1 n π NB F G))
                else s.1.slots }) := by
          rw [simulateQ_bind, simulateQ_allM]
          simp only [hchk, simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure, valM_qFour]
        rw [e1]
        simp only [prep3O, hp, hΦ]
        rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
        have hk := ro1_keeps _ s.2 z hz
        have hc' : ∀ x ∈ hsPts (M := M) (G := G) i p.b p.Ks, (z.2 x).isSome := by
          intro x hx
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcached x hx)
          simp [hk x v hv]
        rw [secM_cached z.2 i p.b p.Ks hc', secC_keep s.2 z.2 i p.b p.Ks hcached hk, secFn_map]
      · simp only [prep3G, hpend, hp, Option.map_some, hΦ]
        simp only [map_bind, map_pure]
        refine bind_congr fun ok => ?_
        simp only [show (if (some Φ : Option F) = none then g i else secC s.2 i p.b p.Ks) =
          secC s.2 i p.b p.Ks from by simp]
        congr 2
        simp only [toSt5]
        congr 1
        · funext l
          by_cases hl : l = i
          · subst hl; simp
          · simp [Function.update_of_ne hl]
        · funext l
          cases ok
          · simp
          · by_cases hl : l = i
            · subst hl; simp [List.map_ofFn, Function.comp_def]
            · simp [Function.update_of_ne hl]
      · intro y hy
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨_, -, rfl⟩ := hy; rfl

/-! ## Uniform vectors -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- Overwriting one coordinate of a uniform vector with a fresh draw keeps it uniform. -/
theorem unif_update {X β : Type} [SampleableType X] [Finite X] (i : Fin n)
    [SampleableType (Fin n → X)] (k : (Fin n → X) → ProbComp β) :
    (($ᵗ (Fin n → X) : ProbComp _) >>= fun g => ($ᵗ X : ProbComp X) >>= fun x =>
      k (Function.update g i x)) =ᵈ (($ᵗ (Fin n → X) : ProbComp _) >>= k) := by
  have := Fintype.ofFinite X
  have hb : Function.Bijective (fun p : (Fin n → X) × X => (Function.update p.1 i p.2, p.1 i)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun q => (Function.update q.1 i q.2, q.1 i),
      fun p => ?_, fun q => ?_⟩
    · ext <;> simp
    · ext <;> simp
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left
    (fun q => k q.1)
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  refine e1.trans ?_
  exact EvalDistEq.bind_right _ fun g => Frost.Plain.PedPoP.bind_const_evalDistEq' _ _

/-! ## Round 1 -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem kPt_ne_fwd (i : Fin n) (b : Fin NB) (x : D5 n π F G M) :
    (kPt i b : D1 n π NB F G M) ≠ fwd x := by simp [kPt, fwd]

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secC_cacheQuery_kPt (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (u : F) :
    secC (c.cacheQuery (kPt i b) u) = secC c := by
  funext i' b' Ks k
  simp only [secC, secOf, cv]
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, dePt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, dePt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [kPt, oPt])]

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem c5of_cacheQuery_kPt (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (u : F) :
    c5of (c.cacheQuery (kPt i b) u) = c5of c := by
  ext x : 1
  simp only [c5of, QueryCache.ofFn_apply]
  rw [QueryCache.cacheQuery_of_ne _ _ (kPt_ne_fwd i b x).symm]

/-- **Round 1 intertwines.** On the invariant and for `π > 0`, G1's `prep1 i` from `s` followed by
the fill is distributed as the fill of `s` followed by G2's `prep1 i`: G1's query at the free
point `Hk(i, b)` is G2's fresh round-1 value, and G2's fresh secrets are the fill's draw for the
new pending batch (`unif_update`). -/
theorem step12_prep1 [Finite F] (hπ : 0 < π) (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (i : Fin n) :
    ((implG1 S e (NB := NB) sh Y (.inl (.inr (.prep1 i)))).run s >>= fun z =>
        fill12 z.2 >>= fun s' => pure (z.1, s')) =ᵈ
      (fill12 s >>= fun s' => (impl2 S e NB sh Y (.inl (.inr (.prep1 i)))).run s') := by
  have := Fintype.ofFinite F
  unfold fill12
  simp only [bind_map_left]
  change ((run1 (prep1O e (π := π) (G := G) (M := M) i)) s >>= _) =ᵈ
    (($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
      prep1G2 e (π := π) (M := M) NB i (h12 s g))
  by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < NB
  · have hc2 : ∀ g, i ∉ corrSet e ∧ (h12 s g).1.pend i = none ∧ (h12 s g).1.nxt i < π * NB :=
      fun g => ⟨hc.1, by simp [h12, toSt5, hc.2.1], Nat.mul_lt_mul_of_pos_left hc.2.2 hπ⟩
    simp only [prep1G2_eq e NB i _ (hc2 _)]
    set b : Fin NB := ⟨s.1.nxt i, hc.2.2⟩ with hb
    have hfresh : s.2 (kPt i b) = none := hs.hk i b le_rfl
    set post : F → St1 n π NB F G M := fun u => { s.1 with
      nxt := Function.update s.1.nxt i (s.1.nxt i + 1)
      pend := Function.update s.1.pend i (some ⟨b, u, none, fun _ => 0⟩) } with hpost
    have hrun : (run1 (prep1O e (π := π) (G := G) (M := M) i)) s =
        ($ᵗ F : ProbComp F) >>= fun u => pure (some u, (post u, s.2.cacheQuery (kPt i b) u)) := by
      unfold run1 prep1O
      rw [dite_eq_left hc]
      simp only [simulateQ_bind, StateT.run_bind, q1, simulateQ_spec_query, simulateQ_pure,
        StateT.run_pure]
      rw [randomOracle.run_eq, hfresh]
      simp only [bind_assoc, pure_bind]
      rfl
    have hpost' : ∀ u g sec, h12 (post u, s.2.cacheQuery (kPt i b) u) (Function.update g i sec) =
        (st1' (h12 s g).1 i sec u, (h12 s g).2.1, (h12 s g).2.2) := by
      intro u g sec
      simp only [h12, c5of_cacheQuery_kPt, Prod.mk.injEq]
      refine ⟨?_, trivial, rfl⟩
      simp only [toSt5, st1', secC_cacheQuery_kPt, hpost]
      congr 1
      · funext l
        by_cases hl : l = i
        · subst hl; simp [mul_add]
        · simp [Function.update_of_ne hl]
      · funext l
        by_cases hl : l = i
        · subst hl; simp [hb]
        · simp [Function.update_of_ne hl]
    rw [hrun]
    simp only [bind_assoc, pure_bind]
    have e1 : (($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
        ($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun sec => ($ᵗ F : ProbComp F) >>= fun Kh =>
          pure (some Kh, (st1' (h12 s g).1 i sec Kh, (h12 s g).2.1, (h12 s g).2.2))) =
        (($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
        ($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun sec =>
          (fun g' => ($ᵗ F : ProbComp F) >>= fun Kh =>
            (pure (some Kh, h12 (post Kh, s.2.cacheQuery (kPt i b) Kh) g') :
              ProbComp (Option F × S2 n π F G M))) (Function.update g i sec)) := by
      simp only [hpost']
    rw [e1]
    refine EvalDistEq.trans ?_ (unif_update (X := Fin π → Sec F) i (fun g' =>
      ($ᵗ F : ProbComp F) >>= fun Kh =>
        (pure (some Kh, h12 (post Kh, s.2.cacheQuery (kPt i b) Kh) g') :
          ProbComp (Option F × S2 n π F G M)))).symm
    exact EvalDistEq.bind_bind_swap _ _ _
  · have hc2 : ∀ g, ¬ (i ∉ corrSet e ∧ (h12 s g).1.pend i = none ∧ (h12 s g).1.nxt i < π * NB) := by
      intro g h
      refine hc ⟨h.1, by simpa [h12, toSt5] using h.2.1, ?_⟩
      exact Nat.lt_of_mul_lt_mul_left h.2.2
    have hrun : (run1 (prep1O e (π := π) (G := G) (M := M) i)) s = pure (none, s) := by
      unfold run1 prep1O
      rw [dite_eq_right hc]
      simp
    rw [hrun]
    simp only [pure_bind]
    refine EvalDistEq.bind_right _ fun g => ?_
    unfold prep1G2
    rw [ite_eq_right (hc2 g)]

/-! ## Fresh secrets -/

/-- Write one tuple's secrets at its `Hs` points. -/
def wr1 (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) (v : Sec F) :
    C1 n π NB F G M :=
  ((((((c.cacheQuery (dePt i b Ks k 0) v.1.1).cacheQuery (dePt i b Ks k 1) v.1.2.1).cacheQuery
    (oPt i b Ks k 0) v.1.2.2.1).cacheQuery (oPt i b Ks k 1) v.1.2.2.2).cacheQuery
    (oPt i b Ks k 2) v.2.1).cacheQuery (oPt i b Ks k 3) v.2.2)

/-- Write a list of tuples' secrets. -/
def wrL (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) :
    List (Fin π) → List (Sec F) → C1 n π NB F G M
  | a :: L, v :: vs => wrL (wr1 c i b Ks a v) i b Ks L vs
  | _, _ => c

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem pts_ne (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) :
    (dePt i b Ks k 0 : D1 n π NB F G M) ≠ dePt i b Ks k 1 ∧
    ∀ c4 : Fin 4, (oPt i b Ks k c4 : D1 n π NB F G M) ≠ dePt i b Ks k 0 ∧
      (oPt i b Ks k c4 : D1 n π NB F G M) ≠ dePt i b Ks k 1 := by
  refine ⟨by simp [dePt], fun c4 => ⟨by simp [oPt, dePt], by simp [oPt, dePt]⟩⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- Six fresh queries are one uniform tuple. -/
theorem one_fresh {β : Type} (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (k : Fin π) (hf : ∀ c2 c4, c (dePt i b Ks k c2) = none ∧ c (oPt i b Ks k c4) = none)
    (K : Sec F → OracleComp (H1 n π NB F G M) β) :
    (simulateQ (H1 n π NB F G M).randomOracle (do
      let d ← q1 (dePt i b Ks k 0)
      let e ← q1 (dePt i b Ks k 1)
      let a ← q1 (oPt i b Ks k 0)
      let b' ← q1 (oPt i b Ks k 1)
      let ka ← q1 (oPt i b Ks k 2)
      let kb ← q1 (oPt i b Ks k 3)
      K ((d, e, a, b'), (ka, kb)))).run c =
    ($ᵗ (Sec F) : ProbComp _) >>= fun v =>
      (simulateQ (H1 n π NB F G M).randomOracle (K v)).run (wr1 c i b Ks k v) := by
  have h0 := (hf 0 0).1
  have h1 := (hf 1 0).1
  have h2 := (hf 0 0).2
  have h3 := (hf 0 1).2
  have h4 := (hf 0 2).2
  have h5 := (hf 0 3).2
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, simulateQ_bind,
    StateT.run_bind, q1, simulateQ_spec_query]
  rw [randomOracle.run_eq, h0]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun d => ?_
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (by simp [dePt]), h1]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun e' => ?_
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]), h2]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun a => ?_
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]), h3]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b' => ?_
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]), h4]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun ka => ?_
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
    QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]), h5]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kb => ?_
  rfl

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem wr1_other (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π)
    (v : Sec F) (x : D1 n π NB F G M)
    (hx : ∀ c2 c4, x ≠ dePt i b Ks k c2 ∧ x ≠ oPt i b Ks k c4) : wr1 c i b Ks k v x = c x := by
  unfold wr1
  rw [QueryCache.cacheQuery_of_ne _ _ (hx 0 3).2, QueryCache.cacheQuery_of_ne _ _ (hx 0 2).2,
    QueryCache.cacheQuery_of_ne _ _ (hx 0 1).2, QueryCache.cacheQuery_of_ne _ _ (hx 0 0).2,
    QueryCache.cacheQuery_of_ne _ _ (hx 1 0).1, QueryCache.cacheQuery_of_ne _ _ (hx 0 0).1]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **Fresh queries for a list of tuples are independent uniform tuples.** -/
theorem mapM_fresh {β : Type} (i : Fin n) (b : Fin NB) (Ks : Fin n → F) :
    ∀ (L : List (Fin π)), L.Nodup → ∀ (c : C1 n π NB F G M),
      (∀ k ∈ L, ∀ c2 c4, c (dePt i b Ks k c2) = none ∧ c (oPt i b Ks k c4) = none) →
      ∀ (K : List (Sec F) → OracleComp (H1 n π NB F G M) β),
      (simulateQ (H1 n π NB F G M).randomOracle ((L.mapM fun k => do
        let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
        let e ← q1 (dePt i b Ks k 1)
        let a ← q1 (oPt i b Ks k 0)
        let b' ← q1 (oPt i b Ks k 1)
        let ka ← q1 (oPt i b Ks k 2)
        let kb ← q1 (oPt i b Ks k 3)
        pure ((d, e, a, b'), (ka, kb))) >>= K)).run c =
      (L.mapM fun _ => ($ᵗ (Sec F) : ProbComp _)) >>= fun vs =>
        (simulateQ (H1 n π NB F G M).randomOracle (K vs)).run (wrL c i b Ks L vs) := by
  intro L
  induction L with
  | nil => intro _ c _ K; simp [wrL]
  | cons a L ih =>
    intro hnd c hf K
    rw [List.nodup_cons] at hnd
    rw [List.mapM_cons, List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    have h1 := one_fresh c i b Ks a (hf a (List.mem_cons_self)) (fun v => (L.mapM fun k => do
        let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
        let e ← q1 (dePt i b Ks k 1)
        let a ← q1 (oPt i b Ks k 0)
        let b' ← q1 (oPt i b Ks k 1)
        let ka ← q1 (oPt i b Ks k 2)
        let kb ← q1 (oPt i b Ks k 3)
        pure ((d, e, a, b'), (ka, kb))) >>= fun xs => K (v :: xs))
    refine (h1.trans ?_)
    refine bind_congr fun v => ?_
    rw [ih hnd.2 (wr1 c i b Ks a v) (fun k hk c2 c4 => ?_)]
    · rfl
    · have hka : k ≠ a := fun h => hnd.1 (h ▸ hk)
      refine ⟨?_, ?_⟩
      · rw [wr1_other _ _ _ _ _ _ _ fun c2' c4' => ⟨by simp [dePt, hka], by simp [dePt, oPt]⟩]
        exact (hf k (List.mem_cons_of_mem _ hk) c2 c4).1
      · rw [wr1_other _ _ _ _ _ _ _ fun c2' c4' => ⟨by simp [dePt, oPt], by simp [oPt, hka]⟩]
        exact (hf k (List.mem_cons_of_mem _ hk) c2 c4).2

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem mapM_unif_eq {X : Type} [SampleableType X] (L : List (Fin π)) :
    (L.mapM fun _ => ($ᵗ X : ProbComp X)) = Frost.ROM.unifList X L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.mapM_cons, ih]
    rfl

omit [Field F] [DecidableEq F] in
/-- The tuples of fresh queries over all indices are a uniform vector. -/
theorem mapM_unif_vec {β : Type} (K : List (Sec F) → ProbComp β) :
    ((List.finRange π).mapM (fun _ => ($ᵗ (Sec F) : ProbComp _)) >>= K) =ᵈ
      (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun v => K ((List.finRange π).map v)) := by
  rw [mapM_unif_eq, List.length_finRange]
  refine (Frost.Plain.PedPoP.unif_vec_list π K).symm.trans ?_
  simp only [List.ofFn_eq_map]
  exact EvalDistEq.rfl

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem wrL_dePt (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (v : Fin π → Sec F) :
    ∀ (L : List (Fin π)), L.Nodup → ∀ (c : C1 n π NB F G M) (k : Fin π) (c2 : Fin 2),
      wrL c i b Ks L (L.map v) (dePt i b Ks k c2) =
        if k ∈ L then some (if c2 = 0 then (v k).1.1 else (v k).1.2.1) else
            c (dePt i b Ks k c2) := by
  intro L
  induction L with
  | nil => intro _ c k c2; simp [wrL]
  | cons a L ih =>
    intro hnd c k c2
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, wrL]
    rw [ih hnd.2]
    by_cases hk : k ∈ L
    · simp [hk]
    · simp only [hk, ite_false, List.mem_cons, or_false]
      by_cases hka : k = a
      · subst hka
        simp only [ite_true]
        unfold wr1
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
          QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
          QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt]),
          QueryCache.cacheQuery_of_ne _ _ (by simp [dePt, oPt])]
        fin_cases c2
        · simp only [Fin.zero_eta, Fin.isValue, ite_true]
          rw [QueryCache.cacheQuery_of_ne _ _ (by simp [dePt]), QueryCache.cacheQuery_self]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
          rw [QueryCache.cacheQuery_self]
      · simp only [hka, ite_false]
        exact wr1_other _ _ _ _ _ _ _ fun c2' c4' => ⟨by simp [dePt, hka], by simp [dePt, oPt]⟩

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem wrL_oPt (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (v : Fin π → Sec F) :
    ∀ (L : List (Fin π)), L.Nodup → ∀ (c : C1 n π NB F G M) (k : Fin π) (c4 : Fin 4),
      wrL c i b Ks L (L.map v) (oPt i b Ks k c4) =
        if k ∈ L then some (if c4 = 0 then (v k).1.2.2.1 else if c4 = 1 then (v k).1.2.2.2
          else if c4 = 2 then (v k).2.1 else (v k).2.2) else c (oPt i b Ks k c4) := by
  intro L
  induction L with
  | nil => intro _ c k c4; simp [wrL]
  | cons a L ih =>
    intro hnd c k c4
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, wrL]
    rw [ih hnd.2]
    by_cases hk : k ∈ L
    · simp [hk]
    · simp only [hk, ite_false, List.mem_cons, or_false]
      by_cases hka : k = a
      · subst hka
        simp only [ite_true]
        unfold wr1
        fin_cases c4
        · simp only [Fin.zero_eta, Fin.isValue, ite_true]
          rw [QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
            QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
            QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]), QueryCache.cacheQuery_self]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true]
          rw [QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]),
            QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]), QueryCache.cacheQuery_self]
        · simp only [Fin.reduceFinMk, Fin.isValue]
          simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ite_false,
            ite_true]
          rw [QueryCache.cacheQuery_of_ne _ _ (by simp [oPt]), QueryCache.cacheQuery_self]
        · simp only [Fin.reduceFinMk, Fin.isValue]
          simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 2 by decide, ite_false]
          rw [QueryCache.cacheQuery_self]
      · simp only [hka, ite_false]
        exact wr1_other _ _ _ _ _ _ _ fun c2' c4' => ⟨by simp [dePt, oPt], by simp [oPt, hka]⟩

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem wrL_other (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (x : D1 n π NB F G M)
    (hx : ∀ k c2 c4, x ≠ dePt i b Ks k c2 ∧ x ≠ oPt i b Ks k c4) :
    ∀ (L : List (Fin π)) (vs : List (Sec F)) (c : C1 n π NB F G M), wrL c i b Ks L vs x = c x := by
  intro L
  induction L with
  | nil => intro vs c; simp [wrL]
  | cons a L ih =>
    intro vs c
    cases vs with
    | nil => simp [wrL]
    | cons v vs =>
      simp only [wrL]
      rw [ih vs, wr1_other _ _ _ _ _ _ _ fun c2 c4 => hx a c2 c4]

/-- The cache with a batch's secrets written. -/
def wrB (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (v : Fin π → Sec F) :
    C1 n π NB F G M :=
  wrL c i b Ks (List.finRange π) ((List.finRange π).map v)

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secC_wrB (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (v : Fin π → Sec F) : secC (wrB c i b Ks v) i b Ks = v := by
  funext k
  simp only [secC, secOf, cv, wrB]
  rw [wrL_dePt i b Ks v _ (List.nodup_finRange π), wrL_dePt i b Ks v _ (List.nodup_finRange π),
    wrL_oPt i b Ks v _ (List.nodup_finRange π), wrL_oPt i b Ks v _ (List.nodup_finRange π),
    wrL_oPt i b Ks v _ (List.nodup_finRange π), wrL_oPt i b Ks v _ (List.nodup_finRange π)]
  simp

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
/-- Writing a batch's secrets changes the cache only at the batch's `Hs` points: at any other
point `x`, `wrB c i b Ks v` agrees with `c`. -/
theorem wrB_other (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (v : Fin π → Sec F) (x : D1 n π NB F G M)
    (hx : ∀ k c2 c4, x ≠ dePt i b Ks k c2 ∧ x ≠ oPt i b Ks k c4) : wrB c i b Ks v x = c x :=
  wrL_other i b Ks x hx _ _ c

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem c5of_wrB (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (v : Fin π → Sec F) : c5of (wrB c i b Ks v) = c5of c := by
  ext x : 1
  simp only [c5of, QueryCache.ofFn_apply]
  exact wrB_other c i b Ks v _ fun k c2 c4 => ⟨by simp [fwd, dePt], by simp [fwd, oPt]⟩

omit [AddCommGroup G] [Module F G] [SampleableType F] in
theorem secC_wrB_other (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (v : Fin π → Sec F) (i' : Fin n) (b' : Fin NB) (Ks' : Fin n → F)
    (h : (i', b', Ks') ≠ (i, b, Ks)) : secC (wrB c i b Ks v) i' b' Ks' = secC c i' b' Ks' := by
  have hx : ∀ (k' : Fin π) (y : D1 n π NB F G M),
      (y = dePt i' b' Ks' k' 0 ∨ y = dePt i' b' Ks' k' 1 ∨
      y = oPt i' b' Ks' k' 0 ∨ y = oPt i' b' Ks' k' 1 ∨ y = oPt i' b' Ks' k' 2 ∨
      y = oPt i' b' Ks' k' 3) → wrB c i b Ks v y = c y := by
    intro k' y hy
    refine wrB_other c i b Ks v y fun k c2 c4 => ?_
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun he => h ?_, fun he => h ?_⟩ <;> simp_all [dePt, oPt]
  funext k'
  simp only [secC, secOf, cv]
  rw [hx k' _ (Or.inl rfl), hx k' _ (Or.inr (Or.inl rfl)), hx k' _ (Or.inr (Or.inr (Or.inl rfl))),
    hx k' _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    hx k' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    hx k' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **Fresh secrets of a batch are a uniform vector.** -/
theorem secM_fresh {β : Type} (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (hf : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, c x = none)
    (K : List (Sec F) → OracleComp (H1 n π NB F G M) β) :
    (simulateQ (H1 n π NB F G M).randomOracle (secM i b Ks >>= K)).run c =ᵈ
      (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun v =>
        (simulateQ (H1 n π NB F G M).randomOracle (K ((List.finRange π).map v))).run
          (wrB c i b Ks v)) := by
  unfold secM
  rw [mapM_fresh i b Ks _ (List.nodup_finRange π) c (fun k _ c2 c4 => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_hsPts (M := M) (G := G) i b Ks k
    refine ⟨?_, ?_⟩
    · fin_cases c2
      · exact hf _ h0
      · exact hf _ h1
    · fin_cases c4
      · exact hf _ h2
      · exact hf _ h3
      · exact hf _ h4
      · exact hf _ h5) K]
  exact mapM_unif_vec (fun vs => (simulateQ (H1 n π NB F G M).randomOracle (K vs)).run
    (wrL c i b Ks (List.finRange π) vs))

/-! ## Round 2 -/

/-- G1's round-2 program on game points once the batch secrets `v` are known. -/
def p5of (st : St1 n π NB F G M) (i : Fin n) (p : Pend1 n π NB F) (Ks : Fin n → F)
    (v : Fin π → Sec F) :
    OracleComp (RS5 n π F G M)
      (Option ((Fin π → PT G) × (Fin π → F × F)) × St1 n π NB F G M) := do
  let Φ ← hq5 (qPhi (Function.update Ks i p.Kh))
  let c ← hq5 (qFour i Φ)
  pure (some (fun k => pub5 S (v k).1,
      fun k => ((v k).2.1 + (v k).1.2.2.1 * c, (v k).2.2 + (v k).1.2.2.2 * c)),
    { st with
      pend :=
          Function.update st.pend i (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh })
      prog := st.prog ++ [(batch5 S v, p.Kh)] })

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem slot_tag_ne (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n)
    (p : Pend1 n π NB F) (hp : s.1.pend i = some p) (hΦ : p.Φ = none) (sl : Slot1 n π NB F G)
    (hsl : sl ∈ s.1.slots i) : sl.tag.1 ≠ p.b := by
  classical
  intro h
  obtain ⟨h0, -⟩ := mem_hsPts (M := M) (G := G) i sl.tag.1 sl.tag.2.1 sl.tag.2.2
  have h1 := hs.cs i sl hsl _ h0
  have h2 := hs.hs i sl.tag.1 sl.tag.2.1 (Or.inr ⟨p, hp, h.symm, hΦ⟩) _ h0
  rw [h2] at h1
  simp at h1

omit [SampleableType F] in
theorem toSt5_prep2 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (hs : Inv12 (st, c)) (i : Fin n)
    (p : Pend1 n π NB F) (hp : st.pend i = some p) (hΦ : p.Φ = none) (Ks : Fin n → F)
    (v : Fin π → Sec F) (g : Fin n → Fin π → Sec F) (Φ : F) :
    toSt5 { st with
      pend :=
          Function.update st.pend i (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh })
      prog := st.prog ++ [(batch5 S v, p.Kh)] }
      (wrB c i p.b (Function.update Ks i p.Kh) v) g =
    { toSt5 st c (Function.update g i v) with
      pend := Function.update (toSt5 st c (Function.update g i v)).pend i
        (some ⟨π * p.b, v, p.Kh, some Φ, Function.update Ks i p.Kh⟩) } := by
  simp only [toSt5]
  congr 1
  · funext l
    by_cases hl : l = i
    · subst hl
      simp [secC_wrB]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      rcases hq : st.pend l with _ | q
      · simp
      · simp only [Option.map_some, Function.update_of_ne hl]
        rw [secC_wrB_other _ _ _ _ _ _ _ _ (by simp [hl])]
  · funext l
    refine List.map_congr_left fun sl hsl => ?_
    by_cases hl : l = i
    · subst hl
      rw [secC_wrB_other _ _ _ _ _ _ _ _ (by
        simp only [ne_eq, Prod.mk.injEq, true_and, not_and]
        intro h; exact absurd h (slot_tag_ne (st, c) hs l p hp hΦ sl hsl))]
    · rw [secC_wrB_other _ _ _ _ _ _ _ _ (by simp [hl])]

omit [SampleableType F] in
theorem prep2G_toSt5 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (hs : Inv12 (st, c)) (i : Fin n)
    (p : Pend1 n π NB F) (hp : st.pend i = some p) (hΦ : p.Φ = none) (Ks : Fin n → F)
    (v : Fin π → Sec F) (g : Fin n → Fin π → Sec F) :
    prep2G S i Ks (toSt5 st c (Function.update g i v)) =
      (fun y => (y.1, toSt5 y.2 (wrB c i p.b (Function.update Ks i p.Kh) v) g)) <$>
        p5of S st i p Ks v := by
  have hpi : (toSt5 st c (Function.update g i v)).pend i = some ⟨π * p.b, v, p.Kh, none, p.Ks⟩ := by
    simp [toSt5, hp, hΦ]
  unfold prep2G p5of
  rw [hpi]
  simp only [ite_true, map_bind, map_pure]
  refine bind_congr fun Φ => bind_congr fun c' => ?_
  rw [toSt5_prep2 S st c hs i p hp hΦ Ks v g Φ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
theorem newProg_toSt5 (st : St1 n π NB F G M) (c : C1 n π NB F G M) (i : Fin n)
    (p : Pend1 n π NB F) (hp : st.pend i = some p) (hΦ : p.Φ = none)
    (v : Fin π → Sec F) (g : Fin n → Fin π → Sec F) :
    newProg S (toSt5 st c (Function.update g i v)) i = [(batch5 S v, p.Kh)] := by
  simp [newProg, toSt5, hp, hΦ]

omit [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem prep2O_pending (st : St1 n π NB F G M) (i : Fin n) (p : Pend1 n π NB F)
    (hp : st.pend i = some p) (hΦ : p.Φ = none) (Ks : Fin n → F) :
    prep2O S i Ks st = secM i p.b (Function.update Ks i p.Kh) >>= fun l =>
      simulateQ (tau st.prog) (p5of S st i p Ks (secFn l)) := by
  classical
  unfold prep2O p5of
  rw [hp]
  simp only [hΦ, ite_true]
  refine bind_congr fun l => ?_
  simp only [simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure]
  rfl

/-- **Round 2 intertwines.** On the invariant, G1's `prep2 i Ks` from `s` followed by the fill is
distributed as the fill of `s` followed by G2's `prep2 i Ks`: the secrets G1 reads at the batch's
free `Hs` points are the pending secrets that the fill of `s` draws for `i`. -/
theorem step12_prep2 [Finite F] (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (i : Fin n) (Ks : Fin n → F) :
    ((implG1 S e (NB := NB) sh Y (.inl (.inr (.prep2 i Ks)))).run s >>= fun z =>
        fill12 z.2 >>= fun s' => pure (z.1, s')) =ᵈ
      (fill12 s >>= fun s' => (impl2 S e NB sh Y (.inl (.inr (.prep2 i Ks)))).run s') := by
  have := Fintype.ofFinite F
  change ((run1 (prep2O S i Ks)) s >>= _) =ᵈ (fill12 s >>= fun s' => prep2G2 S i Ks s')
  by_cases hmain : ∃ p, s.1.pend i = some p ∧ p.Φ = none
  · obtain ⟨p, hp, hΦ⟩ := hmain
    set Ks' := Function.update Ks i p.Kh with hKs'
    have hf : ∀ x ∈ hsPts (M := M) (G := G) i p.b Ks', s.2 x = none :=
      hs.hs i p.b Ks' (Or.inr ⟨p, hp, rfl, hΦ⟩)
    -- G1's run: fresh secrets, then the game points
    have hA : (run1 (prep2O S i Ks)) s =ᵈ (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun v =>
        (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ (H1 n π NB F G M).randomOracle
          (simulateQ (tau s.1.prog) (p5of S s.1 i p Ks v))).run (wrB s.2 i p.b Ks' v)) := by
      have h1 := secM_fresh s.2 i p.b Ks' hf (fun l => simulateQ (tau s.1.prog)
        (p5of S s.1 i p Ks (secFn l)))
      simp only [secFn_map] at h1
      have h2 := h1.bind_left (fun z => (pure (z.1.1, (z.1.2, z.2)) : ProbComp _))
      unfold run1
      rw [prep2O_pending S s.1 i p hp hΦ Ks]
      refine h2.trans ?_
      simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
      exact EvalDistEq.rfl
    -- the core: fixed secrets `v` and fill `g`
    have hcore : ∀ v g, (fun z => (z.1, h12 z.2 g)) <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (H1 n π NB F G M).randomOracle (simulateQ (tau s.1.prog)
          (p5of S s.1 i p Ks v))).run (wrB s.2 i p.b Ks' v)) =ᵈ
        prep2G2 S i Ks (h12 s (Function.update g i v)) := by
      intro v g
      have hsim := congrArg (fun Z => (fun w : ((Option ((Fin π → PT G) × (Fin π → F × F))) ×
          (St5 n π F G M × List ((Fin π → KT G) × F))) × C5 n π F G M =>
            (w.1.1, (w.1.2.1, w.2, w.1.2.2))) <$> Z)
        (sim_fwd s.1.prog (p5of S s.1 i p Ks v) (by
            unfold p5of
            exact nocoin_hq5_bind _ _ fun _ =>
              nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _)
          (fun y c => (y.1, (toSt5 y.2 c g, y.2.prog))) (fun a c x u => by simp only [toSt5_cq])
          (wrB s.2 i p.b Ks' v))
      simp only [Functor.map_map, c5of_wrB] at hsim
      rw [Functor.map_map]
      have e1 : (fun x : (Option ((Fin π → PT G) × (Fin π → F × F)) × St1 n π NB F G M) ×
          C1 n π NB F G M => ((x.1.1, x.1.2, x.2).1, h12 (x.1.1, x.1.2, x.2).2 g)) =
          (fun x => (x.1.1, (toSt5 x.1.2 x.2 g, c5of x.2, x.1.2.prog))) := by
        funext x; rfl
      rw [e1, hsim]
      have e2 : prep2G2 S i Ks (h12 s (Function.update g i v)) =
          (fun w => (w.1.1, (toSt5 w.1.2 (wrB s.2 i p.b Ks' v) g, w.2,
            s.1.prog ++ [(batch5 S v, p.Kh)]))) <$>
          (simulateQ (valRO s.1.prog) (p5of S s.1 i p Ks v)).run (c5of s.2) := by
        unfold prep2G2 run2
        simp only [h12]
        rw [prep2G_toSt5 S s.1 s.2 hs i p hp hΦ Ks v g, newProg_toSt5 S s.1 s.2 i p hp hΦ v g,
          simulateQ_map, StateT.run_map]
        simp [map_eq_bind_pure_comp]
        rfl
      rw [e2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
      have hz1 := mem_support_run_fst _ _ _ z hz
      unfold p5of at hz1
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz1
      obtain ⟨Φ, -, c', -, hzeq⟩ := hz1
      have : z.1.2.prog = s.1.prog ++ [(batch5 S v, p.Kh)] := by rw [hzeq]
      simp [this]
    -- assemble
    refine ((hA.bind_left _)).trans ?_
    unfold fill12
    simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    have e3 : ∀ v, (((simulateQ (H1 n π NB F G M).randomOracle (simulateQ (tau s.1.prog)
        (p5of S s.1 i p Ks v))).run (wrB s.2 i p.b Ks' v)) >>= fun z =>
          ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
            (pure (z.1.1, h12 (z.1.2, z.2) g) : ProbComp _)) =ᵈ
        (($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun g =>
          prep2G2 S i Ks (h12 s (Function.update g i v))) := by
      intro v
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun g => ?_)
      refine EvalDistEq.trans ?_ (hcore v g)
      simp [map_eq_bind_pure_comp]
    refine (EvalDistEq.bind_right _ e3).trans ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact unif_update (X := Fin π → Sec F) i (fun g => prep2G2 S i Ks (h12 s g))
  · have hG1 : (run1 (prep2O S i Ks)) s = pure (none, s) := by
      unfold run1 prep2O
      rcases hp : s.1.pend i with _ | p
      · simp
      · have hΦ : p.Φ ≠ none := fun h => hmain ⟨p, hp, h⟩
        simp [hΦ]
    rw [hG1, pure_bind]
    unfold fill12
    simp only [bind_map_left]
    refine EvalDistEq.bind_right _ fun g => ?_
    have hG2 : prep2G2 S i Ks (h12 s g) = pure (none, h12 s g) := by
      unfold prep2G2 run2 prep2G
      rcases hp : s.1.pend i with _ | p
      · have : (h12 s g).1.pend i = none := by simp [h12, toSt5, hp]
        simp [this, newProg]
      · have hΦ : p.Φ ≠ none := fun h => hmain ⟨p, hp, h⟩
        have : (h12 s g).1.pend i = some ⟨π * p.b, secC s.2 i p.b p.Ks, p.Kh, p.Φ, p.Ks⟩ := by
          simp [h12, toSt5, hp, hΦ]
        simp [this, hΦ, newProg]
    rw [hG2]

/-! ## The invariant -/

/-- A point of the game's domain. -/
def isG : D1 n π NB F G M → Bool
  | .inl (.inl _) => true
  | _ => false

/-- A point off the game's domain. -/
def offG (x : D1 n π NB F G M) : Prop := isG x = false

instance (x : D1 n π NB F G M) : Decidable (offG x) := inferInstanceAs (Decidable (_ = _))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem offG_fwd (y : D5 n π F G M) : ¬ offG (fwd y : D1 n π NB F G M) := by
  simp [offG, isG, fwd]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **A run that never asks an uncached point of `U` leaves `U` uncached.** -/
theorem ro1_frozen (U : D1 n π NB F G M → Prop) [DecidablePred U] {α : Type}
    (p : OracleComp (H1 n π NB F G M) α) :
    ∀ c, p.IsQueryBoundP (fun x => U x ∧ c x = none) 0 →
      ∀ z ∈ support ((simulateQ (H1 n π NB F G M).randomOracle p).run c), ∀ x, U x →
        c x = none → z.2 x = none := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro c _ z hz x _ hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hx
  | query_bind t k ih =>
    intro c hp z hz x hUx hx
    rw [isQueryBoundP_query_bind_iff] at hp
    have ht : ¬ (U t ∧ c t = none) := by
      intro h; simp [h] at hp
    simp only [ht, ite_false] at hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [randomOracle.run_eq] at hw
    rcases hct : c t with _ | u
    · rw [hct] at hw
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
      obtain ⟨u, -, rfl⟩ := hw
      have hUt : ¬ U t := fun h => ht ⟨h, hct⟩
      have hxt : x ≠ t := fun h => hUt (h ▸ hUx)
      refine ih u (c.cacheQuery t u) ?_ z hz x hUx
          (by rw [QueryCache.cacheQuery_of_ne _ _ hxt]; exact hx)
      refine Frost.ROM.isQueryBoundP_mono_pred (fun y hy => ⟨hy.1, ?_⟩) (hp.2 u)
      by_cases hyt : y = t
      · subst hyt; simp at hy
      · rw [QueryCache.cacheQuery_of_ne _ _ hyt] at hy; exact hy.2
    · rw [hct] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact ih u c (hp.2 u) z hz x hUx hx

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- A query at a point that is not an uncached point of `U`, followed by a continuation that asks
no uncached point of `U`, asks none. Used for the hypothesis of `ro1_frozen`. -/
theorem q1_nb (U : D1 n π NB F G M → Prop) [DecidablePred U] (c : C1 n π NB F G M)
    (x : D1 n π NB F G M) (hx : ¬ (U x ∧ c x = none)) {β : Type}
    (k : F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun x => U x ∧ c x = none) 0) :
    (q1 x >>= k).IsQueryBoundP (fun x => U x ∧ c x = none) 0 := by
  unfold q1
  rw [isQueryBoundP_query_bind_iff]
  simp only [hx, ite_false, not_false_eq_true, true_or, true_and]
  exact hk

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem valM_nb (c : C1 n π NB F G M) (prog : List ((Fin π → KT G) × F)) (x : D5 n π F G M)
    {β : Type} (k : F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun x => offG x ∧ c x = none) 0) :
    (valM (NB := NB) prog x >>= k).IsQueryBoundP (fun x => offG x ∧ c x = none) 0 := by
  classical
  rw [valM_progv]
  split
  · simpa using hk _
  · exact q1_nb _ c _ (fun h => offG_fwd x h.1) k hk

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem secQ_nb (c : C1 n π NB F G M) (i : Fin n) (t : Fin NB × (Fin n → F) × Fin π)
    (h : ∀ x ∈ hsPts (M := M) (G := G) i t.1 t.2.1, (c x).isSome) {β : Type}
    (k : F × F × F × F → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun x => offG x ∧ c x = none) 0) :
    (secQ i t >>= k).IsQueryBoundP (fun x => offG x ∧ c x = none) 0 := by
  classical
  obtain ⟨h0, h1, h2, h3, -, -⟩ := mem_hsPts (M := M) (G := G) i t.1 t.2.1 t.2.2
  have hn : ∀ x ∈ hsPts (M := M) (G := G) i t.1 t.2.1, ¬ (offG x ∧ c x = none) := by
    intro x hx hh
    have := h x hx
    rw [hh.2] at this
    simp at this
  unfold secQ
  simp only [bind_assoc, pure_bind]
  exact q1_nb _ c _ (hn _ h0) _ fun _ => q1_nb _ c _ (hn _ h1) _ fun _ =>
    q1_nb _ c _ (hn _ h2) _ fun _ => q1_nb _ c _ (hn _ h3) _ fun _ => hk _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem inv12_same (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (st' : St1 n π NB F G M) (c' : C1 n π NB F G M)
    (h1 : st'.nxt = s.1.nxt) (h2 : st'.pend = s.1.pend) (h3 : st'.slots = s.1.slots)
    (hkeep : ∀ x v, s.2 x = some v → c' x = some v)
    (hfroz : ∀ x, offG x → s.2 x = none → c' x = none) : Inv12 (st', c') := by
  have hsome : ∀ x, (s.2 x).isSome → (c' x).isSome := by
    intro x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    simp [hkeep x v hv]
  have hoffK : ∀ i b, offG (kPt i b : D1 n π NB F G M) := fun _ _ => by simp [offG, isG, kPt]
  have hoffS : ∀ (i : Fin n) (b : Fin NB) (Ks : Fin n → F),
      ∀ x ∈ hsPts (M := M) (G := G) (NB := NB) (π := π) i b Ks, offG x := by
    intro i b Ks x hx
    simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx
    obtain ⟨k, -, hx⟩ := hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals first | rfl | simp at h
  refine ⟨fun i b hb => ?_, fun i b Ks hb x hx => ?_, fun i p hp => ?_, fun i p hp hΦ x hx => ?_,
    fun i sl hsl x hx => ?_, fun i sl hsl => ?_⟩
  · rw [h1] at hb; exact hfroz _ (hoffK i b) (hs.hk i b hb)
  · rw [h1, h2] at hb; exact hfroz _ (hoffS i b Ks x hx) (hs.hs i b Ks hb x hx)
  · rw [h2] at hp; rw [h1]; exact hs.pb i p hp
  · rw [h2] at hp; exact hsome _ (hs.cp i p hp hΦ x hx)
  · rw [h3] at hsl; exact hsome _ (hs.cs i sl hsl x hx)
  · rw [h3] at hsl; rw [h1]; exact hs.sb i sl hsl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The final state of an outcome of `run1 code` from `s` is `(w.1.2, w.2)` for an outcome `w` of
the random-oracle run of `code s.1` from the cache `s.2`. -/
theorem run1_mem {β : Type}
    (code : St1 n π NB F G M → OracleComp (H1 n π NB F G M) (β × St1 n π NB F G M))
    (s : St1 n π NB F G M × C1 n π NB F G M) (z : β × (St1 n π NB F G M × C1 n π NB F G M))
    (hz : z ∈ support ((run1 code) s)) :
    ∃ w ∈ support ((simulateQ (H1 n π NB F G M).randomOracle (code s.1)).run s.2),
      z.2 = (w.1.2, w.2) := by
  simp only [run1, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- An ordinary step keeps the invariant. -/
theorem inv12_ord {β : Type}
    (code : St1 n π NB F G M → OracleComp (H1 n π NB F G M) (β × St1 n π NB F G M))
    (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s)
    (hq : (code s.1).IsQueryBoundP (fun x => offG x ∧ s.2 x = none) 0)
    (hst : ∀ y ∈ support (code s.1), y.2.nxt = s.1.nxt ∧ y.2.pend = s.1.pend ∧ y.2.slots =
        s.1.slots) :
    ∀ z ∈ support ((run1 code) s), Inv12 z.2 := by
  intro z hz
  obtain ⟨w, hw, hz2⟩ := run1_mem code s z hz
  rw [hz2]
  obtain ⟨h1, h2, h3⟩ := hst w.1 (mem_support_run_fst _ _ _ w hw)
  exact inv12_same s hs w.1.2 w.2 h1 h2 h3 (ro1_keeps _ s.2 w hw)
    (fun x hx hn => ro1_frozen _ _ s.2 hq w hw x hx hn)

/-- A hash query of the forger keeps the invariant: `Inv12` holds after `implG1` from a state
that satisfies it. -/
theorem inv12_hash (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (x : D5 n π F G M) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inl x))).run s), Inv12 z.2 := by
  refine inv12_ord (fun st => do let v ← valM st.prog x; pure (v, st)) s hs ?_ ?_
  · exact valM_nb s.2 s.1.prog x _ fun v => isQueryBoundP_pure _ _ _
  · intro y hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, -, rfl⟩ := hy; exact ⟨rfl, rfl, rfl⟩

/-- The final `H₂` query keeps the invariant `Inv12`. -/
theorem inv12_fin (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (mR : M × G) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inr mR)).run s), Inv12 z.2 := by
  refine inv12_ord (fun st => (fun c => (c, st)) <$> q1 (fwd (qTwo mR.2 (Y + st.off.1 • S.g) mR.1)))
    s hs ?_ ?_
  · rw [map_eq_bind_pure_comp]
    exact q1_nb _ s.2 _ (fun h => offG_fwd _ h.1) _ fun v => isQueryBoundP_pure _ _ _
  · intro y hy
    rw [support_map, Set.mem_image] at hy
    obtain ⟨_, -, rfl⟩ := hy; exact ⟨rfl, rfl, rfl⟩

/-- The key-offset request `setOff Δ δ` keeps the invariant `Inv12`. -/
theorem inv12_setOff (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (Δ : F)
    (δ : Fin n → F) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.setOff Δ δ)))).run s), Inv12 z.2 := by
  refine inv12_ord (fun st => pure ((), setOff1 st Δ δ)) s hs (isQueryBoundP_pure _ _ _) ?_
  intro y hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  unfold setOff1
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- `sign1 i m B` keeps the invariant `Inv12`: G1 asks only cached `Hs` points and a point of the
game's domain, and `nxt`, `pend` and `slots` do not change. -/
theorem inv12_sign1 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n) (m : M)
    (B : CL n G) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.sign1 i m B)))).run s), Inv12 z.2 := by
  refine inv12_ord (sign1O e i m B) s hs ?_ ?_
  · unfold sign1O
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_pure _ _ _
      · rename_i sl hsl
        split_ifs
        · exact secQ_nb s.2 i sl.tag (hs.cs i sl (List.mem_of_getElem? hsl)) _ fun _ =>
            q1_nb _ s.2 _ (fun h => offG_fwd _ h.1) _ fun _ => isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
  · intro y hy
    unfold sign1O at hy
    split_ifs at hy
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
    · split at hy
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
      · split_ifs at hy
        · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
          obtain ⟨_, -, _, -, rfl⟩ := hy; exact ⟨rfl, rfl, rfl⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩

/-- `sign2 i j ρs` keeps the invariant `Inv12`: G1 asks only cached `Hs` points and a point of the
game's domain, and `nxt`, `pend` and `slots` do not change. -/
theorem inv12_sign2 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n) (j : ℕ)
    (ρs : Fin n → F) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.sign2 i j ρs)))).run s),
        Inv12 z.2 := by
  refine inv12_ord (sign2O S sh Y i j ρs) s hs ?_ ?_
  · unfold sign2O
    split
    · rename_i m B hρ sl hse hsl
      split_ifs
      · exact secQ_nb s.2 i sl.tag (hs.cs i sl (List.mem_of_getElem? hsl)) _ fun _ =>
          q1_nb _ s.2 _ (fun h => offG_fwd _ h.1) _ fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  · intro y hy
    unfold sign2O at hy
    split at hy
    · split_ifs at hy
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨_, -, _, -, rfl⟩ := hy; exact ⟨rfl, rfl, rfl⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem secM_nb (c : C1 n π NB F G M) (i : Fin n) (b : Fin NB) (Ks : Fin n → F)
    (h : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, (c x).isSome) {β : Type}
    (k : List (Sec F) → OracleComp (H1 n π NB F G M) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun x => offG x ∧ c x = none) 0) :
    (secM i b Ks >>= k).IsQueryBoundP (fun x => offG x ∧ c x = none) 0 := by
  classical
  have hn : ∀ x ∈ hsPts (M := M) (G := G) i b Ks, ¬ (offG x ∧ c x = none) := by
    intro x hx hh
    have := h x hx
    rw [hh.2] at this
    simp at this
  unfold secM
  suffices hL : ∀ (L : List (Fin π)) (k : List (Sec F) → OracleComp (H1 n π NB F G M) β),
      (∀ v, (k v).IsQueryBoundP (fun x => offG x ∧ c x = none) 0) →
      ((L.mapM fun k => do
        let d ← q1 (F := F) (G := G) (M := M) (dePt i b Ks k 0)
        let e ← q1 (dePt i b Ks k 1)
        let a ← q1 (oPt i b Ks k 0)
        let b' ← q1 (oPt i b Ks k 1)
        let ka ← q1 (oPt i b Ks k 2)
        let kb ← q1 (oPt i b Ks k 3)
        pure ((d, e, a, b'), (ka, kb))) >>= k).IsQueryBoundP (fun x => offG x ∧ c x = none) 0 from
    hL _ k hk
  intro L
  induction L with
  | nil => intro k hk; simpa using hk []
  | cons a L ih =>
    intro k hk
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mem_hsPts (M := M) (G := G) i b Ks a
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    exact q1_nb _ c _ (hn _ h0) _ fun _ => q1_nb _ c _ (hn _ h1) _ fun _ =>
      q1_nb _ c _ (hn _ h2) _ fun _ => q1_nb _ c _ (hn _ h3) _ fun _ =>
      q1_nb _ c _ (hn _ h4) _ fun _ => q1_nb _ c _ (hn _ h5) _ fun _ => ih _ fun _ => hk _

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem allM_nb (c : C1 n π NB F G M) (l : List (Fin n))
    (f : Fin n → OracleComp (H1 n π NB F G M) Bool)
    (hf : ∀ a, (f a).IsQueryBoundP (fun x => offG x ∧ c x = none) 0) :
    (l.allM f).IsQueryBoundP (fun x => offG x ∧ c x = none) 0 :=
  nocoin_allM _ l f hf

/-- `prep3 i LJ` keeps the invariant `Inv12`: the batch's `Hs` points are already cached, so its
new slots satisfy `Inv12.cs`. -/
theorem inv12_prep3 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.prep3 i LJ)))).run s), Inv12 z.2 := by
  intro z hz
  change z ∈ support ((run1 (prep3O S i LJ)) s) at hz
  obtain ⟨w, hw, hz2⟩ := run1_mem _ s z hz
  rw [hz2]
  rcases hp : s.1.pend i with _ | p
  · have hw1 : w.1.2 = s.1 := by
      have := mem_support_run_fst _ _ _ w hw
      simp only [add_apply_inl, add_apply_inr, prep3O, hp, MonadAttach.support_pure,
          Set.mem_singleton_iff] at this
      rw [this]
    rw [hw1]
    exact inv12_same s hs s.1 w.2 rfl rfl rfl (ro1_keeps _ s.2 w hw) (fun x hx hn =>
      ro1_frozen _ _ s.2 (by simp [prep3O, hp]) w hw x hx hn)
  · rcases hΦ : p.Φ with _ | Φ
    · have hw1 : w.1.2 = s.1 := by
        have := mem_support_run_fst _ _ _ w hw
        simp only [add_apply_inl, add_apply_inr, prep3O, hp, hΦ, MonadAttach.support_pure,
            Set.mem_singleton_iff] at this
        rw [this]
      rw [hw1]
      exact inv12_same s hs s.1 w.2 rfl rfl rfl (ro1_keeps _ s.2 w hw) (fun x hx hn =>
        ro1_frozen _ _ s.2 (by simp [prep3O, hp, hΦ]) w hw x hx hn)
    · have hcp := hs.cp i p hp (by simp [hΦ])
      have hq : (prep3O S i LJ s.1).IsQueryBoundP (fun x => offG x ∧ s.2 x = none) 0 := by
        simp only [prep3O, hp, hΦ]
        refine isQueryBoundP_bind (m := 0) (allM_nb s.2 _ _ fun l =>
          q1_nb _ s.2 _ (fun h => offG_fwd _ h.1) _ fun _ =>
          valM_nb s.2 s.1.prog _ _ fun _ => isQueryBoundP_pure _ _ _) fun ok _ => ?_
        exact secM_nb s.2 i p.b p.Ks hcp _ fun _ => isQueryBoundP_pure _ _ _
      have hkeep := ro1_keeps _ s.2 w hw
      have hfroz : ∀ x, offG x → s.2 x = none → w.2 x = none :=
        fun x hx hn => ro1_frozen _ _ s.2 hq w hw x hx hn
      have hsome : ∀ x, (s.2 x).isSome → (w.2 x).isSome := by
        intro x hx
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
        simp [hkeep x v hv]
      have hw1 := mem_support_run_fst _ _ _ w hw
      simp only [prep3O, hp, hΦ, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hw1
      obtain ⟨ok, -, sl, -, hweq⟩ := hw1
      rw [hweq]
      have hoffK : ∀ i b, offG (kPt i b : D1 n π NB F G M) := fun _ _ => by simp [offG, isG, kPt]
      have hoffS : ∀ (i : Fin n) (b : Fin NB) (Ks : Fin n → F),
          ∀ x ∈ hsPts (M := M) (G := G) (NB := NB) (π := π) i b Ks, offG x := by
        intro i b Ks x hx
        simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx
        obtain ⟨k, -, hx⟩ := hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
        all_goals first | rfl | simp at h
      refine ⟨fun l b hb => hfroz _ (hoffK l b) (hs.hk l b hb), fun l b Ks hb x hx => ?_,
        fun l q hq' => ?_, fun l q hq' hΦ' x hx => ?_, fun l sl' hsl' x hx => ?_,
        fun l sl' hsl' => ?_⟩
      · dsimp only at hb
        refine hfroz _ (hoffS l b Ks x hx) (hs.hs l b Ks ?_ x hx)
        rcases hb with hb | ⟨q, hq', hqb, hqΦ⟩
        · exact Or.inl hb
        · right
          by_cases hl : l = i
          · subst hl; simp at hq'
          · rw [Function.update_of_ne hl] at hq'; exact ⟨q, hq', hqb, hqΦ⟩
      · dsimp only at hq' ⊢
        by_cases hl : l = i
        · subst hl; simp at hq'
        · rw [Function.update_of_ne hl] at hq'; exact hs.pb l q hq'
      · dsimp only at hq' ⊢
        by_cases hl : l = i
        · subst hl; simp at hq'
        · rw [Function.update_of_ne hl] at hq'; exact hsome _ (hs.cp l q hq' hΦ' x hx)
      · simp only at hsl'
        split_ifs at hsl' with hok
        · by_cases hl : l = i
          · subst hl
            rw [Function.update_self, List.mem_append] at hsl'
            rcases hsl' with h | h
            · exact hsome _ (hs.cs l sl' h x hx)
            · rw [List.mem_ofFn] at h
              obtain ⟨k, rfl⟩ := h
              exact hsome _ (hcp x hx)
          · rw [Function.update_of_ne hl] at hsl'; exact hsome _ (hs.cs l sl' hsl' x hx)
        · exact hsome _ (hs.cs l sl' hsl' x hx)
      · simp only at hsl' ⊢
        split_ifs at hsl' with hok
        · by_cases hl : l = i
          · subst hl
            rw [Function.update_self, List.mem_append] at hsl'
            rcases hsl' with h | h
            · exact hs.sb l sl' h
            · rw [List.mem_ofFn] at h
              obtain ⟨k, rfl⟩ := h
              have := hs.pb l p hp
              simp only
              omega
          · rw [Function.update_of_ne hl] at hsl'; exact hs.sb l sl' hsl'
        · exact hs.sb l sl' hsl'

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem hsPts_ne_kPt (i i' : Fin n) (b b' : Fin NB) (Ks : Fin n → F) :
    ∀ x ∈ hsPts (M := M) (G := G) (π := π) i b Ks, x ≠ kPt i' b' := by
  intro x hx
  simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx
  obtain ⟨k, -, hx⟩ := hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first | (simp at h) | simp [dePt, oPt, kPt]

/-- `prep1 i` keeps the invariant `Inv12`: only `Hk(i, b)` is newly cached, and the new pending
batch `b` is the last one, so its `Hs` points are still free. -/
theorem inv12_prep1 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.prep1 i)))).run s), Inv12 z.2 := by
  intro z hz
  change z ∈ support ((run1 (prep1O e (π := π) (G := G) (M := M) i)) s) at hz
  by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none ∧ s.1.nxt i < NB
  · set b : Fin NB := ⟨s.1.nxt i, hc.2.2⟩ with hb
    have hfresh : s.2 (kPt i b) = none := hs.hk i b le_rfl
    have hrun : (run1 (prep1O e (π := π) (G := G) (M := M) i)) s =
        ($ᵗ F : ProbComp F) >>= fun u => pure (some u, ({ s.1 with
          nxt := Function.update s.1.nxt i (s.1.nxt i + 1)
          pend := Function.update s.1.pend i (some ⟨b, u, none, fun _ => 0⟩) },
          s.2.cacheQuery (kPt i b) u)) := by
      unfold run1 prep1O
      rw [dite_eq_left hc]
      simp only [simulateQ_bind, StateT.run_bind, q1, simulateQ_spec_query, simulateQ_pure,
        StateT.run_pure]
      rw [randomOracle.run_eq, hfresh]
      simp only [bind_assoc, pure_bind]
      rfl
    rw [hrun] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    have hcq : ∀ x, x ≠ kPt i b → (s.2.cacheQuery (kPt i b) u) x = s.2 x :=
      fun x hx => QueryCache.cacheQuery_of_ne _ _ hx
    have hsome : ∀ x, (s.2 x).isSome → ((s.2.cacheQuery (kPt i b) u) x).isSome := by
      intro x hx
      by_cases hxk : x = kPt i b
      · subst hxk; simp
      · rw [hcq x hxk]; exact hx
    refine ⟨fun l b' hb' => ?_, fun l b' Ks hb' x hx => ?_, fun l q hq => ?_,
      fun l q hq hΦ x hx => ?_, fun l sl hsl x hx => hsome _ (hs.cs l sl hsl x hx),
      fun l sl hsl => ?_⟩
    · dsimp only at hb'
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self] at hb'
        have hne : kPt l b' ≠ (kPt l b : D1 n π NB F G M) := by
          intro h
          have h' : b' = b := by
            simp only [kPt, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
            exact h
          subst h'
          simp [hb] at hb'
        rw [hcq _ hne]
        exact hs.hk l b' (by omega)
      · rw [Function.update_of_ne hl] at hb'
        rw [hcq _ (by simp [kPt, hl])]
        exact hs.hk l b' hb'
    · dsimp only at hb'
      rw [hcq _ (hsPts_ne_kPt _ _ _ _ _ x hx)]
      refine hs.hs l b' Ks ?_ x hx
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self, Function.update_self] at hb'
        rcases hb' with hb' | ⟨q, hq, hqb, -⟩
        · left; omega
        · left
          simp only [Option.some.injEq] at hq
          rw [← hq] at hqb
          rw [← hqb]
      · rw [Function.update_of_ne hl, Function.update_of_ne hl] at hb'
        exact hb'
    · dsimp only at hq ⊢
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self] at hq
        simp only [Option.some.injEq] at hq
        rw [← hq, Function.update_self]
      · rw [Function.update_of_ne hl] at hq
        rw [Function.update_of_ne hl]
        exact hs.pb l q hq
    · dsimp only at hq
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self] at hq
        simp only [Option.some.injEq] at hq
        rw [← hq] at hΦ
        exact absurd rfl hΦ
      · rw [Function.update_of_ne hl] at hq
        exact hsome _ (hs.cp l q hq hΦ x hx)
    · dsimp only
      have := hs.sb l sl hsl
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hl]; exact this
  · have hrun : (run1 (prep1O e (π := π) (G := G) (M := M) i)) s = pure (none, s) := by
      unfold run1 prep1O
      rw [dite_eq_right hc]
      simp
    rw [hrun] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem mem_hsPts_de (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) (c2 : Fin 2) :
    dePt i b Ks k c2 ∈ hsPts (M := M) (G := G) i b Ks := by
  classical
  obtain ⟨h0, h1, -⟩ := mem_hsPts (M := M) (G := G) i b Ks k
  rcases Fin.exists_fin_two.mp ⟨c2, rfl⟩ with h | h <;> subst h <;> assumption

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G]
  [SampleableType F] in
theorem mem_hsPts_o (i : Fin n) (b : Fin NB) (Ks : Fin n → F) (k : Fin π) (c4 : Fin 4) :
    oPt i b Ks k c4 ∈ hsPts (M := M) (G := G) i b Ks := by
  classical
  obtain ⟨-, -, h2, h3, h4, h5⟩ := mem_hsPts (M := M) (G := G) i b Ks k
  match c4 with
  | 0 => exact h2
  | 1 => exact h3
  | 2 => exact h4
  | 3 => exact h5

/-- G1's round 2 with fresh secrets. On the invariant, with `i`'s batch `p` pending and round 2
not run, `run1 (prep2O S i Ks)` from `s` is distributed as: draw the batch secrets `v` uniformly,
write them to the cache at the batch's `Hs` points (`wrB`), and run `p5of` translated by `tau`. -/
theorem run1_prep2 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n)
    (Ks : Fin n → F) (p : Pend1 n π NB F) (hp : s.1.pend i = some p) (hΦ : p.Φ = none) :
    (run1 (prep2O S i Ks)) s =ᵈ (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun v =>
        (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ (H1 n π NB F G M).randomOracle
          (simulateQ (tau s.1.prog) (p5of S s.1 i p Ks v))).run
            (wrB s.2 i p.b (Function.update Ks i p.Kh) v)) := by
  have hf : ∀ x ∈ hsPts (M := M) (G := G) i p.b (Function.update Ks i p.Kh), s.2 x = none :=
    hs.hs i p.b _ (Or.inr ⟨p, hp, rfl, hΦ⟩)
  have h1 := secM_fresh s.2 i p.b _ hf (fun l => simulateQ (tau s.1.prog)
    (p5of S s.1 i p Ks (secFn l)))
  simp only [secFn_map] at h1
  have h2 := h1.bind_left (fun z => (pure (z.1.1, (z.1.2, z.2))) : _ → ProbComp _)
  unfold run1
  rw [prep2O_pending S s.1 i p hp hΦ Ks]
  refine h2.trans ?_
  simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.rfl

/-- `prep2 i Ks` keeps the invariant `Inv12`: the `Hs` points of `i`'s pending batch become cached
(`Inv12.cp`), and no other `Hs` point or `Hk` point is newly cached. -/
theorem inv12_prep2 (s : St1 n π NB F G M × C1 n π NB F G M) (hs : Inv12 s) (i : Fin n)
    (Ks : Fin n → F) :
    ∀ z ∈ support ((implG1 S e (NB := NB) sh Y (.inl (.inr (.prep2 i Ks)))).run s), Inv12 z.2 := by
  intro z hz
  change z ∈ support ((run1 (prep2O S i Ks)) s) at hz
  by_cases hmain : ∃ p, s.1.pend i = some p ∧ p.Φ = none
  · obtain ⟨p, hp, hΦ⟩ := hmain
    set Ks' := Function.update Ks i p.Kh with hKs'
    have hf : ∀ x ∈ hsPts (M := M) (G := G) i p.b Ks', s.2 x = none :=
      hs.hs i p.b _ (Or.inr ⟨p, hp, rfl, hΦ⟩)
    rw [support_eq_of_evalDistEq (run1_prep2 S s hs i Ks p hp hΦ)] at hz
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨v, -, w, hw, rfl⟩ := hz
    set W := wrB s.2 i p.b Ks' v with hW
    -- the written cache
    have hWkeep : ∀ x u, s.2 x = some u → W x = some u := by
      intro x u hx
      rw [hW, wrB_other _ _ _ _ _ _ fun k c2 c4 => ⟨?_, ?_⟩]
      · exact hx
      · intro h; subst h
        rw [hf _ (mem_hsPts_de i p.b Ks' k c2)] at hx; cases hx
      · intro h; subst h
        rw [hf _ (mem_hsPts_o i p.b Ks' k c4)] at hx; cases hx
    have hWfroz : ∀ x, x ∉ hsPts (M := M) (G := G) i p.b Ks' → W x = s.2 x := by
      intro x hx
      refine wrB_other _ _ _ _ _ _ fun k c2 c4 => ⟨fun h => hx ?_, fun h => hx ?_⟩
      · subst h; exact mem_hsPts_de i p.b Ks' k c2
      · subst h; exact mem_hsPts_o i p.b Ks' k c4
    have hWin : ∀ x ∈ hsPts (M := M) (G := G) i p.b Ks', (W x).isSome := by
      intro x hx
      simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx
      obtain ⟨k, -, hx⟩ := hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first
        | (simp at h)
        | (simp [hW, wrB, wrL_dePt i p.b Ks' v _ (List.nodup_finRange π),
            wrL_oPt i p.b Ks' v _ (List.nodup_finRange π)])
    -- the run on game points
    have hq : (simulateQ (tau (NB := NB) s.1.prog) (p5of S s.1 i p Ks v)).IsQueryBoundP
        (fun x => offG x ∧ W x = none) 0 := by
      simp only [p5of, simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure]
      exact valM_nb W s.1.prog _ _ fun _ => valM_nb W s.1.prog _ _ fun _ => isQueryBoundP_pure _ _ _
    have hkeep : ∀ x u, s.2 x = some u → w.2 x = some u :=
      fun x u hx => ro1_keeps _ W w hw x u (hWkeep x u hx)
    have hsome : ∀ x, (s.2 x).isSome → (w.2 x).isSome := by
      intro x hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
      simp [hkeep x u hu]
    have hfroz : ∀ x, offG x → x ∉ hsPts (M := M) (G := G) i p.b Ks' → s.2 x = none →
        w.2 x = none := fun x hx hn h0 =>
      ro1_frozen _ _ W hq w hw x hx (by rw [hWfroz x hn]; exact h0)
    have hin : ∀ x ∈ hsPts (M := M) (G := G) i p.b Ks', (w.2 x).isSome := by
      intro x hx
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hWin x hx)
      simp [ro1_keeps _ W w hw x u hu]
    have hw1 := mem_support_run_fst _ _ _ w hw
    simp only [p5of, simulateQ_bind, simulateQ_tau_hq5, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hw1
    obtain ⟨Φ, -, c', -, hweq⟩ := hw1
    simp only
    rw [hweq]
    have hoffK : ∀ i b, offG (kPt i b : D1 n π NB F G M) := fun _ _ => by simp [offG, isG, kPt]
    have hoffS : ∀ (i : Fin n) (b : Fin NB) (Ks : Fin n → F),
        ∀ x ∈ hsPts (M := M) (G := G) (NB := NB) (π := π) i b Ks, offG x := by
      intro i b Ks x hx
      simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx
      obtain ⟨k, -, hx⟩ := hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first | rfl | simp at h
    have hpb := hs.pb i p hp
    -- the batch points of round 2 are not those of later batches
    have hnotin : ∀ (l : Fin n) (b : Fin NB) (Ks'' : Fin n → F), (l ≠ i ∨ p.b ≠ b) →
        ∀ x ∈ hsPts (M := M) (G := G) (π := π) l b Ks'',
          x ∉ hsPts (M := M) (G := G) (π := π) i p.b Ks' := by
      intro l b Ks'' hne x hx hx'
      simp only [hsPts, List.mem_flatMap, List.mem_cons] at hx hx'
      obtain ⟨k, -, hx⟩ := hx
      obtain ⟨k', -, hx'⟩ := hx'
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | h <;>
        rcases hx' with h' | h' | h' | h' | h' | h' | h' <;>
        first
          | (simp at h)
          | (simp at h')
          | (simp only [dePt, oPt, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq]
               at h'
             done)
          | (simp only [dePt, oPt, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
               at h'
             rcases hne with hne | hne <;> first | exact hne h'.1 | exact hne h'.2.1.symm)
    refine ⟨fun l b hb => ?_, fun l b Ks'' hb x hx => ?_, fun l q hq' => ?_,
      fun l q hq' hΦ' x hx => ?_, fun l sl hsl x hx => hsome _ (hs.cs l sl hsl x hx),
      fun l sl hsl => hs.sb l sl hsl⟩
    · exact hfroz _ (hoffK l b) (fun h => hsPts_ne_kPt _ _ _ _ _ _ h rfl) (hs.hk l b hb)
    · dsimp only at hb
      have hold : s.1.nxt l ≤ b ∨ ∃ q, s.1.pend l = some q ∧ q.b = b ∧ q.Φ = none := by
        by_cases hl : l = i
        · subst hl
          rw [Function.update_self] at hb
          rcases hb with hb | ⟨q, hq, -, hqΦ⟩
          · exact Or.inl hb
          · simp only [Option.some.injEq] at hq; rw [← hq] at hqΦ; simp at hqΦ
        · rw [Function.update_of_ne hl] at hb; exact hb
      have hne : l ≠ i ∨ p.b ≠ b := by
        by_cases hl : l = i
        · subst hl
          right
          rcases hold with hb' | ⟨q, hq, hqb, hqΦ⟩
          · intro h; rw [← h] at hb'; omega
          · rw [Function.update_self] at hb
            rcases hb with hb | ⟨q', hq', -, hqΦ'⟩
            · intro h; rw [← h] at hb; omega
            · simp only [Option.some.injEq] at hq'; rw [← hq'] at hqΦ'; simp at hqΦ'
        · exact Or.inl hl
      exact hfroz _ (hoffS l b Ks'' x hx) (hnotin l b Ks'' hne x hx) (hs.hs l b Ks'' hold x hx)
    · dsimp only at hq' ⊢
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self] at hq'
        simp only [Option.some.injEq] at hq'
        rw [← hq']; exact hpb
      · rw [Function.update_of_ne hl] at hq'; exact hs.pb l q hq'
    · dsimp only at hq'
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self] at hq'
        simp only [Option.some.injEq] at hq'
        rw [← hq'] at hx
        exact hin x hx
      · rw [Function.update_of_ne hl] at hq'
        exact hsome _ (hs.cp l q hq' hΦ' x hx)
  · have hG1 : (run1 (prep2O S i Ks)) s = pure (none, s) := by
      unfold run1 prep2O
      rcases hp : s.1.pend i with _ | p
      · simp
      · have hΦ : p.Φ ≠ none := fun h => hmain ⟨p, hp, h⟩
        simp [hΦ]
    rw [hG1] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs

end Frost.Fig5
