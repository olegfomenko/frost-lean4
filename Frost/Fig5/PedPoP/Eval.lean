import Frost.Fig5.PedPoP.Red

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: deterministic semantics

  With the signing hashes fixed to a function `Hp` and the batch secrets from a list, a PedPoP
  game run is a computation over the KeyGen proof oracle alone (`subP Hp`), and the trusted-dealer
  list game is a pure computation (`implP5`). This module evaluates the reduction's nested
  simulations against `Hp` and shows they are seeded runs of these computations.
-/

open OracleComp OracleSpec

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP
    (runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt seedStep runSeed
    runSeed_query_bind runSeed_bind outH_query_bind runH_fst_log)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ} {α : Type}

section subst

variable [DecidableEq F] [DecidableEq G] [DecidableEq M]

/-- Signing hashes answered by `Hp`, KeyGen proof queries kept. -/
def subQ (Hp : D5 n π F G M → F) : QueryImpl (QH5 n π F G M) (OracleComp (KD n G →ₒ F))
  | .inl x => liftM (OracleSpec.query (spec := KD n G →ₒ F) x)
  | .inr p => pure (Hp p)

/-- A run with the signing hashes fixed to `Hp`. -/
def subP (Hp : D5 n π F G M → F) (oa : OracleComp (QH5 n π F G M) α) :
    OracleComp (KD n G →ₒ F) α :=
  simulateQ (subQ Hp) oa

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Substituting the signing hashes in `pure a` gives `pure a`. -/
@[simp] theorem subP_pure (Hp : D5 n π F G M → F) (a : α) :
    subP Hp (pure a : OracleComp (QH5 n π F G M) α) = pure a := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Substituting the signing hashes commutes with bind. -/
theorem subP_bind {β : Type} (Hp : D5 n π F G M → F) (oa : OracleComp (QH5 n π F G M) α)
    (ob : α → OracleComp (QH5 n π F G M) β) :
    subP Hp (oa >>= ob) = subP Hp oa >>= fun a => subP Hp (ob a) := by
  simp [subP]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- A KeyGen proof query stays a query under `subP`; the continuation is substituted. -/
theorem subP_query_inl (Hp : D5 n π F G M → F) (x : KD n G)
    (k : F → OracleComp (QH5 n π F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH5 n π F G M) (.inl x)) >>= k) =
      liftM (OracleSpec.query (spec := KD n G →ₒ F) x) >>= fun v => subP Hp (k v) := by
  simp [subP, subQ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash query at `p` is answered by `Hp p` under `subP`: no query is left. -/
theorem subP_query_inr (Hp : D5 n π F G M → F) (p : D5 n π F G M)
    (k : F → OracleComp (QH5 n π F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH5 n π F G M) (.inr p)) >>= k) =
      subP Hp (k (Hp p)) := by
  simp [subP, subQ]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **The eager run on the joint domain** is the eager run of the substituted computation. -/
theorem outH_subP (Hk : KD n G → F) (Hp : D5 n π F G M → F) (oa : OracleComp (QH5 n π F G M) α) :
    outH (Sum.elim Hk Hp) oa = outH Hk (subP Hp oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with x | p
    · rw [outH_query_bind, subP_query_inl, outH_query_bind]; exact ih _
    · rw [outH_query_bind, subP_query_inr]; exact ih _

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A coin-free signing computation, substituted, is its eager value. -/
theorem subP_liftL (Hp : D5 n π F G M → F) (oa : OracleComp (RS5 n π F G M) α) :
    subP Hp (simulateQ liftL oa) = pure (outH Hp (simulateQ liftL5 oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with m | x
    · simp only [simulateQ_bind, simulateQ_spec_query]
      exact ih (0 : Fin (m + 1))
    · simp only [simulateQ_bind, simulateQ_spec_query, liftL, liftL5]
      rw [subP_query_inr, outH_query_bind]
      exact ih _

end subst

/-! ## The trusted-dealer list game against fixed hashes -/

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runH_sim_fst' {D σ ι : Type} [DecidableEq D] {spec : OracleSpec ι} (H : D → F)
    (impl : QueryImpl spec (StateT σ (OracleComp (D →ₒ F))))
    (implP : QueryImpl spec (StateT σ Id))
    (hstep : ∀ t st L, (runH H ((impl t).run st) L).1 = ((implP t).run st : Id _))
    (oa : OracleComp spec α) :
    ∀ st L, (runH H ((simulateQ impl oa).run st) L).1 = ((simulateQ implP oa).run st : Id _) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L; rfl
  | query_bind t k ih =>
    intro st L
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runH_bind]
    rw [hstep, ih]
    rfl

section pure

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- One honest request against the hashes `Hp`, with the batch secrets from the list. -/
noncomputable def stepP (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) : (G5S n π F G M).Range q ×
        (St5 n π F G M × List (Secs π F)) :=
  outH Hp (simulateQ liftL5 ((honest5L S e false sh Y q).run s))

/-- **The trusted-dealer list game against the hashes `Hp`.** -/
noncomputable def implP5 (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × List (Secs π F)) Id)
  | .inl p => fun s => pure (Hp p, s)
  | .inr q => fun s => pure (stepP S e Hp sh Y q s)

/-- A pure game run. -/
noncomputable def gameP5 (A : Forger5 n π F G M) (ω : A.Tape) (Hp : D5 n π F G M → F)
    (sh : Fin n → F) (Y : G) (L : List (Secs π F)) :
    (M × G × F) × (St5 n π F G M × List (Secs π F)) :=
  ((simulateQ (implP5 S e Hp sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
    (St5.init, L) : Id _)

/-- The result of a pure game run. -/
def resP5 (Hp : D5 n π F G M → F) (Y : G) (z : (M × G × F) × (St5 n π F G M × List (Secs π F))) :
    Res5 n π F G M :=
  ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, Hp (qTwo z.1.2.1 (Y + z.2.1.off.1 • S.g) z.1.1),
    Y + z.2.1.off.1 • S.g⟩

theorem runH_game5L (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (t : (S5 n π F G M).Domain)
    (s : St5 n π F G M × List (Secs π F)) (L : List (D5 n π F G M)) :
    (runH Hp ((game5L S e sh Y t).run s) L).1 = ((implP5 S e Hp sh Y t).run s : Id _) := by
  rcases t with p | q
  · change (runH Hp (liftM (OracleSpec.query (spec := H5 n π F G M) p) >>=
      fun c => pure (c, s)) L).1 = _
    rw [runH_query_bind]
    rfl
  · change _ = (runH Hp (simulateQ liftL5 ((honest5L S e false sh Y q).run s)) []).1
    exact runH_fst_log _ _ _ _

/-- **The real run against `Hp` is the pure run.** -/
theorem oa5L_out (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (L : List (Secs π F)) (Hp : D5 n π F G M → F) :
    outH Hp (oa5L S e A ω sh Y L) = resP5 S Hp Y (gameP5 S e A ω Hp sh Y L) := by
  unfold outH oa5L resP5 gameP5
  rw [runH_bind, runH_sim_fst' Hp _ _ (runH_game5L S e Hp sh Y), runH_query_bind, runH_pure]

/-! ## The reduction's stages against `Hp` -/

variable [Finite F]

omit [Finite F] in
/-- **A KeyGen stage of the reduction, against the pure dealer game**, is the seeded run of the
substituted stage; the honest state is untouched. -/
theorem implP_bImplH (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G)
    (oa : OracleComp (QH5 n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : St5 n π F G M × List (Secs π F)),
      ((simulateQ (implP5 S e Hp sh Y) ((simulateQ (bImplH (π := π)) oa).run st)).run pst :
        Id _) = pure (runSeed (subP Hp oa) st, pst) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pst; rfl
  | query_bind t k ih =>
    intro st pst
    rcases t with x | p
    · rw [subP_query_inl, runSeed_query_bind, ← ih]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rfl
    · rw [subP_query_inr, ← ih]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rfl

/-- The deterministic rewinding for `l`, with the signing hashes fixed to `Hp`. -/
def extractD (Hp : D5 n π F G M → F) (A : PPForger5 n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    Option (Obs (KGR A) (KD n G) F) :=
  if ValidObs (kgTgt (A := A)) (kgValid S A) l z then
    match Frost.ROM.posOf (kgTgt (A := A)) l z with
    | some s =>
      if s < Q then
        ((vs.take N).map fun v =>
          seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u.take s ++ v, [])))
          |>.find? fun b => decide (Good (kgTgt (A := A)) (kgValid S A) l z b)
      else none
    | none => none
  else none

omit [Finite F] in
/-- The reduction's reruns of KeyGen round 1, one for each seed `pre ++ v` with `v` in `vs`,
evaluated against the pure dealer game `implP5`, are the seeded observations of the substituted
`kgComp`; the dealer game's state `pst` is untouched. -/
theorem implP_reruns (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (A : PPForger5 n d π F G M)
    (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache)
    (pre : List F) (vs : List (List F)) (pst : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (implP5 S e Hp sh Y)
      (vs.mapM fun v => seedObs <$> kgRunB S e A ω hb (c0, pre ++ v, []))).run pst : Id _) =
      pure (vs.map fun v => seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, pre ++ v, [])),
        pst) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map]
    have e1 := implP_bImplH S e Hp sh Y (kgComp S e A ω hb) (c0, pre ++ v, []) pst
    unfold kgRunB
    rw [e1]
    simp only [pure_bind, map_pure, simulateQ_pure, StateT.run_pure]
    unfold kgRunB at ih
    rw [ih]
    rfl

omit [Finite F] in
/-- The reduction's rewinding `extractB` for `l`, evaluated against the pure dealer game `implP5`,
returns the deterministic rewinding `extractD`; the dealer game's state `pst` is untouched. -/
theorem implP_extractB (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G)
    (A : PPForger5 n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (l : Fin n)
    (pst : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (implP5 S e Hp sh Y)
      (extractB S e A ω hb c0 Q N u vs z l)).run pst : Id _) =
      pure (extractD S e Hp A ω hb c0 Q N u vs z l, pst) := by
  unfold extractB extractD
  split_ifs with hv
  · cases hp : Frost.ROM.posOf (kgTgt (A := A)) l z with
    | none => rfl
    | some s =>
      simp only
      split_ifs with hs
      · simp only [simulateQ_bind, StateT.run_bind]
        rw [implP_reruns S e Hp sh Y A ω hb c0 (u.take s) (vs.take N) pst]
        rfl
      · rfl
  · rfl

/-- The rewinding for every participant. -/
def extractAllD (Hp : D5 n π F G M → F) (A : PPForger5 n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) :
    List (Option (Obs (KGR A) (KD n G) F)) :=
  (List.finRange n).map fun l =>
    if l ∈ corrSet e then extractD S e Hp A ω hb c0 Q N u vs z l else none

omit [Finite F] in
/-- The reduction's rewinding for every participant, evaluated against the pure dealer game
`implP5`, returns `extractAllD`; the dealer game's state `pst` is untouched. -/
theorem implP_extractAll (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G)
    (A : PPForger5 n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (pst : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (implP5 S e Hp sh Y)
      ((List.finRange n).mapM fun l =>
        if l ∈ corrSet e then extractB S e A ω hb c0 Q N u vs z l else pure none)).run pst :
          Id _) =
      pure (extractAllD S e Hp A ω hb c0 Q N u vs z, pst) := by
  unfold extractAllD
  generalize List.finRange n = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind]
    by_cases hl : l ∈ corrSet e
    · simp only [hl, ite_true]
      rw [implP_extractB S e Hp sh Y A ω hb c0 Q N u vs z l pst]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]
    · simp only [hl, ite_false, simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]

/-- The signing phase against fixed hashes: KeyGen proof queries seeded, signing hashes `Hp`, the
honest participants `stepP`. -/
noncomputable def jointJ (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) :
    QueryImpl (QSp5 n π F G M)
      (StateT (SeedState (KD n G) F × (St5 n π F G M × List (Secs π F))) Id)
  | .inl (.inl x) => fun p => pure ((seedStep x p.1).1, ((seedStep x p.1).2, p.2))
  | .inl (.inr q) => fun p => pure (Hp q, p)
  | .inr (.prep1 i) => fun p =>
    pure ((stepP S e Hp sh Y (.prep1 i) p.2).1, (p.1, (stepP S e Hp sh Y (.prep1 i) p.2).2))
  | .inr (.prep2 i Ks) => fun p =>
    pure ((stepP S e Hp sh Y (.prep2 i Ks) p.2).1, (p.1, (stepP S e Hp sh Y (.prep2 i Ks) p.2).2))
  | .inr (.prep3 i LJ) => fun p =>
    pure ((stepP S e Hp sh Y (.prep3 i LJ) p.2).1, (p.1, (stepP S e Hp sh Y (.prep3 i LJ) p.2).2))
  | .inr (.sign1 i m B) => fun p =>
    pure ((stepP S e Hp sh Y (.sign1 i m B) p.2).1,
      (p.1, (stepP S e Hp sh Y (.sign1 i m B) p.2).2))
  | .inr (.sign2 i j ρs) => fun p =>
    pure ((stepP S e Hp sh Y (.sign2 i j ρs) p.2).1,
      (p.1, (stepP S e Hp sh Y (.sign2 i j ρs) p.2).2))

omit [Finite F] in
/-- **The reduction's signing phase against the pure dealer game** is a run of `jointJ`. -/
theorem implP_bImplM (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G)
    (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : St5 n π F G M × List (Secs π F)),
      ((simulateQ (implP5 S e Hp sh Y) ((simulateQ bImplM oa).run st)).run pst : Id _) =
        (fun r => ((r.1, r.2.1), r.2.2))
          ((simulateQ (jointJ S e Hp sh Y) oa).run (st, pst) : Id _) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pst; rfl
  | query_bind t k ih =>
    intro st pst
    rcases t with (x | p) | q
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact ih _ _ _
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact ih _ _ _
    · cases q <;>
      · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        exact ih _ _ _

omit [Finite F] in
/-- One step of the list signing phase `ppImpl5L`, with the signing hashes fixed to `Hp` and the
KeyGen proof queries seeded, is one step of `jointJ` (with the state components reordered). The
step version of `seed_ppImpl`. -/
theorem seed_ppImpl_step (Hp : D5 n π F G M → F) (s : Fin n → F) (Y : G)
    (t : (QSp5 n π F G M).Domain) (st : SeedState (KD n G) F)
    (pst : St5 n π F G M × List (Secs π F)) :
    runSeed (subP Hp ((ppImpl5L S e s Y t).run pst)) st =
      (fun r => ((r.1, r.2.2), r.2.1)) ((jointJ S e Hp s Y t).run (st, pst) : Id _) := by
  rcases t with (x | p) | q
  · change runSeed (subP Hp ((fun c => (c, pst)) <$>
      liftM (OracleSpec.query (spec := QH5 n π F G M) (.inl x)))) st = _
    rw [map_eq_bind_pure_comp, subP_query_inl, runSeed_query_bind]
    rfl
  · change runSeed (subP Hp ((fun c => (c, pst)) <$>
      liftM (OracleSpec.query (spec := QH5 n π F G M) (.inr p)))) st = _
    rw [map_eq_bind_pure_comp, subP_query_inr]
    rfl
  · cases q with
    | prep1 i =>
      change runSeed (subP Hp (simulateQ liftL ((honest5L S e false s Y (.prep1 i)).run pst))) st =
          _
      rw [subP_liftL]; rfl
    | prep2 i Ks =>
      change runSeed (subP Hp (simulateQ liftL ((honest5L S e false s Y (.prep2 i Ks)).run pst)))
        st = _
      rw [subP_liftL]; rfl
    | prep3 i LJ =>
      change runSeed (subP Hp (simulateQ liftL ((honest5L S e false s Y (.prep3 i LJ)).run pst)))
        st = _
      rw [subP_liftL]; rfl
    | sign1 i m B =>
      change runSeed (subP Hp (simulateQ liftL ((honest5L S e false s Y (.sign1 i m B)).run pst)))
        st = _
      rw [subP_liftL]; rfl
    | sign2 i j ρs =>
      change runSeed (subP Hp (simulateQ liftL ((honest5L S e false s Y (.sign2 i j ρs)).run pst)))
        st = _
      rw [subP_liftL]; rfl

omit [Finite F] in
/-- **The PedPoP signing phase, seeded and substituted**, is a run of `jointJ`. -/
theorem seed_ppImpl (Hp : D5 n π F G M → F) (s : Fin n → F) (Y : G)
    (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : St5 n π F G M × List (Secs π F)),
      runSeed (subP Hp ((simulateQ (ppImpl5L S e s Y) oa).run pst)) st =
        (fun r => ((r.1, r.2.2), r.2.1))
          ((simulateQ (jointJ S e Hp s Y) oa).run (st, pst) : Id _) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pst; rfl
  | query_bind t k ih =>
    intro st pst
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [subP_bind, runSeed_bind, seed_ppImpl_step, ih]
    rfl

end pure

end Frost.Fig5.PedPoP
