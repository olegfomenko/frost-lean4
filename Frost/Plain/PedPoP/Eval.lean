import Frost.Plain.PedPoP.Red

/-!
  # Plain FROST with PedPoP: deterministic semantics

  With the signing hashes fixed to a function `Hp`, a PedPoP game run is a computation over the
  KeyGen proof oracle alone (`subP Hp`). This module evaluates the reduction's nested simulations
  against `Hp` and shows they are seeded runs of these computations.
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}

section subst

variable [DecidableEq G] [DecidableEq M]

/-- Signing hashes answered by `Hp`, KeyGen proof queries kept. -/
def subQ (Hp : PD n G M → F) : QueryImpl (QH n F G M) (OracleComp (KD n G →ₒ F))
  | .inl x => liftM (OracleSpec.query (spec := KD n G →ₒ F) x)
  | .inr p => pure (Hp p)

/-- A run with the signing hashes fixed to `Hp`. -/
def subP (Hp : PD n G M → F) (oa : OracleComp (QH n F G M) α) : OracleComp (KD n G →ₒ F) α :=
  simulateQ (subQ Hp) oa

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Fixing the signing hashes leaves a pure computation unchanged. -/
@[simp] theorem subP_pure (Hp : PD n G M → F) (a : α) :
    subP Hp (pure a : OracleComp (QH n F G M) α) = pure a := rfl

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- `subP Hp` commutes with bind. -/
theorem subP_bind {β : Type} (Hp : PD n G M → F) (oa : OracleComp (QH n F G M) α)
    (ob : α → OracleComp (QH n F G M) β) :
    subP Hp (oa >>= ob) = subP Hp oa >>= fun a => subP Hp (ob a) := by
  simp [subP]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Under `subP Hp`, a KeyGen proof query stays a query. -/
theorem subP_query_inl (Hp : PD n G M → F) (x : KD n G) (k : F → OracleComp (QH n F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH n F G M) (.inl x)) >>= k) =
      liftM (OracleSpec.query (spec := KD n G →ₒ F) x) >>= fun v => subP Hp (k v) := by
  simp [subP, subQ]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Under `subP Hp`, a signing-hash query at `p` is answered with `Hp p`. -/
theorem subP_query_inr (Hp : PD n G M → F) (p : PD n G M) (k : F → OracleComp (QH n F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH n F G M) (.inr p)) >>= k) =
        subP Hp (k (Hp p)) := by
  simp [subP, subQ]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **The eager run on the joint domain** is the eager run of the substituted computation. -/
theorem outH_subP (Hk : KD n G → F) (Hp : PD n G M → F) (oa : OracleComp (QH n F G M) α) :
    outH (Sum.elim Hk Hp) oa = outH Hk (subP Hp oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with x | p
    · rw [outH_query_bind, subP_query_inl, outH_query_bind]; exact ih _
    · rw [outH_query_bind, subP_query_inr]; exact ih _

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash computation lifted to the joint oracle and substituted is its eager value. -/
theorem subP_liftP (Hp : PD n G M → F) (oa : OracleComp (PH n F G M) α) :
    subP Hp (liftP oa) = pure (outH Hp oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind p k ih =>
    rw [outH_query_bind, ← ih]
    simp [liftP, subP, subQ, pq]

end subst

/-! ## The reduction's stages against `Hp` -/

section stages

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- **A KeyGen stage of the reduction, against the trusted-dealer game's pure handler**, is the
seeded run of the substituted stage; the honest signer's state is untouched. -/
theorem implP_bImplH (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F)
    (Y : G) (oa : OracleComp (QH n F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : PSt n F G M),
      ((simulateQ (implP e (π := π) (K := K) g Hp cp resp Y)
        ((simulateQ (bImplH (π := π)) oa).run st)).run pst : Id _) =
        pure (runSeed (subP Hp oa) st, pst) := by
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
def extractD (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    Option (Obs (KGR A) (KD n G) F) :=
  if ValidObs (kgTgt (A := A)) (kgValid S A) l z then
    match posOf (kgTgt (A := A)) l z with
    | some s =>
      if s < Q then
        ((vs.take N).map fun v =>
          seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, u.take s ++ v, [])))
          |>.find? fun b => decide (Good (kgTgt (A := A)) (kgValid S A) l z b)
      else none
    | none => none
  else none

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- The reduction's reruns of KeyGen round 1 (`kgRunB` from the seeds `pre ++ v`, `v ∈ vs`),
against the trusted-dealer game's pure handler, are the seeded runs of the substituted `kgComp`;
the honest signers' state is untouched. -/
theorem implP_reruns (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F)
    (Y : G) (A : PPForger n d π F G M) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (pre : List F) (vs : List (List F)) (pst : PSt n F G M) :
    ((simulateQ (implP e (π := π) (K := K) g Hp cp resp Y)
      (vs.mapM fun v => seedObs <$> kgRunB S e A ω hb (c0, pre ++ v, []))).run pst : Id _) =
      pure (vs.map fun v => seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, pre ++ v, [])),
        pst) := by
  classical
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map]
    have e1 := implP_bImplH e (π := π) (K := K) g Hp cp resp Y (kgComp S e A ω hb)
      (c0, pre ++ v, []) pst
    unfold kgRunB
    rw [e1]
    simp only [pure_bind, map_pure, simulateQ_pure, StateT.run_pure]
    unfold kgRunB at ih
    rw [ih]
    rfl

omit [DecidableEq M] [Finite F] in
/-- The reduction's rewinding `extractB` for `l`, against the trusted-dealer game's pure handler
with hashes `Hp`, returns the deterministic `extractD`; the honest signers' state is untouched. -/
theorem implP_extractB (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (l : Fin n) (pst : PSt n F G M) :
    ((simulateQ (implP e (π := π) (K := K) g Hp cp resp Y)
      (extractB S e A ω hb c0 Q N u vs z l)).run pst : Id _) =
      pure (extractD S e Hp A ω hb c0 Q N u vs z l, pst) := by
  classical
  unfold extractB extractD
  split_ifs with hv
  · cases hp : posOf (kgTgt (A := A)) l z with
    | none => rfl
    | some s =>
      simp only
      split_ifs with hs
      · simp only [simulateQ_bind, StateT.run_bind]
        rw [implP_reruns S e g Hp cp resp Y A ω hb c0 (u.take s) (vs.take N) pst]
        rfl
      · rfl
  · rfl

/-- The rewinding for every participant. -/
def extractAllD (Hp : PD n G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) :
    List (Option (Obs (KGR A) (KD n G) F)) :=
  (List.finRange n).map fun l =>
    if l ∈ corrSet e then extractD S e Hp A ω hb c0 Q N u vs z l else none

omit [DecidableEq M] [Finite F] in
/-- The same for the rewinding of every participant: against the pure handler it returns
`extractAllD` and leaves the honest signers' state untouched. -/
theorem implP_extractAll (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (pst : PSt n F G M) :
    ((simulateQ (implP e (π := π) (K := K) g Hp cp resp Y)
      ((List.finRange n).mapM fun l =>
        if l ∈ corrSet e then extractB S e A ω hb c0 Q N u vs z l else pure none)).run pst : Id _) =
      pure (extractAllD S e Hp A ω hb c0 Q N u vs z, pst) := by
  classical
  unfold extractAllD
  generalize List.finRange n = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind]
    by_cases hl : l ∈ corrSet e
    · simp only [hl, ite_true]
      rw [implP_extractB S e g Hp cp resp Y A ω hb c0 Q N u vs z l pst]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]
    · simp only [hl, ite_false, simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]

/-- The signing phase against fixed hashes: KeyGen proof queries seeded, signing hashes `Hp`, the
honest signer `signP`. -/
def jointJ (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) :
    QueryImpl (QSp n π F G M) (StateT (SeedState (KD n G) F × PSt n F G M) Id)
  | .inl (.inl x) => fun p => pure ((seedStep x p.1).1, ((seedStep x p.1).2, p.2))
  | .inl (.inr q) => fun p => pure (Hp q, p)
  | .inr (.prep i) => fun p =>
    pure ((prepH e (π := π) K cp p.2 i).1, (p.1, (prepH e (π := π) K cp p.2 i).2))
  | .inr (.sign i m B) => fun p =>
    pure ((signP e g Hp cp resp Y i m B p.2).1, (p.1, (signP e g Hp cp resp Y i m B p.2).2))

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- **The reduction's signing phase against the pure handler** is a run of `jointJ`. -/
theorem implP_bImplM (g : G) (Hp : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F)
    (Y : G) (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : PSt n F G M),
      ((simulateQ (implP e (π := π) (K := K) g Hp cp resp Y)
        ((simulateQ bImplM oa).run st)).run pst : Id _) =
        (fun r => ((r.1, r.2.1), r.2.2))
          ((simulateQ (jointJ e (K := K) g Hp cp resp Y) oa).run (st, pst) : Id _) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pst; rfl
  | query_bind t k ih =>
    intro st pst
    rcases t with (x | p) | q
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact ih _ _ _
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact ih _ _ _
    · cases q with
      | prep i =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        exact ih _ _ _
      | sign i m B =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        exact ih _ _ _

omit [DecidableEq F] [Finite F] [SampleableType F] [DecidableEq M] in
/-- One step of the PedPoP signing handler `ppImpl`, with the signing hashes fixed to `Hp` and
the proof queries seeded, is the corresponding step of `jointJ` (the step case of
`seed_ppImpl`). -/
theorem seed_ppImpl_step (Hp : PD n G M → F) (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (st : SeedState (KD n G) F) (pst : PSt n F G M) :
    runSeed (subP Hp ((ppImpl S e s Y ns t).run pst)) st =
      (fun r => ((r.1, r.2.2), r.2.1))
        ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns s) Y t).run (st, pst) : Id _) := by
  classical
  rcases t with (x | p) | q
  · change runSeed (subP Hp (liftM (OracleSpec.query (spec := QH n F G M) (.inl x)) >>=
      fun v => pure (v, pst))) st = _
    rw [subP_query_inl, runSeed_query_bind]
    rfl
  · change runSeed (subP Hp (liftM (OracleSpec.query (spec := QH n F G M) (.inr p)) >>=
      fun v => pure (v, pst))) st = _
    rw [subP_query_inr]
    rfl
  · cases q with
    | prep i => rfl
    | sign i m B =>
      change runSeed (subP Hp (liftP (signH S e s Y ns i m B pst))) st = _
      rw [subP_liftP]
      change (outH Hp (signH S e s Y ns i m B pst), st) = _
      unfold outH
      rw [runH_signH]
      rfl

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- **The PedPoP signing phase, seeded and substituted**, is a run of `jointJ`. -/
theorem seed_ppImpl (Hp : PD n G M → F) (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : PSt n F G M),
      runSeed (subP Hp ((simulateQ (ppImpl S e s Y ns) oa).run pst)) st =
        (fun r => ((r.1, r.2.2), r.2.1))
          ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns s) Y) oa).run
            (st, pst) : Id _) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pst; rfl
  | query_bind t k ih =>
    intro st pst
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [subP_bind, runSeed_bind, seed_ppImpl_step, ih]
    rfl

end stages

end Frost.Plain.PedPoP
