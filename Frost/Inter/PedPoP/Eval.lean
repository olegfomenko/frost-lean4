import Frost.Inter.PedPoP.Red

/-!
  # FROST-Interactive with PedPoP: deterministic semantics

  With the signing hashes fixed to a function `Hp`, a PedPoP game run is a computation over the
  KeyGen proof oracle alone (`subP Hp`). This module evaluates the reduction's nested simulations
  against `Hp` and shows they are seeded runs of these computations.
-/

open OracleComp OracleSpec

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter
open Frost.Plain.PedPoP
    (runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB rB
    seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}

section subst

variable [DecidableEq F] [DecidableEq G] [DecidableEq M]

/-- Signing hashes answered by `Hp`, KeyGen proof queries kept. -/
def subQ (Hp : IDom n π F G M → F) : QueryImpl (QH n π F G M) (OracleComp (KD n G →ₒ F))
  | .inl x => liftM (OracleSpec.query (spec := KD n G →ₒ F) x)
  | .inr p => pure (Hp p)

/-- A run with the signing hashes fixed to `Hp`. -/
def subP (Hp : IDom n π F G M → F) (oa : OracleComp (QH n π F G M) α) : OracleComp
    (KD n G →ₒ F) α :=
  simulateQ (subQ Hp) oa

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- `subP Hp` of a result is that result. -/
@[simp] theorem subP_pure (Hp : IDom n π F G M → F) (a : α) :
    subP Hp (pure a : OracleComp (QH n π F G M) α) = pure a := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- `subP Hp` commutes with bind: substitute in the first computation, then in the
continuation. -/
theorem subP_bind {β : Type} (Hp : IDom n π F G M → F) (oa : OracleComp (QH n π F G M) α)
    (ob : α → OracleComp (QH n π F G M) β) :
    subP Hp (oa >>= ob) = subP Hp oa >>= fun a => subP Hp (ob a) := by
  simp [subP]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Under `subP Hp` a KeyGen proof query `.inl x` stays a query to the proof oracle. -/
theorem subP_query_inl (Hp : IDom n π F G M → F) (x : KD n G)
    (k : F → OracleComp (QH n π F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH n π F G M) (.inl x)) >>= k) =
      liftM (OracleSpec.query (spec := KD n G →ₒ F) x) >>= fun v => subP Hp (k v) := by
  simp [subP, subQ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Under `subP Hp` a signing hash query `.inr p` is answered by `Hp p`, with no query left. -/
theorem subP_query_inr (Hp : IDom n π F G M → F) (p : IDom n π F G M)
    (k : F → OracleComp (QH n π F G M) α) :
    subP Hp (liftM (OracleSpec.query (spec := QH n π F G M) (.inr p)) >>= k) =
        subP Hp (k (Hp p)) := by
  simp [subP, subQ]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **The eager run on the joint domain** is the eager run of the substituted computation. -/
theorem outH_subP (Hk : KD n G → F) (Hp : IDom n π F G M → F) (oa : OracleComp (QH n π F G M) α) :
    outH (Sum.elim Hk Hp) oa = outH Hk (subP Hp oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with x | p
    · rw [outH_query_bind, subP_query_inl, outH_query_bind]; exact ih _
    · rw [outH_query_bind, subP_query_inr]; exact ih _

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash computation lifted to the joint oracle and substituted is its eager value. -/
theorem subP_liftP (Hp : IDom n π F G M → F) (oa : OracleComp (IH n π F G M) α) :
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

omit [DecidableEq M] [Finite F] [SampleableType F] in
/-- **A KeyGen stage of the reduction, against the trusted-dealer game's pure handler**, is the
seeded run of the substituted stage; the honest signer's state is untouched. -/
theorem implP_bImplH (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F)
    (Y : G) (oa : OracleComp (QH n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : ISt n F G M),
      ((simulateQ (implPI S e (π := π) (K := K) hn Hp resp Y)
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
def extractD (Hp : IDom n π F G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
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

omit [DecidableEq M] [Finite F] [SampleableType F] in
/-- The reduction's reruns of KeyGen round 1 (`kgRunB` from the seeds `pre ++ v`, for `v` in `vs`),
against the trusted-dealer game's pure handler `implPI`, are the seeded runs of the substituted
`kgComp`; the honest signers' state `pst` is untouched. -/
theorem implP_reruns (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F)
    (Y : G) (A : PPForger n d π F G M) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (pre : List F) (vs : List (List F)) (pst : ISt n F G M) :
    ((simulateQ (implPI S e (π := π) (K := K) hn Hp resp Y)
      (vs.mapM fun v => seedObs <$> kgRunB S e A ω hb (c0, pre ++ v, []))).run pst : Id _) =
      pure (vs.map fun v => seedObs (runSeed (subP Hp (kgComp S e A ω hb)) (c0, pre ++ v, [])),
        pst) := by
  classical
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map]
    have e1 := implP_bImplH S e (K := K) hn Hp resp Y (kgComp S e A ω hb)
      (c0, pre ++ v, []) pst
    unfold kgRunB
    rw [e1]
    simp only [pure_bind, map_pure, simulateQ_pure, StateT.run_pure]
    unfold kgRunB at ih
    rw [ih]
    rfl

omit [DecidableEq M] [Finite F] in
/-- The rewinding `extractB` for `l`, against the pure handler `implPI`, returns the deterministic
`extractD` and leaves the honest signers' state untouched. -/
theorem implP_extractB (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (l : Fin n) (pst : ISt n F G M) :
    ((simulateQ (implPI S e (π := π) (K := K) hn Hp resp Y)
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
        rw [implP_reruns S e hn Hp resp Y A ω hb c0 (u.take s) (vs.take N) pst]
        rfl
      · rfl
  · rfl

/-- The rewinding for every participant. -/
def extractAllD (Hp : IDom n π F G M → F) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) :
    List (Option (Obs (KGR A) (KD n G) F)) :=
  (List.finRange n).map fun l =>
    if l ∈ corrSet e then extractD S e Hp A ω hb c0 Q N u vs z l else none

omit [DecidableEq M] [Finite F] in
/-- The rewinding for every corrupted participant, as in `bMain`, against the pure handler
`implPI`: it returns `extractAllD` and leaves the honest signers' state untouched. -/
theorem implP_extractAll (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (A : PPForger n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G) (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F)
    (vs : List (List F)) (z : Obs (KGR A) (KD n G) F) (pst : ISt n F G M) :
    ((simulateQ (implPI S e (π := π) (K := K) hn Hp resp Y)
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
      rw [implP_extractB S e hn Hp resp Y A ω hb c0 Q N u vs z l pst]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]
    · simp only [hl, ite_false, simulateQ_pure, StateT.run_pure, pure_bind]
      rw [ih]; simp [hl]

/-- The signing phase against fixed hashes: KeyGen proof queries seeded, signing hashes `Hp`, the
honest participants `implPI`. -/
noncomputable def jointJ (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) :
    QueryImpl (QSp n π F G M) (StateT (SeedState (KD n G) F × ISt n F G M) Id)
  | .inl (.inl x) => fun p => pure ((seedStep x p.1).1, ((seedStep x p.1).2, p.2))
  | .inl (.inr q) => fun p => pure (Hp q, p)
  | .inr (.prep1 i) => fun p =>
    pure ((prep1P S e (K := K) hn Hp i p.2).1, (p.1, (prep1P S e (K := K) hn Hp i p.2).2))
  | .inr (.prep2 i Ks) => fun p =>
    pure ((prep2P hn Hp i Ks p.2).1, (p.1, (prep2P hn Hp i Ks p.2).2))
  | .inr (.prep3 i LJ) => fun p =>
    pure ((prep3P S Hp i LJ p.2).1, (p.1, (prep3P S Hp i LJ p.2).2))
  | .inr (.sign1 i m B) => fun p =>
    pure ((sign1P e hn Hp i m B p.2).1, (p.1, (sign1P e hn Hp i m B p.2).2))
  | .inr (.sign2 i j ρs) => fun p =>
    pure ((sign2P S hn Hp resp Y i j ρs p.2).1, (p.1, (sign2P S hn Hp resp Y i j ρs p.2).2))

omit [DecidableEq M] [Finite F] [SampleableType F] in
/-- **The reduction's signing phase against the pure handler** is a run of `jointJ`. -/
theorem implP_bImplM (hn : Hon n F G) (Hp : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : ISt n F G M),
      ((simulateQ (implPI S e (π := π) (K := K) hn Hp resp Y)
        ((simulateQ bImplM oa).run st)).run pst : Id _) =
        (fun r => ((r.1, r.2.1), r.2.2))
          ((simulateQ (jointJ S e (K := K) hn Hp resp Y) oa).run (st, pst) : Id _) := by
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

omit [Finite F] [SampleableType F] [DecidableEq M] in
/-- One request of the PedPoP signing phase (`ppImpl` with shares `s` and key `Y`), with the
signing hashes fixed to `Hp` and the KeyGen proof queries seeded, is one step of `jointJ` with the
real tuple data `honR` and responses `respRI`, up to the order of the two states. It is the step
case of `seed_ppImpl`. -/
theorem seed_ppImpl_step (Hp : IDom n π F G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (st : SeedState (KD n G) F) (pst : ISt n F G M) :
    runSeed (subP Hp ((ppImpl S e s Y ns ks t).run pst)) st =
      (fun r => ((r.1, r.2.2), r.2.1))
        ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns s) Y t).run (st, pst) : Id _) := by
  classical
  rcases t with (x | p) | q
  · change runSeed (subP Hp (liftM (OracleSpec.query (spec := QH n π F G M) (.inl x)) >>=
      fun v => pure (v, pst))) st = _
    rw [subP_query_inl, runSeed_query_bind]
    rfl
  · change runSeed (subP Hp (liftM (OracleSpec.query (spec := QH n π F G M) (.inr p)) >>=
      fun v => pure (v, pst))) st = _
    rw [subP_query_inr]
    rfl
  · cases q with
    | prep1 i =>
      change runSeed (subP Hp (liftP ((gameI S e s Y ns ks (.inr (.prep1 i))).run pst))) st = _
      rw [subP_liftP]
      change ((runH Hp ((gameI S e s Y ns ks (.inr (.prep1 i))).run pst) []).1, st) = _
      rw [runH_gameStepI]
      rfl
    | prep2 i Ks =>
      change runSeed (subP Hp (liftP ((gameI S e s Y ns ks (.inr (.prep2 i Ks))).run pst))) st = _
      rw [subP_liftP]
      change ((runH Hp ((gameI S e s Y ns ks (.inr (.prep2 i Ks))).run pst) []).1, st) = _
      rw [runH_gameStepI]
      rfl
    | prep3 i LJ =>
      change runSeed (subP Hp (liftP ((gameI S e s Y ns ks (.inr (.prep3 i LJ))).run pst))) st = _
      rw [subP_liftP]
      change ((runH Hp ((gameI S e s Y ns ks (.inr (.prep3 i LJ))).run pst) []).1, st) = _
      rw [runH_gameStepI]
      rfl
    | sign1 i m B =>
      change runSeed (subP Hp (liftP ((gameI S e s Y ns ks (.inr (.sign1 i m B))).run pst))) st = _
      rw [subP_liftP]
      change ((runH Hp ((gameI S e s Y ns ks (.inr (.sign1 i m B))).run pst) []).1, st) = _
      rw [runH_gameStepI]
      rfl
    | sign2 i j ρs =>
      change runSeed (subP Hp (liftP ((gameI S e s Y ns ks (.inr (.sign2 i j ρs))).run pst))) st = _
      rw [subP_liftP]
      change ((runH Hp ((gameI S e s Y ns ks (.inr (.sign2 i j ρs))).run pst) []).1, st) = _
      rw [runH_gameStepI]
      rfl

omit [DecidableEq M] [Finite F] [SampleableType F] in
/-- **The PedPoP signing phase, seeded and substituted**, is a run of `jointJ`. -/
theorem seed_ppImpl (Hp : IDom n π F G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pst : ISt n F G M),
      runSeed (subP Hp ((simulateQ (ppImpl S e s Y ns ks) oa).run pst)) st =
        (fun r => ((r.1, r.2.2), r.2.1))
          ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns s) Y) oa).run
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

end Frost.Inter.PedPoP
