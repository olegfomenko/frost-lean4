import Frost.Fig5.PedPoP.Game

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: coins are a list

  `ppGame5_list`: the PedPoP game with coins has the distribution of the game with the batch
  secrets from a uniform list of length `len`, for a forger making at most `len` requests in its
  signing phase.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP (KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The signing phase's oracles inside the generic ones on `QD5`. -/
def embS : QueryImpl (QSp5 n π F G M) (OracleComp (Sh n π (QD5 n π F G M) F G M))
  | .inl x => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M) (.inl x))
  | .inr (.prep1 i) => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
      (.inr (.prep1 i)))
  | .inr (.prep2 i Ks) => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
      (.inr (.prep2 i Ks)))
  | .inr (.prep3 i LJ) => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
      (.inr (.prep3 i LJ)))
  | .inr (.sign1 i m B) => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
      (.inr (.sign1 i m B)))
  | .inr (.sign2 i j ρs) => liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
      (.inr (.sign2 i j ρs)))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Translating the signing phase's oracles by `embS` keeps the bound on the requests to the
honest participants. -/
theorem embS_bound {α : Type} (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ q, oa.IsQueryBoundP (fun t => t.isRight = true) q →
      (simulateQ embS oa).IsQueryBoundP (fun t => t.isRight = true) q := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro q hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with x | r
    · change (liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M) (.inl x)) >>= _ :
        OracleComp _ _).IsQueryBoundP _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun u => ih u _ (hq.2 u)⟩
    · cases r <;>
      · exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨hq.1, fun u => ih u _ (hq.2 u)⟩

variable [SampleableType F]

/-! ## Runs without coins -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A run without coin queries is the same under `embR` and `liftL`. -/
theorem nocoin_run {α : Type} (p : OracleComp (RS5 n π F G M) α)
    (hp : p.IsQueryBoundP (fun t => t.isLeft = true) 0) (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl (simulateQ (embR (Dh := QD5 n π F G M) Sum.inr) p)).run c =
      (simulateQ (QH5 n π F G M).randomOracle (simulateQ liftL p)).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hp
    rcases t with m | x
    · simp at hp
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hp
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have h1 :
          (simulateQ (QH5 n π F G M).romImpl (embR (Dh := QD5 n π F G M) Sum.inr (.inr x))).run c =
          ((QH5 n π F G M).randomOracle (.inr x)).run c := by
        simp [embR]
      have h2 : (simulateQ (QH5 n π F G M).randomOracle (liftL (.inr x))).run c =
          ((QH5 n π F G M).randomOracle (.inr x)).run c := by
        simp [liftL]
      rw [h1, h2]
      exact bind_congr fun w => ih w.1 (hp.2 w.1) w.2

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem nocoin_nextSecs (L : List (Secs π F)) :
    ∀ {β : Type} (k : Secs π F → OracleComp (RS5 n π F G M) β),
      (∀ v, (k v).IsQueryBoundP (fun t => t.isLeft = true) 0) →
      (nextSecs (n := n) (G := G) (M := M) false L >>= k).IsQueryBoundP
        (fun t => t.isLeft = true) 0 := by
  intro β k hk
  rcases L with _ | ⟨v, L⟩
  · simpa [nextSecs] using hk _
  · simpa [nextSecs] using hk v

omit [DecidableEq M] in
theorem honest5L_nocoin (sh : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) :
    ((honest5L S e false sh Y q).run s).IsQueryBoundP (fun t => t.isLeft = true) 0 := by
  classical
  cases q with
  | prep1 i =>
    change (prep1L S e false i s).IsQueryBoundP _ _
    unfold prep1L
    split_ifs
    · exact nocoin_nextSecs s.2 _ fun _ => nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | prep2 i Ks =>
    change ((fun z => (z.1, (z.2, s.2))) <$> prep2G S i Ks s.1).IsQueryBoundP _ _
    rw [map_eq_bind_pure_comp]
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    unfold prep2G
    split
    · split_ifs
      · exact nocoin_hq5_bind _ _ fun _ => nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | prep3 i LJ =>
    change ((fun z => (z.1, (z.2, s.2))) <$> prep3G S i LJ s.1).IsQueryBoundP _ _
    rw [map_eq_bind_pure_comp]
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    unfold prep3G
    split
    · split
      · exact isQueryBoundP_bind (m := 0) (nocoin_allM _ _ _ fun l => nocoin_hq5_bind _ _ fun _ =>
          nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _) fun _ _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | sign1 i m B =>
    change ((fun z => (z.1, (z.2, s.2))) <$> sign1G e i m B s.1).IsQueryBoundP _ _
    rw [map_eq_bind_pure_comp]
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    unfold sign1G
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_pure _ _ _
      · split_ifs
        · exact nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
  | sign2 i j ρs =>
    change ((fun z => (z.1, (z.2, s.2))) <$> sign2G S sh Y i j ρs s.1).IsQueryBoundP _ _
    rw [map_eq_bind_pure_comp]
    refine isQueryBoundP_bind (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
    unfold sign2G
    split
    · split_ifs
      · exact nocoin_hq5_bind _ _ fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | setOff Δ δ =>
    exact isQueryBoundP_pure (fun t : (RS5 n π F G M).Domain => t.isLeft = true) _ _

/-! ## Flattening -/

/-- **The PedPoP signing phase with coins as a flat handler.** A computation `oa` run against
`ppImpl5` and then the random oracle, from the honest state `st` and the cache `c`, is `oa`
translated by `embS` and run against `implC` with the embedding `Sum.inr`, from `(st, c)`. -/
theorem flatC (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ st c, (simulateQ (QH5 n π F G M).romImpl ((simulateQ (ppImpl5 S e sh Y) oa).run st)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implC S e (Dh := QD5 n π F G M) Sum.inr sh Y) (simulateQ embS oa)).run
            (st, c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st c; simp
  | query_bind t k ih =>
    intro st c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | r
    · have h1 : (simulateQ (QH5 n π F G M).romImpl ((ppImpl5 S e sh Y (.inl x)).run st)).run c =
          ((QH5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, st), w.2) := by
        rw [show (ppImpl5 S e sh Y (.inl x)).run st = (fun c => (c, st)) <$>
          (liftM (OracleSpec.query (spec := RQ5 n π F G M) (.inr x)) : OracleComp _ F) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map, OracleSpec.romImpl_apply_inr,
          map_eq_bind_pure_comp]
        rfl
      have h2 : (simulateQ (implC S e (Dh := QD5 n π F G M) Sum.inr sh Y)
          (embS (.inl x))).run (st, c) =
          ((QH5 n π F G M).randomOracle x).run c >>= fun w => pure (w.1, (st, w.2)) := by
        rw [show embS (.inl x) = (liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
          (.inl x)) : OracleComp _ F) from rfl, simulateQ_spec_query]
        rfl
      rw [h1, h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _
    · cases r <;>
      · simp only [embS, simulateQ_spec_query, implC, ppImpl5, runE, StateT.run, bind_assoc,
          pure_bind]
        exact bind_congr fun w => ih _ _ _

theorem flatL (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ st L c, (simulateQ (QH5 n π F G M).randomOracle
        ((simulateQ (ppImpl5L S e sh Y) oa).run (st, L))).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implL S e (Dh := QD5 n π F G M) Sum.inr false sh Y) (simulateQ embS oa)).run
          ((st, L), c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L c; simp
  | query_bind t k ih =>
    intro st L c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | r
    · have h1 :
        (simulateQ (QH5 n π F G M).randomOracle ((ppImpl5L S e sh Y (.inl x)).run (st, L))).run c =
          ((QH5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, (st, L)), w.2) := by
        rw [show (ppImpl5L S e sh Y (.inl x)).run (st, L) = (fun c => (c, (st, L))) <$>
          (liftM (OracleSpec.query (spec := QH5 n π F G M) x) : OracleComp _ F) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map, map_eq_bind_pure_comp]
        rfl
      have h2 : (simulateQ (implL S e (Dh := QD5 n π F G M) Sum.inr false sh Y)
          (embS (.inl x))).run ((st, L), c) =
          ((QH5 n π F G M).randomOracle x).run c >>= fun w => pure (w.1, ((st, L), w.2)) := by
        rw [show embS (.inl x) = (liftM (OracleSpec.query (spec := Sh n π (QD5 n π F G M) F G M)
          (.inl x)) : OracleComp _ F) from rfl, simulateQ_spec_query]
        rfl
      rw [h1, h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _ _
    · cases r with
      | prep1 i =>
        simp only [embS, simulateQ_spec_query, implL, ppImpl5L, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L_nocoin S e sh Y (.prep1 i) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | prep2 i Ks =>
        simp only [embS, simulateQ_spec_query, implL, ppImpl5L, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L_nocoin S e sh Y (.prep2 i Ks) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | prep3 i LJ =>
        simp only [embS, simulateQ_spec_query, implL, ppImpl5L, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L_nocoin S e sh Y (.prep3 i LJ) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | sign1 i m B =>
        simp only [embS, simulateQ_spec_query, implL, ppImpl5L, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L_nocoin S e sh Y (.sign1 i m B) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | sign2 i j ρs =>
        simp only [embS, simulateQ_spec_query, implL, ppImpl5L, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L_nocoin S e sh Y (.sign2 i j ρs) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _

/-! ## The game -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A KeyGen-phase computation lifted to the runtime with coins (`liftK`) runs under `romImpl` as
it runs under the random oracle: it asks no coin. -/
theorem romImpl_liftK {α : Type} (oa : OracleComp (QH5 n π F G M) α)
    (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl (liftK oa)).run c =
      (simulateQ (QH5 n π F G M).randomOracle oa).run c := by
  unfold liftK
  rw [QueryImpl.simulateQ_add_liftComp_right]

/-- **The signing phase: coins are a list.** -/
theorem sign_eq [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (QSp5 n π F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl ((simulateQ (ppImpl5 S e sh Y) oa).run St5.init)).run c =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L =>
        (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (simulateQ (QH5 n π F G M).randomOracle
          ((simulateQ (ppImpl5L S e sh Y) oa).run (St5.init, L))).run c) := by
  have := Fintype.ofFinite F
  rw [flatC]
  have h := coins_eq_list S e (Dh := QD5 n π F G M) Sum.inr hπ sh Y (simulateQ embS oa) len q hql
    (embS_bound oa q hq) c
  have h2 := h.bind_left (fun z => (pure ((z.1, z.2.1), z.2.2)) : _ → ProbComp _)
  rw [map_eq_bind_pure_comp]
  refine h2.trans ?_
  simp only [flatL, bind_assoc, map_eq_bind_pure_comp,
    Function.comp_def, pure_bind]
  exact EvalDistEq.rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Two independent draws commute: `P` then `X` is distributed as `X` then `P`. Used to move the
uniform list of batch secrets in front of the KeyGen phase. -/
theorem swap_in {α β γ : Type} (P : ProbComp α) (X : ProbComp β) (K : α → β → ProbComp γ) :
    (P >>= fun a => X >>= fun b => K a b) =ᵈ (X >>= fun b => P >>= fun a => K a b) :=
  EvalDistEq.bind_bind_swap _ _ _

theorem ppBody_eq [Finite F] (hπ : 0 < π) (A : PPForger5 n d π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS)
    (ω : A.Tape) (a : Fin n → Fin (d + 1) → F) (hbs : Fin n → Round1Msg (d + 1) F G)
    (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl (ppBody5 S e A ω a hbs)).run c =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L =>
        (simulateQ (QH5 n π F G M).randomOracle (ppBody5L S e A ω a L hbs)).run c) := by
  have := Fintype.ofFinite F
  unfold ppBody5 ppBody5L
  simp only [simulateQ_bind, StateT.run_bind, romImpl_liftK]
  refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
  refine EvalDistEq.bind_right _ fun w => ?_
  by_cases h1 : w.1.2.2 = true
  · simp only [h1, ite_true, simulateQ_bind, StateT.run_bind, romImpl_liftK]
    refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
    refine EvalDistEq.bind_right _ fun w2 => ?_
    by_cases h2 : FeldOk S e w.1.2.1 w2.1.2
    · simp only [h2, ite_true, simulateQ_bind, StateT.run_bind, romImpl_liftK]
      refine ((sign_eq S e hπ _ _ (A.main w2.1.1) len qS hql (hS _) w2.2).bind_left _).trans ?_
      simp only [bind_assoc, bind_map_left]
      exact EvalDistEq.rfl
    · simp only [h2, ite_false, simulateQ_pure, StateT.run_pure]
      exact (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).symm
  · simp only [h1, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure]
    exact (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).symm

/-- **The PedPoP game with coins is the game with the batch secrets from a uniform list.** -/
theorem ppGame5_list [Finite F] (hπ : 0 < π) (A : PPForger5 n d π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS) :
    ppGame5 S e A =ᵈ (do
      let ω ← A.gen
      let a ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      let k ← ($ᵗ (Fin n → F) : ProbComp _)
      let L ← Frost.ROM.unifList (Secs π F) len
      (simulateQ (QH5 n π F G M).randomOracle (ppOA5L S e A ω a k L)).run' ∅) := by
  have := Fintype.ofFinite F
  unfold ppGame5
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun a =>
    EvalDistEq.bind_right _ fun k => ?_
  unfold ppOA5 ppOA5L
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, romImpl_liftK, map_bind]
  refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
  refine EvalDistEq.bind_right _ fun w => ?_
  have h := (ppBody_eq S e hπ A len qS hql hS ω a
    (hbOf S e a k fun i => w.1.getD i 0) w.2).bind_left (fun z => (pure z.1 : ProbComp Bool))
  simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def] at h ⊢
  exact h

end Frost.Fig5.PedPoP
