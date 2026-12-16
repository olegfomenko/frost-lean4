import Frost.Fig5.PedPoP.ListGame

/-!
  # FROST-Interactive, exact Fig. 5: the dealer game with the batch secrets from a list

  `realGame5L A len`: the trusted-dealer game `realGame5` with the batch secrets from a uniform
  list of length `len`, coin-free (`oa5L`). `realGame5_L`: for a forger making at most `len`
  requests, the two games have the same success probability.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The game's runtime without coins. -/
def liftL5 : QueryImpl (RS5 n π F G M) (OracleComp (H5 n π F G M))
  | .inl m => pure (0 : Fin (m + 1))
  | .inr x => liftM (OracleSpec.query (spec := H5 n π F G M) x)

variable [SampleableType F]

/-- The dealer game's oracles with the batch secrets from the list. -/
noncomputable def game5L (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × List (Secs π F)) (OracleComp (H5 n π F G M)))
  | .inl x => fun st => (fun c => (c, st)) <$> liftM (OracleSpec.query (spec := H5 n π F G M) x)
  | .inr q => fun st => simulateQ liftL5 ((honest5L S e false sh Y q).run st)

/-- **A dealer-game run with the list `L`.** -/
noncomputable def oa5L (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (L : List (Secs π F)) : OracleComp (H5 n π F G M) (Res5 n π F G M) := do
  let z ← (simulateQ (game5L S e sh Y) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run (St5.init, L)
  let c ← liftM
      (OracleSpec.query (spec := H5 n π F G M) (qTwo z.1.2.1 (Y + z.2.1.off.1 • S.g) z.1.1))
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, c, Y + z.2.1.off.1 • S.g⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- With the identity embedding, `embR` changes nothing: a program of the game's runtime
translated by `embR id` is itself. -/
theorem simulateQ_embR_id {α : Type} (p : OracleComp (RS5 n π F G M) α) :
    simulateQ (embR (Dh := D5 n π F G M) id) p = p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    rcases t with m | x <;> rfl

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A program that asks no coin runs under the game's runtime `romImpl` as its coin-free
translation `liftL5` runs under the random oracle, from any cache. The dealer-game analogue of
`Frost.Fig5.PedPoP.nocoin_run`. -/
theorem nocoin_run5 {α : Type} (p : OracleComp (RS5 n π F G M) α)
    (hp : p.IsQueryBoundP (fun t => t.isLeft = true) 0) (c : (H5 n π F G M).QueryCache) :
    (simulateQ (H5 n π F G M).romImpl p).run c =
      (simulateQ (H5 n π F G M).randomOracle (simulateQ liftL5 p)).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hp
    rcases t with m | x
    · simp at hp
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hp
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have h2 : (simulateQ (H5 n π F G M).randomOracle (liftL5 (.inr x))).run c =
          ((H5 n π F G M).randomOracle x).run c := by
        simp [liftL5]
      rw [OracleSpec.romImpl_apply_inr, h2]
      exact bind_congr fun w => ih w.1 (hp.2 w.1) w.2

/-- **The dealer game with coins as a flat handler.** A computation `oa` run against `game5` and
then the random oracle, from the honest state `st` and the cache `c`, is `oa` run against `implC`
with the identity embedding from `(st, c)`. -/
theorem flatC5 (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ st c, (simulateQ (H5 n π F G M).romImpl ((simulateQ (game5 S e sh Y) oa).run st)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implC S e (Dh := D5 n π F G M) id sh Y) oa).run (st, c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st c; simp
  | query_bind t k ih =>
    intro st c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | q
    · rw [game5_inl S e sh Y x]
      have h1 : (simulateQ (H5 n π F G M).romImpl ((fun c => (c, st)) <$> hq5 x)).run c =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, st), w.2) := by
        rw [simulateQ_map, hq5, simulateQ_spec_query, StateT.run_map, OracleSpec.romImpl_apply_inr,
          map_eq_bind_pure_comp]
        rfl
      have h2 : (implC S e (Dh := D5 n π F G M) id sh Y (.inl x)).run (st, c) =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure (w.1, (st, w.2)) := rfl
      rw [h1, h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _
    · have h2 : (implC S e (Dh := D5 n π F G M) id sh Y (.inr q)).run (st, c) =
          (simulateQ (H5 n π F G M).romImpl ((honest5 S e sh Y q).run st)).run c >>= fun z =>
            pure (z.1.1, (z.1.2, z.2)) := by
        change runE id (honest5 S e sh Y q).run (st, c) = _
        unfold runE
        rw [simulateQ_embR_id]
      rw [h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _

theorem flatL5 (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ st L c, (simulateQ (H5 n π F G M).randomOracle
        ((simulateQ (game5L S e sh Y) oa).run (st, L))).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implL S e (Dh := D5 n π F G M) id false sh Y) oa).run ((st, L), c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L c; simp
  | query_bind t k ih =>
    intro st L c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | q
    · have h1 :
        (simulateQ (H5 n π F G M).randomOracle ((game5L S e sh Y (.inl x)).run (st, L))).run c =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, (st, L)), w.2) := by
        rw [show (game5L S e sh Y (.inl x)).run (st, L) = (fun c => (c, (st, L))) <$>
          (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map, map_eq_bind_pure_comp]
        rfl
      have h2 : (implL S e (Dh := D5 n π F G M) id false sh Y (.inl x)).run ((st, L), c) =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure (w.1, ((st, L), w.2)) := rfl
      rw [h1, h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _ _
    · have h1 :
        (simulateQ (H5 n π F G M).randomOracle ((game5L S e sh Y (.inr q)).run (st, L))).run c =
          (simulateQ (H5 n π F G M).randomOracle (simulateQ liftL5
            ((honest5L S e false sh Y q).run (st, L)))).run c := rfl
      have h2 : (implL S e (Dh := D5 n π F G M) id false sh Y (.inr q)).run ((st, L), c) =
          (simulateQ (H5 n π F G M).romImpl ((honest5L S e false sh Y q).run (st, L))).run c >>=
            fun z => pure (z.1.1, (z.1.2, z.2)) := by
        change runE id (honest5L S e false sh Y q).run ((st, L), c) = _
        unfold runE
        rw [simulateQ_embR_id]
      rw [h1, h2, nocoin_run5 _ (Frost.Fig5.PedPoP.honest5L_nocoin S e sh Y q (st, L))]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _ _

variable [Fintype F] [Fintype G] [Fintype M]

/-- **The dealer game with the batch secrets from a uniform list of length `len`.** -/
noncomputable def realGame5L (A : Forger5 n π F G M) (len : ℕ) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ω ← A.gen
  let L ← Frost.ROM.unifList (Secs π F) len
  let r ← (simulateQ (H5 n π F G M).randomOracle
    (oa5L S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L)).run' ∅
  pure (decide (Win5 S r r.c))

omit [Fintype G] [Fintype M] [Fintype F] in
theorem sign_eq5 [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c : (H5 n π F G M).QueryCache) :
    (simulateQ (H5 n π F G M).romImpl ((simulateQ (game5 S e sh Y) oa).run St5.init)).run c =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L =>
        (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (simulateQ (H5 n π F G M).randomOracle
          ((simulateQ (game5L S e sh Y) oa).run (St5.init, L))).run c) := by
  have := Fintype.ofFinite F
  rw [flatC5]
  have h := coins_eq_list S e (Dh := D5 n π F G M) id hπ sh Y oa len q hql hq c
  have h2 := h.bind_left (fun z => (pure ((z.1, z.2.1), z.2.2)) : _ → ProbComp _)
  rw [map_eq_bind_pure_comp]
  refine h2.trans ?_
  simp only [flatL5, bind_assoc, map_eq_bind_pure_comp,
    Function.comp_def, pure_bind]
  exact EvalDistEq.rfl

omit [Fintype F] [Fintype G] [Fintype M] in
/-- **The dealer game with coins is the game with the batch secrets from a uniform list.** -/
theorem realGame5_L [Finite M] [Finite G] [Finite F] (hπ : 0 < π) (A : Forger5 n π F G M) {qO : ℕ}
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (len : ℕ) (hql : qO ≤ len) :
    Pr{let b ← realGame5 S e A}[b = true] = Pr{let b ← realGame5L S e A len}[b = true] := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  refine EvalDistEq.prEvent_eq ?_ _
  unfold realGame5 realGame5L
  refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ω => ?_
  unfold oa5 oa5L
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, bind_assoc]
  refine ((sign_eq5 S e hπ _ _ _ len qO hql (hO _ _ _ _) ∅).bind_left _).trans ?_
  simp only [bind_assoc, bind_map_left]
  refine EvalDistEq.bind_right _ fun L => EvalDistEq.bind_right _ fun z => ?_
  simp only [hq5, simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
  exact EvalDistEq.rfl

end Frost.Fig5
