import Frost.Fewer.ROM.Game

/-!
  # The wrapper reduction for several honest participants (KG20 Theorem 1 model)

  `Frost.Fewer.ROM.realGamePT S H h A τ` is the game of `Frost.Fewer.ROM.Game` against a forger
  `A` with honest set `H ∋ h`, where the honest participants other than `h` (the *anchors*,
  `ancL H h`) take their KeyGen and preprocessing coins from the tape `τ`. This module turns `A`
  into a Phase 3 forger (`Frost.ROM.Interactive.Forger`) against `h` alone.

  **The wrapper** `wrapP S H h A τ` keeps `A`'s state and its own (`WSt`): the anchors' states,
  the rest of the tape, the views `A` delivered to the anchors, the anchors' part of the last
  request (`Pend`), and a step counter. Its stages:
  * KeyGen round 1: the anchors' round 1 with the tape's coins, then `A.kg1` on the honest
    broadcasts (`h`'s from the game); it forwards `A`'s broadcasts to `h`.
  * KeyGen round 2: the anchors' verification of the delivered broadcasts, then `A.kg2`.
  * A main step: first the anchors' part of the last request (`ancNext`: KeyGen round 2,
    preprocessing verification, or a signing round), which gives `A` its view of the whole
    round; then `A.next`, whose request is translated for `h` by `reqTr` (a signing round that
    skips `h` becomes the no-op `sign2 n`, `n` at least `h`'s number of sessions).
  * Preprocessing rounds 1 and 2: the anchors' rounds (round 1 with the head batch of the tape),
    then `A`'s stage.
  The anchors run Phase 3's `realProg` (`kgProgC`/`prepProgC` for the coin-taking rounds), as
  forger stages through `tr`, which forwards hash queries.

  **Coupling.** Both runs make the same random-oracle queries in the same order: `h`'s program,
  then the anchors' (`honL H h` order), then `A`'s stage. A round's anchor work runs in the
  wrapper's next stage, right after the game ran `h`'s program; the anchors' programs never
  sample, so running them in the random-oracle model or translated against the lazy random
  oracle is the same (`WrapAux.romImpl_tr`). By induction on the main loop
  (`WrapAux.loop_eq`), the two runs are equal in distribution; where the multi game has already
  run the anchors' part of a request that ends the run, the extra work is discarded
  (`EvalDistEq.bind_const`).

  Checked claims:
  * `realGamePT_eq_wrap`: if `τ` has KeyGen coins and at least `A.q` batches,
    `realGamePT S H h A τ =ᵈ realGame S h (wrapP S H h A τ)`; `realGamePT_prob_eq_wrap` is the
    same for the winning probabilities. No hypothesis on `h` and `H` is needed.
  * `wrapP_q`: the wrapper takes `A.q` main steps.
  * `wrapP_bounded`: if every stage of `A` makes at most `qA` hash queries, every stage of the
    wrapper makes at most `qA + 2 (d + 1)²`.
-/

open OracleComp OracleSpec

namespace Frost.Fewer.ROM

open Frost.DKG Frost.ROM.Interactive

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}

/-! ## The wrapper -/

section Defs

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

/-- Run an honest program as part of a forger stage: hash queries are forwarded; uniform queries
(which the programs the wrapper runs never make) are answered with `0`. -/
def trImpl : QueryImpl (RSpec d π F G Ctx M) (OracleComp (HSpec d π F G Ctx M))
  | .inl n => pure (0 : Fin (n + 1))
  | .inr x => liftM ((HSpec d π F G Ctx M).query x)

/-- An honest program as a random-oracle computation (`trImpl`). -/
def tr {α : Type} (oa : OracleComp (RSpec d π F G Ctx M) α) :
    OracleComp (HSpec d π F G Ctx M) α :=
  simulateQ trImpl oa

/-- The anchors: the honest participants other than `h`, in index order (`honL H h` without its
head). -/
def ancL (H : Finset (Fin (d + 1))) (h : Fin (d + 1)) : List (Fin (d + 1)) :=
  (List.finRange (d + 1)).filter fun i => decide (i ∈ H ∧ i ≠ h)

/-- The anchors' part of the last request, still to run at the next main step. -/
inductive Pend (d π : ℕ) (F G M : Type)
  /-- KeyGen round 2 with the shares delivered to each anchor. -/
  | kg3 (sh : Fin (d + 1) → Fin (d + 1) → F)
  /-- Preprocessing verification with the `(L, J)`s delivered to each anchor. -/
  | prep3 (LJ : Fin (d + 1) → Fin (d + 1) → LJT π F G)
  /-- Signing round 1. -/
  | sign1 (m : Fin (d + 1) → Option M)
  /-- Signing round 2. -/
  | sign2 (s : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F)))

/-- The wrapper's own state (besides the forger's). -/
structure WSt (d π : ℕ) (F G M : Type) where
  /-- The anchors' states (other entries are unused). -/
  hs : Fin (d + 1) → HState d π F G M
  /-- The remaining coins. -/
  tape : TapeP d π F
  /-- The KeyGen broadcasts delivered to each anchor. -/
  bc : Fin (d + 1) → Fin (d + 1) → Round1Msg (d + 1) F G
  /-- The preprocessing round-1 values delivered to each anchor. -/
  Ks : Fin (d + 1) → Fin (d + 1) → F
  /-- The anchors' part of the last request. -/
  pend : Pend d π F G M
  /-- The number of main steps so far (bounds `h`'s number of signing sessions). -/
  cnt : ℕ

/-- The KeyGen coins of the tape (zeros if there are none). -/
def kgCoins (τ : TapeP d π F) : Fin (d + 1) → KGC d F :=
  τ.kg.getD fun _ => (fun _ => 0, 0)

/-- The coins of the next batch (zeros if there are none). -/
def batchHead (τ : TapeP d π F) : Fin (d + 1) → BC π F :=
  τ.batches.headD fun _ => (fun _ => (0, 0, 0, 0), fun _ => (0, 0))

/-- `h`'s preprocessing verdict in the response it gave. -/
def okOf : Resp F → Bool
  | .prepDone ok => ok
  | _ => false

/-- `h`'s signing answer in the response it gave. -/
def optOf : Resp F → Option F
  | .rho ρ => ρ
  | .resp z => z
  | _ => none

/-- The request sent to `h` for the forger's request: `h`'s part of it, and for a signing round
skipping `h` the no-op `sign2 n` (`n` at least `h`'s number of sessions). -/
def reqTr (h : Fin (d + 1)) (n : ℕ) : ReqP d F G M → Req d F G M
  | .prep => .prep
  | .sign1 ms =>
    match ms h with
    | some m => .sign1 m
    | none => .sign2 n fun _ => 0
  | .sign2 ss =>
    match ss h with
    | some p => .sign2 p.1 p.2
    | none => .sign2 n fun _ => 0
  | .forge m R z => .forge m R z

/-- The anchors' part of a signing request (the preprocessing verification is set later). -/
def pendOf : ReqP d F G M → Pend d π F G M
  | .sign1 ms => .sign1 ms
  | .sign2 ss => .sign2 ss
  | _ => .sign1 fun _ => none

variable (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))

/-- Signing round 1 of participant `i` (skipped if `ms i = none`), as in `progWith`. -/
noncomputable def sign1P (ms : Fin (d + 1) → Option M) (i : Fin (d + 1)) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M) :=
  match ms i with
  | none => pure (none, s)
  | some mi => realProg S i (.sign1 mi) s

/-- Signing round 2 of participant `i` (skipped if `ss i = none`), as in `progWith`. -/
noncomputable def sign2P (ss : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F))) (i : Fin (d + 1))
    (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M) :=
  match ss i with
  | none => pure (none, s)
  | some p => realProg S i (.sign2 p.1 p.2) s

/-- **The anchors' part of the last request**, and the forger's view of the whole round: the
anchors' outputs, with `h`'s answer `r` at `h`. -/
noncomputable def ancNext (w : WSt d π F G M) (r : Resp F) :
    OracleComp (HSpec d π F G Ctx M) (RespP d F × (Fin (d + 1) → HState d π F G M)) :=
  match w.pend with
  | .kg3 sh => (fun z => (.start (Function.update z.1 h true), z.2)) <$>
      tr (runAll false (fun i s => realProg S i (.kg3 (sh i)) s) (ancL H h) w.hs)
  | .prep3 LJ => (fun z => (.prepDone (Function.update z.1 h (okOf r)), z.2)) <$>
      tr (runAll false (fun i s => realProg S i (.prep3 (LJ i)) s) (ancL H h) w.hs)
  | .sign1 ms => (fun z => (.rho (Function.update z.1 h (optOf r)), z.2)) <$>
      tr (runAll none (sign1P S ms) (ancL H h) w.hs)
  | .sign2 ss => (fun z => (.resp (Function.update z.1 h (optOf r)), z.2)) <$>
      tr (runAll none (sign2P S ss) (ancL H h) w.hs)

/-- **The wrapper**: a Phase 3 forger against `h` that plays the anchors itself with the coins
of `τ`, and runs `A` on the honest set `H`. -/
noncomputable def wrapP (A : ForgerP d π F G Ctx M) (τ : TapeP d π F) :
    Forger d π F G Ctx M where
  St := A.St × WSt d π F G M
  kg1 hb := do
    let z ← tr (runAll dummyMsg (fun i s => kgProgC S i (kgCoins τ i) s) (ancL H h)
      fun _ => HState.init)
    let p ← A.kg1 (Function.update z.1 h hb)
    pure ((p.1, ⟨z.2, { τ with kg := none }, p.2, fun _ _ => 0, .sign1 fun _ => none, 0⟩), p.2 h)
  kg2 st shh := do
    let z ← tr (runAll none (fun i s => realProg S i (.kg2 (st.2.bc i)) s) (ancL H h) st.2.hs)
    let p ← A.kg2 st.1 (Function.update z.1 h (some shh))
    pure ((p.1, { st.2 with hs := z.2, pend := .kg3 p.2 }), p.2 h)
  next st r := do
    let z ← ancNext S H h st.2 r
    let p ← A.next st.1 z.1
    pure ((p.1, { st.2 with hs := z.2, pend := pendOf p.2, cnt := st.2.cnt + 1 }),
      reqTr h st.2.cnt p.2)
  prep1 st Kh := do
    let z ← tr (runAll 0 (fun i s => prepProgC S (batchHead st.2.tape i) s) (ancL H h) st.2.hs)
    let p ← A.prep1 st.1 (Function.update z.1 h Kh)
    pure ((p.1, { st.2 with
      hs := z.2
      tape := { st.2.tape with batches := st.2.tape.batches.tail }
      Ks := p.2 }), p.2 h)
  prep2 st LJh := do
    let z ← tr (runAll dummyLJ (fun i s => realProg S i (.prep2 (st.2.Ks i)) s) (ancL H h) st.2.hs)
    let p ← A.prep2 st.1 (Function.update z.1 h LJh)
    pure ((p.1, { st.2 with hs := z.2, pend := .prep3 p.2 }), p.2 h)
  q := A.q

end Defs

/-! ## Generic facts -/

namespace WrapAux

section Facts

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

/-- The lazy random oracle on `HSpec`. -/
local notation "RO" => OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)

/-- The random-oracle model on `RSpec`. -/
local notation "ROM" => OracleSpec.romImpl (HSpec d π F G Ctx M)

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **A program that never samples** runs alike in the random-oracle model and, translated, against
the lazy random oracle. -/
theorem romImpl_tr {α : Type} (oa : OracleComp (RSpec d π F G Ctx M) α) :
    oa.IsQueryBoundP (fun t => t.isLeft) 0 → ∀ c,
      (simulateQ ROM oa).run c = (simulateQ RO (tr oa)).run c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ c; simp [tr]
  | query_bind t k ih =>
    intro hb c
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases t with n | x
    · simp at hb
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hb
      simp only [tr, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      simp only [trImpl, simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
      exact bind_congr fun p => ih p.1 (hb.2 p.1) p.2


omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
/-- `runAll` depends only on the programs of the participants it runs. -/
theorem runAll_congrL {β : Type} (dflt : β)
    (p p' : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) :
    ∀ L : List (Fin (d + 1)), (∀ i ∈ L, p i = p' i) → ∀ hs,
      runAll dflt p L hs = runAll dflt p' L hs
  | [], _, hs => rfl
  | i :: L, hp, hs => by
    simp only [runAll, hp i List.mem_cons_self]
    congr 1; funext z
    rw [runAll_congrL dflt p p' L (fun j hj => hp j (List.mem_cons_of_mem _ hj))]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
/-- `runAll` leaves the state of a participant it does not run untouched. -/
theorem runAll_update {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) (j : Fin (d + 1))
    (x : HState d π F G M) :
    ∀ L : List (Fin (d + 1)), j ∉ L → ∀ hs,
      runAll dflt p L (Function.update hs j x) =
        (fun z => (z.1, Function.update z.2 j x)) <$> runAll dflt p L hs
  | [], _, hs => by simp [runAll]
  | i :: L, hj, hs => by
    have hij : i ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    have hjL : j ∉ L := fun e => hj (List.mem_cons_of_mem _ e)
    simp only [runAll, Function.update_of_ne hij, map_bind]
    congr 1; funext z
    rw [Function.update_comm hij.symm, runAll_update dflt p j x L hjL]
    simp

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
/-- `runAll` of programs that never sample never samples. -/
theorem noUnif_runAll {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) :
    ∀ L : List (Fin (d + 1)), (∀ i ∈ L, ∀ s, (p i s).IsQueryBoundP (fun t => t.isLeft) 0) →
      ∀ hs, (runAll dflt p L hs).IsQueryBoundP (fun t => t.isLeft) 0
  | [], _, hs => by simp [runAll]
  | i :: L, hp, hs => by
    simp only [runAll]
    exact isQueryBoundP_bind_zero _ _ (hp i List.mem_cons_self _) fun z =>
      isQueryBoundP_bind_zero _ _
        (noUnif_runAll dflt p L (fun j hj => hp j (List.mem_cons_of_mem _ hj)) _)
        fun _ => isQueryBoundP_pure _ _ _

omit [Field F] [AddCommGroup G] [Module F G] in
/-- **Splitting a round**: `h`'s program, then the anchors' programs, translated, against the
lazy random oracle. -/
theorem runAll_cons_run {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) (h : Fin (d + 1))
    (L : List (Fin (d + 1))) (hL : h ∉ L)
    (hp : ∀ i ∈ L, ∀ s, (p i s).IsQueryBoundP (fun t => t.isLeft) 0)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (c) :
    (simulateQ ROM (runAll dflt p (h :: L) (Function.update hs h hh))).run c = (do
      let zh ← (simulateQ ROM (p h hh)).run c
      let za ← (simulateQ RO (tr (runAll dflt p L hs))).run zh.2
      pure ((Function.update za.1.1 h zh.1.1, Function.update za.1.2 h zh.1.2), za.2)) := by
  simp only [runAll, Function.update_self, Function.update_idem, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun zh => ?_
  rw [runAll_update dflt p h zh.1.2 L hL, simulateQ_map, StateT.run_map,
    romImpl_tr _ (noUnif_runAll dflt p L hp hs)]
  simp

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The forger's own queries in the multi game touch only the cache. -/
theorem run_roImplP {σ α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (c : (HSpec d π F G Ctx M).QueryCache) (s : σ) :
    (simulateQ (roImplP (σ := σ)) oa).run (c, s) =
      (fun z => (z.1, (z.2, s))) <$> (simulateQ RO oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind x k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [show (roImplP (σ := σ) x).run (c, s) = (do
      let z ← (RO x).run c
      pure (z.1, (z.2, s))) from rfl]
    simp only [bind_assoc, pure_bind, ih]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem simulateQ_gameImplP_liftHP {σ α : Type}
    (prog : (x : GQueryP d π F G M) → σ → OracleComp (RSpec d π F G Ctx M) (GQueryP.Range x × σ))
    (oa : OracleComp (HSpec d π F G Ctx M) α) :
    simulateQ (gameImplP prog) (liftHP oa) = simulateQ roImplP oa :=
  QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun _ => rfl) oa

omit [Field F] [AddCommGroup G] [Module F G] in
theorem simulateQ_gameImpl_liftH {α : Type}
    (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (oa : OracleComp (HSpec d π F G Ctx M) α) :
    simulateQ (gameImpl prog) (liftH oa) = simulateQ (roImplP (σ := HState d π F G M)) oa :=
  QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun _ => rfl) oa

omit [Field F] [AddCommGroup G] [Module F G] in
theorem simulateQ_gameImplP_gqP {σ : Type}
    (prog : (x : GQueryP d π F G M) → σ → OracleComp (RSpec d π F G Ctx M) (GQueryP.Range x × σ))
    (x : GQueryP d π F G M) :
    simulateQ (gameImplP prog) (gqP (Ctx := Ctx) x) = runProgP (prog x) := by
  simp [gqP, gameImplP]

omit [Field F] [AddCommGroup G] [Module F G] in
theorem simulateQ_gameImpl_gq
    (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (x : GQuery d π F G M) :
    simulateQ (gameImpl prog) (gq (Ctx := Ctx) x) = runProg (prog x) := by
  simp [gq, gameImpl]; rfl

theorem run'_simulateQ_bind {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    (I : QueryImpl spec (StateT σ ProbComp)) (mx : OracleComp spec α)
    (f : α → OracleComp spec β) (s : σ) :
    (simulateQ I (mx >>= f)).run' s =
      (simulateQ I mx).run s >>= fun p => (simulateQ I (f p.1)).run' p.2 := by
  simp [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]


/-! ### The anchors' programs never sample, and make at most `2 (d + 1)` hash queries -/

section Progs

variable (S : Setup (d + 1) F G Ctx)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem ro_left (x : HDom d π F G Ctx M) :
    (ro (π := π) (Ctx := Ctx) (M := M) x).IsQueryBoundP (fun t => t.isLeft) 0 := by simp [ro]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem ro_right (x : HDom d π F G Ctx M) :
    (ro (π := π) (Ctx := Ctx) (M := M) x).IsQueryBoundP (fun t => t.isRight) 1 := by simp [ro]

/-- The predicate-bound pair used for the anchors' programs. -/
def AncOK {α : Type} (oa : OracleComp (RSpec d π F G Ctx M) α) : Prop :=
  oa.IsQueryBoundP (fun t => t.isLeft) 0 ∧ oa.IsQueryBoundP (fun t => t.isRight) (2 * (d + 1))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem ancOK_pure {α : Type} (a : α) : AncOK (pure a : OracleComp (RSpec d π F G Ctx M) α) :=
  ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem ancOK_ro_pure {α : Type} (x : HDom d π F G Ctx M) (f : F → α) :
    AncOK (ro (π := π) (Ctx := Ctx) (M := M) x >>= fun c => pure (f c)) :=
  ⟨isQueryBoundP_bind_zero _ _ (ro_left x) fun _ => isQueryBoundP_pure _ _ _,
    (isQueryBoundP_bind (ro_right x) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem ancOK_kgProgC (i : Fin (d + 1)) (c : KGC d F) (s : HState d π F G M) :
    AncOK (kgProgC (Ctx := Ctx) S i c s) := by
  unfold kgProgC
  split_ifs
  · exact ancOK_pure _
  · exact ancOK_ro_pure _ _

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem ancOK_prepProgC (c : BC π F) (s : HState d π F G M) :
    AncOK (prepProgC (Ctx := Ctx) S c s) := by
  unfold prepProgC
  split_ifs
  · exact ancOK_ro_pure _ _
  · exact ancOK_pure _

omit [DecidableEq Ctx] in
theorem ancOK_kg2 (i : Fin (d + 1)) (bc : Fin (d + 1) → Round1Msg (d + 1) F G)
    (s : HState d π F G M) : AncOK (realProg (Ctx := Ctx) S i (.kg2 bc) s) := by
  simp only [realProg]
  split_ifs
  · exact ancOK_pure _
  · unfold kg2Prog
    constructor
    · refine isQueryBoundP_bind_zero _ _ ((isQueryBoundP_allM _ 0 (fun l =>
        isQueryBoundP_bind_zero _ _ (ro_left _) fun _ => isQueryBoundP_pure _ _ _) _).mono
          (by simp)) fun ok => ?_
      split_ifs <;> exact isQueryBoundP_pure _ _ _
    · refine IsQueryBoundP.mono (n := (d + 1) * 1 + 0) (isQueryBoundP_bind
        (isQueryBoundP_allM_others i _ 1 fun l =>
          (isQueryBoundP_bind (ro_right _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega))
        fun ok _ => ?_) (by omega)
      split_ifs <;> exact isQueryBoundP_pure _ _ 0

omit [DecidableEq Ctx] in
theorem ancOK_kg3 (i : Fin (d + 1)) (sh : Fin (d + 1) → F) (s : HState d π F G M) :
    AncOK (realProg (Ctx := Ctx) S i (.kg3 sh) s) := by
  simp only [realProg]
  split_ifs
  · exact ancOK_pure _
  · exact ancOK_pure _

omit [DecidableEq Ctx] in
theorem ancOK_prep2 (i : Fin (d + 1)) (Ks : Fin (d + 1) → F) (s : HState d π F G M) :
    AncOK (realProg (Ctx := Ctx) S i (.prep2 Ks) s) := by
  simp only [realProg]
  split_ifs
  · unfold prep2Prog
    split
    · exact ancOK_pure _
    · exact ⟨isQueryBoundP_bind_zero _ _ (ro_left _) fun _ => isQueryBoundP_bind_zero _ _
        (ro_left _) fun _ => isQueryBoundP_pure _ _ _,
        (isQueryBoundP_bind (ro_right _) fun _ _ => isQueryBoundP_bind (ro_right _) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by omega)⟩
  · exact ancOK_pure _

omit [DecidableEq Ctx] in
theorem ancOK_prep3 (i : Fin (d + 1)) (LJ : Fin (d + 1) → LJT π F G) (s : HState d π F G M) :
    AncOK (realProg (Ctx := Ctx) S i (.prep3 LJ) s) := by
  simp only [realProg]
  split_ifs
  · unfold prep3Prog
    split
    · exact ancOK_pure _
    · constructor
      · exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_allM _ 0 (fun l =>
          isQueryBoundP_bind_zero _ _ (ro_left _) fun _ => isQueryBoundP_bind_zero _ _
            (ro_left _) fun _ => isQueryBoundP_pure _ _ _) _).mono (by simp))
          fun _ => isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_bind (isQueryBoundP_allM_others i _ 2 fun l =>
          (isQueryBoundP_bind (ro_right _) fun _ _ => isQueryBoundP_bind (ro_right _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono (by omega)) fun _ _ =>
              isQueryBoundP_pure _ _ 0).mono (by nlinarith)
  · exact ancOK_pure _

omit [DecidableEq Ctx] in
theorem ancOK_sign1P (ms : Fin (d + 1) → Option M) (i : Fin (d + 1)) (s : HState d π F G M) :
    AncOK (sign1P (Ctx := Ctx) S ms i s) := by
  unfold sign1P
  split
  · exact ancOK_pure _
  · simp only [realProg]
    split_ifs
    · unfold sign1Prog
      split
      · exact ancOK_pure _
      · exact ancOK_ro_pure _ _
    · exact ancOK_pure _

omit [DecidableEq Ctx] in
theorem ancOK_sign2P (ss : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F))) (i : Fin (d + 1))
    (s : HState d π F G M) : AncOK (sign2P (Ctx := Ctx) S ss i s) := by
  unfold sign2P
  split
  · exact ancOK_pure _
  · simp only [realProg]
    split_ifs
    · unfold sign2Prog
      split
      · exact ancOK_pure _
      · split_ifs
        · exact ancOK_ro_pure _ _
        · exact ancOK_pure _
        · exact ancOK_pure _
    · exact ancOK_pure _


/-- How many signing sessions an interaction may open. -/
def sInc : GQuery d π F G M → ℕ
  | .sign1 _ => 1
  | _ => 0

omit [DecidableEq Ctx] in
theorem sess_realProg (i : Fin (d + 1)) (x : GQuery d π F G M) (s : HState d π F G M) :
    ∀ z ∈ support (realProg (Ctx := Ctx) S i x s),
      z.2.sessions.length ≤ s.sessions.length + sInc x := by
  intro z hz
  cases x <;> simp only [realProg, sInc, finalProg] at hz ⊢ <;> split_ifs at hz <;>
    aesop (add norm simp [kg1Prog, kg2Prog, kg3Prog, prep1Prog, prep2Prog, prep3Prog, sign1Prog,
      sign2Prog, closeSession])

end Progs

end Facts

/-! ## The two runs, step by step -/

section Steps

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))

local notation "RO" => OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)
local notation "ROM" => OracleSpec.romImpl (HSpec d π F G Ctx M)
local notation "IM" => gameImplP (progT S H h)
local notation "I3" => gameImpl (realProg S h)

theorem honL_eq : honL H h = h :: ancL H h := rfl

theorem not_mem_ancL : h ∉ ancL H h := by simp [ancL]

theorem ne_of_mem_ancL {i : Fin (d + 1)} (hi : i ∈ ancL H h) : i ≠ h := by
  simp only [ancL, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2.2

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A round of the multi game, split into `h`'s program and the anchors'. -/
theorem split_map {β γ : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (hp : ∀ i ∈ ancL H h, ∀ s, (p i s).IsQueryBoundP (fun t => t.isLeft) 0)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ' : γ) (c) :
    (simulateQ ROM ((fun z => (z.1, (z.2, τ'))) <$>
      runAll dflt p (honL H h) (Function.update hs h hh))).run c = (do
        let zh ← (simulateQ ROM (p h hh)).run c
        let za ← (simulateQ RO (tr (runAll dflt p
        (ancL H h) hs))).run zh.2
        pure ((Function.update za.1.1 h zh.1.1, (Function.update za.1.2 h zh.1.2, τ')), za.2)) := by
  rw [simulateQ_map, StateT.run_map, honL_eq,
    runAll_cons_run dflt p h (ancL H h) (not_mem_ancL H h) hp hs hh c]
  simp

/-- A game query of Phase 3, followed by a continuation. -/
theorem p3_gq {γ : Type} (x : GQuery d π F G M)
    (f : GQuery.Range x → OracleComp (Spec d π F G Ctx M) γ)
    (c) (hh : HState d π F G M) :
    (simulateQ I3 (gq (Ctx := Ctx) x >>= f)).run' (c, hh) =
      (simulateQ ROM (realProg S h x hh)).run c >>= fun z =>
        (simulateQ I3 (f z.1.1)).run' (z.2, z.1.2) := by
  rw [run'_simulateQ_bind, simulateQ_gameImpl_gq]
  rw [show (runProg (realProg S h x)).run (c, hh) = (do
    let z ← (simulateQ ROM (realProg S h x hh)).run c
    pure (z.1.1, (z.2, z.1.2))) from rfl]
  simp

/-- The last game query of Phase 3. -/
theorem p3_gq_end (x : GQuery d π F G M) (c) (hh : HState d π F G M) :
    (simulateQ I3 (gq (Ctx := Ctx) x)).run' (c, hh) =
      (fun z => z.1.1) <$> (simulateQ ROM (realProg S h x hh)).run c := by
  rw [simulateQ_gameImpl_gq]
  simp [runProg, StateT.run']

/-- A forger stage in Phase 3, followed by a continuation. -/
theorem p3_liftH {α γ : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (f : α → OracleComp (Spec d π F G Ctx M) γ) (c) (hh : HState d π F G M) :
    (simulateQ I3 (liftH oa >>= f)).run' (c, hh) =
      (simulateQ RO oa).run c >>= fun z => (simulateQ I3 (f z.1)).run' (z.2, hh) := by
  rw [run'_simulateQ_bind, simulateQ_gameImpl_liftH, run_roImplP]
  simp

/-- A forger stage in the multi game, followed by a continuation. -/
theorem m_liftHP {α γ : Type} (oa : OracleComp (HSpec d π F G Ctx M) α)
    (f : α → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (st : (Fin (d + 1) → HState d π F G M) × TapeP d π F) :
    (simulateQ IM (liftHP oa >>= f)).run' (c, st) =
      (simulateQ RO oa).run c >>= fun z => (simulateQ IM (f z.1)).run' (z.2, st) := by
  rw [run'_simulateQ_bind, simulateQ_gameImplP_liftHP, run_roImplP]
  simp

/-- A game query of the multi game, followed by a continuation. -/
theorem m_gqP {γ : Type} (x : GQueryP d π F G M)
    (f : GQueryP.Range x → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (st : (Fin (d + 1) → HState d π F G M) × TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) x >>= f)).run' (c, st) =
      (simulateQ ROM (progT S H h x st)).run c >>= fun z =>
        (simulateQ IM (f z.1.1)).run' (z.2, z.1.2) := by
  rw [run'_simulateQ_bind, simulateQ_gameImplP_gqP]
  rw [show (runProgP (progT S H h x)).run (c, st) = (do
    let z ← (simulateQ ROM (progT S H h x st)).run c
    pure (z.1.1, (z.2, z.1.2))) from rfl]
  simp

omit [DecidableEq Ctx] in
/-- The no-op request: `h` answers `none` and changes nothing. -/
theorem realProg_noop (n : ℕ) (hh : HState d π F G M) (hn : hh.sessions.length ≤ n) :
    realProg (Ctx := Ctx) S h (.sign2 n fun _ => 0) hh = pure (none, hh) := by
  simp only [realProg]
  split_ifs
  · have : sessionSlot hh n = none := by
      simp [sessionSlot, List.getElem?_eq_none hn]
    simp [sign2Prog, this]
  · rfl


/-- KeyGen round 1 verification in the multi game, split into `h`'s program and the anchors'. -/
theorem m_kg2 {γ : Type} (bc : Fin (d + 1) → Fin (d + 1) → Round1Msg (d + 1) F G)
    (f : GQueryP.Range ((.kg2 bc) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.kg2 bc) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h (.kg2 (bc h)) hh)).run c
      let za ← (simulateQ RO (tr (runAll none (fun i s => realProg S i (.kg2 (bc i)) s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.kg2 bc) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll none (fun i s => realProg S i (.kg2 (bc i)) s) (honL H h)
      (Function.update hs h hh) from rfl,
    split_map H h none _ (fun i _ s => (ancOK_kg2 S i (bc i) s).1)]
  simp

/-- KeyGen round 2 in the multi game, split into `h`'s program and the anchors'. -/
theorem m_kg3 {γ : Type} (sh : Fin (d + 1) → Fin (d + 1) → F)
    (f : GQueryP.Range ((.kg3 sh) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.kg3 sh) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h (.kg3 (sh h)) hh)).run c
      let za ← (simulateQ RO (tr (runAll false (fun i s => realProg S i (.kg3 (sh i)) s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.kg3 sh) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll false (fun i s => realProg S i (.kg3 (sh i)) s) (honL H h)
      (Function.update hs h hh) from rfl,
    split_map H h false _ (fun i _ s => (ancOK_kg3 S i (sh i) s).1)]
  simp

/-- Preprocessing round 2 in the multi game, split into `h`'s program and the anchors'. -/
theorem m_prep2 {γ : Type} (Ks : Fin (d + 1) → Fin (d + 1) → F)
    (f : GQueryP.Range ((.prep2 Ks) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.prep2 Ks) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h (.prep2 (Ks h)) hh)).run c
      let za ← (simulateQ RO (tr (runAll dummyLJ (fun i s => realProg S i (.prep2 (Ks i)) s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.prep2 Ks) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll dummyLJ (fun i s => realProg S i (.prep2 (Ks i)) s) (honL H h)
      (Function.update hs h hh) from rfl,
    split_map H h dummyLJ _ (fun i _ s => (ancOK_prep2 S i (Ks i) s).1)]
  simp

/-- Preprocessing verification in the multi game, split into `h`'s program and the anchors'. -/
theorem m_prep3 {γ : Type} (LJ : Fin (d + 1) → Fin (d + 1) → LJT π F G)
    (f : GQueryP.Range ((.prep3 LJ) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.prep3 LJ) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h (.prep3 (LJ h)) hh)).run c
      let za ← (simulateQ RO (tr (runAll false (fun i s => realProg S i (.prep3 (LJ i)) s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.prep3 LJ) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll false (fun i s => realProg S i (.prep3 (LJ i)) s) (honL H h)
      (Function.update hs h hh) from rfl,
    split_map H h false _ (fun i _ s => (ancOK_prep3 S i (LJ i) s).1)]
  simp

/-- Signing round 1 in the multi game, split into `h`'s program and the anchors'. -/
theorem m_sign1 {γ : Type} (ms : Fin (d + 1) → Option M)
    (f : GQueryP.Range ((.sign1 ms) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.sign1 ms) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (sign1P S ms h hh)).run c
      let za ← (simulateQ RO (tr (runAll none (fun i s => sign1P S ms i s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.sign1 ms) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll none (fun i s => sign1P S ms i s) (honL H h) (Function.update hs h hh) from rfl,
    split_map H h none _ (fun i _ s => (ancOK_sign1P S ms i s).1)]
  simp

/-- Signing round 2 in the multi game, split into `h`'s program and the anchors'. -/
theorem m_sign2 {γ : Type} (ss : Fin (d + 1) → Option (ℕ × (Fin (d + 1) → F)))
    (f : GQueryP.Range ((.sign2 ss) : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.sign2 ss) >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (sign2P S ss h hh)).run c
      let za ← (simulateQ RO (tr (runAll none (fun i s => sign2P S ss i s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, τ))) := by
  rw [m_gqP]
  rw [show progT S H h (.sign2 ss) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    runAll none (fun i s => sign2P S ss i s) (honL H h) (Function.update hs h hh) from rfl,
    split_map H h none _ (fun i _ s => (ancOK_sign2P S ss i s).1)]
  simp

/-- KeyGen round 1 in the multi game with the anchors' coins `cc` on the tape. -/
theorem m_kg1 {γ : Type} (cc : Fin (d + 1) → KGC d F)
    (f : GQueryP.Range (.kg1 : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F)
    (hk : τ.kg = some cc) :
    (simulateQ IM (gqP (Ctx := Ctx) .kg1 >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h .kg1 hh)).run c
      let za ← (simulateQ RO (tr (runAll dummyMsg (fun i s => kgProgC S i (cc i) s) (ancL H h)
        hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, { τ with kg := none }))) := by
  rw [m_gqP]
  have hp : ∀ i ∈ ancL H h, (fun s : HState d π F G M =>
      if i = h then realProg (Ctx := Ctx) S i .kg1 s
      else kgProgC S i (cc i) s) = fun s => kgProgC S i (cc i) s := fun i hi => by
    funext s; simp [ne_of_mem_ancL H h hi]
  rw [show progT S H h .kg1 (Function.update hs h hh, τ) = (fun z => (z.1, (z.2,
      { τ with kg := none }))) <$> runAll dummyMsg (fun i s => if i = h then realProg S i .kg1 s
        else kgProgC S i (cc i) s) (honL H h) (Function.update hs h hh) by
      simp only [progT, hk]; rfl,
    split_map H h dummyMsg _ (fun i hi s => by
      rw [show (if i = h then realProg (Ctx := Ctx) S i .kg1 s else kgProgC S i (cc i) s) =
        kgProgC S i (cc i) s from congrFun (hp i hi) s]
      exact (ancOK_kgProgC S i (cc i) s).1),
    runAll_congrL _ _ _ (ancL H h) hp]
  simp

/-- Preprocessing round 1 in the multi game with the anchors' coins `b` at the head of the
tape. -/
theorem m_prep1 {γ : Type} (b : Fin (d + 1) → BC π F) (bs : List (Fin (d + 1) → BC π F))
    (f : GQueryP.Range (.prep1 : GQueryP d π F G M) → OracleComp (SpecP d π F G Ctx M) γ) (c)
    (hs : Fin (d + 1) → HState d π F G M) (hh : HState d π F G M) (τ : TapeP d π F)
    (hb : τ.batches = b :: bs) :
    (simulateQ IM (gqP (Ctx := Ctx) .prep1 >>= f)).run' (c, (Function.update hs h hh, τ)) = (do
      let zh ← (simulateQ ROM (realProg S h .prep1 hh)).run c
      let za ← (simulateQ RO (tr (runAll 0 (fun i s => prepProgC (Ctx := Ctx) S (b i) s)
        (ancL H h) hs))).run zh.2
      (simulateQ IM (f (Function.update za.1.1 h zh.1.1))).run'
        (za.2, (Function.update za.1.2 h zh.1.2, { τ with batches := bs }))) := by
  rw [m_gqP]
  have hp : ∀ i ∈ ancL H h, (fun s : HState d π F G M =>
      if i = h then realProg (Ctx := Ctx) S i .prep1 s
      else prepProgC S (b i) s) = fun s => prepProgC S (b i) s := fun i hi => by
    funext s; simp [ne_of_mem_ancL H h hi]
  rw [show progT S H h .prep1 (Function.update hs h hh, τ) = (fun z => (z.1, (z.2,
      { τ with batches := bs }))) <$> runAll 0 (fun i s => if i = h then realProg S i .prep1 s
        else prepProgC S (b i) s) (honL H h) (Function.update hs h hh) by
      simp only [progT, hb]; rfl,
    split_map H h 0 _ (fun i hi s => by
      rw [show (if i = h then realProg (Ctx := Ctx) S i .prep1 s else prepProgC S (b i) s) =
        prepProgC S (b i) s from congrFun (hp i hi) s]
      exact (ancOK_prepProgC S (b i) s).1),
    runAll_congrL _ _ _ (ancL H h) hp]
  simp

/-- The forgery in the multi game. -/
theorem m_final (m : M) (R : G) (z : F) (c) (hs : Fin (d + 1) → HState d π F G M)
    (hh : HState d π F G M) (τ : TapeP d π F) :
    (simulateQ IM (gqP (Ctx := Ctx) (.final m R z : GQueryP d π F G M))).run'
        (c, (Function.update hs h hh, τ)) =
      (fun z => z.1.1) <$> (simulateQ ROM (realProg S h (.final m R z) hh)).run c := by
  rw [simulateQ_gameImplP_gqP, StateT.run'_eq]
  rw [show (runProgP (progT S H h (.final m R z))).run (c, (Function.update hs h hh, τ)) = (do
    let z ← (simulateQ ROM (progT S H h (.final m R z) (Function.update hs h hh, τ))).run c
    pure (z.1.1, (z.2, z.1.2))) from rfl]
  rw [show progT S H h (.final m R z) (Function.update hs h hh, τ) = (fun z => (z.1, (z.2, τ))) <$>
    (do
      let z' ← realProg S h (.final m R z) hh
      pure (z'.1, Function.update (Function.update hs h hh) h z'.2)) by
    simp only [progT, progP, progWith, Function.update_self]]
  simp

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (e : mx = my) : mx =ᵈ my :=
  e ▸ EvalDistEq.rfl

theorem sess_run (x : GQuery d π F G M) (s : HState d π F G M) (c)
    (z : (GQuery.Range x × HState d π F G M) × (HSpec d π F G Ctx M).QueryCache)
    (hz : z ∈ support ((simulateQ ROM (realProg S h x s)).run c)) :
    z.1.2.sessions.length ≤ s.sessions.length + sInc x :=
  sess_realProg S h x s z.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz)

end Steps

/-! ## The coupling -/

section Loop

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))
  (A : ForgerP d π F G Ctx M) (τ : TapeP d π F)

local notation "RO" => OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)
local notation "ROM" => OracleSpec.romImpl (HSpec d π F G Ctx M)
local notation "IM" => gameImplP (progT S H h)
local notation "I3" => gameImpl (realProg S h)

omit [DecidableEq Ctx] in
theorem wrapP_next (st : A.St × WSt d π F G M) (r : Resp F) :
    (wrapP S H h A τ).next st r = (do
      let z ← ancNext S H h st.2 r
      let p ← A.next st.1 z.1
      pure ((p.1, { st.2 with hs := z.2, pend := pendOf p.2, cnt := st.2.cnt + 1 }),
        reqTr h st.2.cnt p.2)) := rfl

omit [DecidableEq Ctx] in
theorem wrapP_prep1 (st : A.St × WSt d π F G M) (Kh : F) :
    (wrapP S H h A τ).prep1 st Kh = (do
      let z ← tr (runAll 0 (fun i s => prepProgC S (batchHead st.2.tape i) s) (ancL H h) st.2.hs)
      let p ← A.prep1 st.1 (Function.update z.1 h Kh)
      pure ((p.1, { st.2 with
        hs := z.2
        tape := { st.2.tape with batches := st.2.tape.batches.tail }
        Ks := p.2 }), p.2 h)) := rfl

theorem ro_prep1 (st : A.St × WSt d π F G M) (Kh : F) (c) :
    (simulateQ RO ((wrapP S H h A τ).prep1 st Kh)).run c = (do
      let za ← (simulateQ RO (tr (runAll 0 (fun i s => prepProgC S (batchHead st.2.tape i) s)
        (ancL H h) st.2.hs))).run c
      let p ← (simulateQ RO (A.prep1 st.1 (Function.update za.1.1 h Kh))).run za.2
      pure (((p.1.1, { st.2 with
        hs := za.1.2
        tape := { st.2.tape with batches := st.2.tape.batches.tail }
        Ks := p.1.2 }), p.1.2 h), p.2)) := by
  rw [wrapP_prep1]; simp

omit [DecidableEq Ctx] in
theorem wrapP_prep2 (st : A.St × WSt d π F G M) (LJh : LJT π F G) :
    (wrapP S H h A τ).prep2 st LJh = (do
      let z ← tr (runAll dummyLJ (fun i s => realProg S i (.prep2 (st.2.Ks i)) s) (ancL H h)
        st.2.hs)
      let p ← A.prep2 st.1 (Function.update z.1 h LJh)
      pure ((p.1, { st.2 with hs := z.2, pend := .prep3 p.2 }), p.2 h)) := rfl

theorem ro_prep2 (st : A.St × WSt d π F G M) (LJh : LJT π F G) (c) :
    (simulateQ RO ((wrapP S H h A τ).prep2 st LJh)).run c = (do
      let za ← (simulateQ RO (tr (runAll dummyLJ (fun i s => realProg S i (.prep2 (st.2.Ks i)) s)
        (ancL H h) st.2.hs))).run c
      let p ← (simulateQ RO (A.prep2 st.1 (Function.update za.1.1 h LJh))).run za.2
      pure (((p.1.1, { st.2 with hs := za.1.2, pend := .prep3 p.1.2 }), p.1.2 h), p.2)) := by
  rw [wrapP_prep2]; simp

/-- **The main loops agree**: the wrapper's loop, from `h`'s answer `r` to the last request,
equals in distribution the anchors' part of that request followed by the multi game's loop. -/
theorem loop_eq : ∀ (k : ℕ) (σ : A.St) (w : WSt d π F G M) (r : Resp F) (c)
    (hh : HState d π F G M), k ≤ w.tape.batches.length → hh.sessions.length ≤ w.cnt →
    (simulateQ I3 ((wrapP S H h A τ).loop k (σ, w) r)).run' (c, hh) =ᵈ
      ((simulateQ RO (ancNext S H h w r)).run c >>= fun z =>
        (simulateQ IM (A.loop k σ z.1.1)).run' (z.2, (Function.update z.1.2 h hh, w.tape)))
  | 0, σ, w, r, c, hh, _, _ => by
    simp only [Forger.loop, ForgerP.loop, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
      map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | k + 1, σ, w, r, c, hh, hk, hn => by
    simp only [Forger.loop, ForgerP.loop]
    rw [p3_liftH]
    simp only [m_liftHP]
    simp only [wrapP_next, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure,
      StateT.run_pure, pure_bind]
    refine EvalDistEq.bind_right _ fun z => EvalDistEq.bind_right _ fun p => ?_
    obtain ⟨⟨σ', req⟩, c'⟩ := p
    cases req with
    | forge m R z =>
      simp only [reqTr]
      rw [p3_gq_end, m_final]
    | sign1 ms =>
      cases hm : ms h with
      | some m =>
        simp only [reqTr, hm, pendOf]
        rw [p3_gq, m_sign1]
        rw [show sign1P S ms h hh = realProg S h (.sign1 m) hh by simp [sign1P, hm]]
        refine EvalDistEq.bind_congr_of_support _ fun zh hzh => ?_
        have hz := sess_run S h _ _ _ _ hzh
        simp only [sInc] at hz
        refine (loop_eq k σ' _ _ _ _ (by simp; omega) (by simp; omega)).trans
          (evalDistEq_of_eq ?_)
        simp [ancNext, optOf]
      | none =>
        simp only [reqTr, hm, pendOf]
        rw [p3_gq, m_sign1, realProg_noop S h _ hh hn,
          show sign1P S ms h hh = pure (none, hh) by simp [sign1P, hm]]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        refine (loop_eq k σ' _ _ _ _ (by simp; omega) (by simp; omega)).trans
          (evalDistEq_of_eq ?_)
        simp [ancNext, optOf]
    | sign2 ss =>
      cases hm : ss h with
      | some q =>
        simp only [reqTr, hm, pendOf]
        rw [p3_gq, m_sign2]
        rw [show sign2P S ss h hh = realProg S h (.sign2 q.1 q.2) hh by simp [sign2P, hm]]
        refine EvalDistEq.bind_congr_of_support _ fun zh hzh => ?_
        have hz := sess_run S h _ _ _ _ hzh
        simp only [sInc] at hz
        refine (loop_eq k σ' _ _ _ _ (by simp; omega) (by simp; omega)).trans
          (evalDistEq_of_eq ?_)
        simp [ancNext, optOf]
      | none =>
        simp only [reqTr, hm, pendOf]
        rw [p3_gq, m_sign2, realProg_noop S h _ hh hn,
          show sign2P S ss h hh = pure (none, hh) by simp [sign2P, hm]]
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        refine (loop_eq k σ' _ _ _ _ (by simp; omega) (by simp; omega)).trans
          (evalDistEq_of_eq ?_)
        simp [ancNext, optOf]
    | prep =>
      obtain ⟨b, bs, hb⟩ : ∃ b bs, w.tape.batches = b :: bs := by
        cases hb : w.tape.batches with
        | nil => simp [hb] at hk
        | cons b bs => exact ⟨b, bs, rfl⟩
      simp only [reqTr, pendOf]
      rw [p3_gq, m_prep1 S H h b bs _ _ _ _ _ hb]
      refine EvalDistEq.bind_congr_of_support _ fun zh1 hzh1 => ?_
      have hz1 := sess_run S h _ _ _ _ hzh1
      simp only [sInc] at hz1
      rw [p3_liftH, ro_prep1]
      simp only [bind_assoc, pure_bind, batchHead, hb, List.headD, List.tail_cons]
      refine EvalDistEq.bind_right _ fun za1 => ?_
      rw [m_liftHP]
      refine EvalDistEq.bind_right _ fun p1 => ?_
      rw [p3_gq, m_prep2]
      refine EvalDistEq.bind_congr_of_support _ fun zh2 hzh2 => ?_
      have hz2 := sess_run S h _ _ _ _ hzh2
      simp only [sInc] at hz2
      rw [p3_liftH, ro_prep2]
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun za2 => ?_
      rw [m_liftHP]
      refine EvalDistEq.bind_right _ fun p2 => ?_
      rw [p3_gq, m_prep3]
      refine EvalDistEq.bind_congr_of_support _ fun zh3 hzh3 => ?_
      have hz3 := sess_run S h _ _ _ _ hzh3
      simp only [sInc] at hz3
      refine (loop_eq k p2.1.1 _ _ _ _ (by rw [hb] at hk; simp at hk ⊢; omega)
        (by simp; omega)).trans
        (evalDistEq_of_eq ?_)
      simp [ancNext, okOf]

theorem ro_kg1 (hb : Round1Msg (d + 1) F G) (c) :
    (simulateQ RO ((wrapP S H h A τ).kg1 hb)).run c = (do
      let za ← (simulateQ RO (tr (runAll dummyMsg (fun i s => kgProgC S i (kgCoins τ i) s)
        (ancL H h) fun _ => HState.init))).run c
      let p ← (simulateQ RO (A.kg1 (Function.update za.1.1 h hb))).run za.2
      pure (((p.1.1, (⟨za.1.2, { τ with kg := none }, p.1.2, fun _ _ => 0,
        .sign1 fun _ => none, 0⟩ : WSt d π F G M)), p.1.2 h), p.2)) := by
  simp [wrapP]

theorem ro_kg2 (st : A.St × WSt d π F G M) (shh : Fin (d + 1) → F) (c) :
    (simulateQ RO ((wrapP S H h A τ).kg2 st shh)).run c = (do
      let za ← (simulateQ RO (tr (runAll none (fun i s => realProg S i (.kg2 (st.2.bc i)) s)
        (ancL H h) st.2.hs))).run c
      let p ← (simulateQ RO (A.kg2 st.1 (Function.update za.1.1 h (some shh)))).run za.2
      pure (((p.1.1, { st.2 with hs := za.1.2, pend := .kg3 p.1.2 }), p.1.2 h), p.2)) := by
  simp [wrapP]

/-- **The coupling**: with KeyGen coins on the tape and a batch for every main step, the game
with honest set `H` and the anchors' coins on `τ` is, in distribution, Phase 3's game against
the wrapper. -/
theorem realGamePT_evalDistEq (hq : A.q ≤ τ.batches.length) (hk : τ.kg.isSome) :
    realGame S h (wrapP S H h A τ) =ᵈ realGamePT S H h A τ := by
  obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.1 hk
  have hcoins : kgCoins τ = cc := by simp [kgCoins, hcc]
  unfold realGame realGamePT
  rw [← Function.update_eq_self h (fun _ : Fin (d + 1) => (HState.init : HState d π F G M))]
  simp only [Forger.toComp, ForgerP.run]
  rw [p3_gq, m_kg1 S H h cc _ _ _ _ _ hcc]
  refine EvalDistEq.bind_congr_of_support _ fun zh1 hzh1 => ?_
  have hz1 := sess_run S h _ _ _ _ hzh1
  simp only [sInc] at hz1
  rw [p3_liftH, ro_kg1, hcoins]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun za1 => ?_
  rw [m_liftHP]
  refine EvalDistEq.bind_right _ fun p1 => ?_
  rw [p3_gq, m_kg2]
  refine EvalDistEq.bind_congr_of_support _ fun zh2 hzh2 => ?_
  have hz2 := sess_run S h _ _ _ _ hzh2
  simp only [sInc] at hz2
  rcases zh2 with ⟨⟨_ | shh, hh2⟩, c2⟩
  · simp only [Function.update_self, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  · simp only [Function.update_self]
    rw [p3_liftH, ro_kg2]
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun za2 => ?_
    rw [m_liftHP]
    refine EvalDistEq.bind_right _ fun p2 => ?_
    rw [p3_gq, m_kg3]
    refine EvalDistEq.bind_congr_of_support _ fun zh3 hzh3 => ?_
    have hz3 := sess_run S h _ _ _ _ hzh3
    simp only [sInc] at hz3
    rcases zh3 with ⟨⟨_ | _, hh3⟩, c3⟩
    · simp only [Function.update_self, Bool.false_eq_true, ite_false, simulateQ_pure,
        StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
    · simp only [Function.update_self, ite_true]
      refine (loop_eq S H h A τ A.q p2.1.1 _ _ _ _ (by simpa using hq)
        (by simp only [HState.init, List.length_nil, Nat.add_zero] at hz1 hz2 hz3
            change hh3.sessions.length ≤ 0; omega)).trans (evalDistEq_of_eq ?_)
      simp [ancNext]

end Loop

/-! ## The wrapper's hash-query budget -/

section Bound

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
/-- The translation makes one query per hash query of the program. -/
theorem tr_bound {α : Type} (oa : OracleComp (RSpec d π F G Ctx M) α) :
    ∀ n, oa.IsQueryBoundP (fun t => t.isRight) n → (tr oa).IsQueryBoundP (fun _ => True) n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; simp [tr]
  | query_bind t k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    rcases t with i | x
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at hn
      simp only [tr, simulateQ_bind, simulateQ_spec_query, trImpl, pure_bind]
      exact ih _ n (hn.2 _)
    · simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at hn
      simp only [tr, simulateQ_bind, simulateQ_spec_query, trImpl]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr hn.1, fun u => by simp only [ite_true]; exact ih u (n - 1) (hn.2 u)⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem runAll_bound {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M)) (c : ℕ)
    (hp : ∀ i s, (p i s).IsQueryBoundP (fun t => t.isRight) c) :
    ∀ (L : List (Fin (d + 1))) hs, (runAll dflt p L hs).IsQueryBoundP (fun t => t.isRight)
      (L.length * c)
  | [], hs => by simp [runAll]
  | i :: L, hs => by
    simp only [runAll, List.length_cons]
    exact (isQueryBoundP_bind (hp i _) fun z _ => isQueryBoundP_bind
      (runAll_bound dflt p c hp L _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by rw [Nat.succ_mul]; omega)

theorem ancL_length : (ancL H h).length ≤ d + 1 :=
  (List.length_filter_le _ _).trans (by simp)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
/-- The anchors' part of a round makes at most `2 (d + 1)²` hash queries. -/
theorem anc_bound {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (hp : ∀ i s, AncOK (p i s)) (hs : Fin (d + 1) → HState d π F G M) :
    (tr (runAll dflt p (ancL H h) hs)).IsQueryBoundP (fun _ => True) (2 * (d + 1) * (d + 1)) :=
  tr_bound _ _ ((runAll_bound dflt p _ (fun i s => (hp i s).2) _ hs).mono
    (by nlinarith [ancL_length H h]))

omit [DecidableEq Ctx] in
theorem ancNext_bound (w : WSt d π F G M) (r : Resp F) :
    (ancNext S H h w r).IsQueryBoundP (fun _ => True) (2 * (d + 1) * (d + 1)) := by
  unfold ancNext
  split <;> rw [isQueryBoundP_map_iff]
  all_goals refine anc_bound H h _ _ ?_ _
  all_goals intro i s
  · exact ancOK_kg3 S i _ s
  · exact ancOK_prep3 S i _ s
  · exact ancOK_sign1P S _ i s
  · exact ancOK_sign2P S _ i s

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
    [DecidableEq M] [SampleableType F] in
theorem stage_bound {α β γ : Type} (qA : ℕ) (X : OracleComp (HSpec d π F G Ctx M) α)
    (Y : α → OracleComp (HSpec d π F G Ctx M) β) (g : α → β → γ)
    (hX : X.IsQueryBoundP (fun _ => True) (2 * (d + 1) * (d + 1)))
    (hY : ∀ a, (Y a).IsQueryBoundP (fun _ => True) qA) :
    (X >>= fun z => Y z >>= fun p => pure (g z p)).IsQueryBoundP (fun _ => True)
      (qA + 2 * (d + 1) * (d + 1)) :=
  (isQueryBoundP_bind hX fun z _ => isQueryBoundP_bind (hY z) fun _ _ =>
    isQueryBoundP_pure _ _ 0).mono (by omega)

end Bound

end WrapAux

/-! ## Main results -/

section Main

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))
  (A : ForgerP d π F G Ctx M) (τ : TapeP d π F)

open WrapAux

omit [DecidableEq Ctx] in
/-- The wrapper takes as many main steps as `A`. -/
theorem wrapP_q : (wrapP S H h A τ).q = A.q := rfl

/-- **The wrapper reduction is exact**: with KeyGen coins on the tape and at least `A.q`
batches, the game with honest set `H` (the anchors' coins read from `τ`) is, in distribution,
Phase 3's game against the wrapper. -/
theorem realGamePT_eq_wrap (hq : A.q ≤ τ.batches.length) (hk : τ.kg.isSome) :
    realGamePT S H h A τ =ᵈ realGame S h (wrapP S H h A τ) :=
  (realGamePT_evalDistEq S H h A τ hq hk).symm

/-- **The wrapper reduction**, as winning probabilities. -/
theorem realGamePT_prob_eq_wrap (hq : A.q ≤ τ.batches.length) (hk : τ.kg.isSome) :
    Pr{let b ← realGamePT S H h A τ}[b = true] =
      Pr{let b ← realGame S h (wrapP S H h A τ)}[b = true] :=
  (realGamePT_eq_wrap S H h A τ hq hk).prEvent_eq _

omit [DecidableEq Ctx] in
/-- **The wrapper's hash-query budget**: each stage makes at most `A`'s budget plus
`2 (d + 1)²` queries (the anchors' programs of one round). -/
theorem wrapP_bounded {qA : ℕ} (hA : A.Bounded qA) :
    (wrapP S H h A τ).Bounded (qA + 2 * (d + 1) * (d + 1)) := by
  refine ⟨fun hb => ?_, fun st sh => ?_, fun st r => ?_, fun st Kh => ?_, fun st x => ?_⟩
  · exact stage_bound qA (tr (runAll dummyMsg (fun i s => kgProgC S i (kgCoins τ i) s) (ancL H h)
      fun _ => HState.init)) (fun z => A.kg1 (Function.update z.1 h hb)) _
      (anc_bound H h _ _ (fun i s => ancOK_kgProgC S i (kgCoins τ i) s) _) fun _ => hA.kg1 _
  · exact stage_bound qA (tr (runAll none (fun i s => realProg S i (.kg2 (st.2.bc i)) s)
      (ancL H h) st.2.hs)) (fun z => A.kg2 st.1 (Function.update z.1 h (some sh))) _
      (anc_bound H h _ _ (fun i s => ancOK_kg2 S i (st.2.bc i) s) _) fun _ => hA.kg2 _ _
  · exact stage_bound qA (ancNext S H h st.2 r) (fun z => A.next st.1 z.1) _
      (ancNext_bound S H h _ _) fun _ => hA.next _ _
  · exact stage_bound qA (tr (runAll 0 (fun i s => prepProgC S (batchHead st.2.tape i) s)
      (ancL H h) st.2.hs)) (fun z => A.prep1 st.1 (Function.update z.1 h Kh)) _
      (anc_bound H h _ _ (fun i s => ancOK_prepProgC S (batchHead st.2.tape i) s) _)
      fun _ => hA.prep1 _ _
  · exact stage_bound qA (tr (runAll dummyLJ (fun i s => realProg S i (.prep2 (st.2.Ks i)) s)
      (ancL H h) st.2.hs)) (fun z => A.prep2 st.1 (Function.update z.1 h x)) _
      (anc_bound H h _ _ (fun i s => ancOK_prep2 S i (st.2.Ks i) s) _) fun _ => hA.prep2 _ _

end Main

end Frost.Fewer.ROM
