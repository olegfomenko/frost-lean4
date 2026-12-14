import Frost.Fewer.ROM.Game
import Frost.ROM.SignHopsC

/-!
  # Fewer corruptions: the game with lazy coins is the game with a pre-sampled tape

  `realGamePT S H h A τ` (`Frost.Fewer.ROM.Game`) runs the game with several honest participants,
  the coins of the honest participants other than `h` taken from the tape `τ`: their KeyGen coins
  from `τ.kg` (used once), and the coins of each preprocessing batch from the head of
  `τ.batches` (popped); once a coin is missing they sample afresh. This module proves that, for a
  uniform tape (`tapeDist L`, any length `L`), this is the game `realGameP S H h A` in which
  every honest participant samples its own coins lazily.

  **Proof.** For an arbitrary forger computation `oa` (`sim_tape`), the run with lazy coins equals
  in distribution the run on a uniform tape `tapeD b L` (KeyGen coins present iff `b`, `L`
  batches), for every cache, every honest state, every `b` and every `L`. By induction on `oa`:
  * a step that uses no coin leaves the tape alone, and the tape's sampling commutes past it;
  * a step that uses the KeyGen coins (resp. the head batch) consumes the uniform function
    `Fin (d + 1) → coins`; the rest of the tape's sampling commutes past the step, and
    `runAll_coin` shows that running every honest participant of a duplicate-free list, those
    other than `h` on their coordinate of a uniform function, is running each on its own fresh
    coins (resampling the coordinate of the current participant, `update_unif`, which the rest of
    the list never reads).

  Checked claims:

  * `update_unif`: resampling one coordinate of a uniform function leaves it uniform (for any
    sampler of the function type).
  * `runAll_coin`: the per-round coupling of coins from a uniform function and fresh coins.
  * `sim_tape`: the coupling for an arbitrary forger computation.
  * `realGameP_eq_tape`: `realGameP S H h A =ᵈ (tapeDist L >>= realGamePT S H h A)` for every
    `L`; `realGameP_evalDist_eq_tape` and `realGameP_prEvent_eq_tape`, the same as an equality
    of output measures and of winning probabilities.
-/

open OracleComp OracleSpec

namespace Frost.Fewer.ROM

open Frost.DKG Frost.ROM.Interactive

/-! ## Generic facts on uniform samples -/

section unif

/-- Discarding an independent sample. -/
theorem bind_const_evalDistEqT {α β : Type} (Y : ProbComp α) (c : ProbComp β) :
    (Y >>= fun _ => c) =ᵈ c := by
  let : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)

/-- **Resampling one coordinate of a uniform function leaves it uniform**, for any sampler of
the function type. -/
theorem update_unif {D C β : Type} [DecidableEq D] [SampleableType C] [SampleableType (D → C)]
    (x : D) (k : (D → C) → ProbComp β) :
    (do let v ← ($ᵗ C : ProbComp C); let f ← ($ᵗ (D → C) : ProbComp _);
        k (Function.update f x v)) =ᵈ
      (($ᵗ (D → C) : ProbComp _) >>= k) := by
  have hinv : Function.Involutive (fun p : (D → C) × C => (Function.update p.1 x p.2, p.1 x)) := by
    intro p; simp
  have e := SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective
  have e2 := EvalDistEq.bind_left (f := fun p : (D → C) × C => k p.1) e
  rw [SampleableType.uniformSample_prod_eq_bind] at e2
  simp only [map_bind, bind_assoc, bind_pure_comp, Functor.map_map] at e2
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) (EvalDistEq.trans ?_ (e2.trans ?_))
  · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact EvalDistEq.refl _
  · refine EvalDistEq.bind_right _ fun f => ?_
    simp only [bind_map_left]
    exact bind_const_evalDistEqT _ _

end unif

variable {F G Ctx M : Type} {d π : ℕ}

/-! ## Running every honest participant -/

/-- One participant of `runAll`, then the rest. -/
theorem runAll_cons {β : Type} (dflt : β)
    (p : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (i : Fin (d + 1)) (l : List (Fin (d + 1))) (hs : Fin (d + 1) → HState d π F G M) :
    runAll dflt p (i :: l) hs = (do
      let z ← p i (hs i)
      let w ← runAll dflt p l (Function.update hs i z.2)
      pure (Function.update w.1 i z.1, w.2)) := rfl

/-- `runAll` reads the programs of the listed participants only. -/
theorem runAll_congr {β : Type} (dflt : β)
    (p p' : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (l : List (Fin (d + 1))) (hp : ∀ i ∈ l, p i = p' i) (hs : Fin (d + 1) → HState d π F G M) :
    runAll dflt p l hs = runAll dflt p' l hs := by
  induction l generalizing hs with
  | nil => rfl
  | cons i l ih =>
    rw [runAll_cons, runAll_cons, hp i (by simp)]
    congr 1; funext z
    rw [ih (fun j hj => hp j (by simp [hj]))]

/-- The honest participants are listed without repetition. -/
theorem honL_nodup (H : Finset (Fin (d + 1))) (h : Fin (d + 1)) : (honL H h).Nodup := by
  unfold honL
  refine List.Nodup.cons ?_ ((List.nodup_finRange _).filter _)
  simp

section Tape

variable [SampleableType F]

/-! ## Uniform tapes -/

/-- KeyGen coins of a uniform tape: uniform (`true`) or absent (`false`). -/
def kgD : Bool → ProbComp (Option (Fin (d + 1) → KGC d F))
  | true => some <$> ($ᵗ (Fin (d + 1) → KGC d F))
  | false => pure none

/-- A uniform tape: KeyGen coins present iff `b`, and `L` uniform batches. -/
def tapeD (b : Bool) (L : ℕ) : ProbComp (TapeP d π F) := do
  let kg ← kgD (d := d) b
  let bs ← unifList (Fin (d + 1) → BC π F) L
  pure ⟨kg, bs⟩

/-- The tape distribution of `Frost.Fewer.ROM.Game` is the uniform tape with KeyGen coins. -/
theorem tapeDist_eq (L : ℕ) : tapeDist (d := d) (π := π) (F := F) L = tapeD true L := by
  simp [tapeDist, tapeD, kgD, bind_map_left]

/-- Whether KeyGen coins are left after a query. -/
def nxtB : (SpecP d π F G Ctx M).Domain → Bool → Bool
  | .inr .kg1, _ => false
  | _, b => b

/-- The number of batches left after a query. -/
def nxtL : (SpecP d π F G Ctx M).Domain → ℕ → ℕ
  | .inr .prep1, L => L - 1
  | _, L => L

end Tape

section Game

variable [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

/-- The runtime of the honest programs. -/
local notation "romI" => OracleSpec.romImpl (HSpec d π F G Ctx M)

/-- **One round, coins from a uniform function or fresh.** Running the participants of a
duplicate-free list, `h` on `real` and every other `i` on `coinP` with the coordinate `f i` of a
uniform function `f`, is running every participant on `real`, provided `real i` is `coinP i` on
fresh uniform coins. -/
theorem runAll_coin {β C : Type} [SampleableType C] [SampleableType (Fin (d + 1) → C)]
    (h : Fin (d + 1)) (dflt : β)
    (real : Fin (d + 1) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (coinP : Fin (d + 1) → C → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (β × HState d π F G M))
    (hcoin : ∀ i s c {γ : Type}
      (K : (β × HState d π F G M) × (HSpec d π F G Ctx M).QueryCache → ProbComp γ),
      (($ᵗ C : ProbComp C) >>= fun v => (simulateQ romI (coinP i v s)).run c >>= K) =ᵈ
        ((simulateQ romI (real i s)).run c >>= K)) :
    ∀ (l : List (Fin (d + 1))), l.Nodup → ∀ (hs : Fin (d + 1) → HState d π F G M) c {γ : Type}
      (K : ((Fin (d + 1) → β) × (Fin (d + 1) → HState d π F G M)) ×
        (HSpec d π F G Ctx M).QueryCache → ProbComp γ),
      (($ᵗ (Fin (d + 1) → C) : ProbComp _) >>= fun f =>
        (simulateQ romI (runAll dflt (fun i s => if i = h then real i s else coinP i (f i) s)
          l hs)).run c >>= K) =ᵈ
      ((simulateQ romI (runAll dflt real l hs)).run c >>= K) := by
  intro l
  induction l with
  | nil =>
    intro _ hs c γ K
    simp only [runAll, simulateQ_pure, StateT.run_pure, pure_bind]
    exact bind_const_evalDistEqT _ _
  | cons i l ih =>
    intro hnd hs c γ K
    rw [List.nodup_cons] at hnd
    simp only [runAll_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      bind_assoc, pure_bind]
    by_cases hi : i = h
    · subst hi
      simp only [↓reduceIte]
      refine (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun z => ih hnd.2 _ _ _
    · simp only [hi, ↓reduceIte]
      have hcg : ∀ (f : Fin (d + 1) → C) (v : C) hs',
          runAll dflt (fun j s => if j = h then real j s else coinP j (Function.update f i v j) s)
            l hs' = runAll dflt (fun j s => if j = h then real j s else coinP j (f j) s) l hs' :=
        fun f v hs' => runAll_congr _ _ _ _ (fun j hj => by
          funext s
          have hji : j ≠ i := fun e => hnd.1 (e ▸ hj)
          rw [Function.update_of_ne hji]) _
      refine (update_unif i _).symm.trans ?_
      simp only [Function.update_self, hcg]
      refine (EvalDistEq.bind_right _ fun v =>
        (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
          (EvalDistEq.bind_right _ fun z => ih hnd.2 _ _ _)).trans ?_
      exact hcoin i (hs i) c _

/-- A program run on the state carrying the cache. -/
theorem runProgP_run {σ α : Type} (p : σ → OracleComp (RSpec d π F G Ctx M) (α × σ))
    (st : (HSpec d π F G Ctx M).QueryCache × σ) :
    (runProgP p).run st = (do
      let z ← (simulateQ romI (p st.2)).run st.1
      pure (z.1.1, (z.2, z.1.2))) := rfl

variable [Field F] [AddCommGroup G] [Module F G] (S : Setup (d + 1) F G Ctx)

/-! ## Fresh coins of one participant -/

/-- KeyGen round 1 of `realProg` is `kgProgC` on fresh uniform coins. -/
theorem kg_coin (i : Fin (d + 1)) (s : HState d π F G M) (c : (HSpec d π F G Ctx M).QueryCache)
    {γ : Type}
    (K : (Round1Msg (d + 1) F G × HState d π F G M) × (HSpec d π F G Ctx M).QueryCache →
      ProbComp γ) :
    (($ᵗ (KGC d F) : ProbComp _) >>= fun v => (simulateQ romI (kgProgC S i v s)).run c >>= K) =ᵈ
      ((simulateQ romI (realProg S i .kg1 s)).run c >>= K) := by
  cases hr : s.ready
  · simp only [kgProgC, realProg, hr, Bool.false_eq_true, ↓reduceIte]
    rw [show kg1Prog S i s = (do let a ← samp _; let k ← samp F; kg1ProgC S i (a, k) s) from rfl]
    simp only [simulateQ_bind, StateT.run_bind, run_samp, bind_map_left, bind_assoc,
      SampleableType.uniformSample_prod_eq_bind, pure_bind]
    exact EvalDistEq.refl _
  · simp only [kgProgC, realProg, hr, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
    exact bind_const_evalDistEqT _ _

/-- Preprocessing round 1 of `realProg` is `prepProgC` on fresh uniform coins. -/
theorem prep_coin (i : Fin (d + 1)) (s : HState d π F G M) (c : (HSpec d π F G Ctx M).QueryCache)
    {γ : Type}
    (K : (F × HState d π F G M) × (HSpec d π F G Ctx M).QueryCache → ProbComp γ) :
    (($ᵗ (BC π F) : ProbComp _) >>= fun v => (simulateQ romI (prepProgC S v s)).run c >>= K) =ᵈ
      ((simulateQ romI (realProg S i .prep1 s)).run c >>= K) := by
  cases hr : s.ready
  · simp only [prepProgC, realProg, hr, Bool.false_eq_true, ↓reduceIte, simulateQ_pure,
      StateT.run_pure, pure_bind]
    exact bind_const_evalDistEqT _ _
  · simp only [prepProgC, realProg, hr, ↓reduceIte]
    rw [show prep1Prog S s = (do let r ← samp _; let k ← samp _; prep1ProgC S (r, k) s) from rfl]
    simp only [simulateQ_bind, StateT.run_bind, run_samp, bind_map_left, bind_assoc,
      SampleableType.uniformSample_prod_eq_bind, pure_bind]
    exact EvalDistEq.refl _

variable (H : Finset (Fin (d + 1))) (h : Fin (d + 1))

/-- **One step of the game, tape against lazy coins.** -/
theorem step_tape (t : (SpecP d π F G Ctx M).Domain) (c : (HSpec d π F G Ctx M).QueryCache)
    (hs : Fin (d + 1) → HState d π F G M) (b : Bool) (L : ℕ) {γ : Type}
    (Gk : (SpecP d π F G Ctx M).Range t → (HSpec d π F G Ctx M).QueryCache →
      (Fin (d + 1) → HState d π F G M) → TapeP d π F → ProbComp γ) :
    (tapeD b L >>= fun τ => (gameImplP (progT S H h) t).run (c, (hs, τ)) >>= fun z =>
        Gk z.1 z.2.1 z.2.2.1 z.2.2.2) =ᵈ
      ((gameImplP (progP S H h) t).run (c, hs) >>= fun z =>
        tapeD (nxtB t b) (nxtL t L) >>= fun τ => Gk z.1 z.2.1 z.2.2 τ) := by
  rcases t with x | x
  · simp only [gameImplP, QueryImpl.add_apply_inl, nxtB, nxtL, StateT.run, roImplP, bind_assoc,
      pure_bind]
    exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _
  · simp only [gameImplP, QueryImpl.add_apply_inr, runProgP_run, bind_assoc, pure_bind]
    cases x with
    | kg1 =>
      cases b
      · simp only [tapeD, kgD, progT, nxtB, nxtL, bind_assoc, pure_bind, simulateQ_map,
          StateT.run_map, bind_map_left]
        exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _
      · simp only [tapeD, kgD, progT, progP, progWith, nxtB, nxtL, bind_assoc, pure_bind,
          simulateQ_map, StateT.run_map, bind_map_left]
        exact (EvalDistEq.bind_right _ fun f =>
            EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
          (runAll_coin h dummyMsg (fun i s => realProg S i .kg1 s) (fun i v s => kgProgC S i v s)
            (fun i s c => kg_coin S i s c) _ (honL_nodup H h) hs c _)
    | prep1 =>
      cases L with
      | zero =>
        simp only [tapeD, unifList, progT, nxtB, nxtL, bind_assoc, pure_bind,
          simulateQ_map, StateT.run_map, bind_map_left]
        exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _
      | succ L =>
        simp only [tapeD, unifList, progT, progP, progWith, nxtB, nxtL, bind_assoc, pure_bind,
          simulateQ_map, StateT.run_map, bind_map_left, Nat.add_sub_cancel]
        refine (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans ?_
        refine (EvalDistEq.bind_right _ fun f =>
          (EvalDistEq.bind_right _ fun kg =>
              EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _).trans
            (EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _)).trans ?_
        exact runAll_coin h (0 : F) (fun i s => realProg S i .prep1 s)
          (fun _ v s => prepProgC S v s) (fun i s c => prep_coin S i s c) _ (honL_nodup H h) hs c _
    | _ =>
      simp only [progT, nxtB, nxtL, simulateQ_map, StateT.run_map, bind_map_left]
      exact EvalDistEq.bind_bind_swap (spec := unifSpec) _ _ _

/-! ## Every forger computation -/

/-- **Lazy coins against a uniform tape, for every forger computation**, from every cache and
honest state, with or without KeyGen coins on the tape, and for every number of batches. -/
theorem sim_tape {α : Type} (oa : OracleComp (SpecP d π F G Ctx M) α) :
    ∀ (c : (HSpec d π F G Ctx M).QueryCache) (hs : Fin (d + 1) → HState d π F G M) (b : Bool)
      (L : ℕ),
      (simulateQ (gameImplP (progP S H h)) oa).run' (c, hs) =ᵈ
        (tapeD b L >>= fun τ => (simulateQ (gameImplP (progT S H h)) oa).run' (c, (hs, τ))) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c hs b L
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact (bind_const_evalDistEqT _ _).symm
  | query_bind t k ih =>
    intro c hs b L
    simp only [StateT.run'_eq] at ih ⊢
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right _ fun (z : (SpecP d π F G Ctx M).Range t ×
      ((HSpec d π F G Ctx M).QueryCache × (Fin (d + 1) → HState d π F G M))) =>
        ih z.1 z.2.1 z.2.2 (nxtB t b) (nxtL t L)).trans ?_
    exact (step_tape S H h t c hs b L fun u c' hs' τ =>
      (fun x => x.1) <$> (simulateQ (gameImplP (progT S H h)) (k u)).run (c', (hs', τ))).symm

/-! ## The games -/

/-- **The game with lazy coins is the game on a uniform tape**, for every number `L` of batches
on the tape. -/
theorem realGameP_eq_tape (A : ForgerP d π F G Ctx M) (L : ℕ) :
    realGameP S H h A =ᵈ (tapeDist L >>= realGamePT S H h A) := by
  rw [tapeDist_eq]
  exact sim_tape S H h (A.run h) ∅ (fun _ => HState.init) true L

/-- `realGameP_eq_tape` as an equality of output measures. -/
theorem realGameP_evalDist_eq_tape (A : ForgerP d π F G Ctx M) (L : ℕ) :
    𝒟[realGameP S H h A] = 𝒟[tapeDist L >>= realGamePT S H h A] :=
  (realGameP_eq_tape S H h A L).evalDist_eq

/-- `realGameP_eq_tape` for the winning probability. -/
theorem realGameP_prEvent_eq_tape (A : ForgerP d π F G Ctx M) (L : ℕ) :
    Pr{let b ← realGameP S H h A}[b = true] =
      Pr{let b ← tapeDist L >>= realGamePT S H h A}[b = true] :=
  (realGameP_eq_tape S H h A L).prEvent_eq _

end Game

end Frost.Fewer.ROM
