import Frost.ROM.DLFinal
import Frost.ROM.QueryCount

/-!
  # The reduction's hash-query budget (R6)

  If every stage of the forger makes at most `qA` hash queries (`Forger.Bounded`), the
  reduction's body makes at most `qB A qA = nF * K + 1` external hash queries (`bodyB_bound`),
  where `nF = A.q (qA + 1) + qA + 2` bounds the queries of the run up to the forgery request and
  `K = (2 qA + 3)(2 d + 4)` bounds the external queries of any step of the reduction's game.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-! ## Bounded forgers and counting lemmas -/

/-- **A forger whose every stage makes at most `qA` hash queries.** -/
structure Forger.Bounded (qA : ℕ) : Prop where
  /-- KeyGen round 1. -/
  kg1 : ∀ hb, (A.kg1 hb).IsQueryBoundP (fun _ => True) qA
  /-- KeyGen round 2. -/
  kg2 : ∀ σ sh, (A.kg2 σ sh).IsQueryBoundP (fun _ => True) qA
  /-- A main step. -/
  next : ∀ σ r, (A.next σ r).IsQueryBoundP (fun _ => True) qA
  /-- Preprocessing round 1. -/
  prep1 : ∀ σ Kh, (A.prep1 σ Kh).IsQueryBoundP (fun _ => True) qA
  /-- Preprocessing round 2. -/
  prep2 : ∀ σ x, (A.prep2 σ x).IsQueryBoundP (fun _ => True) qA

/-- If every `f x` makes at most `c` queries satisfying `p`, then `L.allM f` makes at most
`L.length * c` of them. -/
theorem isQueryBoundP_allM {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    {β : Type} (f : β → OracleComp spec Bool) (c : ℕ) (hf : ∀ x, (f x).IsQueryBoundP p c) :
    ∀ L : List β, (L.allM f).IsQueryBoundP p (L.length * c)
  | [] => by simp
  | x :: L => by
    simp only [List.allM, List.length_cons]
    refine (isQueryBoundP_bind (m := L.length * c) (hf x) fun b _ => ?_).mono
      (by rw [Nat.succ_mul]; omega)
    cases b
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_allM f c hf L

theorem others_length_le : (others h).length ≤ d + 1 :=
  (List.length_filter_le _ _).trans (by simp)

/-- A check `f` run over the corrupted participants `others h` makes at most `(d + 1) * c`
queries satisfying `p`, if every `f x` makes at most `c`. -/
theorem isQueryBoundP_allM_others {ι : Type} {spec : OracleSpec ι} {p : ι → Prop}
    [DecidablePred p] (f : Fin (d + 1) → OracleComp spec Bool) (c : ℕ)
    (hf : ∀ x, (f x).IsQueryBoundP p c) : ((others h).allM f).IsQueryBoundP p ((d + 1) * c) :=
  (isQueryBoundP_allM f c hf _).mono (Nat.mul_le_mul_right _ (others_length_le h))

/-- A computation lifted to the left of a sum makes the same number of queries. -/
theorem isQueryBoundP_liftComp_left {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {α : Type} {p : ι₁ ⊕ ι₂ → Prop} [DecidablePred p] (oa : OracleComp spec₁ α) :
    ∀ n, oa.IsQueryBoundP (fun _ => True) n → (liftComp oa (spec₁ + spec₂)).IsQueryBoundP p n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; simp
  | query_bind t k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [ite_true, not_true_eq_false, false_or] at hn
    rw [liftComp_bind, liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr hn.1, fun u => ?_⟩
    split_ifs
    · exact ih u _ (hn.2 u)
    · exact (ih u _ (hn.2 u)).mono (Nat.sub_le _ _)

/-! ## Hash queries of the honest programs -/

omit [DecidableEq Ctx] [Inhabited F] in
/-- The honest programs make at most `2 d + 4` hash queries. -/
theorem progWith_bound (q : GQuery d π F G M) (s : HState d π F G M) :
    (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q s).IsQueryBoundP
      (fun t => t.isRight) (2 * d + 4) := by
  have hro : ∀ x : HDom d π F G Ctx M,
      (ro (π := π) (Ctx := Ctx) (M := M) x).IsQueryBoundP (fun t => t.isRight) 1 := fun x => by
    simp [ro]
  have hsamp : ∀ (α : Type) [SampleableType α],
      (samp (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) α).IsQueryBoundP
        (fun t => t.isRight) 0 := fun α _ => by
    unfold samp; rw [liftComp_eq_liftM]; exact isQueryBoundP_liftM_isRight _
  cases q with
  | kg1 =>
    simp only [progWith, realProg]
    split_ifs
    · simp
    · unfold kg1Prog
      exact (isQueryBoundP_bind (hsamp _) fun _ _ => isQueryBoundP_bind (hsamp _) fun _ _ =>
        isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  | kg2 bc =>
    simp only [progWith, realProg]
    split_ifs
    · simp
    · unfold kg2Prog
      refine (isQueryBoundP_bind (isQueryBoundP_allM_others h _ 1 fun l =>
        (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega))
        fun ok _ => ?_).mono (by nlinarith)
      split_ifs <;> exact isQueryBoundP_pure _ _ _
  | kg3 sh =>
    simp only [progWith, realProg]
    split_ifs
    · simp
    · simp [kg3Prog]
  | prep1 =>
    simp only [progWith]
    split_ifs
    · unfold simPrep1Prog
      exact (isQueryBoundP_bind (hsamp _) fun _ _ => isQueryBoundP_bind (hsamp _) fun _ _ =>
        isQueryBoundP_bind (hsamp _) fun _ _ => isQueryBoundP_bind (hro _) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by omega)
    · simp
  | prep2 Ks =>
    simp only [progWith, realProg]
    split_ifs
    · unfold prep2Prog
      split
      · simp
      · exact (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_bind (hro _) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by omega)
    · simp
  | prep3 LJ =>
    simp only [progWith, realProg]
    split_ifs
    · unfold prep3Prog
      split
      · simp
      · exact (isQueryBoundP_bind (isQueryBoundP_allM_others h _ 2 fun l =>
          (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_bind (hro _) fun _ _ =>
            isQueryBoundP_pure _ _ 0).mono (by omega)) fun _ _ =>
              isQueryBoundP_pure _ _ 0).mono (by nlinarith)
    · simp
  | sign1 m =>
    simp only [progWith, realProg]
    split_ifs
    · unfold sign1Prog
      split
      · simp
      · exact (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · simp
  | sign2 sid ρ =>
    simp only [progWith]
    split_ifs
    · unfold simSign2Prog
      split
      · simp
      · split_ifs
        · exact (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
        · simp
        · simp
    · simp
  | final m R z =>
    simp only [progWith, realProg, finalProg]
    split_ifs
    · exact (isQueryBoundP_bind (hro _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · simp

/-! ## Counting rules for bind and pure -/

/-- Query bounds add over bind: `n` queries in `oa` and `m` in every continuation give at most
`k` in `oa >>= ob`, for any `k ≥ n + m`. A form of `isQueryBoundP_bind` that composes without
`.mono`. -/
theorem qb_bind {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p] {α β : Type}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n m k : ℕ}
    (h1 : oa.IsQueryBoundP p n) (h2 : ∀ x, (ob x).IsQueryBoundP p m) (hk : n + m ≤ k) :
    (oa >>= ob).IsQueryBoundP p k :=
  (isQueryBoundP_bind h1 fun x _ => h2 x).mono hk

/-- `pure a` satisfies every query bound. -/
theorem qb_pure {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p] {α : Type}
    (a : α) (k : ℕ) : (pure a : OracleComp spec α).IsQueryBoundP p k :=
  isQueryBoundP_pure _ _ _

/-! ## External queries of the mirrored simulator's steps -/

/-- The external-query predicate. -/
abbrev XQ : (BX d π F G Ctx M).Domain → Prop := fun t => t.isRight

omit [Field F] [Module F G] [Inhabited F] [SampleableType F] in
theorem progStepB_bound {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) {n : ℕ}
    (hp : ∀ hs, (p hs).IsQueryBoundP (fun t => t.isRight) n) (st : XState d π F G Ctx M) :
    (progStepB p st).IsQueryBoundP XQ n :=
  qb_bind (isQueryBoundP_mirrorRom _ _ n (hp _) _) (fun _ => qb_pure _ 0) (by omega)

omit [Field F] [Module F G] [Inhabited F] [SampleableType F] in
theorem roB_bound (x : HDom d π F G Ctx M) (M' : (HSpec d π F G Ctx M).QueryCache) :
    ((simulateQ (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx)
      (M := M))) (ro (π := π) (Ctx := Ctx) (M := M) x)).run M').IsQueryBoundP XQ 1 :=
  isQueryBoundP_mirrorRom _ _ 1 (by simp [ro]) _

omit [Inhabited F] [SampleableType F] in
theorem sign1PB_bound (pt : G → M → Slot d F G → F → HDom d π F G Ctx M) (m : M)
    (st : XState d π F G Ctx M) : ((sign1PB S h pt m).run st).IsQueryBoundP XQ 1 := by
  change (sign1PB S h pt m st).IsQueryBoundP XQ _
  unfold sign1PB
  split_ifs
  · split
    · exact qb_pure _ _
    · exact qb_bind (roB_bound _ _) (fun _ => qb_pure _ 0) (by omega)
  · exact qb_pure _ _

omit [Inhabited F] in
/-- Each step of the mirrored simulator makes at most `2 d + 4` external hash queries. -/
theorem simImplB_bound (t : (Spec d π F G Ctx M).Domain) (st : XState d π F G Ctx M) :
    ((simImplB S h hg t).run st).IsQueryBoundP XQ (2 * d + 4) := by
  rcases t with x | q
  · rw [simImplB_inl_run]
    exact (progStepB_bound (n := 1) _ (fun hs => by simp [ro]) st).mono (by omega)
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      exact (sign1PB_bound S h _ m st).mono (by omega)
    · push Not at hq
      rw [simImplB_inr_run S h hg q hq]
      exact progStepB_bound _ (fun hs => progWith_bound S h q hs) st

/-! ## Segments of the run and the block computations -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem isQueryBoundP_gq_total (q : GQuery d π F G M) :
    (gq (Ctx := Ctx) q).IsQueryBoundP (fun _ => True) 1 := by
  simp [gq]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- The KeyGen segment `A.kgSeg` of a `qA`-bounded forger makes at most `qA + 2` queries: the
forger's hash queries and the two game queries. -/
theorem kgSeg_bound {qA : ℕ} (hA : A.Bounded qA) :
    A.kgSeg.IsQueryBoundP (fun _ => True) (qA + 2) := by
  classical
  unfold Forger.kgSeg
  exact qb_bind (isQueryBoundP_gq_total _) (fun hb =>
    qb_bind (isQueryBoundP_liftComp_left _ qA (hA.kg1 hb)) (fun p =>
      qb_bind (isQueryBoundP_gq_total _) (fun _ => qb_pure _ 0) (le_refl _)) (le_refl _))
    (by omega)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- A batch segment `A.prepSeg σ` of a `qA`-bounded forger makes at most `2 qA + 3` queries: the
hash queries of the forger's two stages and the three game queries. -/
theorem prepSeg_bound {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) :
    (A.prepSeg σ).IsQueryBoundP (fun _ => True) (2 * qA + 3) := by
  classical
  unfold Forger.prepSeg
  exact qb_bind (isQueryBoundP_gq_total _) (fun Kh =>
    qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep1 _ Kh)) (fun p =>
      qb_bind (isQueryBoundP_gq_total _) (fun LJh =>
        qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep2 _ LJh)) (fun p' =>
          qb_bind (isQueryBoundP_gq_total _) (fun _ => qb_pure _ 0) (le_refl _)) (le_refl _))
        (le_refl _)) (le_refl _)) (by omega)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- A random-oracle query `bro x` of a block computation is one hash query. -/
theorem bro_bound (x : HDom d π F G Ctx M) :
    (bro (π := π) (Ctx := Ctx) (M := M) x).IsQueryBoundP (fun t => t.isLeft) 1 := by
  simp [bro]

omit [DecidableEq F] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The KeyGen block computation `kgComp` of a `qA`-bounded forger makes at most `qA + (d + 1)`
hash queries: the forger's round 1, and one per verified proof. -/
theorem kgComp_bound {qA : ℕ} (hA : A.Bounded qA) (hb : Round1Msg (d + 1) F G) :
    (kgComp S h A hb).IsQueryBoundP (fun t => t.isLeft) (qA + (d + 1)) := by
  classical
  unfold kgComp kgVerify
  refine qb_bind (isQueryBoundP_liftComp_left _ qA (hA.kg1 hb)) (fun p =>
    qb_bind (isQueryBoundP_allM_others h _ 1 fun l =>
      qb_bind (bro_bound _) (fun _ => qb_pure _ 0) (le_refl _)) (fun _ => qb_pure _ 0)
      (by omega)) (le_refl _)

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The honest verification of the corrupted batches, `prepVerify`, makes at most `2 (d + 1)`
hash queries: two per corrupted participant. -/
theorem prepVerify_bound (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (Φ : F)
    (Ks : Fin (d + 1) → F) :
    (prepVerify (Ctx := Ctx) (M := M) S h LJ Φ Ks).IsQueryBoundP (fun t => t.isLeft)
      ((d + 1) * 2) := by
  classical
  exact isQueryBoundP_allM_others h _ 2 fun _ =>
      qb_bind (bro_bound _) (fun _ => qb_bind (bro_bound _) (fun _ => qb_pure _ 0) (le_refl _))
        (le_refl _)

omit [DecidableEq Ctx] [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The batch computation `prepCompP` of a `qA`-bounded forger makes at most `2 qA + 2 d + 4`
hash queries (its programming query is not counted). -/
theorem prepCompP_bound {qA : ℕ} (hA : A.Bounded qA) (σ : A.St) (hpub : Fin π → PubTuple G)
    (Kh : F) (μ : Fin π → F × F) :
    (prepCompP S h A σ hpub Kh μ).IsQueryBoundP (fun t => t.isLeft) (2 * qA + 2 * d + 4) := by
  classical
  rw [prepCompP_eq]
  refine qb_bind (qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep1 _ Kh)) (fun _ =>
      qb_bind (bro_bound _) (fun _ => qb_bind (bro_bound _) (fun _ => qb_pure _ 0) (le_refl _))
        (le_refl _)) (le_refl _)) (fun x =>
    qb_bind (n := 0) (by simp [bprog]) (fun fr =>
      qb_bind (isQueryBoundP_liftComp_left _ qA (hA.prep2 _ _)) (fun _ =>
        qb_bind (prepVerify_bound S h _ _ _) (fun _ => qb_pure _ 0) (le_refl _))
        (le_refl _)) (le_refl _)) (by nlinarith)

/-! ## The per-step budget of the reduction's game -/

/-- The per-step external-query budget of the reduction's game. -/
def stepK (qA : ℕ) : ℕ := (2 * qA + 3) * (2 * d + 4)

omit [Field F] [AddCommGroup G] [Module F G] [Inhabited F] [DecidableEq F] [DecidableEq G]
  [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem liftX_bind {α β : Type} (oa : ProbComp α) {f : α → MB d π F G Ctx M β} {k : ℕ}
    (hf : ∀ x, (f x).IsQueryBoundP XQ k) :
    (liftComp oa (BX d π F G Ctx M) >>= f).IsQueryBoundP XQ k := by
  classical
  exact qb_bind (n := 0) (isQueryBoundP_liftComp_X _) hf (by omega)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem wrapB_bound {α : Type} (m : StateT (XState d π F G Ctx M) (MB d π F G Ctx M) α) {n : ℕ}
    (hm : ∀ x, (m.run x).IsQueryBoundP XQ n) (st : EState d π F G Ctx M) :
    ((liftExtB (liftAuxB m)).run st).IsQueryBoundP XQ n :=
  qb_bind (k := n) (qb_bind (k := n) (hm _) (fun _ => qb_pure _ 0) (by omega))
    (fun _ => qb_pure _ 0) (by omega)

/-- **Each step of the reduction's game makes at most `stepK qA` external hash queries.** -/
theorem extImplWB_bound {qA : ℕ} (hA : A.Bounded qA) (pk : G)
    (t : (SpecB d π F G Ctx M A.St).Domain) (st : EState d π F G Ctx M) :
    ((extImplWB S h hg A Q N pk t).run st).IsQueryBoundP XQ (stepK (d := d) qA) := by
  have hK1 : 2 * d + 4 ≤ stepK (d := d) qA := by unfold stepK; nlinarith
  have hseg : ∀ {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α) (n : ℕ),
      oa.IsQueryBoundP (fun _ => True) n → ∀ x,
        ((simulateQ (simImplB S h hg) oa).run x).IsQueryBoundP XQ (n * (2 * d + 4)) :=
    fun oa n hn x => isQueryBoundP_simulateQ_run_uniform _ _ _ (simImplB_bound S h hg) oa n hn x
  rcases t with x | q | (_ | σ)
  · exact (wrapB_bound _ (fun y => simImplB_bound S h hg (.inl x) y) st).mono hK1
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change (do
          let w ← (sign1PB S h _ m).run st.1.1
          pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))).IsQueryBoundP _ _
      exact qb_bind (n := 1) (sign1PB_bound S h _ m st.1.1) (fun _ => qb_pure _ 0)
        (by unfold stepK; nlinarith)
    · push Not at hq
      have eB : extImplWB S h hg A Q N pk (.inr (.inl q)) =
          if Standalone q then failExtB (liftExtB (liftAuxB (simImplB S h hg (.inr q))))
          else liftExtB (liftAuxB (simImplB S h hg (.inr q))) := by
        cases q <;> first | exact absurd rfl (hq _) | rfl
      rw [eB]
      split_ifs
      · exact qb_bind ((wrapB_bound _ (fun y => simImplB_bound S h hg (.inr q) y) st).mono hK1)
          (fun _ => qb_pure _ 0) (by omega)
      · exact (wrapB_bound _ (fun y => simImplB_bound S h hg (.inr q) y) st).mono hK1
  · change IsQueryBoundP (if st.1.1.1.2.ready then
        (liftExtB (liftAuxB (simulateQ (simImplB S h hg) A.kgSeg))).run st
        else extKGB S h A Q N pk st) XQ _
    split_ifs
    · exact (wrapB_bound _ (fun y => hseg _ _ (kgSeg_bound A hA) y) st).mono
        (by unfold stepK; nlinarith)
    · unfold extKGB kgFromViewB kgExtract0B
      refine liftX_bind _ fun v => ?_
      refine qb_bind (qb_bind (n := qA + (d + 1)) ?_ (fun z =>
        qb_bind (n := 0) (isQueryBoundP_liftComp_X _) (fun _ => qb_pure _ 0) (le_refl _))
        (le_refl _)) (fun _ => qb_pure _ 0) (by unfold stepK; nlinarith)
      rw [map_eq_bind_pure_comp]
      exact qb_bind (isQueryBoundP_seedROM _ _ _ (kgComp_bound S h A hA _) _)
        (fun _ => qb_pure _ 0) (by omega)
  · change IsQueryBoundP (if st.1.1.1.2.ready then extPrep0B S h A Q N σ st
        else (liftExtB (liftAuxB (simulateQ (simImplB S h hg) (A.prepSeg σ)))).run st) XQ _
    split_ifs
    · unfold extPrep0B prepExtract0B
      refine liftX_bind _ fun _ =>
        liftX_bind _ fun _ => liftX_bind _ fun _ => liftX_bind _ fun _ => ?_
      refine qb_bind (qb_bind (n := 2 * qA + 2 * d + 4) ?_ (fun z =>
        qb_bind (n := 0) (isQueryBoundP_liftComp_X _) (fun _ => qb_pure _ 0) (le_refl _))
        (le_refl _)) (fun _ => qb_pure _ 0) (by unfold stepK; nlinarith)
      rw [map_eq_bind_pure_comp]
      exact qb_bind (isQueryBoundP_seedROM _ _ _ (prepCompP_bound S h A hA _ _ _ _) _)
        (fun _ => qb_pure _ 0) (by omega)
    · exact (wrapB_bound _ (fun y => hseg _ _ (prepSeg_bound A hA σ) y) st).mono le_rfl

/-! ## Queries of the run up to the forgery request -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- A game query of the block form, `gqB A q`, is one query. -/
theorem isQueryBoundP_gqB_total (q : GQuery d π F G M) :
    (gqB (Ctx := Ctx) A q).IsQueryBoundP (fun _ => True) 1 := by
  simp [gqB]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
/-- A block query `bq A b` is one query. -/
theorem isQueryBoundP_bq_total (b : BQuery A.St) :
    (bq (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) A b).IsQueryBoundP
      (fun _ => True) 1 := by
  simp [bq]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in open scoped Classical in
theorem loopF_bound {qA : ℕ} (hA : A.Bounded qA) :
    ∀ (k : ℕ) (σ : A.St) (r : Resp F),
      (A.loopF k σ r).IsQueryBoundP (fun _ => True) (k * (qA + 1))
  | 0, σ, r => by simp [Forger.loopF]
  | k + 1, σ, r => by
    simp only [Forger.loopF]
    refine qb_bind (isQueryBoundP_liftComp_left _ qA (hA.next σ r)) (fun p => ?_)
      (m := k * (qA + 1) + 1) (by rw [Nat.succ_mul]; omega)
    rcases p with ⟨σ', req⟩
    cases req with
    | prep =>
      exact qb_bind (isQueryBoundP_bq_total A _) (fun _ => loopF_bound hA k _ _) (by omega)
    | sign1 m =>
      exact qb_bind (isQueryBoundP_gqB_total A _) (fun _ => loopF_bound hA k _ _) (by omega)
    | sign2 sid ρ =>
      exact qb_bind (isQueryBoundP_gqB_total A _) (fun _ => loopF_bound hA k _ _) (by omega)
    | forge m R z => exact qb_pure _ _

/-- The number of queries of the run up to the forgery request. -/
def nF (qA : ℕ) : ℕ := A.q * (qA + 1) + qA + 2

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem toCompF_bound {qA : ℕ} (hA : A.Bounded qA) :
    A.toCompF.IsQueryBoundP (fun _ => True) (nF A qA) := by
  classical
  unfold Forger.toCompF nF
  refine qb_bind (isQueryBoundP_bq_total A _) (fun p => ?_) (m := A.q * (qA + 1) + qA + 1)
    (by omega)
  rcases p with ⟨σ, sh?⟩
  cases sh? with
  | none => exact qb_pure _ _
  | some sh =>
    simp only [Forger.restF]
    refine qb_bind (isQueryBoundP_liftComp_left _ qA (hA.kg2 σ sh)) (fun p =>
      qb_bind (isQueryBoundP_gqB_total A _) (fun ok => ?_) (m := A.q * (qA + 1)) (le_refl _))
      (by omega)
    split_ifs
    · exact loopF_bound A hA _ _ _
    · exact qb_pure _ _

/-! ## The reduction's budget and the DL bound -/

/-- **The reduction's hash-query budget.** -/
def qB (qA : ℕ) : ℕ := nF A qA * stepK (d := d) qA + 1

omit [Module F G] [Inhabited F] [SampleableType F] in
theorem convB_bound (o : Option (M × G × F)) (st : EState d π F G Ctx M) :
    (convB h o st).IsQueryBoundP XQ 1 := by
  unfold convB
  split
  · exact qb_pure _ _
  · split_ifs
    · exact qb_bind (roB_bound _ _) (fun _ => qb_pure _ 0) (by omega)
    · exact qb_pure _ _

theorem bodyB_bound {qA : ℕ} (hA : A.Bounded qA) (pk : G) :
    (bodyB S h hg A Q N pk).IsQueryBoundP (fun t => t.isRight) (qB A (d := d) qA) := by
  unfold bodyB qB
  exact qb_bind (isQueryBoundP_simulateQ_run_uniform _ _ _ (extImplWB_bound S h hg A Q N hA pk)
    _ _ (toCompF_bound A hA) _) (fun q => convB_bound h q.1 q.2) (le_refl _)

/-- **The DL reduction** (KG20 Theorem 1, final step), for a forger whose stages make at most
`qA` hash queries: with `ε` the forger's probability of winning the `ω`-game without extraction
failure and `q = qB A qA`, the named solver computes discrete logarithms with probability at
least `ε (ε / (q + 1) - 1/|F|)`. -/
theorem W_dlog_bounded [Fintype F] [SampleableType G]
    (hgb : Function.Bijective (· • S.g : F → G)) {qA : ℕ} (hA : A.Bounded qA) :
    let eps := Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.1 = true ∧ z.2.2.fail = false]
    eps * (eps / ((qB A (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB S h hg A Q N))
          (qB A (d := d) qA)))}[x = true] :=
  W_dlog S h hg A Q N hgb (bodyB_bound S h hg A Q N hA)

end Frost.ROM.Interactive
