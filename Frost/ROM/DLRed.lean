import Frost.ROM.DLKeyGen
import Frost.ROM.Couple

/-!
  # The DL reduction's game: the simulated game with the forger's oracle mirrored (R6)

  The reduction runs the `ω`-game (`extImplW`) with every random-oracle answer taken from a
  **mirror** of the answers seen so far; a miss is sent to the Schnorr game's oracle at `embS x`.
  This file defines the mirrored handlers and couples each with the game's handler (`Couple`),
  keeping the invariant `JX`: every external answer is mirrored, and every mirror entry at a
  signature-challenge point of an unsigned message is the external answer.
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

/-- The Schnorr hash point of a game point: `H₂(R, Y, m)` is the Schnorr point of message
`(0, Y, m)` with commitment `R`; every other point `x` is `(x, 0)`. -/
def embS : HDom d π F G Ctx M → HDom d π F G Ctx M × G
  | .two R Y m => (.two 0 Y m, R)
  | x => (x, 0)

omit [Field F] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
/-- `embS` is injective: distinct game points are sent to distinct Schnorr points. The mirror and
seed rules (`Couple.mirror`, `Couple.seed`) need this. -/
theorem embS_injective :
    Function.Injective (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [embS]

/-- The external oracles of the reduction. -/
abbrev BX (d π : ℕ) (F G Ctx M : Type) := XSpec (HDom d π F G Ctx M × G) F

/-- The reduction's monad. -/
abbrev MB (d π : ℕ) (F G Ctx M : Type) := OracleComp (BX d π F G Ctx M)

/-- Points that may hold a programmed answer: everything but the signature challenges of
unsigned messages. -/
def SignedOK (sg : List M) : HDom d π F G Ctx M → Prop
  | .two _ _ m => m ∈ sg
  | _ => True

instance (sg : List M) : DecidablePred
    (SignedOK (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) sg) :=
  fun x => by cases x <;> simp only [SignedOK] <;> infer_instance

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem signedOK_mono {sg sg' : List M} (hs : sg ⊆ sg') (x : HDom d π F G Ctx M) :
    SignedOK sg x → SignedOK sg' x := by
  cases x <;> simp only [SignedOK] <;> first | exact fun h => hs h | exact id

/-- The reduction's invariant on a game state. -/
def JX (st : XState d π F G Ctx M) (Sc : (HDom d π F G Ctx M × G →ₒ F).QueryCache) : Prop :=
  JInv embS (SignedOK st.1.2.signed) st.1.1 Sc

/-! ## Mirrored programs and the mirrored simulator -/

/-- An honest program run with the mirrored oracle. -/
def runProgB {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M)) :
    StateT (GState d π F G Ctx M) (MB d π F G Ctx M) α := fun st => do
  let z ← (simulateQ
      (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)))
      (p st.2)).run st.1
  pure (z.1.1, (z.2, z.1.2))

/-- The forger's hash queries, mirrored. -/
def roImplB : QueryImpl (HSpec d π F G Ctx M) (StateT (GState d π F G Ctx M) (MB d π F G Ctx M)) :=
  fun x st => do
    let z ← (simulateQ
        (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)))
        (ro (π := π) (Ctx := Ctx) (M := M) x)).run st.1
    pure (z.1, (z.2, st.2))

/-- The game handler of a family of programs, mirrored. -/
def gameImplB (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M)) :
    QueryImpl (Spec d π F G Ctx M) (StateT (GState d π F G Ctx M) (MB d π F G Ctx M)) :=
  (roImplB (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) + fun x => runProgB (prog x)

/-- Signing round 1 programming the session point `pt Y m sl hρ` (generic form). -/
noncomputable def sign1P (pt : G → M → Slot d F G → F → HDom d π F G Ctx M) (m : M) :
    StateT (XState d π F G Ctx M) ProbComp (Option F) := fun st =>
  if st.1.2.ready then
    match st.1.2.slots[st.1.2.next]? with
    | none => pure (none, st)
    | some sl => do
      let z ← (simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M))
        (ro (π := π) (Ctx := Ctx) (M := M) (.rho m (commitList sl.pub)))).run st.1.1
      let x := pt st.1.2.Y m sl z.1
      let col := decide (Collides z.2 st.2 x)
      pure (some (sl.sec.a + sl.sec.b * z.1),
        (((if col then z.2 else z.2.cacheQuery x (sl.sec.cbar / lam S h)), { st.1.2 with
          next := st.1.2.next + 1
          sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
          signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
  else pure (none, st)

/-- Its mirrored version. -/
noncomputable def sign1PB (pt : G → M → Slot d F G → F → HDom d π F G Ctx M) (m : M) :
    StateT (XState d π F G Ctx M) (MB d π F G Ctx M) (Option F) := fun st =>
  if st.1.2.ready then
    match st.1.2.slots[st.1.2.next]? with
    | none => pure (none, st)
    | some sl => do
      let z ← (simulateQ
          (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)))
        (ro (π := π) (Ctx := Ctx) (M := M) (.rho m (commitList sl.pub)))).run st.1.1
      let x := pt st.1.2.Y m sl z.1
      let col := decide (Collides z.2 st.2 x)
      pure (some (sl.sec.a + sl.sec.b * z.1),
        (((if col then z.2 else z.2.cacheQuery x (sl.sec.cbar / lam S h)), { st.1.2 with
          next := st.1.2.next + 1
          sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
          signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
  else pure (none, st)

/-- The analysis-game handler, mirrored. -/
noncomputable def hybridImplB (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) (MB d π F G Ctx M) (Option F)) :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) (MB d π F G Ctx M)) := fun t =>
  match t with
  | .inr (.sign1 m) => sign1 m
  | t => fun st => do
    let z ← (gameImplB prog t).run st.1
    pure (z.1, (z.2, st.2))

/-- **The simulator, mirrored.** -/
noncomputable def simImplB :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) (MB d π F G Ctx M)) :=
  hybridImplB (progWith S h (simPrep1Prog S) (simSign2Prog S h))
    (sign1PB S h (fun Y m sl hρ => sessPt S h hg Y m sl hρ))

/-! ## Frame facts of the honest programs -/

/-- A property that holds for every outcome of every continuation `f a` holds for every outcome
of `oa >>= f`. -/
theorem allSupp_bind {ι : Type} {spec : OracleSpec ι} {α β : Type} {oa : OracleComp spec α}
    {f : α → OracleComp spec β} {P : β → Prop} (h : ∀ a, ∀ z ∈ support (f a), P z) :
    ∀ z ∈ support (oa >>= f), P z := by
  intro z hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨a, -, hz⟩ := hz
  exact h a z hz

/-- A property of `a` holds for every outcome of `pure a`. -/
theorem allSupp_pure {ι : Type} {spec : OracleSpec ι} {α : Type} {a : α} {P : α → Prop}
    (h : P a) : ∀ z ∈ support (pure a : OracleComp spec α), P z := by
  intro z hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h

/-- KeyGen's key relation: once ready, `Y` is the sum of the broadcast constant terms. -/
def KInv (s : HState d π F G M) : Prop := s.ready = true → s.Y = ∑ l, (s.bcast l).commitment 0

/-- The KeyGen steps that may rewrite the broadcasts. -/
def KG12 : GQuery d π F G M → Prop
  | .kg1 | .kg2 _ => True
  | _ => False

/-- What an honest step keeps. -/
def HFrame (q : GQuery d π F G M) (s s' : HState d π F G M) : Prop :=
  s.signed ⊆ s'.signed ∧ (KInv s → KInv s') ∧ (¬KG12 q → s'.bcast = s.bcast)

omit [Field F] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem frame_same (q : GQuery d π F G M) {s s' : HState d π F G M} (h1 : s'.signed = s.signed)
    (h2 : s'.ready = s.ready) (h3 : s'.Y = s.Y) (h4 : s'.bcast = s.bcast) : HFrame q s s' :=
  ⟨by rw [h1], fun hk hr => by rw [h3, h4]; exact hk (h2 ▸ hr), fun _ => h4⟩

omit [DecidableEq Ctx] [Inhabited F] in
/-- Every honest program of the simulator is an `HFrame` step: the signed messages only grow, the
key relation `KInv` is kept, and only `kg1` and `kg2` change the broadcasts. -/
theorem progWith_frame (q : GQuery d π F G M) (s : HState d π F G M) :
    ∀ z ∈ support (progWith (Ctx := Ctx) S h (simPrep1Prog S) (simSign2Prog S h) q s),
      HFrame q s z.2 := by
  have same : ∀ q' : GQuery d π F G M, HFrame q' s s := fun q' => frame_same q' rfl rfl rfl rfl
  cases q with
  | kg1 =>
    simp only [progWith, realProg]
    split_ifs with hr
    · exact allSupp_pure (same _)
    · unfold kg1Prog
      apply allSupp_bind; intro a
      apply allSupp_bind; intro k
      apply allSupp_bind; intro c
      apply allSupp_pure
      exact ⟨fun _ h => h, fun _ h' => absurd h' (by simpa using hr), fun h' => absurd trivial h'⟩
  | kg2 bc =>
    simp only [progWith, realProg]
    split_ifs with hr
    · exact allSupp_pure (same _)
    · unfold kg2Prog
      apply allSupp_bind; intro ok
      split_ifs
      · refine allSupp_pure ⟨fun _ h => h, fun _ h' => absurd h' (by simpa using hr),
          fun h' => absurd trivial h'⟩
      · exact allSupp_pure (same _)
  | kg3 sh =>
    simp only [progWith, realProg]
    split_ifs with hr
    · exact allSupp_pure (same _)
    · unfold kg3Prog
      refine allSupp_pure ⟨?_, fun hk => ?_, fun _ => ?_⟩
      · split_ifs <;> exact fun _ h => h
      · split_ifs
        · exact fun _ => rfl
        · exact hk
      · split_ifs <;> rfl
  | prep1 =>
    simp only [progWith]
    split_ifs
    · unfold simPrep1Prog
      apply allSupp_bind; intro _
      apply allSupp_bind; intro _
      apply allSupp_bind; intro _
      apply allSupp_bind; intro _
      apply allSupp_pure
      exact frame_same _ rfl rfl rfl rfl
    · exact allSupp_pure (same _)
  | prep2 Ks =>
    simp only [progWith, realProg]
    split_ifs
    · unfold prep2Prog
      split
      · exact allSupp_pure (same _)
      · apply allSupp_bind; intro _
        apply allSupp_bind; intro _
        apply allSupp_pure
        exact frame_same _ rfl rfl rfl rfl
    · exact allSupp_pure (same _)
  | prep3 LJ =>
    simp only [progWith, realProg]
    split_ifs
    · unfold prep3Prog
      split
      · exact allSupp_pure (same _)
      · apply allSupp_bind; intro _
        apply allSupp_pure
        exact frame_same _ rfl rfl rfl rfl
    · exact allSupp_pure (same _)
  | sign1 m =>
    simp only [progWith, realProg]
    split_ifs
    · unfold sign1Prog
      split
      · exact allSupp_pure (same _)
      · apply allSupp_bind; intro _
        apply allSupp_pure
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun hk => hk, fun _ => rfl⟩
    · exact allSupp_pure (same _)
  | sign2 sid ρ =>
    simp only [progWith]
    split_ifs
    · unfold simSign2Prog
      split
      · exact allSupp_pure (same _)
      · split_ifs
        · apply allSupp_bind; intro _
          apply allSupp_pure
          exact frame_same _ rfl rfl rfl rfl
        · exact allSupp_pure (frame_same _ rfl rfl rfl rfl)
        · exact allSupp_pure (same _)
    · exact allSupp_pure (same _)
  | final m R z =>
    simp only [progWith, realProg, finalProg]
    split_ifs
    · apply allSupp_bind; intro _
      apply allSupp_pure
      exact same _
    · exact allSupp_pure (same _)

/-! ## Coupling the mirrored simulator -/

/-- `progStep`, mirrored. -/
def progStepB {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (st : XState d π F G Ctx M) : MB d π F G Ctx M (α × XState d π F G Ctx M) := do
  let z ← (simulateQ (mirrorRom (R := F) (embS (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx)
    (M := M))) (p st.1.2)).run st.1.1
  pure (z.1.1, ((z.2, z.1.2), st.2))

omit [Field F] [Module F G] [Inhabited F] in
theorem progStep_couple {α : Type}
    (p : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (α × HState d π F G M))
    (hp : ∀ hs, ∀ z ∈ support (p hs), hs.signed ⊆ z.2.signed) (st : XState d π F G Ctx M) :
    Couple (progStepB p st) (progStep p st) (JX st) (fun q Sc => JX q.2 Sc) := by
  refine Couple.bind (mid := fun z Sc => (JInv embS (SignedOK st.1.2.signed) z.2 Sc ∧ True) ∧
      z ∈ support ((simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) (p st.1.2)).run st.1.1))
    ((Couple.mirror embS_injective (p st.1.2) st.1.1 (SignedOK st.1.2.signed)
      (Q := fun _ => True) (fun _ _ _ _ => trivial)).and_support.mono
      (fun Sc hS => ⟨hS, trivial⟩) (fun _ _ h => h)) fun z => Couple.pure' _ fun Sc hS => ?_
  have hz := mem_support_of_mem_support_simulateQ_run _ _ _ hS.2
  exact hS.1.1.mono_P (signedOK_mono (hp _ _ hz))

omit [Inhabited F] in
/-- On a hash query `x`, the mirrored simulator is `progStepB` of the one-query program `ro x`. -/
theorem simImplB_inl_run (x : HDom d π F G Ctx M) (st : XState d π F G Ctx M) :
    (simImplB S h hg (.inl x)).run st = progStepB (fun hs => (fun v => (v, hs)) <$> ro x) st := by
  change (do
    let z ← (roImplB (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M) x).run st.1
    pure (z.1, (z.2, st.2))) = _
  simp only [progStepB, simulateQ_map, StateT.run_map, bind_map_left]
  change ((roImplB x st.1) >>= _) = _
  simp [roImplB]

omit [Inhabited F] in
/-- On an honest step `q` other than signing round 1, the mirrored simulator is `progStepB` of the
simulator's program for `q`. -/
theorem simImplB_inr_run (q : GQuery d π F G M) (hq : ∀ m, q ≠ .sign1 m)
    (st : XState d π F G Ctx M) :
    (simImplB S h hg (.inr q)).run st =
      progStepB (progWith S h (simPrep1Prog S) (simSign2Prog S h) q) st := by
  have key : (simImplB S h hg (.inr q)).run st = (do
      let z ← (runProgB (progWith S h (simPrep1Prog S) (simSign2Prog S h) q)).run st.1
      pure (z.1, (z.2, st.2))) := by
    cases q <;> first | exact absurd rfl (hq _) | rfl
  rw [key]
  simp [runProgB, progStepB, StateT.run]

omit [Inhabited F] in
theorem sign1P_couple (pt : G → M → Slot d F G → F → HDom d π F G Ctx M)
    (hpt : ∀ Y m sl hρ (sg : List M), SignedOK (m :: sg) (pt Y m sl hρ)) (m : M)
    (st : XState d π F G Ctx M) :
    Couple ((sign1PB S h pt m).run st) ((sign1P S h pt m).run st) (JX st)
        (fun q Sc => JX q.2 Sc) := by
  change Couple (sign1PB S h pt m st) (sign1P S h pt m st) _ _
  unfold sign1PB sign1P
  split_ifs
  · split
    · exact Couple.pure' _ fun Sc hS => hS
    · rename_i sl _
      refine Couple.bind ((Couple.mirror embS_injective _ st.1.1 (SignedOK st.1.2.signed)
        (Q := fun _ => True) (fun _ _ _ _ => trivial)).mono (fun Sc hS => ⟨hS, trivial⟩)
        (fun _ _ h => h)) fun z => Couple.pure' _ fun Sc hS => ?_
      have h1 : JInv embS (SignedOK (m :: st.1.2.signed)) z.2 Sc :=
        hS.1.mono_P (signedOK_mono (List.subset_cons_self _ _))
      change JInv embS (SignedOK (m :: st.1.2.signed)) _ Sc
      split_ifs
      · exact h1
      · exact h1.cacheQuery (hpt _ _ _ _ _) _
  · exact Couple.pure' _ fun Sc hS => hS

omit [Inhabited F] in
/-- The simulator's signing round 1, `progSign1`, is the generic `sign1P` with the session point
`sessPt`. -/
theorem progSign1_eq_sign1P (m : M) :
    progSign1 (π := π) (Ctx := Ctx) S h hg m =
        sign1P S h (fun Y m sl hρ => sessPt S h hg Y m sl hρ) m := by
  funext st
  simp only [progSign1, sign1With, sign1P, simulateQ_romImpl_ro]
  split_ifs
  · rcases st.1.2.slots[st.1.2.next]? with _ | sl
    · rfl
    · simp only
      refine bind_congr fun z => ?_
      split_ifs <;> simp
  · rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem sessPt_signedOK (Y : G) (m : M) (sl : Slot d F G) (hρ : F) (sg : List M) :
    SignedOK (m :: sg) (sessPt (π := π) (Ctx := Ctx) S h hg Y m sl hρ) := by
  simp [sessPt, SignedOK]

omit [Inhabited F] in
/-- **Each step of the mirrored simulator is coupled to the simulator's step.** -/
theorem simImplB_couple (t : (Spec d π F G Ctx M).Domain) (st : XState d π F G Ctx M) :
    Couple ((simImplB S h hg t).run st) ((simImpl S h hg t).run st) (JX st)
      (fun q Sc => JX q.2 Sc) := by
  rcases t with x | q
  · rw [simImplB_inl_run, simImpl, hybridImpl_run_inl]
    refine progStep_couple _ (fun hs z hz => ?_) st
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    exact fun _ h => h
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change Couple ((sign1PB S h _ m).run st) ((progSign1 S h hg m).run st) _ _
      rw [progSign1_eq_sign1P]
      exact sign1P_couple S h _ (sessPt_signedOK S h hg) m st
    · push Not at hq
      rw [simImplB_inr_run S h hg q hq, simImpl, hybridImpl_run_inr _ _ q hq]
      exact progStep_couple _ (fun hs z hz => (progWith_frame S h q hs z hz).1) st

/-! ## The mirrored extraction game -/

/-- The invariant on extraction-game states. -/
def JE (st : EState d π F G Ctx M) (Sc : (HDom d π F G Ctx M × G →ₒ F).QueryCache) : Prop :=
  JX st.1.1 Sc

/-- `liftAux`, mirrored. -/
def liftAuxB {α : Type} (m : StateT (XState d π F G Ctx M) (MB d π F G Ctx M) α) :
    StateT (PState d π F G Ctx M) (MB d π F G Ctx M) α := fun st => do
  let z ← m.run st.1
  pure (z.1, (z.2, ⟨st.2.badP, st.2.steps + 1⟩))

/-- `liftExt`, mirrored. -/
def liftExtB {α : Type} (m : StateT (PState d π F G Ctx M) (MB d π F G Ctx M) α) :
    StateT (EState d π F G Ctx M) (MB d π F G Ctx M) α := fun st => do
  let z ← m.run st.1
  pure (z.1, (z.2, st.2))

/-- `failExt`, mirrored. -/
def failExtB {α : Type} (m : StateT (EState d π F G Ctx M) (MB d π F G Ctx M) α) :
    StateT (EState d π F G Ctx M) (MB d π F G Ctx M) α := fun st => do
  let z ← m.run st
  pure (z.1, (z.2.1, { z.2.2 with fail := true }))

omit [Field F] [Module F G] [Inhabited F] in
theorem couple_wrap {α : Type} {mB : StateT (XState d π F G Ctx M) (MB d π F G Ctx M) α}
    {mA : StateT (XState d π F G Ctx M) ProbComp α} (st : EState d π F G Ctx M)
    (hm : Couple (mB.run st.1.1) (mA.run st.1.1) (JX st.1.1) (fun q Sc => JX q.2 Sc)) :
    Couple ((liftExtB (liftAuxB mB)).run st) ((liftExt (liftAux mA)).run st) (JE st)
      (fun q Sc => JE q.2 Sc) :=
  Couple.bind (Couple.bind hm fun _ => Couple.pure' _ fun _ h => h) fun _ =>
    Couple.pure' _ fun _ h => h

omit [Field F] [Module F G] [Inhabited F] in
theorem couple_fail {α : Type} {mB : StateT (EState d π F G Ctx M) (MB d π F G Ctx M) α}
    {mA : StateT (EState d π F G Ctx M) ProbComp α} (st : EState d π F G Ctx M)
    (hm : Couple (mB.run st) (mA.run st) (JE st) (fun q Sc => JE q.2 Sc)) :
    Couple ((failExtB mB).run st) ((failExt mA).run st) (JE st) (fun q Sc => JE q.2 Sc) :=
  Couple.bind hm fun _ => Couple.pure' _ fun _ h => h

/-- KeyGen extraction with the main run mirrored (the reruns are private). -/
noncomputable def kgExtract0B (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G) :
    MB d π F G Ctx M (Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)) := do
  let z ← seedObs <$> (simulateQ (seedROM (R := F) (embS (d := d) (π := π) (F := F) (G := G)
    (Ctx := Ctx) (M := M))) (kgComp S h A hb)).run (c₁, [], [])
  let es ← liftComp (kgRewind S h A c₁ hb Q N (logVals z) z) (BX d π F G Ctx M)
  pure (z, kgSecrets S h A z es)

/-- The KeyGen block from the honest view, for the honest key `pk`. -/
noncomputable def kgFromViewP (st : EState d π F G Ctx M) (pk : G) (v : Frost.DKG.Sim.View d F G) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let msg : Round1Msg (d + 1) F G := ⟨v.1, ⟨v.2.2.1, v.2.2.2.2⟩⟩
  let c₁ := st.1.1.1.1.cacheQuery (.kg h S.ctx pk v.2.2.1) v.2.2.2.1
  let r ← kgExtract0 S h A c₁ msg Q N
  pure (kgFinishW h A st (forgetH (kgHs st.1.1.1.2 (fun _ => 0) msg)) (Fin.insertNth h 0 v.2.1) r)

/-- Its mirrored version. -/
noncomputable def kgFromViewB (st : EState d π F G Ctx M) (pk : G) (v : Frost.DKG.Sim.View d F G) :
    MB d π F G Ctx M ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let msg : Round1Msg (d + 1) F G := ⟨v.1, ⟨v.2.2.1, v.2.2.2.2⟩⟩
  let c₁ := st.1.1.1.1.cacheQuery (.kg h S.ctx pk v.2.2.1) v.2.2.2.1
  let r ← kgExtract0B S h A Q N c₁ msg
  pure (kgFinishW h A st (forgetH (kgHs st.1.1.1.2 (fun _ => 0) msg)) (Fin.insertNth h 0 v.2.1) r)

/-- The simulated KeyGen block for the honest key `pk`. -/
noncomputable def extKGP (pk : G) (st : EState d π F G Ctx M) :
    ProbComp ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let v ← Frost.DKG.Sim.simView S.g (ptsOf S h) pk
  kgFromViewP S h A Q N st pk v

/-- Its mirrored version. -/
noncomputable def extKGB (pk : G) (st : EState d π F G Ctx M) :
    MB d π F G Ctx M ((A.St × Option (Fin (d + 1) → F)) × EState d π F G Ctx M) := do
  let v ← liftComp (Frost.DKG.Sim.simView S.g (ptsOf S h) pk) (BX d π F G Ctx M)
  kgFromViewB S h A Q N st pk v

/-- The `ω`-game's KeyGen block `extKGW` samples the honest secret `x` and runs `extKGP` for the
honest key `x • S.g`. -/
theorem extKGW_eq (st : EState d π F G Ctx M) :
    extKGW S h A Q N st = (do
      let x ← ($ᵗ F : ProbComp F)
      extKGP S h A Q N (x • S.g) st) := rfl

omit [Inhabited F] [DecidableEq F] [DecidableEq Ctx] in
theorem kgComp_progAt (sg : List M) (hb : Round1Msg (d + 1) F G) :
    ProgAt (SignedOK (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) sg) (kgComp S h A hb) := by
  classical
  exact ProgAt.of_noProg (NoProg.bind (noProg_bstage _) fun _ =>
      NoProg.bind (noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _)
        fun _ => NoProg.pure _)

theorem extKGB_couple (pk : G) (st : EState d π F G Ctx M) :
    Couple (extKGB S h A Q N pk st) (extKGP S h A Q N pk st) (JE st) (fun q Sc => JE q.2 Sc) := by
  refine Couple.bind (Couple.lift _ fun v _ Sc hS => hS) fun v => ?_
  let msg : Round1Msg (d + 1) F G := ⟨v.1, ⟨v.2.2.1, v.2.2.2.2⟩⟩
  let c₁ := st.1.1.1.1.cacheQuery (.kg h S.ctx pk v.2.2.1) v.2.2.2.1
  refine Couple.bind (mid := fun r Sc => JInv embS (SignedOK st.1.1.1.2.signed) r.1.2.1 Sc) ?_
    fun r => Couple.pure' _ fun Sc hS => ?_
  · refine Couple.bind (mid := fun z Sc => JInv embS (SignedOK st.1.1.1.2.signed) z.2.1 Sc)
      (((Couple.seed embS_injective (SignedOK st.1.1.1.2.signed) (kgComp S h A msg)
        (kgComp_progAt S h A _ msg) (c₁, [], []) (Q := fun _ => True)
        (fun _ _ _ _ => trivial)).map seedObs (fun z Sc hz => hz.2.1)).mono
        (fun Sc hS => ⟨rfl, (show JInv _ _ st.1.1.1.1 Sc from hS).cacheQuery
          (by simp [SignedOK]) _, trivial⟩) (fun _ _ h => h)) fun z => ?_
    exact Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun _ => Couple.pure' _ fun Sc hS => hS
  · change JInv _ _ _ Sc
    simp only [kgFinishW]
    convert hS using 2
    simp only [forgetH, kgUpd, kgHs]
    split_ifs <;> rfl

/-- Batch extraction with the main run mirrored. -/
noncomputable def prepExtract0B (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) :
    MB d π F G Ctx M (PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) := do
  let z ← seedObs <$> (simulateQ (seedROM (R := F) (embS (d := d) (π := π) (F := F) (G := G)
    (Ctx := Ctx) (M := M))) (prepCompP S h A σ hpub Kh μh)).run (c₀, [], [])
  let es ← liftComp (prepRewind S h A σ hpub Kh μh c₀ Q N (logVals z) z) (BX d π F G Ctx M)
  pure (z, prepSecrets S h A z es)

/-- The batch block, mirrored. -/
noncomputable def extPrep0B (σ : A.St) (st : EState d π F G Ctx M) :
    MB d π F G Ctx M ((A.St × Bool) × EState d π F G Ctx M) := do
  let r ← liftComp ($ᵗ (Fin π → F × F × F × F) : ProbComp _) (BX d π F G Ctx M)
  let cb ← liftComp ($ᵗ (Fin π → F) : ProbComp _) (BX d π F G Ctx M)
  let Kh ← liftComp ($ᵗ F : ProbComp F) (BX d π F G Ctx M)
  let μ ← liftComp ($ᵗ (Fin π → F × F) : ProbComp _) (BX d π F G Ctx M)
  let x ← prepExtract0B S h A Q N σ (simPub S st.1.1.1.2.Yh r cb) Kh μ st.1.1.1.1
  pure (prepFinish S h A st r cb x)

omit [Inhabited F] [DecidableEq Ctx] in
theorem prepCompP_progAt (sg : List M) (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F)
    (μ : Fin π → F × F) :
    ProgAt (SignedOK (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) sg)
      (prepCompP S h A σ hpub Kh μ) := by
  classical
  rw [prepCompP_eq]
  exact ProgAt.bind (ProgAt.of_noProg (noProg_prepPre h A σ Kh)) fun x =>
    ProgAt.bind (ProgAt.prog (by simp [progPt, SignedOK]) Kh) fun fr =>
      ProgAt.of_noProg (noProg_prepTail S h A hpub μ x fr)

theorem extPrep0B_couple (σ : A.St) (st : EState d π F G Ctx M) :
    Couple (extPrep0B S h A Q N σ st) (extPrep0 S h A Q N σ st) (JE st)
        (fun q Sc => JE q.2 Sc) := by
  refine Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun r =>
    Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun cb =>
    Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun Kh =>
    Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun μ => ?_
  refine Couple.bind (mid := fun x Sc => JInv embS (SignedOK st.1.1.1.2.signed) x.1.2.1 Sc) ?_
    fun x => Couple.pure' _ fun Sc hS => by simp only [JE, JX, prepFinish, prepUpd]; exact hS
  refine Couple.bind (mid := fun z Sc => JInv embS (SignedOK st.1.1.1.2.signed) z.2.1 Sc)
    (((Couple.seed embS_injective (SignedOK st.1.1.1.2.signed) _
      (prepCompP_progAt S h A _ σ _ Kh μ) (st.1.1.1.1, [], []) (Q := fun _ => True)
      (fun _ _ _ _ => trivial)).map seedObs (fun z Sc hz => hz.2.1)).mono
      (fun Sc hS => ⟨rfl, hS, trivial⟩) (fun _ _ h => h)) fun z => ?_
  exact Couple.bind (Couple.lift _ fun _ _ Sc hS => hS) fun _ => Couple.pure' _ fun Sc hS => hS

omit [Inhabited F] in
/-- Signing round 1 with extracted keys, `sign1K`, is the generic `sign1P` with the session point
`sessPtK` computed from the keys `ks`. -/
theorem sign1K_eq_sign1P (ks : Fin (d + 1) → F × F) (m : M) :
    sign1K (π := π) (Ctx := Ctx) S h ks m =
      sign1P S h (fun Y m sl hρ => sessPtK (π := π) (Ctx := Ctx) h Y m ks sl hρ) m := by
  funext st
  simp only [sign1K, sign1P, simulateQ_romImpl_ro]
  split_ifs
  · rcases st.1.2.slots[st.1.2.next]? with _ | sl
    · rfl
    · simp only
      refine bind_congr fun z => ?_
      split_ifs <;> simp
  · rfl

/-- **The game with the honest KeyGen participant simulated for the key `pk`.** -/
noncomputable def extImplWP (pk : G) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
    else extKGP S h A Q N pk st
  | t => extImplK0 S h hg A Q N t

/-- **The reduction's game**: `extImplWP pk` with every hash answer mirrored. -/
noncomputable def extImplWB (pk : G) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) (MB d π F G Ctx M)) :=
  fun t => match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExtB (liftAuxB (simulateQ (simImplB S h hg) A.kgSeg))).run st
    else extKGB S h A Q N pk st
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrep0B S h A Q N σ st
    else (liftExtB (liftAuxB (simulateQ (simImplB S h hg) (A.prepSeg σ)))).run st
  | .inr (.inl (.sign1 m)) => fun st => do
    let w ← (sign1PB S h (fun Y m sl hρ => sessPtK (π := π) (Ctx := Ctx) h Y m (nextKeys st) sl hρ)
      m).run st.1.1
    pure (w.1, ((w.2, ⟨st.1.2.badP, st.1.2.steps + 1⟩), st.2))
  | .inr (.inl q) => if Standalone q then failExtB (liftExtB (liftAuxB (simImplB S h hg (.inr q))))
    else liftExtB (liftAuxB (simImplB S h hg (.inr q)))
  | .inl x => liftExtB (liftAuxB (simImplB S h hg (.inl x)))

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem sessPtK_signedOK (Y : G) (m : M) (ks : Fin (d + 1) → F × F) (sl : Slot d F G) (hρ : F)
    (sg : List M) : SignedOK (m :: sg) (sessPtK (π := π) (Ctx := Ctx) h Y m ks sl hρ) := by
  simp [sessPtK, SignedOK]

/-- **Each step of the reduction's game is coupled to the game's step.** -/
theorem extImplWB_couple (pk : G) (t : (SpecB d π F G Ctx M A.St).Domain)
    (st : EState d π F G Ctx M) :
    Couple ((extImplWB S h hg A Q N pk t).run st) ((extImplWP S h hg A Q N pk t).run st) (JE st)
      (fun q Sc => JE q.2 Sc) := by
  have hsim : ∀ {α : Type} (oa : OracleComp (Spec d π F G Ctx M) α) (x : XState d π F G Ctx M),
      Couple ((simulateQ (simImplB S h hg) oa).run x) ((simulateQ (simImpl S h hg) oa).run x)
        (JX x) (fun q Sc => JX q.2 Sc) := fun oa x =>
    Couple.run _ _ JX (simImplB_couple S h hg) oa x
  rcases t with x | q | (_ | σ)
  · exact couple_wrap st (simImplB_couple S h hg (.inl x) st.1.1)
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      have eA : (extImplWP S h hg A Q N pk (.inr (.inl (.sign1 m)))).run st = (do
          let w ← (sign1K S h (nextKeys st) m).run st.1.1
          pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) := rfl
      have eB : (extImplWB S h hg A Q N pk (.inr (.inl (.sign1 m)))).run st = (do
          let w ← (sign1PB S h (fun Y m sl hρ => sessPtK (π := π) (Ctx := Ctx) h Y m (nextKeys st)
            sl hρ) m).run st.1.1
          pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) := rfl
      rw [eA, eB, sign1K_eq_sign1P]
      exact Couple.bind (sign1P_couple S h _ (sessPtK_signedOK h · · _) m st.1.1) fun _ =>
        Couple.pure' _ fun _ h => h
    · push Not at hq
      have eA : extImplWP S h hg A Q N pk (.inr (.inl q)) =
          extImplK0 S h hg A Q N (.inr (.inl q)) :=
        rfl
      have eB : extImplWB S h hg A Q N pk (.inr (.inl q)) =
          if Standalone q then failExtB (liftExtB (liftAuxB (simImplB S h hg (.inr q))))
          else liftExtB (liftAuxB (simImplB S h hg (.inr q))) := by
        cases q <;> first | exact absurd rfl (hq _) | rfl
      rw [eA, eB, extImplK0_inr_inl S h hg A Q N q hq]
      split_ifs
      · exact couple_fail st (couple_wrap st (simImplB_couple S h hg (.inr q) st.1.1))
      · exact couple_wrap st (simImplB_couple S h hg (.inr q) st.1.1)
  · change Couple (if st.1.1.1.2.ready then _ else _) (if st.1.1.1.2.ready then _ else _) _ _
    split_ifs
    · exact couple_wrap st (hsim A.kgSeg st.1.1)
    · exact extKGB_couple S h A Q N pk st
  · change Couple (if st.1.1.1.2.ready then _ else _)
      ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st) _ _
    rw [extImplK0_prep_run]
    split_ifs with hr
    · exact extPrep0B_couple S h A Q N σ st
    · rw [liftExt_simP_prep_notReady S h hg A σ st hr]
      exact couple_wrap st (hsim (A.prepSeg σ) st.1.1)

end Frost.ROM.Interactive
