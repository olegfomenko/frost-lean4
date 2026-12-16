import Frost.ROM.Mirror
import Frost.ROM.SeedFacts

/-!
  # A coupling calculus for mirrored computations (R6)

  `Couple mB mA pre post`: run against the lazy external oracle from any external cache satisfying
  `pre`, the mirrored computation `mB` has the distribution of `mA` on its result, and every
  outcome satisfies `post`. The rules (`pure'`, `bind`, `lift`, `mirror`, `seed`) let each step of
  the DL reduction be coupled to the game's step by following its structure.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {D D' R : Type} [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R]

/-- Run a computation against the lazy external oracle. -/
def runX {α : Type} (m : OracleComp (XSpec D' R) α) (Sc : (D' →ₒ R).QueryCache) :
    ProbComp (α × (D' →ₒ R).QueryCache) :=
  (simulateQ (OracleSpec.romImpl (D' →ₒ R)) m).run Sc

omit [DecidableEq R] in
theorem runX_eq_outer {α σ : Type} (m : OracleComp (XSpec D' R) (α × σ))
    (Sc : (D' →ₒ R).QueryCache) : runX m Sc = outer m Sc := rfl

/-- **Coupling.** -/
def Couple {α : Type} (mB : OracleComp (XSpec D' R) α) (mA : ProbComp α)
    (pre : (D' →ₒ R).QueryCache → Prop) (post : α → (D' →ₒ R).QueryCache → Prop) : Prop :=
  ∀ Sc, pre Sc → (fun q => q.1) <$> runX mB Sc =ᵈ mA ∧ ∀ q ∈ support (runX mB Sc), post q.1 q.2

namespace Couple

variable {α β : Type} {pre : (D' →ₒ R).QueryCache → Prop}

omit [DecidableEq R] in
theorem pure' (a : α) {post : α → (D' →ₒ R).QueryCache → Prop}
    (h : ∀ Sc, pre Sc → post a Sc) :
    Couple (pure a : OracleComp (XSpec D' R) α) (pure a) pre post := fun Sc hS => by
  simp only [runX, simulateQ_pure, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨EvalDistEq.refl _, h Sc hS⟩

omit [DecidableEq R] in
/-- **The bind rule.** If `mB` and `mA` are coupled with postcondition `mid`, and for every
result `a` the continuations `fB a` and `fA a` are coupled from `mid a` to `post`, then
`mB >>= fB` and `mA >>= fA` are coupled from `pre` to `post`. -/
theorem bind {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {mid : α → (D' →ₒ R).QueryCache → Prop} {fB : α → OracleComp (XSpec D' R) β}
    {fA : α → ProbComp β} {post : β → (D' →ₒ R).QueryCache → Prop}
    (h₁ : Couple mB mA pre mid) (h₂ : ∀ a, Couple (fB a) (fA a) (mid a) post) :
    Couple (mB >>= fB) (mA >>= fA) pre post := fun Sc hS => by
  obtain ⟨e₁, s₁⟩ := h₁ Sc hS
  have hrun : runX (mB >>= fB) Sc = runX mB Sc >>= fun q => runX (fB q.1) q.2 := by
    simp [runX, simulateQ_bind, StateT.run_bind]
  rw [hrun]
  refine ⟨?_, fun q hq => ?_⟩
  · let : MeasurableSpace β := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    rw [map_bind]
    calc 𝒟[runX mB Sc >>= fun q => (fun r => r.1) <$> runX (fB q.1) q.2]
        = 𝒟[runX mB Sc >>= fun q => fA q.1] :=
          evalDist_bind_congr_of_support _ _ _ fun q hq => ((h₂ q.1) q.2 (s₁ q hq)).1.evalDist_eq
      _ = 𝒟[((fun q => q.1) <$> runX mB Sc) >>= fA] := by rw [bind_map_left]
      _ = 𝒟[mA >>= fA] := (e₁.bind_left _).evalDist_eq
  · simp only [mem_support_bind_iff] at hq
    obtain ⟨w, hw, hq⟩ := hq
    exact ((h₂ w.1) w.2 (s₁ w hw)).2 q hq

omit [DecidableEq R] in
/-- **The consequence rule.** A coupling still holds with a stronger precondition and a weaker
postcondition. -/
theorem mono {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {pre' : (D' →ₒ R).QueryCache → Prop} {post post' : α → (D' →ₒ R).QueryCache → Prop}
    (h : Couple mB mA pre post) (hpre : ∀ Sc, pre' Sc → pre Sc)
    (hpost : ∀ a Sc, post a Sc → post' a Sc) : Couple mB mA pre' post' := fun Sc hS =>
  ⟨(h Sc (hpre Sc hS)).1, fun q hq => hpost _ _ ((h Sc (hpre Sc hS)).2 q hq)⟩

omit [DecidableEq R] in
theorem runX_liftComp (m : ProbComp α) (Sc : (D' →ₒ R).QueryCache) :
    runX (liftComp m (XSpec D' R)) Sc = (fun a => (a, Sc)) <$> m := by
  unfold runX
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _ (unifFwdImpl (D' →ₒ R)) (fun _ => rfl),
    unifFwdImpl.simulateQ_run]

omit [DecidableEq R] in
/-- Lifted sampling leaves the external cache alone. -/
theorem lift (m : ProbComp α) {post : α → (D' →ₒ R).QueryCache → Prop}
    (h : ∀ a ∈ support m, ∀ Sc, pre Sc → post a Sc) :
    Couple (liftComp m (XSpec D' R)) m pre post := by
  classical
  exact fun Sc hS => by
    rw [runX_liftComp]
    refine ⟨by simp [Functor.map_map], fun q hq => ?_⟩
    simp only [support_map, Set.mem_image] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact h a ha Sc hS

omit [DecidableEq R] in
/-- **The map rule.** Applying the same function `f` to the results of both sides keeps the
coupling, with any postcondition `post` such that `mid a Sc` implies `post (f a) Sc`. -/
theorem map {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {mid : α → (D' →ₒ R).QueryCache → Prop} (f : α → β) {post : β → (D' →ₒ R).QueryCache → Prop}
    (h : Couple mB mA pre mid) (hf : ∀ a Sc, mid a Sc → post (f a) Sc) :
    Couple (f <$> mB) (f <$> mA) pre post := by
  classical
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind h fun a => pure' _ fun Sc hS => hf a Sc hS

omit [DecidableEq R] in
/-- Outcomes of a coupled computation are outcomes of its partner. -/
theorem mem_support {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {post : α → (D' →ₒ R).QueryCache → Prop} (h : Couple mB mA pre post) {Sc} (hS : pre Sc)
    {q : α × (D' →ₒ R).QueryCache} (hq : q ∈ support (runX mB Sc)) : q.1 ∈ support mA := by
  rw [← support_eq_of_evalDistEq (h Sc hS).1, support_map]
  exact ⟨q, hq, rfl⟩

omit [DecidableEq R] in
/-- Strengthen the postcondition with a fact about the partner's outcomes. -/
theorem and_support {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {post : α → (D' →ₒ R).QueryCache → Prop} (h : Couple mB mA pre post) :
    Couple mB mA pre (fun a Sc => post a Sc ∧ a ∈ support mA) := by
  classical
  exact fun Sc hS =>
    ⟨(h Sc hS).1, fun q hq => ⟨(h Sc hS).2 q hq, mem_support h hS hq⟩⟩

omit [DecidableEq R] in
theorem runX_bind {mB : OracleComp (XSpec D' R) α} {fB : α → OracleComp (XSpec D' R) β}
    (Sc : (D' →ₒ R).QueryCache) :
    runX (mB >>= fB) Sc = runX mB Sc >>= fun q => runX (fB q.1) q.2 := by
  simp [runX, simulateQ_bind, StateT.run_bind]

omit [DecidableEq R] in
/-- **Transferring an event bound through a coupling.** -/
theorem prEvent_le {mB : OracleComp (XSpec D' R) α} {mA : ProbComp α}
    {post : α → (D' →ₒ R).QueryCache → Prop} (h : Couple mB mA pre post) {Sc} (hS : pre Sc)
    {γ δ : Type} (fA : α → ProbComp γ) (fB : α → OracleComp (XSpec D' R) δ) (p : γ → Prop)
    (q : δ → Prop)
    (hk : ∀ a Sc', post a Sc' → a ∈ support mA →
      Pr{let y ← fA a}[p y] ≤ Pr{let y ← (fun r => r.1) <$> runX (fB a) Sc'}[q y]) :
    Pr{let y ← mA >>= fA}[p y] ≤ Pr{let y ← (fun r => r.1) <$> runX (mB >>= fB) Sc}[q y] := by
  classical
  have e1 : Pr{let y ← mA >>= fA}[p y] =
      Pr{let y ← runX mB Sc >>= fun r => fA r.1}[p y] := by
    rw [← bind_map_left (fun r => r.1) (runX mB Sc) fA]
    exact (((h Sc hS).1.bind_left fA).prEvent_eq p).symm
  have e2 : ((fun r => r.1) <$> runX (mB >>= fB) Sc) =
      runX mB Sc >>= fun r => (fun r => r.1) <$> runX (fB r.1) r.2 := by
    rw [runX_bind, map_bind]
  rw [e1, e2]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ p q fun r hr =>
    hk r.1 r.2 ((h Sc hS).2 r hr) (mem_support h hS hr)

omit [DecidableEq R] in
theorem ite' {c : Prop} [Decidable c] {mB₁ mB₂ : OracleComp (XSpec D' R) α} {mA₁ mA₂ : ProbComp α}
    {post : α → (D' →ₒ R).QueryCache → Prop}
    (h₁ : c → Couple mB₁ mA₁ pre post) (h₂ : ¬c → Couple mB₂ mA₂ pre post) :
    Couple (if c then mB₁ else mB₂) (if c then mA₁ else mA₂) pre post := by
  split_ifs with hc
  · exact h₁ hc
  · exact h₂ hc

end Couple

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
theorem ProgAt.of_noProg {P : D → Prop} [DecidablePred P] {α : Type}
    {oa : OracleComp (PSpec D R) α} (h : NoProg oa) : ProgAt P oa := by
  unfold ProgAt NoProg at *
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    rcases t with x | q
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false] at h
      have hb : ¬BadProg (R := R) P (.inl x) := by simp [BadProg]
      simp only [hb, ite_false]
      exact ⟨Or.inl hb, fun u => ih u (h.2 u)⟩
    · simp at h

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- `ProgAt P` is closed under bind: if `oa` and every continuation `ob a` program only at
`P`-points, so does `oa >>= ob`. -/
theorem ProgAt.bind {P : D → Prop} [DecidablePred P] {α β : Type}
    {oa : OracleComp (PSpec D R) α} {ob : α → OracleComp (PSpec D R) β}
    (h₁ : ProgAt P oa) (h₂ : ∀ a, ProgAt P (ob a)) : ProgAt P (oa >>= ob) :=
  (isQueryBoundP_bind h₁ fun a _ => h₂ a).mono (by omega)

omit [DecidableEq D] [SampleableType R] [DecidableEq R] in
/-- A single programming query at a point `x` satisfying `P` is `ProgAt P`. -/
theorem ProgAt.prog {P : D → Prop} [DecidablePred P] {x : D} (hx : P x) (v : R) :
    ProgAt P (liftM ((PSpec D R).query (.inr (x, v))) : OracleComp (PSpec D R) Bool) := by
  unfold ProgAt
  have : ¬BadProg (R := R) P (.inr (x, v)) := by simp [BadProg, hx]
  simp [this]

omit [DecidableEq R] in
/-- **The run rule.** Stepwise coupled handlers with an invariant give coupled runs. -/
theorem Couple.run {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (implB : QueryImpl spec (StateT σ (OracleComp (XSpec D' R))))
    (implA : QueryImpl spec (StateT σ ProbComp)) (J : σ → (D' →ₒ R).QueryCache → Prop)
    (hstep : ∀ t s, Couple ((implB t).run s) ((implA t).run s) (J s) (fun q Sc => J q.2 Sc))
    {α : Type} (oa : OracleComp spec α) :
    ∀ s, Couple ((simulateQ implB oa).run s) ((simulateQ implA oa).run s)
      (J s) (fun q Sc => J q.2 Sc) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s
    simp only [simulateQ_pure, StateT.run_pure]
    exact Couple.pure' (D' := D') (R := R) (a, s) fun Sc h => h
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact Couple.bind (hstep t s) fun p => ih p.1 p.2

variable (emb : D → D')

/-- Mirror entries outside `P` are external answers. -/
def RevInv (P : D → Prop) (M : (D →ₒ R).QueryCache) (Sc : (D' →ₒ R).QueryCache) : Prop :=
  ∀ x v, M x = some v → P x ∨ Sc (emb x) = some v

/-- The invariant of the reduction: external answers are mirrored, mirror entries outside `P`
are external. -/
def JInv (P : D → Prop) (M : (D →ₒ R).QueryCache) (Sc : (D' →ₒ R).QueryCache) : Prop :=
  MInv emb M Sc ∧ RevInv emb P M Sc

variable {emb}

omit [DecidableEq D] [DecidableEq D'] [SampleableType R] [DecidableEq R] in
theorem RevInv.mono_P {P P' : D → Prop} {M : (D →ₒ R).QueryCache} {Sc : (D' →ₒ R).QueryCache}
    (h : RevInv emb P M Sc) (hP : ∀ x, P x → P' x) : RevInv emb P' M Sc := fun x v hx =>
  (h x v hx).imp (hP x) id

omit [DecidableEq D] [DecidableEq D'] [DecidableEq R] [SampleableType R] in
theorem JInv.mono_P {P P' : D → Prop} {M : (D →ₒ R).QueryCache} {Sc : (D' →ₒ R).QueryCache}
    (h : JInv emb P M Sc) (hP : ∀ x, P x → P' x) : JInv emb P' M Sc := by
  classical
  exact ⟨h.1, h.2.mono_P hP⟩

omit [DecidableEq D'] [DecidableEq R] [SampleableType R] in
/-- Programming a point of `P` keeps the invariant. -/
theorem JInv.cacheQuery {P : D → Prop} {M : (D →ₒ R).QueryCache} {Sc : (D' →ₒ R).QueryCache}
    (h : JInv emb P M Sc) {x : D} (hx : P x) (v : R) : JInv emb P (M.cacheQuery x v) Sc := by
  classical
  refine ⟨h.1.cacheQuery x v, fun y w hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx; exact Or.inl hx
  · rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hy; exact h.2 y w hy

/-- An upward-closed predicate on external caches. -/
def UpClosed (Q : (D' →ₒ R).QueryCache → Prop) : Prop := ∀ Sc Sc', Sc ≤ Sc' → Q Sc → Q Sc'

omit [DecidableEq R] in
/-- **The mirror rule.** -/
theorem Couple.mirror (hemb : Function.Injective emb) {β : Type}
    (p : OracleComp (unifSpec + (D →ₒ R)) β) (M : (D →ₒ R).QueryCache) (P : D → Prop)
    {Q : (D' →ₒ R).QueryCache → Prop} (hQ : UpClosed Q) :
    Couple ((simulateQ (mirrorRom emb) p).run M)
      ((simulateQ (OracleSpec.romImpl (D →ₒ R)) p).run M)
      (fun Sc => JInv emb P M Sc ∧ Q Sc) (fun z Sc => JInv emb P z.2 Sc ∧ Q Sc) := by
  classical
  intro Sc hS
  have h1 := mirrorRom_run hemb p M Sc hS.1.1
  refine ⟨h1.1, fun q hq => ?_⟩
  obtain ⟨hle, hnew⟩ := mirrorRom_new (emb := emb) p M Sc q hq
  refine ⟨⟨h1.2 q hq, fun x v hx => ?_⟩, hQ _ _ hle hS.2⟩
  rcases hnew x v hx with h | h
  · rcases hS.1.2 x v h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hle h')
  · exact Or.inr h

/-- **The seed rule** (empty seed). -/
theorem Couple.seed (hemb : Function.Injective emb) {β : Type} (P : D → Prop) [DecidablePred P]
    (oa : OracleComp (PSpec D R) β) (hoa : ProgAt P oa) (st : SeedState D R)
    {Q : (D' →ₒ R).QueryCache → Prop} (hQ : UpClosed Q) :
    Couple ((simulateQ (seedROM emb) oa).run st) ((simulateQ seedRO oa).run st)
      (fun Sc => st.2.1 = [] ∧ JInv emb P st.1 Sc ∧ Q Sc)
      (fun z Sc => z.2.2.1 = [] ∧ JInv emb P z.2.1 Sc ∧ Q Sc) := by
  intro Sc hS
  have h1 := seedROM_run hemb oa st Sc hS.1 hS.2.1.1
  refine ⟨h1.1, fun q hq => ?_⟩
  obtain ⟨hle, hnew⟩ := seedROM_new (emb := emb) P oa hoa st Sc q hq
  refine ⟨(h1.2 q hq).1, ⟨(h1.2 q hq).2, fun x v hx => ?_⟩, hQ _ _ hle hS.2.2⟩
  rcases hnew x v hx with h | h | h
  · rcases hS.2.1.2 x v h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hle h')
  · exact Or.inr h
  · exact Or.inl h

end Frost.ROM
