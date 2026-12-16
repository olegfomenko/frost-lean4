import Frost.Fig5.Theorem5
import VCVio.ProgramLogic.Relational.SimulateQ

/-!
  # FROST-Interactive, exact Fig. 5: batch secrets from a list

  The honest participants of Fig. 5 sample each batch's secrets with coins at `prep1`. Here the
  secrets are popped from a list in the state instead (`honest5L`; an empty list gives fresh coins
  with `fb = true`, zero secrets with `fb = false`). The signing phase runs on any hash domain
  `Dh` into which the game's domain embeds (`embR`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- A batch's secrets. -/
abbrev Secs (π : ℕ) (F : Type) := Fin π → Sec F

/-- The zero batch. -/
def zeroSecs : Secs π F := fun _ => ((0, 0, 0, 0), (0, 0))

variable [SampleableType F]

/-- The next batch's secrets: the list's head, or (empty list) fresh coins / zero. -/
noncomputable def nextSecs (fb : Bool) (L : List (Secs π F)) :
    OracleComp (RS5 n π F G M) (Secs π F) :=
  match L with
  | v :: _ => pure v
  | [] => if fb then liftComp ($ᵗ (Fin π → Sec F)) (RS5 n π F G M) else pure zeroSecs

/-- Preprocessing round 1 with the secrets from the list. -/
noncomputable def prep1L (fb : Bool) (i : Fin n) :
    StateT (St5 n π F G M × List (Secs π F)) (OracleComp (RS5 n π F G M)) (Option F) := fun s =>
  if i ∉ corrSet e ∧ s.1.pend i = none then do
    let sec ← nextSecs (n := n) (G := G) (M := M) fb s.2
    let Kh ← hq5 (qThree (batch5 S sec))
    pure (some Kh, ({ s.1 with
      nxt := Function.update s.1.nxt i (s.1.nxt i + π)
      pend := Function.update s.1.pend i (some ⟨s.1.nxt i, sec, Kh, none, fun _ => 0⟩) }, s.2.tail))
  else pure (none, s)

/-- The honest participants with the secrets from the list. -/
noncomputable def honest5L (fb : Bool) (sh : Fin n → F) (Y : G) :
    QueryImpl (G5S n π F G M)
        (StateT (St5 n π F G M × List (Secs π F)) (OracleComp (RS5 n π F G M)))
  | .prep1 i => prep1L S e fb i
  | q => fun s => (fun z => (z.1, (z.2, s.2))) <$> (honest5 S e sh Y q).run s.1

/-! ## The signing phase on a larger hash domain -/

section dom

variable {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

/-- The runtime on the hash domain `Dh`. -/
abbrev Rh (Dh F : Type) := unifSpec + (Dh →ₒ F)

/-- The cache on `Dh`. -/
abbrev Ch (Dh F : Type) := (Dh →ₒ F).QueryCache

/-- The forger's oracles in the signing phase on `Dh`. -/
abbrev Sh (n π : ℕ) (Dh F G M : Type) := (Dh →ₒ F) + G5S n π F G M

/-- The game's runtime inside the runtime on `Dh`. -/
def embR : QueryImpl (RS5 n π F G M) (OracleComp (Rh Dh F))
  | .inl m => liftM (OracleSpec.query (spec := Rh Dh F) (.inl m))
  | .inr x => liftM (OracleSpec.query (spec := Rh Dh F) (.inr (emb x)))

/-- Run a program of the game's runtime on `Dh`, with a state `σ`. -/
noncomputable def runE {σ α : Type} (p : σ → OracleComp (RS5 n π F G M) (α × σ)) :
    StateT (σ × Ch Dh F) ProbComp α := fun s => do
  let z ← (simulateQ (Dh →ₒ F).romImpl (simulateQ (embR emb) (p s.1))).run s.2
  pure (z.1.1, (z.1.2, z.2))

/-- A hash query on `Dh`, with a state `σ`. -/
noncomputable def roE {σ : Type} (x : Dh) : StateT (σ × Ch Dh F) ProbComp F := fun s => do
  let z ← ((Dh →ₒ F).randomOracle x).run s.2
  pure (z.1, (s.1, z.2))

/-- **The signing phase with coins**, on `Dh`. -/
noncomputable def implC (sh : Fin n → F) (Y : G) :
    QueryImpl (Sh n π Dh F G M) (StateT (St5 n π F G M × Ch Dh F) ProbComp)
  | .inl x => roE x
  | .inr q => runE emb (honest5 S e sh Y q).run

/-- **The signing phase with the secrets from a list**, on `Dh`. -/
noncomputable def implL (fb : Bool) (sh : Fin n → F) (Y : G) :
    QueryImpl (Sh n π Dh F G M)
      (StateT ((St5 n π F G M × List (Secs π F)) × Ch Dh F) ProbComp)
  | .inl x => roE x
  | .inr q => runE emb (honest5L S e fb sh Y q).run

/-- The number of batches round 1 has started. -/
def cnt (st : St5 n π F G M) : ℕ := (∑ i, st.nxt i) / π

/-- **The fill**: the remaining batches of a list of `len`. -/
noncomputable def fillL (len : ℕ) (s : St5 n π F G M × Ch Dh F) :
    ProbComp ((St5 n π F G M × List (Secs π F)) × Ch Dh F) :=
  (fun L => ((s.1, L), s.2)) <$> Frost.ROM.unifList (Secs π F) (len - cnt s.1)

end dom

/-! ## Facts -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem mem_support_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α : Type} (oa : OracleComp spec α) :
    ∀ z ∈ support (simulateQ impl oa), z ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro z hz; simpa using hz
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    obtain ⟨u, -, hz⟩ := hz
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u z hz⟩

omit [DecidableEq M] in
/-- Every request but round 1 keeps the batch counters. -/
theorem honest5_nxt (sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (hq : ∀ i, q ≠ .prep1 i)
    (st : St5 n π F G M) : ∀ y ∈ support ((honest5 S e sh Y q).run st), y.2.nxt = st.nxt := by
  classical
  intro y hy
  cases q with
  | prep1 i => exact absurd rfl (hq i)
  | prep2 i Ks => exact (prep2_perm S i Ks st y hy []).2
  | _ => exact (honest5_pend S e sh Y _ (by simp) (by simp) st y hy).2

section dom

variable {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- An outcome of `runE emb p` from `s` gives an outcome of the program: its answer and its
program state are in the support of `p s.1`. -/
theorem runE_mem {σ α : Type} (p : σ → OracleComp (RS5 n π F G M) (α × σ)) (s : σ × Ch Dh F) :
    ∀ z ∈ support ((runE emb p) s), (z.1, z.2.1) ∈ support (p s.1) := by
  intro z hz
  simp only [runE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact mem_support_simulateQ _ _ _ (mem_support_run_fst _ _ _ w hw)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] [DecidableEq Dh] in
/-- Coins lifted to the game's runtime `RS5` and translated by `embR` are the same coins lifted
to the runtime on `Dh`. -/
theorem simulateQ_embR_liftComp {α : Type} (p : ProbComp α) :
    simulateQ (embR (F := F) emb) (liftComp p (RS5 n π F G M)) = liftComp p (Rh Dh F) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [liftComp_bind, simulateQ_bind, ih]
    congr 1

end dom

/-! ## The intertwining -/

section inter

variable {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [DecidableEq Dh] in
theorem fill_commute {β : Type} (len : ℕ) (s : St5 n π F G M × Ch Dh F)
    (A : ProbComp (β × (St5 n π F G M × Ch Dh F))) (hA : ∀ z ∈ support A, cnt z.2.1 = cnt s.1)
    (B : (St5 n π F G M × List (Secs π F)) × Ch Dh F →
      ProbComp (β × ((St5 n π F G M × List (Secs π F)) × Ch Dh F)))
    (hB : ∀ L, B ((s.1, L), s.2) = (fun z => (z.1, ((z.2.1, L), z.2.2))) <$> A) :
    (A >>= fun z => fillL len z.2 >>= fun s' => pure (z.1, s')) =ᵈ (fillL len s >>= B) := by
  unfold fillL
  simp only [bind_map_left, hB]
  refine (OracleComp.EvalDistEq.bind_congr_of_support A (g := fun z =>
    Frost.ROM.unifList (Secs π F) (len - cnt s.1) >>= fun L =>
      (pure (z.1, ((z.2.1, L), z.2.2)) : ProbComp _)) fun z hz => ?_).trans ?_
  · rw [hA z hz]
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem runE_lift {α : Type} (p : St5 n π F G M → OracleComp (RS5 n π F G M) (α × St5 n π F G M))
    (st : St5 n π F G M) (L : List (Secs π F)) (c : Ch Dh F) :
    runE emb (fun s : St5 n π F G M × List (Secs π F) =>
        (fun z => (z.1, (z.2, s.2))) <$> p s.1) ((st, L), c) =
      (fun z => (z.1, ((z.2.1, L), z.2.2))) <$> runE emb p (st, c) := by
  simp [runE, map_eq_bind_pure_comp]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem cnt_st1' (hπ : 0 < π) (st : St5 n π F G M) (i : Fin n) (sec : Secs π F) (Kh : F) :
    cnt (st1' st i sec Kh) = cnt st + 1 := by
  unfold cnt st1'
  have : (∑ j, Function.update st.nxt i (st.nxt i + π) j) = (∑ j, st.nxt j) + π := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    rw [Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
    ring
  simp only
  rw [this, Nat.add_div_right _ hπ]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Round 1 with coins on `Dh`, when its condition holds (`i` honest, no batch in progress): draw
the batch secrets `sec` uniformly, query the random oracle at `emb (qThree (batch5 S sec))`, and
move the honest state to `st1'` with the answer as round-1 value. -/
theorem runE_prep1G (i : Fin n) (s : St5 n π F G M × Ch Dh F)
    (hc : i ∉ corrSet e ∧ s.1.pend i = none) :
    runE emb (prep1G S e (π := π) (M := M) i) s = (($ᵗ (Fin π → Sec F) : ProbComp _) >>= fun sec =>
      ((Dh →ₒ F).randomOracle (emb (qThree (batch5 S sec)))).run s.2 >>= fun w =>
        pure (some w.1, (st1' s.1 i sec w.1, w.2))) := by
  classical
  unfold runE prep1G
  rw [ite_eq_left hc]
  simp only [simulateQ_bind]
  rw [simulateQ_embR_liftComp]
  simp only [StateT.run_bind, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind, hq5,
    simulateQ_spec_query, embR]
  rfl

end inter

section inter2

variable {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Round 1 with the secrets from the list (`fb = true`) on `Dh`, when its condition holds: take
the secrets from `nextSecs`, query the random oracle at the batch's point, move the honest state
to `st1'` with the answer as round-1 value, and drop the head of the list. -/
theorem runE_prep1L (i : Fin n) (s : (St5 n π F G M × List (Secs π F)) × Ch Dh F)
    (hc : i ∉ corrSet e ∧ s.1.1.pend i = none) :
    runE emb (prep1L S e true i) s = (simulateQ (Dh →ₒ F).romImpl (simulateQ (embR emb)
        (nextSecs (n := n) (G := G) (M := M) true s.1.2))).run s.2 >>= fun x =>
      ((Dh →ₒ F).randomOracle (emb (qThree (batch5 S x.1)))).run x.2 >>= fun w =>
        pure (some w.1, ((st1' s.1.1 i x.1 w.1, s.1.2.tail), w.2)) := by
  unfold runE prep1L
  rw [ite_eq_left hc]
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
    pure_bind, hq5, simulateQ_spec_query, embR]
  rfl

omit [DecidableEq M] in
/-- **The list game intertwines with the coin game.** -/
theorem intertwinesL [Finite F] (hπ : 0 < π) (len : ℕ) (sh : Fin n → F) (Y : G) :
    QueryImpl.IntertwinesOn (fun _ => True) (fillL (Dh := Dh) len) (implC S e emb sh Y)
      (implL S e emb true sh Y) := by
  classical
  have := Fintype.ofFinite F
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t s _ => ?_
  rcases t with x | q
  · refine fill_commute len s _ (fun z hz => ?_) _ (fun L => ?_)
    · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
      simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz; rfl
    · change (roE x : StateT _ ProbComp F) ((s.1, L), s.2) =
        (fun z => (z.1, ((z.2.1, L), z.2.2))) <$>
        (roE x : StateT (St5 n π F G M × Ch Dh F) ProbComp F) s
      simp [roE, map_eq_bind_pure_comp]
  · cases q with
    | prep1 i =>
      change (runE emb (prep1G S e (π := π) (M := M) i) s >>= _) =ᵈ
        (fillL len s >>= fun s' => runE emb (prep1L S e true i) s')
      by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none
      · rw [runE_prep1G S e emb i s hc]
        have hR : ∀ L, runE emb (prep1L S e true i) ((s.1, L), s.2) = _ :=
          fun L => runE_prep1L S e emb i ((s.1, L), s.2) hc
        unfold fillL
        simp only [bind_map_left, bind_assoc, pure_bind]
        simp only [hR, cnt_st1' hπ]
        rcases hk : len - cnt s.1 with _ | k
        · have hk' : len - (cnt s.1 + 1) = 0 := by omega
          simp only [hk', Frost.ROM.unifList, pure_bind, nextSecs, ite_true, List.tail_nil]
          rw [simulateQ_embR_liftComp, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run,
            bind_map_left]
        · have hk' : len - (cnt s.1 + 1) = k := by omega
          simp only [hk', Frost.ROM.unifList, bind_assoc, pure_bind, nextSecs, simulateQ_pure,
            StateT.run_pure, List.tail_cons]
          refine EvalDistEq.bind_right _ fun sec => ?_
          exact EvalDistEq.bind_bind_swap _ _ _
      · refine fill_commute len s _ (fun z hz => ?_) _ (fun L => ?_)
        · have h0 : runE emb (prep1G S e (π := π) (M := M) i) s = pure (none, s) := by
            unfold runE prep1G; rw [ite_eq_right hc]; simp
          change z ∈ support (runE emb (prep1G S e (π := π) (M := M) i) s) at hz
          rw [h0] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; rfl
        · have h0 : runE emb (prep1G S e (π := π) (M := M) i) s = pure (none, s) := by
            unfold runE prep1G; rw [ite_eq_right hc]; simp
          change runE emb (prep1L S e true i) ((s.1, L), s.2) = _
          rw [h0]
          unfold runE prep1L
          rw [ite_eq_right hc]
          simp
    | prep2 i Ks =>
      exact fill_commute len s _ (fun z hz => by
        have := runE_mem emb _ s z hz
        rw [cnt, cnt, honest5_nxt S e sh Y _ (by simp) s.1 _ this]) _ (fun L =>
          runE_lift emb _ s.1 L s.2)
    | prep3 i LJ =>
      exact fill_commute len s _ (fun z hz => by
        have := runE_mem emb _ s z hz
        rw [cnt, cnt, honest5_nxt S e sh Y _ (by simp) s.1 _ this]) _ (fun L =>
          runE_lift emb _ s.1 L s.2)
    | sign1 i m B =>
      exact fill_commute len s _ (fun z hz => by
        have := runE_mem emb _ s z hz
        rw [cnt, cnt, honest5_nxt S e sh Y _ (by simp) s.1 _ this]) _ (fun L =>
          runE_lift emb _ s.1 L s.2)
    | sign2 i j ρs =>
      exact fill_commute len s _ (fun z hz => by
        have := runE_mem emb _ s z hz
        rw [cnt, cnt, honest5_nxt S e sh Y _ (by simp) s.1 _ this]) _ (fun L =>
          runE_lift emb _ s.1 L s.2)
    | setOff Δ δ =>
      exact fill_commute len s _ (fun z hz => by
        have := runE_mem emb _ s z hz
        rw [cnt, cnt, honest5_nxt S e sh Y _ (by simp) s.1 _ this]) _ (fun L =>
          runE_lift emb _ s.1 L s.2)

end inter2

omit [DecidableEq M] in
/-- On every request but `prep1`, `honest5L` is `honest5` on the honest state; the list is
unchanged. -/
theorem honest5L_ne (fb : Bool) (sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (hq : ∀ i, q ≠ .prep1 i)
    (s : St5 n π F G M × List (Secs π F)) :
    (honest5L S e fb sh Y q).run s = (fun z => (z.1, (z.2, s.2))) <$>
        (honest5 S e sh Y q).run s.1 := by
  cases q with
  | prep1 i => exact absurd rfl (hq i)
  | _ => rfl

omit [DecidableEq M] in
theorem runE_honest5L_list {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh) (fb : Bool)
    (sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (hq : ∀ i, q ≠ .prep1 i)
    (s : (St5 n π F G M × List (Secs π F)) × Ch Dh F) :
    ∀ z ∈ support (runE emb (honest5L S e fb sh Y q).run s), z.2.1.2 = s.1.2 := by
  classical
  intro z hz
  have hz' := runE_mem emb _ s z hz
  rw [honest5L_ne S e fb sh Y q hq, support_map, Set.mem_image] at hz'
  obtain ⟨w, -, h⟩ := hz'
  exact (congrArg (fun p => p.2.2) h).symm

section budget

variable {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

omit [DecidableEq M] in
theorem implL_len (fb : Bool) (sh : Fin n → F) (Y : G) (t : (Sh n π Dh F G M).Domain)
    (s : (St5 n π F G M × List (Secs π F)) × Ch Dh F) :
    ∀ z ∈ support ((implL S e emb fb sh Y t).run s), s.1.2.length ≤ z.2.1.2.length + 1 ∧
      (t.isRight = false → z.2.1.2 = s.1.2) := by
  classical
  intro z hz
  rcases t with x | q
  · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
    simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨by simp, fun _ => rfl⟩
  · refine ⟨?_, fun h => by simp at h⟩
    have hz' := runE_mem emb _ s z hz
    cases q with
    | prep1 i =>
      change (z.1, z.2.1) ∈ support (prep1L S e fb i s.1) at hz'
      unfold prep1L at hz'
      split_ifs at hz'
      · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz'
        obtain ⟨_, -, _, -, h⟩ := hz'
        rw [show z.2.1 = _ from (Prod.mk.inj h).2]
        simp only [List.length_tail]
        omega
      · simp only [support_pure, Set.mem_singleton_iff] at hz'
        rw [show z.2.1 = s.1 from (Prod.mk.inj hz').2]
        omega
    | prep2 i Ks =>
      have h : z.2.1.2 = s.1.2 := runE_honest5L_list S e emb fb sh Y (.prep2 i Ks) (by simp) s z hz
      rw [h]; omega
    | prep3 i LJ =>
      have h : z.2.1.2 = s.1.2 := runE_honest5L_list S e emb fb sh Y (.prep3 i LJ) (by simp) s z hz
      rw [h]; omega
    | sign1 i m B =>
      have h : z.2.1.2 = s.1.2 := runE_honest5L_list S e emb fb sh Y (.sign1 i m B) (by simp) s z hz
      rw [h]; omega
    | sign2 i j ρs =>
      have h : z.2.1.2 = s.1.2 :=
          runE_honest5L_list S e emb fb sh Y (.sign2 i j ρs) (by simp) s z hz
      rw [h]; omega
    | setOff Δ δ =>
      have h : z.2.1.2 = s.1.2 := runE_honest5L_list S e emb fb sh Y (.setOff Δ δ) (by simp) s z hz
      rw [h]; omega

omit [DecidableEq M] in
/-- **The coin fallback is never used** when the list is as long as the request bound. -/
theorem fallback_eq (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (Sh n π Dh F G M) α)
    (q : ℕ) (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q)
    (s : (St5 n π F G M × List (Secs π F)) × Ch Dh F) (hs : q ≤ s.1.2.length) :
    (simulateQ (implL S e emb true sh Y) oa).run s =ᵈ
      (simulateQ (implL S e emb false sh Y) oa).run s := by
  classical
  rw [isQueryBoundP_iff_isQueryBound_if] at hq
  refine OracleComp.ProgramLogic.Relational.evalDistEq_simulateQ_run_of_impl_eq_queryBound _ _
      (fun s b => b ≤ s.1.2.length) _ _
    oa q hq (fun t s b hs hc => ?_) (fun t s b hs hc z hz => ?_) s hs
  · rcases t with x | q'
    · rfl
    · cases q' with
      | prep1 i =>
        simp only [Sum.isRight_inr, ite_true] at hc
        change runE emb (prep1L S e true i) s = runE emb (prep1L S e false i) s
        obtain ⟨v, L, hL⟩ : ∃ v L, s.1.2 = v :: L := by
          rcases h : s.1.2 with _ | ⟨v, L⟩
          · rw [h] at hs; simp at hs; omega
          · exact ⟨v, L, rfl⟩
        unfold runE prep1L
        simp only [hL, nextSecs]
      | _ => rfl
  · obtain ⟨h1, h2⟩ := implL_len S e emb false sh Y t s z hz
    rcases t with x | q'
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
      rw [h2 rfl]; exact hs
    · simp only [Sum.isRight_inr, ite_true] at hc ⊢
      omega

omit [DecidableEq M] in
/-- **Coins are a uniform list**, on the signing phase from the start. -/
theorem coins_eq_list [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (Sh n π Dh F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c0 : Ch Dh F) :
    (simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L =>
        (fun z => (z.1, (z.2.1.1, z.2.2))) <$>
          (simulateQ (implL S e emb false sh Y) oa).run ((St5.init, L), c0)) := by
  classical
  have := Fintype.ofFinite F
  let : MeasurableSpace (α × (St5 n π F G M × Ch Dh F)) := ⊤
  have h := (intertwinesL S e emb hπ len sh Y).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa (St5.init, c0) trivial
    (fun a s' => (pure (a, (s'.1.1, s'.2)) : ProbComp _))
  have hcnt : cnt (St5.init : St5 n π F G M) = 0 := by simp [cnt, St5.init]
  have e1 : (simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) =ᵈ
      ((simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) >>= fun z =>
        fillL len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _)) := by
    have h2 := EvalDistEq.bind_right ((simulateQ (implC S e emb sh Y) oa).run (St5.init, c0))
      (f := fun z => fillL len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _))
      (g := fun z => (pure z : ProbComp _)) fun z => by
        unfold fillL
        simp only [bind_map_left]
        exact Frost.Plain.PedPoP.bind_const_evalDistEq' _ _
    rw [bind_pure] at h2
    exact h2.symm
  refine e1.trans ((EvalDistEq.of_evalDist_eq h).trans ?_)
  unfold fillL
  simp only [hcnt, Nat.sub_zero, bind_map_left]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun L hL => ?_
  have hlen := Frost.ROM.length_of_mem_support_unifList hL
  have hf := (fallback_eq S e emb sh Y oa q hq ((St5.init, L), c0) (by simp [hlen, hql])).bind_left
    (fun z => (pure (z.1, (z.2.1.1, z.2.2)) : ProbComp _))
  simpa [map_eq_bind_pure_comp] using hf

end budget

end Frost.Fig5
