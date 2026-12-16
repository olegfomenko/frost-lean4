import Frost.Fig5.PedPoP.DealerList
import Frost.Fewer.Wrap

/-!
  # FROST-Interactive, exact Fig. 5, with fewer corruptions

  `Frost.Fig5.Theorem5` proves FROST-Interactive (KG20 Figs. 4–5, trusted dealer, strong win
  `Win5`) unforgeable under OMDL when exactly `t − 1` participants are corrupted. Here the
  threshold is `c + m + 1` and only the `c` participants `e` are corrupted (`realGame5F`, the body
  of `realGame5` with a dealer polynomial of `c + m + 1` coefficients). The reduction is a
  **wrapper** (`wrap5`): a forger against `e' : Fin (c + m) ↪ Fin n` extending `e`, which plays the
  `m` anchors (corrupted in `e'`, honest in `e`) honestly itself and forwards everything else.

  **The coupling is at the level of the list games, against a fixed random function.**
  * `realGame5F_L2`: the coin game equals the game in which the anchors' batch secrets are popped
    from one uniform list `L1` and the other honest participants' from a second `L2`
    (`realGame5L2`; intertwining `intertwinesL2`, fallback `fallback2_eq`, as in
    `Frost.Fig5.PedPoP.List` with two counters).
  * On the other side, `realGame5_L` (`Frost.Fig5.PedPoP.DealerList`) turns the wrapper's game
    into the list game with `L2`; the wrapper's tape carries `L1`.
  * Both are coin-free random-oracle computations, hence (`lazy_eq_eager`) deterministic runs
    against a uniform `H`. `local5`: a request to participant `i` depends only on `i`'s part of
    the state and the offsets. With it, `hstep` checks one step of `sim_wrap`
    (`Frost.Fewer.Wrap`) for the relation `Rel`: the anchors' parts agree with the wrapper's
    state, the others' with the game's, offsets agree, the game's records are among the forger's
    game's, and the fix flag of the wrapper mirrors the forger's game (`setOff` is forwarded only
    while it is unset; a forwarded `sign2` that completes sets it). `win_wrap`: pointwise in
    `H` and the lists, the wrapper wins whenever the forger wins (strong win: no record on the
    forgery's `(m, R)`).
  * `wrap5_bound`: the wrapper makes `q_H + q_O (2n + 2)` hash queries and `q_O` requests.

  Checked claims: `realGame5F_L2`, `local5`, `win_wrap`, `fewer_le`, `wrap5_bound`,
  `frostFig5_omdl_fewer`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.Fig5

open Frost.DKG Frost.Plain Frost.Inter Frost.Fig5

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (anc : Fin n → Bool)

/-! ## Requests by participant -/

/-- The participant a request is addressed to (none for `setOff`). -/
def partQ : Q5 n π F G M → Option (Fin n)
  | .prep1 i => some i
  | .prep2 i _ => some i
  | .prep3 i _ => some i
  | .sign1 i _ _ => some i
  | .sign2 i _ _ => some i
  | .setOff _ _ => none

/-- A request addressed to an anchor. -/
def ancQ (q : Q5 n π F G M) : Bool := (partQ q).elim false anc

/-- Whether an answer fixes the offsets: a completed `sign2`. -/
def flagQ : (q : Q5 n π F G M) → Q5.Range q → Bool
  | .sign2 _ _ _, a => a.isSome
  | .prep1 _, _ => false
  | .prep2 _ _, _ => false
  | .prep3 _ _, _ => false
  | .sign1 _ _ _, _ => false
  | .setOff _ _, _ => false

/-! ## The game with two lists of batch secrets -/

section two

variable [SampleableType F]

/-- The honest participants with the batch secrets of the anchors (`anc`) from the first list
and those of the others from the second. -/
noncomputable def honest5L2 (fb : Bool) (sh : Fin n → F) (Y : G) :
    QueryImpl (G5S n π F G M) (StateT (St5 n π F G M × (List (Secs π F) × List (Secs π F)))
      (OracleComp (RS5 n π F G M))) := fun q s =>
  if ancQ anc q then
    (fun z => (z.1, (z.2.1, (z.2.2, s.2.2)))) <$> (honest5L S e fb sh Y q).run (s.1, s.2.1)
  else
    (fun z => (z.1, (z.2.1, (s.2.1, z.2.2)))) <$> (honest5L S e fb sh Y q).run (s.1, s.2.2)

/-- The signing phase with two lists, on the game's domain. -/
noncomputable def implL2 (fb : Bool) (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M)
      (StateT ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch (D5 n π F G M) F)
        ProbComp)
  | .inl x => roE x
  | .inr q => runE (Dh := D5 n π F G M) id (honest5L2 S e anc fb sh Y q).run

/-- The batches round 1 has started for the anchors. -/
def cntA (st : St5 n π F G M) : ℕ := (∑ i, if anc i then st.nxt i else 0) / π

/-- The batches round 1 has started for the others. -/
def cntN (st : St5 n π F G M) : ℕ := (∑ i, if anc i then 0 else st.nxt i) / π

/-- **The fill** with two lists. -/
noncomputable def fill2 (len : ℕ) (s : St5 n π F G M × Ch (D5 n π F G M) F) :
    ProbComp ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch (D5 n π F G M) F) := do
  let L1 ← Frost.ROM.unifList (Secs π F) (len - cntA anc s.1)
  let L2 ← Frost.ROM.unifList (Secs π F) (len - cntN anc s.1)
  pure ((s.1, (L1, L2)), s.2)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- A round-1 request `prep1 i` is addressed to an anchor exactly when `anc i` holds. -/
theorem ancQ_prep1 (i : Fin n) : ancQ (π := π) (F := F) (G := G) (M := M) anc (.prep1 i) = anc i :=
  rfl

omit [DecidableEq M] in
/-- Every request but round 1 runs on the honest state alone. -/
theorem honest5L2_ne (fb : Bool) (sh : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (hq : ∀ i, q ≠ .prep1 i) (s : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    (honest5L2 S e anc fb sh Y q).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (honest5 S e sh Y q).run s.1 := by
  classical
  change (if ancQ anc q then _ else _) = _
  rw [honest5L_ne S e fb sh Y q hq, honest5L_ne S e fb sh Y q hq]
  split_ifs <;> simp [Functor.map_map]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
theorem sum_upd (f : Fin n → ℕ) (i : Fin n) (p : Fin n → Bool) :
    (∑ j, if p j then Function.update f i (f i + π) j else 0) =
      (∑ j, if p j then f j else 0) + if p i then π else 0 := by
  have h : ∀ j, (if p j then Function.update f i (f i + π) j else 0) =
      (if p j then f j else 0) + if j = i then (if p i then π else 0) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; by_cases hp : p j <;> simp [hp]
    · simp [hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- After round 1 of participant `i` (the state `st1'`), the anchors' batch counter `cntA` is one
larger if `i` is an anchor and unchanged otherwise (for `π > 0`). `intertwinesL2` uses it to keep
the counter in step with the anchors' list. -/
theorem cntA_st1' (hπ : 0 < π) (st : St5 n π F G M) (i : Fin n) (sec : Secs π F) (Kh : F) :
    cntA anc (st1' st i sec Kh) = cntA anc st + if anc i then 1 else 0 := by
  unfold cntA st1'
  simp only
  rw [sum_upd]
  split_ifs
  · rw [Nat.add_div_right _ hπ]
  · simp

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- After round 1 of participant `i` (the state `st1'`), the other participants' batch counter
`cntN` is one larger if `i` is not an anchor and unchanged otherwise (for `π > 0`). -/
theorem cntN_st1' (hπ : 0 < π) (st : St5 n π F G M) (i : Fin n) (sec : Secs π F) (Kh : F) :
    cntN anc (st1' st i sec Kh) = cntN anc st + if anc i then 0 else 1 := by
  unfold cntN st1'
  simp only
  have h := sum_upd (π := π) st.nxt i (fun j => !anc j)
  simp only [Bool.not_eq_true'] at h
  have e1 : ∀ f : Fin n → ℕ, (∑ j, if anc j = false then f j else 0) =
      ∑ j, if anc j then 0 else f j := fun f => Finset.sum_congr rfl fun j _ => by
    cases anc j <;> simp
  rw [e1, e1] at h
  rw [h]
  cases hi : anc i
  · simp only [ite_true, Bool.false_eq_true, ite_false]; rw [Nat.add_div_right _ hπ]
  · simp

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- A step keeping both counters commutes with the fill. -/
theorem fill_commute2 {β : Type} (len : ℕ) (s : St5 n π F G M × Ch (D5 n π F G M) F)
    (A : ProbComp (β × (St5 n π F G M × Ch (D5 n π F G M) F)))
    (hA : ∀ z ∈ support A, cntA anc z.2.1 = cntA anc s.1 ∧ cntN anc z.2.1 = cntN anc s.1)
    (B : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch (D5 n π F G M) F →
      ProbComp (β × ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) ×
        Ch (D5 n π F G M) F)))
    (hB : ∀ L1 L2, B ((s.1, (L1, L2)), s.2) =
      (fun z => (z.1, ((z.2.1, (L1, L2)), z.2.2))) <$> A) :
    (A >>= fun z => fill2 anc len z.2 >>= fun s' => pure (z.1, s')) =ᵈ
      (fill2 anc len s >>= B) := by
  unfold fill2
  simp only [bind_assoc, pure_bind, hB]
  refine (OracleComp.EvalDistEq.bind_congr_of_support A (g := fun z =>
    Frost.ROM.unifList (Secs π F) (len - cntA anc s.1) >>= fun L1 =>
      Frost.ROM.unifList (Secs π F) (len - cntN anc s.1) >>= fun L2 =>
      (pure (z.1, ((z.2.1, (L1, L2)), z.2.2)) : ProbComp _)) fun z hz => ?_).trans ?_
  · rw [(hA z hz).1, (hA z hz).2]
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L1 => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L2 => ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem runE_mapF {σ σ' α : Type} (p : σ' → OracleComp (RS5 n π F G M) (α × σ'))
    (q : σ → OracleComp (RS5 n π F G M) (α × σ)) (s : σ) (s' : σ') (h : σ' → σ)
    (hq : q s = (fun z => (z.1, h z.2)) <$> p s') (c : Ch (D5 n π F G M) F) :
    runE (Dh := D5 n π F G M) id q (s, c) =
      (fun z => (z.1, (h z.2.1, z.2.2))) <$> runE (Dh := D5 n π F G M) id p (s', c) := by
  unfold runE
  simp only [hq]
  simp [map_eq_bind_pure_comp]

theorem runE_L2_prep1 (i : Fin n) (s : St5 n π F G M × Ch (D5 n π F G M) F)
    (hc : i ∉ corrSet e ∧ s.1.pend i = none) (sh : Fin n → F) (Y : G)
    (L1 L2 : List (Secs π F)) :
    runE (Dh := D5 n π F G M) id (honest5L2 S e anc true sh Y (.prep1 i)).run
        ((s.1, (L1, L2)), s.2) =
      (simulateQ (D5 n π F G M →ₒ F).romImpl (simulateQ (embR (Dh := D5 n π F G M) id)
        (nextSecs (n := n) (G := G) (M := M) true (if anc i then L1 else L2)))).run s.2 >>= fun x =>
      ((D5 n π F G M →ₒ F).randomOracle (qThree (batch5 S x.1))).run x.2 >>= fun w =>
        pure (some w.1, ((st1' s.1 i x.1 w.1,
          if anc i then (L1.tail, L2) else (L1, L2.tail)), w.2)) := by
  cases hA : anc i
  · rw [runE_mapF (p := prep1L S e true i) (s' := (s.1, L2))
      (h := fun z => (z.1, (L1, z.2))) (hq := by
        change (if ancQ anc (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i) then _ else _) = _
        rw [ancQ_prep1, hA]; rfl)]
    rw [runE_prep1L S e id i ((s.1, L2), s.2) hc]
    simp [map_eq_bind_pure_comp]
  · rw [runE_mapF (p := prep1L S e true i) (s' := (s.1, L1))
      (h := fun z => (z.1, (z.2, L2))) (hq := by
        change (if ancQ anc (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i) then _ else _) = _
        rw [ancQ_prep1, hA]; rfl)]
    rw [runE_prep1L S e id i ((s.1, L1), s.2) hc]
    simp [map_eq_bind_pure_comp]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem swap3 {α β γ δ : Type} (X : ProbComp α) (Y : α → ProbComp β) (Z : ProbComp γ)
    (K : α → β → γ → ProbComp δ) :
    (Z >>= fun c => X >>= fun a => Y a >>= fun b => K a b c) =ᵈ
      (X >>= fun a => Y a >>= fun b => Z >>= fun c => K a b c) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun a => ?_)
  exact EvalDistEq.bind_bind_swap _ _ _

/-- **The two-list game intertwines with the coin game.** -/
theorem intertwinesL2 [Finite F] (hπ : 0 < π) (len : ℕ) (sh : Fin n → F) (Y : G) :
    QueryImpl.IntertwinesOn (fun _ => True) (fill2 anc len) (implC S e (Dh := D5 n π F G M) id sh Y)
      (implL2 S e anc true sh Y) := by
  have := Fintype.ofFinite F
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t s _ => ?_
  rcases t with x | q
  · refine fill_commute2 anc len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
    · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
      simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz; exact ⟨rfl, rfl⟩
    · change (roE x : StateT _ ProbComp F) ((s.1, (L1, L2)), s.2) =
        (fun z => (z.1, ((z.2.1, (L1, L2)), z.2.2))) <$>
          (roE x : StateT (St5 n π F G M × Ch (D5 n π F G M) F) ProbComp F) s
      simp [roE, map_eq_bind_pure_comp]
  · by_cases hq1 : ∃ i, q = .prep1 i
    · obtain ⟨i, rfl⟩ := hq1
      change (runE (Dh := D5 n π F G M) id (prep1G S e (π := π) (M := M) i) s >>= _) =ᵈ
        (fill2 anc len s >>= fun s' =>
          runE (Dh := D5 n π F G M) id (honest5L2 S e anc true sh Y (.prep1 i)).run s')
      by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none
      · rw [runE_prep1G S e id i s hc]
        unfold fill2
        simp only [bind_assoc, pure_bind, runE_L2_prep1 S e anc i s hc sh Y, cntA_st1' anc hπ,
          cntN_st1' anc hπ]
        cases hA : anc i
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          rcases hk : len - cntN anc s.1 with _ | k
          · have hk' : len - (cntN anc s.1 + 1) = 0 := by omega
            simp only [hk', Frost.ROM.unifList, pure_bind, nextSecs, ite_true, List.tail_nil]
            rw [simulateQ_embR_liftComp, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run]
            simp only [bind_map_left, id_eq]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_bind_swap _ _ _)
          · have hk' : len - (cntN anc s.1 + 1) = k := by omega
            simp only [hk', Frost.ROM.unifList, bind_assoc, pure_bind, nextSecs, simulateQ_pure,
              StateT.run_pure, List.tail_cons, id_eq]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              ((EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L1 =>
                EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _))
        · simp only [ite_true, Nat.add_zero]
          rcases hk : len - cntA anc s.1 with _ | k
          · have hk' : len - (cntA anc s.1 + 1) = 0 := by omega
            simp only [hk', Frost.ROM.unifList, pure_bind, nextSecs, ite_true, List.tail_nil]
            rw [simulateQ_embR_liftComp, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run]
            simp only [bind_map_left, id_eq]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_bind_swap _ _ _)
          · have hk' : len - (cntA anc s.1 + 1) = k := by omega
            simp only [hk', Frost.ROM.unifList, bind_assoc, pure_bind, nextSecs, simulateQ_pure,
              StateT.run_pure, List.tail_cons]
            refine EvalDistEq.bind_right _ fun sec => ?_
            refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun vs => ?_)
            exact EvalDistEq.bind_bind_swap _ _ _
      · have h0 : runE (Dh := D5 n π F G M) id (prep1G S e (π := π) (M := M) i) s =
            pure (none, s) := by
          unfold runE prep1G; rw [ite_eq_right hc]; simp
        refine fill_commute2 anc len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
        · rw [h0] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨rfl, rfl⟩
        · rw [h0]
          have hp : ∀ L, prep1L S e true i (s.1, L) = pure (none, (s.1, L)) := fun L => by
            unfold prep1L; rw [ite_eq_right hc]
          change runE (Dh := D5 n π F G M) id (fun s' => if ancQ anc (Q5.prep1 (π := π) (F := F)
            (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
              prep1L S e true i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
              prep1L S e true i (s'.1, s'.2.2)) ((s.1, (L1, L2)), s.2) = _
          unfold runE
          simp only [ancQ_prep1]
          split_ifs <;> simp [hp]
    · have hq : ∀ i, q ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
      refine fill_commute2 anc len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
      · have := runE_mem id _ s z hz
        have h := honest5_nxt S e sh Y q hq s.1 _ this
        unfold cntA cntN; rw [h]; exact ⟨rfl, rfl⟩
      · change runE (Dh := D5 n π F G M) id (honest5L2 S e anc true sh Y q).run _ = _
        exact runE_mapF (p := (honest5 S e sh Y q).run) (q := (honest5L2 S e anc true sh Y q).run)
          (s := (s.1, (L1, L2))) (s' := s.1) (h := fun st => (st, (L1, L2)))
          (honest5L2_ne S e anc true sh Y q hq (s.1, (L1, L2))) s.2

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem prep1L_list (fb : Bool) (i : Fin n) (s : St5 n π F G M × List (Secs π F)) :
    ∀ y ∈ support (prep1L S e fb i s), s.2.length ≤ y.2.2.length + 1 := by
  intro y hy
  unfold prep1L at hy
  split_ifs at hy
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, -, _, -, rfl⟩ := hy
    simp only [List.length_tail]; omega
  · simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp

theorem implL2_len (fb : Bool) (sh : Fin n → F) (Y : G) (t : (S5 n π F G M).Domain)
    (s : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch (D5 n π F G M) F) :
    ∀ z ∈ support ((implL2 S e anc fb sh Y t).run s),
      s.1.2.1.length ≤ z.2.1.2.1.length + 1 ∧ s.1.2.2.length ≤ z.2.1.2.2.length + 1 ∧
        (t.isRight = false → z.2.1.2 = s.1.2) := by
  intro z hz
  rcases t with x | q
  · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
    simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨by simp, by simp, fun _ => rfl⟩
  · refine ⟨?_, ?_, fun h => by simp at h⟩ <;>
    · have hz' := runE_mem id _ s z hz
      by_cases hq1 : ∃ i, q = .prep1 i
      · obtain ⟨i, rfl⟩ := hq1
        change (z.1, z.2.1) ∈ support (if ancQ anc (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i)
          then _ else _) at hz'
        split_ifs at hz' <;>
        · rw [support_map, Set.mem_image] at hz'
          obtain ⟨w, hw, h⟩ := hz'
          have := prep1L_list S e fb i _ w hw
          have h2 := congrArg (fun p => p.2) h
          simp only at h2
          rw [← h2]
          simp only at this ⊢
          omega
      · have hq : ∀ i, q ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
        rw [honest5L2_ne S e anc fb sh Y q hq, support_map, Set.mem_image] at hz'
        obtain ⟨w, -, h⟩ := hz'
        have h2 := congrArg (fun p => p.2.2) h
        simp only at h2
        rw [← h2]
        omega

/-- **The coin fallback is never used** when both lists are as long as the request bound. -/
theorem fallback2_eq (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α)
    (q : ℕ) (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q)
    (s : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch (D5 n π F G M) F)
    (hs1 : q ≤ s.1.2.1.length) (hs2 : q ≤ s.1.2.2.length) :
    (simulateQ (implL2 S e anc true sh Y) oa).run s =ᵈ
      (simulateQ (implL2 S e anc false sh Y) oa).run s := by
  rw [isQueryBoundP_iff_isQueryBound_if] at hq
  refine OracleComp.ProgramLogic.Relational.evalDistEq_simulateQ_run_of_impl_eq_queryBound _ _
    (fun s b => b ≤ s.1.2.1.length ∧ b ≤ s.1.2.2.length) _ _ oa q hq (fun t s b hs hc => ?_)
    (fun t s b hs hc z hz => ?_) s ⟨hs1, hs2⟩
  · rcases t with x | q'
    · rfl
    · by_cases hq1 : ∃ i, q' = .prep1 i
      · obtain ⟨i, rfl⟩ := hq1
        simp only [Sum.isRight_inr, ite_true] at hc
        obtain ⟨v1, L1, hL1⟩ : ∃ v L, s.1.2.1 = v :: L := by
          rcases h : s.1.2.1 with _ | ⟨v, L⟩
          · have := hs.1; rw [h] at this; simp at this; omega
          · exact ⟨v, L, rfl⟩
        obtain ⟨v2, L2, hL2⟩ : ∃ v L, s.1.2.2 = v :: L := by
          rcases h : s.1.2.2 with _ | ⟨v, L⟩
          · have := hs.2; rw [h] at this; simp at this; omega
          · exact ⟨v, L, rfl⟩
        change runE (Dh := D5 n π F G M) id (fun s' => if ancQ anc (Q5.prep1 (π := π) (F := F)
          (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
            prep1L S e true i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
            prep1L S e true i (s'.1, s'.2.2)) s =
          runE (Dh := D5 n π F G M) id (fun s' => if ancQ anc (Q5.prep1 (π := π) (F := F)
          (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
            prep1L S e false i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
            prep1L S e false i (s'.1, s'.2.2)) s
        unfold runE
        simp only [hL1, hL2, prep1L, nextSecs]
      · have hq : ∀ i, q' ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
        change runE (Dh := D5 n π F G M) id (honest5L2 S e anc true sh Y q').run s =
          runE (Dh := D5 n π F G M) id (honest5L2 S e anc false sh Y q').run s
        unfold runE
        rw [honest5L2_ne S e anc true sh Y q' hq, honest5L2_ne S e anc false sh Y q' hq]
  · obtain ⟨h1, h2, h3⟩ := implL2_len S e anc false sh Y t s z hz
    rcases t with x | q'
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
      rw [h3 rfl]; exact hs
    · simp only [Sum.isRight_inr, ite_true] at hc ⊢
      exact ⟨by have := hs.1; omega, by have := hs.2; omega⟩

/-- **Coins are two uniform lists**, on the signing phase from the start. -/
theorem coins_eq_list2 [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c0 : Ch (D5 n π F G M) F) :
    (simulateQ (implC S e (Dh := D5 n π F G M) id sh Y) oa).run (St5.init, c0) =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L1 => Frost.ROM.unifList (Secs π F) len >>=
        fun L2 => (fun z => (z.1, (z.2.1.1, z.2.2))) <$>
          (simulateQ (implL2 S e anc false sh Y) oa).run ((St5.init, (L1, L2)), c0)) := by
  have := Fintype.ofFinite F
  let : MeasurableSpace (α × (St5 n π F G M × Ch (D5 n π F G M) F)) := ⊤
  have h := (intertwinesL2 S e anc hπ len sh Y).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa (St5.init, c0) trivial
    (fun a s' => (pure (a, (s'.1.1, s'.2)) : ProbComp _))
  have hcA : cntA anc (St5.init : St5 n π F G M) = 0 := by simp [cntA, St5.init]
  have hcN : cntN anc (St5.init : St5 n π F G M) = 0 := by simp [cntN, St5.init]
  have e1 : (simulateQ (implC S e (Dh := D5 n π F G M) id sh Y) oa).run (St5.init, c0) =ᵈ
      ((simulateQ (implC S e (Dh := D5 n π F G M) id sh Y) oa).run (St5.init, c0) >>= fun z =>
        fill2 anc len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _)) := by
    have h2 := EvalDistEq.bind_right
      ((simulateQ (implC S e (Dh := D5 n π F G M) id sh Y) oa).run (St5.init, c0))
      (f := fun z => fill2 anc len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _))
      (g := fun z => (pure z : ProbComp _)) fun z => by
        unfold fill2
        simp only [bind_assoc, pure_bind]
        exact (EvalDistEq.bind_right _ fun _ =>
          Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans
          (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _)
    rw [bind_pure] at h2
    exact h2.symm
  refine e1.trans ((EvalDistEq.of_evalDist_eq h).trans ?_)
  unfold fill2
  simp only [hcA, hcN, Nat.sub_zero, bind_assoc, pure_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun L1 hL1 => ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun L2 hL2 => ?_
  have hlen1 := Frost.ROM.length_of_mem_support_unifList hL1
  have hlen2 := Frost.ROM.length_of_mem_support_unifList hL2
  have hf := (fallback2_eq S e anc sh Y oa q hq ((St5.init, (L1, L2)), c0)
    (by simp [hlen1, hql]) (by simp [hlen2, hql])).bind_left
    (fun z => (pure (z.1, (z.2.1.1, z.2.2)) : ProbComp _))
  simpa [map_eq_bind_pure_comp] using hf

/-! ## The two-list game as a coin-free run -/

/-- The two-list game's oracles, coin-free, on the random oracle. -/
noncomputable def game5L2 (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × (List (Secs π F) × List (Secs π F)))
      (OracleComp (H5 n π F G M)))
  | .inl x => fun st => (fun c => (c, st)) <$> liftM (OracleSpec.query (spec := H5 n π F G M) x)
  | .inr q => fun st => simulateQ liftL5 ((honest5L2 S e anc false sh Y q).run st)

/-- **A run of the two-list game** with the lists `L1` (anchors) and `L2` (the others). -/
noncomputable def oa5L2 (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (L1 L2 : List (Secs π F)) : OracleComp (H5 n π F G M) (Res5 n π F G M) := do
  let z ← (simulateQ (game5L2 S e anc sh Y) (A.main ω (corrupt e sh) Y
    (fun i => sh i • S.g))).run (St5.init, (L1, L2))
  let cv ← liftM
      (OracleSpec.query (spec := H5 n π F G M) (qTwo z.1.2.1 (Y + z.2.1.off.1 • S.g) z.1.1))
  pure ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, cv, Y + z.2.1.off.1 • S.g⟩

omit [DecidableEq M] in
/-- Without the fallback (`fb = false`), a request to the two-list honest participants
`honest5L2` makes no coin query: the batch secrets come from the lists. So the two-list game is a
computation on the random oracle alone (`flatL2`). -/
theorem honest5L2_nocoin (sh : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (s : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    ((honest5L2 S e anc false sh Y q).run s).IsQueryBoundP (fun t => t.isLeft = true) 0 := by
  classical
  change OracleComp.IsQueryBoundP (if ancQ anc q then _ else _) _ _
  split_ifs <;>
  · rw [map_eq_bind_pure_comp]
    exact isQueryBoundP_bind (m := 0) (Frost.Fig5.PedPoP.honest5L_nocoin S e sh Y q _)
      fun _ _ => isQueryBoundP_pure _ _ _

theorem flatL2 (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (S5 n π F G M) α) :
    ∀ st L c, (simulateQ (H5 n π F G M).randomOracle
        ((simulateQ (game5L2 S e anc sh Y) oa).run (st, L))).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implL2 S e anc false sh Y) oa).run ((st, L), c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L c; simp
  | query_bind t k ih =>
    intro st L c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | q
    · have h1 : (simulateQ (H5 n π F G M).randomOracle
          ((game5L2 S e anc sh Y (.inl x)).run (st, L))).run c =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, (st, L)), w.2) := by
        rw [show (game5L2 S e anc sh Y (.inl x)).run (st, L) = (fun c => (c, (st, L))) <$>
          (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map, map_eq_bind_pure_comp]
        rfl
      have h2 : (implL2 S e anc false sh Y (.inl x)).run ((st, L), c) =
          ((H5 n π F G M).randomOracle x).run c >>= fun w => pure (w.1, ((st, L), w.2)) := rfl
      rw [h1, h2]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _ _
    · have h1 : (simulateQ (H5 n π F G M).randomOracle
          ((game5L2 S e anc sh Y (.inr q)).run (st, L))).run c =
          (simulateQ (H5 n π F G M).randomOracle (simulateQ liftL5
            ((honest5L2 S e anc false sh Y q).run (st, L)))).run c := rfl
      have h2 : (implL2 S e anc false sh Y (.inr q)).run ((st, L), c) =
          (simulateQ (H5 n π F G M).romImpl ((honest5L2 S e anc false sh Y q).run (st, L))).run
              c >>=
            fun z => pure (z.1.1, (z.1.2, z.2)) := by
        change runE id (honest5L2 S e anc false sh Y q).run ((st, L), c) = _
        unfold runE
        rw [simulateQ_embR_id]
      rw [h1, h2, nocoin_run5 _ (honest5L2_nocoin S e anc sh Y q (st, L))]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun w => ih _ _ _ _

theorem sign_eq2 [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c0 : (H5 n π F G M).QueryCache) :
    (simulateQ (H5 n π F G M).romImpl ((simulateQ (game5 S e sh Y) oa).run St5.init)).run c0 =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L1 => Frost.ROM.unifList (Secs π F) len >>=
        fun L2 => (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (simulateQ (H5 n π F G M).randomOracle
          ((simulateQ (game5L2 S e anc sh Y) oa).run (St5.init, (L1, L2)))).run c0) := by
  have := Fintype.ofFinite F
  rw [flatC5]
  have h := coins_eq_list2 S e anc hπ sh Y oa len q hql hq c0
  have h2 := h.bind_left (fun z => (pure ((z.1, z.2.1), z.2.2)) : _ → ProbComp _)
  rw [map_eq_bind_pure_comp]
  refine h2.trans ?_
  simp only [flatL2, bind_assoc, map_eq_bind_pure_comp,
    Function.comp_def, pure_bind]
  exact EvalDistEq.rfl

variable [Fintype G] [Fintype M]

/-- **The unforgeability game of FROST-Interactive (exact Fig. 5)** with threshold `T + 1` and
the corrupted participants `e` (any number of them): `realGame5`'s body with a dealer polynomial
of `T + 1` coefficients. -/
noncomputable def realGame5F (T : ℕ) (A : Forger5 n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (H5 n π F G M).romImpl
    (oa5 S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run' ∅
  pure (decide (Win5 S r r.c))

omit [Fintype G] [Fintype M] in
/-- With threshold `c + 1` (the `c = t − 1` corruptions of `Frost.Fig5.Game`) the game is
`realGame5`. -/
theorem realGame5F_self (A : Forger5 n π F G M) : realGame5F S e c A = realGame5 S e A := rfl

/-- The game with the batch secrets from two uniform lists of length `len`. -/
noncomputable def realGame5L2 (T : ℕ) (A : Forger5 n π F G M) (len : ℕ) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ω ← A.gen
  let L1 ← Frost.ROM.unifList (Secs π F) len
  let L2 ← Frost.ROM.unifList (Secs π F) len
  let r ← (simulateQ (H5 n π F G M).randomOracle
    (oa5L2 S e anc A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L1 L2)).run' ∅
  pure (decide (Win5 S r r.c))

omit [Fintype G] [Fintype M] in
/-- **The game with coins is the game with two uniform lists of batch secrets.** -/
theorem realGame5F_L2 [Finite F] (T : ℕ) (hπ : 0 < π) (A : Forger5 n π F G M) {qO : ℕ}
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (len : ℕ) (hql : qO ≤ len) :
    Pr{let b ← realGame5F S e T A}[b = true] = Pr{let b ← realGame5L2 S e anc T A len}[
        b = true] := by
  have := Fintype.ofFinite F
  refine EvalDistEq.prEvent_eq ?_ _
  unfold realGame5F realGame5L2
  refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ω => ?_
  unfold oa5 oa5L2
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, bind_assoc]
  refine ((sign_eq2 S e anc hπ _ _ _ len qO hql (hO _ _ _ _) ∅).bind_left _).trans ?_
  simp only [bind_assoc, bind_map_left]
  refine EvalDistEq.bind_right _ fun L1 => EvalDistEq.bind_right _ fun L2 =>
    EvalDistEq.bind_right _ fun z => ?_
  simp only [hq5, simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
  exact EvalDistEq.rfl

end two

/-! ## Locality of the honest participants -/

section locality

/-- The state of participant `i`. -/
def comp (i : Fin n) (st : St5 n π F G M) :=
  (st.nxt i, st.pend i, st.slots i, st.next i, st.sess i)

/-- The state with only participant `i`'s part (and the offsets) of `st`. -/
def canon (i : Fin n) (st : St5 n π F G M) : St5 n π F G M where
  nxt := Function.update (fun _ => 0) i (st.nxt i)
  pend := Function.update (fun _ => none) i (st.pend i)
  slots := Function.update (fun _ => []) i (st.slots i)
  next := Function.update (fun _ => 0) i (st.next i)
  sess := Function.update (fun _ _ => none) i (st.sess i)
  recs := []
  off := st.off
  fix := false

/-- Transplant participant `i`'s part and the new records of `st'` into `st`, fixing the offsets
if `b`. -/
def tr (i : Fin n) (st : St5 n π F G M) (b : Bool) (st' : St5 n π F G M) : St5 n π F G M :=
  { st with
    nxt := Function.update st.nxt i (st'.nxt i)
    pend := Function.update st.pend i (st'.pend i)
    slots := Function.update st.slots i (st'.slots i)
    next := Function.update st.next i (st'.next i)
    sess := Function.update st.sess i (st'.sess i)
    recs := st.recs ++ st'.recs
    fix := st.fix || b }

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem st5_ext {a b : St5 n π F G M} (h1 : a.nxt = b.nxt) (h2 : a.pend = b.pend)
    (h3 : a.slots = b.slots) (h4 : a.next = b.next) (h5 : a.sess = b.sess) (h6 : a.recs = b.recs)
    (h7 : a.off = b.off) (h8 : a.fix = b.fix) : a = b := by
  cases a; cases b; simp only at *; subst_vars; rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_nxt (i : Fin n) (st : St5 n π F G M) : (canon i st).nxt i = st.nxt i := by
  simp [canon]
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_pend (i : Fin n) (st : St5 n π F G M) : (canon i st).pend i = st.pend i := by
  simp [canon]
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_slots (i : Fin n) (st : St5 n π F G M) :
    (canon i st).slots i = st.slots i := by
  simp [canon]
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_next (i : Fin n) (st : St5 n π F G M) : (canon i st).next i = st.next i := by
  simp [canon]
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_sess (i : Fin n) (st : St5 n π F G M) : (canon i st).sess i = st.sess i := by
  simp [canon]
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_off (i : Fin n) (st : St5 n π F G M) : (canon i st).off = st.off := rfl
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_recs (i : Fin n) (st : St5 n π F G M) : (canon i st).recs = [] := rfl
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
@[simp] theorem canon_fix (i : Fin n) (st : St5 n π F G M) : (canon i st).fix = false := rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem tr_canon (i : Fin n) (st : St5 n π F G M) : tr i st false (canon i st) = st :=
  st5_ext (by simp [tr]) (by simp [tr]) (by simp [tr]) (by simp [tr]) (by simp [tr]) (by simp [tr])
    rfl (by simp [tr])

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pure_pair_eq {ι : Type} {spec : OracleSpec ι} {α β γ : Type} (a : α) (x y : β) (l : γ)
    (h : x = y) : (pure (a, (x, l)) : OracleComp spec _) = pure (a, (y, l)) := by rw [h]

/-- Closes a goal `pure (a, (st, L)) = pure (a, (tr …, L))`. -/
macro "st5_tac" : tactic =>
  `(tactic| (refine pure_pair_eq _ _ _ _ (st5_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
  simp [tr, close5, flagQ]))

variable [SampleableType F]

omit [DecidableEq M] in
/-- **Locality**: a request to participant `i` runs on `i`'s part of the state only (and the
offsets); its effect is transplanted. -/
theorem local5 {d₁ d₂ : ℕ} (e₁ : Fin d₁ ↪ Fin n) (e₂ : Fin d₂ ↪ Fin n) (fb : Bool)
    (sh₁ sh₂ : Fin n → F) (Y : G) (q : Q5 n π F G M) (i : Fin n) (hi : partQ q = some i)
    (he : i ∈ corrSet e₁ ↔ i ∈ corrSet e₂) (hsh : sh₁ i = sh₂ i) (st : St5 n π F G M)
    (L : List (Secs π F)) :
    (honest5L S e₁ fb sh₁ Y q).run (st, L) =
      (fun z => (z.1, (tr i st (flagQ q z.1) z.2.1, z.2.2))) <$>
        (honest5L S e₂ fb sh₂ Y q).run (canon i st, L) := by
  cases q with
  | prep1 i' =>
    cases hi
    change prep1L S e₁ fb i (st, L) = _ <$> prep1L S e₂ fb i (canon i st, L)
    unfold prep1L
    by_cases h : i ∉ corrSet e₁ ∧ st.pend i = none
    · rw [ite_eq_left h, ite_eq_left (by simpa [he] using h)]
      simp only [map_bind, map_pure]
      refine bind_congr fun sec => bind_congr fun Kh => ?_
      st5_tac
    · rw [ite_eq_right h, ite_eq_right (by simpa [he] using h)]
      simp only [map_pure]
      st5_tac
  | prep2 i' Ks =>
    cases hi
    change (fun z => (z.1, (z.2, L))) <$> prep2G S i Ks st = _ <$>
      ((fun z => (z.1, (z.2, L))) <$> prep2G S i Ks (canon i st))
    unfold prep2G
    rw [canon_pend]
    rcases hp : st.pend i with _ | p
    · simp only [map_pure]
      st5_tac
    · simp only
      split_ifs
      · simp only [map_bind, map_pure]
        refine bind_congr fun Φ => bind_congr fun cc => ?_
        st5_tac
      · simp only [map_pure]
        st5_tac
  | prep3 i' LJ =>
    cases hi
    change (fun z => (z.1, (z.2, L))) <$> prep3G S i LJ st = _ <$>
      ((fun z => (z.1, (z.2, L))) <$> prep3G S i LJ (canon i st))
    unfold prep3G
    rw [canon_pend]
    rcases hp : st.pend i with _ | p
    · simp only [map_pure]
      st5_tac
    · simp only
      rcases hΦ : p.Φ with _ | Φ
      · simp only [map_pure]
        st5_tac
      · simp only [map_bind, map_pure]
        refine bind_congr fun ok => ?_
        cases ok <;> st5_tac
  | sign1 i' m B =>
    cases hi
    change (fun z => (z.1, (z.2, L))) <$> sign1G e₁ i m B st = _ <$>
      ((fun z => (z.1, (z.2, L))) <$> sign1G e₂ i m B (canon i st))
    unfold sign1G
    by_cases hc : i ∈ corrSet e₁
    · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
      simp only [map_pure]
      st5_tac
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (he.mpr h)), canon_slots, canon_next]
      rcases hs : (st.slots i)[st.next i]? with _ | sl
      · simp only [map_pure]
        st5_tac
      · simp only
        split_ifs
        · simp only [map_bind, map_pure]
          refine bind_congr fun hρ => ?_
          st5_tac
        · simp only [map_pure]
          st5_tac
  | sign2 i' j ρs =>
    cases hi
    change (fun z => (z.1, (z.2, L))) <$> sign2G S sh₁ Y i j ρs st = _ <$>
      ((fun z => (z.1, (z.2, L))) <$> sign2G S sh₂ Y i j ρs (canon i st))
    unfold sign2G
    rw [canon_sess, canon_slots, canon_off, hsh]
    rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩ <;> rcases hsl : (st.slots i)[j]? with _ | sl
    · simp only [map_pure]
      st5_tac
    · simp only [map_pure]
      st5_tac
    · simp only [map_pure]
      st5_tac
    · simp only
      split_ifs
      · simp only [map_bind, map_pure]
        refine bind_congr fun cc => ?_
        st5_tac
      · simp only [map_pure]
        st5_tac
  | setOff Δ δ => cases hi

end locality

/-! ## The wrapper -/

section wrap

variable [SampleableType F]

/-- A forwarded query. -/
def fwdQ (t : (S5 n π F G M).Domain) : OracleComp (S5 n π F G M) ((S5 n π F G M).Range t) :=
  liftM (OracleSpec.query (spec := S5 n π F G M) t)

/-- A forwarded request; the wrapper's offsets are fixed once a forwarded `sign2` completes. -/
def fwdR (q : Q5 n π F G M) :
    StateT (St5 n π F G M × List (Secs π F)) (OracleComp (S5 n π F G M)) (Q5.Range q) := fun s =>
  (fun a => (a, ({ s.1 with fix := s.1.fix || flagQ q a }, s.2))) <$>
    (fwdQ (.inr q) : OracleComp (S5 n π F G M) (Q5.Range q))

/-- The wrapper's answer to a request not addressed to an anchor: forwarded, except that
`setOff` is forwarded only while the wrapper's offsets are not fixed. -/
def wrapR : (q : Q5 n π F G M) →
    StateT (St5 n π F G M × List (Secs π F)) (OracleComp (S5 n π F G M)) (Q5.Range q)
  | .setOff Δ δ => fun s => if s.1.fix then pure ((), s) else
      (fun _ => ((), (setOff5 s.1 Δ δ, s.2))) <$>
        (fwdQ (.inr (.setOff Δ δ)) : OracleComp (S5 n π F G M) Unit)
  | .prep1 i => fwdR (.prep1 i)
  | .prep2 i Ks => fwdR (.prep2 i Ks)
  | .prep3 i LJ => fwdR (.prep3 i LJ)
  | .sign1 i m B => fwdR (.sign1 i m B)
  | .sign2 i j ρs => fwdR (.sign2 i j ρs)

/-- **The wrapper's handler**: hash queries are forwarded; requests to an anchor are answered by
the honest code of Fig. 5 (shares `cs`, batch secrets from the wrapper's list) on the wrapper's
own state, its hash queries forwarded; every other request goes to the game. -/
noncomputable def wrapI (cs : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M)
      (StateT (St5 n π F G M × List (Secs π F)) (OracleComp (S5 n π F G M)))
  | .inl x => fun s => (fun v => (v, s)) <$> (fwdQ (.inl x) : OracleComp (S5 n π F G M) F)
  | .inr q => fun s => if ancQ anc q then
      simulateQ (fwdL (spec₂ := G5S n π F G M))
          (simulateQ liftL5 ((honest5L S e false cs Y q).run s))
    else wrapR q s

end wrap

/-- The anchors: corrupted in `e'`, honest in `e`. -/
def ancOf {c' : ℕ} (e' : Fin c' ↪ Fin n) (i : Fin n) : Bool :=
  decide (i ∈ corrSet e' ∧ i ∉ corrSet e)

/-- **The wrapper reduction.** For a forger `A` against `e`, a forger against `e'`
(`corrSet e ⊆ corrSet e'`): its tape is `A`'s and a uniform list of `len` batch secrets; it plays
the anchors (`ancOf e e'`) honestly itself and forwards everything else, passing `A` the shares of
`e`. -/
@[reducible] noncomputable def wrap5 [SampleableType F] {c' : ℕ} (e' : Fin c' ↪ Fin n) (len : ℕ)
    (A : Forger5 n π F G M) : Forger5 n π F G M where
  Tape := A.Tape × List (Secs π F)
  gen := do
    let ω ← A.gen
    let L ← Frost.ROM.unifList (Secs π F) len
    pure (ω, L)
  main := fun ω' cs Y Ys => Prod.fst <$> (simulateQ (wrapI S e (ancOf e e') cs Y)
    (A.main ω'.1 (fun i => if i ∈ corrSet e then cs i else 0) Y Ys)).run (St5.init, ω'.2)

/-! ## The coupling, against a fixed function -/

section couple

variable [SampleableType F] {d' : ℕ} (e' : Fin d' ↪ Fin n) (H : D5 n π F G M → F)

/-- The two-list game's handler against `H`. -/
noncomputable def I1 (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × (List (Secs π F) × List (Secs π F))) Id) :=
  fun t s => (runH H ((game5L2 S e anc sh Y t).run s) []).1

/-- The list game's handler against `H`. -/
noncomputable def I3 (sh : Fin n → F) (Y : G) :
    QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × List (Secs π F)) Id) :=
  fun t s => (runH H ((game5L S e' sh Y t).run s) []).1

/-- **The coupling relation** between the two-list game's state, the wrapper's and the list
game's. -/
structure Rel (sC : St5 n π F G M × (List (Secs π F) × List (Secs π F)))
    (sB sG : St5 n π F G M × List (Secs π F)) : Prop where
  ca : ∀ i, anc i = true → comp i sC.1 = comp i sB.1
  cn : ∀ i, anc i = false → comp i sC.1 = comp i sG.1
  offB : sB.1.off = sC.1.off
  offG : sG.1.off = sC.1.off
  fixB : sB.1.fix = sC.1.fix
  fixG : sG.1.fix = true → sC.1.fix = true
  recs : ∀ r ∈ sG.1.recs, r ∈ sC.1.recs
  l1 : sB.2 = sC.2.1
  l2 : sG.2 = sC.2.2

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- The output of `f <$> oa` against `H` is `f` of the output of `oa`, from any log `L`. -/
theorem runH_map' {D α β : Type} [DecidableEq D] (H : D → F) (f : α → β)
    (oa : OracleComp (D →ₒ F) α) (L : List D) :
    (runH H (f <$> oa) L).1 = f (runH H oa L).1 := by
  rw [map_eq_bind_pure_comp, runH_bind]; rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- Two states with the same part of participant `i` (`comp i`) and the same offsets have the same
`canon i`. By `local5`, a request to `i` then runs alike on both. -/
theorem canon_congr {i : Fin n} {a b : St5 n π F G M} (h : comp i a = comp i b)
    (ho : a.off = b.off) : canon i a = canon i b := by
  simp only [comp, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [canon, h1, h2, h3, h4, h5, ho]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- The part of participant `j` after transplanting `i`'s part of `X` into `st` (`tr i st b X`):
`X`'s part if `j = i`, and `st`'s part otherwise. -/
theorem comp_tr (i j : Fin n) (st X : St5 n π F G M) (b : Bool) :
    comp j (tr i st b X) = if j = i then comp i X else comp j st := by
  by_cases h : j = i
  · subst h; simp [comp, tr]
  · simp [comp, tr, h]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem comp_setOff (j : Fin n) (st : St5 n π F G M) (Δ : F) (δ : Fin n → F) :
    comp j (setOff5 st Δ δ) = comp j st := by
  unfold setOff5; split <;> rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem ancQ_some {q : Q5 n π F G M} (h : ancQ anc q = true) :
    ∃ i, partQ q = some i ∧ anc i = true := by
  unfold ancQ at h
  cases hp : partQ q with
  | none => rw [hp] at h; simp at h
  | some i => rw [hp] at h; exact ⟨i, rfl, h⟩

theorem I3_inl (sh : Fin n → F) (Y : G) (x : D5 n π F G M) (s : St5 n π F G M × List (Secs π F)) :
    ((I3 S e' H sh Y (.inl x)).run s : Id _) = (H x, s) := by
  change (runH H ((fun c => (c, s)) <$> liftM (OracleSpec.query (spec := H5 n π F G M) x)) []).1 = _
  rw [runH_map', show (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) =
    liftM (OracleSpec.query (spec := H5 n π F G M) x) >>= pure from (bind_pure _).symm,
    runH_query_bind, runH_pure]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem sim_fwdQ {α : Type}
    (I : QueryImpl (S5 n π F G M) (StateT (St5 n π F G M × List (Secs π F)) Id))
    (t : (S5 n π F G M).Domain) (f : (S5 n π F G M).Range t → α)
        (s : St5 n π F G M × List (Secs π F)) :
    ((simulateQ I (f <$> fwdQ t)).run s : Id _) = (f ((I t).run s).1, ((I t).run s).2) := by
  rw [simulateQ_map]
  unfold fwdQ
  rw [simulateQ_spec_query]
  rfl

theorem I1_inr (sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (i : Fin n) (hi : partQ q = some i)
    (s : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    ((I1 S e anc H sh Y (.inr q)).run s : Id _) =
      if anc i then
        ((runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2.1))) []).1.1,
          (tr i s.1 (flagQ q (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
              (canon i s.1, s.2.1))) []).1.1)
            (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2.1)))
                []).1.2.1,
          ((runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
              (canon i s.1, s.2.1))) []).1.2.2, s.2.2)))
      else
        ((runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2.2))) []).1.1,
          (tr i s.1 (flagQ q (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
              (canon i s.1, s.2.2))) []).1.1)
            (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2.2)))
                []).1.2.1,
          (s.2.1, (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
              (canon i s.1, s.2.2))) []).1.2.2))) := by
  change (runH H (simulateQ liftL5 (if ancQ anc q then _ else _)) []).1 = _
  have ha : ancQ anc q = anc i := by simp [ancQ, hi]
  rw [ha]
  split_ifs
  · rw [local5 S e e false sh sh Y q i hi Iff.rfl rfl, Functor.map_map, simulateQ_map, runH_map']
  · rw [local5 S e e false sh sh Y q i hi Iff.rfl rfl, Functor.map_map, simulateQ_map, runH_map']

theorem I3_inr (sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (i : Fin n) (hi : partQ q = some i)
    (he : i ∈ corrSet e' ↔ i ∈ corrSet e) (s : St5 n π F G M × List (Secs π F)) :
    ((I3 S e' H sh Y (.inr q)).run s : Id _) =
      ((runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2))) []).1.1,
        (tr i s.1 (flagQ q (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
            (canon i s.1, s.2))) []).1.1)
          (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2))) []).1.2.1,
        (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i s.1, s.2)))
            []).1.2.2)) := by
  change (runH H (simulateQ liftL5 ((honest5L S e' false sh Y q).run s)) []).1 = _
  rw [show s = (s.1, s.2) from rfl, local5 S e' e false sh sh Y q i hi he rfl, simulateQ_map,
      runH_map']

theorem wrap_anc (cs sh : Fin n → F) (Y : G) (q : Q5 n π F G M) (i : Fin n) (hi : partQ q = some i)
    (hai : anc i = true) (hcs : cs i = sh i) (sB sG : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (I3 S e' H sh Y) ((wrapI S e anc cs Y (.inr q)).run sB)).run sG : Id _) =
      (((runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i sB.1, sB.2))) []).1.1,
        (tr i sB.1 (flagQ q (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run
            (canon i sB.1, sB.2))) []).1.1)
          (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i sB.1, sB.2)))
              []).1.2.1,
        (runH H (simulateQ liftL5 ((honest5L S e false sh Y q).run (canon i sB.1, sB.2)))
            []).1.2.2)),
        sG) := by
  have ha : ancQ anc q = true := by simp [ancQ, hi, hai]
  change (simulateQ (I3 S e' H sh Y) (if ancQ anc q then _ else _)).run sG = _
  rw [ite_eq_left ha, sim_fwd_pure H _ (fun x s => I3_inl S e' H sh Y x s) _ sG [],
    show sB = (sB.1, sB.2) from rfl, local5 S e e false cs sh Y q i hi Iff.rfl hcs, simulateQ_map,
    runH_map']

/-- **One step of the coupling.** -/
theorem hstep (sh cs : Fin n → F) (Y : G) (hcs : ∀ i, anc i = true → cs i = sh i)
    (he : ∀ i, anc i = false → (i ∈ corrSet e' ↔ i ∈ corrSet e))
    (t : (S5 n π F G M).Domain) (sC : St5 n π F G M × (List (Secs π F) × List (Secs π F)))
    (sB sG : St5 n π F G M × List (Secs π F)) (hR : Rel anc sC sB sG) :
    ((I1 S e anc H sh Y t).run sC : Id _).1 =
        ((simulateQ (I3 S e' H sh Y) ((wrapI S e anc cs Y t).run sB)).run sG : Id _).1.1 ∧
      Rel anc ((I1 S e anc H sh Y t).run sC : Id _).2
        ((simulateQ (I3 S e' H sh Y) ((wrapI S e anc cs Y t).run sB)).run sG : Id _).1.2
        ((simulateQ (I3 S e' H sh Y) ((wrapI S e anc cs Y t).run sB)).run sG : Id _).2 := by
  rcases t with x | q
  · have h1 : ((I1 S e anc H sh Y (.inl x)).run sC : Id _) = (H x, sC) := by
      change (runH H ((fun c => (c, sC)) <$>
        liftM (OracleSpec.query (spec := H5 n π F G M) x)) []).1 = _
      rw [runH_map', show (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) =
        liftM (OracleSpec.query (spec := H5 n π F G M) x) >>= pure from (bind_pure _).symm,
        runH_query_bind, runH_pure]
    have h3 : ((simulateQ (I3 S e' H sh Y) ((wrapI S e anc cs Y (.inl x)).run sB)).run sG : Id _) =
        ((H x, sB), sG) := by
      change ((simulateQ (I3 S e' H sh Y) ((fun v => (v, sB)) <$> fwdQ (.inl x))).run sG : Id _) = _
      rw [sim_fwdQ, I3_inl]
    rw [h1, h3]
    exact ⟨rfl, hR⟩
  · by_cases ha : ancQ anc q = true
    · obtain ⟨i, hi, hai⟩ := ancQ_some anc ha
      rw [I1_inr S e anc H sh Y q i hi, ite_eq_left hai,
          wrap_anc S e anc e' H cs sh Y q i hi hai (hcs i hai),
        canon_congr ((hR.ca i hai).symm) hR.offB, hR.l1]
      refine ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, rfl, hR.l2⟩⟩
      · simp only [comp_tr]; split_ifs; · rfl
        · exact hR.ca j hj
      · have hji : j ≠ i := fun h => by subst h; simp [hai] at hj
        simp only [comp_tr, ite_eq_right hji]; exact hR.cn j hj
      · simp [tr, hR.offB]
      · simp [tr, hR.offG]
      · simp [tr, hR.fixB]
      · intro h; simp [tr, hR.fixG h]
      · intro r hr; simp only [tr, List.mem_append]; exact Or.inl (hR.recs r hr)
    · by_cases hs : ∃ Δ δ, q = .setOff Δ δ
      · obtain ⟨Δ, δ, rfl⟩ := hs
        have h1 : ((I1 S e anc H sh Y (.inr (.setOff Δ δ))).run sC : Id _) =
            ((), (setOff5 sC.1 Δ δ, sC.2)) := by
          change (runH H (simulateQ liftL5 ((honest5L2 S e anc false sh Y (.setOff Δ δ)).run sC))
            []).1 = _
          simp [honest5L2, ancQ, partQ, honest5L, honest5, StateT.run]
        have h3 : ((I3 S e' H sh Y (.inr (.setOff Δ δ))).run sG : Id _) =
            ((), (setOff5 sG.1 Δ δ, sG.2)) := by
          change (runH H (simulateQ liftL5 ((honest5L S e' false sh Y (.setOff Δ δ)).run sG))
              []).1 = _
          simp [honest5L, honest5, StateT.run]
        have hw : (wrapI S e anc cs Y (.inr (.setOff Δ δ))).run sB =
            if sB.1.fix then pure ((), sB) else (fun _ => ((), (setOff5 sB.1 Δ δ, sB.2))) <$>
              (fwdQ (.inr (.setOff Δ δ)) : OracleComp (S5 n π F G M) Unit) := rfl
        rw [h1, hw]
        by_cases hf : sB.1.fix = true
        · have hc : sC.1.fix = true := hR.fixB ▸ hf
          rw [ite_eq_left hf]
          have : setOff5 sC.1 Δ δ = sC.1 := by simp [setOff5, hc]
          simp only [simulateQ_pure, StateT.run_pure, this]
          exact ⟨rfl, hR⟩
        · have hc : sC.1.fix = false := by simpa [hR.fixB] using hf
          have hg : sG.1.fix = false := by
            cases h : sG.1.fix
            · rfl
            · simp [hR.fixG h] at hc
          rw [ite_eq_right hf]
          erw [sim_fwdQ]
          rw [h3]
          refine ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, hR.l1, hR.l2⟩⟩
          · simp only [comp_setOff]; exact hR.ca j hj
          · simp only [comp_setOff]; exact hR.cn j hj
          · simp [setOff5, hc, hf]
          · simp [setOff5, hc, hg]
          · simp [setOff5, hc, hf]
          · intro _; simp [setOff5, hc]
          · intro r hr; simp only [setOff5, hc, hg, Bool.false_eq_true, ite_false] at hr ⊢
            exact hR.recs r hr
      · obtain ⟨i, hi⟩ : ∃ i, partQ q = some i := by
          cases q with
          | setOff Δ δ => exact absurd ⟨Δ, δ, rfl⟩ hs
          | _ => exact ⟨_, rfl⟩
        have hai : anc i = false := by simpa [ancQ, hi] using ha
        have hw : (wrapI S e anc cs Y (.inr q)).run sB = fwdR q sB := by
          change (if ancQ anc q then _ else _) = _
          rw [ite_eq_right ha]
          cases q with
          | setOff Δ δ => exact absurd ⟨Δ, δ, rfl⟩ hs
          | _ => rfl
        rw [I1_inr S e anc H sh Y q i hi, ite_eq_right (by simp [hai]), hw]
        simp only [fwdR]
        erw [sim_fwdQ]
        rw [ I3_inr S e e' H sh Y q i hi (he i hai),
          canon_congr ((hR.cn i hai).symm) hR.offG, hR.l2]
        refine ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, hR.l1, rfl⟩⟩
        · have hji : j ≠ i := fun h => by subst h; simp [hai] at hj
          simp only [comp_tr, ite_eq_right hji]; exact hR.ca j hj
        · simp only [comp_tr]; split_ifs; · rfl
          · exact hR.cn j hj
        · simp [tr, hR.offB]
        · simp [tr, hR.offG]
        · simp [tr, hR.fixB]
        · intro h
          simp only [tr, Bool.or_eq_true] at h ⊢
          rcases h with h | h
          · exact Or.inl (hR.fixG h)
          · exact Or.inr h
        · intro r hr
          simp only [tr, List.mem_append] at hr ⊢
          rcases hr with hr | hr
          · exact Or.inl (hR.recs r hr)
          · exact Or.inr hr

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- The output of a run against `H` does not depend on the initial log. -/
theorem runH_fst' {D α : Type} [DecidableEq D] (H : D → F) (oa : OracleComp (D →ₒ F) α)
    (L L' : List D) : (runH H oa L).1 = (runH H oa L').1 := by
  induction oa using OracleComp.inductionOn generalizing L L' with
  | pure a => rfl
  | query_bind x k ih => rw [runH_query_bind, runH_query_bind]; exact ih _ _ _

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem runH_q5 (x : D5 n π F G M) (L : List (D5 n π F G M)) :
    (runH H (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) L).1 = H x := by
  rw [show (liftM (OracleSpec.query (spec := H5 n π F G M) x) : OracleComp _ F) =
    liftM (OracleSpec.query (spec := H5 n π F G M) x) >>= pure from (bind_pure _).symm,
    runH_query_bind, runH_pure]

theorem outH_oa5L2 (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (L1 L2 : List (Secs π F)) :
    outH H (oa5L2 S e anc A ω sh Y L1 L2) =
      ⟨((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).1.1,
        ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).1.2.1,
        ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).1.2.2,
        ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).2.1,
        H
            (qTwo
            ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).1.2.1 (Y + ((simulateQ (I1 S e anc H sh Y)
            (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).2.1.off.1 • S.g)
          ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).1.1),
        Y + ((simulateQ (I1 S e anc H sh Y) (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
          (St5.init, (L1, L2)) : Id _).2.1.off.1 • S.g⟩ := by
  unfold outH oa5L2
  rw [runH_bind, runH_sim_fst H _ (I1 S e anc H sh Y) (fun t st L => runH_fst' H _ L []), runH_bind,
    runH_q5, runH_pure]

theorem outH_oa5L (B : Forger5 n π F G M) (ω : B.Tape) (sh : Fin n → F) (Y : G)
    (L : List (Secs π F)) :
    outH H (oa5L S e' B ω sh Y L) =
      ⟨((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).1.1,
        ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).1.2.1,
        ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).1.2.2,
        ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).2.1,
        H (qTwo ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).1.2.1 (Y + ((simulateQ (I3 S e' H sh Y)
            (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).2.1.off.1 • S.g)
          ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).1.1),
        Y + ((simulateQ (I3 S e' H sh Y) (B.main ω (corrupt e' sh) Y (fun i => sh i • S.g))).run
          (St5.init, L) : Id _).2.1.off.1 • S.g⟩ := by
  unfold outH oa5L
  rw [runH_bind, runH_sim_fst H _ (I3 S e' H sh Y) (fun t st L => runH_fst' H _ L []), runH_bind,
    runH_q5, runH_pure]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem rel_init (L1 L2 : List (Secs π F)) :
    Rel (n := n) (G := G) (M := M) anc (St5.init, (L1, L2)) (St5.init, L1) (St5.init, L2) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun h => h, fun _ h => h, rfl, rfl⟩

end couple

/-! ## The wrapper wins whenever the forger wins -/

section win

variable [SampleableType F] {m : ℕ} (e' : Fin (c + m) ↪ Fin n)
    (he' : ∀ j, e' (Fin.castAdd m j) = e j)
  (H : D5 n π F G M → F)

include he' in
omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem corrSet_sub {i : Fin n} (h : i ∈ corrSet e) : i ∈ corrSet e' := by
  simp only [corrSet, Finset.mem_map, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨j, rfl⟩ := h
  exact ⟨Fin.castAdd m j, he' j⟩

include he' in
/-- **Pointwise in the random function and the lists**: if `A` wins the two-list game, the
wrapper wins the list game against `e'`. -/
theorem win_wrap (A : Forger5 n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (L1 L2 : List (Secs π F)) (len : ℕ)
    (h : Win5 S (outH H (oa5L2 S e (ancOf e e') A ω sh Y L1 L2))
      (outH H (oa5L2 S e (ancOf e e') A ω sh Y L1 L2)).c) :
    Win5 S (outH H (oa5L S e' (wrap5 S e e' len A) (ω, L1) sh Y L2))
      (outH H (oa5L S e' (wrap5 S e e' len A) (ω, L1) sh Y L2)).c := by
  have hcs : ∀ i, ancOf e e' i = true → corrupt e' sh i = sh i := by
    intro i hi
    simp only [ancOf, decide_eq_true_eq] at hi
    simp [corrupt, hi.1]
  have hee : ∀ i, ancOf e e' i = false → (i ∈ corrSet e' ↔ i ∈ corrSet e) := by
    intro i hi
    simp only [ancOf, decide_eq_false_iff_not, not_and, not_not] at hi
    exact ⟨hi, corrSet_sub e e' he'⟩
  have hA : (fun i => if i ∈ corrSet e then corrupt e' sh i else 0) = corrupt e sh := by
    funext i
    by_cases hi : i ∈ corrSet e
    · simp [corrupt, hi, corrSet_sub e e' he' hi]
    · simp [corrupt, hi]
  have hw := sim_wrap (I1 S e (ancOf e e') H sh Y) (wrapI S e (ancOf e e') (corrupt e' sh) Y)
    (I3 S e' H sh Y) (Rel (ancOf e e'))
    (fun t s₁ s₂ s₃ hR => hstep S e (ancOf e e') e' H sh (corrupt e' sh) Y hcs hee t s₁ s₂ s₃ hR)
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) (St5.init, (L1, L2)) (St5.init, L1)
    (St5.init, L2) (rel_init _ L1 L2)
  rw [outH_oa5L2] at h
  have ho := outH_oa5L S e' H (wrap5 S e e' len A) (ω, L1) sh Y L2
  rw [ho]
  have hm : (wrap5 S e e' len A).main (ω, L1) (corrupt e' sh) Y (fun i => sh i • S.g) =
      Prod.fst <$> (simulateQ (wrapI S e (ancOf e e') (corrupt e' sh) Y)
        (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run (St5.init, L1) := by
    change Prod.fst <$> _ = _
    rw [hA]
  rw [hm, simulateQ_map]
  obtain ⟨h1, hR⟩ := hw
  have hid : ∀ {α β : Type} (f : α → β) (x : Id α), f <$> x = f x := fun _ _ => rfl
  simp only [StateT.run_map, hid]
  rw [← h1]
  obtain ⟨hw1, hw2⟩ := h
  refine ⟨fun r hr => hw1 r (hR.recs r hr), ?_⟩
  simp only [hR.offG]
  exact hw2

end win


/-! ## Query bounds of the wrapper -/

section bounds

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Query bounds through a simulation whose steps make at most one target query for each source
query of kind `p` and none otherwise. -/
theorem sim_bound {ι ι' α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (p : ι → Prop) [DecidablePred p]
    (q : ι' → Prop) [DecidablePred q]
    (hstep : ∀ t, (impl t).IsQueryBoundP q (if p t then 1 else 0)) (oa : OracleComp spec α) :
    ∀ k, oa.IsQueryBoundP p k → (simulateQ impl oa).IsQueryBoundP q k := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro K hK
    rw [isQueryBoundP_query_bind_iff] at hK
    simp only [simulateQ_bind, simulateQ_spec_query]
    refine (isQueryBoundP_bind (hstep t) fun u _ => ih u _ (hK.2 u)).mono ?_
    by_cases ht : p t
    · have := hK.1.resolve_left (not_not.mpr ht)
      simp only [ht, ite_true]; omega
    · simp [ht]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- A simulation whose steps make no target query of kind `q` makes none in a whole run: the
`0` case of `sim_bound`, with no hypothesis on the source computation. -/
theorem sim_bound0 {ι ι' α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (q : ι' → Prop) [DecidablePred q]
    (hstep : ∀ t, (impl t).IsQueryBoundP q 0) (oa : OracleComp spec α) :
    (simulateQ impl oa).IsQueryBoundP q 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact isQueryBoundP_bind (n := 0) (m := 0) (hstep t) fun u _ => ih u

/-- The per-request hash budget of the honest code. -/
abbrev hcost (n : ℕ) : ℕ := 2 * n + 2

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem hq5_bind_bound {β : Type} (x : D5 n π F G M) (k : F → OracleComp (RS5 n π F G M) β) (K : ℕ)
    (hk : ∀ v, (k v).IsQueryBoundP (fun t => t.isRight = true) K) :
    (hq5 x >>= k).IsQueryBoundP (fun t => t.isRight = true) (K + 1) := by
  unfold hq5
  rw [isQueryBoundP_query_bind_iff]
  simp only [Sum.isRight_inr, ite_true]
  exact ⟨Or.inr (by omega), fun v => by simpa using hk v⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem allM_bound5 {α : Type} (l : List α) (f : α → OracleComp (RS5 n π F G M) Bool)
    (hf : ∀ a, (f a).IsQueryBoundP (fun t => t.isRight = true) 2) :
    (l.allM f).IsQueryBoundP (fun t => t.isRight = true) (2 * l.length) := by
  induction l with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons a l ih =>
    rw [List.allM_cons]
    refine (isQueryBoundP_bind (hf a) fun b _ => ?_).mono (show 2 + 2 * l.length ≤ _ by
      simp only [List.length_cons]; omega)
    cases b
    · exact isQueryBoundP_pure _ _ _
    · exact ih

variable [SampleableType F]

omit [DecidableEq M] in
/-- **The honest code's hash queries** per request. -/
theorem honest5L_bound (cs : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) :
    ((honest5L S e false cs Y q).run s).IsQueryBoundP (fun t => t.isRight = true) (hcost n) := by
  have hmap : ∀ {α β : Type} (f : α → β) (oa : OracleComp (RS5 n π F G M) α) (K : ℕ),
      oa.IsQueryBoundP (fun t => t.isRight = true) K →
        (f <$> oa).IsQueryBoundP (fun t => t.isRight = true) (hcost n) → True := fun _ _ _ _ _ =>
          trivial
  clear hmap
  have hmap : ∀ {α β : Type} (f : α → β) (oa : OracleComp (RS5 n π F G M) α) (K : ℕ),
      oa.IsQueryBoundP (fun t => t.isRight = true) K → K ≤ hcost n →
        (f <$> oa).IsQueryBoundP (fun t => t.isRight = true) (hcost n) := by
    intro α β f oa K h hK
    rw [map_eq_bind_pure_comp]
    exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by unfold hcost; omega)
  cases q with
  | prep1 i =>
    change (prep1L S e false i s).IsQueryBoundP _ _
    unfold prep1L
    split_ifs
    · have hn : ∀ L : List (Secs π F), ∃ v, nextSecs (n := n) (G := G) (M := M) false L =
        pure v := by
        intro L; rcases L with _ | ⟨v, L⟩
        · exact ⟨zeroSecs, rfl⟩
        · exact ⟨v, rfl⟩
      obtain ⟨v, hv⟩ := hn s.2
      rw [hv, pure_bind]
      exact (hq5_bind_bound _ _ 0 fun _ => isQueryBoundP_pure _ _ _).mono (by unfold hcost; omega)
    · exact isQueryBoundP_pure _ _ _
  | prep2 i Ks =>
    refine hmap _ (prep2G S i Ks s.1) 2 ?_ (by unfold hcost; omega)
    unfold prep2G
    split
    · split_ifs
      · exact hq5_bind_bound _ _ 1 fun _ => (hq5_bind_bound _ _ 0 fun _ => isQueryBoundP_pure _ _ _)
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | prep3 i LJ =>
    refine hmap _ (prep3G S i LJ s.1) (2 * n) ?_ (by unfold hcost; omega)
    unfold prep3G
    split
    · split
      · refine (isQueryBoundP_bind (allM_bound5 _ _ fun l => ?_) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono ?_
        · exact hq5_bind_bound _ _ 1 fun _ =>
          (hq5_bind_bound _ _ 0 fun _ => isQueryBoundP_pure _ _ _)
        · have := othersI_length i; omega
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | sign1 i m B =>
    refine hmap _ (sign1G e i m B s.1) 1 ?_ (by unfold hcost; omega)
    unfold sign1G
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_pure _ _ _
      · split_ifs
        · exact hq5_bind_bound _ _ 0 fun _ => isQueryBoundP_pure _ _ _
        · exact isQueryBoundP_pure _ _ _
  | sign2 i j ρs =>
    refine hmap _ (sign2G S cs Y i j ρs s.1) 1 ?_ (by unfold hcost; omega)
    unfold sign2G
    split
    · split_ifs
      · exact hq5_bind_bound _ _ 0 fun _ => isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  | setOff Δ δ =>
    exact hmap _ (pure ((), setOff5 s.1 Δ δ)) 0 (isQueryBoundP_pure _ _ _) (by unfold hcost; omega)

omit [DecidableEq M] in
/-- The anchors' code, forwarded: its hash queries only. -/
theorem anc_bound (cs : Fin n → F) (Y : G) (q : Q5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) :
    (simulateQ (fwdL (spec₂ := G5S n π F G M))
        (simulateQ liftL5 ((honest5L S e false cs Y q).run s))).IsQueryBoundP
        (fun t => t.isLeft = true) (hcost n) ∧
      (simulateQ (fwdL (spec₂ := G5S n π F G M))
        (simulateQ liftL5 ((honest5L S e false cs Y q).run s))).IsQueryBoundP
        (fun t => t.isRight = true) 0 := by
  have h1 := sim_bound (liftL5 (n := n) (π := π) (F := F) (G := G) (M := M))
    (fun t => t.isRight = true) (fun _ => True) (fun t => by
      rcases t with m | x
      · exact isQueryBoundP_pure _ _ _
      · simp [liftL5]) _ _ (honest5L_bound S e cs Y q s)
  refine ⟨sim_bound (fwdL (spec₂ := G5S n π F G M)) (fun _ => True) (fun t => t.isLeft = true)
    (fun x => by simp [fwdL]) _ _ h1, sim_bound0 _ _ (fun x => by simp [fwdL]) _⟩

omit [DecidableEq M] in
/-- One step of the wrapper. -/
theorem wrap_step (cs : Fin n → F) (Y : G) (t : (S5 n π F G M).Domain)
    (s : St5 n π F G M × List (Secs π F)) :
    ((wrapI S e anc cs Y t).run s).IsQueryBoundP (fun t => t.isLeft = true)
        ((if t.isLeft = true then 1 else 0) + (if t.isRight = true then hcost n else 0)) ∧
      ((wrapI S e anc cs Y t).run s).IsQueryBoundP (fun t => t.isRight = true)
        ((if t.isLeft = true then 0 else 0) + (if t.isRight = true then 1 else 0)) := by
  rcases t with x | q
  · change OracleComp.IsQueryBoundP ((fun v => (v, s)) <$> fwdQ (.inl x)) _ _ ∧
      OracleComp.IsQueryBoundP ((fun v => (v, s)) <$> fwdQ (.inl x)) _ _
    simp only [map_eq_bind_pure_comp, fwdQ]
    constructor
    · rw [isQueryBoundP_query_bind_iff]; simp
    · rw [isQueryBoundP_query_bind_iff]; simp
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, Sum.isRight_inr, ite_true, zero_add]
    change OracleComp.IsQueryBoundP (if ancQ anc q then _ else wrapR q s) _ _ ∧
      OracleComp.IsQueryBoundP (if ancQ anc q then _ else wrapR q s) _ _
    split_ifs
    · exact ⟨anc_bound S e cs Y q s |>.1, (anc_bound S e cs Y q s).2.mono (by omega)⟩
    · have hf : ∀ (q' : Q5 n π F G M), (fwdR q' s).IsQueryBoundP (fun t => t.isLeft = true) 0 ∧
          (fwdR q' s).IsQueryBoundP (fun t => t.isRight = true) 1 := by
        intro q'
        simp only [fwdR, map_eq_bind_pure_comp, fwdQ]
        constructor
        · rw [isQueryBoundP_query_bind_iff]; simp
        · rw [isQueryBoundP_query_bind_iff]; simp
      cases q with
      | setOff Δ δ =>
        change OracleComp.IsQueryBoundP (if s.1.fix then _ else _) _ _ ∧
          OracleComp.IsQueryBoundP (if s.1.fix then _ else _) _ _
        split_ifs
        · exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
        · simp only [map_eq_bind_pure_comp, fwdQ]
          constructor
          · exact (by rw [isQueryBoundP_query_bind_iff]; simp : OracleComp.IsQueryBoundP _ _ 0).mono
              (by omega)
          · rw [isQueryBoundP_query_bind_iff]; simp
      | prep1 i => exact ⟨(hf _).1.mono (by omega), (hf _).2⟩
      | prep2 i Ks => exact ⟨(hf _).1.mono (by omega), (hf _).2⟩
      | prep3 i LJ => exact ⟨(hf _).1.mono (by omega), (hf _).2⟩
      | sign1 i m B => exact ⟨(hf _).1.mono (by omega), (hf _).2⟩
      | sign2 i j ρs => exact ⟨(hf _).1.mono (by omega), (hf _).2⟩

omit [DecidableEq M] in
/-- **The wrapper's query bounds**: `q_H + q_O (2n + 2)` hash queries and `q_O` requests. -/
theorem wrap5_bound {c' : ℕ} (e' : Fin c' ↪ Fin n) (len : ℕ) (A : Forger5 n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (ω : (wrap5 S e e' len A).Tape) (cs : Fin n → F) (Y : G) (Ys : Fin n → G) :
    ((wrap5 S e e' len A).main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true)
        (qH + qO * hcost n) ∧
      ((wrap5 S e e' len A).main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO := by
  have hmap : ∀ {α β : Type} (f : α → β) (oa : OracleComp (S5 n π F G M) α) (P : _ → Prop)
      [DecidablePred P] (K : ℕ), oa.IsQueryBoundP P K → (f <$> oa).IsQueryBoundP P K := by
    intro α β f oa P _ K h
    rw [map_eq_bind_pure_comp]
    exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  change OracleComp.IsQueryBoundP (Prod.fst <$> _) _ _ ∧
      OracleComp.IsQueryBoundP (Prod.fst <$> _) _ _
  constructor
  · refine hmap _ _ _ _ ((isQueryBoundP_simulateQ_two (wrapI S e (ancOf e e') cs Y) 1 (hcost n)
      (fun t => by rcases t with x | q <;> simp)
          (fun t s => (wrap_step S e (ancOf e e') cs Y t s).1)
      _ qH qO _ (hH _ _ _ _) (hO _ _ _ _)).mono (by rw [Nat.mul_comm (hcost n)]; omega))
  · refine hmap _ _ _ _ ((isQueryBoundP_simulateQ_two (wrapI S e (ancOf e e') cs Y) 0 1
      (fun t => by rcases t with x | q <;> simp)
          (fun t s => (wrap_step S e (ancOf e e') cs Y t s).2)
      _ qH qO _ (hH _ _ _ _) (hO _ _ _ _)).mono (by omega))

end bounds

/-! ## The bound -/

section final

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

/-- The two-list game as an eager experiment. -/
theorem realGame5L2_eager (T : ℕ) (A : Forger5 n π F G M) (len : ℕ) :
    Pr{let b ← realGame5L2 S e anc T A len}[b = true] =
      Pr{let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _); let ω ← A.gen;
          let L1 ← Frost.ROM.unifList (Secs π F) len; let L2 ← Frost.ROM.unifList (Secs π F) len;
          let H ← ($ᵗ (D5 n π F G M → F) : ProbComp _)}[
        Win5 S (outH H (oa5L2 S e anc A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L1 L2))
          (outH H (oa5L2 S e anc A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L1 L2)).c] := by
  have h := EvalDistEq.bind_right ($ᵗ (Fin (T + 1) → F) : ProbComp _) fun f =>
    EvalDistEq.bind_right A.gen fun ω => EvalDistEq.bind_right
      (Frost.ROM.unifList (Secs π F) len) fun L1 => EvalDistEq.bind_right
      (Frost.ROM.unifList (Secs π F) len) fun L2 =>
    (lazy_eq_eager (oa5L2 S e anc A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L1 L2)).bind_left
      (fun r => (pure (decide (Win5 S r r.c)) : ProbComp Bool))
  have := h.prEvent_eq (fun b => b = true)
  unfold realGame5L2
  rw [this]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, decide_eq_true_eq]

/-- The list game as an eager experiment. -/
theorem realGame5L_eager {d' : ℕ} (e' : Fin d' ↪ Fin n) (B : Forger5 n π F G M) (len : ℕ) :
    Pr{let b ← realGame5L S e' B len}[b = true] =
      Pr{let f ← ($ᵗ (Fin (d' + 1) → F) : ProbComp _); let ω ← B.gen;
          let L ← Frost.ROM.unifList (Secs π F) len;
          let H ← ($ᵗ (D5 n π F G M → F) : ProbComp _)}[
        Win5 S (outH H (oa5L S e' B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L))
          (outH H (oa5L S e' B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L)).c] := by
  have h := EvalDistEq.bind_right ($ᵗ (Fin (d' + 1) → F) : ProbComp _) fun f =>
    EvalDistEq.bind_right B.gen fun ω => EvalDistEq.bind_right
      (Frost.ROM.unifList (Secs π F) len) fun L =>
    (lazy_eq_eager (oa5L S e' B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L)).bind_left
      (fun r => (pure (decide (Win5 S r r.c)) : ProbComp Bool))
  have := h.prEvent_eq (fun b => b = true)
  unfold realGame5L
  rw [this]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, decide_eq_true_eq]

variable {m : ℕ} (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)

omit [Fintype F] [Fintype G] [Fintype M] in
include he' in
/-- **The wrapper wins at least as often**: the forger's success against `e` (threshold
`c + m + 1`) is at most the wrapper's against `e'` (`c + m` corruptions). -/
theorem fewer_le [Finite M] [Finite G] [Finite F] (hπ : 0 < π) (A : Forger5 n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    Pr{let b ← realGame5F S e (c + m) A}[b = true] ≤
      Pr{let b ← realGame5 S e' (wrap5 S e e' qO A)}[b = true] := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [realGame5F_L2 S e (ancOf e e') (c + m) hπ A hO qO le_rfl, realGame5L2_eager,
    realGame5_L S e' hπ (wrap5 S e e' qO A) (fun ω cs Y Ys => (wrap5_bound S e e' qO A
      hH hO ω cs Y Ys).2) qO le_rfl, realGame5L_eager]
  have hg : (wrap5 S e e' qO A).gen = (A.gen >>= fun ω =>
      Frost.ROM.unifList (Secs π F) qO >>= fun L => pure (ω, L)) := rfl
  rw [hg]
  simp only [bind_assoc, pure_bind]
  exact Frost.Fig5.prEvent_mono5 _ _ _ _ _ _ _ fun f ω L1 L2 H h =>
    win_wrap S e e' he' H A ω _ _ L1 L2 qO h

omit [Fintype G] [Fintype M] in
include he' in
/-- **FROST-Interactive (exact Figs. 4–5) is unforgeable under OMDL in the random-oracle model
with fewer corruptions**: threshold `c + m + 1 ≤ n`, the `c` corrupted participants `e`, a trusted
dealer, the strong win condition `Win5`. Let `e'` extend `e` by `m` more participants (the
anchors). For a forger `A` making at most `q_H` hash queries and `q_O` requests, with success
probability `ε` in `realGame5F S e (c + m)`, `π ≥ 1` tuples per batch,
`q_H' = q_H + q_O (2n + 2)` and `q = q5 n π q_H' q_O`, the named OMDL adversary
`cached (red5 S e' (wrap5 S e e' q_O A))` (the hybrid reduction for `c + m` corruptions run on the
wrapper `wrap5`, which plays the anchors itself, with `NB = q_O + 1` batches per participant)
computes all `Lc5 n π q_O + 1` discrete logarithms with at most `Lc5 n π q_O` oracle queries with
probability at least `ε' (ε' / q - 1/|F|) - (2q)² / |F| - q / |F|`, where
`ε' = ε - badHop n π q_H' q_O |F|`. -/
theorem frostFig5_omdl_fewer [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (hπ : 0 < π)
    (A : Forger5 n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    (Pr{let b ← realGame5F S e (c + m) A}[b = true] -
          badHop n π (qH + qO * hcost n) qO (Fintype.card F)) *
        ((Pr{let b ← realGame5F S e (c + m) A}[b = true] -
            badHop n π (qH + qO * hcost n) qO (Fintype.card F)) /
            (q5 n π (qH + qO * hcost n) qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * q5 n π (qH + qO * hcost n) qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
      (q5 n π (qH + qO * hcost n) qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e' (NB := qO + 1) (wrap5 S e e' qO A)))}[
        b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  have hB := frostFig5_omdl S e' (wrap5 S e e' qO A)
    (fun ω cs Y Ys => (wrap5_bound S e e' qO A hH hO ω cs Y Ys).1)
    (fun ω cs Y Ys => (wrap5_bound S e e' qO A hH hO ω cs Y Ys).2) hinj hπ
  refine le_trans ?_ hB
  have hle := fewer_le S e e' he' hπ A hH hO
  gcongr

end final

end Frost.Fewer.Fig5
