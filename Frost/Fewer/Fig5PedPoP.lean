import Frost.Fig5.PedPoP.Theorem
import Frost.Fewer.Fig5
import Frost.Fewer.PlainPedPoP

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP key generation and fewer corruptions

  `Frost.Fig5.PedPoP.frostFig5PedPoP_omdl` covers threshold `d + 1` with exactly `d` corrupted
  participants. The game `ppGame5 S e A` with `e : Fin c ↪ Fin n` and a forger
  `A : PPForger5 n (c + m) π F G M` has threshold `c + m + 1` and only `c` corruptions.

  **The wrapper forger** `wrapPP5 S e e' len A`: for corrupted participants `e'` of size `c + m`
  extending `e` (the `m` extra ones are the *anchors*, `Frost.Fewer.PlainPedPoP.anc`), it plays
  the `(c + m)`-game and runs `A`, playing the anchors honestly with randomness on its own tape
  (anchor polynomials, proof nonces, and a list of `len` batch secrets):
  * KeyGen as in `Frost.Fewer.InterPedPoP` (anchor broadcasts with hashed proof challenges,
    anchor shares, anchor signing shares, group key);
  * signing: requests to anchors are answered by the list-game honest code of Fig. 5
    (`ppImpl5L` with corruption set `e`) on the wrapper's own state and list, its hash queries
    forwarded; hash queries and other requests are forwarded. PedPoP's request type `SQ5` has
    no `setOff`, so no offset bookkeeping is needed.

  **Coupling.** The `c`-game's coins become two uniform lists, one popped by the anchors and one
  by the others (`ppGame5_list2`, a two-counter version of `Frost.Fig5.PedPoP.ppGame5_list` on
  the joint hash domain); the wrapper's game becomes a one-list game (`ppGame5_list`), the
  wrapper's tape carrying the anchors' list. The anchors' polynomials and proof nonces are split
  off with `unif_mix_evalDistEq`, the oracle is drawn eagerly (`lazy_eq_eager`), and both games
  are evaluated against a fixed `H` (`outH_ppOAG`). Then, pointwise: KeyGen agrees as in
  `Frost.Fewer.InterPedPoP`, and the signing runs agree by locality of the honest steps
  (`local5S`, from `Frost.Fewer.Fig5.local5`) through `sim_wrap` with the relation `Rel5`; the
  `(c + m)`-game's records are among the `c`-game's, so the strong win transfers (`wrap_wins5`,
  `ppGame5_le_wrap`). The wrapper makes at most `n` more round-1 hash queries and `2n + 2` more
  hash queries per request (`wrap_bounded5`).

  Checked claims: `ppGame5_list2`, `wrap_wins5`, `ppGame5_le_wrap`, `wrap_bounded5`,
  `frostFig5PedPoP_omdl_fewer`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.Fig5PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5 Frost.Fig5.PedPoP Frost.Fewer
open Frost.Fewer.Fig5 (partQ ancQ flagQ honest5L2 cntA cntN cntA_st1' cntN_st1' honest5L2_ne
  ancQ_prep1 honest5L2_nocoin comp canon tr local5 canon_congr comp_tr ancOf hcost honest5L_bound
  sim_bound sim_bound0 runH_map' runH_fst')
open Frost.Plain.PedPoP (KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt
  outH_query_bind runH_fst_log mapM_bound kgOk_honest)
open Frost.Fewer.PlainPedPoP (anc hMsg repl hsA shA outH_bind outH_pure outH_ite outH_query
  outH_mapM outH_allM corr_sub corr_iff hs_eq shareT_eq shareA_eq key_eq simulateQ_bound_two
  prEvent_bind_mono)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (anc' : Fin n → Bool)

/-! ## Two lists of batch secrets, on any hash domain -/

section two

variable [SampleableType F] {Dh : Type} [DecidableEq Dh] (emb : D5 n π F G M → Dh)

/-- The signing phase with two lists (the anchors `anc'` pop the first), on the hash domain
`Dh`. -/
noncomputable def implL2h (fb : Bool) (sh : Fin n → F) (Y : G) :
    QueryImpl (Sh n π Dh F G M)
      (StateT ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch Dh F) ProbComp)
  | .inl x => roE x
  | .inr q => runE emb (honest5L2 S e anc' fb sh Y q).run

/-- **The fill** with two lists, on `Dh`. -/
noncomputable def fill2h (len : ℕ) (s : St5 n π F G M × Ch Dh F) :
    ProbComp ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch Dh F) := do
  let L1 ← Frost.ROM.unifList (Secs π F) (len - cntA anc' s.1)
  let L2 ← Frost.ROM.unifList (Secs π F) (len - cntN anc' s.1)
  pure ((s.1, (L1, L2)), s.2)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [DecidableEq Dh] in
/-- A step keeping both counters commutes with the fill. -/
theorem fill_commute2h {β : Type} (len : ℕ) (s : St5 n π F G M × Ch Dh F)
    (A : ProbComp (β × (St5 n π F G M × Ch Dh F)))
    (hA : ∀ z ∈ support A, cntA anc' z.2.1 = cntA anc' s.1 ∧ cntN anc' z.2.1 = cntN anc' s.1)
    (B : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch Dh F →
      ProbComp (β × ((St5 n π F G M × (List (Secs π F) × List (Secs π F))) ×
        Ch Dh F)))
    (hB : ∀ L1 L2, B ((s.1, (L1, L2)), s.2) =
      (fun z => (z.1, ((z.2.1, (L1, L2)), z.2.2))) <$> A) :
    (A >>= fun z => fill2h anc' len z.2 >>= fun s' => pure (z.1, s')) =ᵈ
      (fill2h anc' len s >>= B) := by
  unfold fill2h
  simp only [bind_assoc, pure_bind, hB]
  refine (OracleComp.EvalDistEq.bind_congr_of_support A (g := fun z =>
    Frost.ROM.unifList (Secs π F) (len - cntA anc' s.1) >>= fun L1 =>
      Frost.ROM.unifList (Secs π F) (len - cntN anc' s.1) >>= fun L2 =>
      (pure (z.1, ((z.2.1, (L1, L2)), z.2.2)) : ProbComp _)) fun z hz => ?_).trans ?_
  · rw [(hA z hz).1, (hA z hz).2]
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L1 => ?_)
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L2 => ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact EvalDistEq.rfl

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem runE_mapFh {σ σ' α : Type} (p : σ' → OracleComp (RS5 n π F G M) (α × σ'))
    (q : σ → OracleComp (RS5 n π F G M) (α × σ)) (s : σ) (s' : σ') (h : σ' → σ)
    (hq : q s = (fun z => (z.1, h z.2)) <$> p s') (c : Ch Dh F) :
    runE emb q (s, c) =
      (fun z => (z.1, (h z.2.1, z.2.2))) <$> runE emb p (s', c) := by
  unfold runE
  simp only [hq]
  simp [map_eq_bind_pure_comp]

omit [DecidableEq M] in
theorem runE_L2_prep1h (i : Fin n) (s : St5 n π F G M × Ch Dh F)
    (hc : i ∉ corrSet e ∧ s.1.pend i = none) (sh : Fin n → F) (Y : G)
    (L1 L2 : List (Secs π F)) :
    runE emb (honest5L2 S e anc' true sh Y (.prep1 i)).run
        ((s.1, (L1, L2)), s.2) =
      (simulateQ (Dh →ₒ F).romImpl (simulateQ (embR emb)
        (nextSecs (n := n) (G := G) (M := M) true (if anc' i then L1 else L2)))).run s.2 >>=
            fun x =>
      ((Dh →ₒ F).randomOracle (emb (qThree (batch5 S x.1)))).run x.2 >>= fun w =>
        pure (some w.1, ((st1' s.1 i x.1 w.1,
          if anc' i then (L1.tail, L2) else (L1, L2.tail)), w.2)) := by
  classical
  cases hA : anc' i
  · rw [runE_mapFh emb (p := prep1L S e true i) (s' := (s.1, L2))
      (h := fun z => (z.1, (L1, z.2))) (hq := by
        change (if ancQ anc' (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i) then _ else _) = _
        rw [ancQ_prep1, hA]; rfl)]
    rw [runE_prep1L S e emb i ((s.1, L2), s.2) hc]
    simp [map_eq_bind_pure_comp]
  · rw [runE_mapFh emb (p := prep1L S e true i) (s' := (s.1, L1))
      (h := fun z => (z.1, (z.2, L2))) (hq := by
        change (if ancQ anc' (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i) then _ else _) = _
        rw [ancQ_prep1, hA]; rfl)]
    rw [runE_prep1L S e emb i ((s.1, L1), s.2) hc]
    simp [map_eq_bind_pure_comp]

omit [DecidableEq M] in
/-- **The two-list game intertwines with the coin game.** -/
theorem intertwinesL2h [Finite F] (hπ : 0 < π) (len : ℕ) (sh : Fin n → F) (Y : G) :
    QueryImpl.IntertwinesOn (fun _ => True) (fill2h anc' len) (implC S e emb sh Y)
      (implL2h S e anc' emb true sh Y) := by
  classical
  have := Fintype.ofFinite F
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t s _ => ?_
  rcases t with x | q
  · refine fill_commute2h anc' len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
    · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
      simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz; exact ⟨rfl, rfl⟩
    · change (roE x : StateT _ ProbComp F) ((s.1, (L1, L2)), s.2) =
        (fun z => (z.1, ((z.2.1, (L1, L2)), z.2.2))) <$>
          (roE x : StateT (St5 n π F G M × Ch Dh F) ProbComp F) s
      simp [roE, map_eq_bind_pure_comp]
  · by_cases hq1 : ∃ i, q = .prep1 i
    · obtain ⟨i, rfl⟩ := hq1
      change (runE emb (prep1G S e (π := π) (M := M) i) s >>= _) =ᵈ
        (fill2h anc' len s >>= fun s' =>
          runE emb (honest5L2 S e anc' true sh Y (.prep1 i)).run s')
      by_cases hc : i ∉ corrSet e ∧ s.1.pend i = none
      · rw [runE_prep1G S e emb i s hc]
        unfold fill2h
        simp only [bind_assoc, pure_bind, runE_L2_prep1h S e anc' emb i s hc sh Y,
            cntA_st1' anc' hπ,
          cntN_st1' anc' hπ]
        cases hA : anc' i
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          rcases hk : len - cntN anc' s.1 with _ | k
          · have hk' : len - (cntN anc' s.1 + 1) = 0 := by omega
            simp only [hk', Frost.ROM.unifList, pure_bind, nextSecs, ite_true, List.tail_nil]
            rw [simulateQ_embR_liftComp, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run]
            simp only [bind_map_left]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_bind_swap _ _ _)
          · have hk' : len - (cntN anc' s.1 + 1) = k := by omega
            simp only [hk', Frost.ROM.unifList, bind_assoc, pure_bind, nextSecs, simulateQ_pure,
              StateT.run_pure, List.tail_cons]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              ((EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun L1 =>
                EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _))
        · simp only [ite_true, Nat.add_zero]
          rcases hk : len - cntA anc' s.1 with _ | k
          · have hk' : len - (cntA anc' s.1 + 1) = 0 := by omega
            simp only [hk', Frost.ROM.unifList, pure_bind, nextSecs, ite_true, List.tail_nil]
            rw [simulateQ_embR_liftComp, liftComp_eq_liftM, OracleSpec.simulateQ_romImpl_liftM_run]
            simp only [bind_map_left]
            exact (EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_bind_swap _ _ _)
          · have hk' : len - (cntA anc' s.1 + 1) = k := by omega
            simp only [hk', Frost.ROM.unifList, bind_assoc, pure_bind, nextSecs, simulateQ_pure,
              StateT.run_pure, List.tail_cons]
            refine EvalDistEq.bind_right _ fun sec => ?_
            refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun vs => ?_)
            exact EvalDistEq.bind_bind_swap _ _ _
      · have h0 : runE emb (prep1G S e (π := π) (M := M) i) s =
            pure (none, s) := by
          unfold runE prep1G; rw [ite_eq_right hc]; simp
        refine fill_commute2h anc' len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
        · rw [h0] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨rfl, rfl⟩
        · rw [h0]
          have hp : ∀ L, prep1L S e true i (s.1, L) = pure (none, (s.1, L)) := fun L => by
            unfold prep1L; rw [ite_eq_right hc]
          change runE emb (fun s' => if ancQ anc' (Q5.prep1 (π := π) (F := F)
            (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
              prep1L S e true i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
              prep1L S e true i (s'.1, s'.2.2)) ((s.1, (L1, L2)), s.2) = _
          unfold runE
          simp only [ancQ_prep1]
          split_ifs <;> simp [hp]
    · have hq : ∀ i, q ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
      refine fill_commute2h anc' len s _ (fun z hz => ?_) _ (fun L1 L2 => ?_)
      · have := runE_mem emb _ s z hz
        have h := honest5_nxt S e sh Y q hq s.1 _ this
        unfold cntA cntN; rw [h]; exact ⟨rfl, rfl⟩
      · change runE emb (honest5L2 S e anc' true sh Y q).run _ = _
        exact runE_mapFh emb (p := (honest5 S e sh Y q).run)
            (q := (honest5L2 S e anc' true sh Y q).run)
          (s := (s.1, (L1, L2))) (s' := s.1) (h := fun st => (st, (L1, L2)))
          (honest5L2_ne S e anc' true sh Y q hq (s.1, (L1, L2))) s.2

omit [DecidableEq M] in
theorem implL2_lenh (fb : Bool) (sh : Fin n → F) (Y : G) (t : (Sh n π Dh F G M).Domain)
    (s : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch Dh F) :
    ∀ z ∈ support ((implL2h S e anc' emb fb sh Y t).run s),
      s.1.2.1.length ≤ z.2.1.2.1.length + 1 ∧ s.1.2.2.length ≤ z.2.1.2.2.length + 1 ∧
        (t.isRight = false → z.2.1.2 = s.1.2) := by
  classical
  intro z hz
  rcases t with x | q
  · change z ∈ support ((roE x : StateT _ ProbComp F) s) at hz
    simp only [roE, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨by simp, by simp, fun _ => rfl⟩
  · refine ⟨?_, ?_, fun h => by simp at h⟩ <;>
    · have hz' := runE_mem emb _ s z hz
      by_cases hq1 : ∃ i, q = .prep1 i
      · obtain ⟨i, rfl⟩ := hq1
        change (z.1, z.2.1) ∈ support (if ancQ anc' (Q5.prep1 (π := π) (F := F) (G := G) (M := M) i)
          then _ else _) at hz'
        split_ifs at hz' <;>
        · rw [support_map, Set.mem_image] at hz'
          obtain ⟨w, hw, h⟩ := hz'
          have := Frost.Fewer.Fig5.prep1L_list S e fb i _ w hw
          have h2 := congrArg (fun p => p.2) h
          simp only at h2
          rw [← h2]
          simp only at this ⊢
          omega
      · have hq : ∀ i, q ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
        rw [honest5L2_ne S e anc' fb sh Y q hq, support_map, Set.mem_image] at hz'
        obtain ⟨w, -, h⟩ := hz'
        have h2 := congrArg (fun p => p.2.2) h
        simp only at h2
        rw [← h2]
        omega

omit [DecidableEq M] in
/-- **The coin fallback is never used** when both lists are as long as the request bound. -/
theorem fallback2_eqh (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (Sh n π Dh F G M) α)
    (q : ℕ) (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q)
    (s : (St5 n π F G M × (List (Secs π F) × List (Secs π F))) × Ch Dh F)
    (hs1 : q ≤ s.1.2.1.length) (hs2 : q ≤ s.1.2.2.length) :
    (simulateQ (implL2h S e anc' emb true sh Y) oa).run s =ᵈ
      (simulateQ (implL2h S e anc' emb false sh Y) oa).run s := by
  classical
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
        change runE emb (fun s' => if ancQ anc' (Q5.prep1 (π := π) (F := F)
          (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
            prep1L S e true i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
            prep1L S e true i (s'.1, s'.2.2)) s =
          runE emb (fun s' => if ancQ anc' (Q5.prep1 (π := π) (F := F)
          (G := G) (M := M) i) then (fun z => (z.1, (z.2.1, (z.2.2, s'.2.2)))) <$>
            prep1L S e false i (s'.1, s'.2.1) else (fun z => (z.1, (z.2.1, (s'.2.1, z.2.2)))) <$>
            prep1L S e false i (s'.1, s'.2.2)) s
        unfold runE
        simp only [hL1, hL2, prep1L, nextSecs]
      · have hq : ∀ i, q' ≠ .prep1 i := fun i h => hq1 ⟨i, h⟩
        change runE emb (honest5L2 S e anc' true sh Y q').run s =
          runE emb (honest5L2 S e anc' false sh Y q').run s
        unfold runE
        rw [honest5L2_ne S e anc' true sh Y q' hq, honest5L2_ne S e anc' false sh Y q' hq]
  · obtain ⟨h1, h2, h3⟩ := implL2_lenh S e anc' emb false sh Y t s z hz
    rcases t with x | q'
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
      rw [h3 rfl]; exact hs
    · simp only [Sum.isRight_inr, ite_true] at hc ⊢
      exact ⟨by have := hs.1; omega, by have := hs.2; omega⟩

omit [DecidableEq M] in
/-- **Coins are two uniform lists**, on the signing phase from the start. -/
theorem coins_eq_list2h [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (Sh n π Dh F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c0 : Ch Dh F) :
    (simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) =ᵈ
      (Frost.ROM.unifList (Secs π F) len >>= fun L1 => Frost.ROM.unifList (Secs π F) len >>=
        fun L2 => (fun z => (z.1, (z.2.1.1, z.2.2))) <$>
          (simulateQ (implL2h S e anc' emb false sh Y) oa).run ((St5.init, (L1, L2)), c0)) := by
  classical
  have := Fintype.ofFinite F
  let : MeasurableSpace (α × (St5 n π F G M × Ch Dh F)) := ⊤
  have h := (intertwinesL2h S e anc' emb hπ len sh Y).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa (St5.init, c0) trivial
    (fun a s' => (pure (a, (s'.1.1, s'.2)) : ProbComp _))
  have hcA : cntA anc' (St5.init : St5 n π F G M) = 0 := by simp [cntA, St5.init]
  have hcN : cntN anc' (St5.init : St5 n π F G M) = 0 := by simp [cntN, St5.init]
  have e1 : (simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) =ᵈ
      ((simulateQ (implC S e emb sh Y) oa).run (St5.init, c0) >>= fun z =>
        fill2h anc' len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _)) := by
    have h2 := EvalDistEq.bind_right
      ((simulateQ (implC S e emb sh Y) oa).run (St5.init, c0))
      (f := fun z => fill2h anc' len z.2 >>= fun s' => (pure (z.1, (s'.1.1, s'.2)) : ProbComp _))
      (g := fun z => (pure z : ProbComp _)) fun z => by
        unfold fill2h
        simp only [bind_assoc, pure_bind]
        exact (EvalDistEq.bind_right _ fun _ =>
          Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).trans
          (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _)
    rw [bind_pure] at h2
    exact h2.symm
  refine e1.trans ((EvalDistEq.of_evalDist_eq h).trans ?_)
  unfold fill2h
  simp only [hcA, hcN, Nat.sub_zero, bind_assoc, pure_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun L1 hL1 => ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun L2 hL2 => ?_
  have hlen1 := Frost.ROM.length_of_mem_support_unifList hL1
  have hlen2 := Frost.ROM.length_of_mem_support_unifList hL2
  have hf := (fallback2_eqh S e anc' emb sh Y oa q hq ((St5.init, (L1, L2)), c0)
    (by simp [hlen1, hql]) (by simp [hlen2, hql])).bind_left
    (fun z => (pure (z.1, (z.2.1.1, z.2.2)) : ProbComp _))
  simpa [map_eq_bind_pure_comp] using hf

end two


/-! ## The PedPoP game with two lists -/

section pplist

variable [SampleableType F]

/-- Two independent uniform lists of `len` batch secrets. -/
noncomputable def unif2 (len : ℕ) : ProbComp (List (Secs π F) × List (Secs π F)) := do
  let L1 ← Frost.ROM.unifList (Secs π F) len
  let L2 ← Frost.ROM.unifList (Secs π F) len
  pure (L1, L2)

/-- The PedPoP signing phase with two lists (the anchors `anc'` pop the first), coin-free. -/
noncomputable def ppImpl5L2 (s : Fin n → F) (Y : G) :
    QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × (List (Secs π F) × List (Secs π F))) (OracleComp (QH5 n π F G M)))
  | .inl x => fun st => (fun c => (c, st)) <$> liftM (OracleSpec.query (spec := QH5 n π F G M) x)
  | .inr (.prep1 i) => fun st => simulateQ liftL ((honest5L2 S e anc' false s Y (.prep1 i)).run st)
  | .inr (.prep2 i Ks) => fun st =>
      simulateQ liftL ((honest5L2 S e anc' false s Y (.prep2 i Ks)).run st)
  | .inr (.prep3 i LJ) => fun st =>
      simulateQ liftL ((honest5L2 S e anc' false s Y (.prep3 i LJ)).run st)
  | .inr (.sign1 i m B) => fun st =>
      simulateQ liftL ((honest5L2 S e anc' false s Y (.sign1 i m B)).run st)
  | .inr (.sign2 i j ρs) => fun st =>
      simulateQ liftL ((honest5L2 S e anc' false s Y (.sign2 i j ρs)).run st)

/-- The game after the honest broadcasts, with the lists `L1`, `L2`. -/
noncomputable def ppBody5L2 {d : ℕ} (A : PPForger5 n d π F G M) (ω : A.Tape)
    (a : Fin n → Fin (d + 1) → F) (L1 L2 : List (Secs π F)) (hbs : Fin n → Round1Msg (d + 1) F G) :
    OracleComp (QH5 n π F G M) Bool := do
  let r ← kgComp S e A ω hbs
  if r.2.2 then do
    let r2 ← A.kg2 r.1 (hShares S e a)
    if FeldOk S e r.2.1 r2.2 then do
      let z ← (simulateQ (ppImpl5L2 S e anc' (shareOf S e a r2.2) (keyPP e hbs r.2.1))
        (A.main r2.1)).run (St5.init, (L1, L2))
      let c ← pq (qTwo z.1.2.1 (keyPP e hbs r.2.1) z.1.1)
      pure (decide (WinPP5 S z.2.1 (keyPP e hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- **A game run with the two lists**. -/
noncomputable def ppOA5L2 {d : ℕ} (A : PPForger5 n d π F G M) (ω : A.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (L1 L2 : List (Secs π F)) :
    OracleComp (QH5 n π F G M) Bool := do
  let cs ← hChal S e (π := π) (M := M) a k
  ppBody5L2 S e anc' A ω a L1 L2 (hbOf S e a k fun i => cs.getD i 0)

theorem flatL2pp (sh : Fin n → F) (Y : G) {α : Type} (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ st L c, (simulateQ (QH5 n π F G M).randomOracle
        ((simulateQ (ppImpl5L2 S e anc' sh Y) oa).run (st, L))).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (implL2h S e anc' Sum.inr false sh Y) (simulateQ embS oa)).run
          ((st, L), c) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L c; simp
  | query_bind t k ih =>
    intro st L c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with x | r
    · have h1 :
        (simulateQ (QH5 n π F G M).randomOracle
          ((ppImpl5L2 S e anc' sh Y (.inl x)).run (st, L))).run c =
          ((QH5 n π F G M).randomOracle x).run c >>= fun w => pure ((w.1, (st, L)), w.2) := by
        rw [show (ppImpl5L2 S e anc' sh Y (.inl x)).run (st, L) = (fun c => (c, (st, L))) <$>
          (liftM (OracleSpec.query (spec := QH5 n π F G M) x) : OracleComp _ F) from rfl,
          simulateQ_map, simulateQ_spec_query, StateT.run_map, map_eq_bind_pure_comp]
        rfl
      have h2 : (simulateQ (implL2h S e anc' Sum.inr false sh Y)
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
        simp only [embS, simulateQ_spec_query, implL2h, ppImpl5L2, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L2_nocoin S e anc' sh Y (.prep1 i) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | prep2 i Ks =>
        simp only [embS, simulateQ_spec_query, implL2h, ppImpl5L2, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L2_nocoin S e anc' sh Y (.prep2 i Ks) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | prep3 i LJ =>
        simp only [embS, simulateQ_spec_query, implL2h, ppImpl5L2, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L2_nocoin S e anc' sh Y (.prep3 i LJ) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | sign1 i m B =>
        simp only [embS, simulateQ_spec_query, implL2h, ppImpl5L2, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L2_nocoin S e anc' sh Y (.sign1 i m B) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _
      | sign2 i j ρs =>
        simp only [embS, simulateQ_spec_query, implL2h, ppImpl5L2, runE, StateT.run, bind_assoc,
          pure_bind]
        have hn := nocoin_run _ (honest5L2_nocoin S e anc' sh Y (.sign2 i j ρs) (st, L)) c
        simp only [StateT.run] at hn
        rw [hn]
        exact bind_congr fun w => ih _ _ _ _


theorem sign_eq2pp [Finite F] (hπ : 0 < π) (sh : Fin n → F) (Y : G) {α : Type}
    (oa : OracleComp (QSp5 n π F G M) α) (len q : ℕ) (hql : q ≤ len)
    (hq : oa.IsQueryBoundP (fun t => t.isRight = true) q) (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl ((simulateQ (ppImpl5 S e sh Y) oa).run St5.init)).run c =ᵈ
      (unif2 len >>= fun LL =>
        (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (simulateQ (QH5 n π F G M).randomOracle
          ((simulateQ (ppImpl5L2 S e anc' sh Y) oa).run (St5.init, LL))).run c) := by
  have := Fintype.ofFinite F
  rw [flatC]
  have h := coins_eq_list2h S e anc' Sum.inr hπ sh Y (simulateQ embS oa) len q hql
    (embS_bound oa q hq) c
  have h2 := h.bind_left (fun z => (pure ((z.1, z.2.1), z.2.2)) : _ → ProbComp _)
  rw [map_eq_bind_pure_comp]
  refine h2.trans ?_
  simp only [unif2, flatL2pp, bind_assoc, map_eq_bind_pure_comp,
    Function.comp_def, pure_bind]
  exact EvalDistEq.rfl


theorem ppBody_eq2 [Finite F] (hπ : 0 < π) {d : ℕ} (A : PPForger5 n d π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS)
    (ω : A.Tape) (a : Fin n → Fin (d + 1) → F) (hbs : Fin n → Round1Msg (d + 1) F G)
    (c : (QH5 n π F G M).QueryCache) :
    (simulateQ (QH5 n π F G M).romImpl (ppBody5 S e A ω a hbs)).run c =ᵈ
      (unif2 len >>= fun LL =>
        (simulateQ (QH5 n π F G M).randomOracle (ppBody5L2 S e anc' A ω a LL.1 LL.2 hbs)).run
            c) := by
  have := Fintype.ofFinite F
  unfold ppBody5 ppBody5L2
  simp only [simulateQ_bind, StateT.run_bind, romImpl_liftK]
  refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
  refine EvalDistEq.bind_right _ fun w => ?_
  by_cases h1 : w.1.2.2 = true
  · simp only [h1, ite_true, simulateQ_bind, StateT.run_bind, romImpl_liftK]
    refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
    refine EvalDistEq.bind_right _ fun w2 => ?_
    by_cases h2 : FeldOk S e w.1.2.1 w2.1.2
    · simp only [h2, ite_true, simulateQ_bind, StateT.run_bind, romImpl_liftK]
      refine ((sign_eq2pp S e anc' hπ _ _ (A.main w2.1.1) len qS hql (hS _) w2.2).bind_left _).trans
          ?_
      simp only [bind_assoc, bind_map_left]
      exact EvalDistEq.rfl
    · simp only [h2, ite_false, simulateQ_pure, StateT.run_pure]
      exact (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).symm
  · simp only [h1, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure]
    exact (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).symm

/-- **The PedPoP game with coins is the game with the batch secrets from two uniform lists** (the
anchors' and the others'). -/
theorem ppGame5_list2 [Finite F] (hπ : 0 < π) {d : ℕ} (A : PPForger5 n d π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS) :
    ppGame5 S e A =ᵈ (do
      let ω ← A.gen
      let a ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      let k ← ($ᵗ (Fin n → F) : ProbComp _)
      let LL ← unif2 len
      (simulateQ (QH5 n π F G M).randomOracle (ppOA5L2 S e anc' A ω a k LL.1 LL.2)).run' ∅) := by
  have := Fintype.ofFinite F
  unfold ppGame5
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun a =>
    EvalDistEq.bind_right _ fun k => ?_
  unfold ppOA5 ppOA5L2
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, romImpl_liftK, map_bind]
  refine EvalDistEq.trans ?_ (swap_in _ _ _).symm
  refine EvalDistEq.bind_right _ fun w => ?_
  have h := (ppBody_eq2 S e anc' hπ A len qS hql hS ω a
    (hbOf S e a k fun i => w.1.getD i 0) w.2).bind_left (fun z => (pure z.1 : ProbComp Bool))
  simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def] at h ⊢
  exact h


end pplist


/-! ## Eager evaluation of the list games -/

section eval

variable [SampleableType F] {c₀ : ℕ} (e₀ : Fin c₀ ↪ Fin n)

/-- The body of a list game, for any coin-free signing handler `P` with list state `τ`. -/
noncomputable def ppBodyG {τ : Type}
    (P : (Fin n → F) → G → QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × τ) (OracleComp (QH5 n π F G M))))
    (τ0 : τ) {d : ℕ} (B : PPForger5 n d π F G M) (ω : B.Tape) (a : Fin n → Fin (d + 1) → F)
    (hbs : Fin n → Round1Msg (d + 1) F G) : OracleComp (QH5 n π F G M) Bool := do
  let r ← kgComp S e₀ B ω hbs
  if r.2.2 then do
    let r2 ← B.kg2 r.1 (hShares S e₀ a)
    if FeldOk S e₀ r.2.1 r2.2 then do
      let z ← (simulateQ (P (shareOf S e₀ a r2.2) (keyPP e₀ hbs r.2.1)) (B.main r2.1)).run
        (St5.init, τ0)
      let c ← pq (qTwo z.1.2.1 (keyPP e₀ hbs r.2.1) z.1.1)
      pure (decide (WinPP5 S z.2.1 (keyPP e₀ hbs r.2.1) z.1.1 z.1.2.1 z.1.2.2 c))
    else pure false
  else pure false

/-- A list-game run for any coin-free signing handler. -/
noncomputable def ppOAG {τ : Type}
    (P : (Fin n → F) → G → QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × τ) (OracleComp (QH5 n π F G M))))
    (τ0 : τ) {d : ℕ} (B : PPForger5 n d π F G M) (ω : B.Tape) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) : OracleComp (QH5 n π F G M) Bool := do
  let cs ← hChal S e₀ (π := π) (M := M) a k
  ppBodyG S e₀ P τ0 B ω a (hbOf S e₀ a k fun i => cs.getD i 0)

omit [SampleableType F] in
theorem ppOA5L_eq {d : ℕ} [SampleableType F] (B : PPForger5 n d π F G M) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (L : List (Secs π F)) :
    ppOA5L S e₀ B ω a k L = ppOAG S e₀ (ppImpl5L S e₀) L B ω a k := rfl

theorem ppOA5L2_eq {d : ℕ} (B : PPForger5 n d π F G M) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (L1 L2 : List (Secs π F)) :
    ppOA5L2 S e₀ anc' B ω a k L1 L2 = ppOAG S e₀ (ppImpl5L2 S e₀ anc') (L1, L2) B ω a k := rfl

/-- A signing handler against a fixed function. -/
noncomputable def JP {τ : Type} (H : QD5 n π F G M → F)
    (P : (Fin n → F) → G → QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × τ) (OracleComp (QH5 n π F G M))))
    (sh : Fin n → F) (Y : G) : QueryImpl (QSp5 n π F G M) (StateT (St5 n π F G M × τ) Id) :=
  fun t s => (runH H ((P sh Y t).run s) []).1

omit [SampleableType F] in
/-- The honest proof challenges against `H`. -/
def chH5 (H : QD5 n π F G M → F) {d' : ℕ} (a : Fin n → Fin (d' + 1) → F) (k : Fin n → F) :
    Fin n → F :=
  fun i => H (.inl (hpt S a k i))

/-- **A list-game run against `H`.** -/
noncomputable def ppEvalG {τ : Type}
    (P : (Fin n → F) → G → QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × τ) (OracleComp (QH5 n π F G M))))
    (τ0 : τ) {d : ℕ} (B : PPForger5 n d π F G M) (H : QD5 n π F G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) : Bool :=
  let hbs := hbOf S e₀ a k (chH5 S H a k)
  let r := outH H (B.kg1 ω hbs)
  if (corrL e₀).all (fun l => decide (kgOk S.g r.2 l (H (.inl (kgPt r.2 l))))) then
    let r2 := outH H (B.kg2 r.1 (hShares S e₀ a))
    if FeldOk S e₀ r.2 r2.2 then
      let Y := keyPP e₀ hbs r.2
      let z := ((simulateQ (JP H P (shareOf S e₀ a r2.2) Y) (B.main r2.1)).run (St5.init, τ0) :
        Id _)
      decide (WinPP5 S z.2.1 Y z.1.1 z.1.2.1 z.1.2.2 (H (.inr (qTwo z.1.2.1 Y z.1.1))))
    else false
  else false

omit [SampleableType F] in
/-- **The list-game run, evaluated eagerly**, is `ppEvalG`. -/
theorem outH_ppOAG {τ : Type}
    (P : (Fin n → F) → G → QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × τ) (OracleComp (QH5 n π F G M))))
    (τ0 : τ) {d : ℕ} (B : PPForger5 n d π F G M) (H : QD5 n π F G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) :
    outH H (ppOAG S e₀ P τ0 B ω a k) = ppEvalG S e₀ P τ0 B H ω a k := by
  unfold ppOAG hChal
  rw [outH_bind, outH_mapM]
  have hb : hbOf S e₀ a k (fun i => ((List.finRange n).map fun i => outH H
      (if i ∈ corrSet e₀ then pure 0 else kq (π := π) (M := M) (hpt S a k i))).getD i 0) =
      hbOf S e₀ a k (chH5 S H a k) := by
    funext i
    unfold hbOf
    by_cases hi : i ∈ corrSet e₀
    · simp [hi]
    · simp only [hi, ite_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp), List.getElem_finRange]
      simp only [hi, ite_false, Option.map_some, Option.getD_some, Fin.cast_mk, Fin.eta]
      rfl
  rw [hb]
  unfold ppBodyG kgComp ppEvalG
  simp only [bind_assoc, pure_bind, outH_bind, outH_ite, outH_pure]
  rw [kgVerify, outH_allM]
  have hs : ∀ (sh : Fin n → F) (Y : G) {α : Type} (X : OracleComp (QSp5 n π F G M) α) (s0),
      outH H ((simulateQ (P sh Y) X).run s0) = ((simulateQ (JP H P sh Y) X).run s0 : Id _) :=
    fun sh Y _ X s0 => runH_sim_fst H _ _ (fun t st L => runH_fst' H _ L []) X s0 []
  simp only [outH_bind, outH_pure, kq, pq, outH_query, hs]

end eval


/-! ## Requests by participant -/

section req

variable [SampleableType F]

/-- The participant a request goes to. -/
def partS5 : SQ5 n π F G M → Fin n
  | .prep1 i => i
  | .prep2 i _ => i
  | .prep3 i _ => i
  | .sign1 i _ _ => i
  | .sign2 i _ _ => i

/-- Whether an answer completes a session (a successful `sign2`). -/
def flagS : (q : SQ5 n π F G M) → SQ5.Range q → Bool
  | .sign2 _ _ _, a => a.isSome
  | .prep1 _, _ => false
  | .prep2 _ _, _ => false
  | .prep3 _ _, _ => false
  | .sign1 _ _ _, _ => false

omit [DecidableEq M] in
/-- The two-list handler on a request: the participant's list, the other one kept. -/
theorem ppImpl5L2_split (sh : Fin n → F) (Y : G) (q : SQ5 n π F G M)
    (st : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    (ppImpl5L2 S e anc' sh Y (.inr q)).run st =
      if anc' (partS5 q) then
        (fun z => (z.1, (z.2.1, (z.2.2, st.2.2)))) <$>
            (ppImpl5L S e sh Y (.inr q)).run (st.1, st.2.1)
      else
        (fun z => (z.1, (z.2.1, (st.2.1, z.2.2)))) <$>
            (ppImpl5L S e sh Y (.inr q)).run (st.1, st.2.2) := by
  by_cases h : anc' (partS5 q) = true
  · rw [ite_eq_left h]
    cases q <;>
    · change simulateQ liftL (if ancQ anc' _ then _ else _) = _
      split_ifs with h1
      · rw [simulateQ_map]; rfl
      · exact absurd h h1
  · rw [ite_eq_right h]
    cases q <;>
    · change simulateQ liftL (if ancQ anc' _ then _ else _) = _
      split_ifs with h1
      · exact absurd h1 h
      · rw [simulateQ_map]; rfl

omit [DecidableEq M] in
/-- **Locality** of a PedPoP signing request. -/
theorem local5S {d₁ d₂ : ℕ} (e₁ : Fin d₁ ↪ Fin n) (e₂ : Fin d₂ ↪ Fin n) (sh₁ sh₂ : Fin n → F)
    (Y : G) (q : SQ5 n π F G M) (he : partS5 q ∈ corrSet e₁ ↔ partS5 q ∈ corrSet e₂)
    (hsh : sh₁ (partS5 q) = sh₂ (partS5 q)) (st : St5 n π F G M) (L : List (Secs π F)) :
    (ppImpl5L S e₁ sh₁ Y (.inr q)).run (st, L) =
      (fun z => (z.1, (tr (partS5 q) st (flagS q z.1) z.2.1, z.2.2))) <$>
        (ppImpl5L S e₂ sh₂ Y (.inr q)).run (canon (partS5 q) st, L) := by
  cases q <;>
  · change simulateQ liftL _ = _ <$> simulateQ liftL _
    rw [local5 S e₁ e₂ false sh₁ sh₂ Y _ _ rfl he hsh, simulateQ_map]
    rfl

end req

/-! ## The wrapper -/

section wrap

variable [SampleableType F] (e' : Fin (c + m) ↪ Fin n)

/-- The anchors' proof challenges, in participant order (`0` elsewhere). -/
def ancChal5 (a : Fin n → Fin (c + m + 1) → F) (k : Fin n → F) :
    OracleComp (QH5 n π F G M) (List F) :=
  (List.finRange n).mapM fun i =>
    if anc e e' i then kq (π := π) (M := M) (hpt S a k i) else pure 0

/-- The wrapper's tape: the forger's tape, the anchors' polynomials and proof nonces (only the
anchors' entries are used), and the anchors' list of batch secrets. -/
structure WTape5 (A : PPForger5 n (c + m) π F G M) where
  /-- The forger's tape. -/
  ω : A.Tape
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- Anchor proof nonces. -/
  k : Fin n → F
  /-- The anchors' batch secrets. -/
  L : List (Secs π F)

/-- The wrapper's state between its stages. -/
structure WSt5 (A : PPForger5 n (c + m) π F G M) where
  /-- The forger's state. -/
  st : A.St
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- The anchors' batch secrets. -/
  L : List (Secs π F)
  /-- The honest broadcasts given to the forger. -/
  hb : Fin n → Round1Msg (c + m + 1) F G
  /-- The forger's corrupted broadcasts. -/
  bc : Fin n → Round1Msg (c + m + 1) F G
  /-- The anchors' signing shares. -/
  sh : Fin n → F

/-- The wrapper's signing-phase handler: requests to anchors are answered by the honest code of
Fig. 5 (corruption set `e`, batch secrets from the wrapper's list) on the wrapper's own state, its
hash queries forwarded; everything else is forwarded. -/
noncomputable def wImpl5 (sh : Fin n → F) (Y : G) :
    QueryImpl (QSp5 n π F G M)
      (StateT (St5 n π F G M × List (Secs π F)) (OracleComp (QSp5 n π F G M)))
  | .inl x => fun s => (fun v => (v, s)) <$>
      (liftM (OracleSpec.query (spec := QSp5 n π F G M) (.inl x)) : OracleComp _ F)
  | .inr q => fun s => if anc e e' (partS5 q) then
      simulateQ (fwdL (spec₂ := SGS5 n π F G M)) ((ppImpl5L S e sh Y (.inr q)).run s) else
      (fun v => (v, s)) <$>
        (liftM (OracleSpec.query (spec := QSp5 n π F G M) (.inr q)) : OracleComp _ q.Range)

/-- **The wrapper forger**: corrupts the `c + m` participants `e'`, plays the anchors honestly
(KeyGen and signing) with its own randomness (polynomials, proof nonces and a list of `len` batch
secrets), and runs `A` (which corrupts `e`) on the rest. -/
noncomputable def wrapPP5 (len : ℕ) (A : PPForger5 n (c + m) π F G M) :
    PPForger5 n (c + m) π F G M where
  Tape := WTape5 A
  gen := do
    let ω ← A.gen
    let a ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
    let k ← ($ᵗ (Fin n → F) : ProbComp _)
    let L ← Frost.ROM.unifList (Secs π F) len
    pure ⟨ω, a, k, L⟩
  St := WSt5 A
  kg1 τ hb := do
    let cs ← ancChal5 S e e' τ.a τ.k
    let hA := repl e e' (hMsg S τ.a τ.k fun i => cs.getD i 0) hb
    let r ← A.kg1 τ.ω hA
    pure (⟨r.1, τ.a, τ.L, hA, r.2, 0⟩, repl e e' hA r.2)
  kg2 σ hs := do
    let r ← A.kg2 σ.st (hsA S e e' σ.a hs)
    pure ({ σ with st := r.1, sh := shA S e e' σ.a hs r.2 },
      fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else r.2 l i)
  main σ := Prod.fst <$>
    (simulateQ (wImpl5 S e e' σ.sh (keyPP e σ.hb σ.bc)) (A.main σ.st)).run (St5.init, σ.L)

end wrap


/-! ## The signing phases, coupled against a fixed function -/

section couple

variable [SampleableType F] (e' : Fin (c + m) ↪ Fin n) (H : QD5 n π F G M → F)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem ancOf_iff (i : Fin n) : ancOf e e' i = true ↔ anc e e' i := by
  simp [ancOf, anc]

/-- **The coupling relation** between the `c`-game's state (two lists), the wrapper's and the
`(c + m)`-game's: anchors agree with the wrapper, the others with the `(c + m)`-game, offsets
agree, and every `(c + m)`-game record is a `c`-game record. -/
structure Rel5 (sC : St5 n π F G M × (List (Secs π F) × List (Secs π F)))
    (sB sG : St5 n π F G M × List (Secs π F)) : Prop where
  ca : ∀ i, anc e e' i → comp i sC.1 = comp i sB.1
  cn : ∀ i, ¬ anc e e' i → comp i sC.1 = comp i sG.1
  offB : sB.1.off = sC.1.off
  offG : sG.1.off = sC.1.off
  recs : ∀ r ∈ sG.1.recs, r ∈ sC.1.recs
  l1 : sB.2 = sC.2.1
  l2 : sG.2 = sC.2.2

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
theorem runH_pq (x : QD5 n π F G M) (L : List (QD5 n π F G M)) :
    (runH H (liftM (OracleSpec.query (spec := QH5 n π F G M) x) : OracleComp _ F) L).1 = H x := by
  rw [show (liftM (OracleSpec.query (spec := QH5 n π F G M) x) : OracleComp _ F) =
    liftM (OracleSpec.query (spec := QH5 n π F G M) x) >>= pure from (bind_pure _).symm,
    runH_query_bind, runH_pure]

theorem JPL_inl {c₀ : ℕ} (e₀ : Fin c₀ ↪ Fin n) (sh : Fin n → F) (Y : G) (x : QD5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) :
    ((JP H (ppImpl5L S e₀) sh Y (.inl x)).run s : Id _) = (H x, s) := by
  change (runH H ((fun c => (c, s)) <$>
    liftM (OracleSpec.query (spec := QH5 n π F G M) x)) []).1 = _
  rw [runH_map', runH_pq]

theorem JPL2_inl (sh : Fin n → F) (Y : G) (x : QD5 n π F G M)
    (s : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    ((JP H (ppImpl5L2 S e anc') sh Y (.inl x)).run s : Id _) = (H x, s) := by
  change (runH H ((fun c => (c, s)) <$>
    liftM (OracleSpec.query (spec := QH5 n π F G M) x)) []).1 = _
  rw [runH_map', runH_pq]

/-- A request in a list game, by locality. -/
theorem JPL_inr {c₀ : ℕ} (e₀ : Fin c₀ ↪ Fin n) (sh₀ sh : Fin n → F) (Y : G) (q : SQ5 n π F G M)
    (he : partS5 q ∈ corrSet e₀ ↔ partS5 q ∈ corrSet e) (hsh : sh₀ (partS5 q) = sh (partS5 q))
    (s : St5 n π F G M × List (Secs π F)) :
    ((JP H (ppImpl5L S e₀) sh₀ Y (.inr q)).run s : Id _) =
      ((runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2)) []).1.1,
        (tr (partS5 q) s.1 (flagS q (runH H ((ppImpl5L S e sh Y (.inr q)).run
            (canon (partS5 q) s.1, s.2)) []).1.1)
          (runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2)) []).1.2.1,
        (runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2)) []).1.2.2)) := by
  change (runH H ((ppImpl5L S e₀ sh₀ Y (.inr q)).run (s.1, s.2)) []).1 = _
  rw [local5S S e₀ e sh₀ sh Y q he hsh, runH_map']

/-- A request in the two-list game, by locality. -/
theorem JPL2_inr (sh : Fin n → F) (Y : G) (q : SQ5 n π F G M)
    (s : St5 n π F G M × (List (Secs π F) × List (Secs π F))) :
    ((JP H (ppImpl5L2 S e anc') sh Y (.inr q)).run s : Id _) =
      if anc' (partS5 q) then
        ((runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2.1)) []).1.1,
          (tr (partS5 q) s.1 (flagS q (runH H ((ppImpl5L S e sh Y (.inr q)).run
              (canon (partS5 q) s.1, s.2.1)) []).1.1)
            (runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2.1)) []).1.2.1,
          ((runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2.1)) []).1.2.2,
            s.2.2)))
      else
        ((runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2.2)) []).1.1,
          (tr (partS5 q) s.1 (flagS q (runH H ((ppImpl5L S e sh Y (.inr q)).run
              (canon (partS5 q) s.1, s.2.2)) []).1.1)
            (runH H ((ppImpl5L S e sh Y (.inr q)).run (canon (partS5 q) s.1, s.2.2)) []).1.2.1,
          (s.2.1, (runH H ((ppImpl5L S e sh Y (.inr q)).run
              (canon (partS5 q) s.1, s.2.2)) []).1.2.2))) := by
  change (runH H ((ppImpl5L2 S e anc' sh Y (.inr q)).run s) []).1 = _
  rw [ppImpl5L2_split]
  split_ifs
  · rw [local5S S e e sh sh Y q Iff.rfl rfl, Functor.map_map, runH_map']
  · rw [local5S S e e sh sh Y q Iff.rfl rfl, Functor.map_map, runH_map']

/-- A request to an anchor: answered by the wrapper's own honest step. -/
theorem wstep5_anc (sA sT : Fin n → F) (Y : G) (q : SQ5 n π F G M) (hi : anc e e' (partS5 q))
    (sB sG : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y (.inr q)).run sB)).run sG :
      Id _) = ((JP H (ppImpl5L S e) sA Y (.inr q)).run sB, sG) := by
  change ((simulateQ (JP H (ppImpl5L S e') sT Y) (if anc e e' (partS5 q) then
      simulateQ (fwdL (spec₂ := SGS5 n π F G M)) ((ppImpl5L S e sA Y (.inr q)).run sB) else
      _)).run sG : Id _) = _
  rw [ite_eq_left hi, sim_fwd_pure H _ (fun x s => JPL_inl S H e' sT Y x s) _ sG []]
  rfl

/-- A request to a non-anchor: forwarded to the game. -/
theorem wstep5_nanc (sA sT : Fin n → F) (Y : G) (q : SQ5 n π F G M) (hi : ¬ anc e e' (partS5 q))
    (sB sG : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y (.inr q)).run sB)).run sG :
      Id _) = ((((JP H (ppImpl5L S e') sT Y (.inr q)).run sG : Id _).1, sB),
        ((JP H (ppImpl5L S e') sT Y (.inr q)).run sG : Id _).2) := by
  change ((simulateQ (JP H (ppImpl5L S e') sT Y) (if anc e e' (partS5 q) then _ else
      (fun v => (v, sB)) <$>
        (liftM (OracleSpec.query (spec := QSp5 n π F G M) (.inr q)) : OracleComp _ q.Range))).run
      sG : Id _) = _
  rw [ite_eq_right hi, simulateQ_map, simulateQ_spec_query]
  rfl

/-- A forwarded hash query of the wrapper. -/
theorem wstep5_inl (sA sT : Fin n → F) (Y : G) (x : QD5 n π F G M)
    (sB sG : St5 n π F G M × List (Secs π F)) :
    ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y (.inl x)).run sB)).run sG :
      Id _) = ((H x, sB), sG) := by
  change ((simulateQ (JP H (ppImpl5L S e') sT Y) ((fun v => (v, sB)) <$>
      (liftM (OracleSpec.query (spec := QSp5 n π F G M) (.inl x)) : OracleComp _ F))).run sG :
      Id _) = _
  rw [simulateQ_map, simulateQ_spec_query]
  change ((fun v => (v, sB)) ((JP H (ppImpl5L S e') sT Y (.inl x)).run sG : Id _).1,
    ((JP H (ppImpl5L S e') sT Y (.inl x)).run sG : Id _).2) = _
  rw [JPL_inl]

/-- **One step of the signing coupling.** -/
theorem hstep5 (he' : ∀ j, e' (Fin.castAdd m j) = e j) (sc sA sT : Fin n → F) (Y : G)
    (hsA : ∀ i, anc e e' i → sA i = sc i) (hsT : ∀ i, ¬ anc e e' i → sT i = sc i)
    (t : (QSp5 n π F G M).Domain) (sC : St5 n π F G M × (List (Secs π F) × List (Secs π F)))
    (sB sG : St5 n π F G M × List (Secs π F)) (hR : Rel5 e e' sC sB sG) :
    ((JP H (ppImpl5L2 S e (ancOf e e')) sc Y t).run sC : Id _).1 =
        ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y t).run sB)).run sG :
          Id _).1.1 ∧
      Rel5 e e' ((JP H (ppImpl5L2 S e (ancOf e e')) sc Y t).run sC : Id _).2
        ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y t).run sB)).run sG :
          Id _).1.2
        ((simulateQ (JP H (ppImpl5L S e') sT Y) ((wImpl5 S e e' sA Y t).run sB)).run sG :
          Id _).2 := by
  rcases t with x | q
  · rw [JPL2_inl, wstep5_inl]
    exact ⟨rfl, hR⟩
  · by_cases ha : anc e e' (partS5 q)
    · have hb : ancOf e e' (partS5 q) = true := (ancOf_iff e e' (partS5 q)).2 ha
      rw [JPL2_inr, ite_eq_left hb, wstep5_anc S e e' H sA sT Y q ha,
        JPL_inr S e H e sA sc Y q Iff.rfl (hsA _ ha), canon_congr ((hR.ca _ ha).symm) hR.offB,
        hR.l1]
      refine ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, rfl, hR.l2⟩⟩
      · simp only [comp_tr]; split_ifs; · rfl
        · exact hR.ca j hj
      · have hji : j ≠ partS5 q := fun h => hj (h ▸ ha)
        simp only [comp_tr, ite_eq_right hji]; exact hR.cn j hj
      · simp [tr, hR.offB]
      · simp [tr, hR.offG]
      · intro r hr; simp only [tr, List.mem_append]; exact Or.inl (hR.recs r hr)
    · have hb : ancOf e e' (partS5 q) = false := by
        cases h : ancOf e e' (partS5 q)
        · rfl
        · exact absurd ((ancOf_iff e e' (partS5 q)).1 h) ha
      rw [JPL2_inr, ite_eq_right (by simp [hb]), wstep5_nanc S e e' H sA sT Y q ha,
        JPL_inr S e H e' sT sc Y q (corr_iff e e' he' ha).symm (hsT _ ha),
        canon_congr ((hR.cn _ ha).symm) hR.offG, hR.l2]
      refine ⟨rfl, ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, hR.l1, rfl⟩⟩
      · have hji : j ≠ partS5 q := fun h => ha (h ▸ hj)
        simp only [comp_tr, ite_eq_right hji]; exact hR.ca j hj
      · simp only [comp_tr]; split_ifs; · rfl
        · exact hR.cn j hj
      · simp [tr, hR.offB]
      · simp [tr, hR.offG]
      · intro r hr
        simp only [tr, List.mem_append] at hr ⊢
        rcases hr with hr | hr
        · exact Or.inl (hR.recs r hr)
        · exact Or.inr hr

end couple


/-! ## KeyGen of the wrapper and the pointwise coupling -/

section core

variable [SampleableType F] (e' : Fin (c + m) ↪ Fin n)

/-- **The signing phase of the `c`-game is the wrapper's run in the `(c + m)`-game**: equal
outputs, and the coupling relation at the end. -/
theorem main_rel5 (he' : ∀ j, e' (Fin.castAdd m j) = e j) (H : QD5 n π F G M → F)
    (sc sA sT : Fin n → F) (Y : G)
    (hsA : ∀ i, anc e e' i → sA i = sc i) (hsT : ∀ i, ¬ anc e e' i → sT i = sc i)
    {α : Type} (X : OracleComp (QSp5 n π F G M) α) :
    ∀ s₁ s₂ s₃, Rel5 e e' s₁ s₂ s₃ →
      ((simulateQ (JP H (ppImpl5L2 S e (ancOf e e')) sc Y) X).run s₁ : Id _).1 =
          ((simulateQ (JP H (ppImpl5L S e') sT Y)
            ((simulateQ (wImpl5 S e e' sA Y) X).run s₂)).run s₃ : Id _).1.1 ∧
        Rel5 e e' ((simulateQ (JP H (ppImpl5L2 S e (ancOf e e')) sc Y) X).run s₁ : Id _).2
          ((simulateQ (JP H (ppImpl5L S e') sT Y)
            ((simulateQ (wImpl5 S e e' sA Y) X).run s₂)).run s₃ : Id _).1.2
          ((simulateQ (JP H (ppImpl5L S e') sT Y)
            ((simulateQ (wImpl5 S e e' sA Y) X).run s₂)).run s₃ : Id _).2 :=
  sim_wrap _ _ _ (Rel5 e e')
      (fun t s₁ s₂ s₃ hR => hstep5 S e e' H he' sc sA sT Y hsA hsT t s₁ s₂ s₃ hR) X

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
theorem rel5_init (L1 L2 : List (Secs π F)) :
    Rel5 (G := G) (M := M) e e' (St5.init, (L1, L2)) (St5.init, L1) (St5.init, L2) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩

/-- The wrapper's KeyGen round 1, evaluated eagerly. -/
theorem outH_kg1W5 (len : ℕ) (A : PPForger5 n (c + m) π F G M) (H : QD5 n π F G M → F)
    (τ : WTape5 A) (hb : Fin n → Round1Msg (c + m + 1) F G) :
    outH H ((wrapPP5 S e e' len A).kg1 τ hb) =
      (⟨(outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb))).1, τ.a, τ.L,
        repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb,
        (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb))).2, 0⟩,
        repl e e' (repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb)
          (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb))).2) := by
  simp only [wrapPP5]
  rw [outH_bind, ancChal5, outH_mapM]
  have hr : repl e e' (hMsg S τ.a τ.k fun i => ((List.finRange n).map fun i => outH H
      (if anc e e' i then kq (π := π) (M := M) (hpt S τ.a τ.k i) else pure 0)).getD i 0) hb =
      repl e e' (hMsg S τ.a τ.k (chH5 S H τ.a τ.k)) hb := by
    funext i
    unfold repl
    by_cases hi : anc e e' i
    · simp only [hi, ite_true]
      unfold hMsg
      beta_reduce
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp), List.getElem_finRange]
      simp only [hi, ite_true, Option.map_some, Option.getD_some, Fin.cast_mk, Fin.eta, kq,
        outH_query]
      rfl
    · simp only [hi, ite_false]
  simp only [outH_bind, outH_pure, hr]

/-- The wrapper's KeyGen round 2, evaluated eagerly. -/
theorem outH_kg2W5 (len : ℕ) (A : PPForger5 n (c + m) π F G M) (H : QD5 n π F G M → F)
    (σ : WSt5 A) (hs : Fin n → Fin n → F) :
    outH H ((wrapPP5 S e e' len A).kg2 σ hs) =
      ({ σ with
          st := (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).1
          sh := shA S e e' σ.a hs (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 },
        fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else
          (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 l i) := by
  simp only [wrapPP5]
  rw [outH_bind, outH_pure]

variable {S e e'}

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] in
/-- The honest broadcasts the forger sees are those of the `c`-game. -/
theorem hb_eq5 (he' : ∀ j, e' (Fin.castAdd m j) = e j) {a a' aT : Fin n → Fin (c + m + 1) → F}
    {k k' kT : Fin n → F} (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
    (hk : ∀ i, k i = if anc e e' i then k' i else kT i) (H : QD5 n π F G M → F) :
    repl e e' (hMsg S a' k' (chH5 S H a' k')) (hbOf S e' aT kT (chH5 S H aT kT)) =
      hbOf S e a k (chH5 S H a k) := by
  funext i
  unfold repl hbOf hMsg chH5 hpt
  by_cases hi : anc e e' i
  · rw [ite_eq_left hi, ite_eq_right hi.2, ha i, hk i, ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ha i, hk i, ite_eq_right hi, ite_eq_right hi]
    by_cases hc : i ∈ corrSet e
    · rw [ite_eq_left hc, ite_eq_left (corr_sub e e' he' hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((corr_iff e e' he' hi).2 h))]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- The output of a mapped simulation. -/
theorem sim_map_fst5 {ι σ α β : Type} {spec : OracleSpec ι} (I : QueryImpl spec (StateT σ Id))
    (X : OracleComp spec (α × β)) (s : σ) :
    ((simulateQ I (Prod.fst <$> X)).run s : Id _) =
      (((simulateQ I X).run s : Id _).1.1, ((simulateQ I X).run s : Id _).2) := by
  simp [simulateQ_map, StateT.run_map]
  rfl

/-- **The pointwise coupling**: against any fixed function `H`, with the `c`-game's polynomials
and proof nonces mixed from the `(c + m)`-game's (non-anchors) and the wrapper's (anchors), and
the anchors' batch secrets the wrapper's list, a win of `A` in the `c`-game is a win of the
wrapper in the `(c + m)`-game. -/
theorem wrap_wins5 (he' : ∀ j, e' (Fin.castAdd m j) = e j) (len : ℕ)
    (A : PPForger5 n (c + m) π F G M) (H : QD5 n π F G M → F) (ω : A.Tape)
    {a a' aT : Fin n → Fin (c + m + 1) → F} {k k' kT : Fin n → F} (L1 L2 : List (Secs π F))
    (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
    (hk : ∀ i, k i = if anc e e' i then k' i else kT i)
    (hwin : ppEvalG S e (ppImpl5L2 S e (ancOf e e')) (L1, L2) A H ω a k = true) :
    ppEvalG S e' (ppImpl5L S e') L2 (wrapPP5 S e e' len A) H ⟨ω, a', k', L1⟩ aT kT = true := by
  unfold ppEvalG at hwin ⊢
  dsimp only at hwin ⊢
  erw [outH_kg1W5]
  dsimp only
  rw [hb_eq5 he' ha hk H]
  set hbs := hbOf S e a k (chH5 S H a k) with hhbs
  set r := outH H (A.kg1 ω hbs) with hr
  erw [outH_kg2W5]
  dsimp only
  rw [hs_eq he' ha]
  set r2 := outH H (A.kg2 r.1 (hShares S e a)) with hr2
  rw [key_eq he' _ _ hbs r.2 (hb_eq5 he' ha hk H)]
  have hok : ((corrL e).all fun l =>
      decide (kgOk S.g r.2 l (H (Sum.inl (kgPt r.2 l))))) = true := by
    by_contra h; rw [ite_eq_right h] at hwin; exact Bool.false_ne_true hwin
  rw [ite_eq_left hok] at hwin
  have hfe : FeldOk S e r.2 r2.2 := by
    by_contra h; rw [ite_eq_right h] at hwin; exact Bool.false_ne_true hwin
  rw [ite_eq_left hfe] at hwin
  have hok' : ((corrL e').all fun l => decide (kgOk S.g (repl e e' hbs r.2) l
      (H (Sum.inl (kgPt (repl e e' hbs r.2) l))))) = true := by
    rw [List.all_eq_true]
    intro l hl
    have hl' : l ∈ corrSet e' := by simpa [corrL] using hl
    by_cases hla : anc e e' l
    · have hm : repl e e' hbs r.2 l =
          ⟨commit S.g (a l), ⟨k l • S.g, k l + a l 0 * H (.inl (hpt S a k l))⟩⟩ := by
        rw [repl, ite_eq_left hla, hhbs, hbOf, ite_eq_right hla.2]; rfl
      have hp : kgPt (repl e e' hbs r.2) l = hpt S a k l := by rw [kgPt, hm]; rfl
      rw [hp]
      exact decide_eq_true (kgOk_honest S.g _ l (a l) (k l) _ hm)
    · have hm : repl e e' hbs r.2 l = r.2 l := by rw [repl, ite_eq_right hla]
      have hc : l ∈ corrSet e := (corr_iff e e' he' hla).2 hl'
      have := List.all_eq_true.1 hok l (by simpa [corrL] using hc)
      rw [decide_eq_true_eq] at this ⊢
      unfold kgOk kgPt at this ⊢
      rw [hm]; exact this
  have hfe' : FeldOk S e' (repl e e' hbs r.2)
      (fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else r2.2 l i) := by
    intro l hl i hi
    beta_reduce
    by_cases hla : anc e e' l
    · rw [ite_eq_left hla, repl, ite_eq_left hla, hhbs, hbOf, ite_eq_right hla.2, ha l,
        ite_eq_left hla]
      exact shareValid_honest S.g (a' l) (S.pt i)
    · rw [ite_eq_right hla, repl, ite_eq_right hla]
      exact hfe l ((corr_iff e e' he' hla).2 hl) i (fun h => hi (corr_sub e e' he' h))
  rw [ite_eq_left hok', ite_eq_left hfe']
  simp only [wrapPP5]
  simp only [decide_eq_true_eq] at hwin ⊢
  simp only [sim_map_fst5]
  obtain ⟨hout, hrel⟩ := main_rel5 S e e' he' H (shareOf S e a r2.2)
    (shA S e e' a' (hShares S e' aT) r2.2)
    (shareOf S e' aT fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else r2.2 l i)
    (keyPP e hbs r.2) (fun i hi => shareA_eq he' ha r2.2 i hi)
    (fun i _ => shareT_eq he' ha r2.2 i) (A.main r2.1) (St5.init, (L1, L2)) (St5.init, L1)
    (St5.init, L2) (rel5_init e e' L1 L2)
  rw [← hout]
  obtain ⟨hw1, hw2⟩ := hwin
  exact decide_eq_true ⟨fun q hq => hw1 q (hrel.recs q hq), hw2⟩

end core


/-! ## Query bounds of the wrapper -/

section bound

variable [SampleableType F] {α : Type}

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- Forwarded joint-oracle queries are hash queries of the signing phase. -/
theorem fwd_boundL5 (X : OracleComp (QH5 n π F G M) α) :
    ∀ k, X.IsQueryBoundP (fun _ => True) k →
      (simulateQ (fwdL (spec₂ := SGS5 n π F G M)) X).IsQueryBoundP
        (fun x : (QSp5 n π F G M).Domain => x.isLeft = true) k := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind p k ih =>
    intro b hb
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [simulateQ_bind, simulateQ_spec_query, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hb ⊢
    exact ⟨hb.1, fun v => ih v _ (hb.2 v)⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- Forwarded joint-oracle queries are no requests. -/
theorem fwd_boundS5 (X : OracleComp (QH5 n π F G M) α) :
    (simulateQ (fwdL (spec₂ := SGS5 n π F G M)) X).IsQueryBoundP
        (fun x : (QSp5 n π F G M).Domain => isSignS x = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind p k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isSignS]), fun v => ?_⟩
    rw [ite_eq_right (by simp [isSignS])]
    exact ih v

omit [DecidableEq M] in
/-- An honest request of the list game makes at most `2n + 2` hash queries. -/
theorem ppImpl5L_req_bound {c₀ : ℕ} (e₀ : Fin c₀ ↪ Fin n) (sh : Fin n → F) (Y : G)
    (q : SQ5 n π F G M) (s : St5 n π F G M × List (Secs π F)) :
    ((ppImpl5L S e₀ sh Y (.inr q)).run s).IsQueryBoundP (fun _ => True) (hcost n) := by
  have hl : ∀ t : (RS5 n π F G M).Domain, (liftL (n := n) (π := π) (F := F) (G := G) (M := M)
      t).IsQueryBoundP (fun _ => True) (if t.isRight = true then 1 else 0) := by
    intro t
    rcases t with mm | x
    · exact isQueryBoundP_pure _ _ _
    · simp [liftL]
  cases q <;>
  · exact sim_bound liftL (fun t => t.isRight = true) (fun _ => True) hl _ _
      (honest5L_bound S e₀ sh Y _ s)

variable {S : Setup n F G Ctx} {e : Fin c ↪ Fin n} {e' : Fin (c + m) ↪ Fin n}

omit [DecidableEq M] in
/-- A step of the wrapper's signing phase: one hash query for a hash query, at most `2n + 2`
for a request. -/
theorem wImpl5_stepH (sh : Fin n → F) (Y : G) (t : (QSp5 n π F G M).Domain)
    (s : St5 n π F G M × List (Secs π F)) :
    ((wImpl5 S e e' sh Y t).run s).IsQueryBoundP (fun x => x.isLeft = true)
      ((if t.isLeft = true then 1 else 0) + (if isSignS t = true then hcost n else 0)) := by
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp
  · change IsQueryBoundP (if anc e e' (partS5 q) then _ else _) _ _
    by_cases hi : anc e e' (partS5 q)
    · rw [ite_eq_left hi]
      exact (fwd_boundL5 _ _ (ppImpl5L_req_bound S e sh Y q s)).mono (by simp [isSignS])
    · rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      simp

omit [DecidableEq M] in
/-- A step of the wrapper's signing phase: at most one request, and only for a request. -/
theorem wImpl5_stepS (sh : Fin n → F) (Y : G) (t : (QSp5 n π F G M).Domain)
    (s : St5 n π F G M × List (Secs π F)) :
    ((wImpl5 S e e' sh Y t).run s).IsQueryBoundP (fun x => isSignS x = true)
      (if isSignS t = true then 1 else 0) := by
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp [isSignS]
  · change IsQueryBoundP (if anc e e' (partS5 q) then _ else _) _ _
    by_cases hi : anc e e' (partS5 q)
    · rw [ite_eq_left hi]
      exact (fwd_boundS5 _).mono (Nat.zero_le _)
    · rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      simp [isSignS]

omit [DecidableEq M] in
/-- **The wrapper's query bounds**: the anchors' KeyGen proofs add at most `n` hash queries to
round 1, and each request at most `2n + 2` hash queries (the anchors' honest steps). -/
theorem wrap_bounded5 (len : ℕ) {A : PPForger5 n (c + m) π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) :
    PPBounded5 (wrapPP5 S e e' len A) (n + q₁) q₂ (qM + hcost n * qS) qS where
  kg1 τ hb := by
    simp only [wrapPP5]
    refine isQueryBoundP_bind ((mapM_bound _ _ (fun _ => 1) (fun i => ?_) _).mono (by simp))
      fun cs _ => (isQueryBoundP_bind (hA.kg1 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by simp)
    split
    · simp [kq]
    · trivial
  kg2 σ hs := by
    simp only [wrapPP5]
    exact (isQueryBoundP_bind (hA.kg2 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  mainH σ := by
    simp only [wrapPP5]
    rw [isQueryBoundP_map_iff]
    simpa using simulateQ_bound_two _ 1 (hcost n) (wImpl5_stepH _ _) (A.main σ.st) qM qS
      (St5.init, σ.L) (hA.mainH _) (hA.mainS _)
  mainS σ := by
    simp only [wrapPP5]
    rw [isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainS _) (wImpl5_stepS _ _) _

end bound


/-! ## The probability hop -/

section prob

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M] (e' : Fin (c + m) ↪ Fin n)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Fintype G] [Fintype M] in
theorem swap_bind {α β γ : Type} (X : ProbComp α) (Y : ProbComp β) (K : α → β → ProbComp γ) :
    (X >>= fun a => Y >>= fun b => K a b) =ᵈ (Y >>= fun b => X >>= fun a => K a b) :=
  EvalDistEq.bind_bind_swap _ _ _

/-- The `c`-game, with the batch secrets from two lists, the anchors' polynomials and proof
nonces split off, and the oracle drawn eagerly. -/
theorem ppGame5_split (hπ : 0 < π) (A : PPForger5 n (c + m) π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS) :
    ppGame5 S e A =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let L1 ← Frost.ROM.unifList (Secs π F) len
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let L2 ← Frost.ROM.unifList (Secs π F) len
      let H ← ($ᵗ (QD5 n π F G M → F) : ProbComp _)
      pure (outH H (ppOA5L2 S e (ancOf e e') A ω (mixF (fun i => ¬ anc e e' i) a' aT)
        (mixF (fun i => ¬ anc e e' i) k' kT) L1 L2))) := by
  refine (ppGame5_list2 S e (ancOf e e') hπ A len qS hql hS).trans ?_
  refine EvalDistEq.bind_right _ fun ω => ?_
  have e1 : ∀ a k (LL : List (Secs π F) × List (Secs π F)),
      (simulateQ (QH5 n π F G M).randomOracle (ppOA5L2 S e (ancOf e e') A ω a k LL.1 LL.2)).run'
          ∅ =ᵈ
        (($ᵗ (QD5 n π F G M → F) : ProbComp _) >>= fun H =>
          pure (outH H (ppOA5L2 S e (ancOf e e') A ω a k LL.1 LL.2))) := fun a k LL => by
    refine (lazy_eq_eager _).trans ?_
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.refl _
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun LL => e1 a k LL).trans ?_
  refine (unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  -- a', aT, k', kT, LL, H
  simp only [unif2, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun a' => ?_
  refine (swap_bind _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun k' => ?_
  -- aT, kT, L1, L2, H
  refine (EvalDistEq.bind_right _ fun aT => swap_bind _ _ _).trans ?_
  exact swap_bind _ _ _

/-- The `(c + m)`-game against the wrapper, with the batch secrets from a list and the oracle
drawn eagerly. -/
theorem ppGame5_wrap_eq (hπ : 0 < π) (A : PPForger5 n (c + m) π F G M) (len qS : ℕ)
    (hql : qS ≤ len) (hS : ∀ st, ((wrapPP5 S e e' len A).main st).IsQueryBoundP
      (fun t => t.isRight = true) qS) :
    ppGame5 S e' (wrapPP5 S e e' len A) =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let L1 ← Frost.ROM.unifList (Secs π F) len
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let L2 ← Frost.ROM.unifList (Secs π F) len
      let H ← ($ᵗ (QD5 n π F G M → F) : ProbComp _)
      pure (outH H (ppOA5L S e' (wrapPP5 S e e' len A) ⟨ω, a', k', L1⟩ aT kT L2))) := by
  refine (ppGame5_list S e' hπ (wrapPP5 S e e' len A) len qS hql hS).trans ?_
  simp only [wrapPP5, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun a' =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun L1 =>
    EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_right _ fun kT =>
    EvalDistEq.bind_right _ fun L2 => ?_
  refine (lazy_eq_eager _).trans ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

omit [Fintype F] [Fintype G] [Fintype M] in
/-- **The wrapper wins at least as often**: the success probability of `A` with the `c`
corruptions `e` (threshold `c + m + 1`) is at most that of `wrapPP5 S e e' qS A` with the `c + m`
corruptions `e'`. -/
theorem ppGame5_le_wrap [Finite M] [Finite G] [Finite F] (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (hπ : 0 < π)
    {A : PPForger5 n (c + m) π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS) :
    Pr{let b ← ppGame5 S e A}[b = true] ≤
      Pr{let b ← ppGame5 S e' (wrapPP5 S e e' qS A)}[b = true] := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  have hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS := fun st =>
    (hA.mainS st).of_imp fun t ht => by rcases t with _ | _ <;> simp_all [isSignS]
  have hW := wrap_bounded5 (S := S) (e := e) (e' := e') qS hA
  have hSW : ∀ st, ((wrapPP5 S e e' qS A).main st).IsQueryBoundP (fun t => t.isRight = true) qS :=
    fun st => (hW.mainS st).of_imp fun t ht => by rcases t with _ | _ <;> simp_all [isSignS]
  rw [(ppGame5_split S e e' hπ A qS qS le_rfl hS).prEvent_eq,
    (ppGame5_wrap_eq S e e' hπ A qS qS le_rfl hSW).prEvent_eq]
  refine prEvent_bind_mono _ _ _ fun ω _ => ?_
  refine prEvent_bind_mono _ _ _ fun a' _ => ?_
  refine prEvent_bind_mono _ _ _ fun k' _ => ?_
  refine prEvent_bind_mono _ _ _ fun L1 _ => ?_
  refine prEvent_bind_mono _ _ _ fun aT _ => ?_
  refine prEvent_bind_mono _ _ _ fun kT _ => ?_
  refine prEvent_bind_mono _ _ _ fun L2 _ => ?_
  refine prEvent_bind_mono _ _ _ fun H _ => ?_
  rw [ppOA5L2_eq, outH_ppOAG]
  erw [ppOA5L_eq, outH_ppOAG]
  have hmix : ∀ {X : Type} (u v : Fin n → X) (i : Fin n),
      mixF (fun i => ¬ anc e e' i) u v i = if anc e e' i then u i else v i := by
    intro X u v i; by_cases h : anc e e' i <;> simp [mixF, h]
  by_cases hb : ppEvalG S e (ppImpl5L2 S e (ancOf e e')) (L1, L2) A H ω
      (mixF (fun i => ¬ anc e e' i) a' aT) (mixF (fun i => ¬ anc e e' i) k' kT) = true
  · rw [wrap_wins5 he' qS A H ω L1 L2 (hmix a' aT) (hmix k' kT) hb]
    rw [hb]
  · simp only [Bool.not_eq_true] at hb
    rw [hb]
    simp

end prob


/-! ## The theorem -/

/-- **FROST-Interactive (exact Figs. 4–5) with PedPoP key generation is unforgeable under OMDL
for any number `c ≤ t − 1` of corruptions** (ROM, strong win condition, threshold
`t = c + m + 1`). The forger `A` corrupts `e`; the reduction is the PedPoP reduction `toB5` (then
`red5`) run on the wrapper `wrapPP5 S e e' q_S A`, which corrupts `e' ⊇ e` and plays the `m`
extra participants honestly. Its bounds are those of `A` with `n` more round-1 hash queries and
`2n + 2` more hash queries per request. -/
theorem frostFig5PedPoP_omdl_fewer [SampleableType F] [Fintype F] [Finite G] [Finite M]
    [Inhabited M] (S : Setup n F G Ctx)
    (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (h : Fin n) (hh : h ∉ corrSet e') (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (A : PPForger5 n (c + m) π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS)
    (N : ℕ) :
    let Q := (n + q₁) + (c + m) + q₂ + (qM + hcost n * qS)
    let qH := (n + q₁) * (1 + (c + m) * N) + q₂ + (qM + hcost n * qS)
    let qO := qS + 1
    let ε := Pr{let b ← ppGame5 S e A}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) -
        badHop n π qH qO (Fintype.card F)
    ε * (ε / (q5 n π qH qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
        (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e' (NB := qO + 1)
        (toB5 S e' h (wrapPP5 S e e' qS A) Q N)))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  intro Q qH qO ε
  have hW := frostFig5PedPoP_omdl S e' h hh hinj hπ (wrapPP5 S e e' qS A)
    (wrap_bounded5 (S := S) (e := e) (e' := e') qS hA) N
  have hle : ε ≤ Pr{let b ← ppGame5 S e' (wrapPP5 S e e' qS A)}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) -
        badHop n π qH qO (Fintype.card F) :=
    tsub_le_tsub_right (tsub_le_tsub_right (ppGame5_le_wrap S e e' he' hπ hA) _) _
  refine le_trans ?_ hW
  exact tsub_le_tsub_right (tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _) _

end Frost.Fewer.Fig5PedPoP
