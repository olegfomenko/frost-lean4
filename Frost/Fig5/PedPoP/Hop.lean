import Frost.Fig5.PedPoP.Valid

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: the game hop to the trusted-dealer game

  `ppGame_le`: the PedPoP forger's success probability is at most the reduction's success
  probability in the trusted-dealer list game `realGame5L` (batch secrets from a uniform list of
  length `len ≥ q_S`) plus the extraction failure `d Q (1/(N+1) + N/|F|)`.

  For fixed signing hashes, forger tape and nonces, the steps are:
  1. the honest polynomials are the dealer's (for `h`) and the reduction's (for the others)
     (`unif_update_evalDistEq`);
  2. every honest proof challenge is a fresh uniform value programmed at its proof point
     (`program_evalDistEq`, one involution on the oracle and the challenges);
  3. `h`'s proof is simulated: proof nonce `k` and challenge `c` become `(c, μ = k + a₀ c)`;
  4. the run against a uniform KeyGen proof oracle is the seeded run over a uniform seed
     (`seed_eager`);
  5. a seeded PedPoP success is a success of the reduction, unless the extraction fails
     (`bWin_of_pp`, `extFail_of_pp`, `prEvent_extFail_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ} {α β : Type}

/-! ## The PedPoP experiment as a seeded run -/

section inner

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq F] [Finite F] [SampleableType F] [Inhabited M] [DecidableEq M] in
/-- The honest proof challenges against a fixed proof oracle `Hk`: in the eager run of the
substituted computation, the proof queries over `xs` (`0` for a corrupted participant) return
the values `Hk (hpt S a k i)`, and the continuation `g` runs on that list. -/
theorem outH_hChal (Hp : D5 n π F G M → F) (Hk : KD n G → F) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) (xs : List (Fin n)) (g : List F → OracleComp (QH5 n π F G M) α) :
    outH Hk (subP Hp ((xs.mapM fun i => if i ∈ corrSet e then pure 0 else kq (M := M)
      (hpt S a k i)) >>= g)) =
      outH Hk (subP Hp (g (xs.map fun i => if i ∈ corrSet e then 0 else Hk (hpt S a k i)))) := by
  induction xs generalizing g with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_assoc, List.map_cons]
    by_cases hx : x ∈ corrSet e
    · simp only [hx, ite_true, pure_bind]
      exact ih (fun rest => g (0 :: rest))
    · simp only [hx, ite_false, kq]
      rw [subP_query_inl, outH_query_bind]
      exact ih (fun rest => g (Hk (hpt S a k x) :: rest))

/-- The PedPoP experiment for fixed signing hashes, tape, polynomials and batch secrets: the honest
proof nonces, then the KeyGen proof oracle. -/
noncomputable def innerK [Fintype G] (A : PPForger5 n d π F G M) (ω : A.Tape)
    (a : Fin n → Fin (d + 1) → F) (L : List (Secs π F)) (Hp : D5 n π F G M → F) :
    ProbComp Bool := do
  let k ← ($ᵗ (Fin n → F) : ProbComp _)
  let Hk ← ($ᵗ (KD n G → F) : ProbComp _)
  pure (outH (Sum.elim Hk Hp) (ppOA5L S e A ω a k L))

omit [DecidableEq F] [SampleableType F] [Inhabited M] [DecidableEq G] [DecidableEq M] in
/-- `h`'s simulated proof is a real one. For an honest `h`, the honest broadcasts `hbOf` for the
polynomials `aOf h f τ`, the proof nonces `τ.kT` with `h`'s set to `τ.μ - f 0 * τ.c`, and the
challenges `τ.cT` with `h`'s set to `τ.c` are the reduction's broadcasts `hbT`. -/
theorem hbOf_eq {A : PPForger5 n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) :
    hbOf S e (aOf h f τ) (Function.update τ.kT h (τ.μ - f 0 * τ.c))
      (mask e (Function.update τ.cT h τ.c)) = hbT S e h f τ := by
  funext i
  unfold hbOf hbT hbsB
  by_cases hc : i ∈ corrSet e
  · simp [hc]
  · simp only [hc, ite_false, mask]
    by_cases hi : i = h
    · subst hi
      simp only [aOf, Function.update_self, ite_true]
      rw [commitB_eq S e f]
      congr 2
      · unfold rB; rw [sub_smul, smul_smul, mul_comm]
      · ring
    · simp [hi, aOf]

omit [DecidableEq F] [Finite F] [SampleableType F] [Inhabited M] [DecidableEq M] in
/-- The cache `cacheP` that programs the honest proof points (polynomials `aOf h f τ`, nonces
`τ.kT` with `h`'s set to `τ.μ - f 0 * τ.c`) with the challenges `τ.cT`, `h`'s set to `τ.c`, is
the reduction's programmed cache `c0T`. -/
theorem cacheP_eq {A : PPForger5 n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    cacheP e (hpt S (aOf h f τ) (Function.update τ.kT h (τ.μ - f 0 * τ.c)))
      (Function.update τ.cT h τ.c) = c0T S e h f τ := by
  unfold cacheP c0T c0B
  congr 1
  funext y
  have hpt_eq : hpt S (aOf h f τ) (Function.update τ.kT h (τ.μ - f 0 * τ.c)) y.1 =
      hpB S h (f 0 • S.g) τ y.1 := by
    unfold hpt hpB aOf
    by_cases hy : y.1 = h
    · rw [hy]; simp only [Function.update_self, ite_true]
      congr 2
      unfold rB; rw [sub_smul, smul_smul, mul_comm]
    · simp [hy]
  have hc_eq : Function.update τ.cT h τ.c y.1 = hcB h τ y.1 := by
    unfold hcB
    by_cases hy : y.1 = h
    · rw [hy]; simp
    · simp [hy]
  rw [hpt_eq, hc_eq]

omit [Inhabited M] in
/-- **The PedPoP experiment is the seeded run** over the reduction's randomness: the honest proofs
are programmed, `h`'s is simulated, and the KeyGen proof oracle is answered from a uniform seed. -/
theorem innerK_eq [Fintype G] {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N : ℕ) (hQ : q₁ + d + q₂ + qM ≤ Q)
    (ω : A.Tape) (f : Fin (d + 1) → F) (aT : Fin n → Fin (d + 1) → F)
    (L : List (Secs π F)) (Hp : D5 n π F G M → F) :
    innerK S e A ω (Function.update aT h f) L Hp =ᵈ
      (fun τ => ppSeed S e h A f L τ Hp) <$> seedRest A Q N ω aT := by
  have := Fintype.ofFinite F
  set a := Function.update aT h f with ha
  have e1 : ∀ k Hk, outH (Sum.elim Hk Hp) (ppOA5L S e A ω a k L) =
      outH Hk
          (subP Hp (ppBody5L S e A ω a L (hbOf S e a k (mask e fun i => Hk (hpt S a k i))))) := by
    intro k Hk
    rw [outH_subP]; unfold ppOA5L hChal
    rw [outH_hChal]
    congr 4
    funext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    simp [mask]
  unfold innerK
  simp only [e1]
  -- the honest challenges are programmed
  refine (EvalDistEq.bind_right _ fun k => program_evalDistEq e (hpt S a k) (fun _ => rfl)
    (fun H c => (pure (outH H (subP Hp (ppBody5L S e A ω a L (hbOf S e a k c)))) :
      ProbComp Bool))).trans ?_
  -- `h`'s proof nonce and challenge
  refine (unif_update_evalDistEq h _).trans ?_
  refine (EvalDistEq.bind_right _ fun kT => EvalDistEq.bind_right _ fun xk =>
    unif_update_evalDistEq h _).trans ?_
  refine (EvalDistEq.bind_right _ fun kT => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun kT => EvalDistEq.bind_right _ fun cT =>
    pair_cov _ (cov_bijective (f 0)) _).trans ?_
  unfold seedRest
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun kT => EvalDistEq.bind_right _ fun cT =>
    EvalDistEq.bind_right _ fun c => EvalDistEq.bind_right _ fun μ => ?_
  have hb := hbOf_eq S e h hh f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)
  have hc := cacheP_eq S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)
  simp only [aOf] at hb hc
  rw [hb, hc]
  set oa := subP Hp (ppBody5L S e A ω a L (hbT S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)))
  have hse := seed_eager oa _ (ppBody_bound hA ω a L _ Hp) Q hQ
    (c0T S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)) []
  rw [map_eq_bind_pure_comp] at hse
  refine hse.symm.trans ?_
  refine EvalDistEq.bind_right _ fun u => ?_
  have hpp : ∀ vs, ppSeed S e h A f L (⟨ω, c, μ, aT, kT, cT, u, vs⟩ : BTape A) Hp =
      (runSeed oa (c0T S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A), u, [])).1 := fun _ => rfl
  simp only [hpp]
  exact (bind_const_evalDistEq _ _).symm

/-! ## The inner hop -/

/-- The reduction's win, for fixed signing hashes. -/
def BWin (A : PPForger5 n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F) (L : List (Secs π F))
    (Hp : D5 n π F G M → F) (τ : BTape A) : Prop :=
  Win5 S (outH Hp (oa5L S e (toB5 S e h A Q N) τ (shF S f) (f 0 • S.g) L))
    (outH Hp (oa5L S e (toB5 S e h A Q N) τ (shF S f) (f 0 • S.g) L)).c

noncomputable instance (A : PPForger5 n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F)
    (L : List (Secs π F)) (Hp : D5 n π F G M → F) (τ : BTape A) :
    Decidable (BWin S e h A Q N f L Hp τ) :=
  inferInstanceAs (Decidable (Win5 _ _ _))

omit [DecidableEq G] [DecidableEq M] [Finite F] [Inhabited M] [Field F] [AddCommGroup G]
  [Module F G] [DecidableEq F] in
/-- Every tape drawn by `seedRest` has a main seed of length `Q` and rerun seeds of length `Q`. -/
theorem mem_support_seedRest {A : PPForger5 n d π F G M} {Q N : ℕ} {ω : A.Tape}
    {aT : Fin n → Fin (d + 1) → F} {τ : BTape A} (hτ : τ ∈ support (seedRest A Q N ω aT)) :
    τ.u.length = Q ∧ ∀ v ∈ τ.vs, v.length = Q := by
  classical
  unfold seedRest at hτ
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hτ
  obtain ⟨kT, -, cT, -, c, -, μ, -, u, hu, vs, hvs, rfl⟩ := hτ
  exact ⟨length_of_mem_support_unifList hu,
    fun v hv => length_of_mem_support_unifList (mem_support_of_mem_reps hvs v hv)⟩

/-- **The inner hop**: for fixed signing hashes, forger tape, polynomials and nonces. -/
theorem inner_le [Fintype F] [Fintype G] {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N : ℕ) (hQ : q₁ + d + q₂ + qM ≤ Q)
    (ω : A.Tape) (f : Fin (d + 1) → F) (aT : Fin n → Fin (d + 1) → F)
    (L : List (Secs π F)) (Hp : D5 n π F G M → F) :
    Pr{let b ← innerK S e A ω (Function.update aT h f) L Hp}[b = true] ≤
      Pr{let τ ← seedRest A Q N ω aT}[BWin S e h A Q N f L Hp τ] +
        d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  rw [(innerK_eq S e h hA hh Q N hQ ω f aT L Hp).prEvent_eq, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ (fun τ => BWin S e h A Q N f L Hp τ ∨
    ExtFail S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u τ.vs) fun τ hτ hpp => ?_) ?_
  · obtain ⟨hu, hvs⟩ := mem_support_seedRest hτ
    by_cases hext : ExtOK S e h A Q N f τ Hp
    · exact Or.inl (bWin_of_pp S e h hh A Q N f L Hp τ hext hpp)
    · exact Or.inr (extFail_of_pp S e h hA Q N (by omega) f L τ Hp hu hvs hpp hext)
  refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
  unfold seedRest
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kT _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun cT _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun c _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun μ _ => ?_
  have := prEvent_extFail_le S e Hp A ω (hbT S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A))
    (c0T S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)) Q N (q₁ + d)
    (subP_bound Hp _ _ (kgComp_boundL (S := S) (e := e) hA ω _)) (by omega)
  refine le_trans (le_of_eq ?_) this
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

/-! ## The two games, reordered -/

omit [DecidableEq F] [DecidableEq M] [Finite F] [Inhabited M] [Field F] [AddCommGroup G]
  [Module F G] [DecidableEq G] in
/-- A uniform function on the joint domain is a pair of independent uniform functions. -/
theorem unif_QD_split [Fintype F] [Fintype G] [Fintype M] {γ : Type}
    (k : (QD5 n π F G M → F) → ProbComp γ) :
    (($ᵗ (QD5 n π F G M → F) : ProbComp _) >>= k) =ᵈ
      (($ᵗ (KD n G → F) : ProbComp _) >>= fun Hk => ($ᵗ (D5 n π F G M → F) : ProbComp _) >>=
        fun Hp => k (Sum.elim Hk Hp)) := by
  have hb : Function.Bijective (fun p : (KD n G → F) × (D5 n π F G M → F) => Sum.elim p.1 p.2) :=
    (Equiv.sumArrowEquivProdArrow (KD n G) (D5 n π F G M) F).symm.bijective
  have := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at this
  simp only [bind_assoc, pure_bind] at this
  exact this.symm

omit [Finite F] [Inhabited M] in
/-- **The PedPoP game, reordered**: tape, batch secrets, signing hashes, `h`'s polynomial, the
other polynomials, then the inner experiment. -/
theorem ppGame_evalDistEq [Fintype F] [Fintype G] [Fintype M] (hπ : 0 < π)
    (A : PPForger5 n d π F G M) (len qS : ℕ) (hql : qS ≤ len)
    (hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS) :
    ppGame5 S e A =ᵈ (do
      let ω ← A.gen
      let L ← Frost.ROM.unifList (Secs π F) len
      let Hp ← ($ᵗ (D5 n π F G M → F) : ProbComp _)
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      innerK S e A ω (Function.update aT h f) L Hp) := by
  refine (ppGame5_list S e hπ A len qS hql hS).trans ?_
  unfold innerK
  refine EvalDistEq.bind_right _ fun ω => ?_
  have e1 : ∀ (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (L : List (Secs π F)),
      (simulateQ (QH5 n π F G M).randomOracle (ppOA5L S e A ω a k L)).run' ∅
      =ᵈ (($ᵗ (KD n G → F) : ProbComp _) >>= fun Hk => ($ᵗ (D5 n π F G M → F) : ProbComp _) >>=
        fun Hp => pure (outH (Sum.elim Hk Hp) (ppOA5L S e A ω a k L))) := fun a k L => by
    refine (lazy_eq_eager _).trans ?_
    rw [map_eq_bind_pure_comp]
    exact unif_QD_split (fun H => pure (outH H (ppOA5L S e A ω a k L)))
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun L => e1 a k L).trans ?_
  -- move the list first
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_bind_swap ($ᵗ (Fin n → F) : ProbComp _)
    (Frost.ROM.unifList (Secs π F) len) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
    (Frost.ROM.unifList (Secs π F) len) _).trans ?_
  refine EvalDistEq.bind_right _ fun L => ?_
  -- move the signing hashes first
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_bind_swap ($ᵗ (KD n G → F) : ProbComp _) ($ᵗ (D5 n π F G M → F) : ProbComp _)
      _).trans ?_
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_bind_swap ($ᵗ (Fin n → F) : ProbComp _)
    ($ᵗ (D5 n π F G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (D5 n π F G M → F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun Hp => ?_
  -- `h`'s polynomial
  refine (unif_update_evalDistEq h _).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- **The reduction's list game, reordered.** -/
theorem realGameB_evalDistEq [Fintype F] [Fintype G] [Fintype M] (A : PPForger5 n d π F G M)
    (Q N len : ℕ) :
    realGame5L S e (toB5 S e h A Q N) len =ᵈ (do
      let ω ← A.gen
      let L ← Frost.ROM.unifList (Secs π F) len
      let Hp ← ($ᵗ (D5 n π F G M → F) : ProbComp _)
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      (fun τ => decide (BWin S e h A Q N f L Hp τ)) <$> seedRest A Q N ω aT) := by
  have e1 : ∀ (f : Fin (d + 1) → F) (L : List (Secs π F)) (τ : BTape A),
      ((simulateQ (H5 n π F G M).randomOracle
      (oa5L S e (toB5 S e h A Q N) τ (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) L)).run' ∅ >>=
        fun r => (pure (decide (Win5 S r r.c)) : ProbComp Bool)) =ᵈ
      (($ᵗ (D5 n π F G M → F) : ProbComp _) >>= fun Hp =>
        pure (decide (BWin S e h A Q N f L Hp τ))) := fun f L τ => by
    have := (lazy_eq_eager (oa5L S e (toB5 S e h A Q N) τ (fun i => evalCoeffs f (S.pt i))
      (f 0 • S.g) L)).bind_left (fun r => (pure (decide (Win5 S r r.c)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  have step : realGame5L S e (toB5 S e h A Q N) len =ᵈ
      (($ᵗ (Fin (d + 1) → F) : ProbComp _) >>= fun f => A.gen >>= fun ω =>
        ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= fun τ => Frost.ROM.unifList (Secs π F) len >>= fun L =>
            ($ᵗ (D5 n π F G M → F) : ProbComp _) >>= fun Hp =>
              (pure (decide (BWin S e h A Q N f L Hp τ)) : ProbComp Bool)) := by
    unfold realGame5L
    refine EvalDistEq.bind_right _ fun f => ?_
    have hg : ∀ k : (toB5 S e h A Q N).Tape → ProbComp Bool, ((toB5 S e h A Q N).gen >>= k) =
        A.gen >>= fun ω => ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= k := fun k => by
      change bGen A Q N >>= (fun τ : BTape A => k τ) =
        A.gen >>= fun ω => ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= fun τ : BTape A => k τ
      simp only [bGen, seedExp, bind_assoc]
    rw [hg]
    exact EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun aT =>
      EvalDistEq.bind_right _ fun τ => EvalDistEq.bind_right _ fun L => e1 f L τ
  refine step.trans ?_
  -- the forger's tape first
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _) A.gen _).trans ?_
  refine EvalDistEq.bind_right _ fun ω => ?_
  -- the list next
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_bind_swap (seedRest A Q N ω aT) (Frost.ROM.unifList (Secs π F) len) _).trans ?_
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_bind_swap
    ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) (Frost.ROM.unifList (Secs π F) len) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _)
    (Frost.ROM.unifList (Secs π F) len) _).trans ?_
  refine EvalDistEq.bind_right _ fun L => ?_
  -- the signing hashes before the polynomials
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_bind_swap (seedRest A Q N ω aT) ($ᵗ (D5 n π F G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_bind_swap
    ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) ($ᵗ (D5 n π F G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (D5 n π F G M → F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun Hp => EvalDistEq.bind_right _ fun f =>
    EvalDistEq.bind_right _ fun aT => ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

/-! ## The hop -/

/-- **The hop to the trusted-dealer list game.** -/
theorem ppGame_le [Fintype F] [Finite G] [Finite M] (hπ : 0 < π) {A : PPForger5 n d π F G M}
    {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N len : ℕ)
    (hQ : q₁ + d + q₂ + qM ≤ Q) (hql : qS ≤ len) :
    Pr{let b ← ppGame5 S e A}[b = true] ≤
      Pr{let b ← realGame5L S e (toB5 S e h A Q N) len}[b = true] +
        d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  have hS : ∀ st, (A.main st).IsQueryBoundP (fun t => t.isRight = true) qS := fun st =>
    (hA.mainS st).of_imp fun t ht => by rcases t with _ | _ <;> simp_all [isSignS]
  rw [(ppGame_evalDistEq S e h hπ A len qS hql hS).prEvent_eq,
    (realGameB_evalDistEq S e h A Q N len).prEvent_eq]
  refine prEvent_bind_le_add _ _ _ _ _ _ fun ω _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun L _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun Hp _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun f _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun aT _ => ?_
  rw [prEvent_map]
  simpa using inner_le S e h hA hh Q N hQ ω f aT L Hp

end inner

end Frost.Fig5.PedPoP
