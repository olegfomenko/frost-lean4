import Frost.Plain.PedPoP.Valid

/-!
  # Plain FROST with PedPoP: the game hop to the trusted-dealer game

  `ppGame_le`: the PedPoP forger's success probability is at most the reduction's success
  probability in the trusted-dealer game plus the extraction failure `d Q (1/(N+1) + N/|F|)`.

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

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α β : Type}

/-! ## Probability helpers -/

omit [Field F] [AddCommGroup G] [Module F G] in
/-- An additive slack between two continuations survives a common draw. -/
theorem prEvent_bind_le_add (mx : ProbComp α) (f g : α → ProbComp β) (p q : β → Prop) (ε : ℝ≥0∞)
    (h : ∀ x ∈ support mx, Pr{let y ← f x}[p y] ≤ Pr{let y ← g x}[q y] + ε) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + ε := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← f x}[p y]
      ≤ ∑' x, (Pr{let z ← mx}[z = x] * Pr{let y ← g x}[q y] + Pr{let z ← mx}[z = x] * ε) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support mx
        · rw [← mul_add]; exact mul_le_mul_right (h x hx) _
        · have : Pr{let z ← mx}[z = x] = 0 := prEvent_eq_zero_of_not_mem_support mx hx
          simp [this]
    _ = (∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← g x}[q y]) +
          (∑' x, Pr{let z ← mx}[z = x]) * ε := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left zero_le (tsum_prEvent_le_one mx))

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A draw whose value is not used can be dropped before any computation `c` (the general form
of `bind_const_evalDistEq`). -/
theorem bind_const_evalDistEq' {γ : Type} (X : ProbComp β) (c : ProbComp γ) :
    (X >>= fun _ => c) =ᵈ c := by
  have e1 : (X >>= fun _ => c) = (X >>= fun _ => c >>= fun y => pure y) := by simp
  rw [e1]
  refine (EvalDistEq.bind_bind_swap X c (fun _ y => pure y)).trans ?_
  refine (EvalDistEq.bind_right c fun y => bind_const_evalDistEq X y).trans ?_
  rw [bind_pure]

/-- **Uniform functions are stable under resampling one coordinate.** -/
theorem unif_update_evalDistEq {X ι : Type} [SampleableType X] [Finite ι] [DecidableEq ι]
    [SampleableType (ι → X)] (h : ι) (k : (ι → X) → ProbComp β) :
    (($ᵗ (ι → X) : ProbComp _) >>= k) =ᵈ
      (($ᵗ (ι → X) : ProbComp _) >>= fun a => ($ᵗ X : ProbComp X) >>= fun x =>
        k (Function.update a h x)) := by
  have := Fintype.ofFinite ι
  have hinv : Function.Involutive (fun p : (ι → X) × X => (Function.update p.1 h p.2, p.1 h)) := by
    intro p; simp
  have e := (SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective).bind_left
    (fun p => k p.1)
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e
  simp only [bind_assoc, pure_bind] at e
  refine EvalDistEq.trans ?_ e.symm
  exact (EvalDistEq.bind_right _ fun a => (bind_const_evalDistEq' _ _)).symm

/-! ## Programming the honest proof points -/

section program

variable [DecidableEq G] [DecidableEq M] (e : Fin d ↪ Fin n)

/-- A cache programming the points `pts i` of the honest participants with `c i`. -/
def cacheP (pts : Fin n → KD n G) (c : Fin n → F) : (KD n G →ₒ F).QueryCache :=
  QueryCache.ofFn fun y => if y.1 ∉ corrSet e ∧ y = pts y.1 then some (c y.1) else none

/-- `c` with the corrupted entries set to `0`. -/
def mask (c : Fin n → F) : Fin n → F := fun i => if i ∈ corrSet e then 0 else c i

omit [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- An oracle programmed by `cacheP e pts c` answers `c i` at the point `pts i` of an honest
participant `i`, when every `pts i` carries the index `i`. -/
theorem merge_cacheP_pt (pts : Fin n → KD n G) (hpts : ∀ i, (pts i).1 = i) (c : Fin n → F)
    (H : KD n G → F) (i : Fin n) (hi : i ∉ corrSet e) : merge (cacheP e pts c) H (pts i) = c i := by
  unfold merge cacheP
  simp [QueryCache.ofFn_apply, hpts i, hi]

variable [SampleableType F] [Fintype F] [Fintype G]

omit [DecidableEq M] [Fintype F] [AddCommGroup G] [Module F G] in
/-- **Programming the honest proof points.** Reading the honest challenges from a uniform oracle
is drawing them uniformly and programming them into the oracle. -/
theorem program_evalDistEq (pts : Fin n → KD n G) (hpts : ∀ i, (pts i).1 = i)
    (V : (KD n G → F) → (Fin n → F) → ProbComp β) :
    (($ᵗ (KD n G → F) : ProbComp _) >>= fun H => V H (mask e fun i => H (pts i))) =ᵈ
      (($ᵗ (Fin n → F) : ProbComp _) >>= fun c => ($ᵗ (KD n G → F) : ProbComp _) >>= fun H =>
        V (merge (cacheP e pts c) H) (mask e c)) := by
  set Ψ : (KD n G → F) × (Fin n → F) → (KD n G → F) × (Fin n → F) := fun p =>
    (merge (cacheP e pts p.2) p.1, fun i => if i ∈ corrSet e then p.2 i else p.1 (pts i)) with hΨ
  have hinv : Function.Involutive Ψ := by
    rintro ⟨H, c⟩
    simp only [hΨ, Prod.mk.injEq]
    constructor
    · funext y
      by_cases hy : y.1 ∉ corrSet e ∧ y = pts y.1
      · have h1 : (cacheP e pts (fun i => if i ∈ corrSet e then c i else H (pts i))) y =
            some (H (pts y.1)) := by
          simp only [cacheP, QueryCache.ofFn_apply, ite_eq_left hy, ite_eq_right hy.1]
        rw [merge, h1, Option.getD_some, ← hy.2]
      · have h1 : ∀ c'' : Fin n → F, (cacheP e pts c'') y = none := fun c'' => by
          simp only [cacheP, QueryCache.ofFn_apply, ite_eq_right hy]
        simp only [merge, h1, Option.getD_none]
    · funext i
      by_cases hi : i ∈ corrSet e
      · simp [hi]
      · simp only [hi, ite_false]
        exact merge_cacheP_pt e pts hpts c H i hi
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective).bind_left
    (fun p => V p.1 (mask e fun i => p.1 (pts i)))
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  have hm : ∀ H c, (mask e fun i => (Ψ (H, c)).1 (pts i)) = mask e c := by
    intro H c
    funext i
    unfold mask
    by_cases hi : i ∈ corrSet e
    · simp [hi]
    · simp only [hi, ite_false, hΨ]
      exact merge_cacheP_pt e pts hpts c H i hi
  simp only [hm] at e1
  refine EvalDistEq.trans ?_ (e1.symm.trans ?_)
  · exact (EvalDistEq.bind_right _ fun H => bind_const_evalDistEq' _ _).symm
  · exact EvalDistEq.bind_bind_swap _ _ _

end program

/-! ## The PedPoP experiment as a seeded run -/

section inner

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Inhabited M] in
/-- `h`'s interpolated commitment is the dealer polynomial's commitment. -/
theorem commitB_eq (f : Fin (d + 1) → F) :
    commitB S e (corrupt e (shF S f)) (f 0 • S.g) = commit S.g f := by
  unfold commitB
  have e' : (fun j => corrupt e (shF S f) (e j)) =
      Sim.sharesOf (ptsC S e) (f 0) (Fin.tail f) := by
    funext j
    unfold Sim.sharesOf corrupt shF
    rw [Fin.cons_self_tail, ite_eq_left (by simp [corrSet])]
    rfl
  rw [e', Sim.simCommit_sharesOf, Fin.cons_self_tail]

omit [DecidableEq F] [Finite F] [SampleableType F] [Inhabited M] [DecidableEq M] in
/-- Evaluated against the proof oracle `Hk` with signing hashes `Hp`, reading the honest proof
challenges of the participants `xs` (as `hChal` does) and continuing with `g` is `g` on the
values `Hk (hpt S a k i)` (`0` for corrupted `i`). -/
theorem outH_hChal (Hp : PD n G M → F) (Hk : KD n G → F) (a : Fin n → Fin (d + 1) → F)
    (k : Fin n → F) (xs : List (Fin n)) (g : List F → OracleComp (QH n F G M) α) :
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

/-- The PedPoP experiment for fixed signing hashes, tape, polynomials and nonces: the honest proof
nonces, then the KeyGen proof oracle. -/
noncomputable def innerK [Fintype G] (A : PPForger n d π F G M) (ω : A.Tape)
    (a : Fin n → Fin (d + 1) → F) (ns : Fin n → Fin K → F × F) (Hp : PD n G M → F) :
    ProbComp Bool := do
  let k ← ($ᵗ (Fin n → F) : ProbComp _)
  let Hk ← ($ᵗ (KD n G → F) : ProbComp _)
  pure (outH (Sum.elim Hk Hp) (ppOA S e A ω a k ns))

omit [DecidableEq F] [Finite F] [SampleableType F] in
/-- The change of variables `(c, μ) ↦ (μ - a0 * c, c)` on `F × F` is a bijection. With `pair_cov`
it turns `h`'s proof nonce and challenge into the simulated proof `(c, μ)` (step 3 of the hop). -/
theorem cov_bijective (a0 : F) :
    Function.Bijective (fun p : F × F => (p.2 - a0 * p.1, p.1)) := by
  refine ⟨fun p q hpq => ?_, fun p => ⟨(p.2, p.1 + a0 * p.2), by simp⟩⟩
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨h1, h2⟩ := hpq
  rw [h2] at h1
  ext
  · exact h2
  · simpa using h1

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [Inhabited M] [Field F] in
/-- A change of variables on a uniform pair. -/
theorem pair_cov {γ : Type} (φ : F × F → F × F) (hφ : Function.Bijective φ)
    (X : F → F → ProbComp γ) :
    (($ᵗ F : ProbComp F) >>= fun a => ($ᵗ F : ProbComp F) >>= fun b => X a b) =ᵈ
      (($ᵗ F : ProbComp F) >>= fun c => ($ᵗ F : ProbComp F) >>= fun μ =>
        X (φ (c, μ)).1 (φ (c, μ)).2) := by
  have e' : ∀ Z : F × F → ProbComp γ, (($ᵗ (F × F) : ProbComp _) >>= Z) =
      (($ᵗ F : ProbComp F) >>= fun a => ($ᵗ F : ProbComp F) >>= fun b => Z (a, b)) := fun Z => by
    rw [SampleableType.uniformSample_prod_eq_bind]; simp
  rw [← e' (fun p => X p.1 p.2), ← e' (fun p => X (φ p).1 (φ p).2)]
  have := (SampleableType.map_uniformSample_evalDistEq_of_bijective hφ).bind_left
    (fun p => X p.1 p.2)
  rw [bind_map_left] at this
  exact this.symm

omit [DecidableEq F] [SampleableType F] [Inhabited M] [DecidableEq G] [DecidableEq M] in
/-- For honest `h`, the PedPoP game's honest broadcasts `hbOf` for the polynomials `aOf h f τ`, the
proof nonces `τ.kT` with `τ.μ - f 0 * τ.c` for `h`, and the challenges `τ.cT` with `τ.c` for `h`,
are the reduction's broadcasts `hbT`. -/
theorem hbOf_eq {A : PPForger n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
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
/-- The cache programming the honest proof points of those polynomials and proof nonces with those
challenges is the reduction's programmed cache `c0T`. -/
theorem cacheP_eq {A : PPForger n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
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

omit [Inhabited M] [DecidableEq F] in
/-- **The PedPoP experiment is the seeded run** over the reduction's randomness: the honest proofs
are programmed, `h`'s is simulated, and the KeyGen proof oracle is answered from a uniform seed. -/
theorem innerK_eq [Fintype G] {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N : ℕ) (hQ : q₁ + d + q₂ + qM ≤ Q)
    (ω : A.Tape) (f : Fin (d + 1) → F) (aT : Fin n → Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F) (Hp : PD n G M → F) :
    innerK S e A ω (Function.update aT h f) ns Hp =ᵈ
      (fun τ => ppSeed S e h A f ns τ Hp) <$> seedRest A Q N ω aT := by
  classical
  have := Fintype.ofFinite F
  set a := Function.update aT h f with ha
  have e1 : ∀ k Hk, outH (Sum.elim Hk Hp) (ppOA S e A ω a k ns) =
      outH Hk
          (subP Hp (ppBody S e A ω a ns (hbOf S e a k (mask e fun i => Hk (hpt S a k i))))) := by
    intro k Hk
    rw [outH_subP]; unfold ppOA hChal
    rw [outH_hChal]
    congr 4
    funext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]
    simp [mask]
  unfold innerK
  simp only [e1]
  -- the honest challenges are programmed
  refine (EvalDistEq.bind_right _ fun k => program_evalDistEq e (hpt S a k) (fun _ => rfl)
    (fun H c => (pure (outH H (subP Hp (ppBody S e A ω a ns (hbOf S e a k c)))) :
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
  set oa := subP Hp (ppBody S e A ω a ns (hbT S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)))
  have hse := seed_eager oa _ (ppBody_bound hA ω a ns _ Hp) Q hQ
    (c0T S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A)) []
  rw [map_eq_bind_pure_comp] at hse
  refine hse.symm.trans ?_
  refine EvalDistEq.bind_right _ fun u => ?_
  have hpp : ∀ vs, ppSeed S e h A f ns (⟨ω, c, μ, aT, kT, cT, u, vs⟩ : BTape A) Hp =
      (runSeed oa (c0T S e h f (⟨ω, c, μ, aT, kT, cT, [], []⟩ : BTape A), u, [])).1 := fun _ => rfl
  simp only [hpp]
  exact (bind_const_evalDistEq _ _).symm

/-! ## The inner hop -/

/-- The reduction's win, for fixed signing hashes. -/
def BWin (A : PPForger n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F)
    (Hp : PD n G M → F) (τ : BTape A) : Prop :=
  Win S (outH Hp (oaGame S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns))
    (outH Hp (oaGame S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns)).c

noncomputable instance (A : PPForger n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F) (Hp : PD n G M → F) (τ : BTape A) :
    Decidable (BWin S e h A Q N f ns Hp τ) :=
  inferInstanceAs (Decidable (Win _ _ _))

omit [DecidableEq G] [DecidableEq M] [Finite F] [Inhabited M] [Field F] [AddCommGroup G]
  [Module F G] [DecidableEq F] in
/-- Every tape drawn by `seedRest A Q N ω aT` has a main seed of length `Q` and rerun seeds of
length `Q`. -/
theorem mem_support_seedRest {A : PPForger n d π F G M} {Q N : ℕ} {ω : A.Tape}
    {aT : Fin n → Fin (d + 1) → F} {τ : BTape A} (hτ : τ ∈ support (seedRest A Q N ω aT)) :
    τ.u.length = Q ∧ ∀ v ∈ τ.vs, v.length = Q := by
  classical
  unfold seedRest at hτ
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hτ
  obtain ⟨kT, -, cT, -, c, -, μ, -, u, hu, vs, hvs, rfl⟩ := hτ
  exact ⟨length_of_mem_support_unifList hu,
    fun v hv => length_of_mem_support_unifList (mem_support_of_mem_reps hvs v hv)⟩

/-- **The inner hop**: for fixed signing hashes, forger tape, polynomials and nonces. -/
theorem inner_le [Fintype F] [Fintype G] {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N : ℕ) (hQ : q₁ + d + q₂ + qM ≤ Q)
    (ω : A.Tape) (f : Fin (d + 1) → F) (aT : Fin n → Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F) (Hp : PD n G M → F) :
    Pr{let b ← innerK S e A ω (Function.update aT h f) ns Hp}[b = true] ≤
      Pr{let τ ← seedRest A Q N ω aT}[BWin S e h A Q N f ns Hp τ] +
        d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  rw [(innerK_eq S e h hA hh Q N hQ ω f aT ns Hp).prEvent_eq, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ (fun τ => BWin S e h A Q N f ns Hp τ ∨
    ExtFail S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N τ.u τ.vs) fun τ hτ hpp => ?_) ?_
  · obtain ⟨hu, hvs⟩ := mem_support_seedRest hτ
    by_cases hext : ExtOK S e h A Q N f τ Hp
    · exact Or.inl (bWin_of_pp S e h hh A Q N f ns Hp τ hext hpp)
    · exact Or.inr (extFail_of_pp S e h hA Q N (by omega) f ns τ Hp hu hvs hpp hext)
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

/-! ## Reordering the two games, and the hop -/

omit [DecidableEq F] [DecidableEq M] [Finite F] [Inhabited M] [Field F] [AddCommGroup G]
  [Module F G] [DecidableEq G] in
/-- A uniform function on the joint domain is a pair of independent uniform functions. -/
theorem unif_QD_split [Fintype G] [Fintype M] {γ : Type} (k : (QD n G M → F) → ProbComp γ) :
    (($ᵗ (QD n G M → F) : ProbComp _) >>= k) =ᵈ
      (($ᵗ (KD n G → F) : ProbComp _) >>= fun Hk => ($ᵗ (PD n G M → F) : ProbComp _) >>=
        fun Hp => k (Sum.elim Hk Hp)) := by
  have hb : Function.Bijective (fun p : (KD n G → F) × (PD n G M → F) => Sum.elim p.1 p.2) :=
    (Equiv.sumArrowEquivProdArrow (KD n G) (PD n G M) F).symm.bijective
  have := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind] at this
  simp only [bind_assoc, pure_bind] at this
  exact this.symm

omit [DecidableEq F] [Finite F] [Inhabited M] in
/-- **The PedPoP game, reordered**: tape, nonces, signing hashes, `h`'s polynomial, the other
polynomials, then the inner experiment. -/
theorem ppGame_evalDistEq [Fintype G] [Fintype M] (A : PPForger n d π F G M) :
    ppGame (K := K) S e A =ᵈ (do
      let ω ← A.gen
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let Hp ← ($ᵗ (PD n G M → F) : ProbComp _)
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      innerK S e A ω (Function.update aT h f) ns Hp) := by
  unfold ppGame innerK
  refine EvalDistEq.bind_right _ fun ω => ?_
  have e1 : ∀ a k ns, (simulateQ (QH n F G M).randomOracle (ppOA (K := K) S e A ω a k ns)).run' ∅
      =ᵈ (($ᵗ (KD n G → F) : ProbComp _) >>= fun Hk => ($ᵗ (PD n G M → F) : ProbComp _) >>=
        fun Hp => pure (outH (Sum.elim Hk Hp) (ppOA S e A ω a k ns))) := fun a k ns => by
    refine (lazy_eq_eager _).trans ?_
    rw [map_eq_bind_pure_comp]
    exact unif_QD_split (fun H => pure (outH H (ppOA S e A ω a k ns)))
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun ns => e1 a k ns).trans ?_
  -- move the nonces first
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_bind_swap ($ᵗ (Fin n → F) : ProbComp _)
    ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun ns => ?_
  -- move the signing hashes first
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_bind_swap ($ᵗ (KD n G → F) : ProbComp _) ($ᵗ (PD n G M → F) : ProbComp _)
      _).trans ?_
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_bind_swap ($ᵗ (Fin n → F) : ProbComp _)
    ($ᵗ (PD n G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (PD n G M → F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun Hp => ?_
  -- `h`'s polynomial
  refine (unif_update_evalDistEq h _).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- **The reduction's game, reordered.** -/
theorem realGameB_evalDistEq [Fintype G] [Fintype M] (A : PPForger n d π F G M) (Q N : ℕ) :
    realGame (K := K) S e (toB S e h A Q N) =ᵈ (do
      let ω ← A.gen
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let Hp ← ($ᵗ (PD n G M → F) : ProbComp _)
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _)
      (fun τ => decide (BWin S e h A Q N f ns Hp τ)) <$> seedRest A Q N ω aT) := by
  have e1 : ∀ (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F) (τ : BTape A),
      ((simulateQ (PH n F G M).randomOracle
      (oaGame S e (toB S e h A Q N) τ (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).run' ∅ >>=
        fun r => (pure (decide (Win S r r.c)) : ProbComp Bool)) =ᵈ
      (($ᵗ (PD n G M → F) : ProbComp _) >>= fun Hp =>
        pure (decide (BWin S e h A Q N f ns Hp τ))) := fun f ns τ => by
    have := (lazy_eq_eager (oaGame S e (toB S e h A Q N) τ (fun i => evalCoeffs f (S.pt i))
      (f 0 • S.g) ns)).bind_left (fun r => (pure (decide (Win S r r.c)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  have step : realGame (K := K) S e (toB S e h A Q N) =ᵈ
      (($ᵗ (Fin (d + 1) → F) : ProbComp _) >>= fun f => ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        >>= fun ns => A.gen >>= fun ω => ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= fun τ => ($ᵗ (PD n G M → F) : ProbComp _) >>= fun Hp =>
            (pure (decide (BWin S e h A Q N f ns Hp τ)) : ProbComp Bool)) := by
    unfold realGame
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns => ?_
    have hg : ∀ k : (toB S e h A Q N).Tape → ProbComp Bool, ((toB S e h A Q N).gen >>= k) =
        A.gen >>= fun ω => ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= k := fun k => by
      change bGen A Q N >>= (fun τ : BTape A => k τ) =
        A.gen >>= fun ω => ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= fun aT =>
          seedRest A Q N ω aT >>= fun τ : BTape A => k τ
      simp only [bGen, seedExp, bind_assoc]
    rw [hg]
    exact EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun aT =>
      EvalDistEq.bind_right _ fun τ => e1 f ns τ
  refine step.trans ?_
  -- the forger's tape first
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_bind_swap
    ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) A.gen _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _) A.gen _).trans ?_
  refine EvalDistEq.bind_right _ fun ω => ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun ns => ?_
  -- the signing hashes before the polynomials
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_bind_swap (seedRest A Q N ω aT) ($ᵗ (PD n G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_bind_swap
    ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) ($ᵗ (PD n G M → F) : ProbComp _) _).trans ?_
  refine (EvalDistEq.bind_bind_swap ($ᵗ (Fin (d + 1) → F) : ProbComp _)
    ($ᵗ (PD n G M → F) : ProbComp _) _).trans ?_
  refine EvalDistEq.bind_right _ fun Hp => EvalDistEq.bind_right _ fun f =>
    EvalDistEq.bind_right _ fun aT => ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

/-- **The hop to the trusted-dealer game.** -/
theorem ppGame_le [Fintype F] [Finite G] [Finite M] {A : PPForger n d π F G M}
    {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS) (hh : h ∉ corrSet e) (Q N : ℕ)
    (hQ : q₁ + d + q₂ + qM ≤ Q) :
    Pr{let b ← ppGame (K := K) S e A}[b = true] ≤
      Pr{let b ← realGame (K := K) S e (toB S e h A Q N)}[b = true] +
        d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [(ppGame_evalDistEq S e h A).prEvent_eq, (realGameB_evalDistEq S e h A Q N).prEvent_eq]
  refine prEvent_bind_le_add _ _ _ _ _ _ fun ω _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun ns _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun Hp _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun f _ => ?_
  refine prEvent_bind_le_add _ _ _ _ _ _ fun aT _ => ?_
  rw [prEvent_map]
  simpa using inner_le S e h hA hh Q N hQ ω f aT ns Hp

end inner

end Frost.Plain.PedPoP
