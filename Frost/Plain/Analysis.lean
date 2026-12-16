import Frost.Plain.Reduction

/-!
  # Plain FROST: correctness of the reduction on a successful local fork

  For challenges `xs • g` and corrupted shares `σ`, the reduction's game is the real game with
  the dealer's polynomial through `(0, xs 0)` and `(pt (e j), σ j)` and nonce pairs `nsOf xs`
  (`runP_eq`). If the local fork succeeds and no two distinct points from the two runs collide,
  the reduction outputs every logarithm with at most `2nK` distinct queries (`outB_good`).
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## Interpolation through `0` and the corrupted points -/

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem nodeV_injOn : Set.InjOn (nodeV S e) (Finset.univ : Finset (Option (Fin d))) := by
  intro a _ b _ hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact absurd hab.symm (S.pt_ne_zero _)
  · exact absurd hab (S.pt_ne_zero _)
  · simp only [nodeV, Option.elim_some] at hab
    exact congrArg some (e.injective (S.pt_injective hab))

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The share of `i` is the Lagrange combination of the secret `y` and the corrupted shares `σ`,
with the coefficients `kap` at `pt i`; in particular it is affine in `y`. -/
theorem shareF_eq_sum (y : F) (σ : Fin d → F) (i : Fin n) :
    shareF S e y σ i = kap S e (S.pt i) none * y + ∑ j, kap S e (S.pt i) (some j) * σ j := by
  unfold shareF kap
  rw [Lagrange.interpolate_apply, eval_finsetSum, Fintype.sum_option]
  simp [valR, mul_comm]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- `shareG` is correct: for `X = y • g` it is the image `shareF S e y σ i • g` of the share, so the
reduction computes every verification share from `X` without knowing `y`. -/
theorem shareG_eq (y : F) (σ : Fin d → F) (i : Fin n) :
    shareG S e (y • S.g) σ i = shareF S e y σ i • S.g := by
  rw [shareF_eq_sum]; unfold shareG; rw [smul_smul, ← add_smul]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- At a corrupted participant `e j` the interpolated share is the given `σ j`. -/
theorem shareF_node (y : F) (σ : Fin d → F) (j : Fin d) : shareF S e y σ (e j) = σ j := by
  unfold shareF
  have := Lagrange.eval_interpolate_at_node (r := valR y σ) (nodeV_injOn S e)
    (Finset.mem_univ (some j))
  simpa [nodeV, valR] using this

/-- The coefficients of the polynomial through `(0, y)` and `(pt (e j), σ j)`. -/
noncomputable def polyOf (y : F) (σ : Fin d → F) : Fin (d + 1) → F := fun k =>
  (Lagrange.interpolate Finset.univ (nodeV S e) (valR y σ)).coeff k

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem toPoly_polyOf (y : F) (σ : Fin d → F) :
    toPoly (polyOf S e y σ) = Lagrange.interpolate Finset.univ (nodeV S e) (valR y σ) := by
  ext k
  rw [coeff_toPoly]
  split_ifs with hk
  · rfl
  · have hdeg := Lagrange.degree_interpolate_lt (r := valR y σ) (nodeV_injOn S e)
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hdeg
    rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast not_lt.1 hk))]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- `shareF` is the dealer's share for the polynomial with coefficients `polyOf S e y σ`: its
evaluation at `pt i`. -/
theorem shareF_eq_eval (y : F) (σ : Fin d → F) (i : Fin n) :
    shareF S e y σ i = evalCoeffs (polyOf S e y σ) (S.pt i) := by
  rw [← eval_toPoly, toPoly_polyOf]; rfl

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The constant coefficient of `polyOf S e y σ` is the secret `y`. -/
theorem polyOf_zero (y : F) (σ : Fin d → F) : polyOf S e y σ 0 = y := by
  rw [← evalCoeffs_zero (polyOf S e y σ), ← eval_toPoly, toPoly_polyOf]
  have := Lagrange.eval_interpolate_at_node (r := valR y σ) (nodeV_injOn S e)
    (Finset.mem_univ none)
  simpa [nodeV, valR] using this

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The dealer's polynomial is determined by its secret and the corrupted shares. -/
theorem polyB_bijective :
    Function.Bijective (fun p : F × (Fin d → F) => polyOf S e p.1 p.2) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun f => (f 0, fun j => evalCoeffs f (S.pt (e j))), fun p => ?_, fun f => ?_⟩
  · ext
    · exact polyOf_zero S e _ _
    · simp only
      rw [← shareF_eq_eval, shareF_node]
  · apply toPoly_injective
    rw [toPoly_polyOf]
    refine (Lagrange.eq_interpolate_of_eval_eq _ (nodeV_injOn S e) ?_ fun o _ => ?_).symm
    · rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      exact degree_toPoly_lt f
    · rcases o with _ | j
      · simp [nodeV, valR, eval_toPoly, evalCoeffs_zero]
      · simp [nodeV, valR, eval_toPoly]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The corrupted shares of the interpolated polynomial, as the game hands them to the forger
(`corrupt`), are the reduction's `csB e σ`. -/
theorem corrupt_shareF (y : F) (σ : Fin d → F) : corrupt e (shareF S e y σ) = csB e σ := by
  funext l
  unfold corrupt csB corrSet
  cases hf : (List.finRange d).find? (fun j => decide (e j = l)) with
  | some j =>
    have hj : e j = l := by simpa using List.find?_some hf
    subst hj
    simp [shareF_node]
  | none =>
    have hn : ∀ j, e j ≠ l := by
      intro j hj
      have := List.find?_eq_none.1 hf j (List.mem_finRange j)
      simp [hj] at this
    simp [hn]

/-! ## Challenges and responses -/

/-- The nonce pairs encoded by challenge logarithms. -/
def nsOf (xs : Fin (2 * (n * K) + 1) → F) : Fin n → Fin K → F × F := fun i j =>
  (xs ⟨2 * (i.val * K + j.val) + 1, by have := pidx_lt i j.isLt; omega⟩,
    xs ⟨2 * (i.val * K + j.val) + 2, by have := pidx_lt i j.isLt; omega⟩)

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- For challenges `xs • g`, the reduction's commitment pairs `chalPair` are the game's pairs
`cpair` for the nonces `nsOf xs`. -/
theorem chalPair_eq (xs : Fin (2 * (n * K) + 1) → F) :
    chalPair (fun i => xs i • S.g) = cpair S (nsOf xs) := by
  funext i j
  unfold chalPair cpair nonce nsOf
  split_ifs with hj
  · rfl
  · simp

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- For `j < K`, the commitment pair of `(i, j)` consists of the challenges at positions
`2(iK + j) + 1` and `2(iK + j) + 2`. -/
theorem chalPair_lt (xs : Fin (2 * (n * K) + 1) → F) (i : Fin n) {j : ℕ} (hj : j < K) :
    chalPair (fun i => xs i • S.g) i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ • S.g,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ • S.g) := by
  unfold chalPair; rw [dite_eq_left hj]

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem ptB_eq (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ c : F) :
    ptB S e (fun i => xs i • S.g) σ i j B ρ c =
      respR S (nsOf xs) (shareF S e (xs 0) σ) i j B ρ c 0 • S.g := by
  unfold ptB respR
  rw [chalPair_eq, show (fun i => xs i • S.g) 0 = xs 0 • S.g from rfl, shareG_eq]
  unfold cpair
  simp only [add_zero, add_smul, smul_smul]
  congr 2
  all_goals ring_nf

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem respD_eq (hinj : Function.Injective (· • S.g : F → G)) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) :
    respD S e (fun i => xs i • S.g) σ = respR S (nsOf xs) (shareF S e (xs 0) σ) := by
  classical
  funext i j B ρ c δ
  unfold respD
  rw [ptB_eq, dlogOf_smul hinj]
  unfold respR; ring

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- Two forgeries for the same commitment with distinct challenges give `log Y`. -/
theorem dlog_of_two (hinj : Function.Injective (· • S.g : F → G)) {R : G} {z₁ z₂ v₁ v₂ y : F}
    (h₁ : z₁ • S.g = R + v₁ • (y • S.g)) (h₂ : z₂ • S.g = R + v₂ • (y • S.g)) (hv : v₁ ≠ v₂) :
    (z₁ - z₂) / (v₁ - v₂) = y := by
  have : (z₁ - z₂) • S.g = ((v₁ - v₂) * y) • S.g := by
    rw [sub_smul, h₁, h₂, mul_smul, sub_smul]; abel
  have e' := hinj this
  have hv' : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
  rw [e']; field_simp

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem wOf_eq (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) {i : Fin n} {j : ℕ} (hj : j < K)
    (r : Rec n F G M) (hri : r.i = i) (hrj : r.j = j)
    (hz : r.z = respR S (nsOf xs) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ) :
    wOf S e (xs 0) σ r = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * r.ρ := by
  unfold wOf
  rw [hz, hri, hrj]
  unfold respR nonce nsOf
  rw [dite_eq_left hj]
  ring

omit [DecidableEq G] [DecidableEq M] in
/-- **Each pair is solved correctly** once `log X` is known. -/
theorem solveP_correct (hinj : Function.Injective (· • S.g : F → G))
    (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (i : Fin n) {j : ℕ} (hj : j < K)
    (L₁ L₂ : List (Rec n F G M))
    (h₁ : ∀ r ∈ L₁, r.z = respR S (nsOf xs) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ)
    (h₂ : ∀ r ∈ L₂, r.z = respR S (nsOf xs) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ) :
    solveP S e (fun i => xs i • S.g) (xs 0) σ (findR L₁ i j) (findR L₂ i j) i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩) := by
  have hd : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).1 =
      xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have he : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).2 =
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have hw : ∀ (L : List (Rec n F G M))
      (hL : ∀ r ∈ L, r.z = respR S (nsOf xs) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ)
      (a : Rec n F G M), findR L i j = some a →
      wOf S e (xs 0) σ a = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * a.ρ := by
    intro L hL a ha
    have hp : a.i = i ∧ a.j = j := by simpa using List.find?_some ha
    exact wOf_eq S e xs σ hj a hp.1 hp.2 (hL a (List.mem_of_find?_eq_some ha))
  cases ha : findR L₁ i j with
  | none =>
    cases hb : findR L₂ i j with
    | none => simp only [solveP, hd, he]
    | some b =>
      simp only [solveP, he, hw L₂ h₂ b hb]
      congr 1; ring
  | some a =>
    cases hb : findR L₂ i j with
    | none =>
      simp only [solveP, he, hw L₁ h₁ a ha]
      congr 1; ring
    | some b =>
      simp only [solveP]
      by_cases hρ : a.ρ ≠ b.ρ
      · rw [ite_eq_left hρ, hw L₁ h₁ a ha, hw L₂ h₂ b hb]
        have hρ' : a.ρ - b.ρ ≠ 0 := sub_ne_zero.mpr hρ
        have e' : (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
            xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * a.ρ -
            (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
              xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * b.ρ)) /
            (a.ρ - b.ρ) = xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
          rw [div_eq_iff hρ']; ring
        rw [e']; congr 1; ring
      · rw [ite_eq_right hρ, hw L₁ h₁ a ha, he]
        congr 1; ring

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The assembled answer is the challenge vector. -/
theorem assemble_eq (xs : Fin (2 * (n * K) + 1) → F) (sol : Fin n → ℕ → F × F)
    (hsol : ∀ i j (hj : j < K), sol i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩)) :
    assemble (xs 0) sol = xs := by
  funext idx
  unfold assemble
  split_ifs with h0 hp hpar
  · congr 1; exact (Fin.ext h0).symm
  · have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; have := idx.isLt; simp at this; omega
      · exact hK
    have hjK : (idx.val - 1) / 2 % K < K := Nat.mod_lt _ hKpos
    rw [hsol _ _ hjK]
    simp only
    congr 1; apply Fin.ext; simp only
    have := Nat.div_add_mod ((idx.val - 1) / 2) K
    rw [mul_comm] at this
    omega
  · have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; have := idx.isLt; simp at this; omega
      · exact hK
    have hjK : (idx.val - 1) / 2 % K < K := Nat.mod_lt _ hKpos
    rw [hsol _ _ hjK]
    simp only
    congr 1; apply Fin.ext; simp only
    have := Nat.div_add_mod ((idx.val - 1) / 2) K
    rw [mul_comm] at this
    omega
  · exfalso; apply hp
    have := idx.isLt
    rw [Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; simp at this; omega
      · exact hK)]
    omega

omit [DecidableEq G] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq M] in
/-- If no two records of `L` have the same pair `(i, j)`, then `findR` at the pair of a record
`r ∈ L` returns `r`. -/
theorem find_of_mem {L : List (Rec n F G M)} (hnd : (L.map fun r => (r.i, r.j)).Nodup)
    {r : Rec n F G M} (hr : r ∈ L) : findR L r.i r.j = some r := by
  unfold findR
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : Rec n F G M => decide (x.i = r.i ∧ x.j = r.j)) |>.mpr
      ⟨r, hr, by simp⟩)
  have h1 := List.mem_of_find?_eq_some hr'
  have h2 : (r'.i, r'.j) = (r.i, r.j) := by
    have := List.find?_some hr'
    simp only [decide_eq_true_eq] at this
    rw [this.1, this.2]
  rw [hr', List.inj_on_of_nodup_map hnd h1 hr h2]

/-- The point of an optional record. -/
noncomputable def optPt (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F)
    (o : Option (Rec n F G M)) : Finset G :=
  o.elim ∅ fun a => {ptB S e chal σ a.i a.j a.B a.ρ a.c}

omit [DecidableEq M] in
/-- **At most `2nK` distinct points are queried**, when records of the same pair with the same
binding factor also share their query point. -/
theorem card_le (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (st₁ st₂ : PSt n F G M)
    (hnd₁ : (st₁.recs.map fun r => (r.i, r.j)).Nodup)
    (hnd₂ : (st₂.recs.map fun r => (r.i, r.j)).Nodup)
    (hK₁ : ∀ r ∈ st₁.recs, r.j < K) (hK₂ : ∀ r ∈ st₂.recs, r.j < K)
    (hsame : ∀ a ∈ st₁.recs, ∀ b ∈ st₂.recs, a.i = b.i → a.j = b.j → a.ρ = b.ρ →
      ptB S e chal σ a.i a.j a.B a.ρ a.c = ptB S e chal σ b.i b.j b.B b.ρ b.c) :
    (∅ ∪ ptsOf S e chal σ st₁ ∪ ptsOf S e chal σ st₂ ∪ (allPairs K).biUnion fun p =>
      compP chal (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2).card ≤
        2 * (n * K) := by
  classical
  set A : Fin n × ℕ → Finset G := fun p => optPt S e chal σ (findR st₁.recs p.1 p.2) ∪
    optPt S e chal σ (findR st₂.recs p.1 p.2) ∪
    compP chal (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2 with hA
  have hsub : ∅ ∪ ptsOf S e chal σ st₁ ∪ ptsOf S e chal σ st₂ ∪ (allPairs K).biUnion
      (fun p => compP chal (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2) ⊆
      (allPairs K).biUnion A := by
    intro P hP
    simp only [Finset.empty_union, Finset.mem_union, Finset.mem_biUnion] at hP
    simp only [Finset.mem_biUnion]
    rcases hP with (hP | hP) | ⟨p, hp, hP⟩
    · unfold ptsOf at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine ⟨(r.i, r.j), by simp [allPairs, hK₁ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPt, find_of_mem hnd₁ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inl trivial)
    · unfold ptsOf at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine ⟨(r.i, r.j), by simp [allPairs, hK₂ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPt, find_of_mem hnd₂ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inr trivial)
    · exact ⟨p, hp, by simp only [hA, Finset.mem_union]; exact Or.inr hP⟩
  have hA2 : ∀ p, (A p).card ≤ 2 := by
    intro p
    simp only [hA]
    cases ha : findR st₁.recs p.1 p.2 with
    | none =>
      cases hb : findR st₂.recs p.1 p.2 with
      | none =>
        simp only [optPt, compP, Option.elim_none, Finset.empty_union]
        exact Finset.card_le_two
      | some b =>
        simp only [optPt, compP, Option.elim_none, Option.elim_some, Finset.empty_union]
        exact (Finset.card_union_le _ _).trans (by simp)
    | some a =>
      cases hb : findR st₂.recs p.1 p.2 with
      | none =>
        simp only [optPt, compP, Option.elim_none, Option.elim_some, Finset.union_empty]
        exact (Finset.card_union_le _ _).trans (by simp)
      | some b =>
        simp only [optPt, compP, Option.elim_some]
        by_cases hρ : a.ρ ≠ b.ρ
        · rw [ite_eq_left hρ, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by simp)
        · rw [ite_eq_right hρ]
          push Not at hρ
          have hpa : a.i = p.1 ∧ a.j = p.2 := by
            unfold findR at ha; simpa using List.find?_some ha
          have hpb : b.i = p.1 ∧ b.j = p.2 := by
            unfold findR at hb; simpa using List.find?_some hb
          have hc := hsame a (List.mem_of_find?_eq_some ha) b (List.mem_of_find?_eq_some hb)
            (hpa.1.trans hpb.1.symm) (hpa.2.trans hpb.2.symm) hρ
          rw [← hc, Finset.union_self]
          exact (Finset.card_union_le _ _).trans (by simp)
  calc _ ≤ ((allPairs K).biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ allPairs K, (A p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ allPairs (n := n) K, 2 := Finset.sum_le_sum fun p _ => hA2 p
    _ = 2 * (n * K) := by simp [allPairs, Finset.card_product, mul_comm]

variable [SampleableType F] [Fintype G] [Fintype M]

omit [DecidableEq M] [SampleableType F] [Fintype G] [Fintype M] [DecidableEq F] in
/-- **The reduction's game is the real game** with the dealer's polynomial through `(0, xs 0)`
and `(pt (e j), σ j)` and nonces `nsOf xs`. -/
theorem runP_eq (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) :
    runP S e A ω H (fun i => xs i • S.g) σ =
      gameP e (K := K) S.g A ω H (cpair S (nsOf xs)) (respR S (nsOf xs) (shareF S e (xs 0) σ))
        (corrupt e (shareF S e (xs 0) σ)) (xs 0 • S.g) (fun i => shareF S e (xs 0) σ i • S.g) := by
  classical
  unfold runP
  rw [chalPair_eq, respD_eq S e hinj, corrupt_shareF]
  congr 1
  funext i
  exact shareG_eq S e _ _ _

/-- The game for the reduction's secrets. -/
noncomputable def oaR (A : PForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) : OracleComp (PH n F G M) (PRes n F G M) :=
  oaGame S e A ω (shareF S e (xs 0) σ) (xs 0 • S.g) (nsOf xs)

omit [DecidableEq F] [Fintype G] [Fintype M] [SampleableType F] in
theorem outH_oaR [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) :
    outH H (oaR S e A ω xs σ) = resP S.g H (xs 0 • S.g)
      (runP S e A ω H (fun i => xs i • S.g) σ) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  unfold oaR; rw [oaGame_out, runP_eq S e hinj]

/-- Distinct points of the two runs (the second one's other than the target) with equal
answers. -/
def Cross {α : Type} (tgt : α → PD n G M) (oa : OracleComp (PH n F G M) α) (H : PD n G M → F)
    (c' : F) : Prop :=
  ∃ a ∈ logH H oa, ∃ b ∈ logH (Function.update H (tgt (outH H oa)) c') oa,
    b ≠ tgt (outH H oa) ∧ a ≠ b ∧ H a = H b

omit [Fintype G] [Fintype M] [SampleableType F] in
/-- **On a successful local fork without cross collisions, the reduction wins.** -/
theorem outB_good [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (A : PForger n π F G M)
    (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (H : PD n G M → F) (c' : F)
    (hF : ForkOK (oaR S e A ω xs σ) tgtP (Win S) H c')
    (hC : ¬ Cross tgtP (oaR S e A ω xs σ) H c') :
    (outB S e A ω (fun i => xs i • S.g) σ H c').1 = xs ∧
      (outB S e A ω (fun i => xs i • S.g) σ H c').2.card ≤ 2 * (n * K) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  set sh := shareF S e (xs 0) σ with hsh
  set Y : G := xs 0 • S.g with hYdef
  set z₁ := runP S e A ω H (fun i => xs i • S.g) σ with hz₁
  set x : PD n G M := .inr (z₁.1.2.1, Y + z₁.2.off.1 • S.g, z₁.1.1) with hx
  have hout1 : outH H (oaR S e A ω xs σ) = resP S.g H Y z₁ := outH_oaR S e hinj A ω H xs σ
  have htgt : tgtP (outH H (oaR S e A ω xs σ)) = x := by rw [hout1]; rfl
  set z₂ := runP S e A ω (Function.update H x c') (fun i => xs i • S.g) σ with hz₂
  have hout2 : outH (Function.update H x c') (oaR S e A ω xs σ) =
      resP S.g (Function.update H x c') Y z₂ := outH_oaR S e hinj A ω _ xs σ
  obtain ⟨hW1, hT, hW2, hne⟩ := hF
  rw [htgt, hout1] at hW1
  rw [htgt, hout2] at hT hW2
  rw [htgt] at hne
  have hT' : ((z₂.1.2.1, Y + z₂.2.off.1 • S.g, z₂.1.1) : G × G × M) =
      (z₁.1.2.1, Y + z₁.2.off.1 • S.g, z₁.1.1) := Sum.inr.inj hT
  simp only [Prod.mk.injEq] at hT'
  obtain ⟨hR, hYe, hm⟩ := hT'
  -- the secret
  have hy : (z₁.1.2.2 - z₂.1.2.2) / (H x - c') = xs 0 + z₁.2.off.1 := by
    have hY1 : Y + z₁.2.off.1 • S.g = (xs 0 + z₁.2.off.1) • S.g := by rw [add_smul]
    have e1 : z₁.1.2.2 • S.g = z₁.1.2.1 + H x • ((xs 0 + z₁.2.off.1) • S.g) := by
      rw [← hY1]; exact hW1.2
    have e2 : z₂.1.2.2 • S.g = z₁.1.2.1 + c' • ((xs 0 + z₁.2.off.1) • S.g) := by
      rw [← hY1, ← hYe, ← hR]; exact hW2.2
    exact dlog_of_two S hinj e1 e2 hne
  have hy' : (z₁.1.2.2 - z₂.1.2.2) / (H x - c') - z₁.2.off.1 = xs 0 := by
    rw [hy, add_sub_cancel_right]
  -- the records
  have hg₁ : z₁ = gameP e (K := K) S.g A ω H (cpair S (nsOf xs)) (respR S (nsOf xs) sh)
      (corrupt e sh) Y (fun i => sh i • S.g) := runP_eq S e hinj A ω H xs σ
  have hg₂ : z₂ = gameP e (K := K) S.g A ω (Function.update H x c') (cpair S (nsOf xs))
      (respR S (nsOf xs) sh) (corrupt e sh) Y (fun i => sh i • S.g) :=
    runP_eq S e hinj A ω _ xs σ
  have hI₁ := gameP_recInv e (K := K) S.g A ω H (cpair S (nsOf xs)) (respR S (nsOf xs) sh)
    (corrupt e sh) Y (fun i => sh i • S.g)
  have hI₂ := gameP_recInv e (K := K) S.g A ω (Function.update H x c') (cpair S (nsOf xs))
    (respR S (nsOf xs) sh) (corrupt e sh) Y (fun i => sh i • S.g)
  rw [← hg₁] at hI₁
  rw [← hg₂] at hI₂
  obtain ⟨hpub₁, hused₁, hnd₁, -, hr₁⟩ := hI₁
  obtain ⟨hpub₂, hused₂, hnd₂, -, hr₂⟩ := hI₂
  -- outputs
  unfold outB
  simp only
  rw [← hz₁, ← hx, ← hz₂, hy']
  refine ⟨assemble_eq xs _ fun i j hj => solveP_correct S e hinj xs σ i hj _ _
    (fun r hr => (hr₁ r hr).2.2.2.2.2.2.2) (fun r hr => (hr₂ r hr).2.2.2.2.2.2.2), ?_⟩
  refine card_le S e _ σ z₁.2 z₂.2 hnd₁ hnd₂
    (fun r hr => lt_of_lt_of_le (hused₁ _ (hr₁ r hr).1) (hpub₁ _))
    (fun r hr => lt_of_lt_of_le (hused₂ _ (hr₂ r hr).1) (hpub₂ _)) ?_
  -- equal binding factors of the same pair give equal query points
  intro a ha b hb hi hj hρ
  obtain ⟨-, -, -, ha4, ha5, ha6, -, -⟩ := hr₁ a ha
  obtain ⟨-, -, -, hb4, hb5, hb6, -, -⟩ := hr₂ b hb
  have hupd : ∀ q : Fin n × M × CL n G,
      Function.update H x c' (.inl q) = H (.inl q) := fun q =>
    Function.update_of_ne (by simp [hx]) _ _
  rw [hupd] at hb4
  have hpt : ((.inl (a.i, a.m, a.B) : PD n G M)) = .inl (b.i, b.m, b.B) := by
    by_contra hneq
    refine hC ⟨_, ?_, _, ?_, ?_, hneq, ?_⟩
    · have := oaGame_logged S e A ω sh Y (nsOf xs) H
      unfold oaR
      refine this a ?_
      have := hout1
      unfold oaR at this
      rw [this]; exact ha
    · rw [htgt]
      have := oaGame_logged S e A ω sh Y (nsOf xs) (Function.update H x c')
      unfold oaR
      refine this b ?_
      have := hout2
      unfold oaR at this
      rw [this]; exact hb
    · rw [htgt]; simp [hx]
    · rw [← ha4, ← hb4, hρ]
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hpt
  obtain ⟨-, hmab, hBab⟩ := hpt
  have hrho : rhoOf (Function.update H x c') b.m b.B = rhoOf H a.m a.B := by
    unfold rhoOf; rw [← hmab, ← hBab]
    exact List.map_congr_left fun l _ => by split_ifs <;> simp
  have hRab : b.R = a.R := by rw [hb5, ha5, hrho, ← hBab]
  have hc : a.c = b.c := by
    rw [hb6, ha6, hRab, ← hmab, hYe]
    refine (Function.update_of_ne ?_ _ _).symm
    intro hq
    simp only [hx, Sum.inr.injEq, Prod.mk.injEq] at hq
    exact hW1.1 a ha ⟨hq.2.2, hq.1⟩
  rw [hc, ← hi, ← hj, ← hBab, hρ]

end Frost.Plain
