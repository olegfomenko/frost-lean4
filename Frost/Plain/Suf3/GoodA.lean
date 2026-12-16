import Frost.Plain.Suf3.RedA

/-!
  # Plain FROST with fewer corruptions: correctness of the reduction on a successful fork

  `outBA_good`: if the local fork at the forgery's `H₂` point succeeds, no two distinct points of
  the two runs collide, and the honest records on the forged message and commitment have distinct
  signers, at most `m` of them (`WinA`), then the reduction outputs every logarithm with at most
  `2nK + m` distinct queries.

  Checked claims: `lamS_ne_zero`, `dShare_eq`, `recon_eq`, `solvePA_correct`, `assembleA_eq`,
  `card_leA`, `outBA_good`.
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

/-! ## The acceptance condition -/

section acc

variable [DecidableEq G] [DecidableEq M]

/-- The signers of the honest records on the forgery's message with its commitment. -/
def sigsAt (r : PRes n F G M) : List (Fin n) :=
  (r.st.recs.filter fun q => decide (q.m = r.m ∧ q.R = r.R)).map Rec.i

/-- **Acceptance of the first case**: the forgery is valid, and the honest records on its message
with its commitment have distinct signers, at most `m` of them. -/
def WinA (S : Setup n F G Ctx) (m : ℕ) (r : PRes n F G M) (v : F) : Prop :=
  r.z • S.g = r.R + v • r.Y ∧ (sigsAt r).Nodup ∧ (sigsAt r).length ≤ m

instance (S : Setup n F G Ctx) (m : ℕ) (r : PRes n F G M) (v : F) : Decidable (WinA S m r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

end acc

/-! ## Doubles, reconstruction and solving -/

section lemmas

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The Lagrange coefficient of a listed signer is non-zero. -/
theorem lamS_ne_zero (B : CL n G) (i : Fin n) : lamS S B i ≠ 0 := by
  unfold lamS lagrangeAtZero
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  exact div_ne_zero (S.pt_ne_zero j) (sub_ne_zero.mpr fun h => hji (S.pt_injective h))

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- **A double reveals the share.** -/
theorem dShare_eq (ns : Fin n → Fin K → F × F) (sh : Fin n → F) (a b : Rec n F G M)
    (hi : a.i = b.i) (hj : a.j = b.j) (hB : a.B = b.B) (hd : isDbl a b)
    (ha : a.z = respR S ns sh a.i a.j a.B a.ρ a.c a.δ)
    (hb : b.z = respR S ns sh b.i b.j b.B b.ρ b.c b.δ) :
    dShare S a b = sh a.i := by
  classical
  obtain ⟨hρ, hc⟩ := hd
  have hla := lamS_ne_zero S a.B a.i
  have hc' : a.c - b.c ≠ 0 := sub_ne_zero.mpr hc
  unfold dShare
  rw [ha, hb]
  unfold respR
  rw [← hi, ← hj, ← hB, ← hρ]
  field_simp
  ring

omit [DecidableEq G] [DecidableEq M] in
/-- Correct values at a node set of size `c + m + 1` determine the polynomial. -/
theorem recon_eq (y : F) (σ : Fin c → F) (av : Fin m → F)
    (L₁ L₂ : List (Rec n F G M)) (f : Fin (c + m + 1) → F)
    (hcard : (Nset S e e' (K := K) L₁ L₂).card = c + m + 1)
    (hval : ∀ o ∈ Nset S e e' (K := K) L₁ L₂,
      evalCoeffs f (nodeO S o) = valsA S e e' (K := K) y σ av L₁ L₂ o) :
    recon S e e' (K := K) y σ av L₁ L₂ = toPoly f := by
  unfold recon
  refine (Lagrange.eq_interpolate_of_eval_eq _ ?_ ?_ fun o ho => ?_).symm
  · intro a _ b _ hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd hab.symm (S.pt_ne_zero _)
    · exact absurd hab (S.pt_ne_zero _)
    · exact congrArg some (S.pt_injective hab)
  · rw [hcard]; exact_mod_cast degree_toPoly_lt f
  · rw [eval_toPoly]; exact hval o ho

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem wOfA_eq (xs : Fin (2 * (n * K) + 1) → F) (sh : Fin n → F) {i : Fin n} {j : ℕ}
    (hj : j < K) (r : Rec n F G M) (hri : r.i = i) (hrj : r.j = j)
    (hz : r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ) :
    wOfA S sh r = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * r.ρ := by
  unfold wOfA
  rw [hz, hri, hrj]
  unfold respR nonce nsOf
  rw [dite_eq_left hj]
  ring

omit [DecidableEq M] [DecidableEq G] in
/-- **Each pair is solved correctly**, given the true shares. -/
theorem solvePA_correct (hinj : Function.Injective (· • S.g : F → G))
    (xs : Fin (2 * (n * K) + 1) → F) (sh : Fin n → F) (i : Fin n) {j : ℕ} (hj : j < K)
    (L₁ L₂ : List (Rec n F G M))
    (h₁ : ∀ r ∈ L₁, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ)
    (h₂ : ∀ r ∈ L₂, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ) :
    solvePA S (fun i => xs i • S.g) sh (findR L₁ i j) (findR L₂ i j) i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩) := by
  have hd : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).1 =
      xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have he : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).2 =
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have hw : ∀ (L : List (Rec n F G M))
      (hL : ∀ r ∈ L, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ)
      (a : Rec n F G M), findR L i j = some a →
      wOfA S sh a = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * a.ρ := by
    intro L hL a ha
    have hp : a.i = i ∧ a.j = j := by simpa using List.find?_some ha
    exact wOfA_eq S xs sh hj a hp.1 hp.2 (hL a (List.mem_of_find?_eq_some ha))
  cases ha : findR L₁ i j with
  | none =>
    cases hb : findR L₂ i j with
    | none => simp only [solvePA, hd, he]
    | some b =>
      simp only [solvePA, he, hw L₂ h₂ b hb]
      congr 1; ring
  | some a =>
    cases hb : findR L₂ i j with
    | none =>
      simp only [solvePA, he, hw L₁ h₁ a ha]
      congr 1; ring
    | some b =>
      simp only [solvePA]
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
theorem assembleA_eq (xs : Fin (2 * (n * K) + m + 1) → F) (sol : Fin n → ℕ → F × F)
    (κ : Fin m → F)
    (hsol : ∀ i j (hj : j < K), sol i j =
      (xsMain xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xsMain xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩))
    (hκ : ∀ a, κ a = xsAnc xs a) :
    assembleA (xs 0) sol κ = xs := by
  funext idx
  unfold assembleA
  split_ifs with h
  · have := assemble_eq (xsMain xs) sol hsol
    have h0 : xsMain xs 0 = xs 0 := rfl
    rw [h0] at this
    rw [this]; rfl
  · rw [hκ]
    unfold xsAnc
    congr 1; apply Fin.ext; simp only; omega

end lemmas

/-! ## Counting the query points -/

section card

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e' : Fin (c + m) ↪ Fin n)

/-- The point of an optional record. -/
noncomputable def optPtA (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F)
    (o : Option (Rec n F G M)) : Finset G :=
  o.elim ∅ fun a => {ptA S e' chal σ a.i a.j a.B a.ρ a.c}

/-- The pair `p` has a double. -/
def dblP (L₁ L₂ : List (Rec n F G M)) (p : Fin n × ℕ) : Bool :=
  match findR L₁ p.1 p.2, findR L₂ p.1 p.2 with
  | some a, some b => decide (isDbl a b)
  | _, _ => false

/-- The pairs with a double. -/
def dblPairs (K : ℕ) (L₁ L₂ : List (Rec n F G M)) : Finset (Fin n × ℕ) :=
  (allPairs K).filter fun p => dblP L₁ L₂ p = true

omit [DecidableEq M] in
/-- **The distinct query points** are at most `2nK` plus the number of pairs with a double plus
the anchors queried, when records of the same pair with the same binding factor and the same
challenge share their point. -/
theorem card_leA (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) (st₁ st₂ : PSt n F G M)
    (Q : Finset G)
    (hnd₁ : (st₁.recs.map fun r => (r.i, r.j)).Nodup)
    (hnd₂ : (st₂.recs.map fun r => (r.i, r.j)).Nodup)
    (hK₁ : ∀ r ∈ st₁.recs, r.j < K) (hK₂ : ∀ r ∈ st₂.recs, r.j < K)
    (hsame : ∀ a ∈ st₁.recs, ∀ b ∈ st₂.recs, a.i = b.i → a.j = b.j → a.ρ = b.ρ → a.c = b.c →
      ptA S e' chal σ a.i a.j a.B a.ρ a.c = ptA S e' chal σ b.i b.j b.B b.ρ b.c) :
    (ptsA S e' chal σ st₁ ∪ ptsA S e' chal σ st₂ ∪ (allPairs K).biUnion (fun p =>
      compP (cmA chal) (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2) ∪ Q).card ≤
        2 * (n * K) + (dblPairs K st₁.recs st₂.recs).card + Q.card := by
  classical
  set A : Fin n × ℕ → Finset G := fun p => optPtA S e' chal σ (findR st₁.recs p.1 p.2) ∪
    optPtA S e' chal σ (findR st₂.recs p.1 p.2) ∪
    compP (cmA chal) (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2 with hA
  have hsub : ptsA S e' chal σ st₁ ∪ ptsA S e' chal σ st₂ ∪ (allPairs K).biUnion (fun p =>
      compP (cmA chal) (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2) ∪ Q ⊆
      (allPairs K).biUnion A ∪ Q := by
    intro P hP
    simp only [Finset.mem_union, Finset.mem_biUnion] at hP ⊢
    rcases hP with ((hP | hP) | ⟨p, hp, hP⟩) | hP
    · unfold ptsA at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine Or.inl ⟨(r.i, r.j), by simp [allPairs, hK₁ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtA, find_of_mem hnd₁ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inl trivial)
    · unfold ptsA at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine Or.inl ⟨(r.i, r.j), by simp [allPairs, hK₂ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtA, find_of_mem hnd₂ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inr trivial)
    · exact Or.inl ⟨p, hp, by simp only [hA, Finset.mem_union]; exact Or.inr hP⟩
    · exact Or.inr hP
  have hpa : ∀ (p : Fin n × ℕ) a, findR st₁.recs p.1 p.2 = some a → a.i = p.1 ∧ a.j = p.2 := by
    intro p a ha; unfold findR at ha; simpa using List.find?_some ha
  have hpb : ∀ (p : Fin n × ℕ) b, findR st₂.recs p.1 p.2 = some b → b.i = p.1 ∧ b.j = p.2 := by
    intro p b hb; unfold findR at hb; simpa using List.find?_some hb
  have hA3 : ∀ p, (A p).card ≤ 2 + if p ∈ dblPairs K st₁.recs st₂.recs then 1 else 0 := by
    intro p
    simp only [hA]
    cases ha : findR st₁.recs p.1 p.2 with
    | none =>
      cases hb : findR st₂.recs p.1 p.2 with
      | none =>
        simp only [optPtA, compP, Option.elim_none, Finset.empty_union]
        exact Finset.card_le_two.trans (by omega)
      | some b =>
        simp only [optPtA, compP, Option.elim_none, Option.elim_some, Finset.empty_union]
        exact (Finset.card_union_le _ _).trans (by simp)
    | some a =>
      cases hb : findR st₂.recs p.1 p.2 with
      | none =>
        simp only [optPtA, compP, Option.elim_none, Option.elim_some, Finset.union_empty]
        exact (Finset.card_union_le _ _).trans (by simp)
      | some b =>
        simp only [optPtA, compP, Option.elim_some]
        by_cases hρ : a.ρ ≠ b.ρ
        · rw [ite_eq_left hρ, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by simp)
        · rw [ite_eq_right hρ]
          push Not at hρ
          by_cases hc : a.c = b.c
          · have hpt := hsame a (List.mem_of_find?_eq_some ha) b (List.mem_of_find?_eq_some hb)
              ((hpa p a ha).1.trans (hpb p b hb).1.symm) ((hpa p a ha).2.trans (hpb p b hb).2.symm)
              hρ hc
            rw [← hpt, Finset.union_self]
            exact (Finset.card_union_le _ _).trans (by simp)
          · have hdp : p ∈ dblPairs K st₁.recs st₂.recs := by
              simp only [dblPairs, Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · have := hK₁ a (List.mem_of_find?_eq_some ha)
                rw [(hpa p a ha).2] at this
                simp [allPairs, this]
              · simp only [dblP, ha, hb, decide_eq_true_eq]
                exact ⟨hρ, hc⟩
            rw [ite_eq_left hdp]
            refine (Finset.card_union_le _ _).trans ?_
            have := Finset.card_union_le ({ptA S e' chal σ a.i a.j a.B a.ρ a.c} : Finset G)
              {ptA S e' chal σ b.i b.j b.B b.ρ b.c}
            simp only [Finset.card_singleton] at this ⊢
            omega
  calc _ ≤ ((allPairs K).biUnion A ∪ Q).card := Finset.card_le_card hsub
    _ ≤ ((allPairs K).biUnion A).card + Q.card := Finset.card_union_le _ _
    _ ≤ ∑ p ∈ allPairs K, (A p).card + Q.card := by gcongr; exact Finset.card_biUnion_le
    _ ≤ ∑ p ∈ allPairs K, (2 + if p ∈ dblPairs K st₁.recs st₂.recs then 1 else 0) +
        Q.card := by gcongr with p; exact hA3 p
    _ = 2 * (n * K) + (dblPairs K st₁.recs st₂.recs).card + Q.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem]
        have hsub' : allPairs K ∩ dblPairs K st₁.recs st₂.recs =
            dblPairs K st₁.recs st₂.recs :=
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hsub']
        simp [allPairs, Finset.card_product, mul_comm]

end card

/-! ## The interpolation nodes -/

section nodes

theorem csB_node (e : Fin c ↪ Fin n) (σ : Fin c → F) (j : Fin c) : csB e σ (e j) = σ j := by
  unfold csB
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
    (p := fun j'' => decide (e j'' = e j)) |>.2 ⟨j, List.mem_finRange j, by simp⟩)
  have h := List.find?_some hj'
  simp only [decide_eq_true_eq] at h
  rw [hj', e.injective h]

theorem ancA_injective (e' : Fin (c + m) ↪ Fin n) : Function.Injective (ancA (c := c) e') := by
  intro a b h
  have := congrArg Fin.val (e'.injective h)
  simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at this
  exact Fin.ext this

/-- `ancIdx` inverts `ancA`: the anchor index of the participant `ancA e' a` is `a`. -/
theorem ancIdx_ancA (e' : Fin (c + m) ↪ Fin n) (a : Fin m) : ancIdx e' (ancA e' a) = some a := by
  unfold ancIdx
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
    (p := fun a'' => decide (ancA e' a'' = ancA e' a)) |>.2 ⟨a, List.mem_finRange a, by simp⟩)
  have h := List.find?_some ha'
  simp only [decide_eq_true_eq] at h
  rw [ha', ancA_injective e' h]

end nodes

/-! ## The reduction wins on a good fork -/

section good

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)

/-- The game for the reduction's secrets. -/
noncomputable def oaRA (A : PForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + m + 1) → F)
    (σ : Fin c → F) : OracleComp (PH n F G M) (PRes n F G M) :=
  oaGame S e A ω (shareF S e' (xs 0) (sigF σ (xsAnc xs))) (xs 0 • S.g) (nsOf (xsMain xs))

variable [Fintype G] [Fintype M]

include he' in
omit [Fintype G] [Fintype M] [DecidableEq F] in
theorem outH_oaRA (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + m + 1) → F) (σ : Fin c → F) :
    outH H (oaRA S e e' A ω xs σ) =
      resP S.g H (xs 0 • S.g) (runPA S e e' A ω H (fun i => xs i • S.g) σ) := by
  classical
  unfold oaRA; rw [oaGame_out, runPA_eq S e e' he' hinj]

omit [Fintype G] [Fintype M] in
include he' in
/-- **On a successful local fork without cross collisions, and with distinct signers (at most
`m`) on the forged message and commitment, the reduction wins.** -/
theorem outBA_good (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (xs : Fin (2 * (n * K) + m + 1) → F) (σ : Fin c → F) (H : PD n G M → F) (c' : F)
    (hF : ForkOK (oaRA S e e' A ω xs σ) tgtP (WinA S m) H c')
    (hC : ¬ Cross tgtP (oaRA S e e' A ω xs σ) H c') :
    (outBA S e e' A ω (fun i => xs i • S.g) σ H c').1 = xs ∧
      (outBA S e e' A ω (fun i => xs i • S.g) σ H c').2.card ≤ 2 * (n * K) + m := by
  classical
  set σT := sigF σ (xsAnc xs) with hσT
  set sh := shareF S e' (xs 0) σT with hsh
  set Y : G := xs 0 • S.g with hYdef
  set chal : Fin (2 * (n * K) + m + 1) → G := fun i => xs i • S.g with hchal
  set z₁ := runPA S e e' A ω H chal σ with hz₁
  have hY0 : cmA chal 0 = Y := rfl
  set x : PD n G M := .inr (z₁.1.2.1, Y + z₁.2.off.1 • S.g, z₁.1.1) with hx
  have hout1 : outH H (oaRA S e e' A ω xs σ) = resP S.g H Y z₁ :=
      outH_oaRA S e e' he' hinj A ω H xs σ
  have htgt : tgtP (outH H (oaRA S e e' A ω xs σ)) = x := by rw [hout1]; rfl
  set z₂ := runPA S e e' A ω (Function.update H x c') chal σ with hz₂
  have hout2 : outH (Function.update H x c') (oaRA S e e' A ω xs σ) =
      resP S.g (Function.update H x c') Y z₂ := outH_oaRA S e e' he' hinj A ω _ xs σ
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
      rw [← hY1]; exact hW1.1
    have e2 : z₂.1.2.2 • S.g = z₁.1.2.1 + c' • ((xs 0 + z₁.2.off.1) • S.g) := by
      rw [← hY1, ← hYe, ← hR]; exact hW2.1
    exact dlog_of_two S hinj e1 e2 hne
  have hy' : (z₁.1.2.2 - z₂.1.2.2) / (H x - c') - z₁.2.off.1 = xs 0 := by
    rw [hy, add_sub_cancel_right]
  -- the records
  have hg₁ : z₁ = gameP e (K := K) S.g A ω H (cpair S (nsOf (xsMain xs)))
      (respR S (nsOf (xsMain xs)) sh) (corrupt e sh) Y (fun i => sh i • S.g) :=
    runPA_eq S e e' he' hinj A ω H xs σ
  have hg₂ : z₂ = gameP e (K := K) S.g A ω (Function.update H x c') (cpair S (nsOf (xsMain xs)))
      (respR S (nsOf (xsMain xs)) sh) (corrupt e sh) Y (fun i => sh i • S.g) :=
    runPA_eq S e e' he' hinj A ω _ xs σ
  have hI₁ := gameP_recInv e (K := K) S.g A ω H (cpair S (nsOf (xsMain xs)))
    (respR S (nsOf (xsMain xs)) sh) (corrupt e sh) Y (fun i => sh i • S.g)
  have hI₂ := gameP_recInv e (K := K) S.g A ω (Function.update H x c')
    (cpair S (nsOf (xsMain xs))) (respR S (nsOf (xsMain xs)) sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  rw [← hg₁] at hI₁
  rw [← hg₂] at hI₂
  obtain ⟨hpub₁, hused₁, hnd₁, -, hr₁⟩ := hI₁
  obtain ⟨hpub₂, hused₂, hnd₂, -, hr₂⟩ := hI₂
  have hupd : ∀ q : Fin n × M × CL n G,
      Function.update H x c' (.inl q) = H (.inl q) := fun q =>
    Function.update_of_ne (by simp [hx]) _ _
  have hlog1 : ∀ a ∈ z₁.2.recs, (.inl (a.i, a.m, a.B) : PD n G M) ∈
      logH H (oaRA S e e' A ω xs σ) := by
    intro a ha
    have := oaGame_logged S e A ω sh Y (nsOf (xsMain xs)) H
    unfold oaRA
    refine this a ?_
    have h' := hout1
    unfold oaRA at h'
    rw [h']; exact ha
  have hlog2 : ∀ b ∈ z₂.2.recs, (.inl (b.i, b.m, b.B) : PD n G M) ∈
      logH (Function.update H x c') (oaRA S e e' A ω xs σ) := by
    intro b hb
    have := oaGame_logged S e A ω sh Y (nsOf (xsMain xs)) (Function.update H x c')
    unfold oaRA
    refine this b ?_
    have h' := hout2
    unfold oaRA at h'
    rw [h']; exact hb
  -- records of the same pair with the same binding factor
  have hpair : ∀ a ∈ z₁.2.recs, ∀ b ∈ z₂.2.recs, a.i = b.i → a.ρ = b.ρ →
      a.m = b.m ∧ a.B = b.B ∧ a.R = b.R ∧ (a.c ≠ b.c → a.m = z₁.1.1 ∧ a.R = z₁.1.2.1) := by
    intro a ha b hb hi hρ
    obtain ⟨-, -, -, ha4, ha5, ha6, -, -⟩ := hr₁ a ha
    obtain ⟨-, -, -, hb4, hb5, hb6, -, -⟩ := hr₂ b hb
    rw [hupd] at hb4
    have hpt : ((.inl (a.i, a.m, a.B) : PD n G M)) = .inl (b.i, b.m, b.B) := by
      by_contra hneq
      refine hC ⟨_, hlog1 a ha, _, ?_, ?_, hneq, ?_⟩
      · rw [htgt]; exact hlog2 b hb
      · rw [htgt]; simp [hx]
      · rw [← ha4, ← hb4, hρ]
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hpt
    obtain ⟨-, hmab, hBab⟩ := hpt
    have hrho : rhoOf (Function.update H x c') b.m b.B = rhoOf H a.m a.B := by
      unfold rhoOf; rw [← hmab, ← hBab]
      exact List.map_congr_left fun l _ => by split_ifs <;> simp
    have hRab : b.R = a.R := by rw [hb5, ha5, hrho, ← hBab]
    refine ⟨hmab, hBab, hRab.symm, fun hc => ?_⟩
    rw [hb6, ha6, hRab, ← hmab, hYe] at hc
    have hxeq : (.inr (a.R, Y + z₁.2.off.1 • S.g, a.m) : PD n G M) = x := by
      by_contra hxne
      exact hc (Function.update_of_ne hxne _ _).symm
    simp only [hx, Sum.inr.injEq, Prod.mk.injEq] at hxeq
    exact ⟨hxeq.2.2, hxeq.1⟩
  -- a double reveals the share, and lies on the forged message and commitment
  have hdval : ∀ i v, dval S (K := K) z₁.2.recs z₂.2.recs i = some v →
      i ∉ corrSet e ∧ v = sh i ∧ i ∈ sigsAt (resP S.g H Y z₁) := by
    intro i v hv
    obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some hv
    split_ifs at hp with hpi
    split at hp
    · rename_i a b ha hb
      split_ifs at hp with hd
      obtain rfl := Option.some.inj hp
      have hamem := List.mem_of_find?_eq_some ha
      have hbmem := List.mem_of_find?_eq_some hb
      have hpa : a.i = p.1 ∧ a.j = p.2 := by simpa using List.find?_some ha
      have hpb : b.i = p.1 ∧ b.j = p.2 := by simpa using List.find?_some hb
      obtain ⟨hmab, hBab, -, hat⟩ := hpair a hamem b hbmem (hpa.1.trans hpb.1.symm) hd.1
      obtain ⟨hm1, hR1⟩ := hat hd.2
      refine ⟨?_, ?_, ?_⟩
      · rw [← hpi, ← hpa.1]; exact (hr₁ a hamem).2.1
      · rw [dShare_eq S (nsOf (xsMain xs)) sh a b (hpa.1.trans hpb.1.symm)
          (hpa.2.trans hpb.2.symm) hBab hd (hr₁ a hamem).2.2.2.2.2.2.2
          (hr₂ b hbmem).2.2.2.2.2.2.2, hpa.1, hpi]
      · simp only [sigsAt, List.mem_map, List.mem_filter]
        exact ⟨a, ⟨hamem, by simp [resP, hm1, hR1]⟩, hpa.1.trans hpi⟩
    · exact absurd hp (by simp)
  -- the doubles' signers
  have hDsub : Dset S (K := K) z₁.2.recs z₂.2.recs ⊆ (sigsAt (resP S.g H Y z₁)).toFinset := by
    intro i hi
    simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hi
    obtain ⟨v, hv⟩ := hi
    exact List.mem_toFinset.2 (hdval i v hv).2.2
  have hDm : (Dset S (K := K) z₁.2.recs z₂.2.recs).card ≤ m :=
    (Finset.card_le_card hDsub).trans ((List.toFinset_card_le _).trans hW1.2.2)
  have hdbl : (dblPairs K z₁.2.recs z₂.2.recs).card ≤
      (Dset S (K := K) z₁.2.recs z₂.2.recs).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp p' hp' hpp => ?_)
    · rw [Finset.mem_coe] at hp ⊢
      simp only [dblPairs, Finset.mem_filter] at hp
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold dval
      rw [List.findSome?_isSome_iff]
      refine ⟨p, ?_, ?_⟩
      · obtain ⟨i, j⟩ := p
        simp only [allPairs, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hp
        exact mem_pairsL.2 hp.1
      · have h2 := hp.2
        simp only [dblP] at h2
        simp only [ite_true]
        split at h2
        · rename_i a b ha hb
          simp only [decide_eq_true_eq] at h2
          simp only [ha, hb, ite_eq_left h2]; rfl
        · exact absurd h2 (by simp)
    · -- two doubles of one signer would be two records on the forged message
      rw [Finset.mem_coe] at hp hp'
      simp only [dblPairs, Finset.mem_filter] at hp hp'
      have h2 := hp.2
      have h2' := hp'.2
      simp only [dblP] at h2 h2'
      split at h2
      · rename_i a b ha hb
        split at h2'
        · rename_i a' b' ha' hb'
          simp only [decide_eq_true_eq] at h2 h2'
          have hamem := List.mem_of_find?_eq_some ha
          have hbmem := List.mem_of_find?_eq_some hb
          have hamem' := List.mem_of_find?_eq_some ha'
          have hbmem' := List.mem_of_find?_eq_some hb'
          have hpa : a.i = p.1 ∧ a.j = p.2 := by simpa using List.find?_some ha
          have hpb : b.i = p.1 ∧ b.j = p.2 := by simpa using List.find?_some hb
          have hpa' : a'.i = p'.1 ∧ a'.j = p'.2 := by simpa using List.find?_some ha'
          have hpb' : b'.i = p'.1 ∧ b'.j = p'.2 := by simpa using List.find?_some hb'
          obtain ⟨-, -, -, hat⟩ := hpair a hamem b hbmem (hpa.1.trans hpb.1.symm) h2.1
          obtain ⟨-, -, -, hat'⟩ := hpair a' hamem' b' hbmem' (hpa'.1.trans hpb'.1.symm) h2'.1
          obtain ⟨hm1, hR1⟩ := hat h2.2
          obtain ⟨hm1', hR1'⟩ := hat' h2'.2
          have hin : a ∈ z₁.2.recs.filter (fun q => decide (q.m = z₁.1.1 ∧ q.R = z₁.1.2.1)) :=
            List.mem_filter.2 ⟨hamem, by simp [hm1, hR1]⟩
          have hin' : a' ∈ z₁.2.recs.filter (fun q => decide (q.m = z₁.1.1 ∧ q.R = z₁.1.2.1)) :=
            List.mem_filter.2 ⟨hamem', by simp [hm1', hR1']⟩
          have hnd := hW1.2.1
          simp only [sigsAt, resP] at hnd
          have haa := List.inj_on_of_nodup_map hnd hin hin' (by
            show a.i = a'.i; rw [hpa.1, hpa'.1]; exact hpp)
          subst haa
          exact Prod.ext hpp (hpa.2.symm.trans hpa'.2)
        · exact absurd h2' (by simp)
      · exact absurd h2 (by simp)
  -- the queried anchors
  set D := Dset S (K := K) z₁.2.recs z₂.2.recs with hD
  set ql := qList S e' (K := K) z₁.2.recs z₂.2.recs with hql
  have hanc_inj : Function.Injective (ancA (c := c) e') := ancA_injective e'
  have hfilt : m - D.card ≤ ((List.finRange m).filter fun a => ancA e' a ∉ D).length := by
    have hcnt : ((List.finRange m).filter fun a => ancA e' a ∈ D).length ≤ D.card := by
      have hnd : ((List.finRange m).filter fun a => ancA e' a ∈ D).Nodup :=
        (List.nodup_finRange m).filter _
      have : (((List.finRange m).filter fun a => ancA e' a ∈ D).map (ancA e')).toFinset ⊆ D := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
        obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hx
        simpa using ha
      calc _ = (((List.finRange m).filter fun a => ancA e' a ∈ D).map (ancA e')).toFinset.card := by
            rw [List.toFinset_card_of_nodup ((hnd.map hanc_inj)), List.length_map]
        _ ≤ D.card := Finset.card_le_card this
    have hsplit := List.length_eq_length_filter_add (l := List.finRange m)
      (fun a => decide (ancA e' a ∈ D))
    simp only [List.length_finRange] at hsplit
    have : ((List.finRange m).filter fun a => ancA e' a ∉ D).length =
        ((List.finRange m).filter fun a => !decide (ancA e' a ∈ D)).length := by
      congr 1
    rw [this]
    have hcnt' : ((List.finRange m).filter fun a => decide (ancA e' a ∈ D)).length ≤ D.card := by
      simpa using hcnt
    omega
  have hql_len : ql.length = m - D.card := by
    rw [hql]; unfold qList
    rw [List.length_take]
    exact min_eq_left hfilt
  have hql_nd : ql.Nodup := by
    rw [hql]; unfold qList
    exact ((List.nodup_finRange m).filter _).sublist (List.take_sublist _ _)
  have hql_mem : ∀ a ∈ ql, ancA e' a ∉ D := by
    intro a ha
    rw [hql] at ha; unfold qList at ha
    have := (List.mem_filter.1 (List.mem_of_mem_take ha)).2
    simpa using this
  -- the nodes
  have hcorrD : Disjoint (corrSet e) D := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    simp only [hD, Dset, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists] at hiD
    obtain ⟨v, hv⟩ := hiD
    exact (hdval i v hv).1 hi
  have hQfin : (ql.map (ancA e')).toFinset.card = m - D.card := by
    rw [List.toFinset_card_of_nodup (hql_nd.map hanc_inj), List.length_map, hql_len]
  have hcorrQ : Disjoint (corrSet e ∪ D) (ql.map (ancA e')).toFinset := by
    rw [Finset.disjoint_left]
    intro i hi hiQ
    simp only [List.mem_toFinset, List.mem_map] at hiQ
    obtain ⟨a, ha, rfl⟩ := hiQ
    rcases Finset.mem_union.1 hi with h | h
    · exact eA_anchor_honest e e' he' a h
    · exact hql_mem a ha h
  have hNcard : (Nset S e e' (K := K) z₁.2.recs z₂.2.recs).card = c + m + 1 := by
    unfold Nset
    rw [← hD, ← hql, Finset.card_insert_of_notMem (by simp), Finset.card_map,
      Finset.card_union_of_disjoint hcorrQ, Finset.card_union_of_disjoint hcorrD, hQfin]
    simp only [corrSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  -- the values at the nodes
  set f := polyOf S e' (xs 0) σT with hf
  have hshf : ∀ i, sh i = evalCoeffs f (S.pt i) := fun i => shareF_eq_eval S e' _ _ i
  have hval : ∀ o ∈ Nset S e e' (K := K) z₁.2.recs z₂.2.recs,
      evalCoeffs f (nodeO S o) = valsA S e e' (K := K) (xs 0) σ (fun a => dlogOf S.g (caA chal a))
        z₁.2.recs z₂.2.recs o := by
    intro o ho
    unfold Nset at ho
    rcases Finset.mem_insert.1 ho with rfl | ho
    · simp only [nodeO, Option.elim_none, valsA]
      rw [evalCoeffs_zero, hf, polyOf_zero]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ho
      simp only [nodeO, Option.elim_some, Function.Embedding.some_apply, valsA]
      rw [← hshf]
      by_cases hic : i ∈ corrSet e
      · rw [ite_eq_left hic]
        simp only [corrSet, Finset.mem_map, Finset.mem_univ, true_and] at hic
        obtain ⟨j, rfl⟩ := hic
        rw [csB_node, hsh, ← he', shareF_node]
        simp [hσT, sigF]
      · rw [ite_eq_right hic]
        cases hdv : dval S (K := K) z₁.2.recs z₂.2.recs i with
        | some v => exact (hdval i v hdv).2.1.symm
        | none =>
          have hiD : i ∉ D := by simp [hD, Dset, hdv]
          have hiQ : i ∈ (ql.map (ancA e')).toFinset := by
            rcases Finset.mem_union.1 hi with h | h
            · rcases Finset.mem_union.1 h with h | h
              · exact absurd h hic
              · exact absurd h hiD
            · exact h
          simp only [List.mem_toFinset, List.mem_map] at hiQ
          obtain ⟨a, -, rfl⟩ := hiQ
          rw [ancIdx_ancA]
          simp only [Option.elim_some, caA, hchal]
          rw [dlogOf_smul hinj, hsh, ancA, shareF_node]
          simp [hσT, sigF, xsAnc]
  -- the reconstruction is the dealer's polynomial
  have hP : recon S e e' (K := K) (xs 0) σ (fun a => dlogOf S.g (caA chal a)) z₁.2.recs
      z₂.2.recs = toPoly f :=
    recon_eq S e e' (xs 0) σ _ _ _ f hNcard hval
  have hev : (fun i => (toPoly f).eval (S.pt i)) = sh := by
    funext i; rw [eval_toPoly, ← hshf]
  -- outputs
  unfold outBA
  simp only
  rw [← hz₁, hY0, ← hx, ← hz₂, hy', hP, hev]
  refine ⟨?_, ?_⟩
  · refine assembleA_eq xs _ _ (fun i j hj => solvePA_correct S hinj (xsMain xs) sh i hj _ _
      (fun r hr => (hr₁ r hr).2.2.2.2.2.2.2) (fun r hr => (hr₂ r hr).2.2.2.2.2.2.2)) fun a => ?_
    rw [eval_toPoly, ← hshf, hsh, ancA, shareF_node]
    simp [hσT, sigF]
  · have hcard := card_leA S e' chal σ z₁.2 z₂.2 ((ql.map (caA chal)).toFinset) hnd₁ hnd₂
      (fun r hr => lt_of_lt_of_le (hused₁ _ (hr₁ r hr).1) (hpub₁ _))
      (fun r hr => lt_of_lt_of_le (hused₂ _ (hr₂ r hr).1) (hpub₂ _))
      (fun a ha b hb hi hj hρ hc => by
        obtain ⟨-, hB, -, -⟩ := hpair a ha b hb hi hρ
        rw [hi, hj, hB, hρ, hc])
    have hQ : ((ql.map (caA chal)).toFinset).card ≤ m - D.card :=
      (List.toFinset_card_le _).trans (by rw [List.length_map, hql_len])
    refine le_trans hcard ?_
    have := hdbl
    omega

end good

end Frost.Plain
