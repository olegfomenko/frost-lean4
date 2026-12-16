import Frost.Inter.Reduction

/-!
  # FROST-Interactive: the reduction wins on a successful local fork

  `outBI_good`: if the local fork at the forgery's `H₂` point succeeds and no two distinct points
  of the two runs collide (`CrossD`), the reduction outputs every challenge logarithm with at most
  `2nK` distinct discrete-log queries.
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## Solving one tuple from its records -/

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem wOfI_eq (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (τ : Fin n → Fin K → F × F)
    {i : Fin n} {j : ℕ} (hj : j < K) (r : IRec n F G M) (hri : r.i = i) (hrj : r.j = j)
    (hz : r.z = respRI S (nsI xs τ) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ) :
    wOfI S e (xs 0) σ r = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * r.ρ := by
  unfold wOfI
  rw [hz, hri, hrj]
  unfold respRI tsec nsI nsOf
  rw [dite_eq_left hj]
  ring

omit [DecidableEq G] [DecidableEq M] in
/-- **Each tuple is solved correctly** once `log X` is known. -/
theorem solvePI_correct (hinj : Function.Injective (· • S.g : F → G))
    (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (τ : Fin n → Fin K → F × F) (i : Fin n)
    {j : ℕ} (hj : j < K) (L₁ L₂ : List (IRec n F G M))
    (h₁ : ∀ r ∈ L₁, r.z = respRI S (nsI xs τ) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ)
    (h₂ : ∀ r ∈ L₂, r.z = respRI S (nsI xs τ) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ) :
    solvePI S e (fun i => xs i • S.g) (xs 0) σ (findRI L₁ i j) (findRI L₂ i j) i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩) := by
  have hd : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).1 =
      xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have he : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).2 =
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have hw : ∀ (L : List (IRec n F G M))
      (hL : ∀ r ∈ L, r.z = respRI S (nsI xs τ) (shareF S e (xs 0) σ) r.i r.j r.B r.ρ r.c r.δ)
      (a : IRec n F G M), findRI L i j = some a →
      wOfI S e (xs 0) σ a = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * a.ρ := by
    intro L hL a ha
    have hp : a.i = i ∧ a.j = j := by simpa using List.find?_some ha
    exact wOfI_eq S e xs σ τ hj a hp.1 hp.2 (hL a (List.mem_of_find?_eq_some ha))
  cases ha : findRI L₁ i j with
  | none =>
    cases hb : findRI L₂ i j with
    | none => simp only [solvePI, hd, he]
    | some b =>
      simp only [solvePI, he, hw L₂ h₂ b hb]
      congr 1; ring
  | some a =>
    cases hb : findRI L₂ i j with
    | none =>
      simp only [solvePI, he, hw L₁ h₁ a ha]
      congr 1; ring
    | some b =>
      simp only [solvePI]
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

/-! ## At most `2nK` distinct discrete-log queries -/

omit [DecidableEq G] [DecidableEq F] [Field F] [AddCommGroup G] [Module F G] [DecidableEq M] in
theorem findRI_of_mem {L : List (IRec n F G M)} (hnd : (L.map fun r => (r.i, r.j)).Nodup)
    {r : IRec n F G M} (hr : r ∈ L) : findRI L r.i r.j = some r := by
  unfold findRI
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : IRec n F G M => decide (x.i = r.i ∧ x.j = r.j)) |>.mpr
      ⟨r, hr, by simp⟩)
  have h1 := List.mem_of_find?_eq_some hr'
  have h2 : (r'.i, r'.j) = (r.i, r.j) := by
    have := List.find?_some hr'
    simp only [decide_eq_true_eq] at this
    rw [this.1, this.2]
  rw [hr', List.inj_on_of_nodup_map hnd h1 hr h2]

/-- The point of an optional record. -/
noncomputable def optPtI (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F)
    (o : Option (IRec n F G M)) : Finset G :=
  o.elim ∅ fun a => {ptI S e chal σ a.i a.j a.B a.ρ a.c}

omit [DecidableEq M] in
/-- **At most `2nK` distinct points are queried**, when records of the same tuple with the same
binding factor also share their query point. -/
theorem card_leI (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (st₁ st₂ : ISt n F G M)
    (hnd₁ : (st₁.recs.map fun r => (r.i, r.j)).Nodup)
    (hnd₂ : (st₂.recs.map fun r => (r.i, r.j)).Nodup)
    (hK₁ : ∀ r ∈ st₁.recs, r.j < K) (hK₂ : ∀ r ∈ st₂.recs, r.j < K)
    (hsame : ∀ a ∈ st₁.recs, ∀ b ∈ st₂.recs, a.i = b.i → a.j = b.j → a.ρ = b.ρ →
      ptI S e chal σ a.i a.j a.B a.ρ a.c = ptI S e chal σ b.i b.j b.B b.ρ b.c) :
    (∅ ∪ ptsOfI S e chal σ st₁ ∪ ptsOfI S e chal σ st₂ ∪ (allPairs K).biUnion fun p =>
      compPI chal (findRI st₁.recs p.1 p.2) (findRI st₂.recs p.1 p.2) p.1 p.2).card ≤
        2 * (n * K) := by
  classical
  set A : Fin n × ℕ → Finset G := fun p => optPtI S e chal σ (findRI st₁.recs p.1 p.2) ∪
    optPtI S e chal σ (findRI st₂.recs p.1 p.2) ∪
    compPI chal (findRI st₁.recs p.1 p.2) (findRI st₂.recs p.1 p.2) p.1 p.2 with hA
  have hsub : ∅ ∪ ptsOfI S e chal σ st₁ ∪ ptsOfI S e chal σ st₂ ∪ (allPairs K).biUnion
      (fun p => compPI chal (findRI st₁.recs p.1 p.2) (findRI st₂.recs p.1 p.2) p.1 p.2) ⊆
      (allPairs K).biUnion A := by
    intro P hP
    simp only [Finset.empty_union, Finset.mem_union, Finset.mem_biUnion] at hP
    simp only [Finset.mem_biUnion]
    rcases hP with (hP | hP) | ⟨p, hp, hP⟩
    · unfold ptsOfI at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine ⟨(r.i, r.j), by simp [allPairs, hK₁ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtI, findRI_of_mem hnd₁ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inl trivial)
    · unfold ptsOfI at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine ⟨(r.i, r.j), by simp [allPairs, hK₂ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtI, findRI_of_mem hnd₂ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inr trivial)
    · exact ⟨p, hp, by simp only [hA, Finset.mem_union]; exact Or.inr hP⟩
  have hA2 : ∀ p, (A p).card ≤ 2 := by
    intro p
    simp only [hA]
    cases ha : findRI st₁.recs p.1 p.2 with
    | none =>
      cases hb : findRI st₂.recs p.1 p.2 with
      | none =>
        simp only [optPtI, compPI, Option.elim_none, Finset.empty_union]
        exact Finset.card_le_two
      | some b =>
        simp only [optPtI, compPI, Option.elim_none, Option.elim_some, Finset.empty_union]
        exact (Finset.card_union_le _ _).trans (by simp)
    | some a =>
      cases hb : findRI st₂.recs p.1 p.2 with
      | none =>
        simp only [optPtI, compPI, Option.elim_none, Option.elim_some, Finset.union_empty]
        exact (Finset.card_union_le _ _).trans (by simp)
      | some b =>
        simp only [optPtI, compPI, Option.elim_some]
        by_cases hρ : a.ρ ≠ b.ρ
        · rw [ite_eq_left hρ, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by simp)
        · rw [ite_eq_right hρ]
          push Not at hρ
          have hpa : a.i = p.1 ∧ a.j = p.2 := by
            unfold findRI at ha; simpa using List.find?_some ha
          have hpb : b.i = p.1 ∧ b.j = p.2 := by
            unfold findRI at hb; simpa using List.find?_some hb
          have hc := hsame a (List.mem_of_find?_eq_some ha) b (List.mem_of_find?_eq_some hb)
            (hpa.1.trans hpb.1.symm) (hpa.2.trans hpb.2.symm) hρ
          rw [← hc, Finset.union_self]
          exact (Finset.card_union_le _ _).trans (by simp)
  calc _ ≤ ((allPairs K).biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ allPairs K, (A p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ allPairs (n := n) K, 2 := Finset.sum_le_sum fun p _ => hA2 p
    _ = 2 * (n * K) := by simp [allPairs, Finset.card_product, mul_comm]

/-! ## The VRF check fixes the group commitment -/

omit [DecidableEq M] [DecidableEq F] in
/-- **The VRF check fixes the group commitment**: every other listed `ρₗ` is the logarithm of
`Aₗ + H_ρ Bₗ`. -/
theorem gR_congr (hinj : Function.Injective (· • S.g : F → G)) {i : Fin n} {B : CLI n G} {hρ : F}
    {ρs ρs' : Fin n → F} (h : VrfOk S i B hρ ρs) (h' : VrfOk S i B hρ ρs') (r : F) :
    gR B (Function.update ρs i r) = gR B (Function.update ρs' i r) := by
  unfold gR
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hB : B l with _ | p
  · rfl
  · simp only [Option.elim_some]
    by_cases hl : l = i
    · subst hl; simp
    · have e1 := h l hl
      have e2 := h' l hl
      rw [hB] at e1 e2
      simp only [Option.all_some, decide_eq_true_eq] at e1 e2
      rw [Function.update_of_ne hl, Function.update_of_ne hl, hinj (e1.trans e2.symm)]

/-! ## Cross collisions and the reduction's output on a successful fork -/

/-- Distinct points of the two runs (the second one's other than the target) with equal
answers. -/
def CrossD {D α : Type} [DecidableEq D] (tgt : α → D) (oa : OracleComp (D →ₒ F) α) (H : D → F)
    (c' : F) : Prop :=
  ∃ a ∈ logH H oa, ∃ b ∈ logH (Function.update H (tgt (outH H oa)) c') oa,
    b ≠ tgt (outH H oa) ∧ a ≠ b ∧ H a = H b

variable [SampleableType F] [Fintype G] [Fintype M]

omit [Fintype G] [Fintype M] [SampleableType F] in
/-- **On a successful local fork without cross collisions, the reduction wins.** -/
theorem outBI_good [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (A : IForger n π F G M)
    (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F)
    (H : IDom n π F G M → F) (c' : F)
    (hF : ForkOK (oaRI S e A ω xs σ τ κ) tgtI (WinI S) H c')
    (hC : ¬ CrossD tgtI (oaRI S e A ω xs σ τ κ) H c') :
    (outBI S e A ω (fun i => xs i • S.g) σ τ κ H c').1 = xs ∧
      (outBI S e A ω (fun i => xs i • S.g) σ τ κ H c').2.card ≤ 2 * (n * K) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  set sh := shareF S e (xs 0) σ with hsh
  set Y : G := xs 0 • S.g with hYdef
  set z₁ := runPI S e A ω H (fun i => xs i • S.g) σ τ κ with hz₁
  set x : IDom n π F G M := pTwo z₁.1.2.1 (Y + z₁.2.off.1 • S.g) z₁.1.1 with hx
  have hout1 : outH H (oaRI S e A ω xs σ τ κ) = resPI S H Y z₁ := outH_oaRI S e hinj A ω H xs σ τ κ
  have htgt : tgtI (outH H (oaRI S e A ω xs σ τ κ)) = x := by rw [hout1]; rfl
  set z₂ := runPI S e A ω (Function.update H x c') (fun i => xs i • S.g) σ τ κ with hz₂
  have hout2 : outH (Function.update H x c') (oaRI S e A ω xs σ τ κ) =
      resPI S (Function.update H x c') Y z₂ := outH_oaRI S e hinj A ω _ xs σ τ κ
  obtain ⟨hW1, hT, hW2, hne⟩ := hF
  rw [htgt, hout1] at hW1
  rw [htgt, hout2] at hT hW2
  rw [htgt] at hne
  have hT' : ((z₂.1.2.1, Y + z₂.2.off.1 • S.g, z₂.1.1) : G × G × M) =
      (z₁.1.2.1, Y + z₁.2.off.1 • S.g, z₁.1.1) :=
    Sum.inl.inj (Sum.inr.inj hT)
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
  set hn := honR S (nsI xs τ) κ with hhn
  have hg₁ : z₁ = gamePI S e (K := K) A ω hn H (respRI S (nsI xs τ) sh) (corrupt e sh) Y
      (fun i => sh i • S.g) := runPI_eq S e hinj A ω H xs σ τ κ
  have hg₂ : z₂ = gamePI S e (K := K) A ω hn (Function.update H x c') (respRI S (nsI xs τ) sh)
      (corrupt e sh) Y (fun i => sh i • S.g) := runPI_eq S e hinj A ω _ xs σ τ κ
  have hI₁ := gamePI_recInv S e (K := K) A ω hn H (respRI S (nsI xs τ) sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  have hI₂ := gamePI_recInv S e (K := K) A ω hn (Function.update H x c') (respRI S (nsI xs τ) sh)
    (corrupt e sh) Y (fun i => sh i • S.g)
  rw [← hg₁] at hI₁
  rw [← hg₂] at hI₂
  obtain ⟨-, -, hused₁, hnd₁, -, -, -, hr₁⟩ := hI₁
  obtain ⟨-, -, hused₂, hnd₂, -, -, -, hr₂⟩ := hI₂
  -- outputs
  unfold outBI
  simp only
  rw [← hz₁, ← hYdef, ← hx, ← hz₂, hy']
  refine ⟨assemble_eq xs _ fun i j hj => solvePI_correct S e hinj xs σ τ i hj _ _
    (fun r hr => (hr₁ r hr).2.2.2.2.2.2.2.2.2) (fun r hr => (hr₂ r hr).2.2.2.2.2.2.2.2.2), ?_⟩
  refine card_leI S e _ σ z₁.2 z₂.2 hnd₁ hnd₂
    (fun r hr => hused₁ _ (hr₁ r hr).1) (fun r hr => hused₂ _ (hr₂ r hr).1) ?_
  -- equal binding factors of the same tuple give equal query points
  intro a ha b hb hi hj hρ
  obtain ⟨-, -, ha3, ha4, ha5, ha6, ⟨ρa, hva, ha7⟩, ha8, -, -⟩ := hr₁ a ha
  obtain ⟨-, -, -, -, hb5, hb6, ⟨ρb, hvb, hb7⟩, hb8, -, -⟩ := hr₂ b hb
  -- the VRF key `b` of the tuple is non-zero
  have hbk : (hn.ab a.i a.j).2 ≠ 0 := by
    intro h0
    have hz := ha4.2
    rw [ha3] at hz
    have := (show NZT (hn.pub a.i a.j) by simpa using hz).2.2.2
    apply this
    simp only [hhn, honR, pubOf] at h0 ⊢
    rw [h0, zero_smul]
  have hhρ : a.hρ = b.hρ := by
    rw [ha6, hb6, ← hi, ← hj] at hρ
    exact mul_left_cancel₀ hbk (add_left_cancel hρ)
  have hupd : ∀ (m' : M) (B' : CLI n G),
      Function.update H x c' (pRho m' B') = H (pRho m' B') := fun m' B' =>
    Function.update_of_ne (by simp [hx, pRho, pTwo]) _ _
  rw [hupd] at hb5
  have hpt : (pRho a.m a.B : IDom n π F G M) = pRho b.m b.B := by
    by_contra hneq
    refine hC ⟨_, ?_, _, ?_, ?_, hneq, ?_⟩
    · have := oaI_logged S e A ω sh Y (nsI xs τ) κ H
      unfold oaRI
      refine this a ?_
      have := hout1
      unfold oaRI at this
      rw [this]; exact ha
    · rw [htgt]
      have := oaI_logged S e A ω sh Y (nsI xs τ) κ (Function.update H x c')
      unfold oaRI
      refine this b ?_
      have := hout2
      unfold oaRI at this
      rw [this]; exact hb
    · rw [htgt]; simp [hx, pRho, pTwo]
    · rw [← ha5, ← hb5, hhρ]
  simp only [pRho, Sum.inl.injEq, Prod.mk.injEq] at hpt
  obtain ⟨hmab, hBab⟩ := hpt
  have hRab : b.R = a.R := by
    rw [hb7, ha7, ← hBab, ← hi, ← hρ]
    rw [← hBab, ← hi, ← hhρ] at hvb
    exact gR_congr S hinj hvb hva _
  have hc : a.c = b.c := by
    rw [hb8, ha8, hRab, ← hmab, hYe]
    refine (Function.update_of_ne ?_ _ _).symm
    intro hq
    simp only [hx, pTwo, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hq
    exact hW1.1 a ha ⟨hq.2.2, hq.1⟩
  rw [hc, ← hi, ← hj, ← hBab, hρ]

end Frost.Inter
