import Frost.Fig5.Oracle

/-!
  # FROST-Interactive, exact Fig. 5: run invariants and the key lemma

  `Inv1 H Y st L`: the facts about a hybrid run's state `st` and its log `L` against `H` that the
  reduction needs. `key_same`: for the two runs of a local fork (against `H` and against `H`
  changed at the forgery's `H₂` point), two records of the same honest tuple with the same binding
  factor have the same list `B` and the same challenge, so the same discrete-log query point,
  unless two distinct logged points of the two runs collide or an honest `b` is `0`.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)

/-- The check challenge of participant `l`'s batch for round-1 values `Ks`. -/
def chk (H : D1 n π NB F G M → F) (Ks : Fin n → F) (l : Fin n) : F :=
  H (fwd (qFour l (H (fwd (qPhi Ks)))))

/-- The batch recomputed from `l`'s round-2 message. -/
def recB (LJl : (Fin π → PT G) × (Fin π → F × F)) (c : F) : Fin π → KT G :=
  fun k => recomp S (LJl.1 k) (LJl.2 k) c

/-- **Row verification**: entry `l` of a row of a batch with round-1 values `Ks` and position `k`
comes from a round-2 message whose recomputed batch was answered `Ks l`, either by the oracle at
that batch (a logged point) or, programmed, by `H(Hk(i', b'))` (logged) for an honest batch whose
nonce points are logged. -/
def RowVer (H : D1 n π NB F G M → F) (L : List (D1 n π NB F G M)) (Ks : Fin n → F) (k : Fin π)
    (l : Fin n) (entry : PT G) : Prop :=
  ∃ LJl : (Fin π → PT G) × (Fin π → F × F), LJl.1 k = entry ∧
    ((fwd (qThree (recB S LJl (chk H Ks l))) ∈ L ∧
        H (fwd (qThree (recB S LJl (chk H Ks l)))) = Ks l) ∨
      ∃ i' b' Ks', kPt i' b' ∈ L ∧ H (kPt i' b') = Ks l ∧
        recB S LJl (chk H Ks l) = batch5 S (secOf H i' b' Ks') ∧
        ∀ k' c, (dePt i' b' Ks' k' c : D1 n π NB F G M) ∈ L)

/-- A good slot of `i`: its own entry is its secrets' public tuple, every other entry is verified,
and its secret points are logged. -/
def SlotI (H : D1 n π NB F G M → F) (L : List (D1 n π NB F G M)) (i : Fin n)
    (sl : Slot1 n π NB F G) : Prop :=
  sl.row i = pub5 S (secT H i sl.tag) ∧
    (∀ l, l ≠ i → RowVer S H L sl.tag.2.1 sl.tag.2.2 l (sl.row l)) ∧
    (∀ c, (dePt i sl.tag.1 sl.tag.2.1 sl.tag.2.2 c : D1 n π NB F G M) ∈ L) ∧
    (∀ c, (oPt i sl.tag.1 sl.tag.2.1 sl.tag.2.2 c : D1 n π NB F G M) ∈ L)

/-- A good record. -/
def RecI (H : D1 n π NB F G M → F) (Y : G) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) (r : Rec1 n π NB F G M) : Prop :=
  SlotI S H L r.i ⟨r.row, r.tag⟩ ∧ RowOk1 r.i ⟨r.row, r.tag⟩ r.B ∧
    r.hρ = H (fwd (qRho r.m r.B)) ∧ fwd (qRho r.m r.B) ∈ L ∧
    r.ρ = (secT H r.i r.tag).2.2.1 + (secT H r.i r.tag).2.2.2 * r.hρ ∧
    (∃ ρs, Vrf5 S r.i r.row r.B r.hρ ρs ∧ r.R = gR5 r.B (Function.update ρs r.i r.ρ)) ∧
    r.c = H (fwd (qTwo r.R (Y + st.off.1 • S.g) r.m))

/-- The invariant of a hybrid run used by the reduction (the full invariant, with the facts that
keep it, is `InvR1`). -/
def Inv1 (H : D1 n π NB F G M → F) (Y : G) (st : St1 n π NB F G M)
    (L : List (D1 n π NB F G M)) : Prop :=
  (st.recs.map fun r => (r.i, r.tag)).Nodup ∧ ∀ r ∈ st.recs, RecI S H Y st L r

/-- An honest `b` is `0`: a logged `Hs(·, ·, ·, ·, b)` point answered `0`. -/
def BadB (H : D1 n π NB F G M → F) (L : List (D1 n π NB F G M)) : Prop :=
  ∃ i b Ks k, (oPt i b Ks k 1 : D1 n π NB F G M) ∈ L ∧ H (oPt i b Ks k 1) = 0

/-- Collisions across two logs. -/
def Coll2 (H : D1 n π NB F G M → F) (x : D1 n π NB F G M) (L₁ L₂ : List (D1 n π NB F G M)) :
    Prop :=
  ∃ a ∈ L₁, ∃ b ∈ L₂, b ≠ x ∧ a ≠ b ∧ H a = H b

section key

variable (hinj : Function.Injective (· • S.g : F → G))
include hinj

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem pub5_inj_d {s s' : F × F × F × F} (h : (pub5 S s : PT G).1 = (pub5 S s').1) :
    s.1 = s'.1 := hinj h

/-- Points that are not `H₂` points. -/
def NotTwo (y : D1 n π NB F G M) : Prop := ∀ R Y m, y ≠ fwd (qTwo R Y m)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_kPt (i : Fin n) (b : Fin NB) : NotTwo (kPt i b : D1 n π NB F G M) := by
  intro _ _ _ h; simp [kPt, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_dePt (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (c : Fin 2) :
    NotTwo (dePt i b K k c : D1 n π NB F G M) := by
  intro _ _ _ h; simp [dePt, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_oPt (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (c : Fin 4) :
    NotTwo (oPt i b K k c : D1 n π NB F G M) := by
  intro _ _ _ h; simp [oPt, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_three (z : Fin π → KT G) : NotTwo (fwd (qThree z) : D1 n π NB F G M) := by
  intro _ _ _ h; simp [qThree, qTwo, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_four (l : Fin n) (Φ : F) :
    NotTwo (fwd (qFour (π := π) (G := G) (M := M) l Φ) : D1 n π NB F G M) := by
  intro _ _ _ h; simp [qFour, qTwo, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_phi (K : Fin n → F) :
    NotTwo (fwd (qPhi (π := π) (G := G) (M := M) K) : D1 n π NB F G M) := by
  intro _ _ _ h; simp [qPhi, qTwo, fwd] at h
omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] hinj in
theorem notTwo_rho (m : M) (B : CL n G) :
    NotTwo (fwd (qRho (π := π) (F := F) m B) : D1 n π NB F G M) := by
  intro _ _ _ h; simp [qRho, qTwo, fwd] at h

omit [Field F] [AddCommGroup G] [Module F G] hinj in
theorem upd_notTwo {H : D1 n π NB F G M → F} {Rs Ys : G} {ms : M} (c' : F)
    {y : D1 n π NB F G M} (hy : NotTwo y) :
    Function.update H (fwd (qTwo Rs Ys ms)) c' y = H y :=
  Function.update_of_ne (hy Rs Ys ms) _ _

omit [Field F] [AddCommGroup G] [Module F G] hinj in
theorem secOf_upd {H : D1 n π NB F G M → F} {Rs Ys : G} {ms : M} (c' : F) (i : Fin n)
    (b : Fin NB) (K : Fin n → F) :
    secOf (Function.update H (fwd (qTwo Rs Ys ms)) c') i b K = secOf H i b K := by
  funext k
  unfold secOf
  rw [upd_notTwo c' (notTwo_dePt i b K k 0), upd_notTwo c' (notTwo_dePt i b K k 1),
    upd_notTwo c' (notTwo_oPt i b K k 0), upd_notTwo c' (notTwo_oPt i b K k 1),
    upd_notTwo c' (notTwo_oPt i b K k 2), upd_notTwo c' (notTwo_oPt i b K k 3)]

/-- **Rows agree across the runs.** -/
theorem row_same (H : D1 n π NB F G M → F) (Rs Ys : G) (ms : M) (c' : F)
    (L₁ L₂ : List (D1 n π NB F G M)) (hC : ¬ Coll2 H (fwd (qTwo Rs Ys ms)) L₁ L₂)
    (Ks : Fin n → F) (k : Fin π) (l : Fin n) (e₁ e₂ : PT G)
    (h₁ : RowVer S H L₁ Ks k l e₁)
    (h₂ : RowVer S (Function.update H (fwd (qTwo Rs Ys ms)) c') L₂ Ks k l e₂)
    (hde : e₁.1 = e₂.1) : e₁ = e₂ := by
  have hchk : chk (Function.update H (fwd (qTwo Rs Ys ms)) c') Ks l = chk H Ks l := by
    unfold chk
    rw [upd_notTwo c' (notTwo_phi _), upd_notTwo c' (notTwo_four _ _)]
  obtain ⟨LJ₁, he₁, hv₁⟩ := h₁
  obtain ⟨LJ₂, he₂, hv₂⟩ := h₂
  rw [hchk] at hv₂
  have key : ∀ (y₁ y₂ : D1 n π NB F G M), y₁ ∈ L₁ → y₂ ∈ L₂ → NotTwo y₂ →
      H y₁ = Ks l → Function.update H (fwd (qTwo Rs Ys ms)) c' y₂ = Ks l → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ hyx hv₁' hv₂'
    by_contra hne
    rw [upd_notTwo c' hyx] at hv₂'
    exact hC ⟨y₁, hy₁, y₂, hy₂, hyx _ _ _, hne, hv₁'.trans hv₂'.symm⟩
  rcases hv₁ with ⟨hm₁, hh₁⟩ | ⟨i₁, b₁, K₁, hm₁, hh₁, hb₁, hd₁⟩ <;>
    rcases hv₂ with ⟨hm₂, hh₂⟩ | ⟨i₂, b₂, K₂, hm₂, hh₂, hb₂, hd₂⟩
  · have := key _ _ hm₁ hm₂ (notTwo_three _) hh₁ hh₂
    simp only [fwd, qThree, Sum.inl.injEq, Sum.inr.injEq] at this
    rw [← he₁, ← he₂]
    have h' := congrFun this k
    simp only [recB, recomp] at h'
    exact (Prod.mk.inj h').1
  · exact absurd (key _ _ hm₁ hm₂ (notTwo_kPt _ _) hh₁ hh₂) (by simp [fwd, kPt])
  · exact absurd (key _ _ hm₁ hm₂ (notTwo_three _) hh₁ hh₂) (by simp [fwd, kPt])
  · have hk := key _ _ hm₁ hm₂ (notTwo_kPt _ _) hh₁ hh₂
    simp only [kPt, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [secOf_upd] at hb₂
    have e₁' : e₁ = pub5 S (secOf H i₁ b₁ K₁ k).1 := by
      rw [← he₁]; have := congrFun hb₁ k; simp only [recB, recomp, batch5, ktOf] at this
      exact (Prod.mk.inj this).1
    have e₂' : e₂ = pub5 S (secOf H i₁ b₁ K₂ k).1 := by
      rw [← he₂]; have := congrFun hb₂ k; simp only [recB, recomp, batch5, ktOf] at this
      exact (Prod.mk.inj this).1
    by_cases hK : K₁ = K₂
    · rw [e₁', e₂', hK]
    · exfalso
      rw [e₁', e₂'] at hde
      have hd := pub5_inj_d S hinj hde
      simp only [secOf] at hd
      refine hC ⟨dePt i₁ b₁ K₁ k 0, hd₁ k 0, dePt i₁ b₁ K₂ k 0, hd₂ k 0,
        notTwo_dePt _ _ _ _ _ _ _ _, ?_, hd⟩
      simp [dePt, hK]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] hinj in
theorem gR5_congr (B : CL n G) (ρa ρb : Fin n → F)
    (h : ∀ l, (B l).isSome = true → ρa l = ρb l) : gR5 B ρa = gR5 B ρb := by
  unfold gR5
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hB : B l with _ | p
  · rfl
  · simp only [Option.elim_some]
    rw [h l (by simp [hB])]

/-- **The key lemma**: records of the same honest tuple with the same binding factor in the two
runs have the same list and the same challenge. -/
theorem key_same (H : D1 n π NB F G M → F) (Y : G) (Rs : G) (ms : M) (c' : F)
    (st₁ st₂ : St1 n π NB F G M) (L₁ L₂ : List (D1 n π NB F G M))
    (hI₁ : Inv1 S H Y st₁ L₁)
    (hI₂ : Inv1 S (Function.update H (fwd (qTwo Rs (Y + st₁.off.1 • S.g) ms)) c') Y st₂ L₂)
    (hYe : Y + st₂.off.1 • S.g = Y + st₁.off.1 • S.g)
    (hC : ¬ Coll2 H (fwd (qTwo Rs (Y + st₁.off.1 • S.g) ms)) L₁ L₂) (hB : ¬ BadB H L₁)
    (hW : ∀ q ∈ st₁.recs, ¬ (q.m = ms ∧ q.R = Rs)) :
    ∀ a ∈ st₁.recs, ∀ b ∈ st₂.recs, a.i = b.i → a.tag = b.tag → a.ρ = b.ρ →
      a.B = b.B ∧ a.c = b.c := by
  intro a ha b hb hi ht hρ
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, ha5, ha6, ha7, ha8, ⟨ρa, hva, hRa⟩, hca⟩ := hI₁.2 a ha
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hb5, hb6, hb7, hb8, ⟨ρb, hvb, hRb⟩, hcb⟩ := hI₂.2 b hb
  dsimp only at ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  have hsec : secT (Function.update H (fwd (qTwo Rs (Y + st₁.off.1 • S.g) ms)) c') b.i b.tag =
      secT H a.i a.tag := by
    unfold secT; rw [secOf_upd, hi, ht]
  -- the honest `b` is not `0`
  have hb0 : (secT H a.i a.tag).2.2.2 ≠ 0 := by
    intro h0
    exact hB ⟨a.i, a.tag.1, a.tag.2.1, a.tag.2.2, ha4 1, h0⟩
  -- the same binding hash
  have hhρ : a.hρ = b.hρ := by
    rw [ha8, hb8, hsec] at hρ
    exact mul_left_cancel₀ hb0 (add_left_cancel hρ)
  have hpt : (fwd (qRho a.m a.B) : D1 n π NB F G M) = fwd (qRho b.m b.B) := by
    by_contra hne
    refine hC ⟨_, ha7, _, hb7, notTwo_rho _ _ _ _ _, hne, ?_⟩
    rw [← ha6, hhρ, hb6, upd_notTwo c' (notTwo_rho _ _)]
  simp only [fwd, qRho, Sum.inl.injEq, Prod.mk.injEq] at hpt
  obtain ⟨hm, hB'⟩ := hpt
  refine ⟨hB', ?_⟩
  -- the same rows on the listed participants
  have hrow : ∀ l, (a.B l).isSome = true → a.row l = b.row l := by
    intro l hl
    by_cases hli : l = a.i
    · rw [hli, ha1, show a.i = b.i from hi, hb1, hsec, hi]
    · have hde : (a.row l).1 = (b.row l).1 := by
        obtain ⟨-, hra⟩ := ha5
        obtain ⟨-, hrb⟩ := hb5
        have h1 := hra l
        have h2 := hrb l
        rw [← hB'] at h2
        obtain ⟨de, hde⟩ := Option.isSome_iff_exists.mp hl
        rw [hde] at h1 h2
        simp only [Option.all_some, decide_eq_true_eq] at h1 h2
        have := h1.symm.trans h2
        exact (Prod.mk.inj this).1
      have hv1 := ha2 l hli
      have hv2 := hb2 l (by rw [← hi]; exact hli)
      rw [show b.tag = a.tag from ht.symm] at hv2
      exact row_same S hinj H Rs _ ms c' L₁ L₂ hC _ _ l _ _ hv1 hv2 hde
  -- the same group commitment
  have hR : a.R = b.R := by
    rw [hRa, hRb, ← hB', ← hi, ← hρ]
    refine gR5_congr _ _ _ fun l hl => ?_
    by_cases hli : l = a.i
    · rw [hli]; simp
    · rw [Function.update_of_ne hli, Function.update_of_ne hli]
      have e1 := hva l hli hl
      have e2 := hvb l (by rw [← hi]; exact hli) (by rw [← hB']; exact hl)
      rw [← hrow l hl, ← hhρ] at e2
      exact hinj (e1.trans e2.symm)
  -- the same challenge
  rw [hca, hcb, hYe, hR, ← hm]
  refine (Function.update_of_ne ?_ _ _).symm
  intro heq
  simp only [fwd, qTwo, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at heq
  exact hW a ha ⟨heq.2.2, hR.trans heq.1⟩

end key


end Frost.Fig5
