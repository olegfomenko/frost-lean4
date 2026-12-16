import Frost.Plain.Suf3.RedB

/-!
  # Plain FROST, TS-SUF-3: commitment collisions

  Two bad events of a game run, used when fewer than `t − 1` participants are corrupted:

  * `RColl`: two honest records on the same message with the same group commitment but different
    commitment lists. With an eagerly drawn random oracle its probability is at most `q² / |F|`
    (`rColl_le`, `q` the log length): at the later of the two lists' last binding points the
    collision is one affine equation in that point's fresh answer, whose coefficient `E ≠ 0` is a
    listed commitment (`collAt_le`, by resampling that answer).
  * `DupSig`: one honest participant answers the same request twice. That needs two of its pairs
    with the same commitments, so it implies a repeated nonce pair (`Dup`), of probability at most
    `n K² / |F|` over the uniform nonces (`dup_le`).

  Checked claims: `recNZ`, `collAt_le`, `rColl_collAt`, `rColl_le`, `unifPair_le`, `dup_le`,
  `dupSig_dup`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π K T : ℕ}

section defs

variable [DecidableEq G] [DecidableEq M]

/-- Two honest records with the same message and commitment but different lists. -/
def RColl (st : PSt n F G M) : Prop :=
  ∃ a ∈ st.recs, ∃ b ∈ st.recs, a.m = b.m ∧ a.R = b.R ∧ a.B ≠ b.B

/-- One honest participant answered the same request twice. -/
def DupSig (st : PSt n F G M) : Prop :=
  ∃ a ∈ st.recs, ∃ b ∈ st.recs, a.i = b.i ∧ a.j ≠ b.j ∧ a.m = b.m ∧ a.B = b.B

/-- A repeated nonce pair of one participant. -/
def Dup (ns : Fin n → Fin K → F × F) : Prop := ∃ i j j', j ≠ j' ∧ ns i j = ns i j'

/-- The collision at log positions `i < k`: the point at `k` is `H₁(ℓ, m, B)` with a non-zero
listed `E`, the point at `i` is `H₁(ℓ', m, B')` for another list `B'`, and the two lists give the
same group commitment. -/
def CollAt (H : PD n G M → F) (L : List (PD n G M)) (i k : ℕ) : Prop :=
  ∃ l l' m B B' P, L[i]? = some (.inl (l', m, B')) ∧ L[k]? = some (.inl (l, m, B)) ∧ B ≠ B' ∧
    B l = some P ∧ P.2 ≠ 0 ∧ groupR B (rhoOf H m B) = groupR B' (rhoOf H m B')

end defs

/-! ## Records have non-zero commitments -/

section nz

variable [DecidableEq G] [DecidableEq M] (e : Fin c ↪ Fin n)

omit [DecidableEq M] in
theorem recNZ_step (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (t : (PSp n π F G M).Domain)
    (st : PSt n F G M) (hI : ∀ r ∈ st.recs, NZ r.B) :
    ∀ r ∈ ((implP e (K := K) g H cp resp Y t).run st : Id _).2.recs, NZ r.B := by
  rcases t with x | q
  · exact hI
  · cases q with
    | prep i =>
      change ∀ r ∈ (prepH e (π := π) K cp st i).2.recs, NZ r.B
      unfold prepH; split_ifs <;> exact hI
    | setOff Δ δ =>
      change ∀ r ∈ (setOffH st Δ δ).recs, NZ r.B
      unfold setOffH; split_ifs <;> exact hI
    | sign i m B =>
      change ∀ r ∈ (signP e g H cp resp Y i m B st).2.recs, NZ r.B
      unfold signP
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact hI
      rw [ite_eq_right hc]
      cases hf : findPair cp st i B with
      | none => exact hI
      | some j =>
        simp only
        split_ifs with hnz
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hI r hr
          · simp only [List.mem_singleton] at hr; subst hr; exact hnz
        · exact hI

omit [DecidableEq M] in
/-- **Every honest record's list has non-zero commitments.** -/
theorem recNZ (g : G) (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (cp : Fin n → ℕ → G × G) (resp : Fin n → ℕ → CL n G → F → F → F → F) (cs : Fin n → F)
    (Y : G) (Ys : Fin n → G) :
    ∀ r ∈ (gameP e (K := K) g A ω H cp resp cs Y Ys).2.recs, NZ r.B := by
  classical
  exact sim_inv_id _ _ (fun t st hI => recNZ_step e g H cp resp Y t st hI) _ _ (by simp [PSt.init])

end nz

/-! ## The collision at fixed positions -/

section collAt

variable [DecidableEq G] [DecidableEq M] {σ α : Type}

theorem groupR_update_off (H : PD n G M → F) (x : PD n G M) (c' : F) (m : M) (B : CL n G)
    (hx : ∀ l, x ≠ .inl (l, m, B)) :
    groupR B (rhoOf (Function.update H x c') m B) = groupR B (rhoOf H m B) := by
  unfold rhoOf
  congr 1
  exact List.map_congr_left fun l _ => by
    split_ifs
    · rw [Function.update_of_ne (fun h => hx l h.symm)]
    · rfl

variable [Fintype G] [Fintype M] [SampleableType F] [Fintype F]

/-- **A collision at fixed positions `i < k` has probability at most `1/|F|`.** -/
theorem collAt_le (S : ProbComp σ) (oa : σ → OracleComp (PH n F G M) α) (i k : ℕ)
    (hik : i < k) :
    Pr{let s ← S; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      CollAt H (logH H (oa s)) i k] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have e := resample_evalDistEq' S oa k (fun s H =>
    (pure (CollAt H (logH H (oa s)) i k) : ProbComp Prop))
  have := e.prEvent_eq (fun x => x)
  simp only [id_map'] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [← this]
  -- the value the resampled answer must take
  let gF : (σ × (PD n G M → F)) → Option F := fun z =>
    match (logH z.2 (oa z.1))[k]?, (logH z.2 (oa z.1))[i]? with
    | some (.inl (l, m, B)), some (.inl (_, _, B')) =>
      match B l with
      | some P =>
        if h : ∃ v : F, v • P.2 = groupR B' (rhoOf z.2 m B') - groupR B (rhoOf z.2 m B) +
            z.2 (.inl (l, m, B)) • P.2 then some h.choose else none
      | none => none
    | _, _ => none
  have h2 := prEvent_some_eq_uniform_le (pairS (D := PD n G M) (F := F) S) gF
  simp only [pairS, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h2
  refine le_trans ?_ h2
  have hm := prEvent_mono (S >>= fun s => ($ᵗ (PD n G M → F) : ProbComp _) >>= fun H =>
      ($ᵗ F : ProbComp F) >>= fun c => pure (s, H, c))
    (fun w => CollAt (rs (oa w.1) k w.2.1 w.2.2) (logH (rs (oa w.1) k w.2.1 w.2.2) (oa w.1)) i k)
    (fun w => gF (w.1, w.2.1) = some w.2.2) (fun w hw => ?_)
  · simp only [map_bind, map_pure] at hm
    exact hm
  obtain ⟨s, H, cc⟩ := w
  obtain ⟨l, l', m, B, B', P, hi, hk, hBB, hBl, hP, heq⟩ := hw
  simp only at hi hk heq ⊢
  cases hk0 : (logH H (oa s))[k]? with
  | none => rw [rs_of_none _ hk0, hk0] at hk; exact absurd hk (by simp)
  | some x =>
    rw [rs_of_some _ hk0] at hi hk heq
    rw [logH_update_prefix _ hk0 cc k le_rfl, hk0] at hk
    rw [logH_update_prefix _ hk0 cc i hik.le] at hi
    obtain rfl := (Option.some.inj hk).symm
    -- the equation in the resampled world
    have h1 := groupR_update H l m B cc P hBl
    have h2' := groupR_update_off H (.inl (l, m, B)) cc m B' (fun l'' h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hBB h.2.2)
    rw [h2'] at heq
    have hv : cc • P.2 = groupR B' (rhoOf H m B') - groupR B (rhoOf H m B) +
        H (.inl (l, m, B)) • P.2 := by
      rw [← heq]
      have : groupR B (rhoOf (Function.update H (.inl (l, m, B)) cc) m B) =
          groupR B (rhoOf H m B) - (H (.inl (l, m, B)) - cc) • P.2 := by rw [← h1]; abel
      rw [this, sub_smul]; abel
    simp only [gF, hk0, hi, hBl]
    have hex : ∃ v : F, v • P.2 = groupR B' (rhoOf H m B') - groupR B (rhoOf H m B) +
        H (.inl (l, m, B)) • P.2 := ⟨cc, hv⟩
    rw [dite_eq_left hex]
    congr 1
    exact smul_left_injective F hP (hex.choose_spec.trans hv.symm)

/-- Collisions at some pair of positions below `q`. -/
theorem collAt_sum_le (S : ProbComp σ) (oa : σ → OracleComp (PH n F G M) α) (q : ℕ) :
    Pr{let s ← S; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      ∃ p ∈ (Finset.range q ×ˢ Finset.range q).filter (fun p : ℕ × ℕ => p.1 < p.2),
        CollAt H (logH H (oa s)) p.1 p.2] ≤ (q ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  set T' := (Finset.range q ×ˢ Finset.range q).filter (fun p : ℕ × ℕ => p.1 < p.2)
  rw [pr2_eq]
  refine (prEvent_exists_finset_le T' (pairS S) _).trans ?_
  have hT : (T'.card : ℝ≥0∞) ≤ (q ^ 2 : ℝ≥0∞) := by
    have : T'.card ≤ q ^ 2 := by
      calc T'.card ≤ (Finset.range q ×ˢ Finset.range q).card := Finset.card_filter_le _ _
        _ = q ^ 2 := by simp [sq]
    exact_mod_cast this
  calc ∑ p ∈ T', Pr{let z ← pairS S}[CollAt z.2 (logH z.2 (oa z.1)) p.1 p.2]
      ≤ ∑ _p ∈ T', (Fintype.card F : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : p.1 < p.2 := by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T'] at hp
          exact hp.2
        have := collAt_le S oa p.1 p.2 hp2
        rw [pr2_eq] at this
        exact this
    _ = T'.card * (Fintype.card F : ℝ≥0∞)⁻¹ := by simp
    _ ≤ _ := mul_le_mul' hT le_rfl

end collAt

/-! ## A commitment collision of a game run is a collision at some positions -/

section run

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

omit [DecidableEq M] [AddCommGroup G] [DecidableEq G] in
/-- A listed point of a list, found in a nodup log. -/
theorem exists_pos {L : List (PD n G M)} {x : PD n G M} (hx : x ∈ L) :
    ∃ p < L.length, L[p]? = some x := by
  obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hx
  exact ⟨p, hp, List.getElem?_eq_some_iff.mpr ⟨hp, hpx⟩⟩

/-- **A commitment collision of the real run is a collision at some positions** of its log. -/
theorem rColl_collAt (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F)
    (hc : RColl (outH H (oaGame S e A ω sh Y ns)).st) :
    ∃ p ∈ (Finset.range (logH H (oaGame S e A ω sh Y ns)).length ×ˢ
        Finset.range (logH H (oaGame S e A ω sh Y ns)).length).filter
        (fun p : ℕ × ℕ => p.1 < p.2),
      CollAt H (logH H (oaGame S e A ω sh Y ns)) p.1 p.2 := by
  classical
  set L := logH H (oaGame S e A ω sh Y ns) with hL
  set st := (outH H (oaGame S e A ω sh Y ns)).st with hst
  have hout : outH H (oaGame S e A ω sh Y ns) = resP S.g H Y (gameP e (K := K) S.g A ω H
      (cpair S ns) (respR S ns sh) (corrupt e sh) Y (fun i => sh i • S.g)) :=
          oaGame_out S e _ _ _ _ _ _
  have hstE : st = (gameP e (K := K) S.g A ω H (cpair S ns) (respR S ns sh) (corrupt e sh) Y
      (fun i => sh i • S.g)).2 := by rw [hst, hout]; rfl
  have hI := gameP_recInv e (K := K) S.g A ω H (cpair S ns) (respR S ns sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  have hNZ := recNZ e (K := K) S.g A ω H (cpair S ns) (respR S ns sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  rw [← hstE] at hI hNZ
  obtain ⟨-, -, -, -, hr⟩ := hI
  have hlog := oaGame_loggedAll S e A ω sh Y ns H
  rw [← hst] at hlog
  obtain ⟨a, ha, b, hb, hm, hR, hB⟩ := hc
  -- a position of a point of each list
  have hsa : (a.B a.i).isSome := by rw [(hr a ha).2.2.1]; rfl
  have hsb : (b.B b.i).isSome := by rw [(hr b hb).2.2.1]; rfl
  obtain ⟨ka, hka1, hla'⟩ := exists_pos (hlog a ha a.i hsa)
  obtain ⟨kb, hkb1, hlb'⟩ := exists_pos (hlog b hb b.i hsb)
  have hRa := (hr a ha).2.2.2.2.1
  have hRb := (hr b hb).2.2.2.2.1
  have hne : ka ≠ kb := by
    intro h
    rw [h] at hla'
    rw [hla'] at hlb'
    simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hlb'
    exact hB hlb'.2.2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · -- `b`'s point is later
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hsb
    refine ⟨(ka, kb), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hka1,
      Finset.mem_range.2 hkb1⟩, h⟩, b.i, a.i, b.m, b.B, a.B, P, ?_, hlb',
      fun h' => hB h'.symm, hP, ?_, ?_⟩
    · rw [hla', hm]
    · have := hNZ b hb b.i
      rw [hP] at this
      simp only [okC, decide_eq_true_eq] at this
      exact this.2
    · rw [← hRb, ← hR, hRa, hm]
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hsa
    refine ⟨(kb, ka), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hkb1,
      Finset.mem_range.2 hka1⟩, h⟩, a.i, b.i, a.m, a.B, b.B, P, ?_, hla', hB, hP, ?_,
      ?_⟩
    · rw [hlb', ← hm]
    · have := hNZ a ha a.i
      rw [hP] at this
      simp only [okC, decide_eq_true_eq] at this
      exact this.2
    · rw [← hRa, hR, hRb, hm]

variable [Fintype G] [Fintype M] [SampleableType F] [Fintype F]

/-- **Commitment collisions are rare**: at most `q² / |F|` for runs logging at most `q` points. -/
theorem rColl_le (A : PForger n π F G M) (q : ℕ)
    (hq : ∀ s H, (logH H (oaSC (T := T) (K := K) S e A s)).length ≤ q) :
    Pr{let s ← secSC (T := T) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      RColl (outH H (oaSC S e A s)).st] ≤ (q ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (collAt_sum_le (secSC (T := T) (K := K) A) (oaSC S e A) q)
  rw [pr2_eq, pr2_eq]
  refine prEvent_mono (pairS _) _ _ fun z hz => ?_
  obtain ⟨p, hp, hcol⟩ := rColl_collAt S e A z.1.2 (shOf S z.1.1.1) (z.1.1.1 0 • S.g) z.1.1.2 z.2 hz
  refine ⟨p, ?_, hcol⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  have := hq z.1 z.2
  unfold oaSC at this
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

end run

/-! ## Repeated nonce pairs -/

section dup

/-- **Two fixed entries of a uniform nonce table agree with probability at most `1/|F|`.** -/
theorem unifPair_le [SampleableType F] [Fintype F] (i : Fin n) {j j' : Fin K}
    (hjj : j ≠ j') :
    Pr{let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)}[ns i j = ns i j'] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  classical
  rw [SampleableType.prEvent_uniformSample]
  set P : Finset (Fin n → Fin K → F × F) := Finset.univ.filter fun ns => ns i j = ns i j'
  -- an injection `P × F → all`
  let φ : {ns // ns ∈ P} × F → (Fin n → Fin K → F × F) := fun w =>
    Function.update w.1.1 i (Function.update (w.1.1 i) j' (w.1.1 i j' + (w.2, 0)))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨ns₁, h₁⟩, t₁⟩ ⟨⟨ns₂, h₂⟩, t₂⟩ heq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hj := congrFun (congrFun heq i) j
    have hj' := congrFun (congrFun heq i) j'
    simp only [φ, Function.update_self, Function.update_of_ne hjj] at hj hj'
    rw [← h₁, ← h₂, hj] at hj'
    have ht : t₁ = t₂ := by
      have := congrArg Prod.fst (add_left_cancel hj')
      simpa using this
    subst ht
    have hns : ns₁ = ns₂ := by
      funext a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = j'
        · subst hb; rw [← h₁, ← h₂]; exact hj
        · have := congrFun (congrFun heq a) b
          simp only [φ, Function.update_self, Function.update_of_ne hb] at this
          exact this
      · have := congrFun (congrFun heq a) b
        simp only [φ, Function.update_of_ne ha] at this
        exact this
    subst hns
    rfl
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_coe] at hcard
  have hF : (0 : ℝ≥0∞) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ENNReal.div_le_of_le_mul ?_
  calc (P.card : ℝ≥0∞) = P.card * Fintype.card F * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hF.ne' (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ Fintype.card (Fin n → Fin K → F × F) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        gcongr; exact_mod_cast hcard
    _ = _ := mul_comm _ _

/-- **Repeated nonce pairs are rare**: at most `n K² / |F|`. -/
theorem dup_le [SampleableType F] [Fintype F] :
    Pr{let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)}[Dup ns] ≤
      ((n * K ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  classical
  set T' : Finset (Fin n × Fin K × Fin K) := Finset.univ.filter fun p => p.2.1 ≠ p.2.2
  refine (prEvent_mono ($ᵗ (Fin n → Fin K → F × F) : ProbComp _) (fun ns => Dup ns)
    (fun ns => ∃ p ∈ T', ns p.1 p.2.1 = ns p.1 p.2.2) fun ns hd => ?_).trans
    ((prEvent_exists_finset_le T' _ _).trans ?_)
  · obtain ⟨i, j, j', hne, h⟩ := hd
    exact ⟨(i, j, j'), by simp [T', hne], h⟩
  calc ∑ p ∈ T', Pr{let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)}[
        ns p.1 p.2.1 = ns p.1 p.2.2]
      ≤ ∑ _p ∈ T', (Fintype.card F : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun p hp =>
        unifPair_le p.1
            (by simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, T'] at hp; exact hp)
    _ = T'.card * (Fintype.card F : ℝ≥0∞)⁻¹ := by simp
    _ ≤ _ := by
        gcongr
        have : T'.card ≤ n * K ^ 2 := by
          calc T'.card ≤ (Finset.univ : Finset (Fin n × Fin K × Fin K)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = n * K ^ 2 := by simp [sq]
        exact_mod_cast this

/-- A participant answering one request twice needs a repeated nonce pair. -/
theorem dupSig_dup (S : Setup n F G Ctx)
    (e : Fin c ↪ Fin n) (hinj : Function.Injective (· • S.g : F → G)) (g' : G)
    (H : PD n G M → F) (ns : Fin n → Fin K → F × F)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (st : PSt n F G M)
    (hI : RecInv e (K := K) g' H (cpair S ns) resp Y st) (hd : DupSig st) : Dup ns := by
  classical
  obtain ⟨hK, hu, -, -, hr⟩ := hI
  obtain ⟨a, ha, b, hb, hi, hj, -, hB⟩ := hd
  have hBa := (hr a ha).2.2.1
  have hBb := (hr b hb).2.2.1
  have haK : a.j < K := lt_of_lt_of_le (hu _ (hr a ha).1) (hK _)
  have hbK : b.j < K := lt_of_lt_of_le (hu _ (hr b hb).1) (hK _)
  rw [hB, hi] at hBa
  rw [hBa] at hBb
  have hc := Option.some.inj hBb
  unfold cpair nonce at hc
  rw [dite_eq_left haK, dite_eq_left hbK] at hc
  simp only [Prod.mk.injEq] at hc
  refine ⟨b.i, ⟨a.j, haK⟩, ⟨b.j, hbK⟩, fun h => hj (congrArg Fin.val h), ?_⟩
  exact Prod.ext (hinj hc.1) (hinj hc.2)

end dup

end Frost.Plain
