import Frost.Fig5.Good

/-!
  # FROST-Interactive, exact Fig. 5: solving and counting

  For records whose responses are `d + e ρ + λ (s + δ) c` with the nonces read at their positions,
  `solve5P_eq`: the solving of every position `t < Lc` gives `xs (t + 1)`. `card_le5`: if records of
  the same tuple with the same `ρ` have the same list and challenge, the reduction's distinct
  discrete-log queries are at most `Lc`.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  {Lc : ℕ}

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem findR5_spec {L : List (Rec1 n π NB F G M)} {i : Fin n}
    {t : Fin NB × (Fin n → F) × Fin π} {a : Rec1 n π NB F G M} (h : findR5 L i t = some a) :
    a ∈ L ∧ a.i = i ∧ a.tag = t := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨hm, hp⟩

omit [DecidableEq G] [Field F] [AddCommGroup G] [Module F G] [DecidableEq M] in
theorem findR5_of_mem {L : List (Rec1 n π NB F G M)}
    (hnd : (L.map fun r => (r.i, r.tag)).Nodup) {r : Rec1 n π NB F G M} (hr : r ∈ L) :
    findR5 L r.i r.tag = some r := by
  unfold findR5
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : Rec1 n π NB F G M => decide (x.i = r.i ∧ x.tag = r.tag)) |>.mpr
      ⟨r, hr, by simp⟩)
  have h1 := List.mem_of_find?_eq_some hr'
  have h2 : (r'.i, r'.tag) = (r.i, r.tag) := by
    have := List.find?_some hr'
    simp only [decide_eq_true_eq] at this
    rw [this.1, this.2]
  rw [hr', List.inj_on_of_nodup_map hnd h1 hr h2]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem xsAt_eq (xs : Fin (Lc + 1) → F) {t : ℕ} (ht : t < Lc) :
    xsAt xs t = xs ⟨t + 1, by omega⟩ := by
  unfold xsAt; rw [dite_eq_left (by omega)]

section solve

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)
  (hinj : Function.Injective (· • S.g : F → G))
include hinj

omit [DecidableEq M] [DecidableEq F] [DecidableEq G] in
theorem dlog_chalAt (t : ℕ) : dlogOf S.g (chalAt (fun i => xs i • S.g) t) = xsAt xs t := by
  rw [chalAt_smul, dlogOf_smul hinj]

omit [DecidableEq M] in
/-- **Every position is solved**, when the records' responses are those of the nonces at their
positions. -/
theorem solve5P_eq (Hde : DEp n π NB F → F) (L₁ L₂ : List (Rec1 n π NB F G M))
    (ss : PS n π NB F) (hP : PosI Lc ss)
    (hH : ∀ p t, ss.1 p = some t → Hde p = xsAt xs t)
    (hz : ∀ r ∈ L₁ ++ L₂, r.z = Hde (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0) +
      Hde (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1) * r.ρ +
        lam5 S r.B r.i * (shareF S e (xs 0) σ r.i + r.δ) * r.c)
    (hc : ∀ r ∈ L₁ ++ L₂, ∀ c, (ss.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)).isSome = true)
    {t : ℕ} (ht : t < Lc) :
    solve5P S e Kf xs σ (xs 0) L₁ L₂ ss.2.2 (fun p => (ss.1 p).getD 0) t =
        xs ⟨t + 1, by omega⟩ := by
  classical
  have hw : ∀ r ∈ L₁ ++ L₂, wOf5 S e σ (xs 0) r = Hde (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0) +
      Hde (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1) * r.ρ := by
    intro r hr; unfold wOf5; rw [hz r hr]; ring
  have hE : ∀ r ∈ L₁ ++ L₂, dlogOf S.g (chalAt (fun i => xs i • S.g)
      ((ss.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1)).getD 0)) =
        Hde (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1) := by
    intro r hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc r hr 1)
    rw [hv, Option.getD_some, dlog_chalAt S xs hinj, hH _ _ hv]
  unfold solve5P solve5
  rcases hl : ss.2.2[t]? with _ | ⟨i, b, K, k, c⟩
  · simp only
    rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
      dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_pure]
    rw [dlog_chalAt S xs hinj, xsAt_eq xs ht]
  · have hpos : ss.1 (i, b, K, k, c) = some t := (hP.2.2 _ t).mpr hl
    have hval : Hde (i, b, K, k, c) = xs ⟨t + 1, by omega⟩ := by rw [hH _ _ hpos, xsAt_eq xs ht]
    simp only
    rcases ha : findR5 L₁ i (b, K, k) with _ | a <;> rcases hb : findR5 L₂ i (b, K, k) with _ | r
    · simp only
      rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
        dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_pure]
      rw [dlog_chalAt S xs hinj, xsAt_eq xs ht]
    · obtain ⟨hr, hri, hrt⟩ := findR5_spec hb
      have hr' : r ∈ L₁ ++ L₂ := List.mem_append_right _ hr
      simp only [evalKD_dl_bind, evalKD_pure]
      have e1 := hE r hr'
      have e2 := hw r hr'
      rw [hri, hrt] at e1 e2
      rw [e1]
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, ite_true]
        rw [e2, ← hval]; simp only [Fin.zero_eta]; ring
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
        rw [← hval]; rfl
    · obtain ⟨ha', hai, hat⟩ := findR5_spec ha
      have ha'' : a ∈ L₁ ++ L₂ := List.mem_append_left _ ha'
      simp only [evalKD_dl_bind, evalKD_pure]
      have e1 := hE a ha''
      have e2 := hw a ha''
      rw [hai, hat] at e1 e2
      rw [e1]
      fin_cases c
      · simp only [Fin.zero_eta, Fin.isValue, ite_true]
        rw [e2, ← hval]; simp only [Fin.zero_eta]; ring
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
        rw [← hval]; rfl
    · obtain ⟨ha', hai, hat⟩ := findR5_spec ha
      obtain ⟨hr, hri, hrt⟩ := findR5_spec hb
      have ha'' : a ∈ L₁ ++ L₂ := List.mem_append_left _ ha'
      have hr' : r ∈ L₁ ++ L₂ := List.mem_append_right _ hr
      have ea := hw a ha''
      have er := hw r hr'
      rw [hai, hat] at ea
      rw [hri, hrt] at er
      simp only
      by_cases hρ : a.ρ ≠ r.ρ
      · rw [ite_eq_left hρ, evalKD_pure]
        simp only
        have hρ' : a.ρ - r.ρ ≠ 0 := sub_ne_zero.mpr hρ
        have hee : (wOf5 S e σ (xs 0) a - wOf5 S e σ (xs 0) r) / (a.ρ - r.ρ) =
            Hde (i, b, K, k, 1) := by
          rw [ea, er, div_eq_iff hρ']; ring
        fin_cases c
        · simp only [Fin.zero_eta, Fin.isValue, ite_true]
          rw [hee, ea, ← hval]; simp only [Fin.zero_eta]; ring
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
          rw [hee, ← hval]; rfl
      · rw [ite_eq_right hρ]
        simp only [evalKD_dl_bind, evalKD_pure]
        have e1 := hE a ha''
        rw [hai, hat] at e1
        rw [e1]
        fin_cases c
        · simp only [Fin.zero_eta, Fin.isValue, ite_true]
          rw [ea, ← hval]; simp only [Fin.zero_eta]; ring
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
          rw [← hval]; rfl

end solve

/-! ## Counting -/

section count

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)

/-- The response point of a record, with positions `pos`. -/
noncomputable def ptP (pos : DEp n π NB F → ℕ) (r : Rec1 n π NB F G M) : G :=
  ptR S e (fun i => xs i • S.g) σ r.i
      (chalAt (fun i => xs i • S.g) (pos (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0)))
    (chalAt (fun i => xs i • S.g) (pos (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1))) r.B r.ρ r.c

/-- The point charged to position `t`. -/
noncomputable def chg (L₁ L₂ : List (Rec1 n π NB F G M)) (log : List (DEp n π NB F))
    (pos : DEp n π NB F → ℕ) (t : ℕ) : G :=
  match log[t]? with
  | none => chalAt (fun i => xs i • S.g) t
  | some (i, b, K, k, c) =>
    match findR5 L₁ i (b, K, k), findR5 L₂ i (b, K, k) with
    | none, none => chalAt (fun i => xs i • S.g) t
    | some a, some r => if c = 0 then ptP S e xs σ pos a else
        if a.ρ ≠ r.ρ then ptP S e xs σ pos r else chalAt (fun i => xs i • S.g) t
    | some a, none => if c = 0 then ptP S e xs σ pos a else chalAt (fun i => xs i • S.g) t
    | none, some r => if c = 0 then ptP S e xs σ pos r else chalAt (fun i => xs i • S.g) t

omit [DecidableEq M] in
/-- **At most `Lc` distinct queries.** -/
theorem card_le5 (y : F) (L₁ L₂ : List (Rec1 n π NB F G M)) (ss : PS n π NB F)
    (hP : PosI Lc ss)
    (hnd₁ : (L₁.map fun r => (r.i, r.tag)).Nodup) (hnd₂ : (L₂.map fun r => (r.i, r.tag)).Nodup)
    (hc : ∀ r ∈ L₁ ++ L₂, ∀ c, (ss.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)).isSome = true)
    (hsame : ∀ a ∈ L₁, ∀ b ∈ L₂, a.i = b.i → a.tag = b.tag → a.ρ = b.ρ → a.B = b.B ∧ a.c = b.c) :
    (∅ ∪ (L₁.map (ptP S e xs σ fun p => (ss.1 p).getD 0)).toFinset ∪
      (L₂.map (ptP S e xs σ fun p => (ss.1 p).getD 0)).toFinset ∪
      (List.range Lc).toFinset.biUnion fun t =>
        comp5 S e Kf xs σ y L₁ L₂ ss.2.2 (fun p => (ss.1 p).getD 0) t).card ≤ Lc := by
  classical
  set pos : DEp n π NB F → ℕ := fun p => (ss.1 p).getD 0 with hpos
  set φ := chg S e xs σ L₁ L₂ ss.2.2 pos with hφ
  -- positions of cached points
  have hcp : ∀ r ∈ L₁ ++ L₂, ∀ c, ss.2.2[pos (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)]? =
      some (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c) ∧ pos (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c) <
          Lc := by
    intro r hr c
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc r hr c)
    have hl := (hP.2.2 _ v).mp hv
    have hv' : pos (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c) = v := by rw [hpos]; simp [hv]
    rw [hv']
    exact ⟨hl, lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hl).1 hP.1⟩
  have himg : ∀ t, t < Lc → φ t ∈ (List.range Lc).toFinset.image φ := fun t ht =>
    Finset.mem_image_of_mem _ (by simp [ht])
  refine le_trans (Finset.card_le_card (t := (List.range Lc).toFinset.image φ) ?_)
    (Finset.card_image_le.trans ((List.toFinset_card_le _).trans (by simp)))
  intro P hP'
  simp only [Finset.empty_union, Finset.mem_union, List.mem_toFinset, List.mem_map,
    Finset.mem_biUnion, List.mem_range] at hP'
  rcases hP' with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨t, ht, hPt⟩
  · -- a record of the first run: its `d` position
    have ha' : a ∈ L₁ ++ L₂ := List.mem_append_left _ ha
    obtain ⟨hl, hlt⟩ := hcp a ha' 0
    have := himg _ hlt
    convert this using 1
    rw [hφ]
    unfold chg
    rw [hl]
    simp only
    rw [findR5_of_mem hnd₁ ha]
    rcases findR5 L₂ a.i a.tag with _ | r <;> simp
  · have hb' : b ∈ L₁ ++ L₂ := List.mem_append_right _ hb
    rcases ha : findR5 L₁ b.i b.tag with _ | a
    · obtain ⟨hl, hlt⟩ := hcp b hb' 0
      have := himg _ hlt
      convert this using 1
      rw [hφ]; unfold chg; rw [hl]; simp only; rw [ha, findR5_of_mem hnd₂ hb]; simp
    · obtain ⟨ha1, hai, hat⟩ := findR5_spec ha
      by_cases hρ : a.ρ = b.ρ
      · obtain ⟨hB, hcc⟩ := hsame a ha1 b hb hai hat hρ
        have hpt : ptP S e xs σ pos a = ptP S e xs σ pos b := by
          unfold ptP; rw [hai, hat, hB, hcc, hρ]
        obtain ⟨hl, hlt⟩ := hcp b hb' 0
        have := himg _ hlt
        convert this using 1
        rw [hφ]; unfold chg; rw [hl]; simp only; rw [ha, findR5_of_mem hnd₂ hb]; simp [hpt]
      · obtain ⟨hl, hlt⟩ := hcp b hb' 1
        have := himg _ hlt
        convert this using 1
        rw [hφ]; unfold chg; rw [hl]; simp only; rw [ha, findR5_of_mem hnd₂ hb]; simp [hρ]
  · -- the solving's queries
    have hE : ∀ (i : Fin n) (b : Fin NB) (K : Fin n → F) (k : Fin π) (r : Rec1 n π NB F G M),
        r ∈ L₁ ++ L₂ → r.i = i → r.tag = (b, K, k) →
        ss.2.2[pos (i, b, K, k, 1)]? = some (i, b, K, k, 1) ∧ pos (i, b, K, k, 1) < Lc := by
      intro i b K k r hr hri hrt
      have := hcp r hr 1
      rw [hri, hrt] at this
      exact this
    unfold comp5 solve5 at hPt
    rcases hl : ss.2.2[t]? with _ | ⟨i, b, K, k, c⟩
    · rw [hl] at hPt
      simp only at hPt
      rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
        dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_pure] at hPt
      simp only [Finset.insert_empty, Finset.mem_singleton] at hPt
      subst hPt
      convert himg t ht using 1
      rw [hφ]; unfold chg; rw [hl]
    · rw [hl] at hPt
      simp only at hPt
      rcases ha : findR5 L₁ i (b, K, k) with _ | a <;>
          rcases hb : findR5 L₂ i (b, K, k) with _ | r <;>
        rw [ha, hb] at hPt <;> simp only at hPt
      · rw [show dlD (D := Oth n π NB F G M) (F := F) (chalAt (fun i => xs i • S.g) t) =
          dlD _ >>= pure from (bind_pure _).symm, evalKD_dl_bind, evalKD_pure] at hPt
        simp only [Finset.insert_empty, Finset.mem_singleton] at hPt
        subst hPt
        convert himg t ht using 1
        rw [hφ]; unfold chg; rw [hl]; simp only; rw [ha, hb]
      · obtain ⟨hr, hri, hrt⟩ := findR5_spec hb
        obtain ⟨hl1, hlt1⟩ := hE i b K k r (List.mem_append_right _ hr) hri hrt
        simp only [evalKD_dl_bind, evalKD_pure, Finset.insert_empty, Finset.mem_singleton] at hPt
        subst hPt
        convert himg _ hlt1 using 1
        rw [hφ]; unfold chg; rw [hl1]; simp only; rw [ha, hb]; simp
      · obtain ⟨ha1, hai, hat⟩ := findR5_spec ha
        obtain ⟨hl1, hlt1⟩ := hE i b K k a (List.mem_append_left _ ha1) hai hat
        simp only [evalKD_dl_bind, evalKD_pure, Finset.insert_empty, Finset.mem_singleton] at hPt
        subst hPt
        convert himg _ hlt1 using 1
        rw [hφ]; unfold chg; rw [hl1]; simp only; rw [ha, hb]; simp
      · obtain ⟨ha1, hai, hat⟩ := findR5_spec ha
        obtain ⟨hl1, hlt1⟩ := hE i b K k a (List.mem_append_left _ ha1) hai hat
        by_cases hρ : a.ρ ≠ r.ρ
        · rw [ite_eq_left hρ, evalKD_pure] at hPt; simp at hPt
        · rw [ite_eq_right hρ] at hPt
          simp only [evalKD_dl_bind, evalKD_pure, Finset.insert_empty, Finset.mem_singleton] at hPt
          subst hPt
          convert himg _ hlt1 using 1
          rw [hφ]; unfold chg; rw [hl1]; simp only; rw [ha, hb]; simp [hρ]

end count

/-! ## Along a run -/

omit [DecidableEq M] in
/-- `Cached` is kept along a run: if every record's nonce points have positions in `(st, ss)`,
they do after a run with positions of `oa` against the hybrid handler `game1` (shares
`shareF S e (xs 0) σ`, key `xs 0 • S.g`). The run version of `cached_step`. -/
theorem cached_run (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F) {α : Type}
    (oa : OracleComp (S5 n π F G M) α) :
    ∀ (st : St1 n π NB F G M) (ss : PS n π NB F), Cached ((st, ss) : RSt n π NB F G M) →
      Cached (((runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ)
          (xs 0 • S.g)) oa).run st) ss).1.2,
        (runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
          oa).run st) ss).2) : RSt n π NB F G M) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro st ss h; exact h
  | query_bind t k ih =>
    intro st ss h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [runPos_bind]
    exact ih _ _ _ (cached_step S e Kf xs σ t st ss h)

end Frost.Fig5
