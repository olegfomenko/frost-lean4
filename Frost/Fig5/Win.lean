import Frost.Fig5.Solve

/-!
  # FROST-Interactive, exact Fig. 5: the reduction wins on the good event

  `outB5_good`: if the hybrid run makes at most `qd` nonce queries, `2 qd ≤ Lc`, and the good event
  holds for `hR` (the oracle function of the reduction's two runs), the reduction outputs every
  challenge's logarithm with at most `Lc` distinct discrete-log queries.
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  {Lc : ℕ}

theorem outB5_eq (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)
    (A : Forger5 n π F G M) (ω : A.Tape) (c' : F) :
    outB5 S e Kf xs σ A ω c' =
      (assemble5 ((((run₁ S e Kf xs σ A ω).1.1.2.2 - (run₂ S e Kf xs σ A ω c').1.1.2.2) /
          (Kf (xR S e Kf xs σ A ω) - c')) - (run₁ S e Kf xs σ A ω).1.2.off.1) fun t =>
        ((List.range Lc).map fun t => solve5P S e Kf xs σ
          ((((run₁ S e Kf xs σ A ω).1.1.2.2 - (run₂ S e Kf xs σ A ω c').1.1.2.2) /
            (Kf (xR S e Kf xs σ A ω) - c')) - (run₁ S e Kf xs σ A ω).1.2.off.1)
          (run₁ S e Kf xs σ A ω).1.2.recs (run₂ S e Kf xs σ A ω c').1.2.recs
          (run₂ S e Kf xs σ A ω c').2.2.2
              (fun p => ((run₂ S e Kf xs σ A ω c').2.1 p).getD 0) t).getD t 0,
        ∅ ∪ ptsR S e (fun i => xs i • S.g) σ
            ((run₁ S e Kf xs σ A ω).1.2, (run₁ S e Kf xs σ A ω).2) ∪
          ptsR S e (fun i => xs i • S.g) σ ((run₂ S e Kf xs σ A ω c').1.2,
            (run₂ S e Kf xs σ A ω c').2) ∪
          (List.range Lc).toFinset.biUnion fun t => comp5 S e Kf xs σ
            ((((run₁ S e Kf xs σ A ω).1.1.2.2 - (run₂ S e Kf xs σ A ω c').1.1.2.2) /
              (Kf (xR S e Kf xs σ A ω) - c')) - (run₁ S e Kf xs σ A ω).1.2.off.1)
            (run₁ S e Kf xs σ A ω).1.2.recs (run₂ S e Kf xs σ A ω c').1.2.recs
            (run₂ S e Kf xs σ A ω c').2.2.2
                (fun p => ((run₂ S e Kf xs σ A ω c').2.1 p).getD 0) t) :=
  rfl

/-- **On the good event the reduction wins.** -/
theorem outB5_good (hinj : Function.Injective (· • S.g : F → G)) (A : Forger5 n π F G M)
    (ω : A.Tape) (xs : Fin (Lc + 1) → F) (σ : Fin d → F) (Kf : Oth n π NB F G M → F) (c' : F)
    {qd : ℕ} (hqd : ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
        (mainR S e xs σ A ω)).run St1.init).IsQueryBoundP (fun t => t.isRight = true) qd)
    (hL : 2 * qd ≤ Lc)
    (hG : Good5 S e (NB := NB) A ω xs σ (hR S e Kf xs σ A ω c') c') :
    (outB5 S e Kf xs σ A ω c').1 = xs ∧ (outB5 S e Kf xs σ A ω c').2.card ≤ Lc := by
  set H := hR S e Kf xs σ A ω c' with hH
  set x := xR S e Kf xs σ A ω with hx
  set H' := Function.update H (.inl x) c' with hH'
  set sh := shareF S e (xs 0) σ with hsh
  set Y : G := xs 0 • S.g with hY
  set r₁ := run₁ S e Kf xs σ A ω with hr₁
  set r₂ := run₂ S e Kf xs σ A ω c' with hr₂
  rw [outB5_eq]
  rw [← hr₁, ← hr₂, ← hx]
  obtain ⟨hF, hC, hB₁⟩ := hG
  have ho₁ := outH_oaG₁ S e A ω xs σ Kf c'
  have ht := tgt_oaG S e A ω xs σ Kf c'
  have ho₂ := outH_oaG₂ S e A ω xs σ Kf c'
  rw [← hH, ← hr₁] at ho₁
  rw [← hH] at ht
  rw [← hH, ← hx, ← hr₂] at ho₂
  obtain ⟨hW1, hT, hW2, hne⟩ := hF
  rw [ht, ho₁] at hW1
  rw [ht] at hT hW2 hne
  rw [← hH'] at hT hW2
  rw [ho₂] at hT hW2
  -- the forgeries
  have hT' : ((r₂.1.1.2.1, Y + r₂.1.2.off.1 • S.g, r₂.1.1.1) : G × G × M) =
      (r₁.1.1.2.1, Y + r₁.1.2.off.1 • S.g, r₁.1.1.1) := by
    have := hT
    rw [hx] at this
    simp only [tgt1, resP1, fwd, xR, oF, qTwo, Sum.inl.injEq, Sum.inr.injEq] at this
    rw [← hr₁] at this
    exact this
  simp only [Prod.mk.injEq] at hT'
  obtain ⟨hR', hYe, hm⟩ := hT'
  have hHx : H (.inl x) = Kf x := rfl
  rw [hHx] at hne
  have hy : (r₁.1.1.2.2 - r₂.1.1.2.2) / (Kf x - c') - r₁.1.2.off.1 = xs 0 := by
    have hY1 : Y + r₁.1.2.off.1 • S.g = (xs 0 + r₁.1.2.off.1) • S.g := by rw [hY, add_smul]
    have e1 : r₁.1.1.2.2 • S.g = r₁.1.1.2.1 + Kf x • ((xs 0 + r₁.1.2.off.1) • S.g) := by
      rw [← hY1]; have := hW1.2; simp only [resP1] at this; rw [← hHx]; exact this
    have e2 : r₂.1.1.2.2 • S.g = r₁.1.1.2.1 + c' • ((xs 0 + r₁.1.2.off.1) • S.g) := by
      rw [← hY1, ← hYe, ← hR']; have := hW2.2; simp only [resP1] at this; exact this
    rw [dlog_of_two S hinj e1 e2 hne, add_sub_cancel_right]
  rw [hy]
  -- the two runs' states and invariants
  have hst₁ : (outH H (oaG S e (NB := NB) A ω xs σ)).st = r₁.1.2 := by rw [ho₁]; rfl
  have hst₂ : (outH H' (oaG S e (NB := NB) A ω xs σ)).st = r₂.1.2 := by rw [ho₂]; rfl
  have hI₁ := inv1_out S e A ω H sh Y
  have hI₂ := inv1_out S e A ω H' sh Y
  change Inv1 S H Y (outH H (oaG S e (NB := NB) A ω xs σ)).st
    (logH H (oaG S e (NB := NB) A ω xs σ)) at hI₁
  change Inv1 S H' Y (outH H' (oaG S e (NB := NB) A ω xs σ)).st
    (logH H' (oaG S e (NB := NB) A ω xs σ)) at hI₂
  rw [hst₁] at hI₁
  rw [hst₂] at hI₂
  have hxe : (.inl x : D1 n π NB F G M) = fwd (qTwo r₁.1.1.2.1 (Y + r₁.1.2.off.1 • S.g) r₁.1.1.1) :=
    rfl
  have hkey := key_same S hinj H Y r₁.1.1.2.1 r₁.1.1.1 c' r₁.1.2 r₂.1.2
    (logH H (oaG S e (NB := NB) A ω xs σ)) (logH H' (oaG S e (NB := NB) A ω xs σ)) hI₁
    (by rw [← hxe]; exact hI₂) hYe
    (by
      rw [← hxe]
      intro ⟨a, ha, b, hb, hbx, hab, hv⟩
      apply hC
      refine ⟨a, ha, b, ?_, ?_, hab, hv⟩
      · rw [ht]; exact hb
      · rw [ht]; exact hbx)
    hB₁
    (by
      have := hW1.1
      simp only [resP1] at this
      exact this)
  -- the responses
  have hz₁ := zinv_run S e H sh Y (A.main ω (corrupt e sh) Y fun i => sh i • S.g)
  have hz₂ := zinv_run S e H' sh Y (A.main ω (corrupt e sh) Y fun i => sh i • S.g)
  change ZInv S H sh (gameP1 S e A ω H (resp1 S H sh) (corrupt e sh) Y fun i => sh i • S.g).2 at hz₁
  change ZInv S H' sh (gameP1 S e A ω H' (resp1 S H' sh) (corrupt e sh) Y
    fun i => sh i • S.g).2 at hz₂
  rw [← run₁_eq S e Kf xs σ A ω c'] at hz₁
  rw [← run₂_eq S e Kf xs σ A ω c'] at hz₂
  -- positions
  have hP₁ := posI_runPos Kf xs _ qd hqd (ps0 Lc) (posI_init Lc) (by simp [ps0]; omega)
  have hlen : r₁.2.2.2.length ≤ qd := by
    have := hP₁.2; simp only [ps0, List.length_nil, zero_add] at this; exact this
  have hP₂ := posI_runPos (Function.update Kf x c') xs _ qd hqd r₁.2 hP₁.1 (by omega)
  have hC₁ := cached_run S e Kf xs σ (mainR S e xs σ A ω) St1.init (ps0 Lc)
    (by intro r hr; simp [St1.init] at hr)
  have hC₂ := cached_run S e (Function.update Kf x c') xs σ (mainR S e xs σ A ω) St1.init r₁.2
    (by intro r hr; simp [St1.init] at hr)
  have hmono := runPos_cache_mono (Function.update Kf x c') xs
    ((simulateQ (game1 S e (NB := NB) sh Y) (mainR S e xs σ A ω)).run St1.init) r₁.2
  change (∀ y v, r₁.2.1 y = some v → r₂.2.1 y = some v) at hmono
  change Cached ((r₁.1.2, r₁.2) : RSt n π NB F G M) at hC₁
  change Cached ((r₂.1.2, r₂.2) : RSt n π NB F G M) at hC₂
  change PosI Lc r₂.2 ∧ _ at hP₂
  -- the nonces at their positions
  have hHde : ∀ p t, r₂.2.1 p = some t → hdeR S e Kf xs σ A ω c' p = xsAt xs t := by
    intro p t hp; unfold hdeR; rw [← hr₂, hp]; rfl
  have hsecT : ∀ (K : D1 n π NB F G M → F), K = H ∨ K = H' → ∀ (i : Fin n)
      (t : Fin NB × (Fin n → F) × Fin π), (secT K i t).1 =
          hdeR S e Kf xs σ A ω c' (i, t.1, t.2.1, t.2.2, 0) ∧
        (secT K i t).2.1 = hdeR S e Kf xs σ A ω c' (i, t.1, t.2.1, t.2.2, 1) := by
    intro K hK i t
    rcases hK with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [hH', secT, secOf]
      rw [Function.update_of_ne (by simp [dePt]), Function.update_of_ne (by simp [dePt])]
      exact ⟨rfl, rfl⟩
  have hzz : ∀ r ∈ r₁.1.2.recs ++ r₂.1.2.recs, r.z =
      hdeR S e Kf xs σ A ω c' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 0) +
        hdeR S e Kf xs σ A ω c' (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, 1) * r.ρ +
          lam5 S r.B r.i * (shareF S e (xs 0) σ r.i + r.δ) * r.c := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [hz₁ r hr, (hsecT H (Or.inl rfl) r.i r.tag).1, (hsecT H (Or.inl rfl) r.i r.tag).2]
    · rw [hz₂ r hr, (hsecT H' (Or.inr rfl) r.i r.tag).1, (hsecT H' (Or.inr rfl) r.i r.tag).2]
  have hcc : ∀ r ∈ r₁.1.2.recs ++ r₂.1.2.recs, ∀ c,
      (r₂.2.1 (r.i, r.tag.1, r.tag.2.1, r.tag.2.2, c)).isSome = true := by
    intro r hr c
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hC₁ r hr c)
      rw [hmono _ v hv]; rfl
    · exact hC₂ r hr c
  refine ⟨?_, ?_⟩
  · funext idx
    change (if idx.val = 0 then xs 0 else _) = xs idx
    split_ifs with h0
    · congr 1; exact (Fin.ext h0).symm
    · have hlt : idx.val - 1 < Lc := by have := idx.isLt; omega
      simp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some]
      rw [solve5P_eq S e Kf xs σ hinj (hdeR S e Kf xs σ A ω c') _ _ r₂.2 hP₂.1 hHde hzz hcc hlt]
      congr 1; apply Fin.ext; simp only; omega
  · have hp₁ : ptsR S e (fun i => xs i • S.g) σ (r₁.1.2, r₁.2) =
        (r₁.1.2.recs.map (ptP S e xs σ fun p => (r₂.2.1 p).getD 0)).toFinset := by
      unfold ptsR ptP
      congr 1
      refine List.map_congr_left fun r hr => ?_
      simp only
      rw [← posOf_mono hmono (hC₁ r hr 0), ← posOf_mono hmono (hC₁ r hr 1)]
      rfl
    have hp₂ : ptsR S e (fun i => xs i • S.g) σ (r₂.1.2, r₂.2) =
        (r₂.1.2.recs.map (ptP S e xs σ fun p => (r₂.2.1 p).getD 0)).toFinset := rfl
    rw [hp₁, hp₂]
    exact card_le5 S e Kf xs σ (xs 0) _ _ r₂.2 hP₂.1 hI₁.1 hI₂.1 hcc
      (fun a ha b hb hi htg hρ => hkey a ha b hb hi htg hρ)

end Frost.Fig5
