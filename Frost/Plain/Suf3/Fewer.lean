import Frost.Plain.Suf3.LazyA
import Frost.Plain.Suf3.Theorem

/-!
  # Plain FROST is TS-SUF-3u secure with any number of corruptions

  The trusted-dealer game with `c` corrupted participants `e` and threshold `c + m + 1`
  (`m ≥ 0` more honest participants than in `Frost.Plain.Game`'s `t − 1` setting).

  `plainFrost_tsSuf3u_fewer`: for a forger making at most `q_H` hash queries and `q_S` signing
  requests and `q = q_H + (n + 1) q_S + 1`, its TS-SUF-3u success is at most
  `ε_A + ε_B + q² / |F| + n K² / |F|`, where

  * `ε_A` is the acceptance probability of the first case (`WinA`: the honest records on the
    forged message and commitment have distinct signers, at most `m`), and
    `ε_A (ε_A / q − 1/|F|) − (2q)² / |F|` is at most the OMDL advantage of
    `cached (redBLA S e e' A)` against `2nK + m + 1` challenges, which embeds `m + 1` key
    dimensions (`e'` extends `e` by `m` honest anchors);
  * `ε_B` is the acceptance probability of the second case (`WinB`), with
    `ε_B (ε_B / q − 1/|F|)` at most the OMDL advantage of `cached (redBLB S e A)`;
  * `q² / |F|` bounds two records on one message and commitment with different lists (`rColl_le`)
    and `n K² / |F|` a repeated nonce pair (`dup_le`).

  Corollaries (`tsSuf2_le_tsSuf3u`, `win_le_tsSuf3u`): the TS-SUF-2 game (`t − |CS|` honest
  answers make a forgery trivial) and the strong-win game of `Frost.Plain.Game`, with `c`
  corruptions, are won at most as often as the TS-SUF-3u game, so the same bound applies to them.

  Checked claims: `phiA_bijective`, `secretsA_evalDistEq`, `omdl_geA`, `caseA_omdl`, `split4`,
  `tsSuf3u_split4`, `dupSig_le`, `plainFrost_tsSuf3u_fewer`, `tsSuf2_le_tsSuf3u`,
  `win_le_tsSuf3u`.
-/

open OracleComp OracleSpec Polynomial
open scoped ENNReal

namespace Frost.Plain

open Frost.DKG Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

section secrets

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) [SampleableType F] [Fintype F]

omit [DecidableEq G] [DecidableEq M] [SampleableType F] [DecidableEq F] [Fintype F] in
/-- The reduction's draws determine the dealer's polynomial and the nonces, bijectively. -/
theorem phiA_bijective [Finite F] :
    Function.Bijective (fun p : (Fin (2 * (n * K) + m + 1) → F) × (Fin c → F) =>
      (polyOf S e' (p.1 0) (sigF p.2 (xsAnc p.1)), nsOf (n := n) (K := K) (xsMain p.1))) := by
  classical
  have := Fintype.ofFinite F
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hpq
    obtain ⟨hpoly, hns⟩ := hpq
    have hb := (polyB_bijective S e').1 (show polyOf S e' (p.1 0, sigF p.2 (xsAnc p.1)).1
      (p.1 0, sigF p.2 (xsAnc p.1)).2 = polyOf S e' (q.1 0, sigF q.2 (xsAnc q.1)).1
      (q.1 0, sigF q.2 (xsAnc q.1)).2 from hpoly)
    simp only [Prod.mk.injEq] at hb
    obtain ⟨h0, hsig⟩ := hb
    have hσ : p.2 = q.2 := funext fun j => by
      have := congrFun hsig (Fin.castAdd m j); simpa [sigF] using this
    have hanc : xsAnc p.1 = xsAnc q.1 := funext fun a => by
      have := congrFun hsig (Fin.natAdd c a); simpa [sigF] using this
    have hmain : xsMain p.1 = xsMain q.1 := nsOf_injective _ _ h0 hns
    refine Prod.ext (funext fun idx => ?_) hσ
    by_cases hi : idx.val < 2 * (n * K) + 1
    · have := congrFun hmain ⟨idx.val, hi⟩
      simpa [xsMain] using this
    · have := congrFun hanc ⟨idx.val - (2 * (n * K) + 1), by omega⟩
      simp only [xsAnc] at this
      have e1 : (⟨2 * (n * K) + 1 + (idx.val - (2 * (n * K) + 1)), by omega⟩ :
          Fin (2 * (n * K) + m + 1)) = idx := Fin.ext (by simp only; omega)
      rw [e1] at this
      exact this
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [Fintype F] in
/-- **Change of variables**: the reduction's draws give a uniform dealer polynomial (with
`c + m + 1` coefficients) and uniform nonces. -/
theorem secretsA_evalDistEq [Finite F] {β : Type}
    (k : (Fin (c + m + 1) → F) × (Fin n → Fin K → F × F) → ProbComp β) :
    (do
      let xs ← ($ᵗ (Fin (2 * (n * K) + m + 1) → F) : ProbComp _)
      let σ ← ($ᵗ (Fin c → F) : ProbComp _)
      k (polyOf S e' (xs 0) (sigF σ (xsAnc xs)), nsOf (xsMain xs))) =ᵈ
      (secSC0 (n := n) (T := c + m) (K := K) >>= k) := by
  classical
  have := Fintype.ofFinite F
  have e1 := (SampleableType.map_uniformSample_evalDistEq_of_bijective (phiA_bijective S e'
    (K := K))).bind_left k
  rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind,
    SampleableType.uniformSample_prod_eq_bind] at e1
  simp only [bind_assoc, pure_bind] at e1
  refine EvalDistEq.trans ?_ (e1.trans ?_)
  · exact EvalDistEq.refl _
  · simp only [secSC0, bind_assoc, pure_bind]
    exact EvalDistEq.refl _

end secrets

section caseA

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)
  [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [Fintype F] [Fintype G] [Fintype M] [DecidableEq M] [DecidableEq F] [SampleableType F] in
theorem oaRA_eq (A : PForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + m + 1) → F)
    (σ : Fin c → F) :
    oaRA S e e' A ω xs σ =
      oaSC S e A ((polyOf S e' (xs 0) (sigF σ (xsAnc xs)), nsOf (xsMain xs)), ω) := by
  unfold oaRA oaSC
  simp only
  rw [polyOf_zero]
  congr 1
  funext i
  exact shareF_eq_eval S e' _ _ _

omit [Fintype F] in
include he' in
/-- **The reduction of the first case wins whenever its local fork succeeds without cross
collisions.** -/
theorem omdl_geA [Finite F] (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) :
    Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _);
        let cc ← ($ᵗ F : ProbComp F)}[ForkOK (oaSC S e A s) tgtP (WinA S m) H cc ∧
          ¬ Cross tgtP (oaSC S e A s) H cc] ≤
      Pr{let b ← omdlExp S.g (2 * (n * K) + m) (cached (redBLA S e e' A))}[b = true] := by
  have := Fintype.ofFinite F
  rw [omdlExp_cached]
  unfold omdlDist
  have eB := EvalDistEq.bind_right ($ᵗ (Fin (2 * (n * K) + m + 1) → F) : ProbComp _) fun xs =>
    (redBLA_sim S e e' A (fun i => xs i • S.g)).bind_left (fun z =>
      (pure (decide (z.1 = xs ∧ z.2.card ≤ 2 * (n * K) + m)) : ProbComp Bool))
  rw [eB.prEvent_eq (fun b => b = true)]
  simp only [bind_assoc, pure_bind]
  have hsw : (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + m + 1) → F) : ProbComp _)
        let ω ← A.gen
        let σ ← ($ᵗ (Fin c → F) : ProbComp _)
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let cc ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaRA S e e' A ω xs σ) tgtP (WinA S m) H cc ∧
          ¬ Cross tgtP (oaRA S e e' A ω xs σ) H cc))
      =ᵈ (do
        let xs ← ($ᵗ (Fin (2 * (n * K) + m + 1) → F) : ProbComp _)
        let σ ← ($ᵗ (Fin c → F) : ProbComp _)
        let ω ← A.gen
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        let cc ← ($ᵗ F : ProbComp F)
        pure (ForkOK (oaSC S e A ((polyOf S e' (xs 0) (sigF σ (xsAnc xs)), nsOf (xsMain xs)), ω))
            tgtP (WinA S m) H cc ∧
          ¬ Cross tgtP (oaSC S e A ((polyOf S e' (xs 0) (sigF σ (xsAnc xs)),
            nsOf (xsMain xs)), ω)) H cc)) := by
    simp only [oaRA_eq]
    exact EvalDistEq.bind_right _ fun xs => EvalDistEq.bind_bind_swap _ _ _
  have hsec := secretsA_evalDistEq S e' (K := K) (fun s => (do
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      let cc ← ($ᵗ F : ProbComp F)
      pure (ForkOK (oaSC S e A (s, ω)) tgtP (WinA S m) H cc ∧
        ¬ Cross tgtP (oaSC S e A (s, ω)) H cc) : ProbComp Prop))
  have hm := prEvent_mono5 ($ᵗ (Fin (2 * (n * K) + m + 1) → F) : ProbComp _) (fun _ => A.gen)
    ($ᵗ (Fin c → F) : ProbComp _) ($ᵗ (PD n G M → F) : ProbComp _) ($ᵗ F : ProbComp F)
    (fun xs ω σ H c' => ForkOK (oaRA S e e' A ω xs σ) tgtP (WinA S m) H c' ∧
      ¬ Cross tgtP (oaRA S e e' A ω xs σ) H c')
    (fun xs ω σ H c' => (outBA S e e' A ω (fun i => xs i • S.g) σ H c').1 = xs ∧
      (outBA S e e' A ω (fun i => xs i • S.g) σ H c').2.card ≤ 2 * (n * K) + m)
    (fun xs ω σ H c' hw => outBA_good S e e' he' hinj A ω xs σ H c' hw.1 hw.2)
  refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
  · have e' := (hsw.trans hsec).prEvent_eq (fun b => b)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at e' ⊢
    simp only [secSC, bind_assoc, pure_bind]
    exact e'.symm
  · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      decide_eq_true_eq]

include he' in
/-- **The first case, bounded**: with `ε_A` its acceptance probability and every run logging at
most `q` points, `ε_A (ε_A / q − 1/|F|) − (2q)² / |F|` is at most the OMDL advantage of
`cached (redBLA S e e' A)`. -/
theorem caseA_omdl (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaSC S e A s) tgtP (WinA S m) H] *
      (Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
          Acc (oaSC S e A s) tgtP (WinA S m) H] / ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) -
        (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K) + m) (cached (redBLA S e e' A))}[b = true] := by
  set q := qH + (n + 1) * qS + 1
  have hq : ∀ s H, (logH H (oaSC (T := c + m) (K := K) S e A s)).length ≤ q := fun s H =>
    oaGame_log_le S e A hH hS _ _ _ _ H
  have hfork := localFork (secSC (T := c + m) (K := K) A) (oaSC S e A) tgtP (WinA S m) q hq
    (fun s H _ => oaGame_tgt_logged S e A _ _ _ _ H)
  have hcross := crossCollision (secSC (T := c + m) (K := K) A) (oaSC S e A) tgtP q hq
  have hge := omdl_geA S e e' he' (K := K) hinj A
  have hsplit := prEvent_split3 (secSC (T := c + m) (K := K) A) ($ᵗ (PD n G M → F) : ProbComp _)
    ($ᵗ F : ProbComp F) (fun s H cc => ForkOK (oaSC S e A s) tgtP (WinA S m) H cc)
    (fun s H cc => Cross tgtP (oaSC S e A s) H cc)
  rw [tsub_le_iff_right]
  exact hfork.trans (hsplit.trans (add_le_add hge hcross))

end caseA

/-! ## The split -/

section split

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n)

omit [DecidableEq F] in
/-- **The four-way split** (threshold `c + m + 1`): on a state satisfying the record invariant, a
TS-SUF-3u win is accepted in the first case or the second, or has a commitment collision or a
participant answering one request twice. -/
theorem split4 (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (r : PRes n F G M)
    (hI : RecInv e (K := K) g H cp resp Y r.st) (hw : WinSUF3u e S (c + m) cp r r.c) :
    WinA S m r r.c ∨ WinB e S cp r r.c ∨ RColl r.st ∨ DupSig r.st := by
  classical
  by_cases hrc : RColl r.st
  · exact Or.inr (Or.inr (Or.inl hrc))
  by_cases hds : DupSig r.st
  · exact Or.inr (Or.inr (Or.inr hds))
  by_cases hpb : (pickB e cp r).isSome
  · exact Or.inr (Or.inl ⟨hw.1, hpb⟩)
  left
  refine ⟨hw.1, ?_⟩
  obtain ⟨-, -, hnd, -, hr⟩ := hI
  by_cases hrec : ∃ q ∈ r.st.recs, q.m = r.m ∧ q.R = r.R
  · -- the first such record
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
      (p := fun q : Rec n F G M => decide (q.m = r.m ∧ q.R = r.R)) |>.2
      (by obtain ⟨q, hq, h1, h2⟩ := hrec; exact ⟨q, hq, by simp [h1, h2]⟩))
    have haM := List.mem_of_find?_eq_some ha
    have hap : a.m = r.m ∧ a.R = r.R := by simpa using List.find?_some ha
    -- the records on the forged message and commitment are those on `(m, a.B)`
    have hfeq : ∀ q ∈ r.st.recs, (q.m = r.m ∧ q.R = r.R ↔ q.m = r.m ∧ q.B = a.B) := by
      intro q hq
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hB
        exact hrc ⟨q, hq, a, haM, h1.trans hap.1.symm, h2.trans hap.2.symm, hB⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [(hr q hq).2.2.2.2.1, h1, h2, ← hap.1, ← (hr a haM).2.2.2.2.1, hap.2]
    -- the request `(m, a.B)` strongly verifies, so it is not trivial
    have hRof : RofLR r.st (r.m, a.B) = some r.R := by
      unfold RofLR
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
        (p := fun q : Rec n F G M => decide (q.m = (r.m, a.B).1 ∧ q.B = (r.m, a.B).2)) |>.2
        ⟨a, haM, by simp [hap.1]⟩)
      rw [hq]
      have h1 := List.mem_of_find?_eq_some hq
      have h2 : q.m = r.m ∧ q.B = a.B := by simpa using List.find?_some hq
      change some q.R = some r.R
      exact congrArg some ((hfeq q h1).2 h2).2
    have hnt : ¬ trivLRu e (c + m) cp r.st (r.m, a.B) := fun ht => hw.2 ⟨_, rfl, ht, hRof⟩
    -- every member with an unused token answered, since `pickB` found none
    have hall : ∀ i, Fresh e cp r.st (r.m, a.B) i → i ∈ S2 r.st (r.m, a.B) := by
      intro i ⟨hic, jj, hjj, hB, hu⟩
      by_contra hiS2
      apply hpb
      have hcand : candB e cp r.st r.m a.B i = true := by
        simp only [candB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.any_eq_false]
        refine ⟨⟨hic, freshIdx_isSome hjj hB hu⟩, fun q hq hq' => hiS2 ?_⟩
        simp only [S2, List.mem_toFinset, List.mem_map, List.mem_filter]
        exact ⟨q, ⟨hq, by simp [hq'.2.1, hq'.2.2]⟩, hq'.1⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
        (p := candB e cp r.st r.m a.B) |>.2 ⟨i, List.mem_finRange i, hcand⟩)
      unfold pickB
      rw [ha]
      simp only
      rw [hj]
      rfl
    have hS2 : (S2 r.st (r.m, a.B)).card < c + m + 1 - c := by
      by_contra h
      exact hnt ⟨by omega, hall⟩
    -- the signers' list is that of `(m, a.B)`, without repeats
    have hfl : r.st.recs.filter (fun q => decide (q.m = r.m ∧ q.R = r.R)) =
        r.st.recs.filter (fun q => decide (q.m = r.m ∧ q.B = a.B)) :=
      List.filter_congr fun q hq => by simp only [hfeq q hq]
    have hnd' : (sigsAt r).Nodup := by
      unfold sigsAt
      rw [hfl]
      have hndL : ((r.st.recs.filter fun q => decide (q.m = r.m ∧ q.B = a.B)).map
          fun r => (r.i, r.j)).Nodup := (hnd.sublist (List.Sublist.map _ List.filter_sublist))
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.Nodup.of_map _ hndL)
      have hx' := List.mem_filter.1 hx
      have hy' := List.mem_filter.1 hy
      simp only [decide_eq_true_eq] at hx' hy'
      by_cases hj : x.j = y.j
      · exact List.inj_on_of_nodup_map hndL hx hy (by simp [hxy, hj])
      · exact absurd ⟨x, hx'.1, y, hy'.1, hxy, hj, hx'.2.1.trans hy'.2.1.symm,
          hx'.2.2.trans hy'.2.2.symm⟩ hds
    refine ⟨hnd', ?_⟩
    have hcard : (sigsAt r).length = (S2 r.st (r.m, a.B)).card := by
      rw [← List.toFinset_card_of_nodup hnd']
      unfold sigsAt S2
      rw [hfl]
    omega
  · push Not at hrec
    have hnil : sigsAt r = [] := by
      unfold sigsAt
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro q hq hqd
      simp only [decide_eq_true_eq] at hqd
      exact hrec q hq hqd.1 hqd.2
    rw [hnil]
    simp

end split

/-! ## The theorem -/

section thm

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [Fintype F] [DecidableEq F] in
/-- **The split, in probability.** -/
theorem tsSuf3u_split4 (A : PForger n π F G M) :
    Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        WinSUF3u e S (c + m) (cpair S s.1.2) (outH H (oaSC S e A s)) (outH H (oaSC S e A s)).c] ≤
      Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaSC S e A s) tgtP (WinA S m) H] +
      Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H] +
      Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        RColl (outH H (oaSC S e A s)).st] +
      Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        DupSig (outH H (oaSC S e A s)).st] := by
  classical
  rw [pr2_eq, pr2_eq, pr2_eq, pr2_eq, pr2_eq]
  set X := pairS (D := PD n G M) (F := F) (secSC (T := c + m) (K := K) A)
  have h1 := prEvent_or_le X (fun w => Acc (oaSC S e A w.1) tgtP (WinA S m) w.2)
    (fun w => Acc (oaSB S e A w.1) (tgtB' e) (WinB' S e) w.2 ∨
      RColl (outH w.2 (oaSC S e A w.1)).st ∨ DupSig (outH w.2 (oaSC S e A w.1)).st)
  have h2 := prEvent_or_le X (fun w => Acc (oaSB S e A w.1) (tgtB' e) (WinB' S e) w.2)
    (fun w => RColl (outH w.2 (oaSC S e A w.1)).st ∨ DupSig (outH w.2 (oaSC S e A w.1)).st)
  have h3 := prEvent_or_le X (fun w => RColl (outH w.2 (oaSC S e A w.1)).st)
    (fun w => DupSig (outH w.2 (oaSC S e A w.1)).st)
  have hm := prEvent_mono X (fun w => WinSUF3u e S (c + m) (cpair S w.1.1.2)
      (outH w.2 (oaSC S e A w.1)) (outH w.2 (oaSC S e A w.1)).c)
    (fun w => Acc (oaSC S e A w.1) tgtP (WinA S m) w.2 ∨
      (Acc (oaSB S e A w.1) (tgtB' e) (WinB' S e) w.2 ∨
        RColl (outH w.2 (oaSC S e A w.1)).st ∨ DupSig (outH w.2 (oaSC S e A w.1)).st))
    (fun w hw => by
      have hout : outH w.2 (oaSC S e A w.1) = resP S.g w.2 (w.1.1.1 0 • S.g)
          (gameP e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
            (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
            (fun i => shOf S w.1.1.1 i • S.g)) := by
        unfold oaSC; rw [oaGame_out]
      have hI := gameP_recInv e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
        (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
        (fun i => shOf S w.1.1.1 i • S.g)
      rw [← show (outH w.2 (oaSC S e A w.1)).st = (gameP e (K := K) S.g A w.1.2 w.2
          (cpair S w.1.1.2) (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1))
          (w.1.1.1 0 • S.g) (fun i => shOf S w.1.1.1 i • S.g)).2 by rw [hout]; rfl] at hI
      rcases split4 S e (m := m) S.g w.2 (cpair S w.1.1.2) _ _ _ hI hw with h | h | h | h
      · left
        unfold Acc
        rw [hout] at h ⊢
        exact h
      · right; left
        unfold Acc WinB' oaSB
        rw [outH_map]
        exact h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  calc _ ≤ _ := hm
    _ ≤ _ := h1
    _ ≤ _ := add_le_add le_rfl (h2.trans (add_le_add le_rfl h3))
    _ = _ := by ring

omit [DecidableEq F] in
/-- A participant answering one request twice is rare: at most `n K² / |F|`. -/
theorem dupSig_le (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M) :
    Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
        DupSig (outH H (oaSC S e A s)).st] ≤
      ((n * K ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  refine le_trans ?_ (dup_le (n := n) (K := K) (F := F))
  rw [pr2_eq]
  refine (prEvent_mono _ _ (fun w => Dup w.1.1.2) fun w hw => ?_).trans (le_of_eq ?_)
  · have hout : outH w.2 (oaSC S e A w.1) = resP S.g w.2 (w.1.1.1 0 • S.g)
        (gameP e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
          (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
          (fun i => shOf S w.1.1.1 i • S.g)) := by
      unfold oaSC; rw [oaGame_out]
    have hI := gameP_recInv e (K := K) S.g A w.1.2 w.2 (cpair S w.1.1.2)
      (respR S w.1.1.2 (shOf S w.1.1.1)) (corrupt e (shOf S w.1.1.1)) (w.1.1.1 0 • S.g)
      (fun i => shOf S w.1.1.1 i • S.g)
    rw [hout] at hw
    exact dupSig_dup S e hinj S.g w.2 w.1.1.2 _ _ _ hI hw
  · -- only the nonces matter
    simp only [pairS, secSC, secSC0, bind_assoc, pure_bind]
    have h1 : (do
        let f ← ($ᵗ (Fin (c + m + 1) → F) : ProbComp _)
        let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        let ω ← A.gen
        let H ← ($ᵗ (PD n G M → F) : ProbComp _)
        pure (Dup ns)) =ᵈ (do
        let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        pure (Dup ns)) := by
      refine (bind_const_evalDistEqB _ _).trans (EvalDistEq.bind_right _ fun ns => ?_)
      exact (EvalDistEq.bind_right _ fun ω => bind_const_pureB _ _).trans (bind_const_pureB _ _)
    have := h1.prEvent_eq (fun b => b)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
    exact this

/-- **Plain FROST (FROST1) is TS-SUF-3u secure under OMDL with any number of corruptions**
(trusted dealer, `c` static corruptions, threshold `c + m + 1 ≤ n`). With `e'` extending `e` by
`m` honest anchors, for a forger making at most `q_H` hash queries and `q_S` signing requests,
`q = q_H + (n + 1) q_S + 1`, and `ε_A`, `ε_B` the acceptance probabilities of the two cases:
`Pr[TS-SUF-3u] ≤ ε_A + ε_B + q²/|F| + n K²/|F|`, `ε_A (ε_A / q − 1/|F|) − (2q)²/|F|` is at most
the OMDL advantage of `cached (redBLA S e e' A)` (`2nK + m + 1` challenges), and
`ε_B (ε_B / q − 1/|F|)` that of `cached (redBLB S e A)` (`2nK + 1` challenges). -/
theorem plainFrost_tsSuf3u_fewer (e' : Fin (c + m) ↪ Fin n)
    (he' : ∀ j, e' (Fin.castAdd m j) = e j) (hinj : Function.Injective (· • S.g : F → G))
    (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    let q := qH + (n + 1) * qS + 1
    let εA := Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      Acc (oaSC S e A s) tgtP (WinA S m) H]
    let εB := Pr{let s ← secSC (T := c + m) (K := K) A; let H ← ($ᵗ (PD n G M → F) : ProbComp _)}[
      Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H]
    Pr{let b ← tsSuf3uGame (K := K) (T := c + m) S e A}[b = true] ≤
        εA + εB + (q ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ +
          ((n * K ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ∧
      εA * (εA / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
          ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
        Pr{let b ← omdlExp S.g (2 * (n * K) + m) (cached (redBLA S e e' A))}[b = true] ∧
      εB * (εB / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) ≤
        Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBLB S e (T := c + m) A))}[b = true] := by
  intro q εA εB
  refine ⟨?_, by exact_mod_cast caseA_omdl S e e' he' hinj A hH hS, caseB_omdl S e hinj A hH hS⟩
  have hq : ∀ s H, (logH H (oaSC (T := c + m) (K := K) S e A s)).length ≤ q := fun s H =>
    oaGame_log_le S e A hH hS _ _ _ _ H
  rw [tsSuf3u_eq]
  refine (tsSuf3u_split4 S e (m := m) A).trans ?_
  have hr := rColl_le S e (T := c + m) (K := K) A q hq
  have hd := dupSig_le S e (m := m) (K := K) hinj A
  push_cast at hr hd ⊢
  exact add_le_add (add_le_add le_rfl hr) hd

end thm

/-! ## Corollaries: TS-SUF-2 and the strong win condition with fewer corruptions -/

section cor

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) [SampleableType F] [Fintype G] [Fintype M]

/-- The game of `tsSuf3uGame` with any win condition `W` (on the honest commitments, the run's
result and its challenge). -/
noncomputable def gameW (T : ℕ) (W : (Fin n → ℕ → G × G) → PRes n F G M → F → Prop)
    [∀ cp r v, Decidable (W cp r v)] (A : PForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (shOf S f) (f 0 • S.g) ns)).run' ∅
  pure (decide (W (cpair S ns) r r.c))

/-- The game's draws and result, before the win condition. -/
noncomputable def ocW (T : ℕ) (A : PForger n π F G M) :
    ProbComp ((Fin n → ℕ → G × G) × PRes n F G M) := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (shOf S f) (f 0 • S.g) ns)).run' ∅
  pure (cpair S ns, r)

omit [DecidableEq F] [Fintype G] [Fintype M] in
theorem gameW_eq (T : ℕ) (W : (Fin n → ℕ → G × G) → PRes n F G M → F → Prop)
    [∀ cp r v, Decidable (W cp r v)] (A : PForger n π F G M) :
    gameW S e (K := K) T W A = (fun w => decide (W w.1 w.2 w.2.c)) <$> ocW S e (K := K) T A := by
  simp [gameW, ocW, map_bind]

omit [DecidableEq F] [Fintype G] [Fintype M] in
/-- A weaker win condition is won at most as often. -/
theorem gameW_mono [Finite M] [Finite G] (T : ℕ)
    (W W' : (Fin n → ℕ → G × G) → PRes n F G M → F → Prop)
    [∀ cp r v, Decidable (W cp r v)] [∀ cp r v, Decidable (W' cp r v)]
    (hWW : ∀ cp r v, W cp r v → W' cp r v) (A : PForger n π F G M) :
    Pr{let b ← gameW S e (K := K) T W A}[b = true] ≤
      Pr{let b ← gameW S e (K := K) T W' A}[b = true] := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [gameW_eq, gameW_eq]
  simp only [prEvent_map, decide_eq_true_eq]
  exact prEvent_mono _ _ _ fun w hw => hWW _ _ _ hw

/-- `tf₂` with threshold `c + m + 1`: at least `m + 1` honest participants answered `lr`. -/
def trivLR2 (st : PSt n F G M) (lr : LR n G M) : Prop := m + 1 ≤ (S2 st lr).card

/-- **TS-SUF-2** win with `c` corruptions and threshold `c + m + 1`. -/
def WinSUF2c (r : PRes n F G M) (v : F) : Prop :=
  r.z • S.g = r.R + v • r.Y ∧
    ¬ ∃ lr : LR n G M, lr.1 = r.m ∧ trivLR2 (m := m) r.st lr ∧ RofLR r.st lr = some r.R

open Classical in
omit [DecidableEq F] [Fintype G] [Fintype M] in
/-- **TS-SUF-2 is implied by TS-SUF-3u**, with any number of corruptions: its game is won at most
as often. -/
theorem tsSuf2_le_tsSuf3u [Finite M] [Finite G] (A : PForger n π F G M) :
    Pr{let b ← gameW S e (K := K) (c + m) (fun _ r v => WinSUF2c S (m := m) r v) A}[b = true] ≤
      Pr{let b ← tsSuf3uGame (K := K) (T := c + m) S e A}[b = true] := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  refine (gameW_mono S e (K := K) (c + m) _ (fun cp r v => WinSUF3u e S (c + m) cp r v)
    (fun cp r v h => ⟨h.1, fun ⟨lr, h1, h2, h3⟩ => h.2 ⟨lr, h1, by
      have := h2.1; unfold trivLR2; omega, h3⟩⟩) A).trans (le_of_eq ?_)
  rfl

omit [SampleableType F] [Fintype G] [Fintype M] [DecidableEq F] in
/-- The strong win condition implies TS-SUF-3u. -/
theorem win_imp_suf3u (T : ℕ) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (v : F)
    (h : Win S r v) : WinSUF3u e S T cp r v := by
  refine ⟨h.2, ?_⟩
  rintro ⟨lr, hlr, -, h3⟩
  unfold RofLR at h3
  obtain ⟨q, hq, hqR⟩ := Option.map_eq_some_iff.1 h3
  have h2 : q.m = lr.1 ∧ q.B = lr.2 := by simpa using List.find?_some hq
  exact h.1 q (List.mem_of_find?_eq_some hq) ⟨h2.1.trans hlr, hqR⟩

open Classical in
omit [DecidableEq F] [Fintype G] [Fintype M] in
/-- **The strong win condition of `Frost.Plain.Game` is implied by TS-SUF-3u**, with any number
of corruptions. -/
theorem win_le_tsSuf3u [Finite M] [Finite G] (A : PForger n π F G M) :
    Pr{let b ← gameW S e (K := K) (c + m) (fun _ r v => Win S r v) A}[b = true] ≤
      Pr{let b ← tsSuf3uGame (K := K) (T := c + m) S e A}[b = true] := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  exact (gameW_mono S e (K := K) (c + m) _ (fun cp r v => WinSUF3u e S (c + m) cp r v)
      (fun cp r v h => win_imp_suf3u S e (c + m) cp r v h) A).trans (le_of_eq rfl)

end cor

end Frost.Plain
