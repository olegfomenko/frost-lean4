import Frost.Fig5.PedPoP.Eval

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: the reduction wins when the forger does

  Against fixed signing hashes `Hp`, a fixed tape and a fixed list of batch secrets, if the
  extracted corrupted secrets are correct, the reduction's run in the trusted-dealer list game
  replays the seeded PedPoP run: the same KeyGen and, after the offsets `(Δ, δ)`, the same signing
  answers (shares `sᵢ + δ i` under `Y + Δ • g`). So a PedPoP forgery is a forgery of the reduction
  (`bWin_of_pp`).

  The two honest states agree up to the offsets, the `fix` flag and the offset shares kept in the
  records (`SRel`).
-/

open OracleComp OracleSpec

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt seedStep
    runSeed runSeed_query_bind runSeed_bind outH_query_bind runH_fst_log sum_split commitB_zero
    commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ} {α : Type}

/-! ## Eager runs -/

section eager

variable {D : Type} [DecidableEq D]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- The output of an eager run commutes with a map: `outH H (f <$> oa) = f (outH H oa)`. -/
theorem outH_map {β : Type} (H : D → F) (f : α → β) (oa : OracleComp (D →ₒ F) α) :
    outH H (f <$> oa) = f (outH H oa) := by
  unfold outH
  rw [map_eq_bind_pure_comp, runH_bind]
  rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem outH_mem_support (H : D → F) (oa : OracleComp (D →ₒ F) α) : outH H oa ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [outH]
  | query_bind x k ih =>
    rw [outH_query_bind, mem_support_bind_iff]
    exact ⟨H x, by simp, ih _⟩

end eager

/-! ## The two honest states up to the offsets -/

section rel

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- A record with its offset share cleared. -/
def zδ (r : Rec5 n F G M) : Rec5 n F G M := { r with δ := 0 }

/-- An honest state without its offsets, `fix` flag and recorded offset shares. -/
def normS (st : St5 n π F G M) : St5 n π F G M :=
  ⟨st.nxt, st.pend, st.slots, st.next, st.sess, st.recs.map zδ, (0, fun _ => 0), false⟩

/-- The same, with the list. -/
def normL (s : St5 n π F G M × List (Secs π F)) : St5 n π F G M × List (Secs π F) :=
  (normS s.1, s.2)

/-- The reduction's honest state (offsets `(Δ, δ)`) against the PedPoP honest state. -/
def SRel (Δ : F) (δ : Fin n → F) (pB pP : St5 n π F G M × List (Secs π F)) : Prop :=
  normL pB = normL pP ∧ pB.1.off = (Δ, δ) ∧ pP.1.off = (0, fun _ => 0)

omit [DecidableEq M] in
/-- **One request, at the program level**: the reduction's honest participants and the PedPoP
ones give the same answers and normalized states. -/
theorem honest_rel (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F) (q : SQ5 n π F G M)
    (pB pP : St5 n π F G M × List (Secs π F)) (hR : SRel Δ δ pB pP) :
    (fun z => (z.1, normL z.2)) <$> (honest5L S e false sh Y q.toQ5).run pB =
      (fun z => (z.1, normL z.2)) <$>
        (honest5L S e false (fun i => sh i + δ i) (Y + Δ • S.g) q.toQ5).run pP := by
  classical
  rcases pB with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, LB⟩
  rcases pP with ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, LP⟩
  obtain ⟨hN, hoB, hoP⟩ := hR
  simp only [normL, normS, Prod.mk.injEq, St5.mk.injEq] at hN hoB hoP
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hrec, -, -⟩, rfl⟩ := hN
  subst hoB hoP
  cases q with
  | prep1 i =>
    change (fun z => (z.1, normL z.2)) <$> prep1L S e false i _ =
      (fun z => (z.1, normL z.2)) <$> prep1L S e false i _
    unfold prep1L
    split_ifs with hc
    · simp [map_bind, normL, normS, hrec]
    · simp [normL, normS, hrec]
  | prep2 i Ks =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp), honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> prep2G S i Ks _) = _ <$> (_ <$> prep2G S i Ks _)
    unfold prep2G
    rcases hp : a2 i with _ | p
    · simp [hp, normL, normS, hrec]
    · by_cases hΦ : p.Φ = none
      · simp [hp, hΦ, map_bind, normL, normS, hrec]
      · simp [hp, hΦ, normL, normS, hrec]
  | prep3 i LJ =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp), honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> prep3G S i LJ _) = _ <$> (_ <$> prep3G S i LJ _)
    unfold prep3G
    rcases hp : a2 i with _ | p
    · simp [hp, normL, normS, hrec]
    · rcases hΦ : p.Φ with _ | Φ
      · simp [hp, hΦ, normL, normS, hrec]
      · simp [hp, hΦ, normL, normS, hrec]
  | sign1 i m B =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp), honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> sign1G e i m B _) = _ <$> (_ <$> sign1G e i m B _)
    unfold sign1G
    by_cases hc : i ∈ corrSet e
    · simp [hc, normL, normS, hrec]
    · rcases hsl : (a3 i)[a4 i]? with _ | sl
      · simp [hc, normL, normS, hrec]
      · by_cases hr : RowOk i sl B
        · simp [hc, hr, normL, normS, hrec]
        · simp [hc, hr, normL, normS, hrec]
  | sign2 i j ρs =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp), honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> sign2G S sh Y i j ρs _) =
      _ <$> (_ <$> sign2G S (fun i => sh i + δ i) (Y + Δ • S.g) i j ρs _)
    unfold sign2G
    rcases hs : a5 i j with _ | ⟨m, B, hρ⟩
    · simp [hs, normL, normS, hrec]
    · rcases hsl : (a3 i)[j]? with _ | sl
      · simp [hs, normL, normS, hrec]
      · by_cases hv : Vrf5 S i sl.row B hρ ρs
        · simp [hs, hv, normL, normS, hrec, close5, zδ]
        · simp [hs, hv, normL, normS, hrec, close5]

omit [DecidableEq M] in
/-- **The requests keep the offsets.** -/
theorem honest_off (sh : Fin n → F) (Y : G) (q : SQ5 n π F G M)
    (s : St5 n π F G M × List (Secs π F)) :
    (fun z => z.2.1.off) <$> (honest5L S e false sh Y q.toQ5).run s =
      (fun _ => s.1.off) <$> (honest5L S e false sh Y q.toQ5).run s := by
  classical
  rcases s with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, L⟩
  cases q with
  | prep1 i =>
    change (fun z => z.2.1.off) <$> prep1L S e false i _ =
      (fun _ => a7) <$> (prep1L S e false i _ : OracleComp (RS5 n π F G M) _)
    unfold prep1L
    split_ifs with hc
    · simp only [map_bind, map_pure]
    · rfl
  | prep2 i Ks =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> prep2G S i Ks _) = _ <$> (_ <$> prep2G S i Ks _)
    unfold prep2G
    rcases hp : a2 i with _ | p
    · simp [hp]
    · by_cases hΦ : p.Φ = none
      · simp [hp, hΦ, map_bind]
      · simp [hp, hΦ]
  | prep3 i LJ =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> prep3G S i LJ _) = _ <$> (_ <$> prep3G S i LJ _)
    unfold prep3G
    rcases hp : a2 i with _ | p
    · simp [hp]
    · rcases hΦ : p.Φ with _ | Φ
      · simp [hp, hΦ]
      · simp [hp, hΦ]
  | sign1 i m B =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> sign1G e i m B _) = _ <$> (_ <$> sign1G e i m B _)
    unfold sign1G
    by_cases hc : i ∈ corrSet e
    · simp [hc]
    · rcases hsl : (a3 i)[a4 i]? with _ | sl
      · simp [hc]
      · by_cases hr : RowOk i sl B
        · simp [hc, hr]
        · simp [hc, hr]
  | sign2 i j ρs =>
    simp only [SQ5.toQ5]
    rw [honest5L_ne S e _ _ _ _ (by simp)]
    change _ <$> (_ <$> sign2G S sh Y i j ρs _) = _ <$> (_ <$> sign2G S sh Y i j ρs _)
    unfold sign2G
    rcases hs : a5 i j with _ | ⟨m, B, hρ⟩
    · simp [hs]
    · rcases hsl : (a3 i)[j]? with _ | sl
      · simp [hs]
      · by_cases hv : Vrf5 S i sl.row B hρ ρs
        · simp [hs, hv, close5]
        · simp [hs, hv, close5]

/-! ## The two signing phases against fixed hashes -/

/-- **One request against the hashes `Hp`.** -/
theorem stepP_rel (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F)
    (q : SQ5 n π F G M) (pB pP : St5 n π F G M × List (Secs π F)) (hR : SRel Δ δ pB pP) :
    (stepP S e Hp sh Y q.toQ5 pB).1 =
        (stepP S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) q.toQ5 pP).1 ∧
      SRel Δ δ (stepP S e Hp sh Y q.toQ5 pB).2
        (stepP S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) q.toQ5 pP).2 := by
  have h := congrArg (fun P => outH Hp (simulateQ liftL5 P)) (honest_rel S e sh Y Δ δ q pB pP hR)
  simp only [simulateQ_map, outH_map] at h
  have hB := congrArg (fun P => outH Hp (simulateQ liftL5 P)) (honest_off S e sh Y q pB)
  have hP := congrArg (fun P => outH Hp (simulateQ liftL5 P))
    (honest_off S e (fun i => sh i + δ i) (Y + Δ • S.g) q pP)
  simp only [simulateQ_map, outH_map] at hB hP
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2, hB.trans hR.2.1, hP.trans hR.2.2⟩

/-- **One step of the two signing phases.** -/
theorem joint_step (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F)
    (t : (QSp5 n π F G M).Domain) (st : SeedState (KD n G) F)
    (pB pP : St5 n π F G M × List (Secs π F)) (hR : SRel Δ δ pB pP) :
    ((jointJ S e Hp sh Y t).run (st, pB) : Id _).1 =
        ((jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) t).run (st, pP) : Id _).1 ∧
      ((jointJ S e Hp sh Y t).run (st, pB) : Id _).2.1 =
        ((jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) t).run (st, pP) : Id _).2.1 ∧
      SRel Δ δ ((jointJ S e Hp sh Y t).run (st, pB) : Id _).2.2
        ((jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) t).run (st, pP) : Id _).2.2 := by
  rcases t with (x | p) | q
  · exact ⟨rfl, rfl, hR⟩
  · exact ⟨rfl, rfl, hR⟩
  · obtain ⟨h1, h2⟩ := stepP_rel S e Hp sh Y Δ δ q pB pP hR
    cases q <;> exact ⟨h1, rfl, h2⟩

/-- **A run of the two signing phases.** From states related by `SRel Δ δ`, a run of `jointJ`
with shares `sh` and key `Y` and a run with shares `sh i + δ i` and key `Y + Δ • S.g` give the
same output and the same seed state, and end in related states. The run version of `joint_step`. -/
theorem joint_run (Hp : D5 n π F G M → F) (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F)
    (oa : OracleComp (QSp5 n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pB pP : St5 n π F G M × List (Secs π F)), SRel Δ δ pB pP →
      ((simulateQ (jointJ S e Hp sh Y) oa).run (st, pB) : Id _).1 =
        ((simulateQ (jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g)) oa).run (st, pP) :
          Id _).1 ∧
      ((simulateQ (jointJ S e Hp sh Y) oa).run (st, pB) : Id _).2.1 =
        ((simulateQ (jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g)) oa).run (st, pP) :
          Id _).2.1 ∧
      SRel Δ δ ((simulateQ (jointJ S e Hp sh Y) oa).run (st, pB) : Id _).2.2
        ((simulateQ (jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g)) oa).run (st, pP) :
          Id _).2.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pB pP hR; exact ⟨rfl, rfl, hR⟩
  | query_bind t k ih =>
    intro st pB pP hR
    obtain ⟨e1, e2, e3⟩ := joint_step S e Hp sh Y Δ δ t st pB pP hR
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    generalize ((jointJ S e Hp sh Y t).run (st, pB) : Id _) = XB at e1 e2 e3 ⊢
    generalize ((jointJ S e Hp (fun i => sh i + δ i) (Y + Δ • S.g) t).run (st, pP) :
      Id _) = XP at e1 e2 e3 ⊢
    obtain ⟨aB, sB, pB'⟩ := XB
    obtain ⟨aP, sP, pP'⟩ := XP
    simp only at e1 e2 e3
    subst e1 e2
    exact ih aB sB pB' pP' e3

end rel

/-! ## The seeded PedPoP run with the reduction's broadcasts -/

section crux

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

/-- The honest polynomials of the PedPoP run: `f` for `h`, the reduction's for the others. -/
def aOf {A : PPForger5 n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    Fin n → Fin (d + 1) → F :=
  Function.update τ.aT h f

/-- The reduction's honest broadcasts for the dealer polynomial `f` and tape `τ`. -/
noncomputable def hbT {A : PPForger5 n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    Fin n → Round1Msg (d + 1) F G :=
  hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ

/-- The reduction's programmed cache. -/
def c0T {A : PPForger5 n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    (KD n G →ₒ F).QueryCache :=
  c0B S e h (f 0 • S.g) τ

/-- The seeded KeyGen round 1 with the verification, signing hashes `Hp`. -/
noncomputable def R1T (A : PPForger5 n d π F G M) (f : Fin (d + 1) → F) (τ : BTape A)
    (Hp : D5 n π F G M → F) : KGR A × SeedState (KD n G) F :=
  runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, [])

/-- The extraction is correct: the extracted secrets sum to the corrupted key part. -/
def ExtOK (A : PPForger5 n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F) (τ : BTape A)
    (Hp : D5 n π F G M → F) : Prop :=
  offC e (seedObs (R1T S e h A f τ Hp)) (extractAllD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ)
      Q N τ.u τ.vs (seedObs (R1T S e h A f τ Hp))) • S.g =
    ∑ l, if l ∈ corrSet e then ((R1T S e h A f τ Hp).1.2.1 l).commitment 0 else 0

/-- The seeded PedPoP run with the reduction's broadcasts and cache, signing hashes `Hp`, batch
secrets `L`. -/
noncomputable def ppSeed (A : PPForger5 n d π F G M) (f : Fin (d + 1) → F) (L : List (Secs π F))
    (τ : BTape A) (Hp : D5 n π F G M → F) : Bool :=
  (runSeed (subP Hp (ppBody5L S e A τ.ω (aOf h f τ) L (hbT S e h f τ)))
    (c0T S e h f τ, τ.u, [])).1

/-! ## The PedPoP shares and key from the dealer's -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] in
/-- For an honest `h`, the honest shares sent to the corrupted participants in the PedPoP run
with polynomials `aOf h f τ` are the reduction's `hsB`, which takes `h`'s from the corrupted
shares of the dealer polynomial `f`. -/
theorem hShares_aOf {A : PPForger5 n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) : hShares S e (aOf h f τ) = hsB S e h (corrupt e (shF S f)) τ := by
  funext i l
  unfold hShares hsB aOf corrupt shF
  split_ifs with h1 h2 h3 <;> simp_all [Function.update_of_ne]

omit [DecidableEq F] [DecidableEq M] [SampleableType F] [Inhabited M] [DecidableEq G] in
/-- For an honest `h`, the PedPoP key for the reduction's broadcasts `hbT` and corrupted
broadcasts `bc` is the dealer's key `f 0 • S.g`, plus the secrets of the other honest
participants times `S.g`, plus the constant terms of the corrupted commitments. -/
theorem keyPP_eq {A : PPForger5 n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) (bc : Fin n → Round1Msg (d + 1) F G) :
    keyPP e (hbT S e h f τ) bc = f 0 • S.g +
      (∑ l, if l ∈ corrSet e ∨ l = h then 0 else τ.aT l 0) • S.g +
        ∑ l, if l ∈ corrSet e then (bc l).commitment 0 else 0 := by
  unfold keyPP
  rw [Finset.sum_smul]
  have : ∀ l, (if l ∈ corrSet e then (bc l).commitment 0 else (hbT S e h f τ l).commitment 0) =
      (if l ∈ corrSet e then (bc l).commitment 0 else if l = h then f 0 • S.g
        else τ.aT l 0 • S.g) := by
    intro l
    by_cases hc : l ∈ corrSet e
    · simp [hc]
    · simp only [hc, ite_false]
      unfold hbT hbsB
      rw [ite_eq_right hc]
      by_cases hl : l = h
      · subst hl; simp only [ite_true]; exact commitB_zero S e _ _
      · simp [hl, commit]
  simp only [this]
  rw [sum_split e h hh]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Inhabited M] [Finite F] in
/-- For an honest `h`, the PedPoP share of `i` (polynomials `aOf h f τ`, corrupted shares `rcs`)
is the dealer's share `shF S f i` plus the share offset `δB S e h τ rcs i`. -/
theorem shareOf_eq {A : PPForger5 n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) (rcs : Fin n → Fin n → F) (i : Fin n) :
    shareOf S e (aOf h f τ) rcs i = shF S f i + δB S e h τ rcs i := by
  unfold shareOf δB aOf shF
  have : ∀ l,
      (if l ∈ corrSet e then rcs l i else evalCoeffs (Function.update τ.aT h f l) (S.pt i)) =
      (if l ∈ corrSet e then rcs l i else if l = h then evalCoeffs f (S.pt i)
        else evalCoeffs (τ.aT l) (S.pt i)) := by
    intro l
    by_cases hc : l ∈ corrSet e
    · simp [hc]
    · by_cases hl : l = h
      · subst hl; simp [hc]
      · simp [hc, hl]
  simp only [this]
  rw [sum_split e h hh, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hc : l ∈ corrSet e
  · simp [hc]
  · by_cases hl : l = h <;> simp [hc, hl]

/-! ## The reduction wins -/

/-- **The reduction wins when the seeded PedPoP run does and the extraction is correct.** -/
theorem bWin_of_pp (hh : h ∉ corrSet e) (A : PPForger5 n d π F G M) (Q N : ℕ)
    (f : Fin (d + 1) → F) (L : List (Secs π F)) (Hp : D5 n π F G M → F) (τ : BTape A)
    (hext : ExtOK S e h A Q N f τ Hp) (hpp : ppSeed S e h A f L τ Hp = true) :
    Win5 S (outH Hp (oa5L S e (toB5 S e h A Q N) τ (shF S f) (f 0 • S.g) L))
      (outH Hp (oa5L S e (toB5 S e h A Q N) τ (shF S f) (f 0 • S.g) L)).c := by
  -- the PedPoP side
  have eR1 : runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, []) =
      R1T S e h A f τ Hp := rfl
  unfold ppSeed ppBody5L at hpp
  rw [subP_bind, runSeed_bind, eR1] at hpp
  set R1 := R1T S e h A f τ Hp with hR1
  by_cases hok : R1.1.2.2 = true
  swap
  · rw [ite_eq_right hok] at hpp; exact absurd hpp (by simp)
  rw [ite_eq_left hok, subP_bind, runSeed_bind, hShares_aOf S e h hh] at hpp
  set R2 := runSeed (subP Hp (A.kg2 R1.1.1 (hsB S e h (corrupt e (shF S f)) τ))) R1.2 with hR2
  by_cases hF : FeldOk S e R1.1.2.1 R2.1.2
  swap
  · rw [ite_eq_right hF] at hpp; exact absurd hpp (by simp)
  rw [ite_eq_left hF, subP_bind, runSeed_bind, seed_ppImpl] at hpp
  simp only [pq] at hpp
  rw [subP_query_inr] at hpp
  simp only [subP_pure, runSeed_pure, decide_eq_true_eq] at hpp
  set Δ := offB e h τ (seedObs R1) (extractAllD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ) Q N
    τ.u τ.vs (seedObs R1)) with hΔ
  set δ : Fin n → F := δB S e h τ R2.1.2 with hδ
  have hkey : keyPP e (hbT S e h f τ) R1.1.2.1 = f 0 • S.g + Δ • S.g := by
    rw [keyPP_eq S e h hh, hΔ]
    unfold offB
    simp only [ExtOK] at hext
    rw [← hR1] at hext
    rw [add_smul, hext, add_assoc]
  have hsh : shareOf S e (aOf h f τ) R2.1.2 = fun i => shF S f i + δ i := by
    funext i; exact shareOf_eq S e h hh f τ R2.1.2 i
  rw [hkey, hsh] at hpp
  -- the reduction's side
  have hout := oa5L_out S e (toB5 S e h A Q N) τ (shF S f) (f 0 • S.g) L Hp
  rw [hout]
  have hzB : gameP5 S e (toB5 S e h A Q N) τ Hp (shF S f) (f 0 • S.g) L =
      (fun r => (r.1, r.2.2)) ((simulateQ (jointJ S e Hp (shF S f) (f 0 • S.g))
        (A.main R2.1.1)).run (R2.2, (setOff5 St5.init Δ δ, L)) : Id _) := by
    unfold gameP5
    change ((simulateQ (implP5 S e Hp (shF S f) (f 0 • S.g))
      (bMain S e h A Q N τ (corrupt e (shF S f)) (f 0 • S.g))).run (St5.init, L) : Id _) = _
    unfold bMain
    simp only [simulateQ_bind, StateT.run_bind]
    unfold kgRunB
    rw [implP_bImplH]
    simp only [pure_bind]
    rw [show runSeed (subP Hp (kgComp S e A τ.ω (hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ)))
      (c0B S e h (f 0 • S.g) τ, τ.u, []) = R1 from rfl, ite_eq_left hok]
    simp only [simulateQ_bind, StateT.run_bind]
    rw [implP_extractAll]
    simp only [pure_bind]
    rw [implP_bImplH]
    simp only [pure_bind]
    rw [show runSeed (subP Hp (A.kg2 R1.1.1 (hsB S e h (corrupt e (shF S f)) τ))) R1.2 = R2
      from rfl, ite_eq_left hF]
    simp only [simulateQ_bind, StateT.run_bind]
    rw [show ((simulateQ (implP5 S e Hp (shF S f) (f 0 • S.g))
      (setOffQ (π := π) (M := M) (offB e h τ (seedObs R1) (extractAllD S e Hp A τ.ω
        (hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ) (c0B S e h (f 0 • S.g) τ) Q N τ.u τ.vs
          (seedObs R1))) δ)).run (St5.init, L) : Id _) =
        pure ((), (setOff5 St5.init Δ δ, L)) from rfl]
    simp only [pure_bind]
    rw [implP_bImplM]
    rfl
  rw [hzB]
  have hR : SRel Δ δ (setOff5 (St5.init : St5 n π F G M) Δ δ, L) (St5.init, L) :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨o1, -, o3⟩ := joint_run S e Hp (shF S f) (f 0 • S.g) Δ δ (A.main R2.1.1) R2.2 _ _ hR
  obtain ⟨hn, hoff, -⟩ := o3
  simp only [Win5, resP5]
  rw [hoff, o1]
  refine ⟨fun q hq hqmr => ?_, hpp.2⟩
  have hrec := congrArg (fun s => (Prod.fst s).recs) hn
  simp only [normL, normS] at hrec
  have hmem := List.mem_map_of_mem (f := zδ) hq
  rw [hrec] at hmem
  obtain ⟨q', hq', hqq⟩ := List.mem_map.1 hmem
  have hm : (zδ q').m = (zδ q).m := congrArg Rec5.m hqq
  have hRR : (zδ q').R = (zδ q).R := congrArg Rec5.R hqq
  exact hpp.1 q' hq' ⟨hm.trans hqmr.1, hRR.trans hqmr.2⟩

end crux

end Frost.Fig5.PedPoP
