import Frost.Inter.PedPoP.Eval

/-!
  # FROST-Interactive with PedPoP: the reduction wins when the forger does

  Against fixed signing hashes `Hp` and a fixed tape, if the extracted corrupted secrets are
  correct (their sum `Δ_C` satisfies `Δ_C • g = ∑_{ℓ ∈ C} φₗ₀`), then the reduction's run in the
  trusted-dealer game replays the seeded PedPoP run in which `h` holds the dealer's polynomial and
  every other honest participant the reduction's: the same KeyGen and, after the offsets
  `(Δ, δ)`, the same signing answers (`sᵢ + δ i` under `Y + Δ • g`). So a PedPoP forgery is a
  forgery of the reduction (`bWin_of_pp`).
-/

open OracleComp OracleSpec

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}

/-! ## The two honest states, related through the offsets -/

section rel

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The reduction's honest state (offsets `(Δ, δ)` fixed) against the PedPoP honest state. -/
def SRel (Δ : F) (δ : Fin n → F) (pB pP : ISt n F G M) : Prop :=
  pB.nxt = pP.nxt ∧ pB.slots = pP.slots ∧ pB.pend = pP.pend ∧ pB.used = pP.used ∧
  pB.sess = pP.sess ∧
  (pB.recs.map fun r => (r.m, r.R)) = (pP.recs.map fun r => (r.m, r.R)) ∧ pB.off = (Δ, δ) ∧
    pB.fix = true ∧ pP.off = (0, fun _ => 0)

omit [DecidableEq M] in
/-- One request of the signing phase preserves `SRel`. From related honest states `pB`, `pP` and
the same seed state, the dealer-game handler (shares `sh`, key `Y`, offsets `(Δ, δ)` held in `pB`)
and the PedPoP handler (shares `sh i + δ i`, key `Y + Δ • g`, no offsets) give the same answer and
the same seed state, and the new honest states are again related. -/
theorem joint_step (Hp : IDom n π F G M → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F)
    (t : (QSp n π F G M).Domain) (st : SeedState (KD n G) F) (pB pP : ISt n F G M)
    (hR : SRel Δ δ pB pP) :
    ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y t).run (st, pB) : Id _).1 =
        ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).1 ∧
      ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y t).run (st, pB) : Id _).2.1 =
        ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).2.1 ∧
      SRel Δ δ ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y t).run (st, pB) :
          Id _).2.2
        ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hR
  rcases t with (x | p) | q
  · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · cases q with
    | prep1 i =>
      change (prep1P S e (K := K) (honR S ns ks) Hp i pB).1 =
          (prep1P S e (K := K) (honR S ns ks) Hp i pP).1 ∧ st = st ∧
        SRel Δ δ (prep1P S e (K := K) (honR S ns ks) Hp i pB).2
          (prep1P S e (K := K) (honR S ns ks) Hp i pP).2
      unfold prep1P
      rw [h1, h3]
      split_ifs
      · exact ⟨rfl, rfl, rfl, h2, rfl, h4, h5, h6, h7, h8, h9⟩
      · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    | prep2 i Ks =>
      change (prep2P (honR S ns ks) Hp i Ks pB).1 = (prep2P (honR S ns ks) Hp i Ks pP).1 ∧
        st = st ∧ SRel Δ δ (prep2P (honR S ns ks) Hp i Ks pB).2
          (prep2P (honR S ns ks) Hp i Ks pP).2
      unfold prep2P
      rw [h3]
      split
      · split_ifs
        · exact ⟨rfl, by trivial, h1, h2, rfl, h4, h5, h6, h7, h8, h9⟩
        · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    | prep3 i LJ =>
      change (prep3P S Hp i LJ pB).1 = (prep3P S Hp i LJ pP).1 ∧ st = st ∧
        SRel Δ δ (prep3P S Hp i LJ pB).2 (prep3P S Hp i LJ pP).2
      unfold prep3P
      rw [h3]
      split
      · split
        · refine ⟨rfl, by trivial, h1, ?_, rfl, h4, h5, h6, h7, h8, h9⟩
          simp only [h2]
        · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    | sign1 i m B =>
      change (sign1P e (honR S ns ks) Hp i m B pB).1 = (sign1P e (honR S ns ks) Hp i m B pP).1 ∧
        st = st ∧ SRel Δ δ (sign1P e (honR S ns ks) Hp i m B pB).2
          (sign1P e (honR S ns ks) Hp i m B pP).2
      unfold sign1P
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [ite_eq_right hc, ite_eq_right hc, show findSlot (honR S ns ks).pub pB i B =
        findSlot (honR S ns ks).pub pP i B by unfold findSlot; rw [h2, h4]]
      cases findSlot (honR S ns ks).pub pP i B with
      | none => exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      | some j =>
        simp only
        split_ifs
        · exact ⟨rfl, by trivial, h1, h2, h3, by simp [h4], by simp [h5], h6, h7, h8, h9⟩
        · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    | sign2 i j ρs =>
      change (sign2P S (honR S ns ks) Hp (respRI S ns sh) Y i j ρs pB).1 =
          (sign2P S (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i) (Y + Δ • S.g) i j ρs
            pP).1 ∧ st = st ∧
        SRel Δ δ (sign2P S (honR S ns ks) Hp (respRI S ns sh) Y i j ρs pB).2
          (sign2P S (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i) (Y + Δ • S.g) i j ρs
            pP).2
      unfold sign2P
      rw [h5]
      split
      · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · have hcl : (closeS pB i j).sess = (closeS pP i j).sess := by unfold closeS; rw [h5]
        split_ifs
        · refine ⟨?_, by trivial, h1, h2, h3, h4, hcl, ?_, h7, rfl, h9⟩
          · rw [h7, h9]
            simp only [zero_smul, add_zero]
            unfold respRI; ring_nf
          · simp only [List.map_append, List.map_cons, List.map_nil, h6, h7, h9, zero_smul,
              add_zero]
        · exact ⟨rfl, by trivial, h1, h2, h3, h4, hcl, h6, h7, h8, h9⟩

omit [DecidableEq M] in
/-- `joint_step` for a whole signing phase `oa`: the two `jointJ` runs from related honest states
and the same seed state return the same output and the same seed state, and end in related honest
states. -/
theorem joint_run (Hp : IDom n π F G M → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F)
    (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pB pP : ISt n F G M), SRel Δ δ pB pP →
      ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y) oa).run
          (st, pB) : Id _).1 =
        ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).1 ∧
      ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y) oa).run
          (st, pB) : Id _).2.1 =
        ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).2.1 ∧
      SRel Δ δ ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y) oa).run
          (st, pB) : Id _).2.2
        ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).2.2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pB pP hR; exact ⟨rfl, rfl, hR⟩
  | query_bind t k ih =>
    intro st pB pP hR
    obtain ⟨e1, e2, e3⟩ := joint_step S e Hp ns ks sh Y Δ δ t st pB pP hR
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    generalize ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns sh) Y t).run (st, pB) :
      Id _) = XB at e1 e2 e3 ⊢
    generalize ((jointJ S e (K := K) (honR S ns ks) Hp (respRI S ns fun i => sh i + δ i)
      (Y + Δ • S.g) t).run (st, pP) : Id _) = XP at e1 e2 e3 ⊢
    obtain ⟨aB, sB, pB'⟩ := XB
    obtain ⟨aP, sP, pP'⟩ := XP
    simp only at e1 e2 e3
    subst e1 e2
    exact ih aB sB pB' pP' e3

end rel

/-! ## The PedPoP run replayed by the reduction -/

section crux

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

/-- The honest polynomials of the PedPoP run: `f` for `h`, the reduction's for the others. -/
def aOf {A : PPForger n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    Fin n → Fin (d + 1) → F :=
  Function.update τ.aT h f

/-- The reduction's honest broadcasts for the dealer polynomial `f` and tape `τ`. -/
noncomputable def hbT {A : PPForger n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    Fin n → Round1Msg (d + 1) F G :=
  hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ

/-- The reduction's programmed cache. -/
def c0T {A : PPForger n d π F G M} (f : Fin (d + 1) → F) (τ : BTape A) :
    (KD n G →ₒ F).QueryCache :=
  c0B S e h (f 0 • S.g) τ

/-- The seeded KeyGen round 1 with the verification, signing hashes `Hp`. -/
noncomputable def R1T (A : PPForger n d π F G M) (f : Fin (d + 1) → F) (τ : BTape A)
    (Hp : IDom n π F G M → F) : KGR A × SeedState (KD n G) F :=
  runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, [])

/-- The extraction is correct: the extracted secrets sum to the corrupted key part. -/
def ExtOK (A : PPForger n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F) (τ : BTape A)
    (Hp : IDom n π F G M → F) : Prop :=
  offC e (seedObs (R1T S e h A f τ Hp)) (extractAllD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ)
      Q N τ.u τ.vs (seedObs (R1T S e h A f τ Hp))) • S.g =
    ∑ l, if l ∈ corrSet e then ((R1T S e h A f τ Hp).1.2.1 l).commitment 0 else 0

/-- The seeded PedPoP run with the reduction's broadcasts and cache, signing hashes `Hp`. -/
noncomputable def ppSeed (A : PPForger n d π F G M) (f : Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (τ : BTape A)
    (Hp : IDom n π F G M → F) : Bool :=
  (runSeed (subP Hp (ppBody S e A τ.ω (aOf h f τ) ns ks (hbT S e h f τ)))
    (c0T S e h f τ, τ.u, [])).1

/-! ## KeyGen: the same shares, key and signing shares -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] in
/-- For honest `h`, the honest shares sent to the corrupted participants in the PedPoP run with
polynomials `aOf h f τ` are the reduction's `hsB`, which takes `h`'s from the dealer's corrupted
shares of `f`. -/
theorem hShares_aOf {A : PPForger n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) : hShares S e (aOf h f τ) = hsB S e h (corrupt e (shF S f)) τ := by
  funext i l
  unfold hShares hsB aOf corrupt shF
  split_ifs with h1 h2 h3 <;> simp_all [Function.update_of_ne]

omit [DecidableEq F] [DecidableEq M] [SampleableType F] [Inhabited M] [DecidableEq G] in
/-- For honest `h`, the PedPoP key of the reduction's honest broadcasts `hbT` and any corrupted
broadcasts `bc` is the dealer's key `f 0 • g`, plus `g` times the other honest participants'
secrets, plus the corrupted commitments' constant terms. With `ExtOK` this is `Y + Δ • g` for the
reduction's key offset `Δ = offB`. -/
theorem keyPP_eq {A : PPForger n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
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
/-- For honest `h`, the PedPoP signing share of `i` in the run with polynomials `aOf h f τ` and
corrupted shares `rcs` is the dealer's share `shF S f i` plus the reduction's share offset
`δB S e h τ rcs i`. -/
theorem shareOf_eq {A : PPForger n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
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

/-! ## A PedPoP forgery is the reduction's -/

/-- **The reduction wins when the seeded PedPoP run does and the extraction is correct.** -/
theorem bWin_of_pp (hh : h ∉ corrSet e) (A : PPForger n d π F G M) (Q N : ℕ)
    (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (Hp : IDom n π F G M → F) (τ : BTape A)
    (hext : ExtOK S e h A Q N f τ Hp) (hpp : ppSeed S e h A f ns ks τ Hp = true) :
    WinI S (outH Hp (oaI S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns ks))
      (outH Hp (oaI S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns ks)).c := by
  -- the PedPoP side
  have eR1 : runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, []) =
      R1T S e h A f τ Hp := rfl
  unfold ppSeed ppBody at hpp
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
  have hout := oaI_out S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns ks Hp
  rw [hout]
  have hzB : gamePI S e (K := K) (toB S e h A Q N) τ (honR S ns ks) Hp (respRI S ns (shF S f))
      (corrupt e (shF S f)) (f 0 • S.g) (fun i => shF S f i • S.g) =
      (fun r => (r.1, r.2.2)) ((simulateQ (jointJ S e (K := K) (honR S ns ks) Hp
        (respRI S ns (shF S f)) (f 0 • S.g)) (A.main R2.1.1)).run
          (R2.2, setOffI ISt.init Δ δ) : Id _) := by
    unfold gamePI
    change ((simulateQ (implPI S e (π := π) (K := K) (honR S ns ks) Hp (respRI S ns (shF S f))
      (f 0 • S.g)) (bMain S e h A Q N τ (corrupt e (shF S f)) (f 0 • S.g))).run ISt.init :
        Id _) = _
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
    rw [show ((simulateQ (implPI S e (π := π) (K := K) (honR S ns ks) Hp (respRI S ns (shF S f))
      (f 0 • S.g)) (setOffQ (offB e h τ (seedObs R1) (extractAllD S e Hp A τ.ω
        (hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ) (c0B S e h (f 0 • S.g) τ) Q N τ.u τ.vs
          (seedObs R1))) δ)).run ISt.init : Id _) = pure ((), setOffI ISt.init Δ δ) from rfl]
    simp only [pure_bind]
    rw [implP_bImplM]
    rfl
  rw [hzB]
  have hR : SRel Δ δ (setOffI (ISt.init : ISt n F G M) Δ δ) ISt.init :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o1, -, o3⟩ := joint_run S e (K := K) Hp ns ks (shF S f) (f 0 • S.g) Δ δ
    (A.main R2.1.1) R2.2 _ _ hR
  obtain ⟨-, -, -, -, -, hrecs, hoff, -, -⟩ := o3
  simp only [WinI, resPI]
  rw [hoff, o1]
  refine ⟨fun q hq hqmr => ?_, hpp.2⟩
  have hmem := List.mem_map_of_mem (f := fun r : IRec n F G M => (r.m, r.R)) hq
  rw [hrecs] at hmem
  obtain ⟨q', hq', hqq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at hqq
  exact hpp.1 q' hq' ⟨hqq.1.trans hqmr.1, hqq.2.trans hqmr.2⟩

end crux

end Frost.Inter.PedPoP
