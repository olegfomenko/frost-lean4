import Frost.Plain.PedPoP.Eval

/-!
  # Plain FROST with PedPoP: the reduction wins when the forger does

  Against fixed signing hashes `Hp` and a fixed tape, if the extracted corrupted secrets are
  correct (their sum `Δ_C` satisfies `Δ_C • g = ∑_{ℓ ∈ C} φₗ₀`), then the reduction's run in the
  trusted-dealer game replays the seeded PedPoP run in which `h` holds the dealer's polynomial and
  every other honest participant the reduction's: the same KeyGen and, after the offsets
  `(Δ, δ)`, the same signing answers (`sᵢ + δ i` under `Y + Δ • g`). So a PedPoP forgery is a
  forgery of the reduction (`bWin_of_pp`).
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}

/-! ## The signing phase under the offsets -/

section rel

variable [DecidableEq G] [DecidableEq M] (e : Fin d ↪ Fin n)

/-- The reduction's signer state (offsets `(Δ, δ)` fixed) against the PedPoP signers' state. -/
def SRel (Δ : F) (δ : Fin n → F) (pB pP : PSt n F G M) : Prop :=
  pB.pub = pP.pub ∧ pB.used = pP.used ∧
  (pB.recs.map fun r => (r.m, r.R)) = (pP.recs.map fun r => (r.m, r.R)) ∧ pB.off = (Δ, δ) ∧
    pB.fix = true ∧ pP.off = (0, fun _ => 0)

omit [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem findPair_congr {cp : Fin n → ℕ → G × G} {pB pP : PSt n F G M} (h1 : pB.pub = pP.pub)
    (h2 : pB.used = pP.used) (i : Fin n) (B : CL n G) :
    findPair cp pB i B = findPair cp pP i B := by
  unfold findPair; rw [h1, h2]

omit [DecidableEq M] in
/-- One step of the signing phase (`jointJ`) from related signer states (`SRel Δ δ`): the dealer
game's signers with shares `sh` and key `Y`, their state holding the offsets `(Δ, δ)`, and the
PedPoP signers with shares `sh i + δ i` and key `Y + Δ • g` give the same answer and the same
seed state, and their states stay related. -/
theorem joint_step (S : Setup n F G Ctx) (Hp : PD n G M → F) (ns : Fin n → Fin K → F × F)
    (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F) (t : (QSp n π F G M).Domain)
    (st : SeedState (KD n G) F) (pB pP : PSt n F G M) (hR : SRel Δ δ pB pP) :
    ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y t).run (st, pB) : Id _).1 =
        ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).1 ∧
      ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y t).run (st, pB) : Id _).2.1 =
        ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).2.1 ∧
      SRel Δ δ ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y t).run (st, pB) :
          Id _).2.2
        ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i) (Y + Δ • S.g)
          t).run (st, pP) : Id _).2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  rcases t with (x | p) | q
  · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩
  · cases q with
    | prep i =>
      change (prepH e (π := π) K (cpair S ns) pB i).1 = (prepH e (π := π) K (cpair S ns) pP i).1 ∧
        st = st ∧ SRel Δ δ (prepH e (π := π) K (cpair S ns) pB i).2
          (prepH e (π := π) K (cpair S ns) pP i).2
      unfold prepH
      rw [h1]
      split_ifs
      · exact ⟨rfl, by trivial, rfl, h2, h3, h4, h5, h6⟩
      · exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩
    | sign i m B =>
      change (signP e S.g Hp (cpair S ns) (respR S ns sh) Y i m B pB).1 =
          (signP e S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i) (Y + Δ • S.g) i m B pP).1 ∧
        st = st ∧
        SRel Δ δ (signP e S.g Hp (cpair S ns) (respR S ns sh) Y i m B pB).2
          (signP e S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i) (Y + Δ • S.g) i m B pP).2
      unfold signP
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩
      rw [ite_eq_right hc, ite_eq_right hc, findPair_congr h1 h2]
      cases findPair (cpair S ns) pP i B with
      | none => exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩
      | some j =>
        simp only
        by_cases hnz : NZ B
        · rw [ite_eq_left hnz, ite_eq_left hnz]
          refine ⟨?_, by trivial, h1, by simp [h2], ?_, h4, rfl, h6⟩
          · rw [h4, h6]
            simp only [zero_smul, add_zero]
            unfold respR; ring_nf
          · simp only [List.map_append, List.map_cons, List.map_nil, h3, h4, h6, zero_smul,
              add_zero]
        · rw [ite_eq_right hnz, ite_eq_right hnz]; exact ⟨rfl, by trivial, h1, h2, h3, h4, h5, h6⟩

omit [DecidableEq M] in
/-- The same for a whole run of `oa` under `jointJ`: from related signer states the two runs have
equal outputs and seed states, and the final signer states are related. -/
theorem joint_run (S : Setup n F G Ctx) (Hp : PD n G M → F) (ns : Fin n → Fin K → F × F)
    (sh : Fin n → F) (Y : G) (Δ : F) (δ : Fin n → F) (oa : OracleComp (QSp n π F G M) α) :
    ∀ (st : SeedState (KD n G) F) (pB pP : PSt n F G M), SRel Δ δ pB pP →
      ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y) oa).run
          (st, pB) : Id _).1 =
        ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).1 ∧
      ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y) oa).run
          (st, pB) : Id _).2.1 =
        ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).2.1 ∧
      SRel Δ δ ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y) oa).run
          (st, pB) : Id _).2.2
        ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i)
          (Y + Δ • S.g)) oa).run (st, pP) : Id _).2.2 := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a => intro st pB pP hR; exact ⟨rfl, rfl, hR⟩
  | query_bind t k ih =>
    intro st pB pP hR
    obtain ⟨e1, e2, e3⟩ := joint_step e S Hp ns sh Y Δ δ t st pB pP hR
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    generalize ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns sh) Y t).run (st, pB) :
      Id _) = XB at e1 e2 e3 ⊢
    generalize ((jointJ e (K := K) S.g Hp (cpair S ns) (respR S ns fun i => sh i + δ i)
      (Y + Δ • S.g) t).run (st, pP) : Id _) = XP at e1 e2 e3 ⊢
    obtain ⟨aB, sB, pB'⟩ := XB
    obtain ⟨aP, sP, pP'⟩ := XP
    simp only at e1 e2 e3
    subst e1 e2
    exact ih aB sB pB' pP' e3

end rel

/-! ## The seeded PedPoP run behind the reduction -/

section crux

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

/-- The dealer's shares of the polynomial `f`. -/
def shF (f : Fin (d + 1) → F) : Fin n → F := fun i => evalCoeffs f (S.pt i)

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
    (Hp : PD n G M → F) : KGR A × SeedState (KD n G) F :=
  runSeed (subP Hp (kgComp S e A τ.ω (hbT S e h f τ))) (c0T S e h f τ, τ.u, [])

/-- The extraction is correct: the extracted secrets sum to the corrupted key part. -/
def ExtOK (A : PPForger n d π F G M) (Q N : ℕ) (f : Fin (d + 1) → F) (τ : BTape A)
    (Hp : PD n G M → F) : Prop :=
  offC e (seedObs (R1T S e h A f τ Hp)) (extractAllD S e Hp A τ.ω (hbT S e h f τ) (c0T S e h f τ)
      Q N τ.u τ.vs (seedObs (R1T S e h A f τ Hp))) • S.g =
    ∑ l, if l ∈ corrSet e then ((R1T S e h A f τ Hp).1.2.1 l).commitment 0 else 0

/-- The seeded PedPoP run with the reduction's broadcasts and cache, signing hashes `Hp`. -/
noncomputable def ppSeed (A : PPForger n d π F G M) (f : Fin (d + 1) → F)
    (ns : Fin n → Fin K → F × F) (τ : BTape A) (Hp : PD n G M → F) : Bool :=
  (runSeed (subP Hp (ppBody S e A τ.ω (aOf h f τ) ns (hbT S e h f τ)))
    (c0T S e h f τ, τ.u, [])).1

/-! ## The PedPoP key and shares from the dealer's -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Inhabited M] in
/-- The constant coefficient of `h`'s interpolated commitment `commitB S e cs Y` is the key `Y`. -/
theorem commitB_zero (cs : Fin n → F) (Y : G) : commitB S e cs Y 0 = Y :=
  Sim.simCommit_zero _ _ _ _

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  [Inhabited M] in
/-- For honest `h`, the honest shares sent to the corrupted participants in the PedPoP run with
the polynomials `aOf h f τ` are the ones the reduction sends (`hsB`, with the dealer's corrupted
shares for `h`). -/
theorem hShares_aOf {A : PPForger n d π F G M} (hh : h ∉ corrSet e) (f : Fin (d + 1) → F)
    (τ : BTape A) : hShares S e (aOf h f τ) = hsB S e h (corrupt e (shF S f)) τ := by
  funext i l
  unfold hShares hsB aOf corrupt shF
  split_ifs with h1 h2 h3 <;> simp_all [Function.update_of_ne]

/-- A sum over participants split into `h`, the other honest ones, and the corrupted ones. -/
theorem sum_split {β : Type} [AddCommMonoid β] (hh : h ∉ corrSet e) (xh : β) (xo xc : Fin n → β) :
    ∑ l, (if l ∈ corrSet e then xc l else if l = h then xh else xo l) =
      xh + ∑ l, (if l ∈ corrSet e ∨ l = h then 0 else xo l) +
        ∑ l, (if l ∈ corrSet e then xc l else 0) := by
  rw [add_assoc, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← Finset.add_sum_erase Finset.univ
    (fun l => (if l ∈ corrSet e ∨ l = h then 0 else xo l) + (if l ∈ corrSet e then xc l else 0))
    (Finset.mem_univ h)]
  simp only [hh, ite_true, ite_false, or_true, zero_add, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlh : l ≠ h := Finset.ne_of_mem_erase hl
  by_cases hc : l ∈ corrSet e <;> simp [hc, hlh]

omit [DecidableEq F] [DecidableEq M] [SampleableType F] [Inhabited M] [DecidableEq G] in
/-- For honest `h`, the PedPoP key for the reduction's broadcasts `hbT` and corrupted broadcasts
`bc` is the dealer's key `f 0 • g`, plus the other honest participants' secrets times `g`, plus
the corrupted participants' constant commitments. -/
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
/-- For honest `h`, the PedPoP signing share of `i` (polynomials `aOf h f τ`, corrupted shares
`rcs`) is the dealer's share `shF S f i` plus the reduction's share offset `δB S e h τ rcs i`. -/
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

/-! ## The reduction wins -/

/-- **The reduction wins when the seeded PedPoP run does and the extraction is correct.** -/
theorem bWin_of_pp (hh : h ∉ corrSet e) (A : PPForger n d π F G M) (Q N : ℕ)
    (f : Fin (d + 1) → F) (ns : Fin n → Fin K → F × F) (Hp : PD n G M → F) (τ : BTape A)
    (hext : ExtOK S e h A Q N f τ Hp) (hpp : ppSeed S e h A f ns τ Hp = true) :
    Win S (outH Hp (oaGame S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns))
      (outH Hp (oaGame S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns)).c := by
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
  have hout := oaGame_out S e (toB S e h A Q N) τ (shF S f) (f 0 • S.g) ns Hp
  rw [hout]
  have hzB : gameP e (K := K) S.g (toB S e h A Q N) τ Hp (cpair S ns) (respR S ns (shF S f))
      (corrupt e (shF S f)) (f 0 • S.g) (fun i => shF S f i • S.g) =
      (fun r => (r.1, r.2.2)) ((simulateQ (jointJ e (K := K) S.g Hp (cpair S ns)
        (respR S ns (shF S f)) (f 0 • S.g)) (A.main R2.1.1)).run
          (R2.2, setOffH PSt.init Δ δ) : Id _) := by
    unfold gameP
    change ((simulateQ (implP e (π := π) (K := K) S.g Hp (cpair S ns) (respR S ns (shF S f))
      (f 0 • S.g)) (bMain S e h A Q N τ (corrupt e (shF S f)) (f 0 • S.g))).run PSt.init :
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
    rw [show ((simulateQ (implP e (π := π) (K := K) S.g Hp (cpair S ns) (respR S ns (shF S f))
      (f 0 • S.g)) (setOffQ (offB e h τ (seedObs R1) (extractAllD S e Hp A τ.ω
        (hbsB S e h (corrupt e (shF S f)) (f 0 • S.g) τ) (c0B S e h (f 0 • S.g) τ) Q N τ.u τ.vs
          (seedObs R1))) δ)).run PSt.init : Id _) = pure ((), setOffH PSt.init Δ δ) from rfl]
    simp only [pure_bind]
    rw [implP_bImplM]
    rfl
  rw [hzB]
  have hR : SRel Δ δ (setOffH (PSt.init : PSt n F G M) Δ δ) PSt.init :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o1, -, o3⟩ := joint_run e (K := K) S Hp ns (shF S f) (f 0 • S.g) Δ δ (A.main R2.1.1)
    R2.2 _ _ hR
  obtain ⟨-, -, hrecs, hoff, -, -⟩ := o3
  simp only [Win, resP]
  rw [hoff, o1]
  refine ⟨fun q hq hqmr => ?_, hpp.2⟩
  have hmem := List.mem_map_of_mem (f := fun r : Rec n F G M => (r.m, r.R)) hq
  rw [hrecs] at hmem
  obtain ⟨q', hq', hqq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at hqq
  exact hpp.1 q' hq' ⟨hqq.1.trans hqmr.1, hqq.2.trans hqmr.2⟩

end crux

end Frost.Plain.PedPoP
