import Frost.Inter.Analysis
import Frost.Inter.Lazy

/-!
  # FROST-Interactive: the reduction as one computation

  `coreI` runs the forger twice (the second time with the answer at the forgery's `H₂` point
  replaced by `c'`) against the reduction's handler `implCI`, which answers hash queries with a
  hash oracle and every response with one discrete-log query, then solves every tuple. `redI`
  samples the random oracle lazily. With the true discrete-log oracle it is distributed as the
  eager analysis object `outBI` (`redI_sim`).
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- Hash queries on the interactive domain and discrete-log queries. -/
abbrev ICS (n π : ℕ) (F G M : Type) := CSpecD (IDom n π F G M) F G

/-- The reduction's handler for one run; `ro` answers hash queries. -/
noncomputable def implCI (ro : IDom n π F G M → OracleComp (ICS n π F G M) F) (hn : Hon n F G)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) :
    QueryImpl (ISp n π F G M) (StateT (ISt n F G M) (OracleComp (ICS n π F G M)))
  | .inl y => liftM (ro y)
  | .inr (.prep1 i) => fun st =>
    if i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i + π ≤ K then do
      let Kh ← ro (pThree fun k : Fin π => ktOf S (hn.pub i (st.nxt i + k)) (hn.k i (st.nxt i + k)))
      pure (some Kh, { st with
        nxt := Function.update st.nxt i (st.nxt i + π)
        pend := Function.update st.pend i (some ⟨st.nxt i, Kh, none, fun _ => 0⟩) })
    else pure (none, st)
  | .inr (.prep2 i Ks) => fun st =>
    match st.pend i with
    | some p =>
      if p.Φ = none then do
        let Φ ← ro (pPhi (Function.update Ks i p.Kh))
        let c ← ro (pFour i Φ)
        pure (some (fun k : Fin π => hn.pub i (p.start + k),
            fun k : Fin π => ((hn.k i (p.start + k)).1 + (hn.ab i (p.start + k)).1 * c,
              (hn.k i (p.start + k)).2 + (hn.ab i (p.start + k)).2 * c)),
          { st with
            pend := Function.update st.pend i
              (some { p with Φ := some Φ, Ks := Function.update Ks i p.Kh }) })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.prep3 i LJ) => fun st =>
    match st.pend i with
    | some p =>
      match p.Φ with
      | some Φ => do
        let ok ← (othersI i).allM fun l => do
          let c ← ro (pFour l Φ)
          let Kl ← ro (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
          pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = p.Ks l))
        pure (ok, { st with
          pend := Function.update st.pend i none
          slots := if ok then Function.update st.slots i
            (st.slots i ++ (List.range π).map fun k => p.start + k) else st.slots })
      | none => pure (false, st)
    | none => pure (false, st)
  | .inr (.sign1 i m B) => fun st =>
    if i ∈ corrSet e then pure (none, st) else
    match findSlot hn.pub st i B with
    | none => pure (none, st)
    | some j =>
      if NZL i B then do
        let hρ ← ro (pRho m B)
        pure (some ((hn.ab i j).1 + (hn.ab i j).2 * hρ), { st with
          used := (i, j) :: st.used
          sess := Function.update st.sess i (Function.update (st.sess i) j (some (m, B, hρ))) })
      else pure (none, st)
  | .inr (.sign2 i j ρs) => fun st =>
    match st.sess i j with
    | none => pure (none, st)
    | some (m, B, hρ) =>
      if VrfOk S i B hρ ρs then do
        let c ← ro (pTwo (gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ)))
          (chal 0 + st.off.1 • S.g) m)
        let z ← dlD (D := IDom n π F G M)
          (ptI S e chal σ i j B ((hn.ab i j).1 + (hn.ab i j).2 * hρ) c)
        pure (some (z + lamI S B i * st.off.2 i * c), { closeS st i j with
          recs := st.recs ++ [⟨i, j, m, B, hρ, (hn.ab i j).1 + (hn.ab i j).2 * hρ, c,
            z + lamI S B i * st.off.2 i * c, st.off.2 i,
            gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ))⟩]
          fix := true })
      else pure (none, closeS st i j)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffI st Δ δ)

/-- Hash queries with the answer at `x` replaced by `c'`. -/
def ovRoI (x : IDom n π F G M) (c' : F) (y : IDom n π F G M) : OracleComp (ICS n π F G M) F :=
  if y = x then pure c' else roD y

/-! ### Deterministic evaluation -/

omit [DecidableEq M] [DecidableEq F] in
theorem evalKD_ro (Kf : IDom n π F G M → F) (y : IDom n π F G M) (T : Finset G) :
    evalKD S.g Kf (roD (G := G) y) T = (Kf y, T) := by
  classical
  rw [show roD (F := F) (G := G) y = roD y >>= pure from (bind_pure _).symm, evalKD_ro_bind]; rfl

omit [DecidableEq M] [DecidableEq F] in
theorem evalKD_dl (Kf : IDom n π F G M → F) (P : G) (T : Finset G) :
    evalKD S.g Kf (dlD (D := IDom n π F G M) P) T = (dlogOf S.g P, insert P T) := by
  classical
  rw [show dlD (D := IDom n π F G M) (F := F) P = dlD P >>= pure from (bind_pure _).symm,
    evalKD_dl_bind]; rfl

theorem evalKD_ovRoI (Kf : IDom n π F G M → F) (x : IDom n π F G M) (c' : F)
    (y : IDom n π F G M) (T : Finset G) :
    evalKD S.g Kf (ovRoI x c' y) T = (Function.update Kf x c' y, T) := by
  unfold ovRoI
  split_ifs with hy
  · subst hy; simp
  · rw [evalKD_ro, Function.update_of_ne hy]

omit [DecidableEq M] [DecidableEq F] in
theorem evalKD_mapM_gen (Kf : IDom n π F G M → F) {α β : Type}
    (f : α → OracleComp (ICS n π F G M) β) (fP : α → β) (cP : α → Finset G) [DecidableEq α]
    (hf : ∀ a T, evalKD S.g Kf (f a) T = (fP a, T ∪ cP a)) (xs : List α) :
    ∀ T, evalKD S.g Kf (xs.mapM f) T = (xs.map fP, T ∪ xs.toFinset.biUnion cP) := by
  classical
  induction xs with
  | nil => intro T; simp
  | cons a as ih =>
    intro T
    simp only [List.mapM_cons, evalKD_bind, hf, ih, evalKD_pure, List.map_cons,
      List.toFinset_cons, Finset.biUnion_insert]
    rw [Finset.union_assoc]

omit [DecidableEq M] in
theorem evalKD_allM (Kf K' : IDom n π F G M → F)
    (ro : IDom n π F G M → OracleComp (ICS n π F G M) F)
    (hro : ∀ y T, evalKD S.g Kf (ro y) T = (K' y, T)) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs : List (Fin n)) (T : Finset G) :
    evalKD S.g Kf (xs.allM fun l => do
        let c ← ro (pFour l Φ)
        let Kl ← ro (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) T =
      (xs.all (batchOk S K' Φ Ks LJ), T) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM_cons, List.all_cons]
    simp only [bind_assoc, pure_bind]
    rw [evalKD_bind, hro, evalKD_bind, hro]
    dsimp only
    unfold batchOk
    by_cases h1 : (∀ k, NZT ((LJ x).1 k)) ∧
        K' (pThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) (K' (pFour x Φ))) = Ks x
    · have hd := decide_eq_true h1
      rw [ite_eq_left hd, hd, Bool.true_and]; exact ih
    · have hd := decide_eq_false h1
      rw [ite_eq_right (by rw [hd]; simp), hd, Bool.false_and, evalKD_pure]

omit [DecidableEq M] [DecidableEq F] in
theorem ptsOfI_congr (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) {st st' : ISt n F G M}
    (h : st'.recs = st.recs) : ptsOfI S e chal σ st' = ptsOfI S e chal σ st := by
  unfold ptsOfI; rw [h]

omit [DecidableEq M] in
theorem implCI_step (Kf K' : IDom n π F G M → F)
    (ro : IDom n π F G M → OracleComp (ICS n π F G M) F)
    (hro : ∀ y T, evalKD S.g Kf (ro y) T = (K' y, T)) (hn : Hon n F G)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (t : (ISp n π F G M).Domain)
    (st : ISt n F G M) (T : Finset G) (hT : ptsOfI S e chal σ st ⊆ T) :
    evalKD S.g Kf ((implCI S e ro hn chal σ t).run st) T =
      (((implPI S e (K := K) hn K' (respDI S e chal σ) (chal 0) t).run st : Id _),
        T ∪ ptsOfI S e chal σ ((implPI S e (K := K) hn K' (respDI S e chal σ) (chal 0) t).run
          st : Id _).2) := by
  classical
  have hkeep : ∀ st' : ISt n F G M, st'.recs = st.recs → T ∪ ptsOfI S e chal σ st' = T :=
    fun st' h => by rw [ptsOfI_congr S e chal σ h, Finset.union_eq_left.mpr hT]
  rcases t with y | q
  · change evalKD S.g Kf ((liftM (ro y) : StateT (ISt n F G M) (OracleComp (ICS n π F G M)) F
      ).run st) T = ((K' y, st), T ∪ ptsOfI S e chal σ st)
    rw [StateT.run_monadLift]
    simp only [monadLift_self]
    rw [evalKD_bind, hro, evalKD_pure, Finset.union_eq_left.mpr hT]
  · cases q with
    | prep1 i =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.prep1 i))) st) T =
        (prep1P S e (K := K) hn K' i st, T ∪ ptsOfI S e chal σ (prep1P S e (K := K) hn K' i st).2)
      simp only [implCI, prep1P]
      split_ifs
      · rw [evalKD_bind, hro, evalKD_pure]; dsimp only; (rw [hkeep] ; rfl)
      · rw [evalKD_pure]; (rw [hkeep] ; rfl)
    | prep2 i Ks =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.prep2 i Ks))) st) T =
        (prep2P hn K' i Ks st, T ∪ ptsOfI S e chal σ (prep2P hn K' i Ks st).2)
      simp only [implCI, prep2P]
      rcases hp : st.pend i with _ | p
      · simp only; rw [evalKD_pure]; (rw [hkeep] ; rfl)
      · simp only
        split_ifs
        · rw [evalKD_bind, hro, evalKD_bind, hro, evalKD_pure]; dsimp only; (rw [hkeep] ; rfl)
        · rw [evalKD_pure]; (rw [hkeep] ; rfl)
    | prep3 i LJ =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.prep3 i LJ))) st) T =
        (prep3P S K' i LJ st, T ∪ ptsOfI S e chal σ (prep3P S K' i LJ st).2)
      simp only [implCI, prep3P]
      rcases hp : st.pend i with _ | p
      · simp only; rw [evalKD_pure]; (rw [hkeep] ; rfl)
      · simp only
        rcases hΦ : p.Φ with _ | Φ
        · simp only; rw [evalKD_pure]; (rw [hkeep] ; rfl)
        · simp only
          rw [evalKD_bind, evalKD_allM S Kf K' ro hro, evalKD_pure]; dsimp only; (rw [hkeep] ; rfl)
    | sign1 i m B =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.sign1 i m B))) st) T =
        (sign1P e hn K' i m B st, T ∪ ptsOfI S e chal σ (sign1P e hn K' i m B st).2)
      simp only [implCI, sign1P]
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc, evalKD_pure]; (rw [hkeep] ; rfl)
      rw [ite_eq_right hc, ite_eq_right hc]
      rcases hf : findSlot hn.pub st i B with _ | j
      · simp only; rw [evalKD_pure]; (rw [hkeep] ; rfl)
      · simp only
        split_ifs
        · rw [evalKD_bind, hro, evalKD_pure]; dsimp only; (rw [hkeep] ; rfl)
        · rw [evalKD_pure]; (rw [hkeep] ; rfl)
    | sign2 i j ρs =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.sign2 i j ρs))) st) T =
        (sign2P S hn K' (respDI S e chal σ) (chal 0) i j ρs st,
          T ∪ ptsOfI S e chal σ (sign2P S hn K' (respDI S e chal σ) (chal 0) i j ρs st).2)
      simp only [implCI, sign2P]
      rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩
      · simp only; rw [evalKD_pure]; (rw [hkeep] ; rfl)
      · simp only
        split_ifs
        · rw [evalKD_bind, hro, evalKD_bind, evalKD_dl, evalKD_pure]
          dsimp only
          simp only [respDI, Prod.mk.injEq, true_and]
          unfold ptsOfI
          simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          rw [← Finset.union_assoc, Finset.union_eq_left.mpr (show (List.map (fun r =>
            ptI S e chal σ r.i r.j r.B r.ρ r.c) st.recs).toFinset ⊆ T from hT),
            Finset.union_singleton]
        · rw [evalKD_pure]; (rw [hkeep] ; rfl)
    | setOff Δ δ =>
      change evalKD S.g Kf ((implCI S e ro hn chal σ (.inr (.setOff Δ δ))) st) T =
        (((), setOffI st Δ δ), T ∪ ptsOfI S e chal σ (setOffI st Δ δ))
      simp only [implCI]
      rw [evalKD_pure, hkeep]
      unfold setOffI; split_ifs <;> rfl

omit [DecidableEq M] in
theorem implPI_recs_mono (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) {α : Type}
    (oa : OracleComp (ISp n π F G M) α) (st : ISt n F G M) :
    ∀ r ∈ st.recs,
      r ∈ ((simulateQ (implPI S e (K := K) hn H resp Y) oa).run st : Id _).2.recs := by
  refine sim_inv_id _ (fun st' => ∀ r ∈ st.recs, r ∈ st'.recs) (fun t st' hI => ?_) oa st
    (fun r hr => hr)
  intro r hr
  have := hI r hr
  rcases t with x | q
  · exact this
  · cases q with
    | prep1 i =>
      change r ∈ (prep1P S e (K := K) hn H i st').2.recs
      unfold prep1P; split_ifs <;> exact this
    | prep2 i Ks =>
      change r ∈ (prep2P hn H i Ks st').2.recs
      unfold prep2P; split <;> (try split_ifs) <;> exact this
    | prep3 i LJ =>
      change r ∈ (prep3P S H i LJ st').2.recs
      unfold prep3P; split <;> (try split) <;> exact this
    | sign1 i m B =>
      change r ∈ (sign1P e hn H i m B st').2.recs
      unfold sign1P
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact this
      · rw [ite_eq_right hc]
        split
        · exact this
        · split_ifs <;> exact this
    | sign2 i j ρs =>
      change r ∈ (sign2P S hn H resp Y i j ρs st').2.recs
      unfold sign2P
      split
      · exact this
      · split_ifs
        · exact List.mem_append_left _ this
        · exact this
    | setOff Δ δ =>
      change r ∈ (setOffI st' Δ δ).recs
      unfold setOffI; split_ifs <;> exact this

omit [DecidableEq M] [DecidableEq F] in
theorem ptsOfI_mono (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) {st st' : ISt n F G M}
    (h' : ∀ r ∈ st.recs, r ∈ st'.recs) : ptsOfI S e chal σ st ⊆ ptsOfI S e chal σ st' := by
  intro P hP
  unfold ptsOfI at hP ⊢
  simp only [List.mem_toFinset, List.mem_map] at hP ⊢
  obtain ⟨r, hr, rfl⟩ := hP
  exact ⟨r, h' r hr, rfl⟩

omit [DecidableEq M] in
theorem implCI_run (Kf K' : IDom n π F G M → F) (ro : IDom n π F G M → OracleComp (ICS n π F G M) F)
    (hro : ∀ y T, evalKD S.g Kf (ro y) T = (K' y, T)) (hn : Hon n F G)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) {α : Type}
    (oa : OracleComp (ISp n π F G M) α) :
    ∀ st T, ptsOfI S e chal σ st ⊆ T →
      evalKD S.g Kf ((simulateQ (implCI S e ro hn chal σ) oa).run st) T =
        (((simulateQ (implPI S e (K := K) hn K' (respDI S e chal σ) (chal 0)) oa).run st : Id _),
          T ∪ ptsOfI S e chal σ ((simulateQ (implPI S e (K := K) hn K' (respDI S e chal σ)
            (chal 0)) oa).run st : Id _).2) := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st T hT
    rw [simulateQ_pure, StateT.run_pure, evalKD_pure]
    change _ = ((a, st), T ∪ ptsOfI S e chal σ st)
    rw [Finset.union_eq_left.mpr hT]
  | query_bind t k ih =>
    intro st T hT
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [evalKD_bind, implCI_step S e Kf K' ro hro hn chal σ t st T hT]
    set st' := ((implPI S e (K := K) hn K' (respDI S e chal σ) (chal 0) t).run st : Id _)
    rw [ih st'.1 st'.2 _ Finset.subset_union_right]
    congr 1
    rw [Finset.union_assoc, Finset.union_eq_right.mpr (ptsOfI_mono S e chal σ
      (implPI_recs_mono S e hn K' (respDI S e chal σ) (chal 0) (k st'.1) st'.2))]
    rfl

/-! ### Solving -/

/-- Solving tuple `(i, j)`, with discrete-log queries. -/
noncomputable def solveCI (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (r₁ r₂ : Option (IRec n F G M)) (i : Fin n) (j : ℕ) : OracleComp (ICS n π F G M) (F × F) :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      pure (wOfI S e y σ a - a.ρ * ((wOfI S e y σ a - wOfI S e y σ b) / (a.ρ - b.ρ)),
        (wOfI S e y σ a - wOfI S e y σ b) / (a.ρ - b.ρ))
    else do let e' ← dlD (chalPair chal i j).2; pure (wOfI S e y σ a - a.ρ * e', e')
  | some a, none => do let e' ← dlD (chalPair chal i j).2; pure (wOfI S e y σ a - a.ρ * e', e')
  | none, some b => do let e' ← dlD (chalPair chal i j).2; pure (wOfI S e y σ b - b.ρ * e', e')
  | none, none => do
    let dd ← dlD (chalPair chal i j).1
    let e' ← dlD (chalPair chal i j).2
    pure (dd, e')

/-- Solving every tuple, in the order of `pairsL`. -/
noncomputable def solveAllI (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (L₁ L₂ : List (IRec n F G M)) :
    OracleComp (ICS n π F G M) (List ((Fin n × ℕ) × (F × F))) :=
  (pairsL n K).mapM fun p => do
    let s ← solveCI S e (π := π) chal y σ (findRI L₁ p.1 p.2) (findRI L₂ p.1 p.2) p.1 p.2
    pure (p, s)

/-- **The reduction's computation**: both runs of the forger (the second with the answer at the
forgery's point replaced by `c'`), then the solving. -/
noncomputable def coreI (A : IForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) (c' : F) :
    OracleComp (ICS n π F G M) (Fin (2 * (n * K) + 1) → F) := do
  let z₁ ← (simulateQ (implCI S e roD (honB S chal τ κ) chal σ)
    (A.main ω (csB e σ) (chal 0) (shareG S e (chal 0) σ))).run ISt.init
  let x : IDom n π F G M := pTwo z₁.1.2.1 (chal 0 + z₁.2.off.1 • S.g) z₁.1.1
  let hx ← roD x
  let z₂ ← (simulateQ (implCI S e (ovRoI x c') (honB S chal τ κ) chal σ)
    (A.main ω (csB e σ) (chal 0) (shareG S e (chal 0) σ))).run ISt.init
  let y := (z₁.1.2.2 - z₂.1.2.2) / (hx - c') - z₁.2.off.1
  let sols ← solveAllI S e chal y σ z₁.2.recs z₂.2.recs
  pure (assemble y (lookupSol sols))

omit [DecidableEq M] in
theorem solveCI_eval (Kf : IDom n π F G M → F) (chal : Fin (2 * (n * K) + 1) → G) (y : F)
    (σ : Fin d → F) (r₁ r₂ : Option (IRec n F G M)) (i : Fin n) (j : ℕ) (T : Finset G) :
    evalKD S.g Kf (solveCI S e (π := π) chal y σ r₁ r₂ i j) T =
      (solvePI S e chal y σ r₁ r₂ i j, T ∪ compPI chal r₁ r₂ i j) := by
  classical
  rcases r₁ with _ | a <;> rcases r₂ with _ | b
  · simp only [solveCI, solvePI, compPI, evalKD_bind, evalKD_dl, evalKD_pure]
    congr 1
    ext P; simp [or_comm, or_left_comm]
  · simp only [solveCI, solvePI, compPI, evalKD_bind, evalKD_dl, evalKD_pure]
    rw [Finset.union_singleton]
  · simp only [solveCI, solvePI, compPI, evalKD_bind, evalKD_dl, evalKD_pure]
    rw [Finset.union_singleton]
  · by_cases hρ : a.ρ ≠ b.ρ
    · simp only [solveCI, solvePI, compPI]
      rw [ite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, evalKD_pure, Finset.union_empty]
    · simp only [solveCI, solvePI, compPI]
      rw [ite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ]
      simp only [evalKD_bind, evalKD_dl, evalKD_pure]
      rw [Finset.union_singleton]

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

omit [SampleableType F] [Fintype F] [Fintype G] [Fintype M] in
/-- **The core, evaluated against `H`, is the eager analysis object.** -/
theorem coreI_eval (A : IForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) (c' : F) (H : IDom n π F G M → F) :
    evalKD S.g H (coreI S e A ω chal σ τ κ c') ∅ = outBI S e A ω chal σ τ κ H c' := by
  unfold coreI outBI runPI gamePI
  rw [evalKD_bind, implCI_run S e H H roD (fun y T => evalKD_ro S H y T) _ chal σ _ ISt.init ∅
    (by simp [ptsOfI, ISt.init])]
  simp only
  rw [evalKD_bind, evalKD_ro, evalKD_bind, implCI_run S e H _ (ovRoI _ c')
    (fun y T => evalKD_ovRoI S H _ c' y T) _ chal σ _ ISt.init _ (by simp [ptsOfI, ISt.init])]
  simp only
  unfold solveAllI
  rw [evalKD_bind, evalKD_mapM_gen S H _ (fun p => (p, solvePI S e chal _ σ _ _ p.1 p.2))
    (fun p => compPI chal _ _ p.1 p.2) (fun p T => by
      rw [evalKD_bind, solveCI_eval, evalKD_pure]) _, evalKD_pure]
  simp only [Prod.mk.injEq]
  constructor
  · apply assemble_congr
    intro i j hj
    unfold lookupSol
    erw [lookup_map_pair _ _ (i, j) (mem_pairsL.2 hj)]
    rfl
  · rw [pairsL_toFinset]

/-- **The OMDL adversary**, with a lazily sampled random oracle: it draws the forger's tape, the
corrupted shares, the honest VRF keys and proof nonces, and the second challenge, then runs
`coreI`. -/
noncomputable def redI (A : IForger n π F G M) : OMDLAdv F G (2 * (n * K)) := fun chal => do
  let ω ← liftComp A.gen (OSpec F G)
  let σ ← liftComp ($ᵗ (Fin d → F)) (OSpec F G)
  let τ ← liftComp ($ᵗ (Fin n → Fin K → F × F)) (OSpec F G)
  let κ ← liftComp ($ᵗ (Fin n → Fin K → F × F)) (OSpec F G)
  let c' ← liftComp ($ᵗ F) (OSpec F G)
  (simulateQ lazyID (coreI S e A ω chal σ τ κ c')).run' ∅

/-- **The lazy reduction with the true discrete-log oracle** is distributed as the eager
analysis. -/
theorem redI_sim (A : IForger n π F G M) (chal : Fin (2 * (n * K) + 1) → G) :
    (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g) (redI S e A chal)).run ∅ =ᵈ
      (do
        let ω ← A.gen
        let σ ← ($ᵗ (Fin d → F) : ProbComp _)
        let τ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        let κ ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
        let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
        let c' ← ($ᵗ F : ProbComp F)
        pure (outBI S e A ω chal σ τ κ H c')) := by
  unfold redI
  simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left, coinsI_sim,
    bind_map_left]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun σ =>
    EvalDistEq.bind_right _ fun τ => EvalDistEq.bind_right _ fun κ => ?_
  have key : ∀ c' : F, (simulateQ (coinsI (σ := Finset G) + distDL (F := F) S.g)
      ((simulateQ (lazyID (D := IDom n π F G M) (G := G)) (coreI S e A ω chal σ τ κ c')).run'
          ∅)).run ∅ =ᵈ
      ((fun H => outBI S e A ω chal σ τ κ H c') <$> ($ᵗ (IDom n π F G M → F) : ProbComp _)) := by
    intro c'
    rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
    have := lazy_evalKD (D := IDom n π F G M) S.g (coreI S e A ω chal σ τ κ c') ∅ ∅
    have hm : ∀ H : IDom n π F G M → F, merge (∅ : (IH n π F G M).QueryCache) H = H := fun H => by
      funext y; simp [merge]
    simp only [hm, coreI_eval] at this
    exact this
  refine (EvalDistEq.bind_right _ fun c' => key c').trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

end Frost.Inter
