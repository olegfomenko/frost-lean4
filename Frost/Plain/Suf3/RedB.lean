import Frost.Plain.Suf3.Defs
import Frost.Plain.Theorem

/-!
  # Plain FROST, TS-SUF-3: the reduction that forks at an honest binding factor

  The second case of `win3u_split`: the forgery `(m*, R*, z*)` strongly verifies for the list
  `B*` of an honest record, and the honest member `j*` of `B*` holds an unused published pair
  `(D, E)` listed in `B*` but did not answer `(m*, B*)`.

  **The reduction.** It draws the dealer's polynomial itself, so it knows every share. The OMDL
  challenges are `X` (unused; the reduction asks for its logarithm) and a pair `(Dᵢⱼ, Eᵢⱼ)` for
  every participant `i` and index `j < K`. It answers each signing request with one discrete-log
  query at `Dᵢⱼ + ρ Eᵢⱼ` (`ptBB`), adding `λᵢ,S (sᵢ + δ) c`. It runs the forger, then reruns it
  with the answer at `H₁(j*, m*, B*)` resampled (local fork). Only `ρ_{j*}` changes, so the two
  forgeries give `(ρ − ρ') E = (z₁ − c₁ y₁) • g − (z₂ − c₂ y₂) • g` and hence `e = log E`
  (`es_spec`). A pair queried with the same `ρ` in both runs is queried at the same point, so no
  collision term is needed. Every pair is solved with at most two queries, and `j*`'s pair, unused
  in the first run, with at most one; with the query for `X` that makes at most `2nK` queries for
  `2nK + 1` challenges (`outBB_good`).

  Checked claims: `oaGame_loggedAll`, `tgtB_logged`, `groupR_update`, `solvePB_correct`,
  `card_leB`, `outBB_good`.
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π K T : ℕ}

/-! ## Every binding point of an honest record is queried -/

section logs

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- Every binding point `H₁(ℓ, m, B)` of every record was queried. -/
def LogInvAll (st : PSt n F G M) (L : List (PD n G M)) : Prop :=
  ∀ r ∈ st.recs, ∀ l, (r.B l).isSome → (.inl (l, r.m, r.B) : PD n G M) ∈ L

theorem logInvAll_step (H : PD n G M → F) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (PSp n π F G M).Domain) (st : PSt n F G M) (L : List (PD n G M))
    (hI : LogInvAll st L) :
    LogInvAll (runH H ((gameImpl S e sh Y ns t).run st) L).1.2
      (runH H ((gameImpl S e sh Y ns t).run st) L).2 := by
  rcases t with x | q
  · have hx : (gameImpl S e (π := π) sh Y ns (Sum.inl x)).run st =
        (hq (F := F) x >>= fun v => pure (v, st)) := by
      change ((liftM (hq (F := F) x) : StateT (PSt n F G M) (OracleComp (PH n F G M)) F)).run st = _
      rw [StateT.run_monadLift]
      simp only [monadLift_self]
    rw [hx, runH_bind, runH_hq, runH_pure]
    intro r hr l hl
    have := hI r hr l hl
    simp only at hr ⊢
    split_ifs <;> simp [this]
  · cases q with
    | prep i =>
      change LogInvAll (runH H (pure (prepH e (π := π) K (cpair S ns) st i)) L).1.2
        (runH H (pure (prepH e (π := π) K (cpair S ns) st i)) L).2
      rw [runH_pure]
      unfold prepH
      split_ifs <;> exact hI
    | setOff Δ δ =>
      change LogInvAll (runH H (pure ((), setOffH st Δ δ)) L).1.2
        (runH H (pure ((), setOffH st Δ δ)) L).2
      rw [runH_pure]
      unfold setOffH
      split_ifs <;> exact hI
    | sign i m B =>
      change LogInvAll (runH H (signH S e sh Y ns i m B st) L).1.2
        (runH H (signH S e sh Y ns i m B st) L).2
      unfold signH
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact hI
      rw [ite_eq_right hc]
      cases hf : findPair (cpair S ns) st i B with
      | none => exact hI
      | some j =>
        simp only
        split_ifs with hnz
        · rw [runH_bind, runH_bind, runH_pure]
          set L1 := (runH H (rhoList (F := F) m B) L).2
          obtain ⟨-, hpt', hL1⟩ := runH_mapM_rq H m B (List.finRange n) L
          have hL2 := runH_log_mono H (hq (F := F) (.inr (groupR B (runH H (rhoList (F := F) m B)
            L).1, Y + st.off.1 • S.g, m))) L1
          intro r hr l hl
          rcases List.mem_append.mp hr with hr | hr
          · exact hL2 _ (hL1 _ (hI r hr l hl))
          · simp only [List.mem_singleton] at hr; subst hr
            exact hL2 _ (hpt' l (List.mem_finRange l) hl)
        · exact hI

/-- **Every binding point of every honest record was queried** in the real run. -/
theorem oaGame_loggedAll (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    ∀ r ∈ (outH H (oaGame S e A ω sh Y ns)).st.recs, ∀ l, (r.B l).isSome →
      (.inl (l, r.m, r.B) : PD n G M) ∈ logH H (oaGame S e A ω sh Y ns) := by
  unfold outH logH oaGame
  rw [runH_bind, runH_bind, runH_hq, runH_pure]
  have := runH_sim_inv H (gameImpl S e sh Y ns) LogInvAll
    (fun t st L hI => logInvAll_step S e H sh Y ns t st L hI)
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) PSt.init [] (by simp [LogInvAll, PSt.init])
  intro r hr l hl
  have h1 := this r hr l hl
  split_ifs <;> simp_all

end logs

/-! ## Runs with the commitments attached -/

section attach

variable {D α β : Type} [DecidableEq D]

omit [Field F] in
theorem runH_map (H : D → F) (f : α → β) (oa : OracleComp (D →ₒ F) α) (L : List D) :
    runH H (f <$> oa) L = (f (runH H oa L).1, (runH H oa L).2) := by
  rw [map_eq_bind_pure_comp, runH_bind, Function.comp_apply, runH_pure]

omit [Field F] in
/-- The output of a run of `f <$> oa` is `f` applied to the output of the run of `oa`. -/
theorem outH_map (H : D → F) (f : α → β) (oa : OracleComp (D →ₒ F) α) :
    outH H (f <$> oa) = f (outH H oa) := by
  unfold outH; rw [runH_map]

omit [Field F] in
/-- Mapping a function over the output does not change the log of a run. -/
theorem logH_map (H : D → F) (f : α → β) (oa : OracleComp (D →ₒ F) α) :
    logH H (f <$> oa) = logH H oa := by
  unfold logH; rw [runH_map]

end attach

section games

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- The shares of the polynomial with coefficients `f`. -/
def shOf (f : Fin (T + 1) → F) : Fin n → F := fun i => evalCoeffs f (S.pt i)

/-- The dealer's polynomial (`T + 1` coefficients) and the nonce pairs. -/
noncomputable def secSC0 [SampleableType F] :
    ProbComp ((Fin (T + 1) → F) × (Fin n → Fin K → F × F)) := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  pure (f, ns)

/-- The secrets and the forger's tape. -/
noncomputable def secSC [SampleableType F] (A : PForger n π F G M) :
    ProbComp (((Fin (T + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) := do
  let s ← secSC0 (n := n) (T := T) (K := K)
  let ω ← A.gen
  pure (s, ω)

/-- The game run for given secrets and tape. -/
noncomputable def oaSC (A : PForger n π F G M)
    (s : ((Fin (T + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) :
    OracleComp (PH n F G M) (PRes n F G M) :=
  oaGame S e A s.2 (shOf S s.1.1) (s.1.1 0 • S.g) s.1.2

/-- The game run, with the honest commitments attached (the fork target depends on them). -/
noncomputable def oaSB (A : PForger n π F G M)
    (s : ((Fin (T + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) :
    OracleComp (PH n F G M) (PRes n F G M × (Fin n → ℕ → G × G)) :=
  (fun r => (r, cpair S s.1.2)) <$> oaSC S e A s

/-- The fork target, on the attached output. -/
def tgtB' (w : PRes n F G M × (Fin n → ℕ → G × G)) : PD n G M := tgtB e w.2 w.1

/-- Acceptance, on the attached output. -/
def WinB' (w : PRes n F G M × (Fin n → ℕ → G × G)) (v : F) : Prop := WinB e S w.2 w.1 v

/-- **The fork target is queried** whenever the run is accepted. -/
theorem tgtB_logged (A : PForger n π F G M)
    (s : ((Fin (T + 1) → F) × (Fin n → Fin K → F × F)) × A.Tape) (H : PD n G M → F)
    (hacc : Acc (oaSB S e A s) (tgtB' e) (WinB' S e) H) :
    tgtB' e (outH H (oaSB S e A s)) ∈ logH H (oaSB S e A s) := by
  have hout : outH H (oaSB S e A s) = (outH H (oaSC S e A s), cpair S s.1.2) := by
    unfold oaSB; rw [outH_map]
  have hlog : logH H (oaSB S e A s) = logH H (oaSC S e A s) := by
    unfold oaSB; rw [logH_map]
  unfold Acc WinB' WinB at hacc
  rw [hout] at hacc ⊢
  rw [hlog]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hacc.2
  obtain ⟨⟨a, ha, ham, -, haB⟩, -, ⟨jj, hjj⟩, -⟩ := pickB_spec e hp
  have hB := (freshIdx_spec hjj).2.1
  unfold tgtB' tgtB
  simp only
  rw [hp]
  simp only
  have := oaGame_loggedAll S e A s.2 (shOf S s.1.1) (s.1.1 0 • S.g) s.1.2 H a ha p.1
    (by rw [haB, hB]; rfl)
  rw [ham, haB] at this
  exact this

end games

/-! ## The reduction's ingredients -/

section red

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

/-- The point whose logarithm is the nonce part `d + ρ e` of an honest response. -/
def ptBB (chal : Fin (2 * (n * K) + 1) → G) (i : Fin n) (j : ℕ) (ρ : F) : G :=
  (chalPair chal i j).1 + ρ • (chalPair chal i j).2

/-- The responses: the true logarithm of the nonce part, plus the key part. -/
noncomputable def respDB (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ c δ : F) : F :=
  dlogOf S.g (ptBB chal i j ρ) + lamS S B i * (sh i + δ) * c

/-- The query points of a state's records. -/
def ptsB (chal : Fin (2 * (n * K) + 1) → G) (st : PSt n F G M) : Finset G :=
  (st.recs.map fun r => ptBB chal r.i r.j r.ρ).toFinset

/-- `w = z − λᵢ,S c (sᵢ + δ)`: the nonce part of a response. -/
noncomputable def wOfB (sh : Fin n → F) (r : Rec n F G M) : F :=
  r.z - lamS S r.B r.i * r.c * (sh r.i + r.δ)

/-- Solving pair `(i, j)` from the records of the two runs, with the true discrete-log oracle;
a pair whose `E` is `Es` takes `e = es` from the forgeries. -/
noncomputable def solvePB (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F) (Es : G) (es : F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : F × F :=
  if (chalPair chal i j).2 = Es then
    match r₁, r₂ with
    | some a, _ => (wOfB S sh a - a.ρ * es, es)
    | none, some b => (wOfB S sh b - b.ρ * es, es)
    | none, none => (dlogOf S.g (chalPair chal i j).1, es)
  else
    match r₁, r₂ with
    | some a, some b =>
      if a.ρ ≠ b.ρ then
        (wOfB S sh a - a.ρ * ((wOfB S sh a - wOfB S sh b) / (a.ρ - b.ρ)),
          (wOfB S sh a - wOfB S sh b) / (a.ρ - b.ρ))
      else (wOfB S sh a - a.ρ * dlogOf S.g (chalPair chal i j).2,
        dlogOf S.g (chalPair chal i j).2)
    | some a, none =>
      (wOfB S sh a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
    | none, some b =>
      (wOfB S sh b - b.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
    | none, none => (dlogOf S.g (chalPair chal i j).1, dlogOf S.g (chalPair chal i j).2)

/-- The points queried when solving pair `(i, j)`. -/
def compPB (chal : Fin (2 * (n * K) + 1) → G) (Es : G) (r₁ r₂ : Option (Rec n F G M))
    (i : Fin n) (j : ℕ) : Finset G :=
  if (chalPair chal i j).2 = Es then
    match r₁, r₂ with
    | none, none => {(chalPair chal i j).1}
    | _, _ => ∅
  else compP chal r₁ r₂ i j

variable [Fintype G] [Fintype M]

/-- A pure run of the reduction's game. -/
noncomputable def runPB (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (chal : Fin (2 * (n * K) + 1) → G) (f : Fin (T + 1) → F) : (M × G × F) × PSt n F G M :=
  gameP e (K := K) S.g A ω H (chalPair chal) (respDB S chal (shOf S f)) (corrupt e (shOf S f))
    (f 0 • S.g) (fun i => shOf S f i • S.g)

/-- `log E` from the two forgeries. -/
noncomputable def esOf (f : Fin (T + 1) → F) (r₁ r₂ : PRes n F G M) (off₁ off₂ hx c' : F) : F :=
  ((r₁.z - r₁.c * (f 0 + off₁)) - (r₂.z - r₂.c * (f 0 + off₂))) / (hx - c')

/-- **The reduction's output and queried points**, with the true discrete-log oracle. -/
noncomputable def outBB (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (f : Fin (T + 1) → F) (H : PD n G M → F) (c' : F) :
    (Fin (2 * (n * K) + 1) → F) × Finset G :=
  let z₁ := runPB S e A ω H chal f
  let r₁ := resP S.g H (f 0 • S.g) z₁
  match pickB e (chalPair chal) r₁ with
  | none => (fun _ => 0, ptsB chal z₁.2)
  | some p =>
    let x : PD n G M := .inl (p.1, r₁.m, p.2)
    let z₂ := runPB S e A ω (Function.update H x c') chal f
    let r₂ := resP S.g (Function.update H x c') (f 0 • S.g) z₂
    let Es := ((p.2 p.1).getD (0, 0)).2
    let es := esOf f r₁ r₂ z₁.2.off.1 z₂.2.off.1 (H x) c'
    (assemble (dlogOf S.g (chal 0)) fun i j =>
        solvePB S chal (shOf S f) Es es (findR z₁.2.recs i j) (findR z₂.2.recs i j) i j,
      {chal 0} ∪ ptsB chal z₁.2 ∪ ptsB chal z₂.2 ∪ (allPairs K).biUnion fun q =>
        compPB chal Es (findR z₁.2.recs q.1 q.2) (findR z₂.2.recs q.1 q.2) q.1 q.2)

end red

/-! ## Correctness -/

section analysis

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem respDB_eq (hinj : Function.Injective (· • S.g : F → G)) (xs : Fin (2 * (n * K) + 1) → F)
    (sh : Fin n → F) :
    respDB S (fun i => xs i • S.g) sh = respR S (nsOf xs) sh := by
  funext i j B ρ c δ
  unfold respDB respR ptBB
  rw [chalPair_eq S xs]
  unfold cpair
  rw [smul_smul, ← add_smul, dlogOf_smul hinj]
  ring

omit [DecidableEq F] in
/-- **Resampling one binding factor moves the group commitment along `E`.** -/
theorem groupR_update (H : PD n G M → F) (j : Fin n) (m : M) (B : CL n G) (c' : F) (P : G × G)
    (hB : B j = some P) :
    groupR B (rhoOf H m B) - groupR B (rhoOf (Function.update H (.inl (j, m, B)) c') m B) =
      (H (.inl (j, m, B)) - c') • P.2 := by
  unfold groupR
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [rhoOf_getD, rhoOf_getD, hB]
    simp only [Option.isSome_some, ite_true, Option.elim_some, Function.update_self]
    rw [sub_smul]; abel
  · intro l _ hl
    rw [rhoOf_getD, rhoOf_getD]
    have hne : (.inl (l, m, B) : PD n G M) ≠ .inl (j, m, B) := by simp [hl]
    rw [Function.update_of_ne hne, sub_self]
  · simp

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem wOfB_eq (xs : Fin (2 * (n * K) + 1) → F) (sh : Fin n → F) {i : Fin n} {j : ℕ}
    (hj : j < K) (r : Rec n F G M) (hri : r.i = i) (hrj : r.j = j)
    (hz : r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ) :
    wOfB S sh r = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * r.ρ := by
  unfold wOfB
  rw [hz, hri, hrj]
  unfold respR nonce nsOf
  rw [dite_eq_left hj]
  ring

omit [DecidableEq M] in
/-- **Each pair is solved correctly**, given `es • g = Es`. -/
theorem solvePB_correct (hinj : Function.Injective (· • S.g : F → G))
    (xs : Fin (2 * (n * K) + 1) → F) (sh : Fin n → F) (Es : G) (es : F) (hes : es • S.g = Es)
    (i : Fin n) {j : ℕ} (hj : j < K) (L₁ L₂ : List (Rec n F G M))
    (h₁ : ∀ r ∈ L₁, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ)
    (h₂ : ∀ r ∈ L₂, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ) :
    solvePB S (fun i => xs i • S.g) sh Es es (findR L₁ i j) (findR L₂ i j) i j =
      (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩) := by
  have hd : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).1 =
      xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have he : dlogOf S.g (chalPair (fun i => xs i • S.g) i j).2 =
      xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
    rw [chalPair_lt S xs i hj]; exact dlogOf_smul hinj _
  have hw : ∀ (L : List (Rec n F G M))
      (hL : ∀ r ∈ L, r.z = respR S (nsOf xs) sh r.i r.j r.B r.ρ r.c r.δ)
      (a : Rec n F G M), findR L i j = some a →
      wOfB S sh a = xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩ +
        xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ * a.ρ := by
    intro L hL a ha
    have hp : a.i = i ∧ a.j = j := by simpa using List.find?_some ha
    exact wOfB_eq S xs sh hj a hp.1 hp.2 (hL a (List.mem_of_find?_eq_some ha))
  unfold solvePB
  split_ifs with hE
  · -- `e` from the forgeries
    have hee : es = xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩ := by
      apply hinj
      simp only
      rw [hes, ← hE, chalPair_lt S xs i hj]
    cases ha : findR L₁ i j with
    | some a =>
      simp only
      rw [hw L₁ h₁ a ha, hee]
      congr 1; ring
    | none =>
      cases hb : findR L₂ i j with
      | some b =>
        simp only
        rw [hw L₂ h₂ b hb, hee]
        congr 1; ring
      | none =>
        simp only
        rw [hd, hee]
  · cases ha : findR L₁ i j with
    | none =>
      cases hb : findR L₂ i j with
      | none => simp only [hd, he]
      | some b =>
        simp only [he, hw L₂ h₂ b hb]
        congr 1; ring
    | some a =>
      cases hb : findR L₂ i j with
      | none =>
        simp only [he, hw L₁ h₁ a ha]
        congr 1; ring
      | some b =>
        simp only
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

/-- The point of an optional record. -/
def optPtB (chal : Fin (2 * (n * K) + 1) → G) (o : Option (Rec n F G M)) : Finset G :=
  o.elim ∅ fun a => {ptBB chal a.i a.j a.ρ}

omit [DecidableEq M] in
/-- **At most `2nK` distinct points are queried**, when some pair `p₀` with `E = Es` has no
record in the first run. -/
theorem card_leB (chal : Fin (2 * (n * K) + 1) → G) (Es : G) (st₁ st₂ : PSt n F G M)
    (hnd₁ : (st₁.recs.map fun r => (r.i, r.j)).Nodup)
    (hnd₂ : (st₂.recs.map fun r => (r.i, r.j)).Nodup)
    (hK₁ : ∀ r ∈ st₁.recs, r.j < K) (hK₂ : ∀ r ∈ st₂.recs, r.j < K)
    (p₀ : Fin n × ℕ) (hp₀ : p₀.2 < K) (hE₀ : (chalPair chal p₀.1 p₀.2).2 = Es)
    (hr₀ : findR st₁.recs p₀.1 p₀.2 = none) :
    ({chal 0} ∪ ptsB chal st₁ ∪ ptsB chal st₂ ∪ (allPairs K).biUnion fun p =>
      compPB chal Es (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2).card ≤
        2 * (n * K) := by
  classical
  set A : Fin n × ℕ → Finset G := fun p => optPtB chal (findR st₁.recs p.1 p.2) ∪
    optPtB chal (findR st₂.recs p.1 p.2) ∪
    compPB chal Es (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2 with hA
  have hsub : {chal 0} ∪ ptsB chal st₁ ∪ ptsB chal st₂ ∪ (allPairs K).biUnion
      (fun p => compPB chal Es (findR st₁.recs p.1 p.2) (findR st₂.recs p.1 p.2) p.1 p.2) ⊆
      {chal 0} ∪ (allPairs K).biUnion A := by
    intro P hP
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at hP ⊢
    rcases hP with ((hP | hP) | hP) | ⟨p, hp, hP⟩
    · exact Or.inl hP
    · unfold ptsB at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine Or.inr ⟨(r.i, r.j), by simp [allPairs, hK₁ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtB, find_of_mem hnd₁ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inl trivial)
    · unfold ptsB at hP
      simp only [List.mem_toFinset, List.mem_map] at hP
      obtain ⟨r, hr, rfl⟩ := hP
      refine Or.inr ⟨(r.i, r.j), by simp [allPairs, hK₂ r hr], ?_⟩
      simp only [hA, Finset.mem_union, optPtB, find_of_mem hnd₂ hr, Option.elim_some,
        Finset.mem_singleton]
      exact Or.inl (Or.inr trivial)
    · exact Or.inr ⟨p, hp, by simp only [hA, Finset.mem_union]; exact Or.inr hP⟩
  -- the same pair with the same `ρ` gives the same point
  have hsame : ∀ a b : Rec n F G M, a.i = b.i → a.j = b.j → a.ρ = b.ρ →
      ptBB chal a.i a.j a.ρ = ptBB chal b.i b.j b.ρ := by
    intro a b h1 h2 h3; rw [h1, h2, h3]
  have hpa : ∀ (p : Fin n × ℕ) a, findR st₁.recs p.1 p.2 = some a → a.i = p.1 ∧ a.j = p.2 := by
    intro p a ha; unfold findR at ha; simpa using List.find?_some ha
  have hpb : ∀ (p : Fin n × ℕ) b, findR st₂.recs p.1 p.2 = some b → b.i = p.1 ∧ b.j = p.2 := by
    intro p b hb; unfold findR at hb; simpa using List.find?_some hb
  have hA2 : ∀ p, (A p).card ≤ 2 := by
    intro p
    simp only [hA, compPB]
    split_ifs with hE
    · cases ha : findR st₁.recs p.1 p.2 with
      | none =>
        cases hb : findR st₂.recs p.1 p.2 with
        | none => simp [optPtB]
        | some b => simp [optPtB]
      | some a =>
        cases hb : findR st₂.recs p.1 p.2 with
        | none => simp [optPtB]
        | some b =>
          simp only [optPtB, Option.elim_some, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by simp)
    · cases ha : findR st₁.recs p.1 p.2 with
      | none =>
        cases hb : findR st₂.recs p.1 p.2 with
        | none =>
          simp only [optPtB, compP, Option.elim_none, Finset.empty_union]
          exact Finset.card_le_two
        | some b =>
          simp only [optPtB, compP, Option.elim_none, Option.elim_some, Finset.empty_union]
          exact (Finset.card_union_le _ _).trans (by simp)
      | some a =>
        cases hb : findR st₂.recs p.1 p.2 with
        | none =>
          simp only [optPtB, compP, Option.elim_none, Option.elim_some, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by simp)
        | some b =>
          simp only [optPtB, compP, Option.elim_some]
          by_cases hρ : a.ρ ≠ b.ρ
          · rw [ite_eq_left hρ, Finset.union_empty]
            exact (Finset.card_union_le _ _).trans (by simp)
          · rw [ite_eq_right hρ]
            push Not at hρ
            have hc := hsame a b ((hpa p a ha).1.trans (hpb p b hb).1.symm)
              ((hpa p a ha).2.trans (hpb p b hb).2.symm) hρ
            rw [← hc, Finset.union_self]
            exact (Finset.card_union_le _ _).trans (by simp)
  have hA1 : (A p₀).card ≤ 1 := by
    simp only [hA, compPB, ite_eq_left hE₀, hr₀, optPtB, Option.elim_none, Finset.empty_union]
    cases hb : findR st₂.recs p₀.1 p₀.2 with
    | none => simp
    | some b => simp
  have hmem : p₀ ∈ allPairs K := by simp [allPairs, hp₀]
  have hsum : ∑ p ∈ allPairs K, (A p).card + 1 ≤ 2 * (n * K) := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 : ∑ p ∈ (allPairs K).erase p₀, (A p).card ≤ ∑ _p ∈ (allPairs K).erase p₀, 2 :=
      Finset.sum_le_sum fun p _ => hA2 p
    have h2 : ((allPairs (n := n) K).erase p₀).card + 1 = n * K := by
      rw [Finset.card_erase_add_one hmem]; simp [allPairs, Finset.card_product]
    simp only [Finset.sum_const, smul_eq_mul] at h1
    nlinarith
  calc _ ≤ ({chal 0} ∪ (allPairs K).biUnion A).card := Finset.card_le_card hsub
    _ ≤ 1 + ((allPairs K).biUnion A).card := by
      refine (Finset.card_union_le _ _).trans ?_; simp
    _ ≤ 1 + ∑ p ∈ allPairs K, (A p).card := by gcongr; exact Finset.card_biUnion_le
    _ ≤ 2 * (n * K) := by omega

variable [Fintype G] [Fintype M]

omit [Fintype G] [Fintype M] [DecidableEq M] [DecidableEq F] in
theorem runPB_eq (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + 1) → F) (f : Fin (T + 1) → F) :
    runPB S e A ω H (fun i => xs i • S.g) f =
      gameP e (K := K) S.g A ω H (cpair S (nsOf xs)) (respR S (nsOf xs) (shOf S f))
        (corrupt e (shOf S f)) (f 0 • S.g) (fun i => shOf S f i • S.g) := by
  classical
  unfold runPB
  rw [chalPair_eq, respDB_eq S hinj]

omit [Fintype G] [Fintype M] [DecidableEq F] in
theorem outH_oaSC (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + 1) → F) (f : Fin (T + 1) → F) :
    outH H (oaSC S e A ((f, nsOf xs), ω)) =
      resP S.g H (f 0 • S.g) (runPB S e A ω H (fun i => xs i • S.g) f) := by
  classical
  unfold oaSC; rw [oaGame_out, runPB_eq S e hinj]

omit [Fintype G] [Fintype M] in
/-- **On a successful local fork at the binding factor, the reduction wins.** -/
theorem outBB_good (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F) (f : Fin (T + 1) → F) (H : PD n G M → F)
    (c' : F) (hF : ForkOK (oaSB S e A ((f, nsOf xs), ω)) (tgtB' e) (WinB' S e) H c') :
    (outBB S e A ω (fun i => xs i • S.g) f H c').1 = xs ∧
      (outBB S e A ω (fun i => xs i • S.g) f H c').2.card ≤ 2 * (n * K) := by
  set sh := shOf S f with hsh
  set Y : G := f 0 • S.g with hYdef
  set chal : Fin (2 * (n * K) + 1) → G := fun i => xs i • S.g with hchal
  set cp := cpair S (nsOf xs) with hcp
  have hcpc : chalPair chal = cp := chalPair_eq S xs
  set z₁ := runPB S e A ω H chal f with hz₁
  set r₁ := resP S.g H Y z₁ with hr₁
  have hout1 : outH H (oaSB S e A ((f, nsOf xs), ω)) = (r₁, cp) := by
    unfold oaSB; rw [outH_map, outH_oaSC S e hinj]
  obtain ⟨hW1, hT, hW2, hne⟩ := hF
  rw [hout1] at hW1 hT hW2 hne
  simp only [WinB', WinB] at hW1
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hW1.2
  have htgt : tgtB' e (r₁, cp) = .inl (p.1, r₁.m, p.2) := by
    unfold tgtB' tgtB; simp only; rw [hp]
  set x : PD n G M := .inl (p.1, r₁.m, p.2) with hx
  rw [htgt] at hT hW2 hne
  set z₂ := runPB S e A ω (Function.update H x c') chal f with hz₂
  set r₂ := resP S.g (Function.update H x c') Y z₂ with hr₂
  have hout2 : outH (Function.update H x c') (oaSB S e A ((f, nsOf xs), ω)) = (r₂, cp) := by
    unfold oaSB; rw [outH_map, outH_oaSC S e hinj]
  rw [hout2] at hT hW2
  simp only [WinB', WinB] at hW2
  obtain ⟨p₂, hp₂⟩ := Option.isSome_iff_exists.1 hW2.2
  have htgt2 : tgtB' e (r₂, cp) = .inl (p₂.1, r₂.m, p₂.2) := by
    unfold tgtB' tgtB; simp only; rw [hp₂]
  rw [htgt2, hx] at hT
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hT
  obtain ⟨hj2, hm2, hB2⟩ := hT
  -- the records of both runs
  have hg₁ : z₁ = gameP e (K := K) S.g A ω H cp (respR S (nsOf xs) sh) (corrupt e sh) Y
      (fun i => sh i • S.g) := runPB_eq S e hinj A ω H xs f
  have hg₂ : z₂ = gameP e (K := K) S.g A ω (Function.update H x c') cp (respR S (nsOf xs) sh)
      (corrupt e sh) Y (fun i => sh i • S.g) := runPB_eq S e hinj A ω _ xs f
  have hI₁ := gameP_recInv e (K := K) S.g A ω H cp (respR S (nsOf xs) sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  have hI₂ := gameP_recInv e (K := K) S.g A ω (Function.update H x c') cp
    (respR S (nsOf xs) sh) (corrupt e sh) Y (fun i => sh i • S.g)
  rw [← hg₁] at hI₁
  rw [← hg₂] at hI₂
  obtain ⟨hpub₁, hused₁, hnd₁, -, hrr₁⟩ := hI₁
  obtain ⟨hpub₂, hused₂, hnd₂, -, hrr₂⟩ := hI₂
  -- the target
  obtain ⟨⟨a₁, ha₁, ha₁m, ha₁R, ha₁B⟩, -, ⟨jj, hjj⟩, -⟩ := pickB_spec e hp
  obtain ⟨hjjK, hBj, hjju⟩ := freshIdx_spec hjj
  obtain ⟨⟨a₂, ha₂, ha₂m, ha₂R, ha₂B⟩, -, -, -⟩ := pickB_spec e hp₂
  -- the two forgeries' commitments
  have hR₁ : r₁.R = groupR p.2 (rhoOf H r₁.m p.2) := by
    rw [← ha₁R, (hrr₁ a₁ ha₁).2.2.2.2.1, ha₁m, ha₁B]
  have hR₂ : r₂.R = groupR p.2 (rhoOf (Function.update H x c') r₁.m p.2) := by
    rw [← ha₂R, (hrr₂ a₂ ha₂).2.2.2.2.1, ha₂m, ha₂B, hB2, hm2]
  -- `log E`
  set Es := ((p.2 p.1).getD (0, 0)).2 with hEs
  have hpE : p.2 p.1 = some (cp p.1 jj) := hBj
  have hEs' : Es = (cp p.1 jj).2 := by rw [hEs, hpE]; rfl
  have hes : esOf f r₁ r₂ z₁.2.off.1 z₂.2.off.1 (H x) c' • S.g = Es := by
    have hv1 : (r₁.z - r₁.c * (f 0 + z₁.2.off.1)) • S.g = r₁.R := by
      have := hW1.1
      have hY1 : r₁.Y = (f 0 + z₁.2.off.1) • S.g := by
        rw [hr₁]; simp only [resP]; rw [add_smul]
      rw [hY1, smul_smul] at this
      rw [sub_smul, this]; abel
    have hv2 : (r₂.z - r₂.c * (f 0 + z₂.2.off.1)) • S.g = r₂.R := by
      have := hW2.1
      have hY2 : r₂.Y = (f 0 + z₂.2.off.1) • S.g := by
        rw [hr₂]; simp only [resP]; rw [add_smul]
      rw [hY2, smul_smul] at this
      rw [sub_smul, this]; abel
    have hdiff := groupR_update H p.1 r₁.m p.2 c' (cp p.1 jj) hpE
    have hne' : H x - c' ≠ 0 := sub_ne_zero.mpr hne
    unfold esOf
    rw [div_eq_mul_inv, mul_comm, mul_smul, sub_smul, hv1, hv2, hR₁, hR₂, hdiff, smul_smul,
      inv_mul_cancel₀ hne', one_smul, hEs']
  -- outputs
  unfold outBB
  simp only
  rw [← hz₁, ← hr₁]
  simp only [hcpc]
  rw [hp]
  simp only
  rw [← hx, ← hz₂, ← hr₂]
  refine ⟨?_, ?_⟩
  · funext idx
    have hsol : ∀ i j (hj : j < K),
        solvePB S chal sh Es (esOf f r₁ r₂ z₁.2.off.1 z₂.2.off.1 (H x) c')
          (findR z₁.2.recs i j) (findR z₂.2.recs i j) i j =
        (xs ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
          xs ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩) :=
      fun i j hj => solvePB_correct S hinj xs sh Es _ hes i hj _ _
        (fun r hr => (hrr₁ r hr).2.2.2.2.2.2.2) (fun r hr => (hrr₂ r hr).2.2.2.2.2.2.2)
    have h0 : dlogOf S.g (chal 0) = xs 0 := dlogOf_smul hinj _
    rw [h0, assemble_eq xs _ hsol]
  · refine card_leB chal Es z₁.2 z₂.2 hnd₁ hnd₂
      (fun r hr => lt_of_lt_of_le (hused₁ _ (hrr₁ r hr).1) (hpub₁ _))
      (fun r hr => lt_of_lt_of_le (hused₂ _ (hrr₂ r hr).1) (hpub₂ _)) (p.1, jj)
      (lt_of_lt_of_le hjjK (hpub₁ _)) (by rw [hcpc, hEs']) ?_
    -- `j*`'s pair has no record in the first run: it is unused there
    unfold findR
    rw [List.find?_eq_none]
    intro r hr hrp
    simp only [decide_eq_true_eq] at hrp
    apply hjju
    have := (hrr₁ r hr).1
    rw [hrp.1, hrp.2] at this
    exact this

end analysis

end Frost.Plain
