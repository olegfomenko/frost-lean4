import Frost.Plain.PedPoP.Theorem
import Frost.Plain.Complete
import Frost.Fewer.Wrap

/-!
  # Plain FROST with PedPoP key generation: fewer than `t − 1` corruptions

  `Frost.Plain.PedPoP.plainFrostPedPoP_omdl` covers a forger corrupting exactly `t − 1 = d`
  participants. Here the forger `A : PPForger n (c + m) π F G M` (threshold `t = c + m + 1`)
  corrupts only the `c` participants `e`. Take any `e' : Fin (c + m) ↪ Fin n` extending `e`
  (`e' (Fin.castAdd m j) = e j`); its `m` extra participants are the *anchors*.

  **The wrapper** `wrapPP S e e' A` is a forger for the game with corruption set `e'`. Its tape is
  `A`'s tape plus the anchors' polynomials, proof nonces and signing nonces. It plays the anchors
  honestly and forwards everything else to `A`:
  * KeyGen round 1: it queries the anchors' proof challenges and gives `A` the game's honest
    broadcasts with the anchors' honest broadcasts filled in; it returns `A`'s corrupted
    broadcasts plus the anchors'.
  * KeyGen round 2: it gives `A` the game's honest shares plus the anchors' shares for `e`; it
    returns `A`'s corrupted shares plus the anchors' shares for the honest participants, and
    computes the anchors' signing shares and the group key.
  * Signing: hash queries and requests to non-anchors are forwarded; requests to anchors are
    answered by the honest code (`prepH`, `signH` with corruption set `e`) on its own state.

  **Coupling.** Splitting the smaller game's uniform polynomials, proof nonces and signing nonces
  into the anchors' part and the rest (`Frost.Fewer.unif_mix_evalDistEq`) and drawing the random
  oracle eagerly, both games become runs against a fixed function `H`. For every `H`, if `A` wins
  the smaller game then the wrapper wins the larger one (`wrap_wins`): the larger game's KeyGen
  checks pass (the anchors are honest), the honest broadcasts, shares, key and signing answers
  agree (`main_rel`, through `Frost.Fewer.sim_wrap`), and the larger game's signing records are
  records of the smaller game, so the strong win condition transfers.

  **Bounds.** The wrapper makes at most `n + q₁` hash queries in round 1, `q₂` in round 2, and
  `q_M + (n + 1) q_S` hash queries and `q_S` signing requests afterwards (`wrap_bounded`).

  Checked claims: `wrap_wins`, `ppGame_le_wrap`, `wrap_bounded`, `plainFrostPedPoP_omdl_fewer`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.PlainPedPoP

open Frost.DKG Frost.Plain Frost.Plain.PedPoP Frost.ROM Frost.Fewer

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

section wrap

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (e' : Fin (c + m) ↪ Fin n)

/-- The anchors: corrupted in the larger game, honest in the smaller one. -/
def anc (i : Fin n) : Prop := i ∈ corrSet e' ∧ i ∉ corrSet e

/-- Being an anchor is decidable. -/
instance : DecidablePred (anc e e') := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The wrapper's tape: the forger's tape, then the anchors' polynomials, proof nonces and
signing nonces (only the anchors' entries are used). -/
structure WTape (A : PPForger n (c + m) π F G M) (K : ℕ) where
  /-- The forger's tape. -/
  ω : A.Tape
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- Anchor proof nonces. -/
  k : Fin n → F
  /-- Anchor signing nonces. -/
  ns : Fin n → Fin K → F × F

/-- The wrapper's state. -/
structure WSt (A : PPForger n (c + m) π F G M) (K : ℕ) where
  /-- The forger's state. -/
  st : A.St
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- Anchor signing nonces. -/
  ns : Fin n → Fin K → F × F
  /-- The honest broadcasts given to the forger. -/
  hb : Fin n → Round1Msg (c + m + 1) F G
  /-- The forger's corrupted broadcasts. -/
  bc : Fin n → Round1Msg (c + m + 1) F G
  /-- The anchors' signing shares. -/
  sh : Fin n → F

/-- The anchors' proof challenges, in participant order (`0` elsewhere). -/
def ancChal (a : Fin n → Fin (c + m + 1) → F) (k : Fin n → F) :
    OracleComp (QH n F G M) (List F) :=
  (List.finRange n).mapM fun i => if anc e e' i then kq (M := M) (hpt S a k i) else pure 0

/-- An honestly formed broadcast. -/
def hMsg (a : Fin n → Fin (c + m + 1) → F) (k cs : Fin n → F) (i : Fin n) :
    Round1Msg (c + m + 1) F G :=
  ⟨commit S.g (a i), ⟨k i • S.g, k i + a i 0 * cs i⟩⟩

/-- The broadcasts `hb` with the anchors' entries replaced by `ab`. -/
def repl (ab hb : Fin n → Round1Msg (c + m + 1) F G) : Fin n → Round1Msg (c + m + 1) F G :=
  fun i => if anc e e' i then ab i else hb i

/-- The honest shares given to the forger: the game's, plus the anchors'. -/
def hsA (a : Fin n → Fin (c + m + 1) → F) (hs : Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i l => if i ∉ corrSet e ∧ l ∈ corrSet e then
    (if anc e e' i then evalCoeffs (a i) (S.pt l) else hs i l) else 0

/-- The anchors' signing shares. -/
def shA (a : Fin n → Fin (c + m + 1) → F) (hs cs : Fin n → Fin n → F) : Fin n → F :=
  fun i => ∑ l, if l ∈ corrSet e then cs l i else
    if anc e e' l then evalCoeffs (a l) (S.pt i) else hs l i

/-- The wrapper's signing-phase handler: the anchors answered honestly, the rest forwarded. -/
noncomputable def wImpl (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (PSt n F G M) (OracleComp (QSp n π F G M)))
  | .inl x => fun st => (fun v => (v, st)) <$>
      (liftM (OracleSpec.query (spec := QSp n π F G M) (.inl x)) : OracleComp _ F)
  | .inr (.prep i) => fun st => if anc e e' i then pure (prepH e (π := π) K (cpair S ns) st i) else
      (fun v => (v, st)) <$> (liftM (OracleSpec.query (spec := QSp n π F G M) (.inr (.prep i))) :
        OracleComp _ (Option (Fin π → G × G)))
  | .inr (.sign i m B) => fun st => if anc e e' i then
      simulateQ (fwdL (spec₂ := SGS n π F G M)) (liftP (signH S e sh Y ns i m B st)) else
      (fun v => (v, st)) <$>
        (liftM (OracleSpec.query (spec := QSp n π F G M) (.inr (.sign i m B))) :
        OracleComp _ (Option F))

/-- **The wrapper**: a forger corrupting `e'` that plays the anchors honestly and forwards
everything else to the forger `A` corrupting `e`. -/
noncomputable def wrapPP [SampleableType F] (A : PPForger n (c + m) π F G M) :
    PPForger n (c + m) π F G M where
  Tape := WTape A K
  gen := do
    let ω ← A.gen
    let a ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
    let k ← ($ᵗ (Fin n → F) : ProbComp _)
    let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
    pure ⟨ω, a, k, ns⟩
  St := WSt A K
  kg1 τ hb := do
    let cs ← ancChal S e e' (M := M) τ.a τ.k
    let hA := repl e e' (hMsg S τ.a τ.k fun i => cs.getD i 0) hb
    let r ← A.kg1 τ.ω hA
    pure (⟨r.1, τ.a, τ.ns, hA, r.2, 0⟩, repl e e' hA r.2)
  kg2 σ hs := do
    let r ← A.kg2 σ.st (hsA S e e' σ.a hs)
    pure ({ σ with st := r.1, sh := shA S e e' σ.a hs r.2 },
      fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else r.2 l i)
  main σ := Prod.fst <$>
    (simulateQ (wImpl S e e' σ.sh (keyPP e σ.hb σ.bc) σ.ns) (A.main σ.st)).run PSt.init

end wrap

/-! ## Eager evaluation -/

section eval

variable {D α β : Type} [DecidableEq D]

omit [Field F] in
/-- The eager output of a bind against `H`: the output of the continuation applied to the output
of the first computation. -/
theorem outH_bind (H : D → F) (oa : OracleComp (D →ₒ F) α) (ob : α → OracleComp (D →ₒ F) β) :
    outH H (oa >>= ob) = outH H (ob (outH H oa)) := by
  unfold outH; rw [runH_bind]; exact runH_fst_log _ _ _ _

omit [Field F] in
/-- The eager output of a result is that result. -/
theorem outH_pure (H : D → F) (a : α) : outH H (pure a : OracleComp (D →ₒ F) α) = a := rfl

omit [Field F] in
/-- `outH H` commutes with `if … then … else`. -/
theorem outH_ite (H : D → F) (p : Prop) [Decidable p] (x y : OracleComp (D →ₒ F) α) :
    outH H (if p then x else y) = if p then outH H x else outH H y := by
  split_ifs <;> rfl

omit [Field F] in
/-- The eager output of a single query at `x` is `H x`. -/
theorem outH_query (H : D → F) (x : D) :
    outH H (liftM (OracleSpec.query (spec := D →ₒ F) x) : OracleComp (D →ₒ F) F) = H x := by
  rw [show (liftM (OracleSpec.query (spec := D →ₒ F) x) : OracleComp (D →ₒ F) F) =
    liftM (OracleSpec.query (spec := D →ₒ F) x) >>= pure from (bind_pure _).symm,
    outH_query_bind]; rfl

omit [Field F] in
/-- The eager output of `xs.mapM f` is the list of the eager outputs of the `f x`. -/
theorem outH_mapM (H : D → F) (f : β → OracleComp (D →ₒ F) α) (xs : List β) :
    outH H (xs.mapM f) = xs.map fun x => outH H (f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, outH_bind, outH_pure, ih, List.map_cons]

omit [Field F] in
/-- The eager output of `xs.allM f` is `xs.all` of the eager outputs of the `f x`. -/
theorem outH_allM (H : D → F) (f : β → OracleComp (D →ₒ F) Bool) (xs : List β) :
    outH H (xs.allM f) = xs.all fun x => outH H (f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM_cons, outH_bind, List.all_cons]
    cases outH H (f x) <;> simp [ih, outH_pure]

end eval

section eval2

variable [DecidableEq G] [DecidableEq M]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash computation lifted to the joint oracle (`liftP`) and run against `H` returns
what it returns against the signing part `fun p => H (.inr p)` of `H`, whatever the two logs. -/
theorem runH_liftP {α : Type} (H : QD n G M → F) (X : OracleComp (PH n F G M) α) :
    ∀ L L', (runH H (liftP X) L).1 = (runH (fun p => H (.inr p)) X L').1 := by
  induction X using OracleComp.inductionOn with
  | pure a => intro L L'; rfl
  | query_bind p k ih =>
    intro L L'
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq]
    rw [runH_query_bind, runH_query_bind]
    exact ih _ _ _

variable (S : Setup n F G Ctx) {c : ℕ} (e : Fin c ↪ Fin n)

/-- The signing phase's handler against a fixed function `H`. -/
noncomputable def jP (H : QD n G M → F) (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (PSt n F G M) Id)
  | .inl x => pure (H x)
  | .inr (.prep i) => fun st => pure (prepH e (π := π) K (cpair S ns) st i)
  | .inr (.sign i m B) => fun st =>
    pure (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns s) Y i m B st)

/-- One request of the PedPoP signing phase `ppImpl` against a fixed function `H`: the answer and
the new state are those of the pure handler `jP`. It is the step hypothesis of `runH_sim_fst` in
`outH_ppImpl`. -/
theorem runH_ppImpl_step (H : QD n G M → F) (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (st : PSt n F G M) (L : List (QD n G M)) :
    (runH H ((ppImpl S e s Y ns t).run st) L).1 = ((jP S e H s Y ns t).run st : Id _) := by
  rcases t with x | q
  · change (runH H ((liftM (OracleSpec.query (spec := QH n F G M) x) : OracleComp _ F) >>=
      fun v => pure (v, st)) L).1 = _
    rw [runH_query_bind]; rfl
  · cases q with
    | prep i => rfl
    | sign i m B =>
      change (runH H (liftP (signH S e s Y ns i m B st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_signH S e _ s Y ns i m B st []

/-- The PedPoP signing phase against a fixed function `H` is the run of the pure handler `jP`:
the same output and the same final state. -/
theorem outH_ppImpl {α : Type} (H : QD n G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (X : OracleComp (QSp n π F G M) α) (st : PSt n F G M) :
    outH H ((simulateQ (ppImpl S e s Y ns) X).run st) =
      ((simulateQ (jP S e H s Y ns) X).run st : Id _) :=
  runH_sim_fst H _ _ (runH_ppImpl_step S e H s Y ns) X st []

/-- The honest proof challenges against `H`. -/
def chH (H : QD n G M → F) {d : ℕ} (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) : Fin n → F :=
  fun i => H (.inl (hpt S a k i))

/-- **A PedPoP game run against `H`.** -/
noncomputable def ppEval {d : ℕ} (B : PPForger n d π F G M) (H : QD n G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (ns : Fin n → Fin K → F × F) : Bool :=
  let hbs := hbOf S e a k (chH S H a k)
  let r := outH H (B.kg1 ω hbs)
  if (corrL e).all (fun l => decide (kgOk S.g r.2 l (H (.inl (kgPt r.2 l))))) then
    let r2 := outH H (B.kg2 r.1 (hShares S e a))
    if FeldOk S e r.2 r2.2 then
      let Y := keyPP e hbs r.2
      let z := ((simulateQ (jP S e H (shareOf S e a r2.2) Y ns) (B.main r2.1)).run PSt.init :
        Id _)
      decide (WinPP S z.2 Y z.1.1 z.1.2.1 z.1.2.2 (H (.inr (.inr (z.1.2.1, Y, z.1.1)))))
    else false
  else false

/-- A PedPoP game run `ppOA` against a fixed function `H` returns `ppEval`. This turns both games
of `ppGame_le_wrap` into the pure runs that `wrap_wins` compares. -/
theorem outH_ppOA {d : ℕ} (B : PPForger n d π F G M) (H : QD n G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (ns : Fin n → Fin K → F × F) :
    outH H (ppOA S e B ω a k ns) = ppEval S e B H ω a k ns := by
  unfold ppOA hChal
  rw [outH_bind, outH_mapM]
  have hb : hbOf S e a k (fun i => ((List.finRange n).map fun i => outH H
      (if i ∈ corrSet e then pure 0 else kq (M := M) (hpt S a k i))).getD i 0) =
      hbOf S e a k (chH S H a k) := by
    funext i
    unfold hbOf
    by_cases hi : i ∈ corrSet e
    · simp [hi]
    · simp only [hi, ite_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp), List.getElem_finRange]
      simp only [hi, ite_false, Option.map_some, Option.getD_some, Fin.cast_mk, Fin.eta]
      rfl
  rw [hb]
  unfold ppBody kgComp ppEval
  simp only [bind_assoc, pure_bind, outH_bind, outH_ite, outH_pure]
  rw [kgVerify, outH_allM]
  simp only [outH_bind, outH_pure, kq, pq, outH_query, outH_ppImpl]

end eval2

/-! ## The anchors and the honest participants' state -/

section rel

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (e' : Fin (c + m) ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- When `e'` extends `e`, every participant corrupted in the smaller game is corrupted in the
larger one. -/
theorem corr_sub (he' : ∀ j, e' (Fin.castAdd m j) = e j) {i : Fin n} (hi : i ∈ corrSet e) :
    i ∈ corrSet e' := by
  simp only [corrSet, Finset.mem_map, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨j, rfl⟩ := hi
  exact ⟨_, he' j⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- When `e'` extends `e`, a participant that is not an anchor is corrupted in the smaller game
if and only if it is corrupted in the larger one. -/
theorem corr_iff (he' : ∀ j, e' (Fin.castAdd m j) = e j) {i : Fin n} (hi : ¬ anc e e' i) :
    i ∈ corrSet e ↔ i ∈ corrSet e' := by
  unfold anc at hi
  exact ⟨corr_sub e e' he', fun h => by by_contra h'; exact hi ⟨h, h'⟩⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem prepH_rel {c₁ c₂ : ℕ} (e₁ : Fin c₁ ↪ Fin n) (e₂ : Fin c₂ ↪ Fin n)
    (cp₁ cp₂ : Fin n → ℕ → G × G) (s₁ s₂ : PSt n F G M) (i : Fin n)
    (hc : i ∈ corrSet e₁ ↔ i ∈ corrSet e₂) (hcp : cp₁ i = cp₂ i) (hpub : s₁.pub i = s₂.pub i) :
    (prepH e₁ (π := π) K cp₁ s₁ i).1 = (prepH e₂ (π := π) K cp₂ s₂ i).1 ∧
      (((prepH e₁ (π := π) K cp₁ s₁ i).2 = s₁ ∧ (prepH e₂ (π := π) K cp₂ s₂ i).2 = s₂) ∨
        ∃ v, (prepH e₁ (π := π) K cp₁ s₁ i).2 = { s₁ with pub := Function.update s₁.pub i v } ∧
          (prepH e₂ (π := π) K cp₂ s₂ i).2 = { s₂ with pub := Function.update s₂.pub i v }) := by
  unfold prepH
  by_cases h : i ∉ corrSet e₁ ∧ s₁.pub i + π ≤ K
  · have h' : i ∉ corrSet e₂ ∧ s₂.pub i + π ≤ K := by rw [← hc, ← hpub]; exact h
    rw [ite_eq_left h, ite_eq_left h']
    exact ⟨by simp [hcp, hpub], Or.inr ⟨_, rfl, by rw [hpub]⟩⟩
  · have h' : ¬ (i ∉ corrSet e₂ ∧ s₂.pub i + π ≤ K) := by rw [← hc, ← hpub]; exact h
    rw [ite_eq_right h, ite_eq_right h']
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq M] in
theorem findPair_eq_of (cp₁ cp₂ : Fin n → ℕ → G × G) (s₁ s₂ : PSt n F G M) (i : Fin n)
    (B : CL n G) (hcp : cp₁ i = cp₂ i) (hpub : s₁.pub i = s₂.pub i)
    (hu : ∀ j, (i, j) ∈ s₁.used ↔ (i, j) ∈ s₂.used) :
    findPair cp₁ s₁ i B = findPair cp₂ s₂ i B := by
  unfold findPair
  rw [hpub]
  congr 1
  funext j
  simp only [hu j, hcp]

omit [DecidableEq M] in
theorem signP_rel {c₁ c₂ : ℕ} (e₁ : Fin c₁ ↪ Fin n) (e₂ : Fin c₂ ↪ Fin n) (g : G)
    (Hp : PD n G M → F) (cp₁ cp₂ : Fin n → ℕ → G × G)
    (resp₁ resp₂ : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (i : Fin n) (mm : M) (B : CL n G)
    (s₁ s₂ : PSt n F G M)
    (hc : i ∈ corrSet e₁ ↔ i ∈ corrSet e₂) (hcp : cp₁ i = cp₂ i) (hr : resp₁ i = resp₂ i)
    (hpub : s₁.pub i = s₂.pub i) (hu : ∀ j, (i, j) ∈ s₁.used ↔ (i, j) ∈ s₂.used)
    (hoff : s₁.off = s₂.off) :
    (signP e₁ g Hp cp₁ resp₁ Y i mm B s₁).1 = (signP e₂ g Hp cp₂ resp₂ Y i mm B s₂).1 ∧
      (((signP e₁ g Hp cp₁ resp₁ Y i mm B s₁).2 = s₁ ∧
          (signP e₂ g Hp cp₂ resp₂ Y i mm B s₂).2 = s₂) ∨
        ∃ (j : ℕ) (r : Rec n F G M),
          (signP e₁ g Hp cp₁ resp₁ Y i mm B s₁).2 =
            { s₁ with used := (i, j) :: s₁.used, recs := s₁.recs ++ [r], fix := true } ∧
          (signP e₂ g Hp cp₂ resp₂ Y i mm B s₂).2 =
            { s₂ with used := (i, j) :: s₂.used, recs := s₂.recs ++ [r], fix := true }) := by
  unfold signP
  by_cases h : i ∈ corrSet e₁
  · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.2 h')),
    findPair_eq_of cp₁ cp₂ s₁ s₂ i B hcp hpub hu]
  cases findPair cp₂ s₂ i B with
  | none => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some j =>
    simp only
    split_ifs
    · rw [hoff, hr]
      exact ⟨rfl, Or.inr ⟨j, _, rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **The step relation of the signing phase**: anchors' per-participant state in the wrapper's
state `s₂`, the others' in the larger game's `s₃`; the larger game's records are records of the
smaller game. -/
def WRel (s₁ s₂ s₃ : PSt n F G M) : Prop :=
  (∀ i, anc e e' i → s₁.pub i = s₂.pub i ∧ ∀ j, ((i, j) ∈ s₁.used ↔ (i, j) ∈ s₂.used)) ∧
  (∀ i, ¬ anc e e' i → s₁.pub i = s₃.pub i ∧ ∀ j, ((i, j) ∈ s₁.used ↔ (i, j) ∈ s₃.used)) ∧
  s₁.off = s₂.off ∧ s₁.off = s₃.off ∧ ∀ r ∈ s₃.recs, r ∈ s₁.recs

omit [DecidableEq G] [DecidableEq M] [AddCommGroup G] [Module F G] in
/-- The three initial states are related by `WRel`: the starting point of `main_rel` in
`wrap_wins`. -/
theorem wrel_init : WRel e e' (PSt.init : PSt n F G M) PSt.init PSt.init := by
  refine ⟨fun _ _ => ⟨rfl, fun _ => Iff.rfl⟩, fun _ _ => ⟨rfl, fun _ => Iff.rfl⟩, rfl, rfl, ?_⟩
  simp [PSt.init]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem wrel_pub_anc {s₁ s₂ s₃ : PSt n F G M} (h : WRel e e' s₁ s₂ s₃) {i : Fin n}
    (hi : anc e e' i) (v : ℕ) :
    WRel e e' { s₁ with pub := Function.update s₁.pub i v }
      { s₂ with pub := Function.update s₂.pub i v } s₃ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun l hl => ?_, fun l hl => ?_, h3, h4, h5⟩
  · by_cases hli : l = i
    · subst hli; simp [(h1 l hl).2]
    · simp [Function.update_of_ne hli, h1 l hl]
  · have hli : l ≠ i := fun h => hl (h ▸ hi)
    simp [Function.update_of_ne hli, h2 l hl]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem wrel_pub_nanc {s₁ s₂ s₃ : PSt n F G M} (h : WRel e e' s₁ s₂ s₃) {i : Fin n}
    (hi : ¬ anc e e' i) (v : ℕ) :
    WRel e e' { s₁ with pub := Function.update s₁.pub i v } s₂
      { s₃ with pub := Function.update s₃.pub i v } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun l hl => ?_, fun l hl => ?_, h3, h4, h5⟩
  · have hli : l ≠ i := fun h => hi (h ▸ hl)
    simp [Function.update_of_ne hli, h1 l hl]
  · by_cases hli : l = i
    · subst hli; simp [(h2 l hl).2]
    · simp [Function.update_of_ne hli, h2 l hl]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem wrel_sign_anc {s₁ s₂ s₃ : PSt n F G M} (h : WRel e e' s₁ s₂ s₃) {i : Fin n}
    (hi : anc e e' i) (j : ℕ) (r : Rec n F G M) :
    WRel e e' { s₁ with used := (i, j) :: s₁.used, recs := s₁.recs ++ [r], fix := true }
      { s₂ with used := (i, j) :: s₂.used, recs := s₂.recs ++ [r], fix := true } s₃ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun l hl => ⟨(h1 l hl).1, fun j' => ?_⟩, fun l hl => ⟨(h2 l hl).1, fun j' => ?_⟩, h3, h4,
    fun q hq => List.mem_append_left _ (h5 q hq)⟩
  · simp only [List.mem_cons, (h1 l hl).2 j']
  · have hli : l ≠ i := fun h => hl (h ▸ hi)
    simp only [List.mem_cons, Prod.mk.injEq, hli, false_and, false_or, (h2 l hl).2 j']

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
theorem wrel_sign_nanc {s₁ s₂ s₃ : PSt n F G M} (h : WRel e e' s₁ s₂ s₃) {i : Fin n}
    (hi : ¬ anc e e' i) (j : ℕ) (r : Rec n F G M) :
    WRel e e' { s₁ with used := (i, j) :: s₁.used, recs := s₁.recs ++ [r], fix := true } s₂
      { s₃ with used := (i, j) :: s₃.used, recs := s₃.recs ++ [r], fix := true } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun l hl => ⟨(h1 l hl).1, fun j' => ?_⟩, fun l hl => ⟨(h2 l hl).1, fun j' => ?_⟩, h3, h4,
    fun q hq => ?_⟩
  · have hli : l ≠ i := fun h => hi (h ▸ hl)
    simp only [List.mem_cons, Prod.mk.injEq, hli, false_and, false_or, (h1 l hl).2 j']
  · simp only [List.mem_cons, (h2 l hl).2 j']
  · rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h5 q hq)
    · exact List.mem_append_right _ hq

end rel

/-! ## The wrapper against a fixed function -/

section weval

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (e' : Fin (c + m) ↪ Fin n)

/-- KeyGen round 1 of the wrapper against a fixed function `H`. The forger `A` runs on the game's
honest broadcasts `hb` with the anchors' honest broadcasts filled in (their challenges `chH` read
from `H`); the wrapper stores these broadcasts and `A`'s, and returns `A`'s corrupted broadcasts
with the anchors' filled in. -/
theorem outH_kg1W [SampleableType F] (A : PPForger n (c + m) π F G M) (H : QD n G M → F)
    (τ : WTape A K) (hb : Fin n → Round1Msg (c + m + 1) F G) :
    outH H ((wrapPP (K := K) S e e' A).kg1 τ hb) =
      (⟨(outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).1, τ.a, τ.ns,
        repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb,
        (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).2, 0⟩,
        repl e e' (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb)
          (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).2) := by
  simp only [wrapPP]
  rw [outH_bind, ancChal, outH_mapM]
  have hr : repl e e' (hMsg S τ.a τ.k fun i => ((List.finRange n).map fun i => outH H
      (if anc e e' i then kq (M := M) (hpt S τ.a τ.k i) else pure 0)).getD i 0) hb =
      repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb := by
    funext i
    unfold repl
    by_cases hi : anc e e' i
    · simp only [hi, ite_true]
      unfold hMsg
      beta_reduce
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp), List.getElem_finRange]
      simp only [hi, ite_true, Option.map_some, Option.getD_some, Fin.cast_mk, Fin.eta, kq,
        outH_query]
      rfl
    · simp only [hi, ite_false]
  simp only [outH_bind, outH_pure, hr]

/-- KeyGen round 2 of the wrapper against a fixed function `H`. The forger `A` runs on the honest
shares `hsA`; the wrapper stores `A`'s new state and the anchors' signing shares `shA`, and
returns `A`'s corrupted shares, with the anchors' honest shares in the anchors' rows. -/
theorem outH_kg2W [SampleableType F] (A : PPForger n (c + m) π F G M) (H : QD n G M → F)
    (σ : WSt A K) (hs : Fin n → Fin n → F) :
    outH H ((wrapPP (K := K) S e e' A).kg2 σ hs) =
      ({ σ with
          st := (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).1
          sh := shA S e e' σ.a hs (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 },
        fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else
          (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 l i) := by
  simp only [wrapPP]
  rw [outH_bind, outH_pure]

variable {S e e'}

omit [DecidableEq M] in
/-- A hash query of the forger, through the wrapper's handler `wImpl` and then the larger game's
pure handler `jP`, is answered by `H x`; the wrapper's state and the game's state are unchanged. -/
theorem wstep_inl (H : QD n G M → F) (sh sT : Fin n → F) (Y Y' : G) (ns nsT : Fin n → Fin K → F × F)
    (x : QD n G M) (s₂ s₃ : PSt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT) ((wImpl S e e' (π := π) sh Y ns (.inl x)).run s₂)).run s₃ :
      Id _) = ((H x, s₂), s₃) := by
  simp [wImpl]
  rfl

omit [DecidableEq M] in
theorem wstep_prep_anc (H : QD n G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F) (i : Fin n) (hi : anc e e' i) (s₂ s₃ : PSt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT)
      ((wImpl S e e' (π := π) sh Y ns (.inr (.prep i))).run s₂)).run s₃ : Id _) =
      (prepH e (π := π) K (cpair S ns) s₂ i, s₃) := by
  simp only [wImpl, hi, ite_true]
  rfl

omit [DecidableEq M] in
theorem wstep_prep_nanc (H : QD n G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F) (i : Fin n) (hi : ¬ anc e e' i) (s₂ s₃ : PSt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT)
      ((wImpl S e e' (π := π) sh Y ns (.inr (.prep i))).run s₂)).run s₃ : Id _) =
      (((prepH e' (π := π) K (cpair S nsT) s₃ i).1, s₂),
        (prepH e' (π := π) K (cpair S nsT) s₃ i).2) := by
  simp [wImpl, hi]
  rfl

omit [DecidableEq M] in
theorem wstep_sign_anc (H : QD n G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F) (i : Fin n) (mm : M) (B : CL n G) (hi : anc e e' i)
    (s₂ s₃ : PSt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT)
      ((wImpl S e e' (π := π) sh Y ns (.inr (.sign i mm B))).run s₂)).run s₃ : Id _) =
      (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns sh) Y i mm B s₂, s₃) := by
  classical
  simp only [wImpl, hi, ite_true]
  change ((simulateQ (jP S e' H sT Y' nsT) (simulateQ (fwdL (spec₂ := SGS n π F G M))
    (liftP (signH S e sh Y ns i mm B s₂)))).run s₃ : Id _) = _
  rw [sim_fwd_pure H _ (fun x s => rfl) _ s₃ [], runH_liftP H _ [] [], runH_signH]

omit [DecidableEq M] in
theorem wstep_sign_nanc (H : QD n G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F) (i : Fin n) (mm : M) (B : CL n G) (hi : ¬ anc e e' i)
    (s₂ s₃ : PSt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT)
      ((wImpl S e e' (π := π) sh Y ns (.inr (.sign i mm B))).run s₂)).run s₃ : Id _) =
      (((signP e' S.g (fun p => H (.inr p)) (cpair S nsT) (respR S nsT sT) Y' i mm B s₃).1, s₂),
        (signP e' S.g (fun p => H (.inr p)) (cpair S nsT) (respR S nsT sT) Y' i mm B s₃).2) := by
  simp [wImpl, hi]
  rfl

omit [DecidableEq G] [DecidableEq M] in
theorem cpair_congr (ns ns' : Fin n → Fin K → F × F) (i : Fin n) (h : ns i = ns' i) :
    cpair S ns i = cpair S ns' i := by
  funext j; simp [cpair, nonce, h]

omit [DecidableEq G] [DecidableEq M] in
theorem respR_congr (ns ns' : Fin n → Fin K → F × F) (s s' : Fin n → F) (i : Fin n)
    (h : ns i = ns' i) (hs : s i = s' i) : respR S ns s i = respR S ns' s' i := by
  funext j B ρ c' δ; simp [respR, nonce, h, hs]

omit [DecidableEq M] in
/-- **The signing phase of the smaller game is the wrapper's run in the larger game.** -/
theorem main_rel (he' : ∀ j, e' (Fin.castAdd m j) = e j) (H : QD n G M → F)
    (sc sA sT : Fin n → F) (Y : G) (ns ns' nsT : Fin n → Fin K → F × F)
    (hns : ∀ i, anc e e' i → ns i = ns' i) (hnsT : ∀ i, ¬ anc e e' i → ns i = nsT i)
    (hsA : ∀ i, anc e e' i → sc i = sA i) (hsT : ∀ i, ¬ anc e e' i → sc i = sT i)
    {α : Type} (X : OracleComp (QSp n π F G M) α) :
    ∀ s₁ s₂ s₃, WRel e e' s₁ s₂ s₃ →
      ((simulateQ (jP S e H sc Y ns) X).run s₁ : Id _).1 =
          ((simulateQ (jP S e' H sT Y nsT)
            ((simulateQ (wImpl S e e' sA Y ns') X).run s₂)).run s₃ : Id _).1.1 ∧
        WRel e e' ((simulateQ (jP S e H sc Y ns) X).run s₁ : Id _).2
          ((simulateQ (jP S e' H sT Y nsT)
            ((simulateQ (wImpl S e e' sA Y ns') X).run s₂)).run s₃ : Id _).1.2
          ((simulateQ (jP S e' H sT Y nsT)
            ((simulateQ (wImpl S e e' sA Y ns') X).run s₂)).run s₃ : Id _).2 := by
  classical
  refine sim_wrap _ _ _ (WRel e e') (fun t s₁ s₂ s₃ hR => ?_) X
  rcases t with x | q
  · rw [wstep_inl]
    exact ⟨rfl, hR⟩
  · cases q with
    | prep i =>
      by_cases hi : anc e e' i
      · rw [wstep_prep_anc H _ _ _ _ _ _ i hi]
        change (prepH e (π := π) K (cpair S ns) s₁ i).1 = _ ∧
          WRel e e' (prepH e (π := π) K (cpair S ns) s₁ i).2 _ _
        obtain ⟨h1, h2⟩ := prepH_rel (π := π) (K := K) e e (cpair S ns) (cpair S ns') s₁ s₂ i
          Iff.rfl (cpair_congr _ _ i (hns i hi)) (hR.1 i hi).1
        refine ⟨h1, ?_⟩
        rcases h2 with ⟨ha, hb⟩ | ⟨v, ha, hb⟩
        · rw [ha, hb]; exact hR
        · rw [ha, hb]; exact wrel_pub_anc e e' hR hi v
      · rw [wstep_prep_nanc H _ _ _ _ _ _ i hi]
        change (prepH e (π := π) K (cpair S ns) s₁ i).1 = _ ∧
          WRel e e' (prepH e (π := π) K (cpair S ns) s₁ i).2 _ _
        obtain ⟨h1, h2⟩ := prepH_rel (π := π) (K := K) e e' (cpair S ns) (cpair S nsT) s₁ s₃ i
          (corr_iff e e' he' hi) (cpair_congr _ _ i (hnsT i hi)) (hR.2.1 i hi).1
        refine ⟨h1, ?_⟩
        rcases h2 with ⟨ha, hb⟩ | ⟨v, ha, hb⟩
        · rw [ha, hb]; exact hR
        · rw [ha, hb]; exact wrel_pub_nanc e e' hR hi v
    | sign i mm B =>
      by_cases hi : anc e e' i
      · rw [wstep_sign_anc H _ _ _ _ _ _ i mm B hi]
        change (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns sc) Y i mm B s₁).1 = _ ∧
          WRel e e' (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns sc) Y i mm B s₁).2
            _ _
        obtain ⟨h1, h2⟩ := signP_rel e e S.g (fun p => H (.inr p)) (cpair S ns) (cpair S ns')
          (respR S ns sc) (respR S ns' sA) Y i mm B s₁ s₂ Iff.rfl
          (cpair_congr _ _ i (hns i hi)) (respR_congr _ _ _ _ i (hns i hi) (hsA i hi))
          (hR.1 i hi).1 (hR.1 i hi).2 hR.2.2.1
        refine ⟨h1, ?_⟩
        rcases h2 with ⟨ha, hb⟩ | ⟨j, r, ha, hb⟩
        · rw [ha, hb]; exact hR
        · rw [ha, hb]; exact wrel_sign_anc e e' hR hi j r
      · rw [wstep_sign_nanc H _ _ _ _ _ _ i mm B hi]
        change (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns sc) Y i mm B s₁).1 = _ ∧
          WRel e e' (signP e S.g (fun p => H (.inr p)) (cpair S ns) (respR S ns sc) Y i mm B s₁).2
            _ _
        obtain ⟨h1, h2⟩ := signP_rel e e' S.g (fun p => H (.inr p)) (cpair S ns) (cpair S nsT)
          (respR S ns sc) (respR S nsT sT) Y i mm B s₁ s₃ (corr_iff e e' he' hi)
          (cpair_congr _ _ i (hnsT i hi)) (respR_congr _ _ _ _ i (hnsT i hi) (hsT i hi))
          (hR.2.1 i hi).1 (hR.2.1 i hi).2 hR.2.2.2.1
        refine ⟨h1, ?_⟩
        rcases h2 with ⟨ha, hb⟩ | ⟨j, r, ha, hb⟩
        · rw [ha, hb]; exact hR
        · rw [ha, hb]; exact wrel_sign_nanc e e' hR hi j r

end weval

/-! ## KeyGen agrees -/

section agree

variable [DecidableEq M] {S : Setup n F G Ctx} {e : Fin c ↪ Fin n}
  {e' : Fin (c + m) ↪ Fin n} (he' : ∀ j, e' (Fin.castAdd m j) = e j)
  {a a' aT : Fin n → Fin (c + m + 1) → F} {k k' kT : Fin n → F}
  (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
  (hk : ∀ i, k i = if anc e e' i then k' i else kT i)
include he' ha

include hk in
omit [DecidableEq M] in
/-- The honest broadcasts the forger sees are those of the smaller game. -/
theorem hb_eq (H : QD n G M → F) :
    repl e e' (hMsg S a' k' (chH S H a' k')) (hbOf S e' aT kT (chH S H aT kT)) =
      hbOf S e a k (chH S H a k) := by
  funext i
  unfold repl hbOf hMsg chH hpt
  by_cases hi : anc e e' i
  · rw [ite_eq_left hi, ite_eq_right hi.2, ha i, hk i, ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ha i, hk i, ite_eq_right hi, ite_eq_right hi]
    by_cases hc : i ∈ corrSet e
    · rw [ite_eq_left hc, ite_eq_left (corr_sub e e' he' hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((corr_iff e e' he' hi).2 h))]

omit [DecidableEq M] in
/-- The honest shares the forger sees are those of the smaller game. -/
theorem hs_eq : hsA S e e' a' (hShares S e' aT) = hShares S e a := by
  funext i l
  unfold hsA hShares
  by_cases h : i ∉ corrSet e ∧ l ∈ corrSet e
  · rw [ite_eq_left h, ite_eq_left h, ha i]
    by_cases hi : anc e e' i
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi,
        ite_eq_left ⟨fun h' => h.1 ((corr_iff e e' he' hi).2 h'), corr_sub e e' he' h.2⟩]
  · rw [ite_eq_right h, ite_eq_right h]

omit [DecidableEq M] in
/-- The signing shares of the non-anchors agree. -/
theorem shareT_eq (cs : Fin n → Fin n → F) (i : Fin n) :
    shareOf S e' aT (fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else cs l i) i =
      shareOf S e a cs i := by
  unfold shareOf
  refine Finset.sum_congr rfl fun l _ => ?_
  beta_reduce
  rw [ha l]
  by_cases hl : anc e e' l
  · rw [ite_eq_left hl.1, ite_eq_left hl, ite_eq_right hl.2, ite_eq_left hl]
  · rw [ite_eq_right hl]
    by_cases hc : l ∈ corrSet e
    · rw [ite_eq_left (corr_sub e e' he' hc), ite_eq_right hl, ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ((corr_iff e e' he' hl).2 h)), ite_eq_right hc,
        ite_eq_right hl]

omit [DecidableEq M] in
/-- The anchors' signing shares agree. -/
theorem shareA_eq (cs : Fin n → Fin n → F) (i : Fin n) (hi : anc e e' i) :
    shA S e e' a' (hShares S e' aT) cs i = shareOf S e a cs i := by
  unfold shA shareOf hShares
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hc : l ∈ corrSet e
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, ha l]
    by_cases hl : anc e e' l
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl,
        ite_eq_left ⟨fun h => hc ((corr_iff e e' he' hl).2 h), hi.1⟩]

end agree

omit [Field F] [Module F G] in
/-- The group keys agree. -/
theorem key_eq {e : Fin c ↪ Fin n} {e' : Fin (c + m) ↪ Fin n}
    (he' : ∀ j, e' (Fin.castAdd m j) = e j) (X hb' hbs bc : Fin n → Round1Msg (c + m + 1) F G)
    (hX : repl e e' X hb' = hbs) :
    keyPP e' hb' (repl e e' hbs bc) = keyPP e hbs bc := by
  classical
  unfold keyPP
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold repl
  by_cases hl : anc e e' l
  · rw [ite_eq_left hl.1, ite_eq_left hl, ite_eq_right hl.2]
  · rw [ite_eq_right hl]
    by_cases hc : l ∈ corrSet e
    · rw [ite_eq_left (corr_sub e e' he' hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ((corr_iff e e' he' hl).2 h)), ite_eq_right hc, ← hX]
      unfold repl
      rw [ite_eq_right hl]

section core

variable [DecidableEq G] [DecidableEq M]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- A pure-handler run of `Prod.fst <$> X` is the run of `X` with its output projected; the final
state is the same. `wrap_wins` uses it to remove the projection in the wrapper's `main`. -/
theorem sim_map_fst {σ α β : Type} (I : QueryImpl (QSp n π F G M) (StateT σ Id))
    (X : OracleComp (QSp n π F G M) (α × β)) (s : σ) :
    ((simulateQ I (Prod.fst <$> X)).run s : Id _) =
      (((simulateQ I X).run s : Id _).1.1, ((simulateQ I X).run s : Id _).2) := by
  simp [simulateQ_map, StateT.run_map]
  rfl

/-- **The pointwise implication**: against any fixed function, if the forger wins the smaller
game, the wrapper wins the larger game. -/
theorem wrap_wins [SampleableType F] {S : Setup n F G Ctx} {e : Fin c ↪ Fin n}
    {e' : Fin (c + m) ↪ Fin n} (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (A : PPForger n (c + m) π F G M) (H : QD n G M → F) (ω : A.Tape)
    {a a' aT : Fin n → Fin (c + m + 1) → F} {k k' kT : Fin n → F}
    {ns ns' nsT : Fin n → Fin K → F × F}
    (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
    (hk : ∀ i, k i = if anc e e' i then k' i else kT i)
    (hns : ∀ i, ns i = if anc e e' i then ns' i else nsT i)
    (hwin : ppEval S e A H ω a k ns = true) :
    ppEval S e' (wrapPP (K := K) S e e' A) H ⟨ω, a', k', ns'⟩ aT kT nsT = true := by
  unfold ppEval at hwin ⊢
  dsimp only at hwin ⊢
  erw [outH_kg1W]
  dsimp only
  rw [hb_eq he' ha hk H]
  set hbs := hbOf S e a k (chH S H a k) with hhbs
  set r := outH H (A.kg1 ω hbs) with hr
  erw [outH_kg2W]
  dsimp only
  rw [hs_eq he' ha]
  set r2 := outH H (A.kg2 r.1 (hShares S e a)) with hr2
  rw [key_eq he' _ _ hbs r.2 (hb_eq he' ha hk H)]
  have hok : ((corrL e).all fun l =>
      decide (kgOk S.g r.2 l (H (Sum.inl (kgPt r.2 l))))) = true := by
    by_contra h; rw [ite_eq_right h] at hwin; exact Bool.false_ne_true hwin
  rw [ite_eq_left hok] at hwin
  have hfe : FeldOk S e r.2 r2.2 := by
    by_contra h; rw [ite_eq_right h] at hwin; exact Bool.false_ne_true hwin
  rw [ite_eq_left hfe] at hwin
  have hok' : ((corrL e').all fun l => decide (kgOk S.g (repl e e' hbs r.2) l
      (H (Sum.inl (kgPt (repl e e' hbs r.2) l))))) = true := by
    rw [List.all_eq_true]
    intro l hl
    have hl' : l ∈ corrSet e' := by simpa [corrL] using hl
    by_cases hla : anc e e' l
    · have hm : repl e e' hbs r.2 l =
          ⟨commit S.g (a l), ⟨k l • S.g, k l + a l 0 * H (.inl (hpt S a k l))⟩⟩ := by
        rw [repl, ite_eq_left hla, hhbs, hbOf, ite_eq_right hla.2]; rfl
      have hp : kgPt (repl e e' hbs r.2) l = hpt S a k l := by rw [kgPt, hm]; rfl
      rw [hp]
      exact decide_eq_true (kgOk_honest S.g _ l (a l) (k l) _ hm)
    · have hm : repl e e' hbs r.2 l = r.2 l := by rw [repl, ite_eq_right hla]
      have hc : l ∈ corrSet e := (corr_iff e e' he' hla).2 hl'
      have := List.all_eq_true.1 hok l (by simpa [corrL] using hc)
      rw [decide_eq_true_eq] at this ⊢
      unfold kgOk kgPt at this ⊢
      rw [hm]; exact this
  have hfe' : FeldOk S e' (repl e e' hbs r.2)
      (fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else r2.2 l i) := by
    intro l hl i hi
    beta_reduce
    by_cases hla : anc e e' l
    · rw [ite_eq_left hla, repl, ite_eq_left hla, hhbs, hbOf, ite_eq_right hla.2, ha l,
        ite_eq_left hla]
      exact shareValid_honest S.g (a' l) (S.pt i)
    · rw [ite_eq_right hla, repl, ite_eq_right hla]
      exact hfe l ((corr_iff e e' he' hla).2 hl) i (fun h => hi (corr_sub e e' he' h))
  rw [ite_eq_left hok', ite_eq_left hfe']
  simp only [wrapPP]
  simp only [decide_eq_true_eq] at hwin ⊢
  simp only [sim_map_fst]
  obtain ⟨hout, hrel⟩ := main_rel he' H (shareOf S e a r2.2) (shA S e e' a' (hShares S e' aT) r2.2)
    (shareOf S e' aT fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else r2.2 l i)
    (keyPP e hbs r.2) ns ns' nsT (fun i hi => by rw [hns i, ite_eq_left hi])
    (fun i hi => by rw [hns i, ite_eq_right hi]) (fun i hi => (shareA_eq he' ha r2.2 i hi).symm)
    (fun i _ => (shareT_eq he' ha r2.2 i).symm) (A.main r2.1) PSt.init PSt.init PSt.init
    (wrel_init e e')
  rw [← hout]
  exact decide_eq_true ⟨fun q hq => hwin.1 q (hrel.2.2.2.2 q hq), hwin.2⟩

end core

/-! ## Query bounds -/

section bound

variable {ι ι' σ α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

omit [Field F] [AddCommGroup G] [Module F G] in
/-- Query bounds through a stateful simulation with two kinds of costly source queries (other
source queries make no target query of the counted kind). -/
theorem simulateQ_bound_two {p₁ p₂ : ι → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {q : ι' → Prop} [DecidablePred q] (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (a b : ℕ) (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q
      ((if p₁ t then a else 0) + (if p₂ t then b else 0)))
    (oa : OracleComp spec α) :
    ∀ n₁ n₂ s, IsQueryBoundP oa p₁ n₁ → IsQueryBoundP oa p₂ n₂ →
      IsQueryBoundP ((simulateQ impl oa).run s) q (a * n₁ + b * n₂) := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _; trivial
  | query_bind t k ih =>
    intro n₁ n₂ s h₁ h₂
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hb := isQueryBoundP_bind (hstep t s) (fun x _ =>
      ih x.1 (if p₁ t then n₁ - 1 else n₁) (if p₂ t then n₂ - 1 else n₂) x.2 (h₁.2 x.1) (h₂.2 x.1))
    refine hb.mono ?_
    have hsplit : ∀ x y : ℕ, 0 < y → x * y = x + x * (y - 1) := fun x y hy => by
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_lt hy
      simp [Nat.mul_succ, Nat.add_comm]
    by_cases ht1 : p₁ t <;> by_cases ht2 : p₂ t
    · have e1 := hsplit a n₁ (h₁.1.resolve_left (not_not.mpr ht1))
      have e2 := hsplit b n₂ (h₂.1.resolve_left (not_not.mpr ht2))
      simp only [ht1, ht2, ite_true]; omega
    · have e1 := hsplit a n₁ (h₁.1.resolve_left (not_not.mpr ht1))
      simp only [ht1, ht2, ite_true, ite_false]; omega
    · have e2 := hsplit b n₂ (h₂.1.resolve_left (not_not.mpr ht2))
      simp only [ht1, ht2, ite_true, ite_false]; omega
    · simp only [ht1, ht2, ite_false]; omega

variable [DecidableEq G] [DecidableEq M]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem fwd_liftP_boundL (X : OracleComp (PH n F G M) α) :
    ∀ k, X.IsQueryBoundP (fun _ => True) k →
      (simulateQ (fwdL (spec₂ := SGS n π F G M)) (liftP X)).IsQueryBoundP
        (fun x : (QSp n π F G M).Domain => x.isLeft = true) k := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind p k ih =>
    intro b hb
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hb ⊢
    exact ⟨hb.1, fun v => ih v _ (hb.2 v)⟩

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem fwd_liftP_boundS (X : OracleComp (PH n F G M) α) :
    (simulateQ (fwdL (spec₂ := SGS n π F G M)) (liftP X)).IsQueryBoundP
        (fun x : (QSp n π F G M).Domain => isSignS x = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind p k ih =>
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isSignS]), fun v => ?_⟩
    rw [ite_eq_right (by simp [isSignS])]
    exact ih v

omit [DecidableEq M] in
theorem signH_bound (S : Setup n F G Ctx) (e : Fin c ↪ Fin n) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (i : Fin n) (mm : M) (B : CL n G) (st : PSt n F G M) :
    (signH S e sh Y ns i mm B st).IsQueryBoundP (fun _ => True) (n + 1) := by
  unfold signH
  split_ifs
  · trivial
  all_goals split
  all_goals first
    | trivial
    | refine isQueryBoundP_bind (((mapM_bound _ _ (fun _ => 1) (fun l => ?_) _)).mono
          (by simp)) fun ρs _ => isQueryBoundP_bind (m := 0) ?_ fun _ _ => trivial
      · unfold rq; split_ifs
        · simp [hq]
        · trivial
      · simp [hq]

variable {S : Setup n F G Ctx} {e : Fin c ↪ Fin n} {e' : Fin (c + m) ↪ Fin n}

omit [DecidableEq M] in
/-- One step of the wrapper's handler `wImpl`, counted in hash queries of the larger game: at
most one for a hash query of the forger, at most `n + 1` for a signing request (an anchor's
`signH`), and none for a preprocessing request. -/
theorem wImpl_stepH (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (s : PSt n F G M) :
    ((wImpl S e e' sh Y ns t).run s).IsQueryBoundP (fun x => x.isLeft = true)
      ((if t.isLeft = true then 1 else 0) + (if isSignS t = true then n + 1 else 0)) := by
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp
  · cases q with
    | prep i =>
      by_cases hi : anc e e' i
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_left hi]; trivial
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        simp
    | sign i mm B =>
      by_cases hi : anc e e' i
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_left hi]
        exact (fwd_liftP_boundL _ _ (signH_bound S e sh Y ns i mm B s)).mono (by simp [isSignS])
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        simp

omit [DecidableEq M] in
/-- One step of the wrapper's handler `wImpl`, counted in signing requests of the larger game: at
most one for a signing request of the forger, none for any other query. -/
theorem wImpl_stepS (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (s : PSt n F G M) :
    ((wImpl S e e' sh Y ns t).run s).IsQueryBoundP (fun x => isSignS x = true)
      (if isSignS t = true then 1 else 0) := by
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp [isSignS]
  · cases q with
    | prep i =>
      by_cases hi : anc e e' i
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_left hi]; trivial
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        simp [isSignS]
    | sign i mm B =>
      by_cases hi : anc e e' i
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_left hi]
        exact (fwd_liftP_boundS _).mono (Nat.zero_le _)
      · change IsQueryBoundP (if anc e e' i then _ else _) _ _
        rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        simp [isSignS]

omit [DecidableEq M] in
/-- **The wrapper's query bounds**: the anchors' KeyGen proofs add at most `n` hash queries to
round 1, and each anchor signing request at most `n + 1` hash queries. -/
theorem wrap_bounded [SampleableType F] {A : PPForger n (c + m) π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) :
    PPBounded (wrapPP (K := K) S e e' A) (n + q₁) q₂ (qM + (n + 1) * qS) qS where
  kg1 τ hb := by
    simp only [wrapPP]
    refine isQueryBoundP_bind ((mapM_bound _ _ (fun _ => 1) (fun i => ?_) _).mono (by simp))
      fun cs _ => (isQueryBoundP_bind (hA.kg1 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by simp)
    split
    · simp [kq]
    · trivial
  kg2 σ hs := by
    simp only [wrapPP]
    exact (isQueryBoundP_bind (hA.kg2 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  mainH σ := by
    simp only [wrapPP]
    rw [isQueryBoundP_map_iff]
    simpa using simulateQ_bound_two _ 1 (n + 1) (wImpl_stepH _ _ _) (A.main σ.st) qM qS
      PSt.init (hA.mainH _) (hA.mainS _)
  mainS σ := by
    simp only [wrapPP]
    rw [isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainS _) (wImpl_stepS _ _ _) _

end bound

/-! ## The probability hop -/

section prob

variable [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype G] [Fintype M]
  (S : Setup n F G Ctx) (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] [SampleableType F]
  [Fintype G] [Fintype M] in
/-- Success probabilities are monotone under a common first sampling: if `f x` succeeds at most as
often as `g x` for every `x` in the support of `mx`, then `mx >>= f` succeeds at most as often as
`mx >>= g`. -/
theorem prEvent_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ x ∈ support mx, Pr{let b ← f x}[b = true] ≤ Pr{let b ← g x}[b = true]) :
    Pr{let b ← mx >>= f}[b = true] ≤ Pr{let b ← mx >>= g}[b = true] := by
  simpa using prEvent_bind_le_add mx f g (fun b => b = true) (fun b => b = true) 0
    (fun x hx => by simpa using h x hx)

/-- The smaller game, with the anchors' randomness split off and the oracle drawn eagerly. -/
theorem ppGame_split (A : PPForger n (c + m) π F G M) :
    ppGame (K := K) S e A =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let ns' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let nsT ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (QD n G M → F) : ProbComp _)
      pure (outH H (ppOA S e A ω (mixF (fun i => ¬ anc e e' i) a' aT)
        (mixF (fun i => ¬ anc e e' i) k' kT) (mixF (fun i => ¬ anc e e' i) ns' nsT)))) := by
  unfold ppGame
  refine EvalDistEq.bind_right _ fun ω => ?_
  have e1 : ∀ a k ns, (simulateQ (QH n F G M).randomOracle (ppOA (K := K) S e A ω a k ns)).run' ∅
      =ᵈ (($ᵗ (QD n G M → F) : ProbComp _) >>= fun H =>
        pure (outH H (ppOA S e A ω a k ns))) := fun a k ns => by
    refine (lazy_eq_eager _).trans ?_
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.refl _
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun ns => e1 a k ns).trans ?_
  refine (unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun kT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine EvalDistEq.bind_right _ fun a' => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun k' => ?_
  refine (EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- The larger game against the wrapper, with the oracle drawn eagerly. -/
theorem ppGame_wrap_eq (A : PPForger n (c + m) π F G M) :
    ppGame (K := K) S e' (wrapPP (K := K) S e e' A) =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let ns' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let nsT ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (QD n G M → F) : ProbComp _)
      pure (outH H (ppOA S e' (wrapPP (K := K) S e e' A) ⟨ω, a', k', ns'⟩ aT kT nsT))) := by
  unfold ppGame
  simp only [wrapPP, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun a' =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun ns' =>
    EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_right _ fun kT =>
    EvalDistEq.bind_right _ fun nsT => ?_
  refine (lazy_eq_eager _).trans ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

omit [Fintype G] [Fintype M] in
/-- **The wrapper wins at least as often**: the forger's success against the smaller corruption
set is at most the wrapper's success against the larger one. -/
theorem ppGame_le_wrap [Finite M] [Finite G] (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (A : PPForger n (c + m) π F G M) :
    Pr{let b ← ppGame (K := K) S e A}[b = true] ≤
      Pr{let b ← ppGame (K := K) S e' (wrapPP (K := K) S e e' A)}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [(ppGame_split S e e' A).prEvent_eq, (ppGame_wrap_eq S e e' A).prEvent_eq]
  refine prEvent_bind_mono _ _ _ fun ω _ => ?_
  refine prEvent_bind_mono _ _ _ fun a' _ => ?_
  refine prEvent_bind_mono _ _ _ fun k' _ => ?_
  refine prEvent_bind_mono _ _ _ fun ns' _ => ?_
  refine prEvent_bind_mono _ _ _ fun aT _ => ?_
  refine prEvent_bind_mono _ _ _ fun kT _ => ?_
  refine prEvent_bind_mono _ _ _ fun nsT _ => ?_
  refine prEvent_bind_mono _ _ _ fun H _ => ?_
  rw [outH_ppOA]
  erw [outH_ppOA]
  have hmix : ∀ {X : Type} (u v : Fin n → X) (i : Fin n),
      mixF (fun i => ¬ anc e e' i) u v i = if anc e e' i then u i else v i := by
    intro X u v i; by_cases h : anc e e' i <;> simp [mixF, h]
  by_cases hb : ppEval S e A H ω (mixF (fun i => ¬ anc e e' i) a' aT)
      (mixF (fun i => ¬ anc e e' i) k' kT) (mixF (fun i => ¬ anc e e' i) ns' nsT) = true
  · rw [wrap_wins he' A H ω (hmix a' aT) (hmix k' kT) (hmix ns' nsT) hb]
    rw [hb]
  · simp only [Bool.not_eq_true] at hb
    rw [hb]
    simp

end prob

/-! ## The theorem -/

/-- **Plain FROST (FROST1) with PedPoP key generation is unforgeable under OMDL for any number
`c ≤ t − 1` of corruptions** (ROM, strong win condition, threshold `t = c + m + 1`). The forger `A`
corrupts `e`; the reduction is the PedPoP reduction run on the wrapper `wrapPP S e e' A`, which
corrupts `e' ⊇ e` and plays the `m` extra participants honestly. Its bounds are those of `A`
with `n` more round-1 hash queries and `n + 1` more hash queries per signing request. -/
theorem plainFrostPedPoP_omdl_fewer [DecidableEq F] [DecidableEq G] [DecidableEq M]
    [SampleableType F] [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx)
    (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (h : Fin n) (hh : h ∉ corrSet e') (hinj : Function.Injective (· • S.g : F → G))
    (A : PPForger n (c + m) π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS) (N : ℕ) :
    let Q := (n + q₁) + (c + m) + q₂ + (qM + (n + 1) * qS)
    let q := (n + q₁) * (1 + (c + m) * N) + q₂ + (qM + (n + 1) * qS) + (n + 1) * qS + 1
    let ε := Pr{let b ← ppGame (K := K) S e A}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹))
    ε * (ε / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e'
        (toB S e' h (wrapPP (K := K) S e e' A) Q N)))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  intro Q q ε
  have hW := plainFrostPedPoP_omdl (K := K) S e' h hh hinj (wrapPP (K := K) S e e' A)
    (wrap_bounded hA) N
  have hle : ε ≤ Pr{let b ← ppGame (K := K) S e' (wrapPP (K := K) S e e' A)}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) :=
    tsub_le_tsub_right (ppGame_le_wrap S e e' he' A) _
  refine le_trans ?_ hW
  exact tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _

end Frost.Fewer.PlainPedPoP
