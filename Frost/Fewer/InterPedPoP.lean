import Frost.Inter.PedPoP.Theorem
import Frost.Fewer.Inter
import Frost.Fewer.Wrap
import Frost.Plain.Complete
import Frost.Fewer.PlainPedPoP

/-!
  # FROST-Interactive with PedPoP key generation and fewer corruptions

  `Frost.Inter.PedPoP.frostInterPedPoP_omdl` covers threshold `d + 1` with exactly `d` corrupted
  participants. The game `ppGame S e A` with `e : Fin c ↪ Fin n` and a forger
  `A : PPForger n (c + m) π F G M` has threshold `c + m + 1` and only `c` corruptions.

  **The wrapper forger** `wrapIPP S e e' A`: for corrupted participants `e'` of size `c + m`
  extending `e` (the `m` extra ones are the *anchors*, `Frost.Fewer.PlainPedPoP.anc`), it plays the
  `(c + m)`-game and runs `A`, playing the anchors honestly with fresh randomness on its own tape:
  * KeyGen round 1: it computes the anchors' broadcasts (Feldman commitment, proof of possession
    with a hashed challenge), gives `A` the honest broadcasts with the anchors' entries filled in,
    and returns `A`'s corrupted broadcasts with the anchors' entries replaced by their honest ones;
  * KeyGen round 2: it gives `A` the honest shares plus the anchors' shares, returns `A`'s shares
    plus the anchors' shares, and computes the anchors' signing shares and the group key;
  * signing: requests to anchors are answered by the honest code of the game (`ppImpl`) on the
    wrapper's own state, its hash queries forwarded; everything else is forwarded.

  **Coupling.** Splitting the `c`-game's honest randomness into the `(c + m)`-game's (non-anchors)
  and the wrapper's (anchors) (`unif_mix_evalDistEq`) and drawing the random oracle eagerly
  (`lazy_eq_eager`), both games run against the same function. If `A` passes the `c`-game's
  KeyGen checks, the `(c + m)`-game's pass (the anchors are honest, `kgOk_honest`), the forger
  sees the same broadcasts and shares, the keys and the honest signing shares agree, and by the
  locality of the honest steps (`stepI_local`) the signing runs answer alike, the records of the
  `(c + m)`-game being among those of the `c`-game. Under the strong win condition a win of `A`
  is a win of the wrapper (`wrap_wins`, `ppGame_le_wrap`). The wrapper makes at most `n` more
  round-1 hash queries and `2n` more hash queries per request (`wrap_bounded`).

  Checked claims: `ppGame_le_wrap`, `wrap_bounded`, `frostInterPedPoP_omdl_fewer`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.InterPedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Inter.PedPoP Frost.Fewer Frost.Fewer.Inter
open Frost.Plain.PedPoP (KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt
  outH_query_bind runH_fst_log mapM_bound kgOk_honest)
open Frost.Fewer.PlainPedPoP (anc hMsg repl hsA shA outH_bind outH_pure outH_ite outH_query
  outH_mapM outH_allM corr_sub corr_iff hs_eq shareT_eq shareA_eq key_eq simulateQ_bound_two
  prEvent_bind_mono)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

/-! ## The wrapper -/

section wrap

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (e' : Fin (c + m) ↪ Fin n)

/-- The wrapper's tape: the forger's tape, then the anchors' polynomials, proof nonces, tuple
secrets and tuple proof nonces (only the anchors' entries are used). -/
structure WTape (A : PPForger n (c + m) π F G M) (K : ℕ) where
  /-- The forger's tape. -/
  ω : A.Tape
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- Anchor proof nonces. -/
  k : Fin n → F
  /-- Anchor tuple secrets. -/
  ns : Fin n → Fin K → F × F × F × F
  /-- Anchor tuple proof nonces. -/
  ks : Fin n → Fin K → F × F

/-- The wrapper's state between its stages. -/
structure WSt (A : PPForger n (c + m) π F G M) (K : ℕ) where
  /-- The forger's state. -/
  st : A.St
  /-- Anchor polynomials. -/
  a : Fin n → Fin (c + m + 1) → F
  /-- Anchor tuple secrets. -/
  ns : Fin n → Fin K → F × F × F × F
  /-- Anchor tuple proof nonces. -/
  ks : Fin n → Fin K → F × F
  /-- The honest broadcasts given to the forger. -/
  hb : Fin n → Round1Msg (c + m + 1) F G
  /-- The forger's corrupted broadcasts. -/
  bc : Fin n → Round1Msg (c + m + 1) F G
  /-- The anchors' signing shares. -/
  sh : Fin n → F

/-- The anchors' proof challenges, in participant order (`0` elsewhere). -/
def ancChal (a : Fin n → Fin (c + m + 1) → F) (k : Fin n → F) :
    OracleComp (QH n π F G M) (List F) :=
  (List.finRange n).mapM fun i =>
    if anc e e' i then kq (π := π) (M := M) (hpt S a k i) else pure 0

/-- The participant a request goes to. -/
def partS : SQ n π F G M → Fin n
  | .prep1 i => i
  | .prep2 i _ => i
  | .prep3 i _ => i
  | .sign1 i _ _ => i
  | .sign2 i _ _ => i

/-- The wrapper's signing-phase handler: requests to anchors are answered by the game's honest
code on the wrapper's own state (its hash queries forwarded), everything else is forwarded. -/
noncomputable def wImpl (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (ISt n F G M) (OracleComp (QSp n π F G M)))
  | .inl x => fun st => (fun v => (v, st)) <$>
      (liftM (OracleSpec.query (spec := QSp n π F G M) (.inl x)) : OracleComp _ F)
  | .inr q => fun st => if anc e e' (partS q) then
      simulateQ (fwdL (spec₂ := SGS n π F G M)) ((ppImpl S e sh Y ns ks (.inr q)).run st) else
      (fun v => (v, st)) <$>
        (liftM (OracleSpec.query (spec := QSp n π F G M) (.inr q)) : OracleComp _ q.Range)

/-- **The wrapper forger**: corrupts the `c + m` participants `e'`, plays the anchors honestly
(KeyGen and signing) with its own randomness, and runs `A` (which corrupts `e`) on the rest. -/
noncomputable def wrapIPP [SampleableType F] (A : PPForger n (c + m) π F G M) :
    PPForger n (c + m) π F G M where
  Tape := WTape A K
  gen := do
    let ω ← A.gen
    let a ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
    let k ← ($ᵗ (Fin n → F) : ProbComp _)
    let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
    let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
    pure ⟨ω, a, k, ns, ks⟩
  St := WSt A K
  kg1 τ hb := do
    let cs ← ancChal S e e' (π := π) (M := M) τ.a τ.k
    let hA := repl e e' (hMsg S τ.a τ.k fun i => cs.getD i 0) hb
    let r ← A.kg1 τ.ω hA
    pure (⟨r.1, τ.a, τ.ns, τ.ks, hA, r.2, 0⟩, repl e e' hA r.2)
  kg2 σ hs := do
    let r ← A.kg2 σ.st (hsA S e e' σ.a hs)
    pure ({ σ with st := r.1, sh := shA S e e' σ.a hs r.2 },
      fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else r.2 l i)
  main σ := Prod.fst <$>
    (simulateQ (wImpl S e e' σ.sh (keyPP e σ.hb σ.bc) σ.ns σ.ks) (A.main σ.st)).run ISt.init

end wrap

/-! ## Eager evaluation -/

section eval

variable [DecidableEq F] [DecidableEq G] [DecidableEq M]

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash computation lifted to the joint oracle, run eagerly, is its eager run against
the signing part of the function. -/
theorem runH_liftP {α : Type} (H : QD n π F G M → F) (X : OracleComp (IH n π F G M) α) :
    ∀ L L', (runH H (liftP X) L).1 = (runH (fun p => H (.inr p)) X L').1 := by
  induction X using OracleComp.inductionOn with
  | pure a => intro L L'; rfl
  | query_bind p k ih =>
    intro L L'
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq]
    rw [runH_query_bind, runH_query_bind]
    exact ih _ _ _

variable (S : Setup n F G Ctx) {d c₀ : ℕ} (e : Fin c₀ ↪ Fin n)

/-- The signing phase's handler against a fixed function `H`: the honest participants'
pure semantics (`Frost.Inter.implPI`) with the real tuple data, shares `s` and key `Y`. -/
noncomputable def jP (H : QD n π F G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) :
    QueryImpl (QSp n π F G M) (StateT (ISt n F G M) Id)
  | .inl x => pure (H x)
  | .inr (.prep1 i) => fun st =>
    pure (prep1P S e (K := K) (honR S ns ks) (fun p => H (.inr p)) i st)
  | .inr (.prep2 i Ks) => fun st => pure (prep2P (honR S ns ks) (fun p => H (.inr p)) i Ks st)
  | .inr (.prep3 i LJ) => fun st => pure (prep3P S (fun p => H (.inr p)) i LJ st)
  | .inr (.sign1 i m B) => fun st =>
    pure (sign1P e (honR S ns ks) (fun p => H (.inr p)) i m B st)
  | .inr (.sign2 i j ρs) => fun st =>
    pure (sign2P S (honR S ns ks) (fun p => H (.inr p)) (respRI S ns s) Y i j ρs st)

/-- One step of the signing phase, run eagerly, is a step of `jP`. -/
theorem runH_ppImpl_step (H : QD n π F G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain) (st : ISt n F G M) (L : List (QD n π F G M)) :
    (runH H ((ppImpl S e s Y ns ks t).run st) L).1 = ((jP S e H s Y ns ks t).run st : Id _) := by
  rcases t with x | q
  · change (runH H ((liftM (OracleSpec.query (spec := QH n π F G M) x) : OracleComp _ F) >>=
      fun v => pure (v, st)) L).1 = _
    rw [runH_query_bind]; rfl
  · cases q with
    | prep1 i =>
      change (runH H (liftP ((gameI S e s Y ns ks (.inr (.prep1 i))).run st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_gameStepI S e _ s Y ns ks (.inr (.prep1 i)) st []
    | prep2 i Ks =>
      change (runH H (liftP ((gameI S e s Y ns ks (.inr (.prep2 i Ks))).run st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_gameStepI S e _ s Y ns ks (.inr (.prep2 i Ks)) st []
    | prep3 i LJ =>
      change (runH H (liftP ((gameI S e s Y ns ks (.inr (.prep3 i LJ))).run st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_gameStepI S e _ s Y ns ks (.inr (.prep3 i LJ)) st []
    | sign1 i m B =>
      change (runH H (liftP ((gameI S e s Y ns ks (.inr (.sign1 i m B))).run st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_gameStepI S e _ s Y ns ks (.inr (.sign1 i m B)) st []
    | sign2 i j ρs =>
      change (runH H (liftP ((gameI S e s Y ns ks (.inr (.sign2 i j ρs))).run st)) L).1 = _
      rw [runH_liftP H _ L []]
      exact runH_gameStepI S e _ s Y ns ks (.inr (.sign2 i j ρs)) st []

/-- The signing phase, run eagerly, is a run of `jP`. -/
theorem outH_ppImpl {α : Type} (H : QD n π F G M → F) (s : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (X : OracleComp (QSp n π F G M) α) (st : ISt n F G M) :
    outH H ((simulateQ (ppImpl S e s Y ns ks) X).run st) =
      ((simulateQ (jP S e H s Y ns ks) X).run st : Id _) :=
  runH_sim_fst H _ _ (runH_ppImpl_step S e H s Y ns ks) X st []

/-- The honest proof challenges against `H`. -/
def chH (H : QD n π F G M → F) {d' : ℕ} (a : Fin n → Fin (d' + 1) → F) (k : Fin n → F) :
    Fin n → F :=
  fun i => H (.inl (hpt S a k i))

/-- **A PedPoP game run against `H`.** -/
noncomputable def ppEval (B : PPForger n d π F G M) (H : QD n π F G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) : Bool :=
  let hbs := hbOf S e a k (chH S H a k)
  let r := outH H (B.kg1 ω hbs)
  if (corrL e).all (fun l => decide (kgOk S.g r.2 l (H (.inl (kgPt r.2 l))))) then
    let r2 := outH H (B.kg2 r.1 (hShares S e a))
    if FeldOk S e r.2 r2.2 then
      let Y := keyPP e hbs r.2
      let z := ((simulateQ (jP S e H (shareOf S e a r2.2) Y ns ks) (B.main r2.1)).run ISt.init :
        Id _)
      decide (WinPP S z.2 Y z.1.1 z.1.2.1 z.1.2.2 (H (.inr (pTwo z.1.2.1 Y z.1.1))))
    else false
  else false

/-- **The game run, evaluated eagerly**, is `ppEval`. -/
theorem outH_ppOA (B : PPForger n d π F G M) (H : QD n π F G M → F) (ω : B.Tape)
    (a : Fin n → Fin (d + 1) → F) (k : Fin n → F) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) :
    outH H (ppOA S e B ω a k ns ks) = ppEval S e B H ω a k ns ks := by
  unfold ppOA hChal
  rw [outH_bind, outH_mapM]
  have hb : hbOf S e a k (fun i => ((List.finRange n).map fun i => outH H
      (if i ∈ corrSet e then pure 0 else kq (π := π) (M := M) (hpt S a k i))).getD i 0) =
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

end eval

/-! ## The signing phase of the wrapper -/

section weval

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] {S : Setup n F G Ctx} {e : Fin c ↪ Fin n}
  {e' : Fin (c + m) ↪ Fin n}

omit [DecidableEq M] in
/-- A forwarded hash query of the wrapper. -/
theorem wstep_inl (H : QD n π F G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F × F × F) (ks ksT : Fin n → Fin K → F × F)
    (x : QD n π F G M) (s₂ s₃ : ISt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT ksT) ((wImpl S e e' sh Y ns ks (.inl x)).run s₂)).run s₃ :
      Id _) = ((H x, s₂), s₃) := by
  simp [wImpl]
  rfl

omit [DecidableEq M] in
/-- A request to an anchor: answered by the wrapper's own honest step. -/
theorem wstep_anc (H : QD n π F G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F × F × F) (ks ksT : Fin n → Fin K → F × F)
    (q : SQ n π F G M) (hi : anc e e' (partS q)) (s₂ s₃ : ISt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT ksT) ((wImpl S e e' sh Y ns ks (.inr q)).run s₂)).run s₃ :
      Id _) = ((jP S e H sh Y ns ks (.inr q)).run s₂, s₃) := by
  classical
  change ((simulateQ (jP S e' H sT Y' nsT ksT) (if anc e e' (partS q) then
      simulateQ (fwdL (spec₂ := SGS n π F G M)) ((ppImpl S e sh Y ns ks (.inr q)).run s₂) else
      _)).run s₃ : Id _) = _
  rw [ite_eq_left hi, sim_fwd_pure H _ (fun x s => rfl) _ s₃ [], runH_ppImpl_step]

omit [DecidableEq M] in
/-- A request to a non-anchor: forwarded to the game. -/
theorem wstep_nanc (H : QD n π F G M → F) (sh sT : Fin n → F) (Y Y' : G)
    (ns nsT : Fin n → Fin K → F × F × F × F) (ks ksT : Fin n → Fin K → F × F)
    (q : SQ n π F G M) (hi : ¬ anc e e' (partS q)) (s₂ s₃ : ISt n F G M) :
    ((simulateQ (jP S e' H sT Y' nsT ksT) ((wImpl S e e' sh Y ns ks (.inr q)).run s₂)).run s₃ :
      Id _) = ((((jP S e' H sT Y' nsT ksT (.inr q)).run s₃ : Id _).1, s₂),
        ((jP S e' H sT Y' nsT ksT (.inr q)).run s₃ : Id _).2) := by
  change ((simulateQ (jP S e' H sT Y' nsT ksT) (if anc e e' (partS q) then _ else
      (fun v => (v, s₂)) <$>
        (liftM (OracleSpec.query (spec := QSp n π F G M) (.inr q)) : OracleComp _ q.Range))).run
      s₃ : Id _) = _
  rw [ite_eq_right hi]
  simp
  rfl

variable (e e')

/-- **The coupling relation of the signing phase** between the `c`-game's state `sC`, the
wrapper's state `σ` and the `(c + m)`-game's state `sT`: anchors agree with the wrapper, the
other participants with the `(c + m)`-game, and every `(c + m)`-game record is a `c`-game
record. -/
def WRel (sC σ sT : ISt n F G M) : Prop :=
  (∀ i, anc e e' i → AgI i sC σ) ∧ (∀ i, ¬ anc e e' i → AgI i sC sT) ∧
    ∀ r ∈ sT.recs, r ∈ sC.recs

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The relation holds initially. -/
theorem wrel_init : WRel e e' (ISt.init : ISt n F G M) ISt.init ISt.init :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl⟩, fun _ h => h⟩

variable (S)

omit [DecidableEq M] in
/-- **A request to an anchor**: the `c`-game's step and the wrapper's own step answer alike and
keep the coupling relation (the `(c + m)`-game's state is untouched). -/
theorem rel_anc (Hp : IDom n π F G M → F) (Y : G) (ns ns' : Fin n → Fin K → F × F × F × F)
    (ks ks' : Fin n → Fin K → F × F) (sc sA : Fin n → F) (q : IQ n π F G M) (i : Fin n)
    (hq : partI q = some i) (ha : anc e e' i) (hns : ns i = ns' i) (hks : ks i = ks' i)
    (hsh : sc i = sA i) (sC σ sT : ISt n F G M) (hR : WRel e e' sC σ sT) :
    ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC : Id _).1 =
        ((implPI S e (K := K) (honR S ns' ks') Hp (respRI S ns' sA) Y (.inr q)).run σ : Id _).1 ∧
      WRel e e' ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC :
          Id _).2
        ((implPI S e (K := K) (honR S ns' ks') Hp (respRI S ns' sA) Y (.inr q)).run σ : Id _).2
        sT := by
  obtain ⟨hAa, hAn, hrc⟩ := hR
  rcases h₁ : ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC :
    Id _) with ⟨o₁, t₁⟩
  rcases h₂ : ((implPI S e (K := K) (honR S ns' ks') Hp (respRI S ns' sA) Y (.inr q)).run σ :
    Id _) with ⟨o₂, t₂⟩
  obtain ⟨hp, hab, hk⟩ := honR_congrI S hns hks
  obtain ⟨hoo, hAg, rs, hF₁, hF₂⟩ := stepI_local S e e _ _ Hp _ _ Y q i hq Iff.rfl hp hab hk
    (respRI_congrI S hns hsh) sC σ (hAa i ha) o₁ o₂ t₁ t₂ h₁ h₂
  refine ⟨hoo, fun a ha' => ?_, fun l hl => ?_, fun r hr => ?_⟩
  · by_cases hai : a = i
    · subst hai; exact hAg
    · exact agI_trans (agI_symm (frI_agI hF₁ hai)) (agI_trans (hAa a ha') (frI_agI hF₂ hai))
  · have hli : l ≠ i := fun h => hl (h ▸ ha)
    exact agI_trans (agI_symm (frI_agI hF₁ hli)) (hAn l hl)
  · rw [hF₁.2.2.2.1]; exact List.mem_append_left _ (hrc r hr)

omit [DecidableEq M] in
/-- **A request to a non-anchor**: the `c`-game's step and the `(c + m)`-game's step answer
alike and keep the coupling relation (the wrapper's state is untouched). -/
theorem rel_nanc (he' : ∀ j, e' (Fin.castAdd m j) = e j) (Hp : IDom n π F G M → F) (Y : G)
    (ns nsT : Fin n → Fin K → F × F × F × F) (ks ksT : Fin n → Fin K → F × F) (sc sT : Fin n → F)
    (q : IQ n π F G M) (i : Fin n) (hq : partI q = some i) (ha : ¬ anc e e' i)
    (hns : ns i = nsT i) (hks : ks i = ksT i) (hsh : sc i = sT i) (sC σ s₃ : ISt n F G M)
    (hR : WRel e e' sC σ s₃) :
    ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC : Id _).1 =
        ((implPI S e' (K := K) (honR S nsT ksT) Hp (respRI S nsT sT) Y (.inr q)).run s₃ :
          Id _).1 ∧
      WRel e e' ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC :
          Id _).2 σ
        ((implPI S e' (K := K) (honR S nsT ksT) Hp (respRI S nsT sT) Y (.inr q)).run s₃ :
          Id _).2 := by
  obtain ⟨hAa, hAn, hrc⟩ := hR
  rcases h₁ : ((implPI S e (K := K) (honR S ns ks) Hp (respRI S ns sc) Y (.inr q)).run sC :
    Id _) with ⟨o₁, t₁⟩
  rcases h₂ : ((implPI S e' (K := K) (honR S nsT ksT) Hp (respRI S nsT sT) Y (.inr q)).run s₃ :
    Id _) with ⟨o₂, t₂⟩
  obtain ⟨hp, hab, hk⟩ := honR_congrI S hns hks
  obtain ⟨hoo, hAg, rs, hF₁, hF₂⟩ := stepI_local S e e' _ _ Hp _ _ Y q i hq
    (corr_iff e e' he' ha) hp hab hk (respRI_congrI S hns hsh) sC s₃ (hAn i ha) o₁ o₂ t₁ t₂ h₁ h₂
  refine ⟨hoo, fun a ha' => ?_, fun l hl => ?_, fun r hr => ?_⟩
  · have hai : a ≠ i := fun h => ha (h ▸ ha')
    exact agI_trans (agI_symm (frI_agI hF₁ hai)) (hAa a ha')
  · by_cases hli : l = i
    · subst hli; exact hAg
    · exact agI_trans (agI_symm (frI_agI hF₁ hli)) (agI_trans (hAn l hl) (frI_agI hF₂ hli))
  · rw [hF₂.2.2.2.1] at hr
    rw [hF₁.2.2.2.1]
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (hrc r hr)
    · exact List.mem_append_right _ hr

variable {S e e'}

omit [DecidableEq M] in
/-- **The signing phase of the `c`-game is the wrapper's run in the `(c + m)`-game**: equal
outputs, and the coupling relation at the end. -/
theorem main_rel (he' : ∀ j, e' (Fin.castAdd m j) = e j) (H : QD n π F G M → F)
    (sc sA sT : Fin n → F) (Y : G) (ns ns' nsT : Fin n → Fin K → F × F × F × F)
    (ks ks' ksT : Fin n → Fin K → F × F)
    (hns : ∀ i, anc e e' i → ns i = ns' i) (hnsT : ∀ i, ¬ anc e e' i → ns i = nsT i)
    (hks : ∀ i, anc e e' i → ks i = ks' i) (hksT : ∀ i, ¬ anc e e' i → ks i = ksT i)
    (hsA : ∀ i, anc e e' i → sc i = sA i) (hsT : ∀ i, ¬ anc e e' i → sc i = sT i)
    {α : Type} (X : OracleComp (QSp n π F G M) α) :
    ∀ s₁ s₂ s₃, WRel e e' s₁ s₂ s₃ →
      ((simulateQ (jP S e H sc Y ns ks) X).run s₁ : Id _).1 =
          ((simulateQ (jP S e' H sT Y nsT ksT)
            ((simulateQ (wImpl S e e' sA Y ns' ks') X).run s₂)).run s₃ : Id _).1.1 ∧
        WRel e e' ((simulateQ (jP S e H sc Y ns ks) X).run s₁ : Id _).2
          ((simulateQ (jP S e' H sT Y nsT ksT)
            ((simulateQ (wImpl S e e' sA Y ns' ks') X).run s₂)).run s₃ : Id _).1.2
          ((simulateQ (jP S e' H sT Y nsT ksT)
            ((simulateQ (wImpl S e e' sA Y ns' ks') X).run s₂)).run s₃ : Id _).2 := by
  classical
  refine sim_wrap _ _ _ (WRel e e') (fun t s₁ s₂ s₃ hR => ?_) X
  rcases t with x | q
  · rw [wstep_inl]
    exact ⟨rfl, hR⟩
  · by_cases hi : anc e e' (partS q)
    · rw [wstep_anc H _ _ _ _ _ _ _ _ q hi]
      cases q with
      | prep1 i =>
        exact rel_anc S e e' (fun p => H (.inr p)) Y ns ns' ks ks' sc sA (.prep1 i) i rfl hi
          (hns i hi) (hks i hi) (hsA i hi) s₁ s₂ s₃ hR
      | prep2 i Ks =>
        exact rel_anc S e e' (fun p => H (.inr p)) Y ns ns' ks ks' sc sA (.prep2 i Ks) i rfl hi
          (hns i hi) (hks i hi) (hsA i hi) s₁ s₂ s₃ hR
      | prep3 i LJ =>
        exact rel_anc S e e' (fun p => H (.inr p)) Y ns ns' ks ks' sc sA (.prep3 i LJ) i rfl hi
          (hns i hi) (hks i hi) (hsA i hi) s₁ s₂ s₃ hR
      | sign1 i mm B =>
        exact rel_anc S e e' (fun p => H (.inr p)) Y ns ns' ks ks' sc sA (.sign1 i mm B) i rfl hi
          (hns i hi) (hks i hi) (hsA i hi) s₁ s₂ s₃ hR
      | sign2 i j ρs =>
        exact rel_anc S e e' (fun p => H (.inr p)) Y ns ns' ks ks' sc sA (.sign2 i j ρs) i rfl hi
          (hns i hi) (hks i hi) (hsA i hi) s₁ s₂ s₃ hR
    · rw [wstep_nanc H _ _ _ _ _ _ _ _ q hi]
      cases q with
      | prep1 i =>
        exact rel_nanc S e e' he' (fun p => H (.inr p)) Y ns nsT ks ksT sc sT (.prep1 i) i rfl hi
          (hnsT i hi) (hksT i hi) (hsT i hi) s₁ s₂ s₃ hR
      | prep2 i Ks =>
        exact rel_nanc S e e' he' (fun p => H (.inr p)) Y ns nsT ks ksT sc sT (.prep2 i Ks) i rfl hi
          (hnsT i hi) (hksT i hi) (hsT i hi) s₁ s₂ s₃ hR
      | prep3 i LJ =>
        exact rel_nanc S e e' he' (fun p => H (.inr p)) Y ns nsT ks ksT sc sT (.prep3 i LJ) i rfl hi
          (hnsT i hi) (hksT i hi) (hsT i hi) s₁ s₂ s₃ hR
      | sign1 i mm B =>
        exact rel_nanc S e e' he' (fun p => H (.inr p)) Y ns nsT ks ksT sc sT (.sign1 i mm B) i rfl
          hi (hnsT i hi) (hksT i hi) (hsT i hi) s₁ s₂ s₃ hR
      | sign2 i j ρs =>
        exact rel_nanc S e e' he' (fun p => H (.inr p)) Y ns nsT ks ksT sc sT (.sign2 i j ρs) i rfl
          hi (hnsT i hi) (hksT i hi) (hsT i hi) s₁ s₂ s₃ hR

end weval

/-! ## KeyGen of the wrapper and the pointwise coupling -/

section core

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)
  (e' : Fin (c + m) ↪ Fin n)

/-- The wrapper's KeyGen round 1, evaluated eagerly. -/
theorem outH_kg1W [SampleableType F] (A : PPForger n (c + m) π F G M) (H : QD n π F G M → F)
    (τ : WTape A K) (hb : Fin n → Round1Msg (c + m + 1) F G) :
    outH H ((wrapIPP (K := K) S e e' A).kg1 τ hb) =
      (⟨(outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).1, τ.a, τ.ns,
        τ.ks, repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb,
        (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).2, 0⟩,
        repl e e' (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb)
          (outH H (A.kg1 τ.ω (repl e e' (hMsg S τ.a τ.k (chH S H τ.a τ.k)) hb))).2) := by
  simp only [wrapIPP]
  rw [outH_bind, ancChal, outH_mapM]
  have hr : repl e e' (hMsg S τ.a τ.k fun i => ((List.finRange n).map fun i => outH H
      (if anc e e' i then kq (π := π) (M := M) (hpt S τ.a τ.k i) else pure 0)).getD i 0) hb =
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

/-- The wrapper's KeyGen round 2, evaluated eagerly. -/
theorem outH_kg2W [SampleableType F] (A : PPForger n (c + m) π F G M) (H : QD n π F G M → F)
    (σ : WSt A K) (hs : Fin n → Fin n → F) :
    outH H ((wrapIPP (K := K) S e e' A).kg2 σ hs) =
      ({ σ with
          st := (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).1
          sh := shA S e e' σ.a hs (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 },
        fun l i => if anc e e' l then evalCoeffs (σ.a l) (S.pt i) else
          (outH H (A.kg2 σ.st (hsA S e e' σ.a hs))).2 l i) := by
  simp only [wrapIPP]
  rw [outH_bind, outH_pure]

variable {S e e'}

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The honest broadcasts the forger sees are those of the `c`-game. -/
theorem hb_eq (he' : ∀ j, e' (Fin.castAdd m j) = e j) {a a' aT : Fin n → Fin (c + m + 1) → F}
    {k k' kT : Fin n → F} (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
    (hk : ∀ i, k i = if anc e e' i then k' i else kT i) (H : QD n π F G M → F) :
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

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The output of a mapped simulation. -/
theorem sim_map_fst {ι σ α β : Type} {spec : OracleSpec ι} (I : QueryImpl spec (StateT σ Id))
    (X : OracleComp spec (α × β)) (s : σ) :
    ((simulateQ I (Prod.fst <$> X)).run s : Id _) =
      (((simulateQ I X).run s : Id _).1.1, ((simulateQ I X).run s : Id _).2) := by
  simp [simulateQ_map, StateT.run_map]
  rfl

/-- **The pointwise coupling**: against any fixed function `H`, with the `c`-game's honest
randomness mixed from the `(c + m)`-game's (non-anchors) and the wrapper's (anchors), a win of
`A` in the `c`-game is a win of the wrapper in the `(c + m)`-game. -/
theorem wrap_wins [SampleableType F] (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (A : PPForger n (c + m) π F G M) (H : QD n π F G M → F) (ω : A.Tape)
    {a a' aT : Fin n → Fin (c + m + 1) → F} {k k' kT : Fin n → F}
    {ns ns' nsT : Fin n → Fin K → F × F × F × F} {ks ks' ksT : Fin n → Fin K → F × F}
    (ha : ∀ i, a i = if anc e e' i then a' i else aT i)
    (hk : ∀ i, k i = if anc e e' i then k' i else kT i)
    (hns : ∀ i, ns i = if anc e e' i then ns' i else nsT i)
    (hks : ∀ i, ks i = if anc e e' i then ks' i else ksT i)
    (hwin : ppEval S e A H ω a k ns ks = true) :
    ppEval S e' (wrapIPP (K := K) S e e' A) H ⟨ω, a', k', ns', ks'⟩ aT kT nsT ksT = true := by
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
  simp only [wrapIPP]
  simp only [decide_eq_true_eq] at hwin ⊢
  simp only [sim_map_fst]
  obtain ⟨hout, hrel⟩ := main_rel he' H (shareOf S e a r2.2) (shA S e e' a' (hShares S e' aT) r2.2)
    (shareOf S e' aT fun l i => if anc e e' l then evalCoeffs (a' l) (S.pt i) else r2.2 l i)
    (keyPP e hbs r.2) ns ns' nsT ks ks' ksT (fun i hi => by rw [hns i, ite_eq_left hi])
    (fun i hi => by rw [hns i, ite_eq_right hi]) (fun i hi => by rw [hks i, ite_eq_left hi])
    (fun i hi => by rw [hks i, ite_eq_right hi]) (fun i hi => (shareA_eq he' ha r2.2 i hi).symm)
    (fun i _ => (shareT_eq he' ha r2.2 i).symm) (A.main r2.1) ISt.init ISt.init ISt.init
    (wrel_init e e')
  rw [← hout]
  exact decide_eq_true ⟨fun q hq => hwin.1 q (hrel.2.2 q hq), hwin.2⟩

end core

/-! ## Query bounds of the wrapper -/

section bound

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] {α : Type}

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Forwarded joint-oracle queries are hash queries of the signing phase. -/
theorem fwd_boundL (X : OracleComp (QH n π F G M) α) :
    ∀ k, X.IsQueryBoundP (fun _ => True) k →
      (simulateQ (fwdL (spec₂ := SGS n π F G M)) X).IsQueryBoundP
        (fun x : (QSp n π F G M).Domain => x.isLeft = true) k := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind p k ih =>
    intro b hb
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [simulateQ_bind, simulateQ_spec_query, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hb ⊢
    exact ⟨hb.1, fun v => ih v _ (hb.2 v)⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Forwarded joint-oracle queries are no requests. -/
theorem fwd_boundS (X : OracleComp (QH n π F G M) α) :
    (simulateQ (fwdL (spec₂ := SGS n π F G M)) X).IsQueryBoundP
        (fun x : (QSp n π F G M).Domain => isSignS x = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind p k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, fwdL]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isSignS]), fun v => ?_⟩
    rw [ite_eq_right (by simp [isSignS])]
    exact ih v

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Lifting a signing-hash computation to the joint oracle keeps its query count. -/
theorem liftP_boundT (X : OracleComp (IH n π F G M) α) :
    ∀ k, X.IsQueryBoundP (fun _ => True) k →
      (liftP (F := F) X).IsQueryBoundP (fun _ => True) k := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind p k ih =>
    intro b hb
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq]
    rw [isQueryBoundP_query_bind_iff]
    simp only [ite_true, not_true_eq_false, false_or] at hb ⊢
    exact ⟨hb.1, fun v => ih v _ (hb.2 v)⟩

omit [DecidableEq M] in
/-- An honest request of the game makes at most `2n` hash queries. -/
theorem ppImpl_req_bound {c₀ : ℕ} (S : Setup n F G Ctx) (e : Fin c₀ ↪ Fin n) (sh : Fin n → F)
    (Y : G) (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (q : SQ n π F G M) (st : ISt n F G M) :
    ((ppImpl S e sh Y ns ks (.inr q)).run st).IsQueryBoundP (fun _ => True) (2 * n) := by
  classical
  cases q with
  | prep1 i =>
    have h := gameStepI_bound (π := π) S e sh Y ns ks (.inr (.prep1 i)) st
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    exact liftP_boundT _ _ h
  | prep2 i Ks =>
    have h := gameStepI_bound (π := π) S e sh Y ns ks (.inr (.prep2 i Ks)) st
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    exact liftP_boundT _ _ h
  | prep3 i LJ =>
    have h := gameStepI_bound (π := π) S e sh Y ns ks (.inr (.prep3 i LJ)) st
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    exact liftP_boundT _ _ h
  | sign1 i mm B =>
    have h := gameStepI_bound (π := π) S e sh Y ns ks (.inr (.sign1 i mm B)) st
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    exact liftP_boundT _ _ h
  | sign2 i j ρs =>
    have h := gameStepI_bound (π := π) S e sh Y ns ks (.inr (.sign2 i j ρs)) st
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at h
    exact liftP_boundT _ _ h

variable {S : Setup n F G Ctx} {e : Fin c ↪ Fin n} {e' : Fin (c + m) ↪ Fin n}

omit [DecidableEq M] in
/-- A step of the wrapper's signing phase: one hash query for a hash query, at most `2n` for a
request. -/
theorem wImpl_stepH (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (t : (QSp n π F G M).Domain) (s : ISt n F G M) :
    ((wImpl S e e' sh Y ns ks t).run s).IsQueryBoundP (fun x => x.isLeft = true)
      ((if t.isLeft = true then 1 else 0) + (if isSignS t = true then 2 * n else 0)) := by
  classical
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp
  · change IsQueryBoundP (if anc e e' (partS q) then _ else _) _ _
    by_cases hi : anc e e' (partS q)
    · rw [ite_eq_left hi]
      exact (fwd_boundL _ _ (ppImpl_req_bound S e sh Y ns ks q s)).mono (by simp [isSignS])
    · rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      simp

omit [DecidableEq M] in
/-- A step of the wrapper's signing phase: at most one request, and only for a request. -/
theorem wImpl_stepS (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F × F × F)
    (ks : Fin n → Fin K → F × F) (t : (QSp n π F G M).Domain) (s : ISt n F G M) :
    ((wImpl S e e' sh Y ns ks t).run s).IsQueryBoundP (fun x => isSignS x = true)
      (if isSignS t = true then 1 else 0) := by
  rcases t with x | q
  · change IsQueryBoundP ((fun v => (v, s)) <$> _) _ _
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    simp [isSignS]
  · change IsQueryBoundP (if anc e e' (partS q) then _ else _) _ _
    by_cases hi : anc e e' (partS q)
    · rw [ite_eq_left hi]
      exact (fwd_boundS _).mono (Nat.zero_le _)
    · rw [ite_eq_right hi, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      simp [isSignS]

omit [DecidableEq M] in
/-- **The wrapper's query bounds**: the anchors' KeyGen proofs add at most `n` hash queries to
round 1, and each request at most `2n` hash queries (the anchors' honest steps). -/
theorem wrap_bounded [SampleableType F] {A : PPForger n (c + m) π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) :
    PPBounded (wrapIPP (K := K) S e e' A) (n + q₁) q₂ (qM + 2 * n * qS) qS where
  kg1 τ hb := by
    classical
    simp only [wrapIPP]
    refine isQueryBoundP_bind ((mapM_bound _ _ (fun _ => 1) (fun i => ?_) _).mono (by simp))
      fun cs _ => (isQueryBoundP_bind (hA.kg1 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
        (by simp)
    split
    · simp [kq]
    · trivial
  kg2 σ hs := by
    simp only [wrapIPP]
    exact (isQueryBoundP_bind (hA.kg2 _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
  mainH σ := by
    simp only [wrapIPP]
    rw [isQueryBoundP_map_iff]
    simpa using simulateQ_bound_two _ 1 (2 * n) (wImpl_stepH _ _ _ _) (A.main σ.st) qM qS
      ISt.init (hA.mainH _) (hA.mainS _)
  mainS σ := by
    simp only [wrapIPP]
    rw [isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainS _) (wImpl_stepS _ _ _ _) _

end bound

/-! ## The probability hop -/

section prob

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F] [Fintype F]
  [Fintype G] [Fintype M] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

/-- The `c`-game, with the anchors' randomness split off and the oracle drawn eagerly. -/
theorem ppGame_split (A : PPForger n (c + m) π F G M) :
    ppGame (K := K) S e A =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let nsT ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ksT ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (QD n π F G M → F) : ProbComp _)
      pure (outH H (ppOA S e A ω (mixF (fun i => ¬ anc e e' i) a' aT)
        (mixF (fun i => ¬ anc e e' i) k' kT) (mixF (fun i => ¬ anc e e' i) ns' nsT)
        (mixF (fun i => ¬ anc e e' i) ks' ksT)))) := by
  unfold ppGame
  refine EvalDistEq.bind_right _ fun ω => ?_
  have e1 : ∀ a k ns ks,
      (simulateQ (QH n π F G M).randomOracle (ppOA (K := K) S e A ω a k ns ks)).run' ∅ =ᵈ
        (($ᵗ (QD n π F G M → F) : ProbComp _) >>= fun H =>
          pure (outH H (ppOA S e A ω a k ns ks))) := fun a k ns ks => by
    refine (lazy_eq_eager _).trans ?_
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.refl _
  refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun k =>
    EvalDistEq.bind_right _ fun ns => EvalDistEq.bind_right _ fun ks => e1 a k ns ks).trans ?_
  refine (unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun kT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  refine (EvalDistEq.bind_right _ fun a' => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun kT =>
    EvalDistEq.bind_right _ fun ns' => EvalDistEq.bind_right _ fun nsT =>
    unif_mix_evalDistEq (fun i => ¬ anc e e' i) _).trans ?_
  -- now: a', aT, k', kT, ns', nsT, ks', ksT
  refine EvalDistEq.bind_right _ fun a' => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun k' => ?_
  -- aT, kT, ns', nsT, ks', ksT
  refine (EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun ns' => ?_
  -- aT, kT, nsT, ks', ksT
  refine (EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_right _ fun kT =>
    EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun aT => EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ _

/-- The `(c + m)`-game against the wrapper, with the oracle drawn eagerly. -/
theorem ppGame_wrap_eq (A : PPForger n (c + m) π F G M) :
    ppGame (K := K) S e' (wrapIPP (K := K) S e e' A) =ᵈ (do
      let ω ← A.gen
      let a' ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let k' ← ($ᵗ (Fin n → F) : ProbComp _)
      let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let aT ← ($ᵗ (Fin n → Fin (c + m + 1) → F) : ProbComp _)
      let kT ← ($ᵗ (Fin n → F) : ProbComp _)
      let nsT ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ksT ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (QD n π F G M → F) : ProbComp _)
      pure (outH H (ppOA S e' (wrapIPP (K := K) S e e' A) ⟨ω, a', k', ns', ks'⟩ aT kT nsT
        ksT))) := by
  unfold ppGame
  simp only [wrapIPP, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun ω => EvalDistEq.bind_right _ fun a' =>
    EvalDistEq.bind_right _ fun k' => EvalDistEq.bind_right _ fun ns' =>
    EvalDistEq.bind_right _ fun ks' => EvalDistEq.bind_right _ fun aT =>
    EvalDistEq.bind_right _ fun kT => EvalDistEq.bind_right _ fun nsT =>
    EvalDistEq.bind_right _ fun ksT => ?_
  refine (lazy_eq_eager _).trans ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.refl _

omit [Fintype F] [Fintype G] [Fintype M] in
/-- **The wrapper wins at least as often**: the success probability of `A` with the `c`
corruptions `e` (threshold `c + m + 1`) is at most that of `wrapIPP S e e' A` with the `c + m`
corruptions `e'`. -/
theorem ppGame_le_wrap [Finite M] [Finite G] [Finite F] (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (A : PPForger n (c + m) π F G M) :
    Pr{let b ← ppGame (K := K) S e A}[b = true] ≤
      Pr{let b ← ppGame (K := K) S e' (wrapIPP (K := K) S e e' A)}[b = true] := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [(ppGame_split S e e' A).prEvent_eq, (ppGame_wrap_eq S e e' A).prEvent_eq]
  refine prEvent_bind_mono _ _ _ fun ω _ => ?_
  refine prEvent_bind_mono _ _ _ fun a' _ => ?_
  refine prEvent_bind_mono _ _ _ fun k' _ => ?_
  refine prEvent_bind_mono _ _ _ fun ns' _ => ?_
  refine prEvent_bind_mono _ _ _ fun ks' _ => ?_
  refine prEvent_bind_mono _ _ _ fun aT _ => ?_
  refine prEvent_bind_mono _ _ _ fun kT _ => ?_
  refine prEvent_bind_mono _ _ _ fun nsT _ => ?_
  refine prEvent_bind_mono _ _ _ fun ksT _ => ?_
  refine prEvent_bind_mono _ _ _ fun H _ => ?_
  rw [outH_ppOA]
  erw [outH_ppOA]
  have hmix : ∀ {X : Type} (u v : Fin n → X) (i : Fin n),
      mixF (fun i => ¬ anc e e' i) u v i = if anc e e' i then u i else v i := by
    intro X u v i; by_cases h : anc e e' i <;> simp [mixF, h]
  by_cases hb : ppEval S e A H ω (mixF (fun i => ¬ anc e e' i) a' aT)
      (mixF (fun i => ¬ anc e e' i) k' kT) (mixF (fun i => ¬ anc e e' i) ns' nsT)
      (mixF (fun i => ¬ anc e e' i) ks' ksT) = true
  · rw [wrap_wins he' A H ω (hmix a' aT) (hmix k' kT) (hmix ns' nsT) (hmix ks' ksT) hb]
    rw [hb]
  · simp only [Bool.not_eq_true] at hb
    rw [hb]
    simp

end prob

/-! ## The theorem -/

/-- **FROST-Interactive with PedPoP key generation is unforgeable under OMDL for any number
`c ≤ t − 1` of corruptions** (ROM, strong win condition, threshold `t = c + m + 1`). The forger
`A` corrupts `e`; the reduction is the PedPoP reduction `toB` (then `redI`) run on the wrapper
`wrapIPP S e e' A`, which corrupts `e' ⊇ e` and plays the `m` extra participants honestly. Its
bounds are those of `A` with `n` more round-1 hash queries and `2n` more hash queries per
request. -/
theorem frostInterPedPoP_omdl_fewer [DecidableEq F] [DecidableEq G] [DecidableEq M]
    [SampleableType F] [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx)
    (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)
    (h : Fin n) (hh : h ∉ corrSet e') (hinj : Function.Injective (· • S.g : F → G))
    (A : PPForger n (c + m) π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS) (N : ℕ) :
    let Q := (n + q₁) + (c + m) + q₂ + (qM + 2 * n * qS)
    let q := (n + q₁) * (1 + (c + m) * N) + q₂ + (qM + 2 * n * qS) + 2 * n * (qS + 1) + 1
    let ε := Pr{let b ← ppGame (K := K) S e A}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹))
    ε * (ε / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e'
        (toB S e' h (wrapIPP (K := K) S e e' A) Q N)))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  intro Q q ε
  have hW := frostInterPedPoP_omdl (K := K) S e' h hh hinj (wrapIPP (K := K) S e e' A)
    (wrap_bounded hA) N
  have hle : ε ≤ Pr{let b ← ppGame (K := K) S e' (wrapIPP (K := K) S e e' A)}[b = true] -
      ((c + m : ℕ) : ℝ≥0∞) * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) :=
    tsub_le_tsub_right (ppGame_le_wrap S e e' he' A) _
  refine le_trans ?_ hW
  exact tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _

end Frost.Fewer.InterPedPoP
