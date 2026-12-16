import Frost.Inter.Theorem
import Frost.Fewer.Wrap

/-!
  # FROST-Interactive with fewer corruptions

  `Frost.Inter.frostInter_omdl` covers threshold `d + 1` with exactly `d` corrupted participants.
  Here the threshold is `c + m + 1` and only the `c` participants `e` are corrupted
  (`realGameIF`: the game of `Frost.Inter.Game` with a dealer polynomial of degree `≤ c + m`).

  **The wrapper reduction** `wrapI S e e' A`: for corrupted participants `e'` of size `c + m`
  extending `e` (the `m` extra ones are the *anchors*), it plays the `(c + m)`-game, hands `A`
  only the shares of `e`, answers `A`'s requests to anchors with its own honest participants
  (fresh secrets on its tape, its hash queries forwarded), and forwards everything else; a
  forwarded completed `sign2` fixes its own offsets, and `setOff` is forwarded only while they
  are not fixed.

  **Coupling.** Splitting the `c`-game's honest secrets into the `(c + m)`-game's (non-anchors)
  and the wrapper's (anchors) (`unif_mix_evalDistEq`), both games are run against the same
  random-oracle function; by locality of the honest steps (`stepI_local`) the runs answer alike,
  the forgery and the key offsets are equal, and the `(c + m)`-game's honest records are among
  the `c`-game's. Under the strong win condition `WinI` a win of `A` is a win of the wrapper
  (`win_wrapI`, `realGameIF_le_wrap`). The wrapper makes at most `q_H + 2n q_O` hash queries
  and `q_O` requests.

  Checked claims: `realGameIF_le_wrap`, `frostInter_omdl_fewer`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.Inter

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fewer

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

section defs

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)

/-- **The unforgeability game of FROST-Interactive with fewer corruptions**: threshold `T + 1`
(dealer polynomial of degree `≤ T`), corrupted participants `e` (any number `c`), `K` tuples per
participant. -/
noncomputable def realGameIF [SampleableType F] [Fintype G] [Fintype M] (T : ℕ)
    (e : Fin c ↪ Fin n) (A : IForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
  let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (IH n π F G M).randomOracle
    (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks)).run' ∅
  pure (decide (WinI S r r.c))

/-- With `d` corruptions and threshold `d + 1` this is `realGameI`. -/
theorem realGameIF_self [SampleableType F] [Fintype G] [Fintype M] {d : ℕ} (e : Fin d ↪ Fin n)
    (A : IForger n π F G M) : realGameIF (K := K) S d e A = realGameI (K := K) S e A := rfl

/-- The anchors: corrupted in `e'`, honest in `e`. -/
def ancI (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (i : Fin n) : Prop :=
  i ∈ corrSet e' ∧ i ∉ corrSet e

/-- Being an anchor is decidable. -/
instance (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (i : Fin n) : Decidable (ancI e e' i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The participant a request goes to (`none` for `setOff`). -/
def partI : IQ n π F G M → Option (Fin n)
  | .prep1 i => some i
  | .prep2 i _ => some i
  | .prep3 i _ => some i
  | .sign1 i _ _ => some i
  | .sign2 i _ _ => some i
  | .setOff _ _ => none

/-- A request to an anchor. -/
def ancQ (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (q : IQ n π F G M) : Bool :=
  match partI q with
  | some i => decide (ancI e e' i)
  | none => false

/-- Whether an answer fixes the offsets: a completed `sign2`. -/
def fxQ : (q : IQ n π F G M) → q.Range → Bool
  | .sign2 _ _ _, o => Option.isSome (α := F) o
  | .prep1 _, _ => false
  | .prep2 _ _, _ => false
  | .prep3 _ _, _ => false
  | .sign1 _ _ _, _ => false
  | .setOff _ _, _ => false

/-- Forward a request to the game. -/
def fwdR (q : IQ n π F G M) : OracleComp (ISp n π F G M) q.Range :=
  liftM (OracleSpec.query (spec := ISp n π F G M) (.inr q))

/-- The wrapper's answer to a request other than `setOff`: an anchor's request is answered by
the wrapper's own honest participants (with secrets `ns'`, `ks'`, the shares `cs` it got and the
key `Y`), their hash queries forwarded; any other request is forwarded, and a completed `sign2`
fixes the wrapper's offsets. -/
noncomputable def wReqI (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (cs : Fin n → F) (Y : G)
    (ns' : Fin n → Fin K → F × F × F × F) (ks' : Fin n → Fin K → F × F) (q : IQ n π F G M)
    (σ : ISt n F G M) : OracleComp (ISp n π F G M) (q.Range × ISt n F G M) :=
  if ancQ e e' q = true then
    simulateQ (fwdL (spec₂ := IGS n π F G M)) ((honestI S e (π := π) (M := M) cs Y ns' ks' q).run σ)
  else do
    let o ← fwdR q
    pure (o, if fxQ q o = true then { σ with fix := true } else σ)

/-- **The wrapper's oracles.** Hash queries are forwarded; requests go through `wReqI`;
`setOff` is forwarded (and recorded) unless the wrapper's offsets are fixed. -/
noncomputable def wImplI (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (cs : Fin n → F) (Y : G)
    (ns' : Fin n → Fin K → F × F × F × F) (ks' : Fin n → Fin K → F × F) :
    QueryImpl (ISp n π F G M) (StateT (ISt n F G M) (OracleComp (ISp n π F G M)))
  | .inl x => fun σ => do
      let v ← fwdL (spec₂ := IGS n π F G M) x
      pure (v, σ)
  | .inr (.setOff Δ δ) => fun σ =>
      if σ.fix = true then pure ((), σ) else do
        let _ ← fwdR (.setOff Δ δ : IQ n π F G M)
        pure ((), setOffI σ Δ δ)
  | .inr (.prep1 i) => wReqI S e e' cs Y ns' ks' (.prep1 i)
  | .inr (.prep2 i Ks) => wReqI S e e' cs Y ns' ks' (.prep2 i Ks)
  | .inr (.prep3 i LJ) => wReqI S e e' cs Y ns' ks' (.prep3 i LJ)
  | .inr (.sign1 i m B) => wReqI S e e' cs Y ns' ks' (.sign1 i m B)
  | .inr (.sign2 i j ρs) => wReqI S e e' cs Y ns' ks' (.sign2 i j ρs)

/-- **The wrapper forger**: corrupts the `c + m` participants `e'`, plays the anchors honestly
with its own secrets, and runs `A` (which sees the shares of `e` only) on everything else. -/
noncomputable def wrapI [SampleableType F] (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)
    (A : IForger n π F G M) : IForger n π F G M where
  Tape := A.Tape × (Fin n → Fin K → F × F × F × F) × (Fin n → Fin K → F × F)
  gen := do
    let ω ← A.gen
    let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
    let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
    pure (ω, ns', ks')
  main τ cs Y Ys := Prod.fst <$>
    (simulateQ (wImplI S e e' cs Y τ.2.1 τ.2.2) (A.main τ.1 (corrupt e cs) Y Ys)).run ISt.init

end defs

/-! ## One honest step depends only on its participant's part of the state -/

section loc

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)

/-- Two states agree at participant `i`: its counters, usable tuples, batch, sessions, used
tuples, and the offsets. -/
def AgI (i : Fin n) (s s' : ISt n F G M) : Prop :=
  s.nxt i = s'.nxt i ∧ s.slots i = s'.slots i ∧ s.pend i = s'.pend i ∧ s.sess i = s'.sess i ∧
    (∀ j, (i, j) ∈ s.used ↔ (i, j) ∈ s'.used) ∧ s.off = s'.off

/-- A step of participant `i` from `s` to `s'`: the other participants' parts and the offsets are
untouched, the records are extended by `rs`, and the fix flag is raised by `b`. -/
def FrI (i : Fin n) (s s' : ISt n F G M) (rs : List (IRec n F G M)) (b : Bool) : Prop :=
  (∀ l, l ≠ i → s'.nxt l = s.nxt l ∧ s'.slots l = s.slots l ∧ s'.pend l = s.pend l ∧
    s'.sess l = s.sess l) ∧
  (∀ l j, l ≠ i → ((l, j) ∈ s'.used ↔ (l, j) ∈ s.used)) ∧
  s'.off = s.off ∧ s'.recs = s.recs ++ rs ∧ s'.fix = (s.fix || b)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
theorem findSlot_congrI (cp₁ cp₂ : Fin n → ℕ → PT G) (s₁ s₂ : ISt n F G M) (i : Fin n)
    (B : CLI n G) (hcp : cp₁ i = cp₂ i) (hsl : s₁.slots i = s₂.slots i)
    (hus : ∀ j, (i, j) ∈ s₁.used ↔ (i, j) ∈ s₂.used) :
    findSlot cp₁ s₁ i B = findSlot cp₂ s₂ i B := by
  unfold findSlot
  rw [hsl, hcp]
  congr 1
  funext j
  simp only [hus j]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The empty step: nothing changes. -/
theorem frI_refl (i : Fin n) (s : ISt n F G M) : FrI i s s [] false :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => Iff.rfl, rfl, by simp, by simp⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Agreement at participant `i` (`AgI`) is symmetric. -/
theorem agI_symm {i : Fin n} {s s' : ISt n F G M} (h : AgI i s s') : AgI i s' s :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun j => (h.2.2.2.2.1 j).symm,
    h.2.2.2.2.2.symm⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Agreement at participant `i` (`AgI`) is transitive. With `frI_agI` it carries the coupling
relation across a step of another participant. -/
theorem agI_trans {i : Fin n} {s s' s'' : ISt n F G M} (h : AgI i s s') (h' : AgI i s' s'') :
    AgI i s s'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    fun j => (h.2.2.2.2.1 j).trans (h'.2.2.2.2.1 j), h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- A step of `i` leaves every other participant's part as it was. -/
theorem frI_agI {i a : Fin n} {s t : ISt n F G M} {rs : List (IRec n F G M)} {b : Bool}
    (h : FrI i s t rs b) (ha : a ≠ i) : AgI a s t :=
  ⟨(h.1 a ha).1.symm, (h.1 a ha).2.1.symm, (h.1 a ha).2.2.1.symm, (h.1 a ha).2.2.2.symm,
    fun j => (h.2.1 a j ha).symm, h.2.2.1.symm⟩

omit [DecidableEq M] in
/-- **Locality of an honest step.** A request to participant `i`, run under two parameter sets
and two states that agree at `i`, gives the same answer, states that again agree at `i`, and the
same frame (same appended records, same fix flag change). -/
theorem stepI_local {d₁ d₂ : ℕ} (e₁ : Fin d₁ ↪ Fin n) (e₂ : Fin d₂ ↪ Fin n)
    (hn₁ hn₂ : Hon n F G) (H : IDom n π F G M → F)
    (resp₁ resp₂ : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (q : IQ n π F G M) (i : Fin n)
    (hq : partI q = some i) (hc : i ∈ corrSet e₁ ↔ i ∈ corrSet e₂)
    (hpub : hn₁.pub i = hn₂.pub i) (hab : hn₁.ab i = hn₂.ab i) (hk : hn₁.k i = hn₂.k i)
    (hresp : resp₁ i = resp₂ i) (s₁ s₂ : ISt n F G M) (hA : AgI i s₁ s₂)
    (o₁ o₂ : q.Range) (t₁ t₂ : ISt n F G M)
    (h₁ : ((implPI S e₁ (K := K) hn₁ H resp₁ Y (.inr q)).run s₁ : Id _) = (o₁, t₁))
    (h₂ : ((implPI S e₂ (K := K) hn₂ H resp₂ Y (.inr q)).run s₂ : Id _) = (o₂, t₂)) :
    o₁ = o₂ ∧ AgI i t₁ t₂ ∧ ∃ rs, FrI i s₁ t₁ rs (fxQ q o₁) ∧ FrI i s₂ t₂ rs (fxQ q o₁) := by
  obtain ⟨hnxt, hsl, hpd, hss, hus, hoff⟩ := hA
  cases q with
  | prep1 i' =>
    simp only [partI, Option.some.injEq] at hq
    subst hq
    change prep1P S e₁ (K := K) hn₁ H i' s₁ = (o₁, t₁) at h₁
    change prep1P S e₂ (K := K) hn₂ H i' s₂ = (o₂, t₂) at h₂
    unfold prep1P at h₁ h₂
    have hcnd : (i' ∉ corrSet e₂ ∧ s₂.pend i' = none ∧ s₂.nxt i' + π ≤ K) ↔
        (i' ∉ corrSet e₁ ∧ s₁.pend i' = none ∧ s₁.nxt i' + π ≤ K) := by rw [hc, hpd, hnxt]
    by_cases hcd : i' ∉ corrSet e₁ ∧ s₁.pend i' = none ∧ s₁.nxt i' + π ≤ K
    · rw [ite_eq_left hcd] at h₁
      rw [ite_eq_left (hcnd.2 hcd)] at h₂
      rw [← hnxt, ← hpub, ← hk] at h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      refine ⟨rfl, ?_, [], ?_, ?_⟩
      · exact ⟨by simp, hsl, by simp, hss, hus, hoff⟩
      · refine ⟨fun l hl => ?_, fun l j hl => Iff.rfl, rfl, by simp, by simp [fxQ]⟩
        simp [Function.update_of_ne hl]
      · refine ⟨fun l hl => ?_, fun l j hl => Iff.rfl, rfl, by simp, by simp [fxQ]⟩
        simp [Function.update_of_ne hl]
    · rw [ite_eq_right hcd] at h₁
      rw [ite_eq_right (mt hcnd.1 hcd)] at h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      refine ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], ?_, ?_⟩ <;>
        exact ⟨fun l _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => Iff.rfl, rfl, by simp, by simp [fxQ]⟩
  | prep2 i' Ks =>
    simp only [partI, Option.some.injEq] at hq
    subst hq
    change prep2P hn₁ H i' Ks s₁ = (o₁, t₁) at h₁
    change prep2P hn₂ H i' Ks s₂ = (o₂, t₂) at h₂
    unfold prep2P at h₁ h₂
    rw [← hpd] at h₂
    rcases hp : s₁.pend i' with _ | p
    · simp only [hp] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
    · simp only [hp] at h₁ h₂
      by_cases hΦ : p.Φ = none
      · rw [ite_eq_left hΦ] at h₁ h₂
        rw [← hpub, ← hab, ← hk] at h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        refine ⟨rfl, ⟨hnxt, hsl, by simp, hss, hus, hoff⟩, [], ?_, ?_⟩ <;>
          exact ⟨fun l hl => by simp [Function.update_of_ne hl], fun _ _ _ => Iff.rfl, rfl,
            by simp, by simp [fxQ]⟩
      · rw [ite_eq_right hΦ] at h₁ h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
  | prep3 i' LJ =>
    simp only [partI, Option.some.injEq] at hq
    subst hq
    change prep3P S H i' LJ s₁ = (o₁, t₁) at h₁
    change prep3P S H i' LJ s₂ = (o₂, t₂) at h₂
    unfold prep3P at h₁ h₂
    rw [← hpd] at h₂
    rcases hp : s₁.pend i' with _ | p
    · simp only [hp] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
    · rcases hΦ : p.Φ with _ | Φ
      · simp only [hp, hΦ] at h₁ h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
      · simp only [hp, hΦ] at h₁ h₂
        rw [← hsl] at h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        refine ⟨rfl, ⟨hnxt, by split_ifs <;> simp [hsl], by simp, hss, hus, hoff⟩, [], ?_, ?_⟩ <;>
          exact ⟨fun l hl => ⟨rfl, by split_ifs <;> simp [Function.update_of_ne hl],
            by simp [Function.update_of_ne hl], rfl⟩, fun _ _ _ => Iff.rfl, rfl,
            by simp, by simp [fxQ]⟩
  | sign1 i' m B =>
    simp only [partI, Option.some.injEq] at hq
    subst hq
    change sign1P e₁ hn₁ H i' m B s₁ = (o₁, t₁) at h₁
    change sign1P e₂ hn₂ H i' m B s₂ = (o₂, t₂) at h₂
    unfold sign1P at h₁ h₂
    by_cases hci : i' ∈ corrSet e₁
    · rw [ite_eq_left hci] at h₁
      rw [ite_eq_left (hc.1 hci)] at h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
    rw [ite_eq_right hci] at h₁
    rw [ite_eq_right (mt hc.2 hci), ← findSlot_congrI hn₁.pub hn₂.pub s₁ s₂ i' B hpub hsl hus] at h₂
    rcases hf : findSlot hn₁.pub s₁ i' B with _ | j
    · simp only [hf] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
    · simp only [hf] at h₁ h₂
      by_cases hnz : NZL i' B
      · rw [ite_eq_left hnz] at h₁ h₂
        rw [← hab] at h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        refine ⟨rfl, ⟨hnxt, hsl, hpd, by simp [hss], fun j' => ?_, hoff⟩, [], ?_, ?_⟩
        · simp only [List.mem_cons, hus j']
        all_goals exact ⟨fun l hl => ⟨rfl, rfl, rfl, by simp [Function.update_of_ne hl]⟩,
            fun l j' hl => by simp [hl], rfl, by simp, by simp [fxQ]⟩
      · rw [ite_eq_right hnz] at h₁ h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
  | sign2 i' j ρs =>
    simp only [partI, Option.some.injEq] at hq
    subst hq
    change sign2P S hn₁ H resp₁ Y i' j ρs s₁ = (o₁, t₁) at h₁
    change sign2P S hn₂ H resp₂ Y i' j ρs s₂ = (o₂, t₂) at h₂
    unfold sign2P at h₁ h₂
    have hs2 : s₂.sess i' j = s₁.sess i' j := by rw [hss]
    rw [hs2] at h₂
    rcases hs : s₁.sess i' j with _ | ⟨m', B, hρ⟩
    · simp only [hs] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, ⟨hnxt, hsl, hpd, hss, hus, hoff⟩, [], frI_refl _ _, frI_refl _ _⟩
    · simp only [hs] at h₁ h₂
      by_cases hv : VrfOk S i' B hρ ρs
      · rw [ite_eq_left hv] at h₁ h₂
        rw [← hab, ← hresp, ← hoff] at h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        exact ⟨rfl, ⟨hnxt, hsl, hpd, by simp [closeS, hss], hus, hoff⟩, _,
          ⟨fun l hl => ⟨rfl, rfl, rfl, by simp [closeS, Function.update_of_ne hl]⟩,
            fun _ _ _ => Iff.rfl, rfl, rfl, by simp [fxQ]⟩,
          ⟨fun l hl => ⟨rfl, rfl, rfl, by simp [closeS, Function.update_of_ne hl]⟩,
            fun _ _ _ => Iff.rfl, rfl, rfl, by simp [fxQ]⟩⟩
      · rw [ite_eq_right hv] at h₁ h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
        refine ⟨rfl, ⟨hnxt, hsl, hpd, by simp [closeS, hss], hus, hoff⟩, [], ?_, ?_⟩ <;>
          exact ⟨fun l hl => ⟨rfl, rfl, rfl, by simp [closeS, Function.update_of_ne hl]⟩,
            fun _ _ _ => Iff.rfl, rfl, by simp [closeS], by simp [fxQ, closeS]⟩
  | setOff Δ δ => simp [partI] at hq

end loc

/-! ## The coupling of the two games -/

section coupling

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

/-- **The coupling relation** between the `c`-game's state `sC`, the wrapper's state `σ` and
the `(c + m)`-game's state `sT`: anchors agree with the wrapper, the other participants with the
`(c + m)`-game; the offsets are equal; the wrapper's fix flag is the `c`-game's, and unfixed
means unfixed in the `(c + m)`-game; every `(c + m)`-game record is a `c`-game record. -/
def RelI (sC σ sT : ISt n F G M) : Prop :=
  (∀ i, ancI e e' i → AgI i sC σ) ∧ (∀ i, ¬ ancI e e' i → AgI i sC sT) ∧
  sC.off = σ.off ∧ sC.off = sT.off ∧ sC.fix = σ.fix ∧ (σ.fix = false → sT.fix = false) ∧
  ∀ r ∈ sT.recs, r ∈ sC.recs

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem tsec_congrI {ns₁ ns₂ : Fin n → Fin K → F × F × F × F} {i : Fin n} (h : ns₁ i = ns₂ i) :
    tsec ns₁ i = tsec ns₂ i := by
  funext j; unfold tsec; rw [h]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem tk_congrI {ks₁ ks₂ : Fin n → Fin K → F × F} {i : Fin n} (h : ks₁ i = ks₂ i) :
    tk ks₁ i = tk ks₂ i := by
  funext j; unfold tk; rw [h]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The real tuple data `honR` of participant `i` (public tuples, VRF keys, proof nonces) depends
only on `i`'s own secrets `ns i` and proof nonces `ks i`. This gives the tuple-data hypotheses of
`stepI_local`. -/
theorem honR_congrI {ns₁ ns₂ : Fin n → Fin K → F × F × F × F} {ks₁ ks₂ : Fin n → Fin K → F × F}
    {i : Fin n} (hn : ns₁ i = ns₂ i) (hk : ks₁ i = ks₂ i) :
    (honR S ns₁ ks₁).pub i = (honR S ns₂ ks₂).pub i ∧ (honR S ns₁ ks₁).ab i =
        (honR S ns₂ ks₂).ab i ∧
      (honR S ns₁ ks₁).k i = (honR S ns₂ ks₂).k i := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · simp only [honR]; rw [tsec_congrI hn]
  · simp only [honR]; rw [tsec_congrI hn]
  · simp only [honR]; rw [tk_congrI hk]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The real response function `respRI` of participant `i` depends only on `i`'s own secrets
`ns i` and share `sh i`. This gives the response hypothesis of `stepI_local`. -/
theorem respRI_congrI {ns₁ ns₂ : Fin n → Fin K → F × F × F × F} {sh₁ sh₂ : Fin n → F} {i : Fin n}
    (hn : ns₁ i = ns₂ i) (hs : sh₁ i = sh₂ i) : respRI S ns₁ sh₁ i = respRI S ns₂ sh₂ i := by
  funext j B ρ c δ
  simp only [respRI]
  rw [tsec_congrI hn, hs]

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem corrupt_corruptI (hsub : ∀ i, i ∈ corrSet e → i ∈ corrSet e') (sh : Fin n → F) :
    corrupt e (corrupt e' sh) = corrupt e sh := by
  funext i
  unfold corrupt
  by_cases h : i ∈ corrSet e
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (hsub i h)]
  · rw [ite_eq_right h, ite_eq_right h]

omit [DecidableEq M] in
/-- **A request to a participant**: the `c`-game's step and the wrapped step against the
`(c + m)`-game answer alike and keep the coupling relation. -/
theorem reqI_step (hsub : ∀ i, i ∈ corrSet e → i ∈ corrSet e') (sh : Fin n → F)
    (H : IDom n π F G M → F) (Y : G) (nsT ns' : Fin n → Fin K → F × F × F × F)
    (ksT ks' : Fin n → Fin K → F × F) (q : IQ n π F G M) (i : Fin n) (hq : partI q = some i)
    (sC σ sT : ISt n F G M) (hR : RelI e e' sC σ sT) :
    ((implPI S e (K := K) (honR S (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks')) H
        (respRI S (mixF (ancI e e') nsT ns') sh) Y (.inr q)).run sC : Id _).1 =
      ((simulateQ (implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y)
        (wReqI S e e' (corrupt e' sh) Y ns' ks' q σ)).run sT : Id _).1.1 ∧
    RelI e e' ((implPI S e (K := K) (honR S (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks'))
        H (respRI S (mixF (ancI e e') nsT ns') sh) Y (.inr q)).run sC : Id _).2
      ((simulateQ (implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y)
        (wReqI S e e' (corrupt e' sh) Y ns' ks' q σ)).run sT : Id _).1.2
      ((simulateQ (implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y)
        (wReqI S e e' (corrupt e' sh) Y ns' ks' q σ)).run sT : Id _).2 := by
  classical
  obtain ⟨hAa, hAn, ho1, ho2, hf1, hf2, hrc⟩ := hR
  rcases h₁ : ((implPI S e (K := K) (honR S (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks'))
    H (respRI S (mixF (ancI e e') nsT ns') sh) Y (.inr q)).run sC : Id _) with ⟨o₁, t₁⟩
  by_cases ha : ancI e e' i
  · have hq' : ancQ e e' q = true := by simp [ancQ, hq, ha]
    rw [wReqI, ite_eq_left hq', sim_fwd_pure H _ (fun x s => rfl) _ sT []]
    have hg := runH_gameStepI S e H (corrupt e' sh) Y ns' ks' (.inr q) σ []
    change (runH H ((honestI S e (corrupt e' sh) Y ns' ks' q).run σ) []).1 = _ at hg
    rw [hg]
    rcases h₂ : ((implPI S e (K := K) (honR S ns' ks') H (respRI S ns' (corrupt e' sh)) Y
      (.inr q)).run σ : Id _) with ⟨o₂, t₂⟩
    have hns : mixF (ancI e e') nsT ns' i = ns' i := by simp [mixF, ha]
    have hks : mixF (ancI e e') ksT ks' i = ks' i := by simp [mixF, ha]
    have hcs : sh i = corrupt e' sh i := by simp [corrupt, ha.1]
    obtain ⟨hp, hab, hk⟩ := honR_congrI S hns hks
    obtain ⟨hoo, hAg, rs, hF₁, hF₂⟩ := stepI_local S e e _ _ H _ _ Y q i hq Iff.rfl hp hab hk
      (respRI_congrI S hns hcs) sC σ (hAa i ha) o₁ o₂ t₁ t₂ h₁ h₂
    refine ⟨hoo, fun a ha' => ?_, fun l hl => ?_, ?_, ?_, ?_, fun hfx => ?_, fun r hr => ?_⟩
    · by_cases hai : a = i
      · subst hai; exact hAg
      · exact agI_trans (agI_symm (frI_agI hF₁ hai)) (agI_trans (hAa a ha') (frI_agI hF₂ hai))
    · have hli : l ≠ i := fun h => hl (h ▸ ha)
      exact agI_trans (agI_symm (frI_agI hF₁ hli)) (hAn l hl)
    · exact hF₁.2.2.1.trans (ho1.trans hF₂.2.2.1.symm)
    · exact hF₁.2.2.1.trans ho2
    · rw [hF₁.2.2.2.2, hF₂.2.2.2.2, hf1]
    · rw [hF₂.2.2.2.2, Bool.or_eq_false_iff] at hfx
      exact hf2 hfx.1
    · rw [hF₁.2.2.2.1]; exact List.mem_append_left _ (hrc r hr)
  · have hq' : ancQ e e' q = false := by simp [ancQ, hq, ha]
    rcases h₂ : ((implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y (.inr q)).run sT :
      Id _) with ⟨o₂, t₂⟩
    have hrun : ((simulateQ (implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y)
        (wReqI S e e' (corrupt e' sh) Y ns' ks' q σ)).run sT : Id _) =
        ((o₂, if fxQ q o₂ = true then { σ with fix := true } else σ), t₂) := by
      rw [wReqI, ite_eq_right (by simp [hq']), simulateQ_bind, fwdR, simulateQ_spec_query]
      simp only [simulateQ_pure, StateT.run_bind]
      rw [h₂]
      rfl
    rw [hrun]
    have hns : mixF (ancI e e') nsT ns' i = nsT i := by simp [mixF, ha]
    have hks : mixF (ancI e e') ksT ks' i = ksT i := by simp [mixF, ha]
    have hc : i ∈ corrSet e ↔ i ∈ corrSet e' :=
      ⟨hsub i, fun h => by by_contra hn; exact ha ⟨h, hn⟩⟩
    obtain ⟨hp, hab, hk⟩ := honR_congrI S hns hks
    obtain ⟨hoo, hAg, rs, hF₁, hF₂⟩ := stepI_local S e e' _ _ H _ _ Y q i hq hc hp hab hk
      (respRI_congrI S hns rfl) sC sT (hAn i ha) o₁ o₂ t₁ t₂ h₁ h₂
    subst hoo
    have hσA : ∀ a, AgI a σ (if fxQ q o₁ = true then { σ with fix := true } else σ) := fun a => by
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl⟩
    have hσf : (if fxQ q o₁ = true then { σ with fix := true } else σ).fix =
        (σ.fix || fxQ q o₁) := by
      split_ifs with hb <;> simp [hb]
    refine ⟨rfl, fun a ha' => ?_, fun l hl => ?_, ?_, ?_, ?_, fun hfx => ?_, fun r hr => ?_⟩
    · have hai : a ≠ i := fun h => ha (h ▸ ha')
      exact agI_trans (agI_symm (frI_agI hF₁ hai)) (agI_trans (hAa a ha') (hσA a))
    · by_cases hli : l = i
      · subst hli; exact hAg
      · exact agI_trans (agI_symm (frI_agI hF₁ hli)) (agI_trans (hAn l hl) (frI_agI hF₂ hli))
    · exact hF₁.2.2.1.trans (ho1.trans (hσA i).2.2.2.2.2)
    · exact hF₁.2.2.1.trans (ho2.trans hF₂.2.2.1.symm)
    · rw [hF₁.2.2.2.2, hσf, hf1]
    · rw [hσf, Bool.or_eq_false_iff] at hfx
      rw [hF₂.2.2.2.2, hf2 hfx.1, hfx.2]; rfl
    · rw [hF₂.2.2.2.1] at hr
      rw [hF₁.2.2.2.1]
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (hrc r hr)
      · exact List.mem_append_right _ hr

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- A winning pure result stays winning with the same forgery and offsets and fewer records. -/
theorem winI_transfer (H : IDom n π F G M → F) (Y : G) (zC zT : (M × G × F) × ISt n F G M)
    (h1 : zC.1 = zT.1) (hoff : zC.2.off = zT.2.off) (hrec : ∀ r ∈ zT.2.recs, r ∈ zC.2.recs)
    (hw : WinI S (resPI S H Y zC) (resPI S H Y zC).c) :
    WinI S (resPI S H Y zT) (resPI S H Y zT).c := by
  obtain ⟨⟨mC, RC, zzC⟩, stC⟩ := zC
  obtain ⟨⟨mT, RT, zzT⟩, stT⟩ := zT
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  simp only at hoff hrec
  unfold WinI resPI at hw ⊢
  simp only at hw ⊢
  rw [← hoff]
  exact ⟨fun q hq => hw.1 q (hrec q hq), hw.2⟩

/-- **Pointwise coupling.** Against every random-oracle function, with the `c`-game's honest
secrets mixed from the `(c + m)`-game's (non-anchors) and the wrapper's (anchors), a win of `A`
in the `c`-game is a win of the wrapper in the `(c + m)`-game. -/
theorem win_wrapI (hsub : ∀ i, i ∈ corrSet e → i ∈ corrSet e') [SampleableType F]
    (A : IForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (nsT ns' : Fin n → Fin K → F × F × F × F) (ksT ks' : Fin n → Fin K → F × F)
    (H : IDom n π F G M → F)
    (hw : WinI S (outH H (oaI S e A ω sh Y (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks')))
      (outH H (oaI S e A ω sh Y (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks'))).c) :
    WinI S (outH H (oaI S e' (wrapI (K := K) S e e' A) (ω, ns', ks') sh Y nsT ksT))
      (outH H (oaI S e' (wrapI (K := K) S e e' A) (ω, ns', ks') sh Y nsT ksT)).c := by
  rw [oaI_out] at hw
  rw [oaI_out S e' (wrapI (K := K) S e e' A) (ω, ns', ks')]
  set I₁ := implPI S e (K := K) (honR S (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks')) H
    (respRI S (mixF (ancI e e') nsT ns') sh) Y with hI₁
  set I₃ := implPI S e' (K := K) (honR S nsT ksT) H (respRI S nsT sh) Y with hI₃
  set W := wImplI S e e' (corrupt e' sh) Y ns' ks' with hW
  have hstep : ∀ t sC σ sT, RelI e e' sC σ sT →
      ((I₁ t).run sC : Id _).1 = ((simulateQ I₃ ((W t).run σ)).run sT : Id _).1.1 ∧
      RelI e e' ((I₁ t).run sC : Id _).2 ((simulateQ I₃ ((W t).run σ)).run sT : Id _).1.2
        ((simulateQ I₃ ((W t).run σ)).run sT : Id _).2 := by
    intro t sC σ sT hR
    rcases t with x | q
    · have h3 : ((simulateQ I₃ ((W (.inl x)).run σ)).run sT : Id _) = ((H x, σ), sT) := by
        change ((simulateQ I₃ (fwdL (spec₂ := IGS n π F G M) x >>= fun v => pure (v, σ))).run sT :
          Id _) = _
        rw [simulateQ_bind, fwdL, simulateQ_spec_query]
        rfl
      rw [h3]
      exact ⟨rfl, hR⟩
    · cases q with
      | prep1 i => exact reqI_step S e e' hsub sh H Y nsT ns' ksT ks' (.prep1 i) i rfl sC σ sT hR
      | prep2 i Ks =>
        exact reqI_step S e e' hsub sh H Y nsT ns' ksT ks' (.prep2 i Ks) i rfl sC σ sT hR
      | prep3 i LJ =>
        exact reqI_step S e e' hsub sh H Y nsT ns' ksT ks' (.prep3 i LJ) i rfl sC σ sT hR
      | sign1 i m B =>
        exact reqI_step S e e' hsub sh H Y nsT ns' ksT ks' (.sign1 i m B) i rfl sC σ sT hR
      | sign2 i j ρs =>
        exact reqI_step S e e' hsub sh H Y nsT ns' ksT ks' (.sign2 i j ρs) i rfl sC σ sT hR
      | setOff Δ δ =>
        obtain ⟨hAa, hAn, ho1, ho2, hf1, hf2, hrc⟩ := hR
        change ((), setOffI sC Δ δ).1 = _ ∧ RelI e e' ((), setOffI sC Δ δ).2 _ _
        by_cases hfx : σ.fix = true
        · have h3 : ((simulateQ I₃ ((W (.inr (.setOff Δ δ))).run σ)).run sT : Id _) =
              (((), σ), sT) := by
            change ((simulateQ I₃ (if σ.fix = true then pure ((), σ) else _)).run sT : Id _) = _
            rw [ite_eq_left hfx]
            rfl
          rw [h3]
          have hC : setOffI sC Δ δ = sC := by unfold setOffI; rw [ite_eq_left (hf1.trans hfx)]
          rw [hC]
          exact ⟨rfl, hAa, hAn, ho1, ho2, hf1, hf2, hrc⟩
        · have hσ : σ.fix = false := by simpa using hfx
          have h3 : ((simulateQ I₃ ((W (.inr (.setOff Δ δ))).run σ)).run sT : Id _) =
              (((), setOffI σ Δ δ), setOffI sT Δ δ) := by
            change ((simulateQ I₃ (if σ.fix = true then pure ((), σ) else
              (fwdR (.setOff Δ δ : IQ n π F G M) >>= fun _ => pure ((), setOffI σ Δ δ)))).run sT :
                Id _) = _
            rw [ite_eq_right hfx, simulateQ_bind, fwdR, simulateQ_spec_query]
            rfl
          rw [h3]
          have hCf : sC.fix = false := hf1.trans hσ
          have hTf : sT.fix = false := hf2 hσ
          unfold setOffI
          rw [ite_eq_right (by simp [hCf]), ite_eq_right (by simp [hσ]),
              ite_eq_right (by simp [hTf])]
          refine ⟨rfl, fun a ha => ?_, fun l hl => ?_, rfl, rfl, rfl, fun h => by simp at h, hrc⟩
          · obtain ⟨b1, b2, b3, b4, b5, -⟩ := hAa a ha
            exact ⟨b1, b2, b3, b4, b5, rfl⟩
          · obtain ⟨b1, b2, b3, b4, b5, -⟩ := hAn l hl
            exact ⟨b1, b2, b3, b4, b5, rfl⟩
  have hinit : RelI e e' (ISt.init : ISt n F G M) ISt.init ISt.init :=
    ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl⟩,
      fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl,
      fun _ h => h⟩
  have hsim := sim_wrap I₁ W I₃ (RelI e e') hstep
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) _ _ _ hinit
  have hT : gamePI S e' (K := K) (wrapI (K := K) S e e' A) (ω, ns', ks') (honR S nsT ksT) H
      (respRI S nsT sh) (corrupt e' sh) Y (fun i => sh i • S.g) =
      (((simulateQ I₃ ((simulateQ W (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
        ISt.init)).run ISt.init : Id _).1.1,
       ((simulateQ I₃ ((simulateQ W (A.main ω (corrupt e sh) Y (fun i => sh i • S.g))).run
        ISt.init)).run ISt.init : Id _).2) := by
    unfold gamePI
    simp only [wrapI, corrupt_corruptI e e' hsub, simulateQ_map, StateT.run_map]
    rfl
  rw [hT]
  exact winI_transfer S H Y _ _ hsim.1 hsim.2.2.2.2.1 hsim.2.2.2.2.2.2.2 hw

end coupling

/-! ## Query bounds of the wrapper -/

section bounds

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Forwarded hash queries are hash queries of the larger oracle, and no requests. -/
theorem fwdL_boundI {α : Type} (X : OracleComp (IH n π F G M) α) :
    ∀ k, X.IsQueryBoundP (fun _ => True) k →
      (simulateQ (fwdL (spec₂ := IGS n π F G M)) X).IsQueryBoundP (fun t => t.isLeft = true) k ∧
      (simulateQ (fwdL (spec₂ := IGS n π F G M)) X).IsQueryBoundP
          (fun t => t.isRight = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; exact ⟨trivial, trivial⟩
  | query_bind x k ih =>
    intro b hb
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [simulateQ_bind, simulateQ_spec_query, fwdL, isQueryBoundP_query_bind_iff]
    simp only [not_true_eq_false, false_or, ite_true] at hb
    refine ⟨⟨Or.inr hb.1, fun u => (ih u _ (hb.2 u)).1⟩, ⟨Or.inl (by simp), fun u => ?_⟩⟩
    simpa using (ih u _ (hb.2 u)).2

omit [DecidableEq M] in
/-- A request costs the wrapper at most `2n` hash queries and one request. -/
theorem wReqI_bound (cs : Fin n → F) (Y : G) (ns' : Fin n → Fin K → F × F × F × F)
    (ks' : Fin n → Fin K → F × F) (q : IQ n π F G M) (σ : ISt n F G M) :
    (wReqI S e e' cs Y ns' ks' q σ).IsQueryBoundP (fun t => t.isLeft = true) (2 * n) ∧
      (wReqI S e e' cs Y ns' ks' q σ).IsQueryBoundP (fun t => t.isRight = true) 1 := by
  classical
  unfold wReqI
  split_ifs
  · have hb := gameStepI_bound S e cs Y ns' ks' (.inr q) σ
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hb
    obtain ⟨h1, h2⟩ := fwdL_boundI _ _ hb
    exact ⟨h1, h2.mono (Nat.zero_le _)⟩
  · simp only [fwdR, isQueryBoundP_query_bind_iff]
    exact ⟨⟨Or.inl (by simp), fun _ => trivial⟩, ⟨Or.inr Nat.one_pos, fun _ => trivial⟩⟩

omit [DecidableEq M] in
/-- A step of the wrapper: one hash query for a hash query; at most `2n` hash queries and one
request for a request. -/
theorem wStepI_bound (cs : Fin n → F) (Y : G) (ns' : Fin n → Fin K → F × F × F × F)
    (ks' : Fin n → Fin K → F × F) (t : (ISp n π F G M).Domain) (σ : ISt n F G M) :
    ((wImplI S e e' cs Y ns' ks' t).run σ).IsQueryBoundP (fun t => t.isLeft = true)
        (if t.isLeft = true then 1 else 2 * n) ∧
      ((wImplI S e e' cs Y ns' ks' t).run σ).IsQueryBoundP (fun t => t.isRight = true)
        (if t.isLeft = true then 0 else 1) := by
  classical
  rcases t with x | q
  · change (fwdL (spec₂ := IGS n π F G M) x >>= fun v => pure (v, σ)).IsQueryBoundP _ _ ∧
      (fwdL (spec₂ := IGS n π F G M) x >>= fun v => pure (v, σ)).IsQueryBoundP _ _
    simp only [fwdL, isQueryBoundP_query_bind_iff, Sum.isLeft_inl, ite_true]
    exact ⟨⟨Or.inr Nat.one_pos, fun _ => trivial⟩, ⟨Or.inl (by simp), fun _ => trivial⟩⟩
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep1 i => exact wReqI_bound S e e' cs Y ns' ks' _ σ
    | prep2 i Ks => exact wReqI_bound S e e' cs Y ns' ks' _ σ
    | prep3 i LJ => exact wReqI_bound S e e' cs Y ns' ks' _ σ
    | sign1 i m B => exact wReqI_bound S e e' cs Y ns' ks' _ σ
    | sign2 i j ρs => exact wReqI_bound S e e' cs Y ns' ks' _ σ
    | setOff Δ δ =>
      change (if σ.fix = true then pure ((), σ) else
        (fwdR (.setOff Δ δ : IQ n π F G M) >>= fun _ => pure ((), setOffI σ Δ δ))).IsQueryBoundP _
            _ ∧
        (if σ.fix = true then pure ((), σ) else
        (fwdR (.setOff Δ δ : IQ n π F G M) >>= fun _ => pure ((), setOffI σ Δ δ))).IsQueryBoundP _ _
      split_ifs
      · exact ⟨trivial, trivial⟩
      · simp only [fwdR, isQueryBoundP_query_bind_iff]
        exact ⟨⟨Or.inl (by simp), fun _ => trivial⟩, ⟨Or.inr Nat.one_pos, fun _ => trivial⟩⟩

omit [DecidableEq M] in
/-- **The wrapper's hash queries**: at most `q_H + 2n q_O`. -/
theorem wrapI_hash_bound [SampleableType F] (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (τ : (wrapI (K := K) S e e' A).Tape) (cs : Fin n → F) (Y : G) (Ys : Fin n → G) :
    ((wrapI (K := K) S e e' A).main τ cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true)
      (qH + 2 * n * qO) := by
  classical
  have h := isQueryBoundP_simulateQ_two (p₁ := fun t => t.isLeft = true)
    (p₂ := fun t => t.isRight = true) (wImplI S e e' cs Y τ.2.1 τ.2.2) 1 (2 * n)
    (fun t => by rcases t with x | q <;> simp)
    (fun t s => by
      have := (wStepI_bound S e e' cs Y τ.2.1 τ.2.2 t s).1
      rcases t with x | q <;> simpa using this)
    (A.main τ.1 (corrupt e cs) Y Ys) qH qO ISt.init (hH _ _ _ _) (hO _ _ _ _)
  change OracleComp.IsQueryBoundP (Prod.fst <$> (simulateQ (wImplI S e e' cs Y τ.2.1 τ.2.2)
    (A.main τ.1 (corrupt e cs) Y Ys)).run ISt.init) _ _
  rw [map_eq_bind_pure_comp]
  exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [DecidableEq M] in
/-- **The wrapper's requests**: at most `q_O`. -/
theorem wrapI_req_bound [SampleableType F] (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)
    (τ : (wrapI (K := K) S e e' A).Tape) (cs : Fin n → F) (Y : G) (Ys : Fin n → G) :
    ((wrapI (K := K) S e e' A).main τ cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO := by
  classical
  have h := isQueryBoundP_simulateQ_two (p₁ := fun t => t.isLeft = true)
    (p₂ := fun t => t.isRight = true) (wImplI S e e' cs Y τ.2.1 τ.2.2) 0 1
    (fun t => by rcases t with x | q <;> simp)
    (fun t s => by
      have := (wStepI_bound S e e' cs Y τ.2.1 τ.2.2 t s).2
      rcases t with x | q <;> simpa using this)
    (A.main τ.1 (corrupt e cs) Y Ys) qH qO ISt.init (hH _ _ _ _) (hO _ _ _ _)
  change OracleComp.IsQueryBoundP (Prod.fst <$> (simulateQ (wImplI S e e' cs Y τ.2.1 τ.2.2)
    (A.main τ.1 (corrupt e cs) Y Ys)).run ISt.init) _ _
  rw [map_eq_bind_pure_comp]
  exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

end bounds

/-! ## Probabilities -/

/-- Monotonicity of a success probability under a common first draw. -/
theorem prT_bind_mono {α : Type} (mx : ProbComp α) (k₁ k₂ : α → ProbComp Bool)
    (h : ∀ a, Pr{let b ← k₁ a}[b = true] ≤ Pr{let b ← k₂ a}[b = true]) :
    Pr{let b ← mx >>= k₁}[b = true] ≤ Pr{let b ← mx >>= k₂}[b = true] := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact MeasureTheory.lintegral_mono h

/-- Monotonicity of a success probability of a decided proposition. -/
theorem prT_pure_mono (P Q : Prop) [Decidable P] [Decidable Q] (h : P → Q) :
    Pr{let b ← (pure (decide P) : ProbComp Bool)}[b = true] ≤
      Pr{let b ← (pure (decide Q) : ProbComp Bool)}[b = true] := by
  rw [prEvent_pure, prEvent_pure]
  by_cases hP : P
  · simp [hP, h hP]
  · simp [hP]

section prob

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)
  [SampleableType F] [Fintype F] [Fintype G] [Fintype M]

/-- The game as an eager experiment: the random oracle is a uniform function. -/
theorem realGameIF_eager (T : ℕ) {d : ℕ} (e₀ : Fin d ↪ Fin n) (B : IForger n π F G M) :
    realGameIF (K := K) S T e₀ B =ᵈ (do
      let f ← ($ᵗ (Fin (T + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← B.gen
      let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
      pure
          (decide (WinI S (outH H (oaI S e₀ B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks))
        (outH H (oaI S e₀ B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks)).c))) := by
  unfold realGameIF
  refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
    EvalDistEq.bind_right _ fun ks => EvalDistEq.bind_right _ fun ω => ?_
  have :=
      (lazy_eq_eager (oaI S e₀ B ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks)).bind_left
    (fun r => (pure (decide (WinI S r r.c)) : ProbComp Bool))
  rw [bind_map_left] at this
  exact this

omit [Fintype F] in
/-- **The wrapper wins at least as often**: the success probability of `A` with `c` corruptions
and threshold `c + m + 1` is at most that of `wrapI A` with the `c + m` corruptions `e'`. -/
theorem realGameIF_le_wrap [Finite F] (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)
    (he' : ∀ j, e' (Fin.castAdd m j) = e j) (A : IForger n π F G M) :
    Pr{let b ← realGameIF (K := K) S (c + m) e A}[b = true] ≤
      Pr{let b ← realGameI (K := K) S e' (wrapI (K := K) S e e' A)}[b = true] := by
  have := Fintype.ofFinite F
  have hsub : ∀ i, i ∈ corrSet e → i ∈ corrSet e' := by
    intro i hi
    simp only [corrSet, Finset.mem_map, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, rfl⟩ := hi
    exact ⟨Fin.castAdd m j, he' j⟩
  rw [(realGameIF_eager S (c + m) e A).prEvent_eq (fun b => b = true), ← realGameIF_self,
    (realGameIF_eager S (c + m) e' (wrapI (K := K) S e e' A)).prEvent_eq (fun b => b = true)]
  have hL : (do
      let f ← ($ᵗ (Fin (c + m + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
      pure (decide (WinI S (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks))
        (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns ks)).c))) =ᵈ (do
      let f ← ($ᵗ (Fin (c + m + 1) → F) : ProbComp _)
      let nsT ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ksT ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
      pure (decide (WinI S (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
          (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks')))
        (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
          (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks'))).c))) := by
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => unif_mix_evalDistEq (ancI e e') _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun nsT =>
      EvalDistEq.bind_right _ fun ns' => unif_mix_evalDistEq (ancI e e') _) ?_
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun nsT => ?_
    exact (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ksT =>
      (EvalDistEq.bind_right _ fun ns' => EvalDistEq.bind_bind_swap _ _ _).trans
        (EvalDistEq.bind_bind_swap _ _ _))
  rw [hL.prEvent_eq (fun b => b = true)]
  refine prT_bind_mono _ _ _ fun f =>
    prT_bind_mono _ _ _ fun nsT => prT_bind_mono _ _ _ fun ksT => ?_
  have hLeq : (do
      let ω ← A.gen
      let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
      pure (decide (WinI S (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
          (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks')))
        (outH H (oaI S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
          (mixF (ancI e e') nsT ns') (mixF (ancI e e') ksT ks'))).c))) =
      ((wrapI (K := K) S e e' A).gen >>= fun τ => do
        let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
        pure (decide (WinI S (outH H (oaI S e A τ.1 (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
            (mixF (ancI e e') nsT τ.2.1) (mixF (ancI e e') ksT τ.2.2)))
          (outH H (oaI S e A τ.1 (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
            (mixF (ancI e e') nsT τ.2.1) (mixF (ancI e e') ksT τ.2.2))).c))) := by
    change _ = (do
      let ω ← A.gen
      let ns' ← ($ᵗ (Fin n → Fin K → F × F × F × F) : ProbComp _)
      let ks' ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      pure (ω, ns', ks')) >>= fun τ : A.Tape × (Fin n → Fin K → F × F × F × F) ×
        (Fin n → Fin K → F × F) => do
        let H ← ($ᵗ (IDom n π F G M → F) : ProbComp _)
        pure (decide (WinI S (outH H (oaI S e A τ.1 (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
            (mixF (ancI e e') nsT τ.2.1) (mixF (ancI e e') ksT τ.2.2)))
          (outH H (oaI S e A τ.1 (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
            (mixF (ancI e e') nsT τ.2.1) (mixF (ancI e e') ksT τ.2.2))).c))
    simp only [bind_assoc, pure_bind]
  rw [hLeq]
  refine prT_bind_mono _ _ _ fun τ => prT_bind_mono _ _ _ fun H => prT_pure_mono _ _ ?_
  exact win_wrapI S e e' hsub A τ.1 _ _ nsT τ.2.1 ksT τ.2.2 H

end prob

/-! ## The theorem -/

/-- **FROST-Interactive is unforgeable under OMDL with fewer corruptions.** For threshold
`c + m + 1` with only the `c` participants `e` corrupted (trusted dealer, strong win condition
`WinI`), a forger making at most `q_H` hash queries and `q_O` requests with success probability
`ε` gives, with `q = (q_H + 2n q_O) + 2n q_O + 1`, the named OMDL adversary
`cached (redI S e' (wrapI S e e' A))` against `2nK + 1` challenges, for any `c + m` corrupted
participants `e'` extending `e`, succeeding with probability at least
`ε (ε / q - 1/|F|) - (2q)² / |F|`. -/
theorem frostInter_omdl_fewer [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (S : Setup n F G Ctx) (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)
    (he' : ∀ j, e' (Fin.castAdd m j) = e j) [SampleableType F] [Fintype F] [Fintype G] [Fintype M]
    (hinj : Function.Injective (· • S.g : F → G)) (A : IForger n π F G M) {qH qO : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO) :
    Pr{let b ← realGameIF (K := K) S (c + m) e A}[b = true] *
        (Pr{let b ← realGameIF (K := K) S (c + m) e A}[b = true] /
            ((qH + 2 * n * qO + 2 * n * qO + 1 : ℕ) : ℝ≥0∞) -
          (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + 2 * n * qO + 2 * n * qO + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e' (wrapI (K := K) S e e' A)))}[
        b = true] := by
  have hB := frostInter_omdl (K := K) S e' hinj (wrapI (K := K) S e e' A)
    (qH := qH + 2 * n * qO) (qO := qO) (wrapI_hash_bound S e e' A hH hO)
    (wrapI_req_bound S e e' A hH hO)
  have hle := realGameIF_le_wrap (K := K) S e e' he' A
  refine le_trans ?_ hB
  exact tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _

end Frost.Fewer.Inter
