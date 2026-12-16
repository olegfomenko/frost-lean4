import Frost.ROM.CDHFrame

/-!
  # The CDH reduction (R6): game A agrees with the reduction's game B until session `k`
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem liftR_run {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α)
    (s : EState d π F G Ctx M × Rec G) :
    (liftR m).run s = (fun z => (z.1, (z.2, s.2))) <$> m.run s.1 := rfl

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
theorem liftR_rec {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α)
    (s : EState d π F G Ctx M × Rec G) : ∀ z ∈ support ((liftR m).run s), z.2.2 = s.2 := by
  classical
  intro z hz
  rw [liftR_run, support_map] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rfl

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem enterCond_subE (k : ℕ) (u v : F) (s : EState d π F G Ctx M × Rec G) :
    EnterCond k (subE k u v s.1, s.2) ↔ EnterCond k s := by
  unfold EnterCond
  simp only [subE, subX, subK_slots, List.getElem?_modify]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, ?_⟩ <;> simpa using h4

theorem implW'_ne_prep (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ∀ σ, t ≠ .inr (.inr (.prep σ))) :
    implW' S h hg A Q N u v k t = extImplW S h hg A Q N t := by
  rcases t with _ | _ | (_ | σ)
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (ht σ)

theorem implA_ne_sign1 (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ∀ m, t ≠ .inr (.inl (.sign1 m))) :
    implA S h hg A Q N u v k t = liftR (implW' S h hg A Q N u v k t) := by
  rcases t with _ | q | _
  · rfl
  · cases q <;> first | exact absurd rfl (ht _) | rfl
  · rfl

theorem implA_frozen (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (s : EState d π F G Ctx M × Rec G) (hs : s.2.isSome) :
    ∀ z ∈ support ((implA S h hg A Q N u v k t).run s), z.2.2 = s.2 := by
  have hE : ¬EnterCond k s := fun h' => by rw [h'.1] at hs; simp at hs
  by_cases ht : ∃ m, t = .inr (.inl (.sign1 m))
  · obtain ⟨m, rfl⟩ := ht
    change ∀ z ∈ support (if EnterCond k s then _ else _), _
    rw [ite_eq_right hE]
    exact liftR_rec _ s
  · push Not at ht
    rw [implA_ne_sign1 S h hg A Q N u v k t ht]
    exact liftR_rec _ s

theorem implB_frozen (U V : G) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (s : EState d π F G Ctx M × Rec G) (hs : s.2.isSome) :
    ∀ z ∈ support ((implB S h hg A Q N U V k t).run s), z.2.2 = s.2 := by
  have hE : ¬EnterCond k s := fun h' => by rw [h'.1] at hs; simp at hs
  rcases t with x | q | (_ | σ)
  · exact liftR_rec _ s
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      change ∀ z ∈ support (if EnterCond k s then _ else _), _
      rw [ite_eq_right hE]
      exact liftR_rec _ s
    · push Not at hq
      have e : implB S h hg A Q N U V k (.inr (.inl q)) =
          liftR (extImplW S h hg A Q N (.inr (.inl q))) := by
        cases q <;> first | exact absurd rfl (hq _) | rfl
      rw [e]; exact liftR_rec _ s
  · exact liftR_rec _ s
  · intro z hz
    change z ∈ support (if s.1.1.1.1.2.ready then _ else _) at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      rfl
    · exact liftR_rec _ s z hz

/-- The sessions avoid slot `k` while nothing is recorded. -/
def InvS (k : ℕ) (s : EState d π F G Ctx M × Rec G) : Prop :=
  s.2 = none → ∀ ss ∈ s.1.1.1.1.2.sessions, ss.slot ≠ k

omit [Inhabited F] in
theorem sign1K_sessions (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((sign1K (π := π) (Ctx := Ctx) S h ks m).run x),
      ∀ ss ∈ z.2.1.2.sessions, ss ∈ x.1.2.sessions ∨
        (ss.slot = x.1.2.next ∧ x.1.2.ready = true ∧ (x.1.2.slots[x.1.2.next]?).isSome) := by
  intro z hz ss hss
  by_cases hr : x.1.2.ready = true
  · cases hsl : x.1.2.slots[x.1.2.next]? with
    | none =>
      change z ∈ support (sign1K S h ks m x) at hz
      unfold sign1K at hz
      rw [ite_eq_left hr, hsl] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl hss
    | some sl =>
      rw [sign1K_post S h ks m x sl hr hsl] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simp only [sign1Post, List.mem_append, List.mem_singleton] at hss
      rcases hss with h' | rfl
      · exact Or.inl h'
      · exact Or.inr ⟨rfl, hr, by simp⟩
  · change z ∈ support (sign1K S h ks m x) at hz
    unfold sign1K at hz
    rw [ite_eq_right hr] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Or.inl hss

theorem implA_invS (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ¬StandQ (A := A) t) (s : EState d π F G Ctx M × Rec G) (hI : InvS k s)
    (hs : s.2 = none) :
    ∀ z ∈ support ((implA S h hg A Q N u v k t).run s), InvS k z.2 := by
  intro z hz hz2 ss hss
  have hI' := hI hs
  by_cases hsg : ∃ m, t = .inr (.inl (.sign1 m))
  · obtain ⟨m, rfl⟩ := hsg
    change z ∈ support (if EnterCond k s then _ else _) at hz
    split_ifs at hz with hE
    · -- recording: the record is set
      unfold enterGen at hz
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI' ss hss
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨w, -, rfl⟩ := hz
        simp at hz2
    · rw [liftR_run, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      change w ∈ support (do
        let w ← (sign1K S h (nextKeys s.1) m).run s.1.1.1
        pure (w.1, ((w.2, (⟨s.1.1.2.badP, s.1.1.2.steps + 1⟩ : Aux)), s.1.2))) at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rcases sign1K_sessions S h _ m _ w' hw' ss hss with h' | ⟨e1, e2, e3⟩
      · exact hI' ss h'
      · rw [e1]
        intro e
        exact hE ⟨hs, e, e2, by rw [← e]; exact e3⟩
  · push Not at hsg
    rw [implA_ne_sign1 S h hg A Q N u v k t hsg, liftR_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_cases hp : ∃ σ, t = .inr (.inr (.prep σ))
    · obtain ⟨σ, rfl⟩ := hp
      change w ∈ support (if s.1.1.1.1.2.ready then _ else _) at hw
      split_ifs at hw with hr
      · obtain ⟨-, -, e, -⟩ := extPrepF_frame S h A Q N _ σ s.1 w hw
        rw [show w.2.1.1.1.2.sessions = _ from e] at hss
        exact hI' ss hss
      · obtain ⟨-, -, -, hsess⟩ :=
          W_XF S h hg A Q N _ ht hsg s.1 (fun σ' _ => by simpa using hr) w hw
        obtain ⟨ss0, h0, e0⟩ := hsess ss hss
        rw [e0]; exact hI' ss0 h0
    · push Not at hp
      rw [implW'_ne_prep S h hg A Q N u v k t hp] at hw
      obtain ⟨-, -, -, hsess⟩ := W_XF S h hg A Q N t ht hsg s.1 (fun σ e => absurd e (hp σ)) w hw
      obtain ⟨ss0, h0, e0⟩ := hsess ss hss
      rw [e0]; exact hI' ss0 h0

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [AddCommGroup G]
  [Module F G] [SampleableType F] [Inhabited F] in
theorem liftR_comm {α : Type} (k : ℕ) (u v : F) (m m' : StateT (EState d π F G Ctx M) ProbComp α)
    (s : EState d π F G Ctx M × Rec G)
    (h' : m.run (subE k u v s.1) =ᵈ (fun z => (z.1, subE k u v z.2)) <$> m'.run s.1) :
    (fun z => (z.1, (subE k u v z.2.1, z.2.2))) <$> (liftR m').run s =ᵈ
      (liftR m).run (subE k u v s.1, s.2) := by
  classical
  rw [liftR_run, liftR_run]
  have := h'.map (fun z => (z.1, (z.2, s.2)))
  simp only [Functor.map_map] at this ⊢
  exact this.symm

/-- The event of the reduction: the CDH answer is among the recorded guesses. -/
def EvR (u v : F) (s : EState d π F G Ctx M × Rec G) : Prop := (u * v) • S.g ∈ s.2.getD []

/-- **Each step of game A agrees with the reduction's step until recording.** -/
theorem AB_step (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬StandQ (A := A) t)
    (s : EState d π F G Ctx M × Rec G) (hI : InvS k s) (hs : s.2 = none) :
    ((fun z => (z.1, (subE k u v z.2.1, z.2.2))) <$> (implA S h hg A Q N u v k t).run s =ᵈ
      (implB S h hg A Q N (u • S.g) (v • S.g) k t).run (subE k u v s.1, s.2)) ∨
    ((∀ z ∈ support ((implA S h hg A Q N u v k t).run s), (z.2.2).isSome) ∧
      (∀ z ∈ support ((implB S h hg A Q N (u • S.g) (v • S.g) k t).run (subE k u v s.1, s.2)),
        (z.2.2).isSome) ∧
      Pr{let z ← (implA S h hg A Q N u v k t).run s}[EvR S u v z.2] =
        Pr{let z ← (implB S h hg A Q N (u • S.g) (v • S.g) k t).run (subE k u v s.1, s.2)}[
          EvR S u v z.2]) := by
  have hE' := enterCond_subE k u v s
  rcases t with x | q | (_ | σ)
  · left
    exact liftR_comm k u v _ _ s (W_comm S h hg A Q N k u v (.inl x) ht s.1 trivial)
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      by_cases hE : EnterCond k s
      · right
        have hEs : EnterCond k s := hE
        have hEB : EnterCond k (subE k u v s.1, s.2) := hE'.mpr hE
        obtain ⟨-, -, -, hsl⟩ := hE
        obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp hsl
        have hslB : (subE k u v s.1).1.1.1.2.slots[k]? = some (shiftSl u v sl) := by
          simp only [subE, subX, subK_slots, List.getElem?_modify, hsl]; simp
        change (∀ z ∈ support (if EnterCond k s then _ else _), _) ∧
          (∀ z ∈ support (if EnterCond k (subE k u v s.1, s.2) then _ else _), _) ∧
          Pr{let z ← (if EnterCond k s then _ else _)}[_] =
            Pr{let z ← (if EnterCond k (subE k u v s.1, s.2) then _ else _)}[_]
        rw [ite_eq_left hEs, ite_eq_left hEB]
        unfold enterGen
        rw [hsl, hslB]
        simp only
        refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨w, -, rfl⟩ := hz; rfl
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨w, -, rfl⟩ := hz; rfl
        · simp only [bind_pure_comp, prEvent_map]
          rfl
      · left
        have hA : (implA S h hg A Q N u v k (.inr (.inl (.sign1 m)))).run s =
            (liftR (extImplW S h hg A Q N (.inr (.inl (.sign1 m))))).run s := by
          change (if EnterCond k s then _ else _) = _
          rw [ite_eq_right hE]; rfl
        have hB : (implB S h hg A Q N (u • S.g) (v • S.g) k (.inr (.inl (.sign1 m)))).run
            (subE k u v s.1, s.2) =
            (liftR (extImplW S h hg A Q N (.inr (.inl (.sign1 m))))).run (subE k u v s.1, s.2) := by
          change (if EnterCond k (subE k u v s.1, s.2) then _ else _) = _
          rw [ite_eq_right (fun h' => hE (hE'.mp h'))]
        rw [hA, hB]
        refine liftR_comm k u v _ _ s (W_comm S h hg A Q N k u v _ ht s.1 ?_)
        exact fun h' => hE ⟨hs, h'⟩
    · push Not at hq
      left
      have hA : implA S h hg A Q N u v k (.inr (.inl q)) =
          liftR (extImplW S h hg A Q N (.inr (.inl q))) := by
        rw [implA_ne_sign1 S h hg A Q N u v k _ (fun m e => hq m (by cases e; rfl)),
          implW'_ne_prep S h hg A Q N u v k _ (by simp)]
      have hB : implB S h hg A Q N (u • S.g) (v • S.g) k (.inr (.inl q)) =
          liftR (extImplW S h hg A Q N (.inr (.inl q))) := by
        cases q <;> first | exact absurd rfl (hq _) | rfl
      rw [hA, hB]
      refine liftR_comm k u v _ _ s (W_comm S h hg A Q N k u v _ ht s.1 ?_)
      cases q with
      | sign2 sid ρ =>
        exact fun ss hss => hI hs ss (List.mem_of_getElem? hss)
      | sign1 m => exact absurd rfl (hq m)
      | _ => trivial
  · left
    exact liftR_comm k u v _ _ s (W_comm S h hg A Q N k u v _ ht s.1 trivial)
  · left
    change (fun z => (z.1, (subE k u v z.2.1, z.2.2))) <$> (liftR (implW' S h hg A Q N u v k
        (.inr (.inr (.prep σ))))).run s =ᵈ
      (if (subE k u v s.1).1.1.1.2.ready then (fun z => (z.1, (z.2, s.2))) <$>
        extPrepU S h A Q N (u • S.g) (v • S.g) k σ (subE k u v s.1)
       else (liftR (extImplW S h hg A Q N (.inr (.inr (.prep σ))))).run (subE k u v s.1, s.2))
    rw [show (subE k u v s.1).1.1.1.2.ready = s.1.1.1.1.2.ready from rfl]
    by_cases hr : s.1.1.1.1.2.ready = true
    · rw [ite_eq_left hr, liftR_run]
      change (fun z => (z.1, (subE k u v z.2.1, z.2.2))) <$> ((fun z => (z.1, (z.2, s.2))) <$>
          (if s.1.1.1.1.2.ready then extPrepF S h A Q N (embedAt u v k s.1.1.1.1.2) σ s.1
           else _)) =ᵈ _
      rw [ite_eq_left hr, ← extPrepF_comm S h A Q N k u v σ s.1]
      simp only [Functor.map_map]
      exact EvalDistEq.refl _
    · rw [ite_eq_right hr]
      have hA : (liftR (implW' S h hg A Q N u v k (.inr (.inr (.prep σ))))).run s =
          (liftR (extImplW S h hg A Q N (.inr (.inr (.prep σ))))).run s := by
        rw [liftR_run, liftR_run]
        change _ <$> (if s.1.1.1.1.2.ready then _ else _) = _
        rw [ite_eq_right hr]
      rw [hA]
      exact liftR_comm k u v _ _ s (W_comm S h hg A Q N k u v _ ht s.1
        (by simp only [SafeK]; simpa using hr))

omit [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M]
  [SampleableType F] [Inhabited F] in
theorem subE_init (k : ℕ) (u v : F) :
    subE k u v (EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) =
      EState.init := by
  simp [subE, subX, subK, EState.init, PState.init, XState.init, HState.init]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem toCompB_noStand :
    A.toCompB.IsQueryBoundP (fun t => ¬¬StandQ (A := A) t) 0 := by
  classical
  rw [toCompB_eq]
  have hp : ¬StandQ (A := A) (.inr (.inr .kg)) := id
  refine (isQueryBoundP_bind (n := 0) (m := 0) (by simpa [bq] using hp) fun p _ => ?_).mono
      (by omega)
  refine isQueryBoundP_mono_pred (fun t ht => ?_) (isQueryBoundP_restB_badQ A p)
  rcases t with _ | q | _
  · simp [StandQ] at ht
  · simpa [StandQ, BadQ] using ht
  · simp [StandQ] at ht

/-- **Game A and the reduction's game give the CDH answer the same chance to be recorded.** -/
theorem A_eq_B (u v : F) (k : ℕ) :
    Pr{let z ← (simulateQ (implA S h hg A Q N u v k) A.toCompB).run (EState.init, none)}[
        EvR S u v z.2] =
      Pr{let z ← ((simulateQ (implB S h hg A Q N (u • S.g) (v • S.g) k) A.toCompB).run
        (EState.init, none))}[EvR S u v z.2] := by
  have key := prEvent_eq_until_stop (implA S h hg A Q N u v k)
    (implB S h hg A Q N (u • S.g) (v • S.g) k) (fun s => (subE k u v s.1, s.2))
    (fun t => ¬StandQ (A := A) t) (InvS k) (fun s => s.2.isSome = true) (EvR S u v)
    (fun t ht s hI hs z hz => implA_invS S h hg A Q N u v k t ht s hI
      (by simpa using hs) z hz)
    (fun t ht s hs z hz => by
      have e := implA_frozen S h hg A Q N u v k t s hs z hz
      exact ⟨by simp only [e]; exact hs, by simp only [EvR, e]⟩)
    (fun t ht s hs z hz => by
      have e := implB_frozen S h hg A Q N (u • S.g) (v • S.g) k t s hs z hz
      exact ⟨by rw [e]; exact hs, by simp only [EvR, e]⟩)
    (fun t ht s hI hs => AB_step S h hg A Q N u v k t ht s hI (by simpa using hs))
    A.toCompB (toCompB_noStand A) (EState.init, none)
    (fun _ ss hss => by simp [EState.init, PState.init, XState.init, HState.init] at hss)
  simpa [subE_init, EvR] using key

/-! ## Game A is the `ω`-game -/

theorem A_proj_W (u v : F) (k : ℕ) (t : (SpecB d π F G Ctx M A.St).Domain)
    (s : EState d π F G Ctx M × Rec G) :
    (fun z => (z.1, z.2.1)) <$> (implA S h hg A Q N u v k t).run s =ᵈ
      (extImplW S h hg A Q N t).run s.1 := by
  have hlift : ∀ {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α),
      (fun z => (z.1, z.2.1)) <$> (liftR m).run s = m.run s.1 := fun m => by
    rw [liftR_run, Functor.map_map]; simp
  by_cases hsg : ∃ m, t = .inr (.inl (.sign1 m))
  · obtain ⟨m, rfl⟩ := hsg
    change (fun z : Option F × (EState d π F G Ctx M × Rec G) => (z.1, z.2.1)) <$>
      (if EnterCond k s then enterGen S h k (u • S.g) (shiftSl u v) m s
       else (liftR (implW' S h hg A Q N u v k (.inr (.inl (.sign1 m))))).run s) =ᵈ _
    split_ifs with hE
    · obtain ⟨-, hn, hr, hsl⟩ := hE
      obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp hsl
      have hsl' : s.1.1.1.1.2.slots[s.1.1.1.1.2.next]? = some sl := by rw [hn]; exact hsl
      change _ =ᵈ (do
        let w ← (sign1K S h (nextKeys s.1) m).run s.1.1.1
        pure (w.1, ((w.2, (⟨s.1.1.2.badP, s.1.1.2.steps + 1⟩ : Aux)), s.1.2)))
      rw [sign1K_post S h _ m _ sl hr hsl']
      unfold enterGen
      rw [hsl]
      simp only [map_bind, map_pure, bind_assoc, pure_bind]
      exact EvalDistEq.refl _
    · rw [hlift]; exact EvalDistEq.refl _
  · push Not at hsg
    rw [implA_ne_sign1 S h hg A Q N u v k t hsg, hlift]
    by_cases hp : ∃ σ, t = .inr (.inr (.prep σ))
    · obtain ⟨σ, rfl⟩ := hp
      change (if s.1.1.1.1.2.ready then _ else _) =ᵈ
        (extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run s.1
      rw [extImplK0_prep_run]
      split_ifs
      · rw [extPrep0_eq_F]
        exact extPrepF_bij S h A Q N _ (embedAt_bijective u v k _) σ s.1
      · change (extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run s.1 =ᵈ _
        rw [extImplK0_prep_run, ite_eq_right (by assumption)]
    · push Not at hp
      rw [implW'_ne_prep S h hg A Q N u v k t hp]

/-- Session `k` collided. -/
def ColK (k : ℕ) (st : EState d π F G Ctx M) : Prop :=
  ∃ g, st.1.1.2.ses[k]? = some g ∧ g.prog = false

/-- **The collision probability of the `ω`-game is that of game A.** -/
theorem W_eq_A (u v : F) (k : ℕ) :
    Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[ColK k z.2] =
      Pr{let z ← (simulateQ (implA S h hg A Q N u v k) A.toCompB).run (EState.init, none)}[
        ColK k z.2.1] := by
  have := simulateQ_proj_evalDistEq (implA S h hg A Q N u v k) (extImplW S h hg A Q N)
    (fun s => s.1) (fun t s => A_proj_W S h hg A Q N u v k t s) A.toCompB (EState.init, none)
  rw [← this.prEvent_eq, prEvent_map]

/-! ## The algebra of the guess -/

omit [DecidableEq F] [DecidableEq G] [SampleableType F] [Inhabited F] in
theorem groupCommit_sub (pub : Fin (d + 1) → PubTuple G) (ρ ρ' : Fin (d + 1) → F) :
    groupCommit pub ρ - groupCommit pub ρ' = ∑ i, (ρ i - ρ' i) • (pub i).E := by
  unfold groupCommit
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul]; abel

omit [DecidableEq Ctx] [DecidableEq F] [DecidableEq G] [SampleableType F] [Inhabited F] in
/-- **The guess from the colliding commitment is the CDH answer.** -/
theorem guess_correct (u v : F) (ks : Fin (d + 1) → F × F) (sl : Slot d F G) (hHP : HP S h sl)
    (hρ : F) :
    guessF h (u • S.g) ks (shiftSl u v sl) hρ (groupCommit sl.pub (rhoK h ks sl hρ)) =
      (u * v) • S.g := by
  classical
  unfold guessF
  have e1 : (shiftSl u v sl).pub = sl.pub := rfl
  rw [e1, sub_eq_iff_eq_add, groupCommit_sub]
  have e2 : ∀ i, rhoK h ks sl hρ i - rhoK h ks (shiftSl u v sl) hρ i = if i = h then u else 0 := by
    intro i
    by_cases hi : i = h
    · subst hi; simp [rhoK, shiftSl]
    · simp [rhoK, hi]
  simp only [e2, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hHP]
  simp only [shiftSl, smul_smul]
  rw [← add_smul]
  congr 1
  ring

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
/-- The cached points are listed when there are finitely many. -/
theorem mem_domList {c : (HSpec d π F G Ctx M).QueryCache} (hfin : csize c ≠ ⊤)
    {x : HDom d π F G Ctx M}
    (hx : (c x).isSome) : x ∈ domList c := by
  classical
  have hf : {y | (c y).isSome}.Finite := Set.encard_ne_top_iff.mp hfin
  unfold domList
  rw [dite_eq_left hf]
  simpa using hx

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
/-- **A collision puts the session's commitment among the candidates.** -/
theorem cands_of_collides {c : (HSpec d π F G Ctx M).QueryCache} (hfin : csize c ≠ ⊤)
    (gh : Ghost d π F G Ctx M) {R Y : G} {m : M} (hcol : Collides c gh (.two R Y m)) :
    R ∈ cands c gh := by
  classical
  unfold cands
  rcases hcol with hc | ⟨g, hg, -, hpt⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, mem_domList hfin hc, rfl⟩)
  · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨g, hg, by rw [hpt]; rfl⟩)

/-! ## The invariant of game A -/

omit [Inhabited F] in
theorem sign1K_cases (ks : Fin (d + 1) → F × F) (m : M) (x : XState d π F G Ctx M) :
    ∀ z ∈ support ((sign1K (π := π) (Ctx := Ctx) S h ks m).run x), z.2 = x ∨
      ∃ sl w, x.1.2.ready = true ∧ x.1.2.slots[x.1.2.next]? = some sl ∧
        w ∈ support (((HSpec d π F G Ctx M).randomOracle (.rho m (commitList sl.pub))).run x.1.1) ∧
        z = sign1Post S h ks m sl x w := by
  intro z hz
  by_cases hr : x.1.2.ready = true
  · cases hsl : x.1.2.slots[x.1.2.next]? with
    | none =>
      change z ∈ support (sign1K S h ks m x) at hz
      unfold sign1K at hz
      rw [ite_eq_left hr, hsl] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl rfl
    | some sl =>
      rw [sign1K_post S h ks m x sl hr hsl] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact Or.inr ⟨sl, w, hr, rfl, hw, rfl⟩
  · change z ∈ support (sign1K S h ks m x) at hz
    unfold sign1K at hz
    rw [ite_eq_right hr] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Or.inl rfl

/-- **The invariant of game A.** -/
def IA (u v : F) (k : ℕ) (s : EState d π F G Ctx M × Rec G) : Prop :=
  s.1.1.1.2.ses.length = s.1.1.1.1.2.next ∧ (s.2 = none → s.1.1.1.1.2.next ≤ k) ∧
    (s.2.isSome → k < s.1.1.1.1.2.next) ∧ (∀ sl ∈ s.1.1.1.1.2.slots, HP S h sl) ∧
    (∀ L, s.2 = some L → ColK k s.1 → (u * v) • S.g ∈ L) ∧ csize s.1.1.1.1.1 ≠ ⊤

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem colK_append {k : ℕ} {st st' : EState d π F G Ctx M} (g : GhostSess d π F G Ctx M)
    (hlt : k < st.1.1.2.ses.length) (hses : st'.1.1.2.ses = st.1.1.2.ses ++ [g]) :
    ColK k st' ↔ ColK k st := by
  unfold ColK
  rw [hses, List.getElem?_append_left hlt]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem csize_ne_top_of_le {c c' : (HSpec d π F G Ctx M).QueryCache} {n : ℕ} (hc : csize c ≠ ⊤)
    (h' : csize c' ≤ csize c + n) : csize c' ≠ ⊤ :=
  ne_top_of_le_ne_top (by simpa using hc) h'

/-- **Game A keeps its invariant.** -/
theorem implA_IA {qA : ℕ} (hA : A.Bounded qA) (u v : F) (k : ℕ)
    (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ¬StandQ (A := A) t) (s : EState d π F G Ctx M × Rec G) (hI : IA S h u v k s) :
    ∀ z ∈ support ((implA S h hg A Q N u v k t).run s), IA S h u v k z.2 := by
  obtain ⟨hlen, hnone, hsome, hHP, hcol, hfin⟩ := hI
  intro z hz
  by_cases hsg : ∃ m, t = .inr (.inl (.sign1 m))
  · obtain ⟨m, rfl⟩ := hsg
    change z ∈ support (if EnterCond k s then enterGen S h k (u • S.g) (shiftSl u v) m s
       else (liftR (implW' S h hg A Q N u v k (.inr (.inl (.sign1 m))))).run s) at hz
    split_ifs at hz with hE
    · obtain ⟨hs2, hn, hr, hsl⟩ := hE
      obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp hsl
      unfold enterGen at hz
      rw [hsl] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hslm : sl ∈ s.1.1.1.1.2.slots := List.mem_of_getElem? hsl
      refine ⟨?_, fun h' => by simp at h', fun _ => by simp [sign1Post, hn], ?_, ?_, ?_⟩
      · simp [sign1Post, hlen]
      · simpa [sign1Post] using hHP
      · intro L hL hc
        simp only [Option.some.injEq] at hL
        subst hL
        have hses : (sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).2.2.ses =
            s.1.1.1.2.ses ++
                [⟨sessPtK (π := π) (Ctx := Ctx) h s.1.1.1.1.2.Y m (nextKeys s.1) sl w.1,
              !decide (Collides w.2 s.1.1.1.2
                (sessPtK (π := π) (Ctx := Ctx) h s.1.1.1.1.2.Y m (nextKeys s.1) sl w.1))⟩] := rfl
        obtain ⟨g, hg, hgp⟩ := hc
        change (sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).2.2.ses[k]? = some g at hg
        rw [hses, List.getElem?_append_right (by omega), show k - s.1.1.1.2.ses.length = 0 by omega]
          at hg
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        subst hg
        simp only [Bool.not_eq_false', decide_eq_true_eq] at hgp
        have hfin' : csize w.2 ≠ ⊤ := csize_ne_top_of_le hfin (ro_csize _ _ w hw)
        have hR := cands_of_collides hfin' s.1.1.1.2 hgp
        refine List.mem_map.mpr ⟨_, hR, ?_⟩
        exact guess_correct S h u v _ sl (hHP sl hslm) w.1
      · exact csize_ne_top_of_le (csize_ne_top_of_le hfin (ro_csize _ _ w hw))
          (sign1Post_csize S h _ m sl _ w)
    · rw [liftR_run, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      change w ∈ support (do
        let w ← (sign1K S h (nextKeys s.1) m).run s.1.1.1
        pure (w.1, ((w.2, (⟨s.1.1.2.badP, s.1.1.2.steps + 1⟩ : Aux)), s.1.2))) at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rcases sign1K_cases S h _ m _ w' hw' with e | ⟨sl, w0, hr, hsl, hw0, rfl⟩
      · rw [show w'.2 = s.1.1.1 from e]
        exact ⟨hlen, hnone, hsome, hHP, hcol, hfin⟩
      · refine ⟨by
        simp [sign1Post, hlen], fun h2 => ?_, fun h2 => ?_, by simpa [sign1Post] using hHP,
          fun L hL hc => ?_, ?_⟩
        · have hnk : s.1.1.1.1.2.next ≠ k := fun e => hE ⟨h2, e, hr, by rw [← e]; simp [hsl]⟩
          have := hnone h2
          simp only [sign1Post]; omega
        · have := hsome h2
          simp only [sign1Post]; omega
        · have hlt : k < s.1.1.1.2.ses.length := by rw [hlen]; exact hsome (by rw [hL]; simp)
          exact hcol L hL ((colK_append _ hlt rfl).mp hc)
        · exact csize_ne_top_of_le (csize_ne_top_of_le hfin (ro_csize _ _ w0 hw0))
            (sign1Post_csize S h _ m sl _ w0)
  · push Not at hsg
    rw [implA_ne_sign1 S h hg A Q N u v k t hsg, liftR_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_cases hp : ∃ σ, t = .inr (.inr (.prep σ)) ∧ s.1.1.1.1.2.ready = true
    · obtain ⟨σ, rfl, hr⟩ := hp
      change w ∈ support (if s.1.1.1.1.2.ready then _ else _) at hw
      rw [ite_eq_left hr] at hw
      obtain ⟨hgh, hn, -, L, hsl, hL⟩ := extPrepF_frame S h A Q N _ σ s.1 w hw
      have hc := (extPrepF_stepF S h A Q N hA _ σ s.1 w hw).2.1
      refine ⟨by rw [hgh, hn]; exact hlen, fun h2 => hn ▸ hnone h2, fun h2 => hn ▸ hsome h2, ?_,
        fun L' hL' hc' => hcol L' hL' (by unfold ColK at hc' ⊢; rwa [hgh] at hc'),
        csize_ne_top_of_le hfin hc⟩
      intro sl hsl'
      rw [hsl] at hsl'
      rcases List.mem_append.mp hsl' with h1 | h1
      · exact hHP sl h1
      · exact hL sl h1
    · push Not at hp
      have hw' : w ∈ support ((extImplW S h hg A Q N t).run s.1) := by
        by_cases hp' : ∃ σ, t = .inr (.inr (.prep σ))
        · obtain ⟨σ, rfl⟩ := hp'
          change w ∈ support (if s.1.1.1.1.2.ready then _ else _) at hw
          rwa [ite_eq_right (by simpa using hp σ rfl)] at hw
        · push Not at hp'
          rwa [implW'_ne_prep S h hg A Q N u v k t hp'] at hw
      obtain ⟨hgh, hn, hsl, -⟩ := W_XF S h hg A Q N t ht hsg s.1
        (fun σ e => by simpa using hp σ e) w hw'
      have hc := (W_stepF S h hg A Q N hA t ht s.1 w hw').2.1
      refine ⟨by rw [hgh, hn]; exact hlen, fun h2 => hn ▸ hnone h2, fun h2 => hn ▸ hsome h2,
        by rw [hsl]; exact hHP,
        fun L' hL' hc' => hcol L' hL' (by unfold ColK at hc' ⊢; rwa [hgh] at hc'),
        csize_ne_top_of_le hfin hc⟩

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem IA_init (u v : F) (k : ℕ) :
    IA S h u v k
        ((EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)), none) := by
  classical
  refine ⟨rfl, fun _ => Nat.zero_le _, fun h' => by simp at h', fun sl hsl => by
    simp [EState.init, PState.init, XState.init, HState.init] at hsl, fun L hL => by simp at hL, ?_⟩
  change csize (∅ : (HSpec d π F G Ctx M).QueryCache) ≠ ⊤
  rw [csize_empty]; simp

/-- **In game A, a collision at session `k` records the CDH answer.** -/
theorem A_col_le {qA : ℕ} (hA : A.Bounded qA) (u v : F) (k : ℕ) :
    Pr{let z ← (simulateQ (implA S h hg A Q N u v k) A.toCompB).run (EState.init, none)}[
        ColK k z.2.1] ≤
      Pr{let z ← (simulateQ (implA S h hg A Q N u v k) A.toCompB).run (EState.init, none)}[
        EvR S u v z.2] := by
  refine prEvent_mono_of_support _ _ _ fun z hz hc => ?_
  have hI := simulateQ_run_inv_of_good (implA S h hg A Q N u v k) (fun t => ¬StandQ (A := A) t)
    (IA S h u v k) (fun t ht s hs w hw => implA_IA S h hg A Q N hA u v k t ht s hs w hw)
    A.toCompB (toCompB_noStand A) _ (IA_init S h u v k) z hz
  obtain ⟨hlen, hnone, -, -, hcol, -⟩ := hI
  cases hz2 : z.2.2 with
  | none =>
    exfalso
    obtain ⟨g, hg, -⟩ := hc
    have := hnone hz2
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  | some L =>
    unfold EvR
    rw [hz2]
    exact hcol L hz2 hc

/-! ## Bookkeeping of the reduction's game -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem domList_length (c : (HSpec d π F G Ctx M).QueryCache) :
    ((domList c).length : ℕ∞) ≤ csize c := by
  classical
  unfold domList csize
  split_ifs with hf
  · rw [Finset.length_toList, hf.encard_eq_coe_toFinset_card]
  · simp

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Field F]
  [AddCommGroup G] [Module F G] [SampleableType F] [Inhabited F] in
theorem cands_length (c : (HSpec d π F G Ctx M).QueryCache) (gh : Ghost d π F G Ctx M) :
    ((cands c gh).length : ℕ∞) ≤ csize c + gh.ses.length := by
  classical
  unfold cands
  rw [List.length_append]
  push_cast
  have h1 : (((domList c).filterMap twoR).length : ℕ∞) ≤ (domList c).length := by
    exact_mod_cast List.length_filterMap_le _ _
  have h2 : ((gh.ses.filterMap fun g => twoR g.pt).length : ℕ∞) ≤ gh.ses.length := by
    exact_mod_cast List.length_filterMap_le _ _
  exact add_le_add (h1.trans (domList_length c)) h2

/-- The bookkeeping invariant of the reduction's game. -/
def IB (qA : ℕ) (s : EState d π F G Ctx M × Rec G) : Prop :=
  csize s.1.1.1.1.1 ≤ (s.1.1.2.steps : ℕ∞) * (KW (d := d) qA : ℕ) ∧
    s.1.1.1.2.ses.length ≤ s.1.1.2.steps ∧
    ∀ L, s.2 = some L → (L.length : ℕ∞) ≤ (s.1.1.2.steps : ℕ∞) * ((KW (d := d) qA : ℕ) + 1)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] [Inhabited F] in
theorem IB_step {qA : ℕ} (s : EState d π F G Ctx M × Rec G) (z : EState d π F G Ctx M)
    (hI : IB qA s) (hz : StepF qA s.1 z) : IB qA (z, s.2) := by
  obtain ⟨h1, h2, h3⟩ := hI
  obtain ⟨e1, e2, e3⟩ := hz
  refine ⟨?_, ?_, fun L hL => ?_⟩
  · change csize z.1.1.1.1 ≤ (z.1.2.steps : ℕ∞) * _
    rw [e1]; push_cast
    calc csize z.1.1.1.1 ≤ csize s.1.1.1.1.1 + (KW (d := d) qA : ℕ) := e2
      _ ≤ (s.1.1.2.steps : ℕ∞) * (KW (d := d) qA : ℕ) + (KW (d := d) qA : ℕ) := add_le_add h1 le_rfl
      _ = _ := by ring
  · change z.1.1.2.ses.length ≤ z.1.2.steps
    rw [e1]
    rcases e3 with e | ⟨g, e⟩
    · rw [e]; omega
    · rw [e, List.length_append]; simp; omega
  · change (L.length : ℕ∞) ≤ (z.1.2.steps : ℕ∞) * _
    rw [e1]; push_cast
    refine (h3 L hL).trans ?_
    gcongr; exact le_self_add

/-- **Size growth of a run restricted to good queries.** -/
theorem size_run_le_good {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (good : ι → Prop) [DecidablePred good]
    (inv : σ → Prop) (size : σ → ℕ)
    (hsize : ∀ t, good t → ∀ s, inv s → ∀ z ∈ support ((impl t).run s),
      size z.2 ≤ size s + 1 ∧ inv z.2)
    {α : Type} (oa : OracleComp spec α) (hg : oa.IsQueryBoundP (fun t => ¬good t) 0) :
    ∀ (n : ℕ), oa.IsQueryBoundP (fun _ => True) n → ∀ s, inv s →
      ∀ z ∈ support ((simulateQ impl oa).run s), size z.2 ≤ size s + n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ s _ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Nat.le_add_right _ _
  | query_bind t k ih =>
    intro n hn s hs z hz
    rw [isQueryBoundP_query_bind_iff] at hn hg
    have ht : good t := by by_contra ht; simp [ht] at hg
    simp only [ht, not_true_eq_false, ite_false] at hg
    simp only [ite_true, not_true_eq_false, false_or] at hn
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨q, hq, hz⟩ := hz
    obtain ⟨h1, hi⟩ := hsize t ht s hs q hq
    have h2 := ih q.1 (hg.2 q.1) (n - 1) (hn.2 q.1) q.2 hi z hz
    omega

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F] in
theorem toCompB_total {qA : ℕ} (hA : A.Bounded qA) :
    A.toCompB.IsQueryBoundP (fun _ => True) (nR A qA + 1) := by
  classical
  rw [toCompB_eq]
  exact qb_bind (isQueryBoundP_bq_total A _) (fun p => restB_bound A hA p) (by omega)

omit [Inhabited F] in
theorem enterGen_supp (k : ℕ) (U : G) (slF : Slot d F G → Slot d F G) (m : M)
    (s : EState d π F G Ctx M × Rec G) (sl : Slot d F G) (hsl : s.1.1.1.1.2.slots[k]? = some sl) :
    ∀ z ∈ support (enterGen S h k U slF m s), ∃ w ∈ support (((HSpec d π F G Ctx M).randomOracle
      (.rho m (commitList sl.pub))).run s.1.1.1.1.1),
      z = ((sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).1,
        (((sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).2, ⟨s.1.1.2.badP, s.1.1.2.steps + 1⟩),
            s.1.2),
        some (recF h U s.1 (nextKeys s.1) (slF sl) w)) := by
  intro z hz
  unfold enterGen at hz
  rw [hsl] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, rfl⟩

/-- **The reduction's game keeps its bookkeeping.** -/
theorem implB_IB {qA : ℕ} (hA : A.Bounded qA) (U V : G) (k : ℕ)
    (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬StandQ (A := A) t)
    (s : EState d π F G Ctx M × Rec G) (hI : IB qA s) :
    ∀ z ∈ support ((implB S h hg A Q N U V k t).run s), IB qA z.2 ∧
      z.2.1.1.2.steps = s.1.1.2.steps + 1 := by
  have hlift : ∀ {α : Type} (m : StateT (EState d π F G Ctx M) ProbComp α),
      (∀ w ∈ support (m.run s.1), StepF qA s.1 w.2) →
      ∀ z ∈ support ((liftR m).run s), IB qA z.2 ∧ z.2.1.1.2.steps = s.1.1.2.steps + 1 :=
    fun m hm z hz => by
      rw [liftR_run, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨IB_step s w.2 hI (hm w hw), (hm w hw).1⟩
  rcases t with x | q | (_ | σ)
  · exact hlift _ (W_stepF S h hg A Q N hA _ ht s.1)
  · by_cases hq : ∃ m, q = .sign1 m
    · obtain ⟨m, rfl⟩ := hq
      intro z hz
      change z ∈ support (if EnterCond k s then enterGen S h k U id m s
        else (liftR (extImplW S h hg A Q N (.inr (.inl (.sign1 m))))).run s) at hz
      split_ifs at hz with hE
      · obtain ⟨-, -, -, hsl⟩ := hE
        obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp hsl
        obtain ⟨w, hw, rfl⟩ := enterGen_supp S h k U id m s sl hsl z hz
        obtain ⟨h1, h2, -⟩ := hI
        have hc1 := ro_csize _ _ w hw
        have hc2 := sign1Post_csize S h (nextKeys s.1) m sl s.1.1.1 w
        refine ⟨⟨?_, ?_, fun L hL => ?_⟩, rfl⟩
        · change csize (sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).2.1.1 ≤
            ((s.1.1.2.steps + 1 : ℕ) : ℕ∞) * _
          push_cast
          calc _ ≤ csize s.1.1.1.1.1 + 1 + 1 := hc2.trans (add_le_add hc1 le_rfl)
            _ ≤ (s.1.1.2.steps : ℕ∞) * (KW (d := d) qA : ℕ) + (KW (d := d) qA : ℕ) := by
                rw [add_assoc]; exact add_le_add h1
                  (by exact_mod_cast (show 1 + 1 ≤ KW (d := d) qA by unfold KW; omega))
            _ = _ := by ring
        · change (sign1Post S h (nextKeys s.1) m sl s.1.1.1 w).2.2.ses.length ≤ s.1.1.2.steps + 1
          simp [sign1Post]; omega
        · simp only [Option.some.injEq] at hL
          subst hL
          change (((cands w.2 s.1.1.1.2).map _).length : ℕ∞) ≤
            ((s.1.1.2.steps + 1 : ℕ) : ℕ∞) * _
          rw [List.length_map]
          refine (cands_length w.2 s.1.1.1.2).trans ?_
          push_cast
          have h2' : (s.1.1.1.2.ses.length : ℕ∞) ≤ s.1.1.2.steps := by exact_mod_cast h2
          calc csize w.2 + (s.1.1.1.2.ses.length : ℕ∞)
              ≤ csize s.1.1.1.1.1 + 1 + s.1.1.2.steps := add_le_add hc1 h2'
            _ ≤ (s.1.1.2.steps : ℕ∞) * (KW (d := d) qA : ℕ) + 1 + s.1.1.2.steps := by gcongr
            _ ≤ _ := by
                have : (1 : ℕ∞) ≤ (KW (d := d) qA : ℕ) + 1 := le_add_self
                calc (s.1.1.2.steps : ℕ∞) * (KW (d := d) qA : ℕ) + 1 + s.1.1.2.steps
                    = (s.1.1.2.steps : ℕ∞) * ((KW (d := d) qA : ℕ) + 1) + 1 := by ring
                  _ ≤ (s.1.1.2.steps : ℕ∞) * ((KW (d := d) qA : ℕ) + 1) +
                      ((KW (d := d) qA : ℕ) + 1) := add_le_add le_rfl this
                  _ = _ := by ring
      · exact hlift _ (W_stepF S h hg A Q N hA _ ht s.1) z hz
    · push Not at hq
      have e : implB S h hg A Q N U V k (.inr (.inl q)) =
          liftR (extImplW S h hg A Q N (.inr (.inl q))) := by
        cases q <;> first | exact absurd rfl (hq _) | rfl
      rw [e]
      exact hlift _ (W_stepF S h hg A Q N hA _ ht s.1)
  · exact hlift _ (W_stepF S h hg A Q N hA _ ht s.1)
  · intro z hz
    change z ∈ support (if s.1.1.1.1.2.ready then (fun z => (z.1, (z.2, s.2))) <$>
      extPrepU S h A Q N U V k σ s.1
      else (liftR (extImplW S h hg A Q N (.inr (.inr (.prep σ))))).run s) at hz
    split_ifs at hz
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have := extPrepU_stepF S h A Q N hA U V k σ s.1 w hw
      exact ⟨IB_step s w.2 hI this, this.1⟩
    · exact hlift _ (W_stepF S h hg A Q N hA _ ht s.1) z hz

/-- The cap on the recorded guesses. -/
def Lcap (qA : ℕ) : ℕ := (nR A qA + 1) * (KW (d := d) qA + 1)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [Module F G]
  [SampleableType F] [Inhabited F] in
theorem IB_init (qA : ℕ) :
    IB qA
        ((EState.init (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)),
        (none : Rec G)) := by
  classical
  refine ⟨?_, by simp [EState.init, PState.init, XState.init, Ghost.init],
    fun L hL => by simp at hL⟩
  change csize (∅ : (HSpec d π F G Ctx M).QueryCache) ≤ _
  rw [csize_empty]; exact bot_le

/-- **The reduction records at most `Lcap` guesses.** -/
theorem B_rec_le {qA : ℕ} (hA : A.Bounded qA) (U V : G) (k : ℕ) :
    ∀ z ∈ support ((simulateQ (implB S h hg A Q N U V k) A.toCompB).run (EState.init, none)),
      ∀ L, z.2.2 = some L → L.length ≤ Lcap A (d := d) qA := by
  intro z hz L hL
  have hI := simulateQ_run_inv_of_good (implB S h hg A Q N U V k) (fun t => ¬StandQ (A := A) t)
    (IB qA) (fun t ht s hs w hw => (implB_IB S h hg A Q N hA U V k t ht s hs w hw).1)
    A.toCompB (toCompB_noStand A) _ (IB_init qA) z hz
  have hsteps := size_run_le_good (implB S h hg A Q N U V k) (fun t => ¬StandQ (A := A) t)
    (IB qA) (fun s => s.1.1.2.steps) (fun t ht s hs w hw => by
      obtain ⟨h1, h2⟩ := implB_IB S h hg A Q N hA U V k t ht s hs w hw
      exact ⟨le_of_eq h2, h1⟩)
    A.toCompB (toCompB_noStand A) _ (toCompB_total A hA) (EState.init, none) (IB_init qA) z hz
  have h3 := hI.2.2 L hL
  have : (z.2.1.1.2.steps : ℕ∞) ≤ (nR A qA + 1 : ℕ) := by
    exact_mod_cast (by simpa [EState.init, PState.init] using hsteps)
  have h4 : (L.length : ℕ∞) ≤ ((nR A qA + 1 : ℕ) : ℕ∞) * ((KW (d := d) qA : ℕ) + 1) :=
    h3.trans (by gcongr)
  unfold Lcap
  exact_mod_cast h4

/-! ## The CDH adversary -/

/-- **The CDH adversary for session `k`**: run the reduction's game, output a uniformly chosen
recorded guess. -/
noncomputable def cdhAdv (qA k : ℕ) : DiffieHellman.CDHAdversary F G := fun _ U V => do
  let z ← (simulateQ (implB S h hg A Q N U V k) A.toCompB).run (EState.init, none)
  let i ← ($ᵗ (Fin (Lcap A (d := d) qA + 1)) : ProbComp _)
  pure ((z.2.2.getD []).getD i 0)

omit [DecidableEq G] in
theorem pick_le (L : List G) (y : G) (n : ℕ) (hy : y ∈ L) (hL : L.length ≤ n) :
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Pr{let i ← ($ᵗ (Fin (n + 1)) : ProbComp _)}[L.getD i 0 = y] := by
  classical
  classical
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  have hj' : j < n + 1 := by omega
  have h1 : 1 ≤ (Finset.univ.filter (fun i : Fin (n + 1) => L.getD i 0 = y)).card := by
    refine Finset.card_pos.mpr ⟨⟨j, hj'⟩, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjy]
  rw [← one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast h1) _

/-- **A collision at session `k` gives a CDH solver.** -/
theorem colK_le_cdh {qA : ℕ} (hA : A.Bounded qA) (k : ℕ) :
    Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[ColK k z.2] ≤
      ((Lcap A (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
        Pr{let x ← (DiffieHellman.cdhExperiment S.g (cdhAdv S h hg A Q N qA k))}[x = true] := by
  set r := Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[ColK k z.2]
  set c : ℝ≥0∞ := ((Lcap A (d := d) qA + 1 : ℕ) : ℝ≥0∞)
  have hc0 : c ≠ 0 := by simp [c]
  have hct : c ≠ ⊤ := by simp [c]
  suffices key : r * c⁻¹ ≤ Pr{let x ← (DiffieHellman.cdhExperiment S.g
      (cdhAdv S h hg A Q N qA k))}[x = true] by
    calc r = r * c⁻¹ * c := by rw [mul_assoc, ENNReal.inv_mul_cancel hc0 hct, mul_one]
      _ ≤ _ := by rw [mul_comm c]; exact mul_le_mul' key le_rfl
  unfold DiffieHellman.cdhExperiment
  refine le_prEvent_bind_of_forall_le _ (prEvent_true_eq_one _) _ _ fun a =>
    le_prEvent_bind_of_forall_le _ (prEvent_true_eq_one _) _ _ fun b => ?_
  simp only [cdhAdv, bind_assoc, pure_bind]
  refine mul_le_prEvent_bind_of_forall _ _
    (fun z => EvR S a b z.2 ∧ ∀ L, z.2.2 = some L → L.length ≤ Lcap A (d := d) qA) _ ?_ ?_
  · -- the collision probability is at most that of recording the answer
    calc r = Pr{let z ← (simulateQ (implA S h hg A Q N a b k) A.toCompB).run (EState.init, none)}[
          ColK k z.2.1] := W_eq_A S h hg A Q N a b k
      _ ≤ Pr{let z ← (simulateQ (implA S h hg A Q N a b k) A.toCompB).run (EState.init, none)}[
          EvR S a b z.2] := A_col_le S h hg A Q N hA a b k
      _ = Pr{let z ← ((simulateQ (implB S h hg A Q N (a • S.g) (b • S.g) k) A.toCompB).run
          (EState.init, none))}[EvR S a b z.2] := A_eq_B S h hg A Q N a b k
      _ ≤ _ := prEvent_mono_of_support _ _ _ fun z hz hev =>
          ⟨hev, B_rec_le S h hg A Q N hA _ _ k z hz⟩
  · rintro z ⟨hev, hlen⟩
    cases hz2 : z.2.2 with
    | none => simp [EvR, hz2] at hev
    | some L =>
      have hy : (a * b) • S.g ∈ L := by simpa [EvR, hz2] using hev
      have := pick_le L ((a * b) • S.g) (Lcap A (d := d) qA) hy (hlen L hz2)
      simp only [Option.getD_some]
      refine this.trans (le_of_eq ?_)
      simp

/-! ## A programming collision is a collision at some session -/

/-- The collision flag is witnessed by a session, and there are at most as many sessions as
steps. -/
def IW (st : EState d π F G Ctx M) : Prop :=
  (st.1.1.2.bad = true → ∃ g ∈ st.1.1.2.ses, g.prog = false) ∧ st.1.1.2.ses.length ≤ st.1.2.steps

theorem W_IW {qA : ℕ} (hA : A.Bounded qA) (t : (SpecB d π F G Ctx M A.St).Domain)
    (ht : ¬StandQ (A := A) t) (st : EState d π F G Ctx M) (hI : IW st) :
    ∀ z ∈ support ((extImplW S h hg A Q N t).run st), IW z.2 := by
  obtain ⟨hbad, hlen⟩ := hI
  intro z hz
  obtain ⟨hst, -, hses⟩ := W_stepF S h hg A Q N hA t ht st z hz
  have hlen' : z.2.1.1.2.ses.length ≤ z.2.1.2.steps := by
    rw [hst]
    rcases hses with e | ⟨g, e⟩
    · rw [e]; omega
    · rw [e, List.length_append]; simp; omega
  refine ⟨?_, hlen'⟩
  by_cases hsg : ∃ m, t = .inr (.inl (.sign1 m))
  · obtain ⟨m, rfl⟩ := hsg
    change z ∈ support (do
      let w ← (sign1K S h (nextKeys st) m).run st.1.1
      pure (w.1, ((w.2, (⟨st.1.2.badP, st.1.2.steps + 1⟩ : Aux)), st.2))) at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases sign1K_cases S h _ m _ w hw with e | ⟨sl, w0, -, -, -, rfl⟩
    · intro hb
      change w.2.2.bad = true at hb
      rw [e] at hb ⊢
      exact hbad hb
    · intro hb
      change (st.1.1.2.bad || _) = true at hb
      simp only [Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · obtain ⟨g, hg, hgp⟩ := hbad hb
        exact ⟨g, List.mem_append_left _ hg, hgp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [hb]⟩
  · push Not at hsg
    have hg : z.2.1.1.2 = st.1.1.2 := by
      by_cases hp : ∃ σ, t = .inr (.inr (.prep σ)) ∧ st.1.1.1.2.ready = true
      · obtain ⟨σ, rfl, hr⟩ := hp
        change z ∈ support ((extImplK0 S h hg A Q N (.inr (.inr (.prep σ)))).run st) at hz
        rw [extImplK0_prep_run, ite_eq_left hr, extPrep0_eq_F] at hz
        exact (extPrepF_frame S h A Q N _ σ st z hz).1
      · push Not at hp
        exact (W_XF S h hg A Q N t ht hsg st (fun σ e => by simpa using hp σ e) z hz).1
    rw [hg]; exact hbad

/-- **A programming collision is a collision at one of the first `nR + 1` sessions.** -/
theorem bad_le_sum {qA : ℕ} (hA : A.Bounded qA) :
    Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.2.1.1.2.bad = true] ≤
      ∑ k ∈ Finset.range (nR A qA + 1),
        Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[ColK k z.2] := by
  generalize hWdef : (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init = W
  have hex : Pr{let z ← W}[∃ k ∈ Finset.range (nR A qA + 1), ColK k z.2] ≤
      ∑ k ∈ Finset.range (nR A qA + 1), Pr{let z ← W}[ColK k z.2] :=
    prEvent_exists_finset_le _ W (fun k z => ColK k z.2)
  refine le_trans (prEvent_mono_of_support W _ _ ?_) hex
  intro z hz hb
  rw [← hWdef] at hz
  have hI := simulateQ_run_inv_of_good (extImplW S h hg A Q N) (fun t => ¬StandQ (A := A) t) IW
    (fun t ht st hs w hw => W_IW S h hg A Q N hA t ht st hs w hw) A.toCompB (toCompB_noStand A)
    EState.init ⟨fun h' => by simp [EState.init, PState.init, XState.init, Ghost.init] at h',
      by simp [EState.init, PState.init, XState.init, Ghost.init]⟩ z hz
  have hsteps := size_run_le_good (extImplW S h hg A Q N) (fun t => ¬StandQ (A := A) t)
    (fun _ => True) (fun st => st.1.2.steps) (fun t ht st _ w hw =>
      ⟨le_of_eq (W_stepF S h hg A Q N hA t ht st w hw).1, trivial⟩)
    A.toCompB (toCompB_noStand A) _ (toCompB_total A hA) EState.init trivial z hz
  obtain ⟨g, hg, hgp⟩ := hI.1 hb
  obtain ⟨i, hi, hig⟩ := List.getElem_of_mem hg
  refine ⟨i, Finset.mem_range.mpr ?_, g, by rw [List.getElem?_eq_getElem hi, hig], hgp⟩
  have := hI.2
  simp [EState.init, PState.init] at hsteps
  omega

/-- **The programming-collision term is bounded by CDH.** -/
theorem bad_le_cdh {qA : ℕ} (hA : A.Bounded qA) :
    Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.2.1.1.2.bad = true] ≤
      ∑ k ∈ Finset.range (nR A qA + 1), ((Lcap A (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
        Pr{let x ← (DiffieHellman.cdhExperiment S.g (cdhAdv S h hg A Q N qA k))}[x = true] :=
  (bad_le_sum S h hg A Q N hA).trans (Finset.sum_le_sum fun k _ => colK_le_cdh S h hg A Q N hA k)

end Frost.ROM.Interactive
