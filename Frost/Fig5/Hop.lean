import Frost.Fig5.G1G2Run

/-!
  # FROST-Interactive, exact Fig. 5: the hop from G0 to G1

  `hop_inner`: for every key and tape, G0's success probability is at most G1's plus the
  probability that the fill of G1's final state is `bad2`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  [SampleableType F]

omit [DecidableEq F] [DecidableEq M] [SampleableType F] in
theorem win5_fill (Y : G) (z : ((M × G × F) × F) × (St1 n π NB F G M × C1 n π NB F G M))
    (g : Fin n → Fin π → Sec F) :
    Win5 S (res5 Y S.g (z.1, f2 S (h12 z.2 g))) z.1.2 ↔ Win1 S (res1 Y S.g z) z.1.2 := by
  simp only [Win5, Win1, res5, res1, f2, h12, toSt5, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, h2⟩
    exact h1 _ ⟨q, hq, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] [SampleableType F] in
theorem prEvent_drop2 {α β : Type} (A : ProbComp α) (B : α → ProbComp β) (P : α → Prop) :
    Pr{let z ← A; let _s ← B z}[P z] = Pr{let z ← A}[P z] := by
  have e1 : (do let z ← A; let _s ← B z; pure (P z) : ProbComp Prop) =ᵈ
      (do let z ← A; pure (P z)) :=
    EvalDistEq.bind_right _ fun z => Frost.Plain.PedPoP.bind_const_evalDistEq' (B z) (pure (P z))
  have := e1.prEvent_eq (fun b => b)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at this ⊢
  exact this

/-- **The hop, for a fixed key and tape.** -/
theorem hop_inner [Finite F] (hπ : 0 < π) (A : Forger5 n π F G M) (ω : A.Tape)
    (sh : Fin n → F) (Y : G) :
    Pr{let z ← (simulateQ (impl0 S e sh Y) (oaF S e A ω sh Y)).run (St5.init, ∅)}[
        Win5 S (res5 Y S.g z) z.1.2] ≤
      Pr{let z ← (simulateQ (implG1 S e (NB := NB) sh Y) (oaF S e A ω sh Y)).run (St1.init, ∅)}[
          Win1 S (res1 Y S.g z) z.1.2] +
        Pr{let z ← (simulateQ (implG1 S e (NB := NB) sh Y) (oaF S e A ω sh Y)).run (St1.init, ∅);
           let s' ← fill12 z.2}[bad2 S NB s'] := by
  have := Fintype.ofFinite F
  refine (g0_le_g2 S e NB sh Y (oaF S e A ω sh Y) (fun z => Win5 S (res5 Y S.g z) z.1.2)).trans ?_
  rw [g2_eq_g1_fill S e sh Y hπ (oaF S e A ω sh Y)
    (fun w => Win5 S (res5 Y S.g (w.1, f2 S w.2)) w.1.2 ∨ bad2 S NB w.2)]
  rw [← prEvent_drop2 _ (fun z => fill12 z.2)]
  set A1 := (simulateQ (implG1 S e (NB := NB) sh Y) (oaF S e A ω sh Y)).run (St1.init, ∅) with hA1
  have key : Pr{let w ← A1 >>= fun z => (fun s' => (z, s')) <$> fill12 z.2}[
        Win5 S (res5 Y S.g (w.1.1, f2 S w.2)) w.1.1.2 ∨ bad2 S NB w.2] ≤
      Pr{let w ← A1 >>= fun z => (fun s' => (z, s')) <$> fill12 z.2}[
          Win1 S (res1 Y S.g w.1) w.1.1.2] +
      Pr{let w ← A1 >>= fun z => (fun s' => (z, s')) <$> fill12 z.2}[bad2 S NB w.2] := by
    refine prEvent_bind_le_add_of_forall_le (m := ProbComp) _ _ _ _ _ _ _ fun z => ?_
    rw [prEvent_map, prEvent_map, prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ (fun s' => Win1 S (res1 Y S.g z) z.1.2 ∨
      bad2 S NB s') fun s' hs' h => ?_) (prEvent_or_le _ _ _)
    unfold fill12 at hs'
    rw [support_map, Set.mem_image] at hs'
    obtain ⟨g, -, rfl⟩ := hs'
    simp only at h
    rcases h with h | h
    · exact Or.inl ((win5_fill S Y z g).mp h)
    · exact Or.inr h
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at key ⊢
  exact key

end Frost.Fig5
