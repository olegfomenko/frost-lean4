import Frost.Fig5.G1G2

/-!
  # FROST-Interactive, exact Fig. 5: G1 runs as G2 after the fill

  `implG1_preserves`, `intertwines12`, and `g2_eq_g1_fill`: an event of G2's run from the start
  has the probability of the event after G1's run followed by `fill12`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  [SampleableType F] (sh : Fin n → F) (Y : G)

/-- G1's handler `implG1` preserves the invariant `Inv12`, on every request (the lemmas `inv12_*`
of `Frost.Fig5.G1G2`). -/
theorem implG1_preserves :
    QueryImpl.PreservesInv (implG1 S e (NB := NB) (π := π) (M := M) sh Y) Inv12 := by
  intro t s hs z hz
  rcases t with (x | q) | mR
  · exact inv12_hash S e sh Y s hs x z hz
  · cases q with
    | prep1 i => exact inv12_prep1 S e sh Y s hs i z hz
    | prep2 i Ks => exact inv12_prep2 S e sh Y s hs i Ks z hz
    | prep3 i LJ => exact inv12_prep3 S e sh Y s hs i LJ z hz
    | sign1 i m B => exact inv12_sign1 S e sh Y s hs i m B z hz
    | sign2 i j ρs => exact inv12_sign2 S e sh Y s hs i j ρs z hz
    | setOff Δ δ => exact inv12_setOff S e sh Y s hs Δ δ z hz
  · exact inv12_fin S e sh Y s hs mR z hz

theorem intertwines12 [Finite F] (hπ : 0 < π) :
    QueryImpl.IntertwinesOn Inv12 fill12 (implG1 S e (NB := NB) (π := π) (M := M) sh Y)
      (impl2 S e NB sh Y) := by
  have := Fintype.ofFinite F
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t s hs => ?_
  rcases t with (x | q) | mR
  · exact step12_of_exact _ _ s fun g => exact_hash S e sh Y s g x
  · cases q with
    | prep1 i => exact step12_prep1 S e sh Y hπ s hs i
    | prep2 i Ks => exact step12_prep2 S e sh Y s hs i Ks
    | prep3 i LJ => exact step12_of_exact _ _ s fun g => exact_prep3 S e sh Y s hs g i LJ
    | sign1 i m B => exact step12_of_exact _ _ s fun g => exact_sign1 S e sh Y s hs g i m B
    | sign2 i j ρs => exact step12_of_exact _ _ s fun g => exact_sign2 S e sh Y s hs g i j ρs
    | setOff Δ δ => exact step12_of_exact _ _ s fun g => exact_setOff S e sh Y s g Δ δ
  · exact step12_of_exact _ _ s fun g => exact_fin S e sh Y s g mR

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [SampleableType F] in
/-- The invariant `Inv12` holds at G1's initial state with the empty cache. -/
theorem inv12_init : Inv12 ((St1.init, ∅) : St1 n π NB F G M × C1 n π NB F G M) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun i p hp => by simp [St1.init] at hp,
    fun i p hp => by simp [St1.init] at hp, fun i sl hsl => by simp [St1.init] at hsl,
    fun i sl hsl => by simp [St1.init] at hsl⟩

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem fill12_init :
    fill12 ((St1.init, ∅) : St1 n π NB F G M × C1 n π NB F G M) =
      (fun _ => ((St5.init, ∅, []) : S2 n π F G M)) <$>
          ($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) := by
  unfold fill12
  congr 1

/-- **G2's run is G1's run followed by the fill.** -/
theorem g2_eq_g1_fill [Finite F] (hπ : 0 < π) {α : Type} (oa : OracleComp (SF5 n π F G M) α)
    (P : α × S2 n π F G M → Prop) :
    Pr{let z ← (simulateQ (impl2 S e NB sh Y) oa).run (St5.init, ∅, [])}[P z] =
      Pr{let z ← (simulateQ (implG1 S e (NB := NB) sh Y) oa).run (St1.init, ∅);
          let s' ← fill12 z.2}[P (z.1, s')] := by
  have := Fintype.ofFinite F
  classical
  have h := (intertwines12 S e (NB := NB) sh Y hπ).evalDist_simulateQ_run
    (implG1_preserves S e (NB := NB) sh Y) oa
    (St1.init, ∅) inv12_init (γ := Bool) (fun a s' => (pure (decide (P (a, s'))) : ProbComp Bool))
  rw [fill12_init] at h
  simp only [bind_map_left] at h
  have h2 : 𝒟[($ᵗ (Fin n → Fin π → Sec F) : ProbComp _) >>= fun _ =>
      (simulateQ (impl2 S e NB sh Y) oa).run (St5.init, ∅, []) >>= fun z =>
        (pure (decide (P z)) : ProbComp Bool)] =
      𝒟[(simulateQ (impl2 S e NB sh Y) oa).run (St5.init, ∅, []) >>= fun z =>
        (pure (decide (P z)) : ProbComp Bool)] :=
    (Frost.Plain.PedPoP.bind_const_evalDistEq' _ _).evalDist_eq
  rw [h2] at h
  have hE := (EvalDistEq.of_evalDist_eq h).prEvent_eq (fun b => b = true)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    decide_eq_true_eq] at hE ⊢
  exact hE.symm

end Frost.Fig5
