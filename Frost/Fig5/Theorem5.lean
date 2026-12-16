import Frost.Fig5.Hazard5

/-!
  # FROST-Interactive, exact Fig. 5: the hop, over the key and the tape

  `realGame5_le`: the exact game's success probability is at most G1's eager acceptance
  probability plus `badHop`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- An additive bound under a common draw, with the bad part bounded uniformly. -/
theorem bind_le_add {α : Type} (X : ProbComp α) (A B C : α → ProbComp Prop) (c : ℝ≥0∞)
    (h : ∀ x, prEvent (A x) ≤ prEvent (B x) + prEvent (C x))
    (hc : ∀ x, prEvent (C x) ≤ c) :
    prEvent (X >>= A) ≤ prEvent (X >>= B) + c := by
  have h1 := prEvent_bind_le_add_of_forall_le X A B C (fun b => b) (fun b => b) (fun b => b)
    (fun x => by simpa using h x)
  have h2 := prEvent_bind_le_of_forall_le_of_support X C (fun b => b) (ε := c)
    (fun x _ => by simpa using hc x)
  simp only [id_map'] at h1 h2
  exact h1.trans (add_le_add le_rfl h2)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem bind_le_add' {α : Type} (X : ProbComp α) (A B C : α → ProbComp Prop)
    (h : ∀ x, prEvent (A x) ≤ prEvent (B x) + prEvent (C x)) :
    prEvent (X >>= A) ≤ prEvent (X >>= B) + prEvent (X >>= C) := by
  have h1 := prEvent_bind_le_add_of_forall_le X A B C (fun b => b) (fun b => b) (fun b => b)
    (fun x => by simpa using h x)
  simpa using h1

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem bind_le_const {α : Type} (X : ProbComp α) (C : α → ProbComp Prop) (c : ℝ≥0∞)
    (hc : ∀ x, prEvent (C x) ≤ c) : prEvent (X >>= C) ≤ c := by
  have h2 := prEvent_bind_le_of_forall_le_of_support X C (fun b => b) (ε := c)
    (fun x _ => by simpa using hc x)
  simpa using h2

variable [SampleableType F] [Fintype F] [Fintype G] [Fintype M] (A : Forger5 n π F G M) {qH qO : ℕ}
  (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
  (hO : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO)

include hH hO in
/-- **The hop**: the exact game is at most the hybrid G1 plus `badHop`. -/
theorem realGame5_le (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π) (hNB : qO < NB) :
    Pr{let b ← realGame5 S e A}[b = true] ≤
      Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π NB F G M → F) : ProbComp _)}[
          Plain.Acc (oaS1 S e (NB := NB) A s) tgt1 (Win1 S) H] +
        badHop n π qH qO (Fintype.card F) := by
  rw [realGame5_eq, g1_eq]
  have key : Pr{let y ← ($ᵗ (Fin (d + 1) → F) : ProbComp _) >>= fun f => A.gen >>= fun ω =>
        (simulateQ (impl0 S e (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
          (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St5.init, ∅) >>= fun z =>
          (pure (Win5 S (res5 (f 0 • S.g) S.g z) z.1.2) : ProbComp Prop)}[y] ≤
      Pr{let y ← ($ᵗ (Fin (d + 1) → F) : ProbComp _) >>= fun f => A.gen >>= fun ω =>
        (simulateQ (implG1 S e (NB := NB) (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
          (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St1.init, ∅) >>= fun z =>
          (pure (Win1 S (res1 (f 0 • S.g) S.g z) z.1.2) : ProbComp Prop)}[y] +
        badHop n π qH qO (Fintype.card F) := by
    refine bind_le_add _ _ _ (fun f => A.gen >>= fun ω =>
      (simulateQ (implG1 S e (NB := NB) (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))
        (oaF S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g))).run (St1.init, ∅) >>= fun z =>
        fill12 z.2 >>= fun s' =>
          (pure (bad2 S NB s') : ProbComp Prop)) _ (fun f => ?_) (fun f => ?_)
    · refine bind_le_add' A.gen _ _ _ fun ω => ?_
      have h := hop_inner S e (NB := NB) hπ A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h ⊢
      exact h
    · refine bind_le_const A.gen _ _ fun ω => ?_
      have h := bad_inner S e (NB := NB) (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) A hH hO
        (by assumption) hπ hNB ω
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h ⊢
      exact h
  simp only [map_eq_bind_pure_comp, Function.comp_def] at key ⊢
  exact key

omit [Fintype G] [Fintype M] in
include hH hO in
/-- **FROST-Interactive (exact Figs. 4–5) is unforgeable under OMDL in the random-oracle model**,
for any threshold `d + 1 ≤ n` with the `d` corrupted participants `e` and a trusted dealer, under
the strong win condition `Win5`. For a forger making at most `q_H` hash queries and `q_O`
requests, with success probability `ε` in `realGame5`, `π ≥ 1` tuples per batch, and
`q = q5 n π q_H q_O`, the named OMDL adversary `cached (red5 S e A)` (hybrid with
`NB = q_O + 1` batches per participant) computes all `Lc5 n π q_O + 1` discrete logarithms with
at most `Lc5 n π q_O` oracle queries with probability at least
`ε' (ε' / q - 1/|F|) - (2q)² / |F| - q / |F|`, where `ε' = ε - badHop n π q_H q_O |F|`. -/
theorem frostFig5_omdl [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (hπ : 0 < π) :
    (Pr{let b ← realGame5 S e A}[b = true] - badHop n π qH qO (Fintype.card F)) *
        ((Pr{let b ← realGame5 S e A}[b = true] - badHop n π qH qO (Fintype.card F)) /
            (q5 n π qH qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
      (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := qO + 1) A))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  have hle := realGame5_le S e (NB := qO + 1) A hH hO hinj hπ (Nat.lt_succ_self qO)
  have hg1 := g1_omdl S e (NB := qO + 1) A hH hO hinj
  set ε1 := Pr{let s ← secS1 A; let H ← ($ᵗ (D1 n π (qO + 1) F G M → F) : ProbComp _)}[
    Plain.Acc (oaS1 S e (NB := qO + 1) A s) tgt1 (Win1 S) H] with hε1
  have hmono : Pr{let b ← realGame5 S e A}[b = true] - badHop n π qH qO (Fintype.card F) ≤ ε1 :=
    tsub_le_iff_right.mpr (by rw [add_comm]; exact hle.trans (le_of_eq (add_comm _ _)))
  refine le_trans ?_ hg1
  gcongr

end Frost.Fig5
