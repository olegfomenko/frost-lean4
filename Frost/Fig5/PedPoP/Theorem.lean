import Frost.Fig5.PedPoP.Hop

/-!
  # FROST-Interactive (exact Figs. 4–5) with PedPoP key generation is unforgeable under OMDL
  (ROM), any threshold

  `frostFig5PedPoP_omdl`: `n` participants, threshold `d + 1`, the `d` corrupted participants `e`,
  an honest participant `h`, `π ≥ 1` tuples per batch. Let the PedPoP forger `A` make at most `q₁`
  hash queries in KeyGen round 1, `q₂` in round 2, and `q_M` hash queries and `q_S` requests to the
  honest participants afterwards. Let `Q = q₁ + d + q₂ + q_M` be the seed length and `N` the
  number of reruns. Let `ε` be its success probability in `ppGame5` minus the extraction loss
  `d Q (1/(N+1) + N/|F|)` and minus `badHop n π q_H q_O |F|`, with `q_H = q₁ (1 + d N) + q₂ + q_M`
  and `q_O = q_S + 1`, and let `q = q5 n π q_H q_O`. Then the named OMDL adversary
  `cached (red5 S e (toB5 S e h A Q N))` computes all `Lc5 n π q_O + 1` discrete logarithms with
  at most `Lc5 n π q_O` oracle queries with probability at least
  `ε (ε / q - 1/|F|) - (2q)² / |F| - q / |F|`.

  The chain: `ppGame5` is the PedPoP game with the batch secrets from a uniform list
  (`ppGame5_list`); it is at most the reduction's trusted-dealer list game plus the extraction
  loss (`ppGame_le`); the list game is the trusted-dealer game `realGame5` (`realGame5_L`); then
  `frostFig5_omdl`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}

/-- **FROST-Interactive (exact Figs. 4–5) with PedPoP key generation is unforgeable under OMDL**
in the random-oracle model, for any threshold, under the strong win condition. -/
theorem frostFig5PedPoP_omdl [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
    [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
    (h : Fin n) (hh : h ∉ corrSet e) (hinj : Function.Injective (· • S.g : F → G)) (hπ : 0 < π)
    (A : PPForger5 n d π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS) (N : ℕ) :
    let Q := q₁ + d + q₂ + qM
    let qH := q₁ * (1 + d * N) + q₂ + qM
    let qO := qS + 1
    let ε := Pr{let b ← ppGame5 S e A}[b = true] -
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) -
        badHop n π qH qO (Fintype.card F)
    ε * (ε / (q5 n π qH qO : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * q5 n π qH qO : ℕ) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ -
        (q5 n π qH qO : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (Lc5 n π qO) (cached (red5 S e (NB := qO + 1) (toB5 S e h A Q N)))}[
        b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  intro Q qH qO ε
  have hHB : ∀ (τ : (toB5 S e h A Q N).Tape) cs Y Ys,
      ((toB5 S e h A Q N).main τ cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH :=
    fun τ cs Y _ => bMain_hash_bound hA Q N τ cs Y
  have hOB : ∀ (τ : (toB5 S e h A Q N).Tape) cs Y Ys,
      ((toB5 S e h A Q N).main τ cs Y Ys).IsQueryBoundP (fun t => t.isRight = true) qO :=
    fun τ cs Y _ => bMain_sign_bound hA Q N τ cs Y
  have hB := frostFig5_omdl S e (toB5 S e h A Q N) hHB hOB hinj hπ
  have hpp := ppGame_le S e h hπ hA hh Q N qO le_rfl (Nat.le_succ qS)
  have hL := realGame5_L S e hπ (toB5 S e h A Q N) hOB qO le_rfl
  rw [← hL] at hpp
  have hle : ε ≤ Pr{let b ← realGame5 S e (toB5 S e h A Q N)}[b = true] -
      badHop n π qH qO (Fintype.card F) :=
    tsub_le_tsub_right (tsub_le_iff_right.2 hpp) _
  refine le_trans ?_ hB
  exact tsub_le_tsub_right (tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _) _

end Frost.Fig5.PedPoP
