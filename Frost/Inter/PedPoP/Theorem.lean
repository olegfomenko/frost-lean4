import Frost.Inter.PedPoP.Hop

/-!
  # FROST-Interactive with PedPoP key generation is unforgeable under OMDL (ROM), any threshold

  `frostInterPedPoP_omdl`: `n` participants, threshold `d + 1`, the `d` corrupted participants
  `e`, an honest participant `h`. Let the PedPoP forger `A` make at most `q₁` hash queries in
  KeyGen round 1, `q₂` in round 2, and `q_M` hash queries and `q_S` requests to the honest
  participants afterwards. Let `ε` be its success probability (strong win condition) minus the
  extraction loss `d Q (1/(N+1) + N/|F|)`, where `Q = q₁ + d + q₂ + q_M` is the seed length and `N`
  the number of reruns, and `q = q₁ (1 + d N) + q₂ + q_M + 2n (q_S + 1) + 1`. Then the named OMDL
  adversary `cached (redI S e (toB S e h A Q N))` computes all `2nK + 1` discrete logarithms with
  at most `2nK` oracle queries, with probability at least `ε (ε / q - 1/|F|) - (2q)² / |F|`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Inter.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-- **FROST-Interactive with PedPoP key generation is unforgeable under OMDL** in the
random-oracle model, for any threshold, under the strong win condition. -/
theorem frostInterPedPoP_omdl [DecidableEq F] [DecidableEq G] [DecidableEq M] [SampleableType F]
    [Fintype F] [Finite G] [Finite M] [Inhabited M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
    (h : Fin n) (hh : h ∉ corrSet e) (hinj : Function.Injective (· • S.g : F → G))
    (A : PPForger n d π F G M) {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS) (N : ℕ) :
    let Q := q₁ + d + q₂ + qM
    let q := q₁ * (1 + d * N) + q₂ + qM + 2 * n * (qS + 1) + 1
    let ε := Pr{let b ← ppGame (K := K) S e A}[b = true] -
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹))
    ε * (ε / (q : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
        ((2 * (q : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redI S e (toB S e h A Q N)))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  intro Q q ε
  have hB := frostInter_omdl (K := K) S e hinj (toB S e h A Q N)
    (qH := q₁ * (1 + d * N) + q₂ + qM) (qO := qS + 1)
    (fun τ cs Y _ => bMain_hash_bound hA Q N τ cs Y)
    (fun τ cs Y _ => bMain_sign_bound hA Q N τ cs Y)
  have hle : ε ≤ Pr{let b ← realGameI (K := K) S e (toB S e h A Q N)}[b = true] :=
    tsub_le_iff_right.2 (ppGame_le S e h hA hh Q N le_rfl)
  refine le_trans ?_ hB
  exact tsub_le_tsub_right (mul_le_mul' hle (tsub_le_tsub_right
    (ENNReal.div_le_div_right hle _) _)) _

end Frost.Inter.PedPoP
