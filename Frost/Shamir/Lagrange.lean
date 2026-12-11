import Frost.Shamir.Poly

/-!
  # Lagrange coefficients at zero and Shamir reconstruction

  The paper (§4) writes `λᵢ = ∏_{j ≠ i} pⱼ / (pⱼ - pᵢ)` for the Lagrange coefficient that
  interpolates a set of participant identifiers at `0`. With it, any `t` shares of a
  degree-`< t` polynomial reconstruct the secret `f(0)` (Shamir, §2.1).

  Checked claims:

  * `eval_basis_zero`: Mathlib's Lagrange basis polynomial evaluated at `0` is `lagrangeAtZero`.
  * `sum_lagrangeAtZero_mul_evalCoeffs`: any `t` or more shares on distinct points reconstruct
    the value at `0`.
  * `sum_lagrangeAtZero_mul_pow`: the coefficients reproduce the monomials, so they also
    interpolate in any module (used for interpolation "in the exponent").
-/

namespace Frost

open Polynomial Finset

variable {F : Type*} [Field F] {t : ℕ} {ι : Type*} [DecidableEq ι]

/-- The Lagrange coefficient `λᵢ = ∏_{j ∈ S, j ≠ i} pt j / (pt j - pt i)` for interpolating at
`0` over the participant set `S` (KG20 §4). -/
def lagrangeAtZero (S : Finset ι) (pt : ι → F) (i : ι) : F :=
  ∏ j ∈ S.erase i, pt j / (pt j - pt i)

/-- The Lagrange basis polynomial for node `i` over `S`, evaluated at `0`, is
`lagrangeAtZero S pt i`. -/
theorem eval_basis_zero (S : Finset ι) (pt : ι → F) (i : ι) :
    (Lagrange.basis S pt i).eval 0 = lagrangeAtZero S pt i := by
  rw [Lagrange.basis, eval_prod, lagrangeAtZero]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv,
    ← neg_sub (pt j) (pt i), inv_neg]
  ring

/-- **Shamir reconstruction.** For a coefficient vector `a` of length `t` and a set `S` of at
least `t` participants with distinct points, `∑_{i ∈ S} λᵢ · f(pt i) = f(0)`. -/
theorem sum_lagrangeAtZero_mul_evalCoeffs {S : Finset ι} {pt : ι → F} (hinj : Set.InjOn pt S)
    (hcard : t ≤ S.card) (a : Fin t → F) :
    ∑ i ∈ S, lagrangeAtZero S pt i * evalCoeffs a (pt i) = evalCoeffs a 0 := by
  have hdeg : (toPoly a).degree < S.card :=
    lt_of_lt_of_le (degree_toPoly_lt a) (by exact_mod_cast hcard)
  have h := congrArg (eval 0) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_toPoly] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_basis_zero, eval_toPoly, mul_comm]

/-- The Lagrange coefficients at `0` reproduce every monomial of degree below `t`:
`∑_{i ∈ S} λᵢ · (pt i) ^ k = 0 ^ k` for `k < t ≤ |S|`. -/
theorem sum_lagrangeAtZero_mul_pow {S : Finset ι} {pt : ι → F} (hinj : Set.InjOn pt S)
    (hcard : t ≤ S.card) (k : Fin t) :
    ∑ i ∈ S, lagrangeAtZero S pt i * pt i ^ (k : ℕ) = (0 : F) ^ (k : ℕ) := by
  have h := sum_lagrangeAtZero_mul_evalCoeffs hinj hcard (Pi.single k 1)
  have hev : ∀ x : F, evalCoeffs (Pi.single k (1 : F)) x = x ^ (k : ℕ) := by
    intro x
    unfold evalCoeffs
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simpa only [hev] using h

end Frost
