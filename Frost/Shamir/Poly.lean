import Mathlib.LinearAlgebra.Lagrange

/-!
  # Polynomials as coefficient vectors

  FROST (Komlo–Goldberg, SAC 2020, Fig. 1, Round 1 step 1) has every participant sample `t`
  coefficients `a_0, …, a_{t-1}` and use them as a polynomial `f(x) = ∑ a_j x^j` of degree
  at most `t - 1`. We keep the paper's representation, a vector `Fin t → F`, and connect it to
  Mathlib's `Polynomial` only to borrow interpolation and uniqueness.

  Checked claims:

  * `eval_toPoly`: evaluating the Mathlib polynomial agrees with `evalCoeffs`.
  * `degree_toPoly_lt`: the polynomial of a `t`-vector has degree below `t`.
  * `coeff_toPoly`, `toPoly_injective`: the vector is recovered from its polynomial.
  * `evalCoeffs_zero`: the value at `0` is the constant coefficient (the shared secret).
  * `evalCoeffs_add`, `evalCoeffs_sum`, `evalCoeffs_smul`: evaluation is linear in the
    coefficients, which is how Pedersen's DKG adds the participants' polynomials.
  * `eq_of_evalCoeffs_eq`: two vectors agreeing on `t` distinct points are equal.
-/

namespace Frost

open Polynomial Finset

variable {F : Type*} [Field F] {t : ℕ}

/-- The value at `x` of the polynomial whose coefficients are `a`: `∑ₖ a k * x ^ k`. -/
def evalCoeffs (a : Fin t → F) (x : F) : F :=
  ∑ k : Fin t, a k * x ^ (k : ℕ)

/-- The Mathlib polynomial `∑ₖ C (a k) * X ^ k` with coefficient vector `a`. -/
noncomputable def toPoly (a : Fin t → F) : F[X] :=
  ∑ k : Fin t, C (a k) * X ^ (k : ℕ)

/-- Evaluating `toPoly a` at `x` is `evalCoeffs a x`. -/
theorem eval_toPoly (a : Fin t → F) (x : F) : (toPoly a).eval x = evalCoeffs a x := by
  simp [toPoly, evalCoeffs, eval_finsetSum]

/-- The polynomial built from `t` coefficients has degree strictly below `t`. -/
theorem degree_toPoly_lt (a : Fin t → F) : (toPoly a).degree < t := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [mem_degreeLT]
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast k.isLt)

/-- The `m`-th coefficient of `toPoly a` is `a m` when `m < t`, and `0` otherwise. -/
theorem coeff_toPoly (a : Fin t → F) (m : ℕ) :
    (toPoly a).coeff m = if h : m < t then a ⟨m, h⟩ else 0 := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      have : m ≠ (b : ℕ) := fun hm => hb (Fin.ext hm.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    have : m ≠ (k : ℕ) := fun hm => h (hm ▸ k.isLt)
    simp [this]

/-- Distinct coefficient vectors give distinct polynomials. -/
theorem toPoly_injective : Function.Injective (toPoly : (Fin t → F) → F[X]) := by
  intro a b hab
  funext k
  have := congrArg (fun p => p.coeff k) hab
  simpa [coeff_toPoly] using this

/-- At `x = 0` the polynomial evaluates to its constant coefficient. -/
theorem evalCoeffs_zero [NeZero t] (a : Fin t → F) : evalCoeffs a 0 = a 0 := by
  unfold evalCoeffs
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
    simp [zero_pow this]
  · simp

/-- Evaluation of a sum of coefficient vectors is the sum of the evaluations. -/
theorem evalCoeffs_add (a b : Fin t → F) (x : F) :
    evalCoeffs (a + b) x = evalCoeffs a x + evalCoeffs b x := by
  simp [evalCoeffs, add_mul, Finset.sum_add_distrib]

/-- Evaluation of a scaled coefficient vector is the scaled evaluation. -/
theorem evalCoeffs_smul (c : F) (a : Fin t → F) (x : F) :
    evalCoeffs (c • a) x = c * evalCoeffs a x := by
  simp [evalCoeffs, Finset.mul_sum, mul_assoc]

/-- Evaluation of a finite sum of coefficient vectors is the sum of their evaluations. This is
the identity behind Pedersen's DKG: the sum of the received shares `∑ₗ fₗ(i)` is the share of
the summed polynomial `∑ₗ fₗ`. -/
theorem evalCoeffs_sum {ι : Type*} (s : Finset ι) (a : ι → Fin t → F) (x : F) :
    evalCoeffs (∑ l ∈ s, a l) x = ∑ l ∈ s, evalCoeffs (a l) x := by
  simp only [evalCoeffs, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Two coefficient vectors of length `t` whose evaluations agree on a set of at least `t`
points (given by an injective labelling `v`) are equal. -/
theorem eq_of_evalCoeffs_eq {ι : Type*} {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s)
    (hcard : t ≤ s.card) {a b : Fin t → F}
    (h : ∀ i ∈ s, evalCoeffs a (v i) = evalCoeffs b (v i)) : a = b := by
  apply toPoly_injective
  have hlt : ∀ c : Fin t → F, (toPoly c).degree < s.card := fun c =>
    lt_of_lt_of_le (degree_toPoly_lt c) (by exact_mod_cast hcard)
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq s hv (hlt a) (hlt b)
    (fun i hi => by simp [eval_toPoly, h i hi])

end Frost
