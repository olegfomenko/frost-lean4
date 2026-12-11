import Frost.Shamir.Lagrange
import Frost.Group.PrimeOrder

/-!
  # Feldman verifiable secret sharing, and polynomials "in the exponent"

  KG20 Fig. 1, Round 1 step 3 publishes `Cᵢ = ⟨φᵢ₀, …, φᵢ₍ₜ₋₁₎⟩` with `φᵢⱼ = g^{aᵢⱼ}`; Round 2
  step 2 accepts a share `s` from `Pₗ` at point `x` when `g^s = ∏ₖ φₗₖ^{x^k}`; step 4 derives
  public verification shares `Yᵢ = ∏ⱼ ∏ₖ φⱼₖ^{i^k}` and the group key `Y = ∏ⱼ φⱼ₀`. In additive
  notation these are `commit`, `ShareValid`, `evalExp` and sums of `evalExp`.

  The central observation is that `evalExp C` is a polynomial "in the exponent" for **any**
  vector `C` of group elements, including ones chosen by an adversary, so Lagrange
  interpolation works on it without knowing any discrete logarithm.

  Checked claims:

  * `evalExp_commit`: evaluating a commitment in the exponent commits to the evaluation.
  * `shareValid_honest`: an honestly computed share passes the Feldman check (completeness).
  * `shareValid_iff` (soundness): with `g` a generator, a share passes against an arbitrary
    commitment `C` iff it equals the evaluation of the polynomial whose coefficients are the
    discrete logarithms of `C`.
  * `commit_dlogCoeffs`, `commit_injective`: commitments are exactly coefficient vectors in the
    exponent, and they bind the coefficients.
  * `evalExp_add`, `evalExp_sum`, `commit_sum`: everything is additive across dealers.
  * `sum_lagrangeAtZero_smul_evalExp`: interpolation in the exponent — for every `C` and every
    set of at least `t` distinct points, `∑ λᵢ • evalExp C (pt i) = evalExp C 0`.
-/

namespace Frost

open Finset

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {t : ℕ}

/-- The Feldman commitment `⟨a₀ • g, …, a₍ₜ₋₁₎ • g⟩` to the coefficient vector `a`. -/
def commit (g : G) (a : Fin t → F) : Fin t → G :=
  fun k => a k • g

/-- The polynomial with coefficient vector `C` (group elements) evaluated "in the exponent"
at `x`: `∑ₖ x ^ k • C k`, i.e. `∏ₖ φₖ^{x^k}` multiplicatively. -/
def evalExp (C : Fin t → G) (x : F) : G :=
  ∑ k : Fin t, (x ^ (k : ℕ)) • C k

/-- The Feldman share check (KG20 Fig. 1, Round 2 step 2): `s • g = evalExp C x`. -/
def ShareValid (g : G) (C : Fin t → G) (x s : F) : Prop :=
  s • g = evalExp C x

instance instDecidableShareValid [DecidableEq G] (g : G) (C : Fin t → G) (x s : F) :
    Decidable (ShareValid g C x s) :=
  inferInstanceAs (Decidable (_ = _))

/-- Evaluating the commitment to `a` in the exponent gives the commitment to the evaluation of
`a`: `evalExp (commit g a) x = evalCoeffs a x • g`. -/
theorem evalExp_commit (g : G) (a : Fin t → F) (x : F) :
    evalExp (commit g a) x = evalCoeffs a x • g := by
  simp [evalExp, commit, evalCoeffs, Finset.sum_smul, smul_smul, mul_comm]

/-- **Feldman completeness.** The honest share `f(x)` passes the check against the honest
commitment to `f`. -/
theorem shareValid_honest (g : G) (a : Fin t → F) (x : F) :
    ShareValid g (commit g a) x (evalCoeffs a x) :=
  (evalExp_commit g a x).symm

/-- At `0`, evaluation in the exponent returns the constant entry `C 0`. -/
theorem evalExp_zero [NeZero t] (C : Fin t → G) : evalExp C (0 : F) = C 0 := by
  unfold evalExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
    simp [zero_pow this]
  · simp

/-- Evaluation in the exponent is additive in the commitment vector. -/
theorem evalExp_add (C D : Fin t → G) (x : F) :
    evalExp (C + D) x = evalExp C x + evalExp D x := by
  simp [evalExp, smul_add, Finset.sum_add_distrib]

/-- Evaluation in the exponent of a sum of commitment vectors is the sum of evaluations. -/
theorem evalExp_sum {ι : Type*} (s : Finset ι) (C : ι → Fin t → G) (x : F) :
    evalExp (∑ l ∈ s, C l) x = ∑ l ∈ s, evalExp (C l) x := by
  simp only [evalExp, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- The commitment to a sum of coefficient vectors is the sum of the commitments. -/
theorem commit_sum {ι : Type*} (g : G) (s : Finset ι) (a : ι → Fin t → F) :
    commit g (∑ l ∈ s, a l) = ∑ l ∈ s, commit g (a l) := by
  funext k
  simp [commit, Finset.sum_apply, Finset.sum_smul]

/-- **Interpolation in the exponent.** For any vector `C` of group elements and any set `S` of
at least `t` participants with distinct points, `∑_{i ∈ S} λᵢ • evalExp C (pt i) = evalExp C 0`.
No discrete logarithm is needed, so this holds for adversarial commitments. -/
theorem sum_lagrangeAtZero_smul_evalExp {ι : Type*} [DecidableEq ι] {S : Finset ι} {pt : ι → F}
    (hinj : Set.InjOn pt S) (hcard : t ≤ S.card) (C : Fin t → G) :
    ∑ i ∈ S, lagrangeAtZero S pt i • evalExp C (pt i) = evalExp C (0 : F) := by
  simp only [evalExp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, sum_lagrangeAtZero_mul_pow hinj hcard k]

section Generator

variable {g : G} (hg : IsGenerator F g)
include hg

/-- The coefficient vector "inside" an arbitrary commitment: the discrete logarithms of its
entries. -/
noncomputable def dlogCoeffs (C : Fin t → G) : Fin t → F :=
  fun k => hg.dlog (C k)

/-- Every vector of group elements is the Feldman commitment to its discrete logarithms. -/
theorem commit_dlogCoeffs (C : Fin t → G) : commit g (dlogCoeffs hg C) = C := by
  funext k
  exact hg.dlog_smul_gen (C k)

/-- Feldman commitments are binding: equal commitments hide equal coefficient vectors. -/
theorem commit_injective : Function.Injective (commit g : (Fin t → F) → Fin t → G) := by
  intro a b h
  funext k
  exact (hg.smul_gen_injective_iff).1 (congrFun h k)

/-- **Feldman soundness.** Against an arbitrary commitment `C`, a share `s` at point `x` passes
the check iff `s` is the evaluation at `x` of the polynomial committed to by `C`. -/
theorem shareValid_iff (C : Fin t → G) (x s : F) :
    ShareValid g C x s ↔ s = evalCoeffs (dlogCoeffs hg C) x := by
  unfold ShareValid
  conv_lhs => rw [← commit_dlogCoeffs hg C, evalExp_commit]
  exact hg.smul_gen_injective_iff

end Generator

end Frost
