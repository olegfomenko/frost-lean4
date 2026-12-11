import Mathlib.Algebra.Module.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic

/-!
  # The prime-order group setting

  KG20 §2.4/§4 work in a group `𝔾` of prime order `q` with generator `g`, and scalars in
  `ℤ_q`. Following VCVio's Schnorr formalization we write the group additively: `G` is an
  `F`-module and `x • g` is `g^x`. "Prime order with generator `g`" is the hypothesis that
  `x ↦ x • g` is a bijection `F → G`; it gives a (non-computable) discrete logarithm.

  Discrete logarithms are used only in *statements* (to name the secret a commitment hides);
  no protocol algorithm computes them.

  Checked claims:

  * `dlog_smul_gen`: `dlog P • g = P`.
  * `dlog_eq_iff`: `dlog P = x ↔ x • g = P`.
  * `smul_gen_injective_iff`: `x • g = y • g ↔ x = y`.
-/

namespace Frost

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- `g` generates `G` with prime order `|F|`: scalar multiplication `x ↦ x • g` is bijective. -/
def IsGenerator (F : Type*) {G : Type*} [Field F] [AddCommGroup G] [Module F G] (g : G) :
    Prop :=
  Function.Bijective fun x : F => x • g

namespace IsGenerator

variable {g : G} (hg : IsGenerator F g)
include hg

/-- The discrete logarithm of `P` to base `g`. -/
noncomputable def dlog (P : G) : F :=
  (Equiv.ofBijective _ hg).symm P

/-- The discrete logarithm of `P`, multiplied back onto `g`, is `P`. -/
theorem dlog_smul_gen (P : G) : hg.dlog P • g = P :=
  (Equiv.ofBijective _ hg).apply_symm_apply P

/-- Scalar multiples of the generator are equal exactly when the scalars are. -/
theorem smul_gen_injective_iff {x y : F} : x • g = y • g ↔ x = y :=
  hg.1.eq_iff

/-- `dlog P = x` exactly when `x • g = P`. -/
theorem dlog_eq_iff {P : G} {x : F} : hg.dlog P = x ↔ x • g = P := by
  constructor
  · rintro rfl; exact hg.dlog_smul_gen P
  · rintro rfl; exact (Equiv.ofBijective _ hg).symm_apply_apply x

/-- The discrete logarithm of `x • g` is `x`. -/
theorem dlog_smul (x : F) : hg.dlog (x • g) = x :=
  (hg.dlog_eq_iff).2 rfl

end IsGenerator

end Frost
