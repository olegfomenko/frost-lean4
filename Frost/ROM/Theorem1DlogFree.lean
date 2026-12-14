import Frost.ROM.Theorem1Final
import Frost.ROM.DlogFree

/-!
  # KG20 Theorem 1 with discrete-log-free reductions

  `theorem1` names its DL solver through `bodyB S h hg …` and its CDH adversaries through
  `cdhAdv S h hg …`, which mention the generator hypothesis `hg` (and so, syntactically, the
  non-constructive `IsGenerator.dlog`) in a signing handler they never call. `DlogFree.lean`
  proves them equal to `bodyB0` and `cdhAdv0`, which do not take `hg` at all. This restates
  Theorem 1 with those reductions: `hg` is used only in the proof.

  * `cdhTerm0`: the CDH loss with the adversaries `cdhAdv0`; `cdhTerm_eq_cdhTerm0`.
  * `theorem1_dlogFree`: `theorem1` with the DL solver built from `bodyB0` and the CDH loss
    `cdhTerm0`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M) (Q N : ℕ)

/-- The CDH loss, with the discrete-log-free CDH adversaries. -/
noncomputable def cdhTerm0 (qA : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (nR A qA + 1), ((Lcap A (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
    Pr{let x ← (DiffieHellman.cdhExperiment S.g (cdhAdv0 S h A Q N qA k))}[x = true]

theorem cdhTerm_eq_cdhTerm0 (hg : IsGenerator F S.g) (qA : ℕ) :
    cdhTerm S h hg A Q N qA = cdhTerm0 S h A Q N qA := by
  simp only [cdhTerm, cdhTerm0, cdhAdv_eq_cdhAdv0]

/-- **KG20 Theorem 1 with discrete-log-free reductions**: `theorem1`, with the DL solver built
from `bodyB0` and the CDH adversaries `cdhAdv0`, none of which takes the generator hypothesis
`hg`. -/
theorem theorem1_dlogFree (hg : IsGenerator F S.g) [Fintype F] [SampleableType G] (hπ : 0 < π)
    {qA : ℕ} (hA : A.Bounded qA) (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    let eps := Pr{let x ← realGame S h A}[x = true] -
      (cdhTerm0 S h A Q N qA + 3 * statW A Q N qA)
    eps * (eps / ((qB A (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB0 S h A Q N))
          (qB A (d := d) qA)))}[x = true] := by
  have key := theorem1 S h hg A Q N hπ hA hQ
  have hb : bodyB S h hg A Q N = bodyB0 S h A Q N := funext (bodyB_eq_bodyB0 S h hg A Q N)
  simp only [cdhTerm_eq_cdhTerm0 S h A Q N hg, hb] at key
  exact key

end Frost.ROM.Interactive
