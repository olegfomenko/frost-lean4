import Frost.ROM.CDHMain

/-!
  # KG20 Theorem 1: FROST-Interactive is EUF-CMA under DL and CDH (ROM)

  `theorem1`: for a forger `A` controlling all participants but `h`, whose stages make at most
  `qA` hash queries each, with batches of size `π > 0` and extraction parameters
  `Q ≥ 2 qA + 2 d + 4` (rewinding seed length) and `N` (reruns): writing

  * `cdhTerm = ∑_{k ≤ nR} (Lcap + 1) · Adv_CDH(cdhAdv k)` for the named CDH adversaries,
  * `statW` for the statistical loss (extraction failures, batch-programming failures,
    `H₃` collisions; explicit in `qA, d, q, Q, N, |F|`, independent of `π`),
  * `ε = Pr[A wins the real FROST-Interactive game] − cdhTerm − 3 · statW` (truncated),

  the named discrete-logarithm solver succeeds with probability at least
  `ε (ε / (qB + 1) − 1/|F|)` (VCVio's forking lemma for Schnorr signatures).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M) (Q N : ℕ)

/-- The CDH loss. -/
noncomputable def cdhTerm (qA : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (nR A qA + 1), ((Lcap A (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
    Pr{let x ← (DiffieHellman.cdhExperiment S.g (cdhAdv S h hg A Q N qA k))}[x = true]

/-- **KG20 Theorem 1** (FROST-Interactive EUF-CMA in the random-oracle model, under DL and
CDH). -/
theorem theorem1 [Fintype F] [SampleableType G] (hπ : 0 < π) {qA : ℕ} (hA : A.Bounded qA)
    (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    let eps := Pr{let x ← realGame S h A}[x = true] -
      (cdhTerm S h hg A Q N qA + 3 * statW A Q N qA)
    eps * (eps / ((qB A (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB S h hg A Q N))
          (qB A (d := d) qA)))}[x = true] := by
  intro eps
  have key := theorem1_dl S h hg A Q N hπ hA hQ
  simp only at key
  refine le_trans ?_ key
  have hle : eps ≤ Pr{let x ← realGame S h A}[x = true] -
      (Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.2.1.1.2.bad = true] + 3 * statW A Q N qA) :=
    tsub_le_tsub_left (add_le_add (bad_le_cdh S h hg A Q N hA) le_rfl) _
  exact mul_le_mul' hle (tsub_le_tsub_right (ENNReal.div_le_div_right hle _) _)

end Frost.ROM.Interactive
