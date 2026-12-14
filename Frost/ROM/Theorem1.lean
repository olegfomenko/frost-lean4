import Frost.ROM.Chain
import Frost.ROM.ExtStats

/-!
  # KG20 Theorem 1 (FROST-Interactive EUF-CMA), assembled (R4–R6)

  `theorem1_dl`: for a forger whose stages make at most `qA` hash queries, with batches of size
  `π > 0` and extraction parameters `Q ≥ 2 qA + 2 d + 4`, `N`: writing

  * `ε` for the forger's advantage in the real game minus the statistical loss `3 · statW` and
    the probability `Pr_W[bad₂]` of a programming collision in the `ω`-game,

  the named discrete-logarithm solver succeeds with probability at least
  `ε (ε / (qB + 1) - 1/|F|)`. The collision term is bounded by CDH in `CDHMain.lean` (`bad_le_cdh`).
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

/-- The statistical loss: extraction failures, batch-programming failures, `H₃` collisions. -/
noncomputable def statW [Fintype F] (qA : ℕ) : ℝ≥0∞ :=
  kgBadW (F := F) (d := d) Q N qA + nR A qA * εstep (F := F) (d := d) Q N qA
    (1 + (qA + (d + 1) : ℕ) + nR A qA * (Kstep (d := d) qA : ℕ))

/-- **The game-hopping chain with the statistical terms bounded.** -/
theorem real_le [Fintype F] (hπ : 0 < π) {qA : ℕ} (hA : A.Bounded qA)
    (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    Pr{let x ← realGame S h A}[x = true] ≤
      Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.1 = true ∧ z.2.2.fail = false] +
        Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.2.1.1.2.bad = true] + 3 * statW A Q N qA := by
  have hgi : Function.Injective fun x : F => x • S.g := hg.1
  have hE := ext_bad_le S h hg A Q N hπ hgi hA hQ
  have hfail : Pr{let z ← (simulateQ (extImpl S h hg A Q N) A.toCompB).run EState.init}[
      z.2.2.fail = true] ≤ statW A Q N qA :=
    (prEvent_mono_of_support _ _ _ fun z _ hz => Or.inl hz).trans hE
  have hbadP : Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run PState.init}[
      z.2.2.badP = true] ≤ statW A Q N qA := by
    have := ((ext_run_proj S h hg A Q N A.toCompB EState.init).symm).prEvent_eq
      (fun z : Bool × PState d π F G Ctx M => z.2.2.badP = true)
    rw [prEvent_map] at this
    change Pr{let z ← (simulateQ (simPImpl S h hg A) A.toCompB).run EState.init.1}[
      z.2.2.badP = true] ≤ _
    rw [this]
    exact (prEvent_mono_of_support _ _ _ fun z _ hz => Or.inr (Or.inl hz)).trans hE
  have hbad2 : Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
      z.2.1.1.2.bad = true ∧ z.2.2.fail = false] ≤
      Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.2.1.1.2.bad = true] := prEvent_mono_of_support _ _ _ fun z _ hz => hz.1
  refine (real_le_chain S h hg A Q N).trans ?_
  calc _ ≤ Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.1 = true ∧ z.2.2.fail = false] +
        Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
          z.2.1.1.2.bad = true] + statW A Q N qA + 2 * statW A Q N qA := by
        gcongr
    _ = _ := by ring

/-- **KG20 Theorem 1, DL form.** With `ε = Pr[forger wins the real game] - Pr_W[bad₂] - 3 statW`
(truncated subtraction), the discrete-logarithm solver obtained from the forger succeeds with
probability at least `ε (ε / (qB + 1) - 1/|F|)`. -/
theorem theorem1_dl [Fintype F] [SampleableType G] (hπ : 0 < π) {qA : ℕ} (hA : A.Bounded qA)
    (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    let eps := Pr{let x ← realGame S h A}[x = true] -
      (Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
        z.2.1.1.2.bad = true] + 3 * statW A Q N qA)
    eps * (eps / ((qB A (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (DiffieHellman.dlogExperiment S.g
        (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB S h hg A Q N))
          (qB A (d := d) qA)))}[x = true] := by
  intro eps
  have key := W_dlog_bounded S h hg A Q N hg hA
  refine le_trans ?_ key
  have hle : eps ≤ Pr{let z ← (simulateQ (extImplW S h hg A Q N) A.toCompB).run EState.init}[
      z.1 = true ∧ z.2.2.fail = false] := by
    refine tsub_le_iff_right.mpr ?_
    have := real_le S h hg A Q N hπ hA hQ
    rw [add_assoc] at this
    exact this
  exact mul_le_mul' hle (tsub_le_tsub_right (ENNReal.div_le_div_right hle _) _)

end Frost.ROM.Interactive
