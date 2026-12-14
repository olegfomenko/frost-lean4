import Frost.ROM.Theorem1DlogFree

/-!
  # KG20 Theorem 1 for a randomized forger

  `Frost.ROM.Interactive.theorem1_dlogFree` is stated for a deterministic Phase 3 forger
  `A : Forger d π F G Ctx M`: all of its randomness comes from the random oracle. A randomized
  forger is a coin distribution `D : ProbComp T` together with a family
  `W : T → Forger d π F G Ctx M` of deterministic forgers: it samples `τ ← D` and then runs
  `W τ`, so it wins with probability `Pr[D >>= fun τ => realGame S h (W τ)]`, a convex
  combination of the deterministic winning probabilities.

  The reductions sample the coins first and then run Theorem 1's reductions for `W τ`:

  * `dlogAvg`: `τ ← D`, then the DL solver built from `bodyB0 S h (W τ) Q N` with budget
    `qB (W τ) qA`;
  * `cdhAvg … k`: `τ ← D`, then the CDH adversary `cdhAdv0 S h (W τ) Q N qA k`;
  * `cdhTermAvg`: the CDH loss `∑_{k ≤ nR} (Lcap + 1) · Adv_CDH(cdhAvg k)`.

  All members have the same number of main steps `q` and the same per-stage query bound `qA`.
  The constants `statW`, `qB`, `nR`, `Lcap` depend on a forger only through its `q`, so they are
  those of any fixed member `W τ₀`.

  **Proof.** Average Theorem 1 over `τ`. The winning probability, the CDH loss and the DL
  experiment are the `D`-averages of the per-`τ` quantities: the reductions' first draw `τ ← D`
  commutes with the experiments' draws of the secret exponents. The loss terms subtract
  under averaging (`tsum_sub_le`), the bound `f(ε) = ε (ε / (qB + 1) − 1/|F|)` is monotone, and
  Jensen's inequality `f(E[ε]) ≤ E[f(ε)]` holds for it (`jensen_mul_tsub`, from Cauchy–Schwarz
  `(E[ε])² ≤ E[ε²]`, VCVio's `ENNReal.sq_tsum_le_tsum_sq`).

  Checked claims:
  * `jensen_mul_tsub`: `f(∑ w x) ≤ ∑ w f(x)` for weights of total mass at most `1`;
    `tsum_sub_le`: `∑ w a − (∑ w b + s) ≤ ∑ w (a − (b + s))`.
  * `dlogExperiment_avg`, `cdhExperiment_avg`: the DL and CDH experiments of an adversary that
    first samples `τ ← D` are the `D`-averages of the experiments of the adversaries for `τ`.
  * `nR_congr`, `qB_congr`, `Lcap_congr`, `statW_congr`: the constants depend only on `q`.
  * `cdhTermAvg_eq`: `cdhTermAvg` is the `D`-average of the members' `cdhTerm0`.
  * `theorem1_avg`: KG20 Theorem 1 for the randomized forger `(D, W)`, with the named
    reductions `dlogAvg` and `cdhAvg`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.ROM

open Frost.DKG Frost.ROM Frost.ROM.Interactive

/-! ## Averaging in `ℝ≥0∞` -/

/-- **Jensen's inequality** for `f(x) = x (x / K − c)` (truncated subtraction): for weights `w`
of total mass at most `1` and a finite average, `f(∑ w x) ≤ ∑ w f(x)`. -/
theorem jensen_mul_tsub {T : Type} (w x : T → ℝ≥0∞) (hw : ∑' τ, w τ ≤ 1)
    (hX : ∑' τ, w τ * x τ ≠ ⊤) (K c : ℝ≥0∞) :
    (∑' τ, w τ * x τ) * ((∑' τ, w τ * x τ) / K - c) ≤
      ∑' τ, w τ * (x τ * (x τ / K - c)) := by
  set X := ∑' τ, w τ * x τ with hXdef
  rw [ENNReal.mul_sub (fun _ _ => hX), tsub_le_iff_right]
  calc X * (X / K) = X ^ 2 / K := by rw [sq, mul_div_assoc]
    _ ≤ (∑' τ, w τ * x τ ^ 2) / K := by
        gcongr; exact ENNReal.sq_tsum_le_tsum_sq w x hw
    _ = ∑' τ, w τ * (x τ * (x τ / K)) := by
        simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, sq, mul_assoc]
    _ ≤ ∑' τ, (w τ * (x τ * (x τ / K - c)) + w τ * x τ * c) := by
        refine tsum_le_tsum fun τ => ?_
        rw [mul_assoc, ← mul_add, ← mul_add]
        gcongr
        exact le_tsub_add
    _ = ∑' τ, w τ * (x τ * (x τ / K - c)) + X * c := by
        rw [tsum_add, ENNReal.tsum_mul_right]

/-- Averaging a truncated difference: `∑ w a − (∑ w b + s) ≤ ∑ w (a − (b + s))` for weights of
total mass at most `1`. -/
theorem tsum_sub_le {T : Type} (w a b : T → ℝ≥0∞) (s : ℝ≥0∞) (hw : ∑' τ, w τ ≤ 1) :
    ∑' τ, w τ * a τ - (∑' τ, w τ * b τ + s) ≤ ∑' τ, w τ * (a τ - (b τ + s)) := by
  rw [tsub_le_iff_right]
  calc ∑' τ, w τ * a τ ≤ ∑' τ, (w τ * (a τ - (b τ + s)) + w τ * b τ + w τ * s) := by
        refine tsum_le_tsum fun τ => ?_
        rw [add_assoc, ← mul_add, ← mul_add]
        gcongr
        exact le_tsub_add
    _ = ∑' τ, w τ * (a τ - (b τ + s)) + (∑' τ, w τ * b τ + (∑' τ, w τ) * s) := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, add_assoc]
    _ ≤ ∑' τ, w τ * (a τ - (b τ + s)) + (∑' τ, w τ * b τ + s) := by
        gcongr
        calc (∑' τ, w τ) * s ≤ 1 * s := by gcongr
          _ = s := one_mul s

/-! ## Experiments of coin-first adversaries -/

section Experiments

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]

/-- The DL experiment of an adversary that first samples `τ ← D` is the `D`-average of the DL
experiments of the adversaries `R τ`. -/
theorem dlogExperiment_avg [DecidableEq F] {T : Type} (D : ProbComp T)
    (R : T → DiffieHellman.DLogAdversary F G) (g : G) :
    Pr{let b ← DiffieHellman.dlogExperiment g (fun g' pk => D >>= fun τ => R τ g' pk)}[
        b = true] =
      ∑' τ, Pr{let t ← D}[t = τ] *
        Pr{let b ← DiffieHellman.dlogExperiment g (R τ)}[b = true] := by
  simp only [DiffieHellman.dlogExperiment]
  rw [prEvent_bind_eq_tsum]
  simp only [bind_assoc]
  conv_lhs => enter [1, x, 2]; rw [prEvent_bind_eq_tsum]
  conv_rhs => enter [1, τ, 2]; rw [prEvent_bind_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun τ => tsum_congr fun x => ?_
  ring

/-- The CDH experiment of an adversary that first samples `τ ← D` is the `D`-average of the CDH
experiments of the adversaries `R τ`. -/
theorem cdhExperiment_avg [DecidableEq G] {T : Type} (D : ProbComp T)
    (R : T → DiffieHellman.CDHAdversary F G) (g : G) :
    Pr{let b ← DiffieHellman.cdhExperiment (F := F) g (fun g' U V => D >>= fun τ => R τ g' U V)}[
        b = true] =
      ∑' τ, Pr{let t ← D}[t = τ] *
        Pr{let b ← DiffieHellman.cdhExperiment (F := F) g (R τ)}[b = true] := by
  simp only [DiffieHellman.cdhExperiment]
  rw [prEvent_bind_eq_tsum]
  conv_lhs => enter [1, a, 2]; rw [prEvent_bind_eq_tsum]
  simp only [bind_assoc]
  conv_lhs => enter [1, a, 2, 1, b, 2]; rw [prEvent_bind_eq_tsum]
  conv_rhs => enter [1, τ, 2]; rw [prEvent_bind_eq_tsum]
  conv_rhs => enter [1, τ, 2, 1, a, 2]; rw [prEvent_bind_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_left]
  conv_lhs => enter [1, a]; rw [tsum_comm]
  rw [tsum_comm]
  refine tsum_congr fun τ => tsum_congr fun a => tsum_congr fun b => ?_
  ring

end Experiments

/-! ## The constants depend on the forger only through `q` -/

section Constants

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  {A A' : Forger d π F G Ctx M}

theorem nR_congr (hq : A.q = A'.q) (qA : ℕ) : nR A qA = nR A' qA := by
  simp only [nR, hq]

theorem qB_congr (hq : A.q = A'.q) (qA : ℕ) : qB A (d := d) qA = qB A' (d := d) qA := by
  simp only [qB, nF, hq]

theorem Lcap_congr (hq : A.q = A'.q) (qA : ℕ) : Lcap A (d := d) qA = Lcap A' (d := d) qA := by
  simp only [Lcap, nR_congr hq]

theorem statW_congr [Fintype F] (hq : A.q = A'.q) (Q N qA : ℕ) :
    statW A Q N qA = statW A' Q N qA := by
  simp only [statW, nR_congr hq]

end Constants

/-! ## Theorem 1 for a randomized forger -/

section Main

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) {T : Type} (D : ProbComp T)
  (W : T → Forger d π F G Ctx M) (Q N : ℕ)

/-- The DL solver for the randomized forger `(D, W)`: sample the coins `τ ← D`, then run
Theorem 1's DL solver for the deterministic forger `W τ`. -/
noncomputable def dlogAvg [SampleableType G] (qA : ℕ) : DiffieHellman.DLogAdversary F G :=
  fun g' pk => do
    let τ ← D
    Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB0 S h (W τ) Q N))
      (qB (W τ) (d := d) qA) g' pk

/-- The `k`-th CDH adversary for the randomized forger `(D, W)`: sample the coins `τ ← D`, then
run Theorem 1's `k`-th CDH adversary for the deterministic forger `W τ`. -/
noncomputable def cdhAvg (qA k : ℕ) : DiffieHellman.CDHAdversary F G := fun g' U V => do
  let τ ← D
  cdhAdv0 S h (W τ) Q N qA k g' U V

/-- The CDH loss of the randomized forger `(D, W)`, with the constants of the member `W τ₀`. -/
noncomputable def cdhTermAvg (τ₀ : T) (qA : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (nR (W τ₀) qA + 1), ((Lcap (W τ₀) (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
    Pr{let x ← DiffieHellman.cdhExperiment S.g (cdhAvg S h D W Q N qA k)}[x = true]

/-- The CDH loss of the randomized forger is the `D`-average of the CDH losses of its members. -/
theorem cdhTermAvg_eq (τ₀ : T) (qA : ℕ) (hq : ∀ τ, (W τ).q = (W τ₀).q) :
    cdhTermAvg S h D W Q N τ₀ qA =
      ∑' τ, Pr{let t ← D}[t = τ] * cdhTerm0 S h (W τ) Q N qA := by
  have hk : ∀ k, Pr{let x ← DiffieHellman.cdhExperiment S.g (cdhAvg S h D W Q N qA k)}[
      x = true] = ∑' τ, Pr{let t ← D}[t = τ] *
        Pr{let x ← DiffieHellman.cdhExperiment S.g (cdhAdv0 S h (W τ) Q N qA k)}[x = true] :=
    fun k => cdhExperiment_avg D (fun τ => cdhAdv0 S h (W τ) Q N qA k) S.g
  have hC : ∀ τ, cdhTerm0 S h (W τ) Q N qA =
      ∑ k ∈ Finset.range (nR (W τ₀) qA + 1), ((Lcap (W τ₀) (d := d) qA + 1 : ℕ) : ℝ≥0∞) *
        Pr{let x ← DiffieHellman.cdhExperiment S.g (cdhAdv0 S h (W τ) Q N qA k)}[x = true] := by
    intro τ
    rw [cdhTerm0, nR_congr (hq τ), Lcap_congr (hq τ)]
  simp only [cdhTermAvg, hk, hC, Finset.mul_sum, ← ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun k _ => tsum_congr fun τ => ?_
  ring

/-- **KG20 Theorem 1 for a randomized forger.** A randomized forger is a coin distribution
`D : ProbComp T` and a family `W : T → Forger d π F G Ctx M` of deterministic forgers, all with
the same number of main steps and the same per-stage query bound `qA`; it samples `τ ← D` and
runs `W τ`. With the CDH loss `cdhTermAvg` of the CDH adversaries `cdhAvg` and the constants of
any member `W τ₀`, the DL solver `dlogAvg` succeeds with probability at least
`ε (ε / (qB + 1) − 1/|F|)`. -/
theorem theorem1_avg (hg : IsGenerator F S.g) [Fintype F] [SampleableType G] (hπ : 0 < π)
    {qA : ℕ} (τ₀ : T) (hW : ∀ τ, (W τ).Bounded qA) (hq : ∀ τ, (W τ).q = (W τ₀).q)
    (hQ : 2 * qA + 2 * d + 4 ≤ Q) :
    let eps := Pr{let x ← (D >>= fun τ => realGame S h (W τ))}[x = true] -
      (cdhTermAvg S h D W Q N τ₀ qA + 3 * statW (W τ₀) Q N qA)
    eps * (eps / ((qB (W τ₀) (d := d) qA : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← DiffieHellman.dlogExperiment S.g (dlogAvg S h D W Q N qA)}[x = true] := by
  intro eps
  set w : T → ℝ≥0∞ := fun τ => Pr{let t ← D}[t = τ] with hw_def
  have hw : ∑' τ, w τ ≤ 1 := tsum_prEvent_le_one D
  set K : ℝ≥0∞ := ((qB (W τ₀) (d := d) qA : ℕ) + 1 : ℝ≥0∞) with hK_def
  set c := FiatShamir.challengeSpaceInv F with hc_def
  set s := 3 * statW (W τ₀) Q N qA with hs_def
  let P : T → ℝ≥0∞ := fun τ => Pr{let x ← realGame S h (W τ)}[x = true]
  let C : T → ℝ≥0∞ := fun τ => cdhTerm0 S h (W τ) Q N qA
  let e : T → ℝ≥0∞ := fun τ => P τ - (C τ + s)
  let DL : T → ℝ≥0∞ := fun τ => Pr{let x ← (DiffieHellman.dlogExperiment S.g
    (Schnorr.dlogReduction F G S.g (HDom d π F G Ctx M) (advX S.g (bodyB0 S h (W τ) Q N))
      (qB (W τ) (d := d) qA)))}[x = true]
  have key : ∀ τ, e τ * (e τ / K - c) ≤ DL τ := by
    intro τ
    have := theorem1_dlogFree S h (W τ) Q N hg hπ (hW τ) hQ
    have hK : ((qB (W τ) (d := d) qA : ℕ) + 1 : ℝ≥0∞) = K := by rw [qB_congr (hq τ)]
    simp only [statW_congr (hq τ), hK] at this
    exact this
  have hP : Pr{let x ← (D >>= fun τ => realGame S h (W τ))}[x = true] = ∑' τ, w τ * P τ :=
    prEvent_bind_eq_tsum _ _ _
  have hDL : Pr{let x ← DiffieHellman.dlogExperiment S.g (dlogAvg S h D W Q N qA)}[x = true] =
      ∑' τ, w τ * DL τ :=
    dlogExperiment_avg D _ S.g
  have heps : eps ≤ ∑' τ, w τ * e τ := by
    simp only [eps, hP, cdhTermAvg_eq S h D W Q N τ₀ qA hq]
    exact tsum_sub_le w P C s hw
  have hfin : ∑' τ, w τ * e τ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ hw)
    refine tsum_le_tsum fun τ => ?_
    calc w τ * e τ ≤ w τ * 1 := by gcongr; exact tsub_le_self.trans (prEvent_le_one _)
      _ = w τ := mul_one _
  calc eps * (eps / K - c)
      ≤ (∑' τ, w τ * e τ) * ((∑' τ, w τ * e τ) / K - c) :=
        mul_le_mul' heps (tsub_le_tsub_right (ENNReal.div_le_div_right heps _) _)
    _ ≤ ∑' τ, w τ * (e τ * (e τ / K - c)) := jensen_mul_tsub w e hw hfin K c
    _ ≤ ∑' τ, w τ * DL τ := tsum_le_tsum fun τ => by gcongr; exact key τ
    _ = _ := hDL.symm

end Main

end Frost.Fewer.ROM
