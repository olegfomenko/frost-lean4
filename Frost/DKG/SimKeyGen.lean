import Frost.Feldman.Commitment
import Frost.PoK.Schnorr
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # SimKeyGen: simulating one honest participant's messages from `g^{a₀}` (P7, core)

  KG20 App. A.1 ("Simulating KeyGen") embeds a discrete-log challenge `ω` as the honest
  participant's `φ₀` and simulates everything the corrupted participants see from it:

  1. sample the corrupted participants' shares `x̄₁, …, x̄_{t-1}` uniformly;
  2. set `φ₀ = ω`;
  3. compute `φ₁, …, φ_{t-1}` by Lagrange interpolation in the exponent;
  4. simulate the proof: `c, z ←$ ℤ_q`, `R = g^z · ω^{-c}`, program `H(i, Φ, ω, R) := c`.

  This module is the **oracle-free core**. For every secret `x`, the honest participant's
  messages are its commitment, the `d = t - 1` shares addressed to the coalition's points `P`,
  and the proof transcript `(R, c, μ)`. Their joint distribution, with `c` a uniform challenge,
  equals the simulator's output on `ω = x • g` (`realView_evalDistEq_simView`).

  The random oracle is **not** modelled here: `c` is simply drawn fresh, which is what an
  oracle answer at a fresh point looks like, but nothing ties it to an oracle the adversary can
  query. The theorem with the oracle is `Frost.DKG.Secrecy.realGame_evalDistEq_simGame`
  (`Frost/DKG/Secrecy.lean`). That theorem covers the whole execution against any static
  adversary, with the oracle sampled as a uniformly random function, given to the adversary,
  and programmed by the simulator; it reuses `sharesOf_bijective` and `simCommit_sharesOf` from
  this module.

  The simulator's step 3 is linear algebra on public data: we realize "Lagrange interpolation in
  the exponent" as the inverse of the evaluation map, which is exactly the matrix of Lagrange
  coefficients `λₖᵢ` of the paper.

  Checked claims:

  * `sharesOf_injective`, `sharesOf_bijective`: for a fixed secret, the `t - 1` coalition
    shares determine the polynomial, and every share vector occurs exactly once.
  * `simCommit_sharesOf`: the simulator's interpolated commitment equals the real commitment.
  * `realView_evalDistEq_simView` (perfect simulation of the honest participant).
  * `shares_evalDistEq` (Shamir privacy): the coalition's shares have the same distribution
    whatever the secret is.
  * `realView_bind_evalDistEq`: any oracle-free continuation has the same output distribution
    on the real and the simulated view.
-/

open OracleComp

namespace Frost.DKG.Sim

variable {F G : Type} [Field F] [Finite F] [AddCommGroup G] [Module F G] {d : ℕ}

/-- The evaluation points of the `d = t - 1` corrupted participants: distinct and nonzero. -/
structure Points (d : ℕ) (F : Type) [Field F] where
  /-- The point of each corrupted participant. -/
  pt : Fin d → F
  /-- Distinct participants have distinct points. -/
  pt_injective : Function.Injective pt
  /-- No point is `0`. -/
  pt_ne_zero : ∀ j, pt j ≠ 0

/-- The coalition's view of one honest participant's KeyGen messages: its commitment
`C = ⟨φ₀, …, φ_d⟩`, the shares sent to the `d` corrupted participants, and the proof transcript
`(R, c, μ)`, where `c` is the random-oracle answer. -/
abbrev View (d : ℕ) (F G : Type) := (Fin (d + 1) → G) × (Fin d → F) × G × F × F

/-- The shares `f(pt j)` of the polynomial with constant term `x` and higher coefficients
`tail`. -/
def sharesOf (P : Points d F) (x : F) (tail : Fin d → F) : Fin d → F :=
  fun j => evalCoeffs (Fin.cons x tail : Fin (d + 1) → F) (P.pt j)

/-- The linear part of `sharesOf`: `tail ↦ (j ↦ ∑ₖ tail k · (pt j)^(k+1))`. -/
def evalTail (P : Points d F) : (Fin d → F) →ₗ[F] (Fin d → F) where
  toFun tail j := ∑ k : Fin d, tail k * P.pt j ^ ((k : ℕ) + 1)
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by funext j; simp [Finset.mul_sum, mul_assoc]

omit [Finite F] in
/-- Shares are the constant term plus the linear part. -/
theorem sharesOf_eq (P : Points d F) (x : F) (tail : Fin d → F) :
    sharesOf P x tail = fun j => x + evalTail P tail j := by
  funext j
  simp [sharesOf, evalTail, evalCoeffs, Fin.sum_univ_succ]

omit [Finite F] in
/-- For a fixed secret `x`, the coalition's shares determine the polynomial: the `d` shares and
the value `x` at `0` are `d + 1` distinct interpolation points. -/
theorem sharesOf_injective (P : Points d F) (x : F) : Function.Injective (sharesOf P x) := by
  intro t₁ t₂ h
  let v : Option (Fin d) → F := fun o => o.elim 0 P.pt
  have hv : Set.InjOn v (Finset.univ : Finset (Option (Fin d))) := by
    rintro (_ | a) _ (_ | b) _ hab
    · rfl
    · exact absurd hab.symm (P.pt_ne_zero b)
    · exact absurd hab (P.pt_ne_zero a)
    · simp only [v, Option.elim_some] at hab
      rw [P.pt_injective hab]
  have hcard : d + 1 ≤ (Finset.univ : Finset (Option (Fin d))).card := by simp
  have := eq_of_evalCoeffs_eq hv hcard (a := (Fin.cons x t₁ : Fin (d + 1) → F))
    (b := Fin.cons x t₂) (by
      rintro (_ | j) _
      · simp only [v, Option.elim_none]
        rw [evalCoeffs_zero, evalCoeffs_zero]; simp
      · exact congrFun h j)
  funext k
  simpa using congrFun this k.succ

/-- For a fixed secret, every share vector arises from exactly one polynomial. -/
theorem sharesOf_bijective (P : Points d F) (x : F) : Function.Bijective (sharesOf P x) :=
  Finite.injective_iff_bijective.mp (sharesOf_injective P x)

theorem evalTail_bijective (P : Points d F) : Function.Bijective (evalTail P) := by
  refine Finite.injective_iff_bijective.mp fun a b h => sharesOf_injective P 0 ?_
  rw [sharesOf_eq, sharesOf_eq, h]

/-- The inverse of the evaluation map: the paper's Lagrange coefficients `λₖᵢ`, as a linear
map. It depends only on the public points. -/
noncomputable def interp (P : Points d F) : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
  LinearEquiv.ofBijective (evalTail P) (evalTail_bijective P)

/-- The simulator's commitment (KG20 App. A.1, steps 2–3): `φ₀ = ω` and, for `k ≥ 1`,
`φₖ = ∑ᵢ λₖᵢ • (x̄ᵢ • g) - λₖ₀ • ω`, computed from `ω` and the simulated shares only. -/
noncomputable def simCommit (g : G) (P : Points d F) (ω : G) (xbar : Fin d → F) :
    Fin (d + 1) → G :=
  Fin.cons ω fun k =>
    (∑ j, ((interp P).symm (Pi.single j 1) k) • (xbar j • g)) -
      ((interp P).symm (fun _ => 1) k) • ω

/-- `SimKeyGen` places the challenge `ω` as the honest participant's `φ₀`. -/
@[simp] theorem simCommit_zero (g : G) (P : Points d F) (ω : G) (xbar : Fin d → F) :
    simCommit g P ω xbar 0 = ω := by
  simp [simCommit]

/-- **Interpolation in the exponent is exact.** On the real shares of the polynomial with secret
`x`, the simulator's commitment computed from `ω = x • g` is the real commitment. -/
theorem simCommit_sharesOf (g : G) (P : Points d F) (x : F) (tail : Fin d → F) :
    simCommit g P (x • g) (sharesOf P x tail) = commit g (Fin.cons x tail) := by
  set xbar := sharesOf P x tail
  have hdecomp : xbar = ∑ j, xbar j • (Pi.single j (1 : F) : Fin d → F) := by
    funext m; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : xbar - x • (fun _ => (1 : F)) = evalTail P tail := by
    funext j; simp [xbar, sharesOf_eq]
  have hinv : (interp P).symm (xbar - x • fun _ => (1 : F)) = tail := by
    rw [hlin]; exact (interp P).symm_apply_apply tail
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [simCommit, commit]
  · simp only [simCommit, commit, Fin.cons_succ]
    rw [← hinv, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_eq_mul,
      mul_comm x, mul_smul]
    congr 1
    conv_rhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

variable [SampleableType F]

/-- The real view of an honest participant with secret `x` (KG20 Fig. 1, Round 1 and the
Round-2 shares to the coalition): `a₁, …, a_d, k ←$ F`, and the random-oracle challenge
`c ←$ F` at the fresh point `(i, Φ, x • g, k • g)`. -/
noncomputable def realView (g : G) (P : Points d F) (x : F) : ProbComp (View d F G) :=
  (fun p : (Fin d → F) × F × F =>
      (commit g (Fin.cons x p.1), sharesOf P x p.1, p.2.1 • g, p.2.2, p.2.1 + x * p.2.2)) <$>
    ($ᵗ ((Fin d → F) × F × F))

/-- The KeyGen simulator `SimKeyGen` of KG20 App. A.1, run on the challenge `ω`:
`x̄ ←$ F^d`, `c, z ←$ F`, commitment `simCommit ω x̄`, proof `(z • g - c • ω, c, z)`. -/
noncomputable def simView (g : G) (P : Points d F) (ω : G) : ProbComp (View d F G) :=
  (fun p : (Fin d → F) × F × F =>
      (simCommit g P ω p.1, p.1, p.2.2 • g - p.2.1 • ω, p.2.1, p.2.2)) <$>
    ($ᵗ ((Fin d → F) × F × F))

/-- The change of variables relating the two: `(tail, k, c) ↦ (shares, c, k + x c)`. -/
def coupling (P : Points d F) (x : F) : (Fin d → F) × F × F → (Fin d → F) × F × F :=
  fun p => (sharesOf P x p.1, p.2.2, p.2.1 + x * p.2.2)

omit [SampleableType F] in
theorem coupling_bijective (P : Points d F) (x : F) : Function.Bijective (coupling P x) := by
  have hpair : Function.Bijective fun q : F × F => (q.2, q.1 + x * q.2) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun r => (r.2 - x * r.1, r.1), fun q => ?_, fun r => ?_⟩
    · simp
    · simp
  exact (sharesOf_bijective P x).prodMap hpair

/-- **Perfect simulation of an honest participant (KG20 App. A.1).** For every secret `x`, the
coalition's view of the honest participant has exactly the distribution of `SimKeyGen` run on
`ω = x • g`. -/
theorem realView_evalDistEq_simView (g : G) (P : Points d F) (x : F) :
    realView g P x =ᵈ simView g P (x • g) := by
  have hcomp : (fun p : (Fin d → F) × F × F =>
        ((commit g (Fin.cons x p.1), sharesOf P x p.1, p.2.1 • g, p.2.2, p.2.1 + x * p.2.2) :
          View d F G)) =
      (fun p : (Fin d → F) × F × F =>
        ((simCommit g P (x • g) p.1, p.1, p.2.2 • g - p.2.1 • (x • g), p.2.1, p.2.2) :
          View d F G)) ∘ coupling P x := by
    funext p
    simp only [Function.comp, coupling, simCommit_sharesOf]
    congr 2
    rw [add_smul, smul_smul, mul_comm x, add_sub_cancel_right]
  unfold realView simView
  rw [hcomp, comp_map]
  exact EvalDistEq.map_congr _ (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (coupling_bijective P x))

/-- **Shamir privacy.** The `t - 1` shares that an honest participant sends to the coalition
have the same distribution whatever its secret is. -/
theorem shares_evalDistEq (g : G) (P : Points d F) (x x' : F) :
    (fun v : View d F G => v.2.1) <$> realView g P x =ᵈ
      (fun v : View d F G => v.2.1) <$> realView g P x' := by
  have h : ∀ y : F, (fun v : View d F G => v.2.1) <$> simView g P (y • g) =
      (fun p : (Fin d → F) × F × F => p.1) <$> ($ᵗ ((Fin d → F) × F × F)) := by
    intro y; simp only [simView, Functor.map_map]
  exact ((EvalDistEq.map_congr _ (realView_evalDistEq_simView g P x)).trans
    (by rw [h, ← h x'])).trans (EvalDistEq.map_congr _ (realView_evalDistEq_simView g P x')).symm

/-- Any oracle-free continuation of the view has the same output distribution on the real view and
on `SimKeyGen(x • g)`. (For adversaries with oracle access, see
`Frost.DKG.Secrecy.realGame_evalDistEq_simGame`.) -/
theorem realView_bind_evalDistEq {β : Type} (g : G) (P : Points d F) (x : F)
    (adv : View d F G → ProbComp β) :
    (realView g P x >>= adv) =ᵈ (simView g P (x • g) >>= adv) :=
  EvalDistEq.bind_left (realView_evalDistEq_simView g P x) adv

end Frost.DKG.Sim
