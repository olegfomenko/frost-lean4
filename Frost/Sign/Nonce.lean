import Frost.Sign.Protocol
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # Single-use nonces against a malicious aggregator (G5)

  KG20 §5.2: "each nonce and commitment share … must be used at most once"; "an accidentally
  reused `(dᵢⱼ, eᵢⱼ)` can lead to exposure of the participant's long-term secret `sᵢ`"; and "if
  SA chooses to re-use a commitment set `(Dᵢ, Eᵢ)` … the participant `Pᵢ` aborting".

  We model an honest signer facing an **arbitrary sequence** of requests `(m, B)` from a possibly
  malicious aggregator: each successful request deletes the pair it used (Fig. 3 step 6).

  Checked claims:

  * `usedPairs_nodup`, `usedPairs_subset`: over any request sequence, the pairs an honest signer
    uses are distinct and come from its preprocessed list, given that list has no repeated pair.
  * `preprocess_not_nodup_prob_le`: Fig. 2 preprocessing (`π` uniform pairs) produces a repeated
    pair with probability at most `π² / |F|²`, so that hypothesis fails only with that probability.
  * `preprocess_reuse_prob_le`: composed — after preprocessing, for any request sequence (even
    chosen as a function of the pairs), the signer reuses a pair with probability at most
    `π² / |F|²`.
  * `used_not_mem_stateAfter`, `reuse_rejected`: once the signer has used a pair, it is gone from
    its state after **any** further requests. With `g` a generator, any later request presenting
    that pair's commitments is refused.
  * `nonce_reuse_reveals_share`: why deletion matters. Three shares made with the **same** nonce
    pair, with binding factors and effective challenges `λₖ cₖ` in general position (even for
    different signing sets), determine `sᵢ`.
-/

namespace Frost.Sign

open Frost.DKG

variable {F G M : Type*} [Field F] [AddCommGroup G] [Module F G] {n : ℕ} [DecidableEq G]
  [DecidableEq F]

/-- The nonce pairs an honest signer `i` uses while answering the requests `reqs` in order,
starting from unused pairs `st`. Each answered request deletes its pair, exactly as `signShare`
returns `st.erase p`; a refused request leaves the state unchanged. -/
def usedPairs (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n) :
    List (NoncePair F) → List (M × CommitmentList n G) → List (NoncePair F)
  | _, [] => []
  | st, (m, B) :: rs =>
    match selectPair g MsgValid i st m B with
    | .ok p => p :: usedPairs g MsgValid i (st.erase p) rs
    | .error _ => usedPairs g MsgValid i st rs

/-- Every pair a signer uses comes from its preprocessed list. -/
theorem usedPairs_subset (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n) :
    ∀ (reqs : List (M × CommitmentList n G)) (st : List (NoncePair F)),
      ∀ p ∈ usedPairs g MsgValid i st reqs, p ∈ st
  | [], _ => by simp [usedPairs]
  | (m, B) :: rs, st => by
    intro p hp
    simp only [usedPairs] at hp
    rcases h : selectPair g MsgValid i st m B with a | q
    · rw [h] at hp; exact usedPairs_subset g MsgValid i rs st p hp
    · rw [h] at hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact (selectPair_eq_ok g MsgValid i st m B p h).2.2.1
      · exact List.mem_of_mem_erase (usedPairs_subset g MsgValid i rs _ p hp')

/-- **Single use.** If the preprocessed list has no repeated pair, the pairs used over any
sequence of requests are pairwise distinct: no nonce pair is ever used twice, whatever the
aggregator requests. -/
theorem usedPairs_nodup (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n) :
    ∀ (reqs : List (M × CommitmentList n G)) (st : List (NoncePair F)), st.Nodup →
      (usedPairs g MsgValid i st reqs).Nodup
  | [], _, _ => by simp [usedPairs]
  | (m, B) :: rs, st, hst => by
    simp only [usedPairs]
    rcases h : selectPair g MsgValid i st m B with a | p
    · exact usedPairs_nodup g MsgValid i rs st hst
    · refine List.nodup_cons.2 ⟨fun hp => ?_, usedPairs_nodup g MsgValid i rs _ (hst.erase p)⟩
      exact (List.Nodup.not_mem_erase hst) (usedPairs_subset g MsgValid i rs _ p hp)

/-- The signer's state after answering the requests `reqs` in order, starting from `st`. It
evolves exactly as `signShare` returns it: `st.erase p` after a successful request, unchanged after
a refused one. -/
def stateAfter (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n) :
    List (NoncePair F) → List (M × CommitmentList n G) → List (NoncePair F)
  | st, [] => st
  | st, (m, B) :: rs =>
    match selectPair g MsgValid i st m B with
    | .ok p => stateAfter g MsgValid i (st.erase p) rs
    | .error _ => stateAfter g MsgValid i st rs

/-- The state only ever loses pairs. -/
theorem stateAfter_subset (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n) :
    ∀ (reqs : List (M × CommitmentList n G)) (st : List (NoncePair F)),
      ∀ p ∈ stateAfter g MsgValid i st reqs, p ∈ st
  | [], _ => fun _ h => h
  | (m, B) :: rs, st => by
    intro p hp
    simp only [stateAfter] at hp
    rcases h : selectPair g MsgValid i st m B with a | q
    · rw [h] at hp; exact stateAfter_subset g MsgValid i rs st p hp
    · rw [h] at hp
      exact List.mem_of_mem_erase (stateAfter_subset g MsgValid i rs _ p hp)

/-- **A used pair is gone for good.** If the preprocessed list has no repeated pair, a pair used
while answering `reqs` is not in the state after `reqs`. So no later request can select it. -/
theorem used_not_mem_stateAfter (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid]
    (i : Fin n) :
    ∀ (reqs : List (M × CommitmentList n G)) (st : List (NoncePair F)), st.Nodup →
      ∀ p ∈ usedPairs g MsgValid i st reqs, p ∉ stateAfter g MsgValid i st reqs
  | [], _, _ => by simp [usedPairs]
  | (m, B) :: rs, st, hst => by
    intro p hp hmem
    simp only [usedPairs, stateAfter] at hp hmem
    rcases h : selectPair g MsgValid i st m B with a | q
    · rw [h] at hp hmem
      exact used_not_mem_stateAfter g MsgValid i rs st hst p hp hmem
    · rw [h] at hp hmem
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact (List.Nodup.not_mem_erase hst)
          (stateAfter_subset g MsgValid i rs _ p hmem)
      · exact used_not_mem_stateAfter g MsgValid i rs _ (hst.erase q) p hp' hmem

/-- **Reused commitments are rejected, at any later time.** With `g` a generator and no repeated
preprocessed pair, suppose the signer used pair `p` while answering `reqs`. Then a later request
`(m', B')` whose entry for `i` carries `p`'s commitments `(p.d • g, p.e • g)` is refused, so
`selectPair` on the state after `reqs` does not succeed. -/
theorem reuse_rejected (g : G) (hg : IsGenerator F g) (MsgValid : M → Prop)
    [DecidablePred MsgValid] (i : Fin n) (st : List (NoncePair F)) (hst : st.Nodup)
    (reqs : List (M × CommitmentList n G)) (p : NoncePair F)
    (hp : p ∈ usedPairs g MsgValid i st reqs) (m' : M) (B' : CommitmentList n G)
    (e' : Entry n G) (he' : e' ∈ B') (hid : e'.id = i) (hDE : e'.D = p.d • g ∧ e'.E = p.e • g)
    (q : NoncePair F)
    (hq : selectPair g MsgValid i (stateAfter g MsgValid i st reqs) m' B' = .ok q) : False := by
  obtain ⟨_, hWF', hq_mem, e'', he''B', he''i, hqm⟩ := selectPair_eq_ok g MsgValid i _ m' B' q hq
  have : e'' = e' := List.inj_on_of_nodup_map hWF'.1 he''B' he' (he''i.trans hid.symm)
  subst this
  have hqp : q = p := by
    have hd : q.d = p.d := hg.smul_gen_injective_iff.1 (hqm.1.trans hDE.1)
    have he : q.e = p.e := hg.smul_gen_injective_iff.1 (hqm.2.trans hDE.2)
    cases q; cases p; simp_all
  subst hqp
  exact used_not_mem_stateAfter g MsgValid i reqs st hst q hp hq_mem

omit [DecidableEq G] [DecidableEq F] in
/-- **Nonce reuse leaks the secret share (§5.2).** Suppose three shares
`zₖ = d + e ρₖ + s uₖ` (`k = 0, 1, 2`) are made with one nonce pair `(d, e)`, where
`uₖ = λₖ cₖ` is the effective challenge of session `k` (the signing sets may differ), and the
vectors `(1, ρₖ, uₖ)` are linearly independent. Then any `(d', e', s')` explaining the same three
shares has `s' = s`: the shares determine `s`. -/
theorem nonce_reuse_reveals_share (ρ u : Fin 3 → F)
    (hdet : (!![1, ρ 0, u 0; 1, ρ 1, u 1; 1, ρ 2, u 2] : Matrix (Fin 3) (Fin 3) F).det ≠ 0)
    (d e s d' e' s' : F)
    (h : ∀ k, d + e * ρ k + s * u k = d' + e' * ρ k + s' * u k) : s = s' := by
  set Mx : Matrix (Fin 3) (Fin 3) F := !![1, ρ 0, u 0; 1, ρ 1, u 1; 1, ρ 2, u 2]
  have hinj : Function.Injective Mx.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det Mx).2 hdet.isUnit)
  have hv : Mx.mulVec ![d, e, s] = Mx.mulVec ![d', e', s'] := by
    funext k
    fin_cases k
    · simp [Mx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h 0
    · simp [Mx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h 1
    · simp [Mx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination h 2
  exact congrFun (hinj hv) 2

section Preprocess

open OracleComp
open scoped ENNReal

omit [DecidableEq G] [DecidableEq F] [AddCommGroup G] [Module F G] in
/-- For `j ≠ k`, the functions `f : Fin π → α` with `f j = f k`, paired with a value, are in
bijection with all functions, by overwriting `f k`. Hence `|{f | f j = f k}| · |α| = |α|^π`. -/
theorem card_eq_coord_mul {α : Type*} [Fintype α] [DecidableEq α] {π : ℕ} {j k : Fin π}
    (hjk : j ≠ k) :
    (Finset.univ.filter fun f : Fin π → α => f j = f k).card * Fintype.card α =
      Fintype.card α ^ π := by
  let e : {f : Fin π → α // f j = f k} × α ≃ (Fin π → α) :=
    { toFun := fun x => Function.update x.1.1 k x.2
      invFun := fun f => (⟨Function.update f k (f j), by simp [Function.update_of_ne hjk]⟩, f k)
      left_inv := fun ⟨⟨f, hf⟩, a⟩ => by
        refine Prod.ext (Subtype.ext ?_) (by simp)
        change Function.update (Function.update f k a) k (Function.update f k a j) = f
        rw [Function.update_idem, Function.update_of_ne hjk, hf, Function.update_eq_self]
      right_inv := fun f => by simp }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at this
  exact this

omit [DecidableEq G] [DecidableEq F] [AddCommGroup G] [Module F G] in
/-- At most `π² · |α|^π / |α|` functions `Fin π → α` are not injective (union bound over pairs of
positions). -/
theorem card_not_injective_mul_le {α : Type*} [Fintype α] [DecidableEq α] (π : ℕ) :
    (Finset.univ.filter fun f : Fin π → α => ¬ Function.Injective f).card * Fintype.card α ≤
      π * π * Fintype.card α ^ π := by
  have hsub : (Finset.univ.filter fun f : Fin π → α => ¬ Function.Injective f) ⊆
      (Finset.univ.offDiag : Finset (Fin π × Fin π)).biUnion
        fun jk => Finset.univ.filter fun f : Fin π → α => f jk.1 = f jk.2 := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Injective, not_forall]
      at hf
    obtain ⟨j, k, hjk, hne⟩ := hf
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨(j, k), hne, hjk⟩
  calc (Finset.univ.filter fun f : Fin π → α => ¬ Function.Injective f).card * Fintype.card α
      ≤ (∑ jk ∈ (Finset.univ.offDiag : Finset (Fin π × Fin π)),
          (Finset.univ.filter fun f : Fin π → α => f jk.1 = f jk.2).card) * Fintype.card α :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ jk ∈ (Finset.univ.offDiag : Finset (Fin π × Fin π)), Fintype.card α ^ π := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun jk hjk => card_eq_coord_mul ?_
        exact (Finset.mem_offDiag.1 hjk).2.2
    _ ≤ π * π * Fintype.card α ^ π := by
        rw [Finset.sum_const, smul_eq_mul]
        gcongr
        calc (Finset.univ.offDiag : Finset (Fin π × Fin π)).card
            ≤ (Finset.univ : Finset (Fin π × Fin π)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = π * π := by simp

variable {K : Type} [Field K] [Fintype K] [SampleableType K]

/-- **Preprocessing (Fig. 2).** Sample `π` nonce pairs uniformly; the signer stores them as its
list of unused pairs. (Fig. 2 samples from `ℤ_q* × ℤ_q*`; here from `K × K`.) -/
noncomputable def preprocess (π : ℕ) : ProbComp (List (NoncePair K)) :=
  (fun f : Fin π → K × K => List.ofFn fun j => (⟨(f j).1, (f j).2⟩ : NoncePair K)) <$>
    ($ᵗ (Fin π → K × K))

/-- **Preprocessed pairs repeat only with small probability.** The list produced by `preprocess π`
has a repeated pair with probability at most `π² / |K|²`. Outside that event, `usedPairs_nodup`
and `reuse_rejected` apply. -/
theorem preprocess_not_nodup_prob_le (π : ℕ) :
    Pr{let st ← preprocess (K := K) π}[¬ st.Nodup] ≤
      ((π * π : ℕ) : ℝ≥0∞) / (Fintype.card K * Fintype.card K : ℕ) := by
  classical
  have hmk : Function.Injective fun q : K × K => (⟨q.1, q.2⟩ : NoncePair K) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp_all
  have hiff : ∀ f : Fin π → K × K,
      (¬ (List.ofFn fun j => (⟨(f j).1, (f j).2⟩ : NoncePair K)).Nodup) ↔
        ¬ Function.Injective f := by
    intro f
    rw [List.nodup_ofFn]
    exact not_congr ⟨fun h => fun a b hab => h (by simp [hab]),
      fun h => (hmk.comp h)⟩
  unfold preprocess
  rw [prEvent_map]
  simp only [hiff]
  rw [SampleableType.prEvent_uniformSample]
  set N := Fintype.card (K × K)
  have hN : N = Fintype.card K * Fintype.card K := Fintype.card_prod _ _
  have hNpos : 0 < N := Fintype.card_pos
  have hcard : Fintype.card (Fin π → K × K) = N ^ π := by simp [N]
  rw [hcard, ← hN]
  have key : (Finset.univ.filter fun f : Fin π → K × K => ¬ Function.Injective f).card * N ≤
      π * π * N ^ π := card_not_injective_mul_le (α := K × K) π
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hP0 : ((N ^ π : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_pos hNpos π).ne'
  have hPt : ((N ^ π : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set c := (Finset.univ.filter fun f : Fin π → K × K => ¬ Function.Injective f).card
  calc (c : ℝ≥0∞) / ((N ^ π : ℕ) : ℝ≥0∞)
      = ((c : ℝ≥0∞) * N) / (((N ^ π : ℕ) : ℝ≥0∞) * N) :=
        (ENNReal.mul_div_mul_right _ _ hN0 hNt).symm
    _ ≤ (((π * π : ℕ) : ℝ≥0∞) * ((N ^ π : ℕ) : ℝ≥0∞)) / (((N ^ π : ℕ) : ℝ≥0∞) * N) :=
        ENNReal.div_le_div_right (by exact_mod_cast key) _
    _ = ((π * π : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
        rw [mul_comm (((N ^ π : ℕ) : ℝ≥0∞)) (N : ℝ≥0∞)]
        exact ENNReal.mul_div_mul_right _ _ hP0 hPt

/-- **No nonce reuse after preprocessing, except with probability `π²/|F|²`.** Run Fig. 2
preprocessing, then let the aggregator choose **any** request sequence, even as a function of the
preprocessed pairs themselves. The honest signer uses some pair twice with probability at most
`π² / |F|²`. -/
theorem preprocess_reuse_prob_le {G' M' : Type} [AddCommGroup G'] [Module K G'] [DecidableEq G']
    [DecidableEq K] {n : ℕ} (g : G') (MsgValid : M' → Prop) [DecidablePred MsgValid] (i : Fin n)
    (π : ℕ) (reqsOf : List (NoncePair K) → List (M' × CommitmentList n G')) :
    Pr{let st ← preprocess (K := K) π}[¬ (usedPairs g MsgValid i st (reqsOf st)).Nodup] ≤
      ((π * π : ℕ) : ℝ≥0∞) / (Fintype.card K * Fintype.card K : ℕ) :=
  (prEvent_mono_of_support _ _ _ fun st _ h hst =>
    h (usedPairs_nodup g MsgValid i (reqsOf st) st hst)).trans
    (preprocess_not_nodup_prob_le π)

end Preprocess

end Frost.Sign
