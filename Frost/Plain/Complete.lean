import Frost.Plain.PedPoP.Game
import Frost.Sign.Protocol

/-!
  # Plain FROST (Phase 4): the honest flow passes every check, and the game signs as the library

  Sanity results for the game `realGame` (they rule out a game whose honest oracles never answer,
  and a game whose signing formula differs from Fig. 3, either of which would make
  `plainFrost_omdl` say less than it seems):

  * `findPair_isSome`, `signH_some`: an honest signer answers a well-formed request listing one of
    its published, unused pairs;
  * `aggregate_valid`: the honest responses `zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of a signing set of at
    least `t` participants with Shamir shares of `f` sum to a valid Schnorr signature for
    `Y = f(0) • g`;
  * the bridge to the signing library `Frost.Sign` (Fig. 3): for an ordered commitment list `B`
    with distinct signers and its translation `toCL B`, the game's signing set, Lagrange
    coefficients and group commitment are the library's (`sset_toCL`, `lamS_toCL`,
    `groupR_toCL`), the game's response is the library's `shareValue` (`signH_response_eq`), and
    the game's verification check is `SchnorrValid` (`win_check_iff`), for the hashes
    `H₁(ℓ, m, B) = H(ℓ, m, toCL B)` and `H₂ = H` on the right;
  * PedPoP KeyGen (`Frost.Plain.PedPoP`): an honestly formed broadcast passes the proof check
    (`kgOk_honest`), and honestly computed shares pass the Feldman check (`feldOk_honest`), so a
    forger that runs its corrupted participants honestly reaches the signing phase.
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG Frost.Sign

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] in
/-- A published, unused pair listed in `B` is found. -/
theorem findPair_isSome (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (i : Fin n) (B : CL n G)
    (j : ℕ) (hj : j < st.pub i) (hu : (i, j) ∉ st.used) (hB : B i = some (cp i j)) :
    (findPair cp st i B).isSome := by
  unfold findPair
  rw [List.find?_isSome]
  exact ⟨j, List.mem_range.2 hj, by simp [hu, hB]⟩

variable (e : Fin d ↪ Fin n)

omit [DecidableEq F] [DecidableEq M] in
/-- An honest signer answers when a pair is found and every listed commitment is non-zero. -/
theorem signH_some (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F) (i : Fin n) (m : M)
    (B : CL n G) (st : PSt n F G M) (j : ℕ) (hi : i ∉ corrSet e)
    (hj : findPair (cpair S ns) st i B = some j) (hnz : NZ B) :
    ∀ x ∈ support (signH S e sh Y ns i m B st), x.1.isSome := by
  intro x hx
  simp only [signH, hi, ite_false, hj, hnz, ite_true] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, _, _, rfl⟩ := hx
  rfl

omit [DecidableEq F] [DecidableEq G] in
/-- **The honest responses aggregate to a valid signature.** For a list `B` whose signing set has
at least `t = d + 1` members, Shamir shares `sₗ = f(pt l)`, nonces `(dₗ, eₗ)` committed in `B`, any
binding factors `ρs` and challenge `c`, the responses `zₗ = dₗ + eₗ ρₗ + λₗ sₗ c` of `signH` satisfy
`(∑ zₗ) • g = R + c • Y` with `R = groupR B ρs` and `Y = f(0) • g`. -/
theorem aggregate_valid (f : Fin (d + 1) → F) (B : CL n G) (hS : d + 1 ≤ (sset B).card)
    (dn en : Fin n → F) (hB : ∀ l p, B l = some p → p = (dn l • S.g, en l • S.g))
    (ρs : List F) (c : F) :
    (∑ l ∈ sset B, (dn l + en l * ρs.getD l 0 + lamS S B l * evalCoeffs f (S.pt l) * c)) • S.g =
      groupR B ρs + c • (evalCoeffs f 0 • S.g) := by
  have hlag : ∑ l ∈ sset B, lamS S B l * evalCoeffs f (S.pt l) = evalCoeffs f 0 :=
    sum_lagrangeAtZero_mul_evalCoeffs (S.pt_injective.injOn) hS f
  have hR : groupR B ρs = ∑ l ∈ sset B, (dn l + en l * ρs.getD l 0) • S.g := by
    rw [groupR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => (B l).isSome)]
    have h0 : ∑ l ∈ Finset.univ.filter (fun l => ¬ (B l).isSome),
        (B l).elim 0 (fun p => p.1 + ρs.getD l 0 • p.2) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        simp only [Finset.mem_filter, Option.not_isSome_iff_eq_none] at hl; simp [hl.2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [sset, Finset.mem_filter, Option.isSome_iff_exists] at hl
    obtain ⟨p, hp⟩ := hl.2
    rw [hp, hB l p hp]
    simp only [Option.elim_some, add_smul, mul_smul]
    rw [smul_comm (ρs.getD l 0) (en l)]
  rw [hR, ← hlag, Finset.sum_smul, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_smul, mul_comm (lamS S B l * evalCoeffs f (S.pt l)) c, mul_smul]

/-! ## The bridge to the signing library -/

/-- The game's commitment list of an ordered commitment list: `ℓ ↦ (Dₗ, Eₗ)` if listed. -/
def toCL (B : CommitmentList n G) : CL n G :=
  fun l => (B.find? fun x => decide (x.id = l)).map fun x => (x.D, x.E)

omit [DecidableEq F] [DecidableEq M] [AddCommGroup G] [DecidableEq G] in
theorem toCL_isSome (B : CommitmentList n G) (l : Fin n) :
    (toCL B l).isSome ↔ l ∈ signers B := by
  simp only [toCL, Option.isSome_map, List.find?_isSome, signers, List.mem_toFinset,
    List.mem_map, decide_eq_true_eq]

omit [DecidableEq F] [DecidableEq M] [DecidableEq G] [AddCommGroup G] in
/-- The signing sets agree. -/
theorem sset_toCL (B : CommitmentList n G) : sset (toCL B) = signers B := by
  classical
  ext l; simp [sset, toCL_isSome]

omit [DecidableEq F] [DecidableEq M] [DecidableEq G] in
/-- The Lagrange coefficients agree. -/
theorem lamS_toCL (B : CommitmentList n G) (i : Fin n) : lamS S (toCL B) i = lam S B i := by
  classical
  simp [lamS, lam, sset_toCL]

omit [Field F] [Module F G] [DecidableEq F] [DecidableEq M] [DecidableEq G] in
/-- A sum over the participants of the entry listed for each is the sum over the list, when
the list's signers are distinct. -/
theorem sum_find_eq (B : CommitmentList n G) (hB : (B.map Entry.id).Nodup) (φ : Entry n G → G) :
    ∑ l : Fin n, (B.find? fun x => decide (x.id = l)).elim 0 φ = (B.map φ).sum := by
  induction B with
  | nil => simp
  | cons x B ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hB
    have hnone : (B.find? fun y => decide (y.id = x.id)) = none := by
      rw [List.find?_eq_none]
      intro y hy hyx
      exact hB.1 ⟨y, hy, of_decide_eq_true hyx⟩
    have hsplit : ∀ l : Fin n, ((x :: B).find? fun y => decide (y.id = l)).elim 0 φ =
        (if l = x.id then φ x else 0) + (B.find? fun y => decide (y.id = l)).elim 0 φ := by
      intro l
      by_cases hl : l = x.id
      · subst hl; simp [hnone]
      · have : ¬ x.id = l := fun h => hl h.symm
        simp [this, hl]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      List.map_cons, List.sum_cons, ih hB.2]

omit [DecidableEq F] [DecidableEq M] [DecidableEq G] in
/-- **The group commitments agree**, for binding factors `ρs` that are the library's
`H₁(ℓ, m, B)` on the signing set. -/
theorem groupR_toCL (H₁ : BindingHash n F G M) (m : M) (B : CommitmentList n G)
    (hB : (B.map Entry.id).Nodup) (ρs : List F)
    (hρ : ∀ l ∈ signers B, ρs.getD l 0 = H₁ l m B) :
    groupR (toCL B) ρs = groupCommitment H₁ m B := by
  classical
  have hfind : ∀ l : Fin n, (toCL B l).elim 0 (fun p => p.1 + ρs.getD l 0 • p.2) =
      (B.find? fun x => decide (x.id = l)).elim 0 (fun x => entryCommitment H₁ m B x) := by
    intro l
    cases h : B.find? (fun x => decide (x.id = l)) with
    | none => simp [toCL, h]
    | some x =>
      have hxl : x.id = l :=
          of_decide_eq_true (List.find?_some (p := fun y : Entry n G => decide (y.id = l)) h)
      have hxB : x ∈ B := List.mem_of_find?_eq_some h
      have hl : l ∈ signers B := by
        simp only [signers, List.mem_toFinset, List.mem_map]; exact ⟨x, hxB, hxl⟩
      simp only [toCL, h, Option.map_some, Option.elim_some, entryCommitment, bindingFactor]
      rw [hρ l hl, hxl]
  rw [groupR, Finset.sum_congr rfl fun l _ => hfind l, sum_find_eq B hB, groupCommitment]

omit [DecidableEq F] [DecidableEq M] [DecidableEq G] in
/-- **The game's response is the library's `shareValue`** (Fig. 3 step 5), for the hashes
`H₁(ℓ, m, B) = H(ℓ, m, toCL B)`, `H₂ = H` on the right, binding factors read from `H` and no key
offset. -/
theorem signH_response_eq (H : PD n G M → F) (Y : G) (i : Fin n) (s : F) (p : NoncePair F) (m : M)
    (B : CommitmentList n G) (hB : (B.map Entry.id).Nodup) (hi : i ∈ signers B) (ρs : List F)
    (hρ : ∀ l ∈ signers B, ρs.getD l 0 = H (.inl (l, m, toCL B))) :
    p.d + p.e * ρs.getD i 0 + lamS S (toCL B) i * (s + 0) *
        H (.inr (groupR (toCL B) ρs, Y + (0 : F) • S.g, m)) =
      shareValue S (fun l m B => H (.inl (l, m, toCL B))) (fun R Y m => H (.inr (R, Y, m))) Y i s
        p m B := by
  classical
  rw [groupR_toCL (fun l m B => H (.inl (l, m, toCL B))) m B hB ρs hρ, lamS_toCL, hρ i hi]
  simp [shareValue, challenge, bindingFactor]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- **The game's verification check is `SchnorrValid`**, for `H₂ = H` on the right. -/
theorem win_check_iff (H : PD n G M → F) (Y R : G) (m : M) (z : F) :
    z • S.g = R + H (.inr (R, Y, m)) • Y ↔
      SchnorrValid S.g (fun R Y m => H (.inr (R, Y, m))) Y m ⟨R, z⟩ :=
  Iff.rfl

end Frost.Plain

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d : ℕ}

/-- An honestly formed broadcast (Feldman commitment of `a`, proof nonce `k`, response
`k + a₀ c` for the challenge `c`) passes the proof check. -/
theorem kgOk_honest (g : G) (bc : Fin n → Round1Msg (d + 1) F G) (l : Fin n) (a : Fin (d + 1) → F)
    (k c : F) (hl : bc l = ⟨commit g a, ⟨k • g, k + a 0 * c⟩⟩) : kgOk g bc l c := by
  simp only [kgOk, hl, commit, add_smul, mul_smul, smul_comm c (a 0)]

variable [DecidableEq G] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq G] in
/-- Shares computed honestly from the committed polynomials pass every Feldman check. -/
theorem feldOk_honest (bc : Fin n → Round1Msg (d + 1) F G) (b : Fin n → Fin (d + 1) → F)
    (hb : ∀ l, (bc l).commitment = commit S.g (b l)) :
    FeldOk S e bc (fun l i => evalCoeffs (b l) (S.pt i)) := by
  intro l _ i _
  rw [hb l]
  exact shareValid_honest S.g (b l) (S.pt i)

end Frost.Plain.PedPoP
