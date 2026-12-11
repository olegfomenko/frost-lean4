import Frost.DKG.Execution

/-!
  # KeyGen against a malicious adversary: agreement, consistency, identifiable abort

  Properties of every execution, quantified over **every** adversary strategy and **every** hash
  function, and not needing `|corrupt| < t`. These are the information-theoretic guarantees KG20
  relies on from Feldman VSS under the consistent-broadcast and secure-channel assumptions
  (T2–T4); none uses a computational assumption.

  Checked claims:

  * `agreement` (P3): all participants that finish agree on the group key and on the table of
    verification shares. This holds by construction once broadcast is consistent (T2):
    everyone runs `finalize` on the same broadcast.
  * `verificationShare_self` and `verificationShare_eq` (P2): the public verification share of
    an honest participant that finished is its secret share times `g`, in **every** finishing
    participant's table.
  * `sum_lagrange_verificationShares` (P2): for any `t` participants, the verification shares
    interpolate in the exponent to the group key, whatever the corrupted parties sent.
  * `no_false_blame` (P5): a participant running the protocol only ever blames corrupted
    participants. Accusations made by corrupted participants are outside the model.
  * `round1_abort_agreement`: honest participants abort in Round 1 together.
  * `honest_shares_reconstruct`, `succeeded_honest_reconstruct`: honest participants' actual
    secret-share outputs reconstruct the discrete log of the group key. In particular, when
    the execution `Succeeded` and at least `t` participants are honest, the honest
    participants together hold the key.
  * `all_finish_of_no_corruption`: with no corruption, nobody aborts.
  * `committed_secret` (P4): with `g` a generator, the broadcasts determine a unique coefficient
    vector `A` with `commit g A = ∑ₗ Cₗ`; the group key is `A 0 • g`, every honest participant
    that finishes holds `A(pt i)`, and every verification share is `A(pt j) • g`. The last
    conjunct (any `t` evaluations of `A` reconstruct `A 0`) is Shamir reconstruction on `A`;
    `honest_shares_reconstruct` is its statement about actual outputs.
-/

namespace Frost.DKG

open Finset

variable {F G Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]
  [DecidableEq G]

namespace Execution

variable (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (coins : HonestCoins n t F)
  (A : Adversary n t F G)

/-- **Agreement.** Any two participants that finish output the same group key and the same
verification-share table. (By construction: both run `finalize` on the one consistent
broadcast.) -/
theorem agreement {i j : Fin n} {o₁ o₂ : KeyShare n F G}
    (h₁ : output S H coins A i = .ok o₁) (h₂ : output S H coins A j = .ok o₂) :
    o₁.groupKey = o₂.groupKey ∧ o₁.verificationShares = o₂.verificationShares := by
  rw [eq_finalize_of_output S H coins A h₁, eq_finalize_of_output S H coins A h₂]
  exact ⟨rfl, rfl⟩

/-- An honest participant `j` that finishes has public verification share `sⱼ • g` in its own
table. -/
theorem verificationShare_self {j : Fin n} (hj : j ∉ A.corrupt) {o : KeyShare n F G}
    (h : output S H coins A j = .ok o) : o.verificationShares j = o.secretShare • S.g := by
  rw [eq_finalize_of_output S H coins A h]
  simp only [finalize, verificationShare, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ => (round2Ok_of_output S H coins A hj h l).symm

/-- **Public consistency.** If honest participant `j` finishes with secret share `sⱼ`, then every
participant `i` that finishes lists `sⱼ • g` as `j`'s verification share. -/
theorem verificationShare_eq {i j : Fin n} (hj : j ∉ A.corrupt) {oᵢ oⱼ : KeyShare n F G}
    (hi : output S H coins A i = .ok oᵢ) (hj' : output S H coins A j = .ok oⱼ) :
    oᵢ.verificationShares j = oⱼ.secretShare • S.g := by
  rw [(agreement S H coins A hi hj').2]
  exact verificationShare_self S H coins A hj hj'

/-- **Interpolation of the public keys.** For any finished participant's output and any set `P`
of at least `t` participants, `∑_{j ∈ P} λⱼ • Yⱼ = Y`. This holds for arbitrary corrupted
broadcasts. -/
theorem sum_lagrange_verificationShares {i : Fin n} {o : KeyShare n F G}
    (h : output S H coins A i = .ok o) (P : Finset (Fin n)) (hP : t ≤ P.card) :
    ∑ j ∈ P, lagrangeAtZero P S.pt j • o.verificationShares j = o.groupKey := by
  rw [eq_finalize_of_output S H coins A h]
  simp only [finalize, verificationShare, groupKey, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_lagrangeAtZero_smul_evalExp S.pt_injective.injOn hP, evalExp_zero]

/-- **No false blame (identifiable abort).** If a participant running the protocol aborts, the
participant it blames is corrupted. (This holds for every index `i`: the check that fails is
always on another participant's message, and honest messages pass every check.) -/
theorem no_false_blame {i : Fin n} {b : Blame n}
    (h : output S H coins A i = .error b) : b.culprit ∈ A.corrupt := by
  by_contra hb
  rcases (run_eq_error _ _ _ _ _ _ h).2 with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact h1 (round1Ok_of_not_mem S H coins A hb)
  · exact h2 (round2Ok_of_not_mem S H coins A hb i)

/-- With no corrupted participant, nobody aborts. -/
theorem all_finish_of_no_corruption (hA : A.corrupt = ∅) (i : Fin n) :
    ∃ o, output S H coins A i = .ok o := by
  rcases h : output S H coins A i with b | o
  · have := no_false_blame S H coins A h
    simp [hA] at this
  · exact ⟨o, rfl⟩

omit [DecidableEq G] in
/-- For an honest participant, Round 1 passes exactly when every corrupted participant's proof
verifies: honest proofs always verify. -/
theorem round1Pass_iff_corrupt {i : Fin n} (hi : i ∉ A.corrupt) :
    Round1Pass S H i (broadcast S H coins A) ↔
      ∀ m ∈ A.corrupt, Round1Ok S H m (broadcast S H coins A m) := by
  refine ⟨fun h m hm => h m fun e => hi (e ▸ hm), fun h l _ => ?_⟩
  by_cases hl : l ∈ A.corrupt
  · exact h l hl
  · exact round1Ok_of_not_mem S H coins A hl

/-- **Round-1 abort agreement.** Two honest participants abort in Round 1 together: the Round-1
checks depend only on the consistent broadcast (T2). (Round-2 aborts need not agree: a
corrupted dealer can send one honest participant a bad share and the others good ones; see
`Tests/Vectors.lean`. KG20 handles this by aborting the protocol and investigating out of
band; `Succeeded` below is that protocol-level outcome.) -/
theorem round1_abort_agreement {i j : Fin n} (hi : i ∉ A.corrupt) (hj : j ∉ A.corrupt) :
    (∃ b, output S H coins A i = .error b ∧ b.round = .one) ↔
      (∃ b, output S H coins A j = .error b ∧ b.round = .one) := by
  rw [output, output, run_round1_abort_iff, run_round1_abort_iff,
    round1Pass_iff_corrupt S H coins A hi,
    round1Pass_iff_corrupt S H coins A hj]

/-- The protocol-level outcome of KG20 (§5, "abort … and investigate"): the execution
succeeds when every honest participant finishes; otherwise the protocol aborts. -/
def Succeeded : Prop :=
  ∀ i, i ∉ A.corrupt → ∃ o, output S H coins A i = .ok o

section Generator

variable {S} (hg : IsGenerator F S.g)

/-- The coefficient vector committed to by all broadcasts together: `∑ₗ dlog Cₗ`. -/
noncomputable def committedCoeffs : Fin t → F :=
  ∑ l, dlogCoeffs hg (broadcast S H coins A l).commitment

/-- **The committed secret (P4).** With `g` a generator, let `A = committedCoeffs`:
* `A` is the unique vector whose commitment is `∑ₗ Cₗ`;
* the group key is `A 0 • g`;
* every verification share is `A(pt j) • g`;
* every honest participant that finishes holds the secret share `A(pt i)`;
* any set of at least `t` participants holding their correct shares `A(pt j)` reconstructs
  `A 0`, the discrete logarithm of the group key.
All of this holds for any adversary and any number of corruptions. -/
theorem committed_secret :
    let A' := committedCoeffs H coins A hg
    (∀ B : Fin t → F, commit S.g B = ∑ l, (broadcast S H coins A l).commitment ↔ B = A') ∧
    groupKey (broadcast S H coins A) = A' 0 • S.g ∧
    (∀ j, verificationShare S (broadcast S H coins A) j = evalCoeffs A' (S.pt j) • S.g) ∧
    (∀ i, i ∉ A.corrupt → ∀ o, output S H coins A i = .ok o →
      o.secretShare = evalCoeffs A' (S.pt i)) ∧
    (∀ P : Finset (Fin n), t ≤ P.card →
      ∑ j ∈ P, lagrangeAtZero P S.pt j * evalCoeffs A' (S.pt j) = A' 0) := by
  intro A'
  have hcommit : commit S.g A' = ∑ l, (broadcast S H coins A l).commitment := by
    simp only [A', committedCoeffs, commit_sum, commit_dlogCoeffs]
  refine ⟨fun B => ⟨fun hB => commit_injective hg (hB.trans hcommit.symm), ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hcommit
  · have h0 := congrFun hcommit 0
    simp only [commit, Finset.sum_apply] at h0
    exact h0.symm
  · intro j
    rw [verificationShare, ← evalExp_sum, ← hcommit, evalExp_commit]
  · intro i hi o h
    rw [eq_finalize_of_output S H coins A h]
    simp only [finalize, A', committedCoeffs, evalCoeffs_sum]
    exact Finset.sum_congr rfl fun l _ =>
      (shareValid_iff hg _ _ _).1 (round2Ok_of_output S H coins A hi h l)
  · intro P hP
    rw [sum_lagrangeAtZero_mul_evalCoeffs S.pt_injective.injOn hP, evalCoeffs_zero]

include hg in
/-- **Honest shares reconstruct the group secret.** With `g` a generator, any set `P` of at
least `t` honest participants that all finished reconstructs the discrete logarithm of the
group key from their actual secret-share outputs: `(∑_{j∈P} λⱼ sⱼ) • g = Y`. -/
theorem honest_shares_reconstruct {P : Finset (Fin n)} (hP : ∀ j ∈ P, j ∉ A.corrupt)
    (hcard : t ≤ P.card) (o : Fin n → KeyShare n F G)
    (ho : ∀ j ∈ P, output S H coins A j = .ok (o j)) :
    (∑ j ∈ P, lagrangeAtZero P S.pt j * (o j).secretShare) • S.g =
      groupKey (broadcast S H coins A) := by
  obtain ⟨_, hY, _, hsi, hrec⟩ := committed_secret H coins A hg
  rw [Finset.sum_congr rfl fun j hj => by rw [hsi j (hP j hj) (o j) (ho j hj)], hrec P hcard,
    hY]

include hg in
/-- **A successful execution leaves the key with the honest participants.** If the execution
succeeds and at least `t` participants are honest, the honest participants' outputs together
reconstruct the discrete logarithm of the group key. -/
theorem succeeded_honest_reconstruct (hs : Succeeded S H coins A)
    (hcard : t ≤ (Finset.univ \ A.corrupt).card) :
    ∃ o : Fin n → KeyShare n F G, (∀ j, j ∉ A.corrupt → output S H coins A j = .ok (o j)) ∧
      (∑ j ∈ Finset.univ \ A.corrupt, lagrangeAtZero (Finset.univ \ A.corrupt) S.pt j *
        (o j).secretShare) • S.g = groupKey (broadcast S H coins A) := by
  classical
  let o : Fin n → KeyShare n F G := fun j =>
    if h : ∃ o, output S H coins A j = .ok o then h.choose else ⟨0, 0, 0⟩
  have ho : ∀ j, j ∉ A.corrupt → output S H coins A j = .ok (o j) := fun j hj => by
    have h := hs j hj
    simp only [o, h, dite_true]
    exact h.choose_spec
  refine ⟨o, ho, honest_shares_reconstruct H coins A hg (fun j hj => (Finset.mem_sdiff.1 hj).2)
    hcard o fun j hj => ho j (Finset.mem_sdiff.1 hj).2⟩

end Generator

end Execution

end Frost.DKG
