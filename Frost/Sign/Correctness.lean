import Frost.Sign.Aggregation
import Frost.DKG.Properties

/-!
  # Signing correctness and its composition with KeyGen (G1, G2)

  KG20 §6.1: with `F₁` the KeyGen polynomial (`sᵢ = F₁(i)`, `Y = g^{F₁(0)}`), the signature
  `σ = (R, ∑ zᵢ)` is a valid Schnorr signature under `Y` for any signing set of at least `t`
  signers.

  Checked claims:

  * `honest_signing_valid` (G1): if every signer in `B` answers with `signShare`, holding shares
    `sᵢ = A(pt i)` of a polynomial `A` with `Y = A 0 • g` and `Yᵢ = sᵢ • g`, and `|S| ≥ t`, the
    aggregator outputs a valid Schnorr signature under `Y`. This holds for every hash function.
  * `keyGen_sign_valid` (G2): after **any** KeyGen execution, against any KeyGen adversary,
    honest participants that finished KeyGen and sign together (at least `t` of them) produce a
    valid signature under the KeyGen group key.
  * `keyGen_aggregate_valid` (G3 + KeyGen): after any KeyGen execution, an honest aggregator
    using a finished participant's `Y` and `Yⱼ`, and a list of at least `t` distinct signers
    (as Fig. 3.1 requires; `aggregate` does not check it), never publishes an invalid signature,
    whatever the signers send.
  * `keyGen_not_blame_honest` (G4 + KeyGen): after any KeyGen execution, an honest participant
    signing with its KeyGen share is never blamed by an aggregator using the public `Yⱼ`.
-/

namespace Frost.Sign

open Frost.DKG Finset

variable {F G M Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]
  [DecidableEq G] [DecidableEq F]

/-- **Correctness (G1).** Let `A` be a polynomial of degree below `t` with `Y = A 0 • g`. Suppose
each signer `i` in `B` holds `sᵢ = A(pt i)`, `Yᵢ = sᵢ • g`, and answers `(m, B)` with `signShare`.
If there are at least `t` signers, the aggregator outputs a signature that verifies under `Y`. -/
theorem honest_signing_valid (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G)
    (Yv : Fin n → G) (m : M) (B : CommitmentList n G) (A : Fin t → F)
    (ht : t ≤ (signers B).card) (s : Fin n → F)
    (hs : ∀ i ∈ signers B, s i = evalCoeffs A (S.pt i)) (hY : Y = A 0 • S.g)
    (hYv : ∀ i ∈ signers B, Yv i = s i • S.g) (st st' : Fin n → List (NoncePair F))
    (z : Fin n → F)
    (hz : ∀ i ∈ signers B, signShare S H₁ H₂ MsgValid Y i (s i) (st i) m B = .ok (z i, st' i)) :
    ∃ σ, aggregate S H₁ H₂ Y Yv m B z = .ok σ ∧ SchnorrValid S.g H₂ Y m σ := by
  have hpos : 0 < (signers B).card := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne t)) ht
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hpos
  have hWF : WellFormed B :=
    (signShare_spec S H₁ H₂ MsgValid Y i₀ _ _ m B _ _ (hz i₀ hi₀)).2.1
  have hmem : ∀ e ∈ B, e.id ∈ signers B := fun e he =>
    List.mem_toFinset.2 (List.mem_map_of_mem he)
  have hall : ∀ e ∈ B, ShareOk S H₁ H₂ Y Yv m B e (z e.id) := by
    intro e he
    obtain ⟨_, _, e', he'B, he'i, p, _, hpm, hzi, _⟩ :=
      signShare_spec S H₁ H₂ MsgValid Y e.id (s e.id) (st e.id) m B _ _ (hz e.id (hmem e he))
    have hee' : e' = e := List.inj_on_of_nodup_map hWF.1 he'B he he'i
    subst hee'
    rw [hzi]
    exact shareOk_honest S H₁ H₂ Y Yv m B e' p hpm (s e'.id) (hYv _ (hmem e' he))
  have hagg := (aggregate_eq_ok_iff S H₁ H₂ Y Yv m B z _).2 ⟨hall, rfl⟩
  refine ⟨_, hagg, aggregate_valid S H₁ H₂ Y Yv m B z _ hWF.1 ?_ hagg⟩
  rw [Finset.sum_congr rfl fun i hi => by rw [hYv i hi, hs i hi, smul_smul],
    ← Finset.sum_smul]
  unfold lam
  rw [sum_lagrangeAtZero_mul_evalCoeffs S.pt_injective.injOn ht, evalCoeffs_zero, hY]

/-- **KeyGen then Sign (G2).** Take any KeyGen execution, against any adversary, with `g` a
generator. Suppose the signers in `B` are honest, finished KeyGen with outputs `o i`, number at
least `t`, and each answers `(m, B)` with `signShare` using its own KeyGen output. Then the
aggregator, using the public `Y` and `Yⱼ`, outputs a valid Schnorr signature under the KeyGen
group key. -/
theorem keyGen_sign_valid (S : Setup n F G Ctx) (hg : IsGenerator F S.g)
    (Hk : ChallengeFn (Fin n) Ctx F G) (coins : HonestCoins n t F) (A : Adversary n t F G)
    (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M) (MsgValid : M → Prop)
    [DecidablePred MsgValid] (m : M) (B : CommitmentList n G)
    (hhon : ∀ i ∈ signers B, i ∉ A.corrupt) (o : Fin n → KeyShare n F G)
    (ho : ∀ i ∈ signers B, Execution.output S Hk coins A i = .ok (o i))
    (ht : t ≤ (signers B).card) (st st' : Fin n → List (NoncePair F)) (z : Fin n → F)
    (hz : ∀ i ∈ signers B, signShare S H₁ H₂ MsgValid (o i).groupKey i (o i).secretShare (st i)
      m B = .ok (z i, st' i)) :
    let bc := Execution.broadcast S Hk coins A
    ∃ σ, aggregate S H₁ H₂ (groupKey bc) (verificationShare S bc) m B z = .ok σ ∧
      SchnorrValid S.g H₂ (groupKey bc) m σ := by
  intro bc
  obtain ⟨_, hY, hYj, hsi, _⟩ := Execution.committed_secret Hk coins A hg
  have hgk : ∀ i ∈ signers B, (o i).groupKey = groupKey bc := fun i hi => by
    rw [Execution.eq_finalize_of_output S Hk coins A (ho i hi)]; rfl
  refine honest_signing_valid S H₁ H₂ MsgValid (groupKey bc) (verificationShare S bc) m B
    (Execution.committedCoeffs Hk coins A hg) ht (fun i => (o i).secretShare)
    (fun i hi => hsi i (hhon i hi) (o i) (ho i hi)) hY
    (fun i hi => by rw [hYj i, hsi i (hhon i hi) (o i) (ho i hi)]) st st' z
    (fun i hi => by rw [← hgk i hi]; exact hz i hi)

/-- **No false blame after KeyGen (G4 with KeyGen).** In any KeyGen execution, an honest
participant `i` that finished KeyGen with output `o` and answers `(m, B)` with `signShare` using
`o` is never blamed by an aggregator that uses the public verification shares
`verificationShare S bc`. -/
theorem keyGen_not_blame_honest (S : Setup n F G Ctx) (Hk : ChallengeFn (Fin n) Ctx F G)
    (coins : HonestCoins n t F) (A : Adversary n t F G) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G) (m : M)
    (B : CommitmentList n G) (z : Fin n → F) {i : Fin n} (hi : i ∉ A.corrupt)
    {o : KeyShare n F G} (ho : Execution.output S Hk coins A i = .ok o)
    (st st' : List (NoncePair F))
    (hz : signShare S H₁ H₂ MsgValid Y i o.secretShare st m B = .ok (z i, st')) :
    aggregate S H₁ H₂ Y (verificationShare S (Execution.broadcast S Hk coins A)) m B z ≠
      .error i := by
  refine aggregate_not_blame_honest S H₁ H₂ MsgValid Y _ m B z i o.secretShare st st' hz ?_
  have h := Execution.verificationShare_self S Hk coins A hi ho
  rw [Execution.eq_finalize_of_output S Hk coins A ho] at h ⊢
  exact h

omit [DecidableEq F] in
/-- **The aggregator never publishes an invalid signature (G3 with KeyGen).** After any KeyGen
execution, against any adversary, let `o` be any finished participant's output. An aggregator
using `o`'s `Y` and `Yⱼ`, for a list `B` of at least `t` distinct signers, outputs only valid
Schnorr signatures under `Y`, whatever shares it receives. No generator assumption is needed. -/
theorem keyGen_aggregate_valid (S : Setup n F G Ctx) (Hk : ChallengeFn (Fin n) Ctx F G)
    (coins : HonestCoins n t F) (A : Adversary n t F G) {i₀ : Fin n} {o : KeyShare n F G}
    (ho : Execution.output S Hk coins A i₀ = .ok o) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (m : M) (B : CommitmentList n G) (hB : (B.map Entry.id).Nodup)
    (ht : t ≤ (signers B).card) (z : Fin n → F) (σ : Signature F G)
    (h : aggregate S H₁ H₂ o.groupKey o.verificationShares m B z = .ok σ) :
    SchnorrValid S.g H₂ o.groupKey m σ :=
  aggregate_valid S H₁ H₂ _ _ m B z σ hB
    (Execution.sum_lagrange_verificationShares S Hk coins A ho (signers B) ht) h

end Frost.Sign
