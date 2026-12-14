import Frost.Sign.Protocol

/-!
  # What the aggregator's checks guarantee (G3, G4)

  The aggregator checks every share against the public verification shares `Yᵢ`
  (Fig. 3 step 7.b) before publishing `σ`. These theorems hold for **arbitrary** shares, so for
  malicious signers, and for any hash functions.

  Checked claims:

  * `shareOk_honest` (completeness): an honestly computed share passes its check.
  * `shareOk_iff` (uniqueness): with `g` a generator, a share passes iff it equals the single value
    `dlog Dᵢ + ρᵢ dlog Eᵢ + c λᵢ dlog Yᵢ` determined by public data. This is an identification
    property of the check; it says nothing about what a signer must know.
  * `aggregate_valid` (G3): if every check passes, the signers are distinct, and their `λᵢ • Yᵢ`
    sum to `Y` (which KeyGen guarantees for any `t` signers against any adversary), the output `σ`
    is a valid Schnorr signature under `Y`. So an honest aggregator that selected at least `t`
    distinct signers (Fig. 3.1) never publishes an invalid signature, whatever the signers sent.
    `aggregate` itself does not check the signer count: with fewer than `t` signers it can output
    an invalid signature.
  * `aggregate_not_blame_honest` (G4): an honest signer is never blamed.
-/

namespace Frost.Sign

open Frost.DKG Finset

variable {F G M Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n : ℕ} [DecidableEq G]

omit [DecidableEq G] in
/-- **Share completeness.** The share computed with a pair `p` matching entry `e` and secret `s`
passes the aggregator's check when `Yᵢ = s • g`. -/
theorem shareOk_honest (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (e : Entry n G) (p : NoncePair F) (hp : p.Matches S.g e) (s : F)
    (hY : Yv e.id = s • S.g) :
    ShareOk S H₁ H₂ Y Yv m B e (shareValue S H₁ H₂ Y e.id s p m B) := by
  unfold ShareOk shareValue entryCommitment
  rw [hY, ← hp.1, ← hp.2]
  module

omit [DecidableEq G] in
/-- **Share uniqueness.** With `g` a generator, a share `z` passes the check for entry `e` iff
`z = dlog Dᵢ + ρᵢ · dlog Eᵢ + c λᵢ · dlog Yᵢ`, the one value determined by public data. -/
theorem shareOk_iff (S : Setup n F G Ctx) (hg : IsGenerator F S.g) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (e : Entry n G) (z : F) :
    ShareOk S H₁ H₂ Y Yv m B e z ↔
      z = hg.dlog e.D + bindingFactor H₁ m B e.id * hg.dlog e.E +
        challenge H₂ H₁ Y m B * lam S B e.id * hg.dlog (Yv e.id) := by
  unfold ShareOk entryCommitment
  conv_lhs => rw [← hg.dlog_smul_gen e.D, ← hg.dlog_smul_gen e.E, ← hg.dlog_smul_gen (Yv e.id)]
  rw [← hg.smul_gen_injective_iff (x := z)]
  constructor <;> intro h <;> rw [h] <;> module

/-- **Aggregation soundness (G3).** If the aggregator outputs `σ`, all signers in `B` are distinct,
and `∑_{i∈S} λᵢ • Yᵢ = Y`, then `σ` is a valid Schnorr signature on `m` under `Y`. The shares
themselves are arbitrary. -/
theorem aggregate_valid (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (z : Fin n → F) (σ : Signature F G) (hB : (B.map Entry.id).Nodup)
    (hY : ∑ i ∈ signers B, lam S B i • Yv i = Y)
    (h : aggregate S H₁ H₂ Y Yv m B z = .ok σ) : SchnorrValid S.g H₂ Y m σ := by
  obtain ⟨hall, rfl⟩ := (aggregate_eq_ok_iff S H₁ H₂ Y Yv m B z σ).1 h
  unfold SchnorrValid
  change (B.map fun e => z e.id).sum • S.g =
    groupCommitment H₁ m B + challenge H₂ H₁ Y m B • Y
  have hmap : (B.map fun e => z e.id • S.g) =
      B.map fun e => entryCommitment H₁ m B e + (challenge H₂ H₁ Y m B * lam S B e.id) • Yv e.id :=
    List.map_congr_left fun e he => hall e he
  rw [List.sum_smul, List.map_map]
  change (B.map fun e => z e.id • S.g).sum = _
  rw [hmap, List.sum_map_add, groupCommitment]
  congr 1
  rw [show (fun e : Entry n G => (challenge H₂ H₁ Y m B * lam S B e.id) • Yv e.id) =
      fun e => challenge H₂ H₁ Y m B • (lam S B e.id • Yv e.id) from
        funext fun e => mul_smul _ _ _]
  have hcomp : (B.map fun e => challenge H₂ H₁ Y m B • (lam S B e.id • Yv e.id)) =
      (B.map fun e => lam S B e.id • Yv e.id).map (challenge H₂ H₁ Y m B • ·) := by
    simp [List.map_map, Function.comp_def]
  rw [hcomp, ← List.smul_sum, sum_map_id_eq B hB (fun i => lam S B i • Yv i), hY]

/-- **No false blame (G4).** If signer `i` answered honestly (its share came from `signShare`
with secret `s`) and its verification share is `Yᵢ = s • g`, the aggregator does not blame
`i`. -/
theorem aggregate_not_blame_honest [DecidableEq F] (S : Setup n F G Ctx)
    (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M) (MsgValid : M → Prop)
    [DecidablePred MsgValid] (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (z : Fin n → F) (i : Fin n) (s : F) (st st' : List (NoncePair F))
    (hz : signShare S H₁ H₂ MsgValid Y i s st m B = .ok (z i, st'))
    (hY : Yv i = s • S.g) : aggregate S H₁ H₂ Y Yv m B z ≠ .error i := by
  intro hblame
  obtain ⟨e, heB, rfl, hbad⟩ := aggregate_eq_error S H₁ H₂ Y Yv m B z _ hblame
  obtain ⟨_, hWF, e', he'B, he'i, p, _, hpm, hzi, _⟩ :=
    signShare_spec S H₁ H₂ MsgValid Y _ s st m B (z e.id) st' hz
  have hee' : e' = e := List.inj_on_of_nodup_map hWF.1 he'B heB he'i
  subst hee'
  rw [hzi] at hbad
  exact hbad (shareOk_honest S H₁ H₂ Y Yv m B e' p hpm s hY)

end Frost.Sign
