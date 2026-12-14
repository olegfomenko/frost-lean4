import Frost.DKG.Properties
import Frost.DKG.Correctness

/-!
  # What KeyGen guarantees to the signing phase

  One bundle of the deterministic KeyGen facts that FROST's signing protocol and its proof
  (KG20 §5.2, §6) rely on (Phase 2's theorems use the underlying Phase 1 theorems
  directly), for every execution against every static adversary, under T1–T6 and
  with `g` a generator. The computational facts are elsewhere: secrecy by simulation in
  `Frost.DKG.Secrecy.keyGen_secrecy`, and the challenge embedding in
  `Frost.DKG.Secrecy.reduction_success`.

  Caveat on aborts. The guarantee is about participants that finish. Honest participants abort
  in Round 1 together, but in Round 2 a corrupted dealer can make some honest participants
  abort while others finish. KG20 treats any abort as aborting the protocol; under that rule
  (`Execution.Succeeded`), `succeeded_honest_reconstruct` shows the honest participants
  together hold the key.

  Checked claims:

  * `keyGen_guarantee`: for every honest participant that finishes, its output agrees with every
    other finisher's on `Y` and the `Yⱼ`; its `Yⱼ` interpolate to `Y`; the honest finishers'
    secret shares lie on the unique committed polynomial `A` with `Y = A 0 • g`; and `A`'s
    evaluations at any `t` points reconstruct `A 0 = dlog Y` (Shamir reconstruction on `A`).
-/

namespace Frost.DKG

open Finset

variable {F G Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]
  [DecidableEq G]

/-- The KeyGen guarantees for an honest participant's output `o`, relative to the committed
coefficient vector `A` of the execution. -/
structure KeyGenGuarantee (S : Setup n F G Ctx) (A : Fin t → F) (o : KeyShare n F G) : Prop where
  /-- The group key is the commitment to the committed secret `A 0`. -/
  groupKey_eq : o.groupKey = A 0 • S.g
  /-- Every verification share is the commitment to the committed share `A(pt j)`. -/
  verificationShare_eq : ∀ j, o.verificationShares j = evalCoeffs A (S.pt j) • S.g
  /-- Any `t` verification shares interpolate to the group key in the exponent. -/
  interpolate : ∀ P : Finset (Fin n), t ≤ P.card →
    ∑ j ∈ P, lagrangeAtZero P S.pt j • o.verificationShares j = o.groupKey
  /-- Any `t` correct secret shares reconstruct the committed secret `A 0 = dlog Y`. -/
  reconstruct : ∀ P : Finset (Fin n), t ≤ P.card →
    ∑ j ∈ P, lagrangeAtZero P S.pt j * evalCoeffs A (S.pt j) = A 0

namespace Execution

variable (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (coins : HonestCoins n t F)
  (A : Adversary n t F G)

/-- **KeyGen guarantee.** In every execution, against every adversary and for every hash
function, with `g` a generator: there is a unique committed coefficient vector `A'`, and every
honest participant `i` that finishes with output `o` holds the secret share `A'(pt i)`, satisfies
all of `KeyGenGuarantee`, and agrees with every other finishing participant on `Y` and the
`Yⱼ`. -/
theorem keyGen_guarantee (hg : IsGenerator F S.g) :
    ∃! A' : Fin t → F, commit S.g A' = ∑ l, (broadcast S H coins A l).commitment ∧
      ∀ i, i ∉ A.corrupt → ∀ o, output S H coins A i = .ok o →
        o.secretShare = evalCoeffs A' (S.pt i) ∧ KeyGenGuarantee S A' o ∧
        ∀ j o', output S H coins A j = .ok o' →
          o'.groupKey = o.groupKey ∧ o'.verificationShares = o.verificationShares := by
  obtain ⟨huniq, hY, hYj, hsi, hrec⟩ := committed_secret H coins A hg
  refine ⟨committedCoeffs H coins A hg, ⟨(huniq _).2 rfl, ?_⟩, fun B hB => (huniq B).1 hB.1⟩
  intro i hi o ho
  have hfin := eq_finalize_of_output S H coins A ho
  refine ⟨hsi i hi o ho, ⟨?_, ?_, sum_lagrange_verificationShares S H coins A ho, hrec⟩, ?_⟩
  · rw [hfin]; exact hY
  · intro j; rw [hfin]; exact hYj j
  · intro j o' ho'
    exact agreement S H coins A ho' ho

end Execution

end Frost.DKG
