import Frost
import Lean

/-!
  # Axiom audit

  `lake build` accepts `sorry` with a warning. This file makes the build fail instead:
  `#assert_axioms` rejects any registered declaration that depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`, in particular `sorryAx` or `Lean.ofReduceBool`
  (`native_decide`). Every headline theorem is registered here.
-/

namespace Tests.AxiomAudit

open Lean Elab Command

set_option linter.hashCommand false

/-- The axioms a checked result may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless the named constant depends only on `allowedAxioms`. -/
elab "#assert_axioms " id:ident : command => do
  let name ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let bad := axioms.filter fun ax => !allowedAxioms.contains ax
  unless bad.isEmpty do
    throwError "{name} depends on disallowed axioms: {bad.toList}"

/-! ## M1 Shamir -/
#assert_axioms Frost.eq_of_evalCoeffs_eq
#assert_axioms Frost.evalCoeffs_sum
#assert_axioms Frost.sum_lagrangeAtZero_mul_evalCoeffs
#assert_axioms Frost.sum_lagrangeAtZero_mul_pow

/-! ## M2 Feldman -/
#assert_axioms Frost.shareValid_honest
#assert_axioms Frost.shareValid_iff
#assert_axioms Frost.commit_injective
#assert_axioms Frost.sum_lagrangeAtZero_smul_evalExp

/-! ## M3 Proof of knowledge -/
#assert_axioms Frost.pokVerify_pokProve
#assert_axioms Frost.pok_specialSound
#assert_axioms Frost.card_accepting_challenges_le_one
#assert_axioms Frost.PoK.sigma_verify_iff
#assert_axioms Frost.PoK.sigma_complete
#assert_axioms Frost.PoK.sigma_speciallySound
#assert_axioms Frost.PoK.sigma_hvzk
#assert_axioms Frost.PoK.replay_prob_le
#assert_axioms Frost.PoK.pok_knowledgeExtraction

/-! ## M4 Protocol and correctness -/
#assert_axioms Frost.DKG.run_eq_ok_iff
#assert_axioms Frost.DKG.run_eq_error
#assert_axioms Frost.DKG.Execution.output_of_no_corruption
#assert_axioms Frost.DKG.Execution.reconstruct_of_no_corruption

/-! ## M5 Malicious-adversary properties -/
#assert_axioms Frost.DKG.Execution.agreement
#assert_axioms Frost.DKG.Execution.verificationShare_eq
#assert_axioms Frost.DKG.Execution.sum_lagrange_verificationShares
#assert_axioms Frost.DKG.Execution.no_false_blame
#assert_axioms Frost.DKG.Execution.all_finish_of_no_corruption
#assert_axioms Frost.DKG.Execution.committed_secret
#assert_axioms Frost.DKG.run_round1_abort_iff
#assert_axioms Frost.DKG.Execution.round1Pass_iff_corrupt
#assert_axioms Frost.DKG.Execution.round1_abort_agreement
#assert_axioms Frost.DKG.Execution.honest_shares_reconstruct
#assert_axioms Frost.DKG.Execution.succeeded_honest_reconstruct

/-! ## M6 Secrecy by simulation (per participant, and against the full execution in the ROM) -/
#assert_axioms Frost.DKG.Sim.sharesOf_bijective
#assert_axioms Frost.DKG.Sim.simCommit_sharesOf
#assert_axioms Frost.DKG.Sim.realView_evalDistEq_simView
#assert_axioms Frost.DKG.Sim.shares_evalDistEq
#assert_axioms Frost.DKG.Sim.realView_bind_evalDistEq
#assert_axioms Frost.DKG.Secrecy.realView_eq_assemble
#assert_axioms Frost.DKG.Secrecy.programming_injective
#assert_axioms Frost.DKG.Secrecy.realPart_evalDistEq_simPart
#assert_axioms Frost.DKG.Secrecy.realGame_evalDistEq_simGame
#assert_axioms Frost.DKG.Secrecy.CoalitionEmbedding.exists_of_card_le
#assert_axioms Frost.DKG.Secrecy.realGameC_evalDistEq_simGameC
#assert_axioms Frost.DKG.Secrecy.keyGen_secrecy
#assert_axioms Frost.DKG.Secrecy.realGame_outcome_eq
#assert_axioms Frost.DKG.Secrecy.outcome_eq_publicOutcome

/-! ## M7 Embedding, extraction and rogue keys -/
#assert_axioms Frost.DKG.dlog_groupKey_of_forgeries
#assert_axioms Frost.DKG.extractDLog_correct
#assert_axioms Frost.DKG.groupKey_of_embedded
#assert_axioms Frost.DKG.rogueKey_fixes_groupKey
#assert_axioms Frost.DKG.rogueKey_witness_reveals
#assert_axioms Frost.DKG.Secrecy.simGame_embeds
#assert_axioms Frost.DKG.Secrecy.simGameC_support
#assert_axioms Frost.DKG.Secrecy.extraction_real_evalDistEq_sim
#assert_axioms Frost.DKG.Secrecy.reduction_success

/-! ## M8 Interface -/
#assert_axioms Frost.DKG.Execution.keyGen_guarantee

end Tests.AxiomAudit
