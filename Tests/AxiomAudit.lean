import Frost
import Lean

/-!
  # Axiom audit

  `lake build` accepts `sorry` with a warning. This file makes the build fail instead.

  * `#assert_axioms` rejects a declaration that depends on an axiom other than `propext`,
    `Classical.choice` and `Quot.sound`, in particular `sorryAx` or `Lean.ofReduceBool`
    (`native_decide`). Every headline theorem is registered below by name, so a renamed or
    deleted headline theorem also fails the build.
  * `#assert_all_axioms Frost` applies the same check to **every** declaration of every `Frost`
    module (at the end of this file), so a result missing from the list is still audited.
  * `#assert_no_dlog` checks the *definitions* of the named reductions (the OMDL, DL and CDH
    adversaries and the wrappers the security theorems name). An adversary in these experiments
    is any Lean function, and Lean functions may be non-constructive, so a theorem "the named
    adversary wins" is only meaningful if the adversary's definition does not take a discrete
    logarithm classically. The check walks everything the definition is built from (types and
    definition bodies; proof terms cannot influence a computed value) and fails if it reaches
    `Frost.Plain.dlogOf`, `Frost.IsGenerator.dlog`, the hypothesis `Frost.IsGenerator`, or a
    generic classical inverse, or if any `Frost` definition on the way uses a classical choice
    operator directly, except the two reviewed ones in `classicalAllowed`.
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

/-- The constant `n` is declared in a module whose root is `root`. -/
def inRoot (env : Environment) (root n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == root
  | none => false

/-- Fail unless every declaration of every module under `root` depends only on
`allowedAxioms`. Also fails if there are suspiciously few declarations (a wrong `root`). -/
elab "#assert_all_axioms " root:ident : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if inRoot env root.getId n then acc.push n else acc
  if names.size < 1000 then
    throwError "only {names.size} declarations found under {root.getId}"
  let mut bad : Array (Name × List Name) := #[]
  for n in names do
    let axioms ← liftCoreM <| collectAxioms n
    let b := axioms.filter fun ax => !allowedAxioms.contains ax
    unless b.isEmpty do bad := bad.push (n, b.toList)
  unless bad.isEmpty do
    throwError "{bad.size} declarations under {root.getId} depend on disallowed axioms: {bad}"

/-- The constants a definition is built from: those of its type and, for a definition, of its
body. A theorem contributes its statement only: a proof cannot change a computed value. -/
def usedOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let u := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => u ++ d.value.getUsedConstants
    | .opaqueInfo d => u ++ d.value.getUsedConstants
    | _ => u

/-- Everything reachable from `roots` through `usedOf`. -/
def depClosure (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  for r in roots do seen := seen.insert r
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    for u in usedOf env n do
      unless seen.contains u do
        seen := seen.insert u
        todo := todo.push u
  return seen

/-- A reduction must not be built from any of these, however indirectly: the classical discrete
logarithms of this development, the generator hypothesis they come from, and Lean's generic
classical inverses. -/
def forbiddenInReduction : List Name := [``Frost.Plain.dlogOf, ``Frost.IsGenerator.dlog,
  ``Frost.IsGenerator, ``Classical.epsilon, ``Function.invFun, ``Function.surjInv,
  ``Equiv.ofBijective]

/-- Classical choice operators and the constructions that hide one. Mathlib and VCVio use them
internally (uniform sampling, polynomials); a `Frost` definition inside a reduction must not use
them directly. -/
def classicalOps : List Name := [``Classical.choice, ``Classical.choose,
  ``Classical.indefiniteDescription, ``Exists.choose, ``Nonempty.some, ``Classical.arbitrary,
  ``Classical.propDecidable, ``Classical.dec, ``Classical.decEq, ``Classical.decPred,
  ``Classical.decRel, ``Classical.byCases, ``LinearEquiv.ofBijective, ``Set.Finite.toFinset,
  ``Finset.toList, ``Fintype.equivFin]

/-- The reviewed exceptions to `classicalOps`.
* `Frost.DKG.Sim.interp`: the inverse of the public evaluation map `F^d → F^d` (the matrix of
  Lagrange coefficients, KG20 App. A.1), written as `LinearEquiv.ofBijective`. It depends on
  the participants' points only.
* `Frost.ROM.Interactive.domList`: the points of a finite random-oracle cache as a list, in an
  arbitrary order; the CDH adversary picks a uniformly random entry, so the order is immaterial.
  A real adversary would keep its query log. -/
def classicalAllowed : List Name := [``Frost.DKG.Sim.interp, ``Frost.ROM.Interactive.domList]

/-- Fail if a named reduction is built from a classical discrete logarithm (see the module
docstring). -/
syntax "#assert_no_dlog " ident+ : command

elab_rules : command
  | `(#assert_no_dlog $ids*) => do
    let env ← getEnv
    let roots ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
    let all := depClosure env roots
    let hit := forbiddenInReduction.filter all.contains
    unless hit.isEmpty do
      throwError "the reductions {roots} are built from {hit}"
    let mut bad : Array (Name × List Name) := #[]
    for c in all do
      if inRoot env `Frost c && !classicalAllowed.contains c then
        let u := usedOf env c
        let ops := classicalOps.filter u.contains
        unless ops.isEmpty do bad := bad.push (c, ops)
    unless bad.isEmpty do
      throwError "definitions inside the reductions use classical choice directly: {bad}"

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
#assert_axioms Frost.pokVerify_iff
#assert_axioms Frost.pokVerify_pokProve
#assert_axioms Frost.pok_specialSound
#assert_axioms Frost.card_accepting_challenges_le_one
#assert_axioms Frost.PoK.sigma_verify_iff
#assert_axioms Frost.PoK.sigma_complete
#assert_axioms Frost.PoK.sigma_speciallySound
#assert_axioms Frost.PoK.sigma_hvzk
#assert_axioms Frost.PoK.replay_prob_le
#assert_axioms Frost.PoK.pok_knowledgeExtraction
#assert_axioms Frost.PoK.adaptiveSigma_verify_iff
#assert_axioms Frost.PoK.adaptiveSigma_speciallySound
#assert_axioms Frost.PoK.forkInv_of_mem
#assert_axioms Frost.PoK.mem_support_of_mem_replayFirstRun
#assert_axioms Frost.PoK.adaptiveExtract_success
#assert_axioms Frost.PoK.adaptiveExtract_success_of_acceptance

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

/-! ## Phase 2: signing -/
#assert_axioms Frost.Sign.schnorrSign_valid
#assert_axioms Frost.Sign.schnorrValid_iff
#assert_axioms Frost.Sign.selectPair_eq_ok
#assert_axioms Frost.Sign.signShare_eq_ok_iff
#assert_axioms Frost.Sign.signShare_spec
#assert_axioms Frost.Sign.selectPair_isOk
#assert_axioms Frost.Sign.aggregate_eq_ok_iff
#assert_axioms Frost.Sign.aggregate_eq_error
#assert_axioms Frost.Sign.sum_map_id_eq
#assert_axioms Frost.Sign.shareOk_honest
#assert_axioms Frost.Sign.shareOk_iff
#assert_axioms Frost.Sign.aggregate_valid
#assert_axioms Frost.Sign.aggregate_not_blame_honest
#assert_axioms Frost.Sign.honest_signing_valid
#assert_axioms Frost.Sign.keyGen_sign_valid
#assert_axioms Frost.Sign.keyGen_aggregate_valid
#assert_axioms Frost.Sign.usedPairs_subset
#assert_axioms Frost.Sign.usedPairs_nodup
#assert_axioms Frost.Sign.stateAfter_subset
#assert_axioms Frost.Sign.used_not_mem_stateAfter
#assert_axioms Frost.Sign.reuse_rejected
#assert_axioms Frost.Sign.card_eq_coord_mul
#assert_axioms Frost.Sign.card_not_injective_mul_le
#assert_axioms Frost.Sign.preprocess_not_nodup_prob_le
#assert_axioms Frost.Sign.preprocess_reuse_prob_le
#assert_axioms Frost.Sign.keyGen_not_blame_honest
#assert_axioms Frost.Sign.entryCommitment_unpredictable
#assert_axioms Frost.Sign.nonce_reuse_reveals_share
#assert_axioms Frost.Sign.card_smul_hit_le_one
#assert_axioms Frost.Sign.smul_hit_prob_le
#assert_axioms Frost.Sign.commitment_unpredictable
#assert_axioms Frost.Sign.crossSession_prob_le
#assert_axioms Frost.Sign.realSigner_evalDistEq_simSigner
#assert_axioms Frost.Sign.realSigner_share

/-! ## Phase 3: query-based random-oracle model -/
#assert_axioms Frost.ROM.eval_queryAll
#assert_axioms Frost.ROM.eval_gameComp
#assert_axioms Frost.ROM.realROGame_evalDistEq_eager
#assert_axioms Frost.ROM.keyGen_secrecy_ROM
#assert_axioms Frost.ROM.eval_round1Comp
#assert_axioms Frost.ROM.round1Ok_iff_adaptiveSigma
#assert_axioms Frost.ROM.keyGen_extraction
#assert_axioms Frost.ROM.KeyOnly.simulateQ_seqFin
#assert_axioms Frost.ROM.KeyOnly.isQueryBoundP_seqFin
#assert_axioms Frost.ROM.KeyOnly.forgery_transfer
#assert_axioms Frost.ROM.KeyOnly.verify_transfer_iff
#assert_axioms Frost.ROM.KeyOnly.randomOracle_bind_bind_self
#assert_axioms Frost.ROM.KeyOnly.msgOf_eq_commit
#assert_axioms Frost.ROM.KeyOnly.groupKey_broadcasts
#assert_axioms Frost.ROM.KeyOnly.simulateQ_signing_embed
#assert_axioms Frost.ROM.KeyOnly.runWithSigningOracle_reduction
#assert_axioms Frost.ROM.KeyOnly.unforgeableExperiment_reduction
#assert_axioms Frost.ROM.KeyOnly.simulateQ_keyOnlyExp
#assert_axioms Frost.ROM.KeyOnly.keyOnly_eq_schnorr
#assert_axioms Frost.ROM.KeyOnly.party_bound
#assert_axioms Frost.ROM.KeyOnly.others_bound
#assert_axioms Frost.ROM.KeyOnly.reductionRest_bound
#assert_axioms Frost.ROM.KeyOnly.isQueryBoundP_simulateQ_embed
#assert_axioms Frost.ROM.KeyOnly.reduction_queryBound
#assert_axioms Frost.ROM.KeyOnly.keyOnly_dlog

/-! ## Phase 3, R3b–R5 and R4 -/
#assert_axioms Frost.ROM.eval_gameCompWith
#assert_axioms Frost.ROM.simROGame_evalDistEq
#assert_axioms Frost.ROM.keyGen_secrecy_ROM_lazy
#assert_axioms Frost.ROM.romImpl_step_swap
#assert_axioms Frost.ROM.romImpl_step_comp_swap
#assert_axioms Frost.ROM.romImpl_comp_swap
#assert_axioms Frost.ROM.Interactive.real_eq_ghost
#assert_axioms Frost.ROM.Interactive.intertwines_ghost_early
#assert_axioms Frost.ROM.Interactive.ghost_early_evalDist
#assert_axioms Frost.ROM.Interactive.intertwines_early_cbar
#assert_axioms Frost.ROM.Interactive.invC_earlyImpl
#assert_axioms Frost.ROM.Interactive.early_cbar_evalDist
#assert_axioms Frost.ROM.Interactive.lam_ne_zero
#assert_axioms Frost.ROM.Interactive.dominated_sim_cbar
#assert_axioms Frost.ROM.Interactive.invD_simImpl
#assert_axioms Frost.ROM.Interactive.bad_simImpl
#assert_axioms Frost.ROM.Interactive.kg3_Yh
#assert_axioms Frost.ROM.Interactive.cbar_le_sim
#assert_axioms Frost.ROM.Interactive.realGame_le_sim
#assert_axioms Frost.ROM.mul_one_sub_pow_le
#assert_axioms Frost.ROM.prEvent_reps_all_not
#assert_axioms Frost.ROM.prEvent_main_reps_le
#assert_axioms Frost.ROM.prEvent_source_main_reps_le
#assert_axioms Frost.ROM.prEvent_reps_exists_le
#assert_axioms Frost.ROM.prEvent_seedFork_le
#assert_axioms Frost.ROM.seedRO_append_evalDist
#assert_axioms Frost.ROM.seedRO_nil_run
#assert_axioms Frost.ROM.prEvent_seedRetry_le
#assert_axioms Frost.ROM.seedRO_log_prefix
#assert_axioms Frost.ROM.seedRO_log_take
#assert_axioms Frost.ROM.seedRO_cache_mono
#assert_axioms Frost.ROM.seedRO_cache_log
#assert_axioms Frost.ROM.prEvent_unifList_hit
#assert_axioms Frost.ROM.Interactive.simulateQ_toCompB
#assert_axioms Frost.ROM.chalOf_rerun
#assert_axioms Frost.ROM.prEvent_rerun_chal_le
#assert_axioms Frost.ROM.prEvent_extractOne_fail_le
#assert_axioms Frost.ROM.tgt_eq_of_pos
#assert_axioms Frost.ROM.extractOne_spec
#assert_axioms Frost.ROM.mapM_getElem?_evalDistEq
#assert_axioms Frost.ROM.Interactive.kgWitness_spec
#assert_axioms Frost.ROM.Interactive.kgExtract_correct
#assert_axioms Frost.ROM.Interactive.kgExtract_fail_le

/-! ## R6: DL reduction, statistics, CDH reduction, Theorem 1 -/
#assert_axioms Frost.ROM.Couple.run
#assert_axioms Frost.ROM.Couple.mirror
#assert_axioms Frost.ROM.Couple.seed
#assert_axioms Frost.ROM.Couple.prEvent_le
#assert_axioms Frost.ROM.mirrorRom_run
#assert_axioms Frost.ROM.seedROM_run
#assert_axioms Frost.ROM.advX_dlog
#assert_axioms Frost.ROM.prEvent_bad_run_le'
#assert_axioms Frost.ROM.romImpl_collP_le
#assert_axioms Frost.ROM.lazyP_collP_le
#assert_axioms Frost.ROM.lazyP_hit_le
#assert_axioms Frost.ROM.prEvent_eq_until_stop
#assert_axioms Frost.ROM.Interactive.prepExtract_fail_le
#assert_axioms Frost.ROM.Interactive.prepKeys_isSome
#assert_axioms Frost.ROM.Interactive.sim_le_simP
#assert_axioms Frost.ROM.Interactive.ext_run_proj
#assert_axioms Frost.ROM.Interactive.ext_le_extK
#assert_axioms Frost.ROM.Interactive.extK_eq_extK0
#assert_axioms Frost.ROM.Interactive.extK0_eq_W
#assert_axioms Frost.ROM.Interactive.extImplWB_couple
#assert_axioms Frost.ROM.Interactive.W_dlog
#assert_axioms Frost.ROM.Interactive.W_dlog_bounded
#assert_axioms Frost.ROM.Interactive.WP_le_B
#assert_axioms Frost.ROM.Interactive.W_le_B
#assert_axioms Frost.ROM.Interactive.real_le_chain
#assert_axioms Frost.ROM.Interactive.ext_bad_le
#assert_axioms Frost.ROM.Interactive.extPrep_bad_le
#assert_axioms Frost.ROM.Interactive.extKG_bad_le
#assert_axioms Frost.ROM.Interactive.real_le
#assert_axioms Frost.ROM.Interactive.theorem1_dl
#assert_axioms Frost.ROM.Interactive.W_comm
#assert_axioms Frost.ROM.Interactive.A_eq_B
#assert_axioms Frost.ROM.Interactive.W_eq_A
#assert_axioms Frost.ROM.Interactive.A_col_le
#assert_axioms Frost.ROM.Interactive.colK_le_cdh
#assert_axioms Frost.ROM.Interactive.bad_le_cdh
#assert_axioms Frost.ROM.Interactive.theorem1

/-! ## Plain FROST (FROST1) under OMDL -/
#assert_axioms Frost.Plain.localFork
#assert_axioms Frost.Plain.birthday
#assert_axioms Frost.Plain.crossCollision
#assert_axioms Frost.Plain.lazy_eq_eager
#assert_axioms Frost.Plain.resample_evalDistEq
#assert_axioms Frost.Plain.runH_agree
#assert_axioms Frost.Plain.dlogOf_smul
#assert_axioms Frost.Plain.omdlExp_cached
#assert_axioms Frost.Plain.oaGame_out
#assert_axioms Frost.Plain.gameP_recInv
#assert_axioms Frost.Plain.oaGame_logged
#assert_axioms Frost.Plain.lazy_evalK
#assert_axioms Frost.Plain.core_eval
#assert_axioms Frost.Plain.redBL_sim
#assert_axioms Frost.Plain.solveP_correct
#assert_axioms Frost.Plain.card_le
#assert_axioms Frost.Plain.outB_good
#assert_axioms Frost.Plain.realGame_eq
#assert_axioms Frost.Plain.secrets_evalDistEq
#assert_axioms Frost.Plain.omdl_ge
#assert_axioms Frost.Plain.oaGame_log_le
#assert_axioms Frost.Plain.polyB_bijective
#assert_axioms Frost.Plain.shareG_eq
#assert_axioms Frost.Plain.phi_bijective
#assert_axioms Frost.Plain.gameRun_bound
#assert_axioms Frost.Plain.implP_off_zero
#assert_axioms Frost.Plain.oaGame_noOff
#assert_axioms Frost.Plain.plainFrost_omdl
#assert_axioms Frost.Plain.winSUF2_iff
#assert_axioms Frost.Plain.tsSufGame2_eq
#assert_axioms Frost.Plain.plainFrost_tsSuf2
#assert_axioms Frost.Plain.core_bound

/-! ## Plain FROST with PedPoP key generation under OMDL -/
#assert_axioms Frost.Plain.PedPoP.seed_eager
#assert_axioms Frost.Plain.PedPoP.seedRO₀_det
#assert_axioms Frost.Plain.PedPoP.outH_subP
#assert_axioms Frost.Plain.PedPoP.implP_bImplH
#assert_axioms Frost.Plain.PedPoP.implP_extractAll
#assert_axioms Frost.Plain.PedPoP.implP_bImplM
#assert_axioms Frost.Plain.PedPoP.seed_ppImpl
#assert_axioms Frost.Plain.PedPoP.joint_run
#assert_axioms Frost.Plain.PedPoP.bWin_of_pp
#assert_axioms Frost.Plain.PedPoP.kgWit_spec
#assert_axioms Frost.Plain.PedPoP.extOK_of_all
#assert_axioms Frost.Plain.PedPoP.extExpD_evalDistEq
#assert_axioms Frost.Plain.PedPoP.prEvent_extFail_le
#assert_axioms Frost.Plain.PedPoP.ppBody_bound
#assert_axioms Frost.Plain.PedPoP.bMain_hash_bound
#assert_axioms Frost.Plain.PedPoP.bMain_sign_bound
#assert_axioms Frost.Plain.PedPoP.pp_valid
#assert_axioms Frost.Plain.PedPoP.extFail_of_pp
#assert_axioms Frost.Plain.PedPoP.commitB_eq
#assert_axioms Frost.Plain.PedPoP.program_evalDistEq
#assert_axioms Frost.Plain.PedPoP.unif_update_evalDistEq
#assert_axioms Frost.Plain.PedPoP.keyPP_eq
#assert_axioms Frost.Plain.PedPoP.shareOf_eq
#assert_axioms Frost.Plain.PedPoP.innerK_eq
#assert_axioms Frost.Plain.PedPoP.inner_le
#assert_axioms Frost.Plain.PedPoP.ppGame_le
#assert_axioms Frost.Plain.PedPoP.plainFrostPedPoP_omdl

/-! ## FROST-Interactive, any threshold, under OMDL -/

#assert_axioms Frost.Inter.oaI_out
#assert_axioms Frost.Inter.gamePI_recInv
#assert_axioms Frost.Inter.oaI_logged
#assert_axioms Frost.Inter.lazy_evalKD
#assert_axioms Frost.Inter.gR_congr
#assert_axioms Frost.Inter.solvePI_correct
#assert_axioms Frost.Inter.card_leI
#assert_axioms Frost.Inter.outBI_good
#assert_axioms Frost.Inter.coreI_eval
#assert_axioms Frost.Inter.redI_sim
#assert_axioms Frost.Inter.oaI_log_le
#assert_axioms Frost.Inter.realGameI_eq
#assert_axioms Frost.Inter.phiI_bijective
#assert_axioms Frost.Inter.omdl_geI
#assert_axioms Frost.Inter.frostInter_omdl

/-! ## FROST-Interactive with PedPoP key generation under OMDL -/

#assert_axioms Frost.Inter.PedPoP.seed_ppImpl
#assert_axioms Frost.Inter.PedPoP.joint_run
#assert_axioms Frost.Inter.PedPoP.bWin_of_pp
#assert_axioms Frost.Inter.PedPoP.bMain_hash_bound
#assert_axioms Frost.Inter.PedPoP.bMain_sign_bound
#assert_axioms Frost.Inter.PedPoP.pp_valid
#assert_axioms Frost.Inter.PedPoP.innerK_eq
#assert_axioms Frost.Inter.PedPoP.ppGame_le
#assert_axioms Frost.Inter.PedPoP.frostInterPedPoP_omdl

/-! ## FROST-Interactive, exact Figs. 4–5, any threshold, under OMDL -/

#assert_axioms Frost.Fig5.key_same
#assert_axioms Frost.Fig5.inv1_out
#assert_axioms Frost.Fig5.outB5_good
#assert_axioms Frost.Fig5.runPos_eager
#assert_axioms Frost.Fig5.good_prob_eq
#assert_axioms Frost.Fig5.g1_omdl
#assert_axioms Frost.Fig5.realGame5_eq
#assert_axioms Frost.Fig5.g1_eq
#assert_axioms Frost.Fig5.valRO_dominated
#assert_axioms Frost.Fig5.g0_le_g2
#assert_axioms Frost.Fig5.intertwines12
#assert_axioms Frost.Fig5.g2_eq_g1_fill
#assert_axioms Frost.Fig5.hop_inner
#assert_axioms Frost.Fig5.hazG1
#assert_axioms Frost.Fig5.fill_bad
#assert_axioms Frost.Fig5.bad_inner
#assert_axioms Frost.Fig5.realGame5_le
#assert_axioms Frost.Fig5.frostFig5_omdl

/-! ## FROST-Interactive, exact Figs. 4–5, with PedPoP key generation, any threshold, under OMDL -/

#assert_axioms Frost.Fig5.coins_eq_list
#assert_axioms Frost.Fig5.PedPoP.ppGame5_list
#assert_axioms Frost.Fig5.realGame5_L
#assert_axioms Frost.Fig5.PedPoP.oa5L_out
#assert_axioms Frost.Fig5.PedPoP.seed_ppImpl
#assert_axioms Frost.Fig5.PedPoP.implP_bImplM
#assert_axioms Frost.Fig5.PedPoP.honest_rel
#assert_axioms Frost.Fig5.PedPoP.stepP_rel
#assert_axioms Frost.Fig5.PedPoP.joint_run
#assert_axioms Frost.Fig5.PedPoP.bWin_of_pp
#assert_axioms Frost.Fig5.PedPoP.prEvent_extFail_le
#assert_axioms Frost.Fig5.PedPoP.pp_valid
#assert_axioms Frost.Fig5.PedPoP.bMain_hash_bound
#assert_axioms Frost.Fig5.PedPoP.bMain_sign_bound
#assert_axioms Frost.Fig5.PedPoP.innerK_eq
#assert_axioms Frost.Fig5.PedPoP.ppGame_le
#assert_axioms Frost.Fig5.PedPoP.frostFig5PedPoP_omdl

/-! ## Sanity: the honest flows of the unforgeability games pass every check -/
#assert_axioms Frost.ROM.Interactive.recompute_honest
#assert_axioms Frost.ROM.Interactive.rhoOk_honest
#assert_axioms Frost.ROM.Interactive.sign1Prog_some
#assert_axioms Frost.ROM.Interactive.sign2Prog_some
#assert_axioms Frost.ROM.Interactive.aggregateR_valid
#assert_axioms Frost.Plain.findPair_isSome
#assert_axioms Frost.Plain.signH_some
#assert_axioms Frost.Plain.aggregate_valid
#assert_axioms Frost.Plain.sset_toCL
#assert_axioms Frost.Plain.lamS_toCL
#assert_axioms Frost.Plain.groupR_toCL
#assert_axioms Frost.Plain.signH_response_eq
#assert_axioms Frost.Plain.win_check_iff
#assert_axioms Frost.Plain.PedPoP.kgOk_honest
#assert_axioms Frost.Plain.PedPoP.feldOk_honest
#assert_axioms Frost.Inter.recompI_honest
#assert_axioms Frost.Inter.vrfOk_honest
#assert_axioms Frost.Inter.findSlot_isSome
#assert_axioms Frost.Inter.sign1I_some
#assert_axioms Frost.Inter.sign2I_some
#assert_axioms Frost.Inter.aggregateI_valid
#assert_axioms Frost.Fig5.recomp_honest
#assert_axioms Frost.Fig5.rowOk_honest
#assert_axioms Frost.Fig5.vrf5_honest
#assert_axioms Frost.Fig5.sign1G_some
#assert_axioms Frost.Fig5.sign2G_some
#assert_axioms Frost.Fig5.aggregate5_valid

/-! ## Phase 3: the named reductions never use a discrete logarithm -/
#assert_axioms Frost.ROM.Interactive.simulateQ_congr_of_isQueryBoundP
#assert_axioms Frost.ROM.Interactive.isQueryBoundP_kgSeg_sign1
#assert_axioms Frost.ROM.Interactive.isQueryBoundP_prepSeg_sign1
#assert_axioms Frost.ROM.Interactive.extImplWB_eq_extImplWB0
#assert_axioms Frost.ROM.Interactive.bodyB_eq_bodyB0
#assert_axioms Frost.ROM.Interactive.extImplW_eq_extImplW0
#assert_axioms Frost.ROM.Interactive.implB_eq_implB0
#assert_axioms Frost.ROM.Interactive.cdhAdv_eq_cdhAdv0
#assert_axioms Frost.ROM.Interactive.cdhTerm_eq_cdhTerm0
#assert_axioms Frost.ROM.Interactive.theorem1_dlogFree

/-! ## Plain FROST: TS-SUF-3u, and any number of corruptions -/
#assert_axioms Frost.Plain.trivLRu_of_tf3
#assert_axioms Frost.Plain.win3u_split
#assert_axioms Frost.Plain.oaGame_loggedAll
#assert_axioms Frost.Plain.tgtB_logged
#assert_axioms Frost.Plain.groupR_update
#assert_axioms Frost.Plain.solvePB_correct
#assert_axioms Frost.Plain.card_leB
#assert_axioms Frost.Plain.outBB_good
#assert_axioms Frost.Plain.coreB_eval
#assert_axioms Frost.Plain.redBLB_sim
#assert_axioms Frost.Plain.tsSuf3u_eq
#assert_axioms Frost.Plain.tsSuf3u_split
#assert_axioms Frost.Plain.secretsB_evalDistEq
#assert_axioms Frost.Plain.omdl_geB
#assert_axioms Frost.Plain.caseB_omdl
#assert_axioms Frost.Plain.plainFrost_tsSuf3u
#assert_axioms Frost.Plain.recNZ
#assert_axioms Frost.Plain.collAt_le
#assert_axioms Frost.Plain.rColl_collAt
#assert_axioms Frost.Plain.rColl_le
#assert_axioms Frost.Plain.unifPair_le
#assert_axioms Frost.Plain.dup_le
#assert_axioms Frost.Plain.dupSig_dup
#assert_axioms Frost.Plain.shareGG_eq
#assert_axioms Frost.Plain.respDA_eq
#assert_axioms Frost.Plain.runPA_eq
#assert_axioms Frost.Plain.lamS_ne_zero
#assert_axioms Frost.Plain.dShare_eq
#assert_axioms Frost.Plain.recon_eq
#assert_axioms Frost.Plain.card_leA
#assert_axioms Frost.Plain.outBA_good
#assert_axioms Frost.Plain.coreA_eval
#assert_axioms Frost.Plain.redBLA_sim
#assert_axioms Frost.Plain.phiA_bijective
#assert_axioms Frost.Plain.omdl_geA
#assert_axioms Frost.Plain.caseA_omdl
#assert_axioms Frost.Plain.split4
#assert_axioms Frost.Plain.tsSuf3u_split4
#assert_axioms Frost.Plain.dupSig_le
#assert_axioms Frost.Plain.plainFrost_tsSuf3u_fewer
#assert_axioms Frost.Plain.tsSuf2_le_tsSuf3u
#assert_axioms Frost.Plain.win_le_tsSuf3u

/-! ## Fewer corruptions: FROST-Interactive and PedPoP (wrapper reductions) -/

#assert_axioms Frost.Fewer.sim_wrap
#assert_axioms Frost.Fewer.sim_fwd_pure
#assert_axioms Frost.Fewer.isQueryBoundP_simulateQ_two
#assert_axioms Frost.Fewer.unif_mix_evalDistEq
#assert_axioms Frost.Fewer.Inter.realGameIF_self
#assert_axioms Frost.Fewer.Inter.win_wrapI
#assert_axioms Frost.Fewer.Inter.realGameIF_le_wrap
#assert_axioms Frost.Fewer.Inter.frostInter_omdl_fewer
#assert_axioms Frost.Fewer.PlainPedPoP.wrap_wins
#assert_axioms Frost.Fewer.PlainPedPoP.wrap_bounded
#assert_axioms Frost.Fewer.PlainPedPoP.ppGame_le_wrap
#assert_axioms Frost.Fewer.PlainPedPoP.plainFrostPedPoP_omdl_fewer
#assert_axioms Frost.Fewer.InterPedPoP.wrap_wins
#assert_axioms Frost.Fewer.InterPedPoP.wrap_bounded
#assert_axioms Frost.Fewer.InterPedPoP.ppGame_le_wrap
#assert_axioms Frost.Fewer.InterPedPoP.frostInterPedPoP_omdl_fewer
#assert_axioms Frost.Fewer.Fig5.realGame5F_self
#assert_axioms Frost.Fewer.Fig5.win_wrap
#assert_axioms Frost.Fewer.Fig5.wrap5_bound
#assert_axioms Frost.Fewer.Fig5.fewer_le
#assert_axioms Frost.Fewer.Fig5.frostFig5_omdl_fewer
#assert_axioms Frost.Fewer.Fig5PedPoP.wrap_wins5
#assert_axioms Frost.Fewer.Fig5PedPoP.wrap_bounded5
#assert_axioms Frost.Fewer.Fig5PedPoP.ppGame5_le_wrap
#assert_axioms Frost.Fewer.Fig5PedPoP.frostFig5PedPoP_omdl_fewer

/-! ## Fewer corruptions in KG20's Theorem 1 model (Phase 3) -/

#assert_axioms Frost.Fewer.ROM.realGameP_eq_tape
#assert_axioms Frost.Fewer.ROM.realGamePT_eq_wrap
#assert_axioms Frost.Fewer.ROM.wrapP_bounded
#assert_axioms Frost.Fewer.ROM.jensen_mul_tsub
#assert_axioms Frost.Fewer.ROM.theorem1_avg
#assert_axioms Frost.Fewer.ROM.realGameP_eq_avg
#assert_axioms Frost.Fewer.ROM.theorem1_fewer

/-! ## Every declaration of the library -/

#assert_all_axioms Frost

/-! ## The named reductions take no discrete logarithm

The adversaries and wrappers that the security theorems name, in the form that does not take the
generator hypothesis (`theorem1_dlogFree`, `theorem1_fewer`; `bodyB` and `cdhAdv` of `theorem1`
are proved equal to `bodyB0` and `cdhAdv0`). -/

#assert_no_dlog
  -- Phase 3: Theorem 1 (DL solver body, Schnorr adapter, CDH adversaries), key-only reduction
  Frost.ROM.Interactive.bodyB0 Frost.ROM.advX Frost.ROM.Interactive.cdhAdv0
  Frost.ROM.KeyOnly.reduction Frost.ROM.KeyOnly.dlogSolver
  -- Phase 3 with fewer corruptions
  Frost.Fewer.ROM.wrapP Frost.Fewer.ROM.dlogAvg Frost.Fewer.ROM.cdhAvg
  -- Phase 4: plain FROST, TS-SUF-3u, PedPoP
  Frost.Plain.cached Frost.Plain.redBL Frost.Plain.redBLA Frost.Plain.redBLB
  Frost.Plain.PedPoP.toB
  -- Phase 5: FROST-Interactive variant
  Frost.Inter.redI Frost.Inter.PedPoP.toB
  -- Phase 6: exact Figs. 4–5
  Frost.Fig5.red5 Frost.Fig5.PedPoP.toB5
  -- Fewer corruptions: the wrappers
  Frost.Fewer.Inter.wrapI Frost.Fewer.PlainPedPoP.wrapPP Frost.Fewer.InterPedPoP.wrapIPP
  Frost.Fewer.Fig5.wrap5 Frost.Fewer.Fig5PedPoP.wrapPP5

end Tests.AxiomAudit
