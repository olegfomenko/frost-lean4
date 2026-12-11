# frost-lean4

Machine-checked proofs about **FROST** (Komlo–Goldberg, *FROST: Flexible Round-Optimized
Schnorr Threshold Signatures*, SAC 2020), in Lean 4 with Mathlib and
[VCVio](https://github.com/Verified-zkEVM/VCVio).

**Phase 1 covers the distributed key generation (KeyGen, KG20 Fig. 1)**, under the paper's own
trust assumptions. Every headline theorem is checked by an axiom audit that fails the build on
`sorry`, `native_decide`, or any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
Cryptographic assumptions are hypotheses or explicit events, never axioms. One step of the
paper's argument is **not** proved: extracting the corrupted participants' secrets from their
proofs of knowledge. See [What is not proved](#what-is-not-proved).

The plan is in [`PLAN.md`](PLAN.md); the step-by-step map from the paper to Lean is in
[`docs/PaperMap.md`](docs/PaperMap.md).

## Build

```
lake exe cache get     # Mathlib cache (first build only)
lake build             # library, test vectors and axiom audit
```

Lean `v4.36.0`, VCVio `v4.36.0`. The first build compiles the VCVio modules used (about 2 min).

## What is proved

### Building blocks
* **Shamir** (`Frost/Shamir/`):
  * `sum_lagrangeAtZero_mul_evalCoeffs`: any `t` shares reconstruct `f(0)`;
  * `eq_of_evalCoeffs_eq`: a polynomial of degree below `t` is determined by `t` points;
  * `evalCoeffs_sum`: shares add, which is how Pedersen's DKG combines the dealers.
* **Feldman VSS** (`Frost/Feldman/Commitment.lean`):
  * `shareValid_iff`: against any commitment, a share passes the check iff it lies on the
    committed polynomial;
  * `commit_injective`: commitments are binding;
  * `sum_lagrangeAtZero_smul_evalExp`: interpolation in the exponent works for arbitrary
    commitments.
* **Proof of knowledge of `aᵢ₀`** (`Frost/PoK/`):
  * completeness and special soundness;
  * `sigma_verify_iff`: the FROST check is VCVio's Schnorr Σ-protocol, giving perfect HVZK
    (`sigma_hvzk`);
  * `replay_prob_le`: a single-shot bound — a fixed transcript passes a fresh challenge with
    probability ≤ `1/|F|`;
  * `pok_knowledgeExtraction`: random-oracle extraction for a statement **fixed in advance**
    (VCVio's forking extractor).

### The protocol (`Frost/DKG/`)
* `Party.lean`: Fig. 1 as one participant's algorithm.
* `Execution.lean`: executions against a **static, rushing** adversary. Consistent broadcast,
  private authenticated channels, identification, reliable delivery and abort-on-misbehaviour
  are part of the model (T1–T8). As in Fig. 1, honest participants send their Round-2 shares
  only after their own Round-1 checks pass.
* `Correctness.lean`: the exact outputs of an all-honest run, and reconstruction of the secret.

### Guarantees against any adversary (`Properties.lean`)
These hold for every hash function and **any** number of corruptions:
* `agreement`: participants that finish agree on `Y` and all `Yⱼ`. This holds by construction
  from consistent broadcast.
* `verificationShare_eq`: an honest participant's public share is `sⱼ • g` in everyone's table.
* `sum_lagrange_verificationShares`: any `t` public shares interpolate to `Y`.
* `no_false_blame`: an abort never blames an honest participant.
* `round1_abort_agreement`: honest participants abort in Round 1 together.
* `committed_secret`: there is a unique committed polynomial `A` with `Y = A(0) • g`, and every
  honest participant that finishes holds `A(pt i)`.
* `honest_shares_reconstruct`, `succeeded_honest_reconstruct`: honest participants' actual
  outputs reconstruct `dlog Y`. When every honest participant finishes and at least `t` are
  honest, they jointly hold the key.

### Secrecy (`Secrecy.lean`, `SimKeyGen.lean`)
* `keyGen_secrecy`: take any static adversary corrupting fewer than `t` participants, whose
  strategy may depend arbitrarily on the random oracle, and any honest participant `h`. The
  adversary's **entire view** of the real execution, with `h`'s secret `x`, is distributed
  **exactly** as the explicit simulator `keyGenSimulator` run on `ω = g^x`. The view is the
  oracle, the honest broadcasts, and the shares sent to corrupted participants.
* The simulator is the paper's App. A.1 `SimKeyGen` (`simGame`), including programming the
  oracle at `(h, Φ, ω, R)`. The theorem names this fixed simulator, because a statement
  "there exists a simulator" would be trivially true.
* `realGameC_evalDistEq_simGameC`: the same equality, jointly with the other honest
  participants' coins.
* **Oracle model.** The random oracle is a uniformly random function, given to the adversary
  in full. This is information-theoretic, not the query-based model of KG20's proof:
  * the simulation is perfect only because there is no "queried before" event to bound;
  * neither the simulator nor the reduction is efficient;
  * forking, needed for extraction, cannot be expressed in this model.
* `outcome_eq_publicOutcome`, `realGame_outcome_eq`: an honest participant's abort or success,
  and whom it blames, is a function of the adversary's view, so the adversary learns nothing
  more from it.
* `realView_evalDistEq_simView`: the oracle-free core of the simulation, for one participant.
  `shares_evalDistEq` gives Shamir privacy.

### Reduction pieces and rogue keys (`Reduction.lean`)
* `extractDLog_correct` (App. A, Eq. 2) and `dlog_groupKey_of_forgeries` (Alg. 3).
* `simGameC_support`: on every run of the simulated KeyGen, `ω` is embedded in the group key, and
  the other honest participants' contributions are commitments to coins the reduction holds.
* `extraction_real_evalDistEq_sim`: any extractor behaves identically on the real and the
  simulated KeyGen.
* `reduction_success`: the reduction `C(ω)` outputs `dlog ω` whenever its extraction stage
  returns the corrupted participants' `aₗ₀` and `dlog Y`, for any `n`. It is a correctness
  statement *conditional on* extraction, and the extraction stage is an arbitrary, unbounded
  computation.
* `rogueKey_fixes_groupKey`: without proofs of knowledge, one corrupted participant fixes `Y`.
* `rogueKey_witness_reveals`: a witness for a rogue key yields the discrete log of the honest
  participants' combined key.

### Interface and tests
* `Interface.lean`: `keyGen_guarantee` bundles the deterministic facts the signing phase uses.
* `Tests/Vectors.lean`: a 2-of-3 run over `ZMod 101` evaluated by the kernel. It also shows a
  cheating dealer causing a Round-2 abort for one honest participant while another finishes.
* `Tests/AxiomAudit.lean`: `#assert_axioms` on every headline theorem.

## What is not proved

* **Extracting the corrupted participants' secrets.** KG20 App. A.1 needs every corrupted
  participant's `aₗ₀`, extracted from its proof of knowledge for a statement it chose
  adaptively (rushing, with oracle access). The paper invokes "the extractor" without analysis.
  Here:
  * extraction is proved only for a statement fixed in advance (`pok_knowledgeExtraction`);
  * the adaptive, multi-party extractor and the signing-phase forking that yields `dlog Y` are
    an explicit success event in `reduction_success`;
  * consequently, **resistance to rogue-key attacks is not proved**. What is proved is why the
    proofs of knowledge matter (`rogueKey_*`) and that extraction would suffice.
* **Robustness, guaranteed output, uniform keys.** The paper accepts aborts and the "Stop, Kill
  and Rewind" bias. Round-2 aborts can differ between honest participants, and blames made by
  corrupted participants (framing) are outside the model.
* **Adaptive corruption, multiple sessions, running time, query-based oracle.** Not modelled:
  * the deletion steps of Fig. 1, which only matter against adaptive corruption;
  * replay across sessions;
  * the cost of the simulator and the reduction;
  * a query-counting random oracle. Closing the extraction gap would need such a model (a
    VCVio `OracleComp` game).
* **Small differences from the paper:**
  * challenges range over all of `ℤ_q`, not `ℤ_q^*`;
  * secrecy assumes `t ≤ |F|`;
  * if `h` is itself corrupted, `keyGen_secrecy` still holds but says nothing.
* **The signing protocol and KG20 Theorem 1** (Phase 2).
