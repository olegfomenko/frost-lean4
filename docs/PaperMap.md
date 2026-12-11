# From KG20 to Lean

KG20 = Komlo, Goldberg, *FROST*, SAC 2020 (final version). Fig. = figure, App. = appendix.
"Proved" = a theorem in the axiom audit. "Assumed" = an explicit hypothesis or success event.
"Not modelled" = outside this formalization.

## Fig. 1 — FROST KeyGen

| Step | Paper | Lean |
|---|---|---|
| R1.1 | sample `aᵢ₀ … aᵢ₍ₜ₋₁₎`, `fᵢ(x) = ∑ aᵢⱼ xʲ` | `HonestCoins.coeffs`; `evalCoeffs` |
| R1.2 | `k`, `Rᵢ = gᵏ`, `cᵢ = H(i, Φ, g^{aᵢ₀}, Rᵢ)`, `μᵢ = k + aᵢ₀ cᵢ` | `pokProve` (hashes the index `i : Fin n`; the point is `Setup.pt i`) |
| R1.3 | `Cᵢ = ⟨g^{aᵢ₀}, …⟩` | `commit` |
| R1.4 | broadcast `(Cᵢ, σᵢ)` | `Round1Msg`, `broadcastOf` |
| R1.5 | check `Rₗ = g^{μₗ} φₗ₀^{-cₗ}`, abort | `Round1Ok`, `Round1Pass`, `run` |
| R2.1 | send `(ℓ, fᵢ(ℓ))` securely, only after R1.5 passed | `round2Share`; `view2Of` releases shares only if `Round1Pass` |
| R2.2 | check `g^{fₗ(i)} = ∏ₖ φₗₖ^{iᵏ}`, abort | `Round2Ok`, `ShareValid`, `evalExp`, `run` |
| R2.3 | `sᵢ = ∑ₗ fₗ(i)` | `finalize` |
| R2.4 | `Yᵢ = g^{sᵢ}`, `Y = ∏ φⱼ₀`, public `Yᵢ` | `groupKey`, `verificationShare` |
| deletions | delete `σₗ`, `fᵢ`, received shares | not modelled (static corruption only) |

## Assumptions (KG20 §4, §5.1)

| | Paper | Lean |
|---|---|---|
| T1 | fewer than `t` static corruptions | `Adversary.corrupt` fixed in advance; `|T| < t` is a hypothesis of `keyGen_secrecy` |
| T2 | commitments broadcast consistently | one `broadcastOf` for everyone; rushing `Adversary.round1` |
| T3 | shares sent securely | `view2Of`: only honest→corrupted shares, after Round 1 passed |
| T4 | participant identification | messages indexed by sender; `Blame.culprit` |
| T5 | reliable delivery | total, synchronous `output` |
| T6 | abort on misbehaviour | `Except Blame KeyShare`; protocol-level `Succeeded` |
| T7 | ROM, discrete log | `Secrecy.Oracle` sampled uniformly, given to the adversary; `IsGenerator` |
| T8 | participants fixed out of band | `Setup` |

## Security argument (KG20 §5.1, §6, App. A)

| Paper | Status | Lean |
|---|---|---|
| Feldman checks give a consistent view | proved | `shareValid_iff`, `committed_secret`, `agreement`, `verificationShare_eq` |
| aborts identify the culprit | proved (honest parties' blames only) | `no_false_blame`, `round1_abort_agreement` |
| Simulating KeyGen: `x̄` random, `φ₀ = ω`, Lagrange in the exponent, simulated proof, `H(i, Φ, ω, R) := c` | proved, perfect, against any static adversary, for any `n`; the oracle is a whole random function given to the adversary (information-theoretic, so no `q_H/q` term and no efficiency) | `Secrecy.simGame`, `keyGenSimulator`, `realGame_evalDistEq_simGame`, `keyGen_secrecy` |
| "the case for general n is similar" | proved for the adversary's view | `keyGen_secrecy` (other honest participants run honestly; the simulator lacks their secret shares, which matters for signing) |
| `Yₜ` derived from public data | proved | `verificationShare`, `verificationShare_eq` |
| `C(ω)`, Algorithm 2 | KeyGen part proved, conditional on extraction; for `n > t` the reduction supplies the other honest `aₗ₀` from its own coins | `Secrecy.reduction`, `reduction_success`, `simGameC_support` |
| `ExtractDLog`, Algorithm 3 / Eq. 2 | proved | `dlog_groupKey_of_forgeries`, `extractDLog_correct` |
| "the extractor for the zero-knowledge proofs" | **assumed** (fixed-statement case proved) | `pok_knowledgeExtraction`; joint adaptive case is the success event of `reduction_success` |
| PoK prevents rogue-key attacks (§5.1) | **not proved**; the attack and why extraction defeats it are proved | `rogueKey_fixes_groupKey`, `rogueKey_witness_reveals` |
| Φ prevents replay (§5.1) | single-shot core only | `replay_prob_le` |
| GFA / forking for signatures, Theorem 1 | Phase 2; needs a query-based oracle model | — |
