import Frost.DKG.Secrecy
import Frost.PoK.VCVio
import Frost.PoK.Adaptive

/-!
  # The KeyGen part of the reduction (KG20 App. A.1, Algorithms 2–3), and rogue keys

  KG20's reduction `C(ω)` (App. A, Algorithm 2) runs `SimKeyGen` with the discrete-log
  challenge `ω` embedded as honest participant `h`'s `φ_{h0}`. It then extracts the corrupted
  participants' `a_{ℓ0}` and obtains `dlog Y` from two forgeries, which is the signing-phase
  forking. Finally `ExtractDLog` (Algorithm 3) outputs `dlog ω = dlog Y − ∑_{ℓ ≠ h} a_{ℓ0}`
  (Equation 2). For `n > t` the other honest participants' `a_{ℓ0}` come from the reduction's own
  coins (`simGameC` returns them).

  What this module proves, and what it leaves open:

  * **Proved.** The algebra of Algorithm 3 holds for arbitrary broadcasts, so against every
    adversary.
  * **Proved.** In the simulated KeyGen (`Secrecy.simGameC`) the challenge really is
    embedded: on every possible run the broadcast `φ_{h0}` equals `ω`, and every other honest
    `φ_{ℓ0}` is the commitment to the coin the reduction holds.
  * **Proved.** Any extraction stage run on the simulated KeyGen succeeds with the same
    probability as on the real KeyGen (`extraction_real_evalDistEq_sim`, from secrecy). So the
    extractor's success can be measured against real executions.
  * **Proved.** The reduction succeeds whenever the extraction stage returns the corrupted
    participants' `a_{ℓ0}` and `dlog Y` (`reduction_success`). Its content is the embedding and
    Eq. 2. The extraction stage is an arbitrary computation here, so nothing about its
    efficiency or success is claimed.
  * **Not proved in this model: the extraction stage itself.** This stage finds every
    corrupted participant's `a_{ℓ0}` from its proof of knowledge, for a statement the participant
    chose adaptively, together with `dlog Y`. KG20 invokes "the extractor" without analysis.
    In this whole-table model it stays an explicit success event, never an axiom. One proof can
    be extracted by forking, for an adaptively chosen statement
    (`Frost.PoK.adaptiveExtract_success_of_acceptance`). In the query-model games the whole
    reduction is proved: joint extraction by rerunning KeyGen round 1
    (`Frost.ROM.Interactive.kgExtract_fail_le`) and the signing-phase forking give
    `Frost.ROM.Interactive.theorem1`, and the PedPoP theorems of Phases 4–6 extract the same
    way (`prEvent_extFail_le`).

  **Rogue keys** (§5.1): without the Round-1 proofs, one corrupted participant can fix the group
  key to any value (`rogueKey_fixes_groupKey`). With them, a valid witness for such a rogue
  `φ`, combined with the discrete log of the target, yields the discrete log of the other
  participants' combined key (`rogueKey_witness_reveals`; the honest participants' key when one
  participant is corrupted). That is why extraction turns a rogue
  key into a discrete-log solution. In this model extraction stays a hypothesis; the query-model
  theorems (`theorem1`, the PedPoP theorems) prove it and so cover rogue-key forgers.

  Checked claims:

  * `dlog_groupKey_of_forgeries` (Alg. 3 step 1): two valid Schnorr signatures under `Y` with
    the same `R` and distinct challenges give `dlog Y`.
  * `extractDLog_correct` (Alg. 3 step 2, Eq. 2).
  * `groupKey_of_embedded`, `simGame_embeds`, `simGameC_support`: the challenge is embedded in
    the group key of the simulated execution, next to the honest participants' known
    contributions.
  * `extraction_real_evalDistEq_sim`: any extraction stage behaves identically on the real and
    the simulated KeyGen.
  * `reduction_success`: `C(ω)` outputs `dlog ω` with probability at least that of correct
    extraction (corrupted `a_{ℓ0}` and `dlog Y`) on the simulated KeyGen, for any `n`.
  * `rogueKey_fixes_groupKey`, `rogueKey_witness_reveals`.
-/

open OracleComp Finset
open scoped ENNReal

namespace Frost.DKG

section Algebra

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]

/-- **ExtractDLog, step 1.** Two valid Schnorr signatures `z • g = R + c • Y`,
`z' • g = R + c' • Y` with the same `R` and `c ≠ c'` give `((z - z') / (c - c')) • g = Y`. -/
theorem dlog_groupKey_of_forgeries {g Y R : G} {c c' z z' : F}
    (h : TranscriptValid g Y R c z) (h' : TranscriptValid g Y R c' z') (hc : c ≠ c') :
    ((z - z') / (c - c')) • g = Y :=
  pok_specialSound h h' hc

/-- **ExtractDLog, step 2 (App. A, Eq. 2).** For any broadcasts in which participant `h`'s
`φ_{h0}` is `ω`, given `aₗ` with `aₗ • g = φₗ₀` for every other `ℓ` and `y` with `y • g = Y`,
the value `y - ∑_{ℓ ≠ h} aₗ` is the discrete logarithm of `ω`. -/
theorem extractDLog_correct {g : G} (msgs : Fin n → Round1Msg t F G) (h : Fin n) {ω : G}
    (hω : (msgs h).commitment 0 = ω) (a : Fin n → F)
    (ha : ∀ l, l ≠ h → a l • g = (msgs l).commitment 0) {y : F}
    (hy : y • g = groupKey msgs) :
    (y - ∑ l ∈ univ.erase h, a l) • g = ω := by
  rw [sub_smul, hy, groupKey, ← Finset.add_sum_erase _ _ (mem_univ h), hω, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun l hl => ha l (ne_of_mem_erase hl)]
  abel

omit [Field F] [Module F G] in
/-- In any execution in which participant `h` broadcasts the commitment `C` with `C 0 = ω`, the
group key is `ω + ∑_{ℓ ≠ h} φₗ₀`: the challenge is embedded in `Y`. -/
theorem groupKey_of_embedded (msgs : Fin n → Round1Msg t F G) (h : Fin n) {ω : G}
    (hω : (msgs h).commitment 0 = ω) :
    groupKey msgs = ω + ∑ l ∈ univ.erase h, (msgs l).commitment 0 := by
  rw [groupKey, ← Finset.add_sum_erase _ _ (mem_univ h), hω]

omit [Field F] [Module F G] in
/-- **Rogue key without proofs of knowledge.** Whatever the others broadcast, if participant
`ℓ` broadcasts a commitment with `φₗ₀ = X - ∑_{m ≠ ℓ} φₘ₀`, the group key is `X`. So, without
the Round-1 check, one corrupted participant fixes the group key, for instance to a key whose
discrete logarithm it knows. -/
theorem rogueKey_fixes_groupKey (msgs : Fin n → Round1Msg t F G) (l : Fin n) (X : G)
    (C : Fin t → G) (hC : C 0 = X - ∑ m ∈ univ.erase l, (msgs m).commitment 0)
    (σ : PoK F G) :
    groupKey (Function.update msgs l ⟨C, σ⟩) = X := by
  rw [groupKey_of_embedded _ l (ω := C 0) (by simp)]
  rw [Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (ne_of_mem_erase hm)], hC]
  abel

/-- **The proof of knowledge defeats rogue keys.** If `ℓ`'s rogue `φₗ₀ = X - ∑_{m ≠ ℓ} φₘ₀` comes
with a witness `a` (`a • g = φₗ₀`, what extraction from a valid proof yields) and `s` is a discrete
log of the target `X`, then `s - a` is the discrete log of the other participants' combined
key `∑_{m ≠ ℓ} φₘ₀`. So a rogue key with an extractable proof solves discrete log for the honest
contribution. -/
theorem rogueKey_witness_reveals {g : G} (msgs : Fin n → Round1Msg t F G) (l : Fin n) {X : G}
    {C : Fin t → G} (hC : C 0 = X - ∑ m ∈ univ.erase l, (msgs m).commitment 0) {a s : F}
    (ha : a • g = C 0) (hs : s • g = X) :
    (s - a) • g = ∑ m ∈ univ.erase l, (msgs m).commitment 0 := by
  rw [sub_smul, ha, hC, hs]
  abel

end Algebra

namespace Secrecy

variable {F G Ctx : Type} [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx]
  {n d : ℕ}

/-- The broadcasts, rebuilt from the adversary's view: visible honest broadcasts, and the
adversary's own answers at corrupted indices. -/
def broadcastOfView (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    (v : AdvView n d F G Ctx) : Fin n → Round1Msg (d + 1) F G :=
  fun l => match v.2.1 l with
    | some m => m
    | none => (AF v.1).round1 v.2.1 l

/-- In the simulated execution, the honest participant `h` broadcasts `φ_{h0} = ω`, on every
possible run. -/
theorem simGame_embeds (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F}
    (emb : CoalitionEmbedding S T P) {h : Fin n} (hh : h ∉ T) (ω : G) :
    ∀ v ∈ support (simGame S AF emb h ω), (broadcastOfView AF v h).commitment 0 = ω := by
  intro v hv
  simp only [simGame, simPart, mem_support_bind_iff, support_map, Set.mem_image,
    mem_support_pure_iff] at hv
  obtain ⟨p, ⟨q, _, rfl⟩, coins, _, rfl⟩ := hv
  simp [broadcastOfView, assemble, view1Of, hT, hh]

/-- In the simulated execution, on every possible run, the embedded participant `h` broadcasts
`φ_{h0} = ω`, and every other honest participant `ℓ` broadcasts `φ_{ℓ0} = aₗ₀ • g` for the
`aₗ₀` in the returned coins. -/
theorem simGameC_support (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) {T : Finset (Fin n)}
    (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F} (emb : CoalitionEmbedding S T P)
    {h : Fin n} (hh : h ∉ T) (ω : G) :
    ∀ e ∈ support (simGameC S AF emb h ω),
      (broadcastOfView AF e.1 h).commitment 0 = ω ∧
      ∀ l, l ∉ T → l ≠ h → (broadcastOfView AF e.1 l).commitment 0 = e.2.1 l 0 • S.g := by
  intro e he
  simp only [simGameC, simPart, mem_support_bind_iff, support_map, Set.mem_image,
    mem_support_pure_iff] at he
  obtain ⟨p, ⟨q, _, rfl⟩, coins, _, rfl⟩ := he
  refine ⟨by simp [broadcastOfView, assemble, view1Of, hT, hh], fun l hl hlh => ?_⟩
  simp [broadcastOfView, assemble, view1Of, hT, hl, Function.update_of_ne hlh,
    Execution.honestMsg, round1, commit, ofCoins]

/-- An extraction stage `ext` run on the output of a KeyGen game. -/
def withExtraction {α β : Type} (game : ProbComp α) (ext : α → ProbComp β) :
    ProbComp (α × β) := do
  let v ← game
  let r ← ext v
  return (v, r)

/-- **Extraction cannot tell real from simulated KeyGen.** Any extraction stage, given the
adversary's view and the other honest participants' coins, has the same output distribution,
jointly with its input, on the real execution with secret `x` and on the simulated execution
with `ω = x • g`. So a success bound for an extractor on real executions transfers to the
reduction. -/
theorem extraction_real_evalDistEq_sim {β : Type} (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) {T : Finset (Fin n)}
    (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F} (emb : CoalitionEmbedding S T P)
    (h : Fin n) (x : F) (ext : AdvView n d F G Ctx × Coins n d F → ProbComp β) :
    withExtraction (realGameC S AF h x) ext =ᵈ
      withExtraction (simGameC S AF emb h (x • S.g)) ext :=
  EvalDistEq.bind_left (realGameC_evalDistEq_simGameC S AF hT emb h x) _

/-- The extraction stage's output is correct: `aₗ` opens `φₗ₀` for every **corrupted** `ℓ`
(as in KG20 Alg. 3, which subtracts only the corrupted participants' `a_{ℓ0}`), and `y` is the
discrete logarithm of the group key. -/
def ExtractionCorrect (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    (T : Finset (Fin n)) (e : (AdvView n d F G Ctx × Coins n d F) × (Fin n → F) × F) : Prop :=
  (∀ l ∈ T, e.2.1 l • S.g = (broadcastOfView AF e.1.1 l).commitment 0) ∧
    e.2.2 • S.g = groupKey (broadcastOfView AF e.1.1)

/-- The reduction `C(ω)` of KG20 App. A, Algorithm 2, around an extraction stage `ext`. Run
`SimKeyGen(ω)` with the adversary, playing the other honest participants with known coins.
Extract the corrupted `aₗ` and `y`, then output `y - ∑_{ℓ ≠ h} aₗ₀`, where `aₗ₀` is the extracted
value for corrupted `ℓ` and the reduction's own coin for honest `ℓ`. -/
noncomputable def reduction (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} {P : Sim.Points d F} (emb : CoalitionEmbedding S T P) (h : Fin n)
    (ext : AdvView n d F G Ctx × Coins n d F → ProbComp ((Fin n → F) × F)) (ω : G) :
    ProbComp F :=
  (fun e => e.2.2 - ∑ l ∈ univ.erase h, (if l ∈ T then e.2.1 l else e.1.2.1 l 0)) <$>
    withExtraction (simGameC S AF emb h ω) ext

/-- **The reduction succeeds whenever extraction does.** The probability that `C(ω)` outputs
`dlog ω` is at least the probability that the extraction stage, run on the simulated KeyGen,
returns the corrupted participants' `a_{ℓ0}` and `dlog Y`. The embedding of `ω` and the honest
participants' contributions are proved (`simGameC_support`), not assumed. The extraction stage
itself is arbitrary here: its efficiency and success are the open step. -/
theorem reduction_success (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F}
    (emb : CoalitionEmbedding S T P) {h : Fin n} (hh : h ∉ T)
    (ext : AdvView n d F G Ctx × Coins n d F → ProbComp ((Fin n → F) × F)) (ω : G) :
    Pr{let e ← withExtraction (simGameC S AF emb h ω) ext}[ExtractionCorrect S AF T e] ≤
      Pr{let a ← reduction S AF emb h ext ω}[a • S.g = ω] := by
  unfold reduction
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun e he hc => ?_
  simp only [withExtraction, mem_support_bind_iff, mem_support_pure_iff] at he
  obtain ⟨v, hv, r, _, rfl⟩ := he
  obtain ⟨hω, hhon⟩ := simGameC_support S AF hT emb hh ω v hv
  refine extractDLog_correct (broadcastOfView AF v.1) h hω
    (fun l => if l ∈ T then r.1 l else v.2.1 l 0) (fun l hl => ?_) hc.2
  by_cases hlT : l ∈ T
  · simpa [hlT] using hc.1 l hlT
  · simpa [hlT] using (hhon l hlT hl).symm

end Secrecy

end Frost.DKG
