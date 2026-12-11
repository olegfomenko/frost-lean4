import Frost.Feldman.Commitment
import Frost.PoK.Schnorr

/-!
  # FROST KeyGen: one participant's algorithm (KG20 Fig. 1)

  The protocol of KG20 Fig. 1, written as the deterministic algorithm of one participant.
  Randomness (the coefficients `aᵢⱼ` and the proof nonce `k`) is passed in, and the hash is an
  arbitrary function, so the adversarial and probabilistic layers can quantify over all of them.

  | Fig. 1 step | Lean |
  |---|---|
  | R1.1 sample `aᵢ₀ … aᵢ₍ₜ₋₁₎`, `fᵢ` | coefficient vector `a : Fin t → F` (input) |
  | R1.2 proof `σᵢ = (Rᵢ, μᵢ)` | `round1` via `pokProve` |
  | R1.3 commitment `Cᵢ` | `round1` via `commit` |
  | R1.4 broadcast `(Cᵢ, σᵢ)` | `Round1Msg`; delivery is modelled in `Frost.DKG.Execution` |
  | R1.5 verify every `σₗ`, abort | `Round1Ok`, first stage of `run` |
  | R2.1 send `(ℓ, fᵢ(ℓ))` | `round2Share` |
  | R2.2 verify shares, abort | `Round2Ok`, second stage of `run` |
  | R2.3 `sᵢ = ∑ₗ fₗ(i)` | `KeyShare.secretShare` in `finalize` |
  | R2.4 `Yᵢ`, `Y` | `verificationShare`, `groupKey` in `finalize` |

  Participants are `Fin n`, with public evaluation points `pt : Fin n → F` that are injective
  and nonzero (the paper uses `pt i = i`). An abort names the participant whose check failed
  (KG20 §4 "Participant Identification"): the first such participant, in index order.

  The deletion instructions of Fig. 1 matter only against adaptive corruption, which the paper
  does not consider, so they are not modelled.

  Checked claims:

  * `run_eq_ok_iff`: a participant finishes exactly when every check passes, with output
    `finalize`.
  * `run_eq_error`: an abort names a participant `ℓ ≠ i` whose Round-1 proof or Round-2 share
    failed its check.
-/

namespace Frost.DKG

variable {F G Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ}

/-- Public parameters fixed out of band (KG20 §5.1; assumption T8): generator `g`, evaluation
points, and context string `Φ`. -/
structure Setup (n : ℕ) (F G Ctx : Type*) [Field F] [AddCommGroup G] [Module F G] where
  /-- The group generator. -/
  g : G
  /-- The public evaluation point (identifier) of each participant. -/
  pt : Fin n → F
  /-- Distinct participants have distinct points. -/
  pt_injective : Function.Injective pt
  /-- No participant's point is `0`, where the secret sits. -/
  pt_ne_zero : ∀ i, pt i ≠ 0
  /-- The context string `Φ` hashed into every proof of knowledge. -/
  ctx : Ctx

/-- The Round-1 broadcast `(Cᵢ, σᵢ)`. -/
structure Round1Msg (t : ℕ) (F G : Type*) where
  /-- The Feldman commitment `Cᵢ = ⟨φᵢ₀, …, φᵢ₍ₜ₋₁₎⟩`. -/
  commitment : Fin t → G
  /-- The proof of knowledge `σᵢ` of `aᵢ₀ = dlog φᵢ₀`. -/
  proof : PoK F G

/-- The round in which a check failed. -/
inductive Round
  | one
  | two
  deriving DecidableEq, Repr

/-- An abort: the participant blamed and the round of the failed check. -/
structure Blame (n : ℕ) where
  /-- The participant whose message failed a check. -/
  culprit : Fin n
  /-- The round of the failed check. -/
  round : Round
  deriving DecidableEq, Repr

/-- A participant's KeyGen output. -/
structure KeyShare (n : ℕ) (F G : Type*) where
  /-- The long-lived secret signing share `sᵢ`. -/
  secretShare : F
  /-- The group public key `Y`. -/
  groupKey : G
  /-- Every participant's public verification share `Yⱼ`. -/
  verificationShares : Fin n → G

variable [NeZero t]

/-- Round 1 (steps 1–3): commit to the coefficients `a` and prove knowledge of `a 0` with nonce
`k`. -/
def round1 (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n) (a : Fin t → F)
    (k : F) : Round1Msg t F G :=
  ⟨commit S.g a, pokProve S.g H i S.ctx (a 0) k⟩

/-- Round 2 step 1: the share `fᵢ(ℓ)` for participant `ℓ`. -/
def round2Share (S : Setup n F G Ctx) (a : Fin t → F) (l : Fin n) : F :=
  evalCoeffs a (S.pt l)

/-- Round 1 step 5: the proof broadcast by `ℓ` verifies against its own `φₗ₀`. -/
def Round1Ok (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (l : Fin n)
    (m : Round1Msg t F G) : Prop :=
  PokVerify S.g H l S.ctx (m.commitment 0) m.proof

/-- Round 2 step 2: participant `i` accepts share `s` from the sender of `m`. -/
def Round2Ok (S : Setup n F G Ctx) (i : Fin n) (m : Round1Msg t F G) (s : F) : Prop :=
  ShareValid S.g m.commitment (S.pt i) s

instance instDecidableRound1Ok [DecidableEq G] (S : Setup n F G Ctx)
    (H : ChallengeFn (Fin n) Ctx F G) (l : Fin n) (m : Round1Msg t F G) :
    Decidable (Round1Ok S H l m) :=
  inferInstanceAs (Decidable (PokVerify _ _ _ _ _ _))

instance instDecidableRound2Ok [DecidableEq G] (S : Setup n F G Ctx) (i : Fin n)
    (m : Round1Msg t F G) (s : F) : Decidable (Round2Ok S i m s) :=
  inferInstanceAs (Decidable (ShareValid _ _ _ _))

/-- Round 1 step 5 succeeds for participant `i`: every other participant's proof verifies. -/
def Round1Pass (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n)
    (msgs : Fin n → Round1Msg t F G) : Prop :=
  ∀ l, l ≠ i → Round1Ok S H l (msgs l)

instance instDecidableRound1Pass [DecidableEq G] (S : Setup n F G Ctx)
    (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n) (msgs : Fin n → Round1Msg t F G) :
    Decidable (Round1Pass S H i msgs) :=
  inferInstanceAs (Decidable (∀ l, l ≠ i → _))

/-- The group public key `Y = ∑ₗ φₗ₀` (Round 2 step 4). -/
def groupKey (msgs : Fin n → Round1Msg t F G) : G :=
  ∑ l, (msgs l).commitment 0

/-- The public verification share `Yⱼ = ∑ₗ evalExp Cₗ (pt j)`, computable by anyone from the
broadcasts (Round 2 step 4). -/
def verificationShare (S : Setup n F G Ctx) (msgs : Fin n → Round1Msg t F G) (j : Fin n) : G :=
  ∑ l, evalExp (msgs l).commitment (S.pt j)

/-- Round 2 steps 3–4: sum the received shares and derive the public keys. -/
def finalize (S : Setup n F G Ctx) (msgs : Fin n → Round1Msg t F G) (shares : Fin n → F) :
    KeyShare n F G :=
  ⟨∑ l, shares l, groupKey msgs, verificationShare S msgs⟩

/-- The first participant, in index order, satisfying `p`. -/
def firstFailure (p : Fin n → Prop) [DecidablePred p] : Option (Fin n) :=
  (List.finRange n).find? fun l => decide (p l)

theorem firstFailure_eq_none_iff (p : Fin n → Prop) [DecidablePred p] :
    firstFailure p = none ↔ ∀ l, ¬ p l := by
  simp [firstFailure, List.find?_eq_none]

theorem firstFailure_spec {p : Fin n → Prop} [DecidablePred p] {l : Fin n}
    (h : firstFailure p = some l) : p l := by
  simpa using List.find?_some h

variable [DecidableEq G]

/-- Participant `i`'s complete KeyGen run, given every participant's broadcast `msgs` and the
shares `shares ℓ` that `i` received from each `ℓ` (`shares i` is its own `fᵢ(i)`). -/
def run (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n)
    (msgs : Fin n → Round1Msg t F G) (shares : Fin n → F) : Except (Blame n) (KeyShare n F G) :=
  match firstFailure (fun l => l ≠ i ∧ ¬ Round1Ok S H l (msgs l)) with
  | some l => .error ⟨l, .one⟩
  | none =>
    match firstFailure (fun l => l ≠ i ∧ ¬ Round2Ok S i (msgs l) (shares l)) with
    | some l => .error ⟨l, .two⟩
    | none => .ok (finalize S msgs shares)

/-- A participant finishes with output `o` exactly when every other participant's proof and
share pass their checks and `o` is `finalize`. -/
theorem run_eq_ok_iff (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n)
    (msgs : Fin n → Round1Msg t F G) (shares : Fin n → F) (o : KeyShare n F G) :
    run S H i msgs shares = .ok o ↔
      (∀ l, l ≠ i → Round1Ok S H l (msgs l)) ∧
      (∀ l, l ≠ i → Round2Ok S i (msgs l) (shares l)) ∧ o = finalize S msgs shares := by
  unfold run
  rcases h1 : firstFailure (fun l => l ≠ i ∧ ¬ Round1Ok S H l (msgs l)) with _ | l1
  · rcases h2 : firstFailure (fun l => l ≠ i ∧ ¬ Round2Ok S i (msgs l) (shares l)) with _ | l2
    · rw [firstFailure_eq_none_iff] at h1 h2
      simp only [Except.ok.injEq]
      refine ⟨fun h => ⟨fun l hl => ?_, fun l hl => ?_, h.symm⟩, fun h => h.2.2.symm⟩
      · by_contra hc; exact h1 l ⟨hl, hc⟩
      · by_contra hc; exact h2 l ⟨hl, hc⟩
    · have := firstFailure_spec h2
      simp only [reduceCtorEq, false_iff]
      exact fun h => this.2 (h.2.1 l2 this.1)
  · have := firstFailure_spec h1
    simp only [reduceCtorEq, false_iff]
    exact fun h => this.2 (h.1 l1 this.1)

/-- A participant aborts in Round 1 exactly when its Round-1 checks do not all pass. -/
theorem run_round1_abort_iff (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G)
    (i : Fin n) (msgs : Fin n → Round1Msg t F G) (shares : Fin n → F) :
    (∃ b, run S H i msgs shares = .error b ∧ b.round = .one) ↔ ¬ Round1Pass S H i msgs := by
  unfold run
  rcases h1 : firstFailure (fun l => l ≠ i ∧ ¬ Round1Ok S H l (msgs l)) with _ | l1
  · rw [firstFailure_eq_none_iff] at h1
    have hpass : Round1Pass S H i msgs := fun l hl => by
      by_contra hc; exact h1 l ⟨hl, hc⟩
    simp only [hpass, not_true_eq_false, iff_false, not_exists, not_and]
    intro b hb
    rcases h2 : firstFailure (fun l => l ≠ i ∧ ¬ Round2Ok S i (msgs l) (shares l)) with _ | l2
    · rw [h2] at hb; cases hb
    · rw [h2] at hb; cases hb; simp
  · have := firstFailure_spec h1
    exact ⟨fun _ hp => this.2 (hp l1 this.1), fun _ => ⟨⟨l1, .one⟩, rfl, rfl⟩⟩

/-- An abort blames a participant `ℓ ≠ i` whose proof (Round 1) or share (Round 2) failed. -/
theorem run_eq_error (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (i : Fin n)
    (msgs : Fin n → Round1Msg t F G) (shares : Fin n → F) (b : Blame n)
    (h : run S H i msgs shares = .error b) :
    b.culprit ≠ i ∧
      ((b.round = .one ∧ ¬ Round1Ok S H b.culprit (msgs b.culprit)) ∨
       (b.round = .two ∧ ¬ Round2Ok S i (msgs b.culprit) (shares b.culprit))) := by
  unfold run at h
  rcases h1 : firstFailure (fun l => l ≠ i ∧ ¬ Round1Ok S H l (msgs l)) with _ | l1
  · rw [h1] at h
    rcases h2 : firstFailure (fun l => l ≠ i ∧ ¬ Round2Ok S i (msgs l) (shares l)) with _ | l2
    · rw [h2] at h; cases h
    · rw [h2] at h
      cases h
      have := firstFailure_spec h2
      exact ⟨this.1, Or.inr ⟨rfl, this.2⟩⟩
  · rw [h1] at h
    cases h
    have := firstFailure_spec h1
    exact ⟨this.1, Or.inl ⟨rfl, this.2⟩⟩

end Frost.DKG
