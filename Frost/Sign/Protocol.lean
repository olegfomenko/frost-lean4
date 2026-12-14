import Frost.Sign.Schnorr
import Frost.DKG.Party

/-!
  # FROST preprocessing and signing (KG20 Figs. 2–3)

  * Fig. 2 — nonce pairs `(dᵢⱼ, eᵢⱼ)` with commitments `(g^{dᵢⱼ}, g^{eᵢⱼ})`, stored for later:
    `NoncePair`; a signer's state is its list of unused pairs.
  * Fig. 3 steps 1–2 — SA forms `B = ⟨(i, Dᵢ, Eᵢ)⟩_{i∈S}` and sends `(m, B)`:
    `CommitmentList`, `signers`.
  * Step 3 — validate `m`, check `Dₗ, Eₗ ∈ G*`: the parameter `MsgValid`, and `WellFormed`.
  * Step 4 — `ρₗ = H₁(ℓ, m, B)`, `R = ∏ Dₗ Eₗ^{ρₗ}`, `c = H₂(R, Y, m)`: `bindingFactor`,
    `entryCommitment`, `groupCommitment`, `challenge`.
  * Steps 5–6 — `zᵢ = dᵢ + eᵢ ρᵢ + λᵢ sᵢ c`, then delete `(dᵢ, eᵢ)`: `signShare`, which returns
    the state without the used pair.
  * Step 7 — SA recomputes, checks `g^{zᵢ} = Rᵢ · Yᵢ^{c λᵢ}`, blames on failure, and outputs
    `σ = (R, ∑ zᵢ)`: `ShareOk`, `aggregate`.

  **Commitment reuse (§5.2).** A signer signs only with a pair from its unused list whose
  commitments are exactly its entry in `B`. So a reused, unknown or forged commitment makes it
  abort (`SignAbort.unknownCommitment`).

  **Well-formedness.** `B` must list distinct participants with non-identity commitments. The
  paper's `B` is a list of distinct signers, and Fig. 3.3 checks `G*`.

  **Hashes.** `H₁ : Fin n → M → CommitmentList → F` and `H₂ : G → G → M → F` are arbitrary
  functions here; KG20 lets them map into `ℤ_q*`, and here they map into all of `F`.

  Checked claims:

  * `selectPair_eq_ok`, `signShare_eq_ok_iff`, `signShare_spec`: exactly when a signer produces
    a share, which pair it uses, and what the share is.
  * `selectPair_isOk`: a signer with a valid request and a matching unused pair does sign.
  * `aggregate_eq_ok_iff`, `aggregate_eq_error`: the aggregator succeeds exactly when every
    check passes, and otherwise blames a signer whose check failed.
  * `sum_map_id_eq`: sums over `B` are sums over its signers.
-/

namespace Frost.Sign

open Frost.DKG Finset

variable {F G M Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}

/-- One entry `(i, Dᵢ, Eᵢ)` of the commitment list `B`. -/
structure Entry (n : ℕ) (G : Type*) where
  /-- The signer. -/
  id : Fin n
  /-- Its hiding commitment `Dᵢ = g^{dᵢ}`. -/
  D : G
  /-- Its binding commitment `Eᵢ = g^{eᵢ}`. -/
  E : G
  deriving DecidableEq

/-- The ordered commitment list `B = ⟨(i, Dᵢ, Eᵢ)⟩_{i∈S}`. -/
abbrev CommitmentList (n : ℕ) (G : Type*) := List (Entry n G)

/-- The binding hash `H₁(ℓ, m, B)`. -/
abbrev BindingHash (n : ℕ) (F G M : Type*) := Fin n → M → CommitmentList n G → F

/-- The signing set `S` of `B`. -/
def signers (B : CommitmentList n G) : Finset (Fin n) :=
  (B.map Entry.id).toFinset

/-- `B` lists distinct signers, all commitments non-identity (Fig. 3 step 3: `Dₗ, Eₗ ∈ G*`). -/
def WellFormed (B : CommitmentList n G) : Prop :=
  (B.map Entry.id).Nodup ∧ ∀ e ∈ B, e.D ≠ 0 ∧ e.E ≠ 0

instance instDecidableWellFormed [DecidableEq G] (B : CommitmentList n G) :
    Decidable (WellFormed B) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The binding factor `ρᵢ = H₁(i, m, B)`. -/
def bindingFactor (H₁ : BindingHash n F G M) (m : M) (B : CommitmentList n G) (i : Fin n) : F :=
  H₁ i m B

/-- A signer's commitment share `Rᵢ = Dᵢ · Eᵢ^{ρᵢ}`. -/
def entryCommitment (H₁ : BindingHash n F G M) (m : M) (B : CommitmentList n G)
    (e : Entry n G) : G :=
  e.D + bindingFactor H₁ m B e.id • e.E

/-- The group commitment `R = ∏_{ℓ∈S} Dₗ · Eₗ^{ρₗ}`. -/
def groupCommitment (H₁ : BindingHash n F G M) (m : M) (B : CommitmentList n G) : G :=
  (B.map (entryCommitment H₁ m B)).sum

/-- The challenge `c = H₂(R, Y, m)`. -/
def challenge (H₂ : ChallengeHash F G M) (H₁ : BindingHash n F G M) (Y : G) (m : M)
    (B : CommitmentList n G) : F :=
  H₂ (groupCommitment H₁ m B) Y m

/-- The Lagrange coefficient `λᵢ` over the signing set `S` of `B`. -/
def lam (S : Setup n F G Ctx) (B : CommitmentList n G) (i : Fin n) : F :=
  lagrangeAtZero (signers B) S.pt i

/-- A preprocessed nonce pair `(dᵢⱼ, eᵢⱼ)` (Fig. 2). -/
structure NoncePair (F : Type*) where
  /-- The hiding nonce `d`. -/
  d : F
  /-- The binding nonce `e`. -/
  e : F
  deriving DecidableEq

/-- The pair's commitments match the entry: `d • g = D` and `e • g = E`. -/
def NoncePair.Matches (g : G) (p : NoncePair F) (e : Entry n G) : Prop :=
  p.d • g = e.D ∧ p.e • g = e.E

instance instDecidableMatches [DecidableEq G] (g : G) (p : NoncePair F) (e : Entry n G) :
    Decidable (p.Matches g e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Why a signer refuses to sign. -/
inductive SignAbort
  | invalidMessage
  | malformedList
  | notSigner
  | unknownCommitment
  deriving DecidableEq, Repr

variable [DecidableEq G] [DecidableEq F]

/-- **A signer's checks (Fig. 3, step 3, and §5.2).** Signer `i` with unused nonce pairs `st`
receives `(m, B)`. It checks that the message is valid, that `B` is well formed, that `B` has an
entry for `i`, and that the entry's commitments are those of an unused pair, which it selects. -/
def selectPair (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n)
    (st : List (NoncePair F)) (m : M) (B : CommitmentList n G) : Except SignAbort (NoncePair F) :=
  if ¬ MsgValid m then .error .invalidMessage
  else if ¬ WellFormed B then .error .malformedList
  else
    match B.find? (fun e => decide (e.id = i)) with
    | none => .error .notSigner
    | some e =>
      match st.find? (fun p => decide (p.Matches g e)) with
      | none => .error .unknownCommitment
      | some p => .ok p

/-- The response `zᵢ = d + e ρᵢ + λᵢ s c` (Fig. 3 step 5) for nonce pair `p` and secret share
`s`. -/
def shareValue (S : Setup n F G Ctx) (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M)
    (Y : G) (i : Fin n) (s : F) (p : NoncePair F) (m : M) (B : CommitmentList n G) : F :=
  p.d + p.e * bindingFactor H₁ m B i + lam S B i * s * challenge H₂ H₁ Y m B

/-- **One signer's step (Fig. 3, steps 3–6).** Run the checks, answer with `zᵢ` for the selected
pair, and return the state with that pair deleted. -/
def signShare (S : Setup n F G Ctx) (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M)
    (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G) (i : Fin n) (s : F)
    (st : List (NoncePair F)) (m : M) (B : CommitmentList n G) :
    Except SignAbort (F × List (NoncePair F)) :=
  match selectPair S.g MsgValid i st m B with
  | .error a => .error a
  | .ok p => .ok (shareValue S H₁ H₂ Y i s p m B, st.erase p)

omit [DecidableEq F] in
/-- **Selection specification.** The signer selects `p` only if the message is valid, `B` is well
formed, and `p` is an unused pair matching `i`'s entry in `B`. -/
theorem selectPair_eq_ok (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n)
    (st : List (NoncePair F)) (m : M) (B : CommitmentList n G) (p : NoncePair F)
    (h : selectPair g MsgValid i st m B = .ok p) :
    MsgValid m ∧ WellFormed B ∧ p ∈ st ∧ ∃ e ∈ B, e.id = i ∧ p.Matches g e := by
  unfold selectPair at h
  split_ifs at h with hm hB
  rcases he : B.find? (fun e => decide (e.id = i)) with _ | e
  · simp [he] at h
  · simp only [he] at h
    rcases hp : st.find? (fun p => decide (p.Matches g e)) with _ | q
    · simp [hp] at h
    · simp only [hp, Except.ok.injEq] at h
      subst h
      exact ⟨hm, hB, List.mem_of_find?_eq_some hp, e, List.mem_of_find?_eq_some he,
        by simpa using List.find?_some he, by simpa using List.find?_some hp⟩

/-- **Signer specification.** Signer `i` produces `(z, st')` exactly when it selects a pair `p`:
then `z = p.d + p.e ρᵢ + λᵢ s c` and `st' = st.erase p`. -/
theorem signShare_eq_ok_iff (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G)
    (i : Fin n) (s : F) (st : List (NoncePair F)) (m : M) (B : CommitmentList n G)
    (z : F) (st' : List (NoncePair F)) :
    signShare S H₁ H₂ MsgValid Y i s st m B = .ok (z, st') ↔
      ∃ p, selectPair S.g MsgValid i st m B = .ok p ∧ z = shareValue S H₁ H₂ Y i s p m B ∧
        st' = st.erase p := by
  unfold signShare
  rcases h : selectPair S.g MsgValid i st m B with a | p
  · simp
  · simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨p, rfl, rfl, rfl⟩
    · rintro ⟨q, hq, rfl, rfl⟩; cases hq; exact ⟨rfl, rfl⟩

/-- Everything a signer's successful answer guarantees: the message is valid, `B` is well formed,
and the answer is `zᵢ` for an unused pair `p ∈ st` matching `i`'s entry `e ∈ B`, which is then
deleted. -/
theorem signShare_spec (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (MsgValid : M → Prop) [DecidablePred MsgValid] (Y : G)
    (i : Fin n) (s : F) (st : List (NoncePair F)) (m : M) (B : CommitmentList n G)
    (z : F) (st' : List (NoncePair F))
    (h : signShare S H₁ H₂ MsgValid Y i s st m B = .ok (z, st')) :
    MsgValid m ∧ WellFormed B ∧ ∃ e ∈ B, e.id = i ∧ ∃ p ∈ st, p.Matches S.g e ∧
      z = shareValue S H₁ H₂ Y i s p m B ∧ st' = st.erase p := by
  obtain ⟨p, hp, rfl, rfl⟩ := (signShare_eq_ok_iff S H₁ H₂ MsgValid Y i s st m B z st').1 h
  obtain ⟨hm, hB, hpst, e, he, hei, hpe⟩ := selectPair_eq_ok S.g MsgValid i st m B p hp
  exact ⟨hm, hB, e, he, hei, p, hpst, hpe, rfl, rfl⟩

omit [DecidableEq F] in
/-- A signer whose message is valid, list well formed, entry present, and pair unused does
select a pair (so it produces a share). -/
theorem selectPair_isOk (g : G) (MsgValid : M → Prop) [DecidablePred MsgValid] (i : Fin n)
    (st : List (NoncePair F)) (m : M) (B : CommitmentList n G)
    (hm : MsgValid m) (hB : WellFormed B) (hi : i ∈ signers B)
    (hst : ∀ e ∈ B, e.id = i → ∃ p ∈ st, p.Matches g e) :
    ∃ p, selectPair g MsgValid i st m B = .ok p := by
  unfold selectPair
  simp only [hm, not_true_eq_false, ↓reduceIte, hB]
  obtain ⟨e₀, he₀B, he₀i⟩ : ∃ e ∈ B, e.id = i := by
    simpa [signers] using hi
  rcases he : B.find? (fun e => decide (e.id = i)) with _ | e
  · exact absurd (List.find?_eq_none.1 he e₀ he₀B) (by simpa using he₀i)
  · obtain ⟨p₀, hp₀, hp₀m⟩ :=
      hst e (List.mem_of_find?_eq_some he) (by simpa using List.find?_some he)
    rcases hp : st.find? (fun p => decide (p.Matches g e)) with _ | p
    · exact absurd (List.find?_eq_none.1 hp p₀ hp₀) (by simpa using hp₀m)
    · simp only [he, hp]
      exact ⟨_, rfl⟩

/-- The aggregator's check of signer `e.id`'s share (Fig. 3 step 7.b):
`z • g = Rᵢ + (c λᵢ) • Yᵢ`, multiplicatively `g^{zᵢ} = Rᵢ · Yᵢ^{c λᵢ}`. -/
def ShareOk (S : Setup n F G Ctx) (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M) (Y : G)
    (Yv : Fin n → G) (m : M) (B : CommitmentList n G) (e : Entry n G) (z : F) : Prop :=
  z • S.g = entryCommitment H₁ m B e + (challenge H₂ H₁ Y m B * lam S B e.id) • Yv e.id

instance instDecidableShareOk (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (e : Entry n G) (z : F) : Decidable (ShareOk S H₁ H₂ Y Yv m B e z) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The aggregator (Fig. 3 step 7).** Check every share against the verification shares `Yv`;
blame the first failing signer, or output `σ = (R, ∑ zᵢ)`. -/
def aggregate (S : Setup n F G Ctx) (H₁ : BindingHash n F G M) (H₂ : ChallengeHash F G M)
    (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G) (z : Fin n → F) :
    Except (Fin n) (Signature F G) :=
  match B.find? (fun e => decide (¬ ShareOk S H₁ H₂ Y Yv m B e (z e.id))) with
  | some e => .error e.id
  | none => .ok ⟨groupCommitment H₁ m B, (B.map fun e => z e.id).sum⟩

omit [DecidableEq F] in
/-- The aggregator outputs `σ` exactly when every share passes its check, and then
`σ = (R, ∑_{e∈B} z e.id)`. -/
theorem aggregate_eq_ok_iff (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (z : Fin n → F) (σ : Signature F G) :
    aggregate S H₁ H₂ Y Yv m B z = .ok σ ↔
      (∀ e ∈ B, ShareOk S H₁ H₂ Y Yv m B e (z e.id)) ∧
        σ = ⟨groupCommitment H₁ m B, (B.map fun e => z e.id).sum⟩ := by
  unfold aggregate
  rcases h : B.find? (fun e => decide (¬ ShareOk S H₁ H₂ Y Yv m B e (z e.id))) with _ | e
  · rw [List.find?_eq_none] at h
    simp only [Except.ok.injEq]
    refine ⟨fun hσ => ⟨fun e he => by simpa using h e he, hσ.symm⟩, fun hσ => hσ.2.symm⟩
  · have hf := List.find?_some h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun hall => absurd (hall e (List.mem_of_find?_eq_some h)) (by simpa using hf)

omit [DecidableEq F] in
/-- When the aggregator blames signer `i`, `i` is in `B` and its share failed the check. -/
theorem aggregate_eq_error (S : Setup n F G Ctx) (H₁ : BindingHash n F G M)
    (H₂ : ChallengeHash F G M) (Y : G) (Yv : Fin n → G) (m : M) (B : CommitmentList n G)
    (z : Fin n → F) (i : Fin n) (h : aggregate S H₁ H₂ Y Yv m B z = .error i) :
    ∃ e ∈ B, e.id = i ∧ ¬ ShareOk S H₁ H₂ Y Yv m B e (z e.id) := by
  unfold aggregate at h
  rcases hf : B.find? (fun e => decide (¬ ShareOk S H₁ H₂ Y Yv m B e (z e.id))) with _ | e
  · rw [hf] at h; cases h
  · rw [hf] at h
    cases h
    exact ⟨e, List.mem_of_find?_eq_some hf, rfl, by simpa using List.find?_some hf⟩

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq F] in
/-- With distinct signers, a sum over the entries of `B` of a function of the signer is the sum
over the signing set. -/
theorem sum_map_id_eq {β : Type*} [AddCommMonoid β] (B : CommitmentList n G)
    (hB : (B.map Entry.id).Nodup) (f : Fin n → β) :
    (B.map fun e => f e.id).sum = ∑ i ∈ signers B, f i := by
  rw [signers, List.sum_toFinset f hB, List.map_map]
  rfl

end Frost.Sign
