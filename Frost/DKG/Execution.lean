import Frost.DKG.Party

/-!
  # KeyGen executions against a static, rushing adversary

  One execution of KG20 Fig. 1 among `n` participants, a set of which is corrupted. The paper's
  trust assumptions (KG20 §4, §5.1; PLAN.md §2) become structural choices of this model rather
  than axioms:

  * **T1 static corruption.** `Adversary.corrupt` is fixed before the run. Corrupted
    participants are arbitrary functions of the adversary's view. The bound `|corrupt| < t` is
    *not* built in. It enters secrecy through the simulator's `t - 1` points
    (`Frost.DKG.Secrecy.CoalitionEmbedding`, which exists when `|corrupt| ≤ t - 1`) and as a
    hypothesis of `Frost.DKG.Secrecy.keyGen_secrecy`. So the model shows that agreement,
    consistency and blame hold for **any** number of corruptions.
  * **T2 consistent broadcast.** Each sender, honest or corrupt, fixes a single Round-1 message
    (`broadcast`), and every participant runs on that same function. The adversary is
    **rushing**: its Round-1 messages may depend on all honest Round-1 messages.
  * **T3 secure point-to-point channels.** The adversary's Round-2 view contains only the
    honest shares addressed to corrupted participants (`advView2`), and it cannot alter
    honest-to-honest shares. Corrupted senders may send arbitrary, different values to each
    recipient, after seeing every broadcast and their own incoming shares (rushing).
    As in Fig. 1, an honest participant releases shares only if its Round-1 checks passed.
    Honest-to-honest shares are modelled as always delivered. This is harmless: honest
    participants pass or fail Round 1 together (`round1_abort_agreement`), and a participant
    that fails Round 1 aborts before looking at any share.
  * **T4 participant identification.** Messages are indexed by their true sender.
  * **T5 reliable delivery.** Every message arrives; the rounds are synchronous.
  * **T6 abort on misbehaviour.** Each participant's result is `Except Blame KeyShare`; nothing
    here forces termination with output. Round-1 aborts are consistent among honest
    participants. Round-2 aborts need not be: a corrupted dealer can send one honest
    participant a bad share and the others good ones. KG20 then aborts the protocol and
    investigates out of band; `Execution.Succeeded` is that protocol-level outcome. Blames made
    by corrupted participants are not modelled, and a Round-2 blame is not publicly
    verifiable, since it rests on a private share.
  * **Deterministic adversary.** `Adversary` is a deterministic strategy. A randomized
    adversary is a mixture of deterministic ones (an informal argument, not formalized). The
    probabilistic layer lets the strategy depend on the random oracle (`Frost.DKG.Secrecy`).
  * **T7** (random oracle, discrete log) enters only in the probabilistic modules; here the
    hash `H` is an arbitrary function, so every theorem holds for all hash functions. The
    participant index `i : Fin n` is what is hashed; KG20 hashes the identifier `i`, which is
    also its evaluation point. Here the two are linked by the injective `Setup.pt`.
  * **T8** public parameters: `Setup`.
-/

namespace Frost.DKG

variable {F G Ctx : Type*} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ}

/-- The honest participants' random choices: KeyGen coefficients and proof nonces. Entries for
corrupted participants are ignored. -/
structure HonestCoins (n t : ℕ) (F : Type*) where
  /-- The coefficients `aᵢ₀, …, aᵢ₍ₜ₋₁₎` of each participant. -/
  coeffs : Fin n → Fin t → F
  /-- The proof-of-knowledge nonce `k` of each participant. -/
  nonce : Fin n → F

/-- A static, rushing adversary controlling the participants in `corrupt`. -/
structure Adversary (n t : ℕ) (F G : Type*) where
  /-- The corrupted participants, fixed before the execution (T1). -/
  corrupt : Finset (Fin n)
  /-- The corrupted participants' Round-1 broadcasts, as a function of the honest participants'
  broadcasts (`none` at corrupted indices). -/
  round1 : (Fin n → Option (Round1Msg t F G)) → Fin n → Round1Msg t F G
  /-- The share `round2 msgs view ℓ i` that corrupted `ℓ` sends to `i`, as a function of every
  broadcast and of the shares the corrupted participants received (`view ℓ j`, defined only when
  `j` is corrupted, `ℓ` is honest, and `ℓ` passed its Round-1 checks). -/
  round2 : (Fin n → Round1Msg t F G) → (Fin n → Fin n → Option F) → Fin n → Fin n → F

variable [NeZero t] [DecidableEq G]

section Views

variable (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (A : Adversary n t F G)

/-- The adversary's Round-1 view when the honest participants broadcast `msg`: the honest
broadcasts, `none` at corrupted indices. -/
def view1Of (msg : Fin n → Round1Msg t F G) : Fin n → Option (Round1Msg t F G) :=
  fun l => if l ∈ A.corrupt then none else some (msg l)

/-- The broadcast channel's content when the honest participants broadcast `msg` and the
corrupted ones answer with `A.round1` (rushing). -/
def broadcastOf (msg : Fin n → Round1Msg t F G) : Fin n → Round1Msg t F G :=
  fun l => if l ∈ A.corrupt then A.round1 (view1Of A msg) l else msg l

/-- The adversary's Round-2 view when honest `ℓ` would send share `sh ℓ j` to `j`: only shares
from honest senders whose Round-1 checks passed, to corrupted recipients. -/
def view2Of (msg : Fin n → Round1Msg t F G) (sh : Fin n → Fin n → F) :
    Fin n → Fin n → Option F :=
  fun l j => if j ∈ A.corrupt ∧ l ∉ A.corrupt ∧ Round1Pass S H l (broadcastOf A msg) then
    some (sh l j) else none

omit [Field F] [AddCommGroup G] [Module F G] [NeZero t] [DecidableEq G] in
/-- The broadcasts can be read off the adversary's Round-1 view: honest entries are visible,
and corrupted entries are the adversary's own answers. -/
theorem broadcastOf_eq_ofView1 (msg : Fin n → Round1Msg t F G) (l : Fin n) :
    broadcastOf A msg l =
      match view1Of A msg l with
      | some m => m
      | none => A.round1 (view1Of A msg) l := by
  unfold broadcastOf view1Of
  split_ifs <;> rfl

end Views

namespace Execution

variable (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G) (coins : HonestCoins n t F)
  (A : Adversary n t F G)

/-- The Round-1 broadcast an honest participant `ℓ` would make. -/
def honestMsg (l : Fin n) : Round1Msg t F G :=
  round1 S H l (coins.coeffs l) (coins.nonce l)

/-- The share honest participant `ℓ` sends to `j`. -/
def honestShare (l j : Fin n) : F :=
  round2Share S (coins.coeffs l) j

/-- What the adversary sees of Round 1 before choosing its own broadcasts (rushing). -/
def advView1 : Fin n → Option (Round1Msg t F G) :=
  view1Of A (honestMsg S H coins)

/-- The broadcast channel's content: one message per sender, delivered to everyone (T2). -/
def broadcast : Fin n → Round1Msg t F G :=
  broadcastOf A (honestMsg S H coins)

/-- What the adversary sees of Round 2: the shares that honest senders address to corrupted
recipients (T3), released only by honest senders whose Round-1 checks passed (Fig. 1: an
abort in Round 1 step 5 happens before any share is sent). -/
def advView2 : Fin n → Fin n → Option F :=
  view2Of S H A (honestMsg S H coins) (honestShare S coins)

/-- The share that participant `i` receives from `ℓ` over the private channel (T3, T4). -/
def delivered (l i : Fin n) : F :=
  if l ∈ A.corrupt then A.round2 (broadcast S H coins A) (advView2 S H coins A) l i
  else honestShare S coins l i

/-- Participant `i`'s result in this execution. -/
def output (i : Fin n) : Except (Blame n) (KeyShare n F G) :=
  run S H i (broadcast S H coins A) (fun l => delivered S H coins A l i)

omit [DecidableEq G] in
/-- An honest sender's entry on the broadcast channel is its own Round-1 message `honestMsg`: the
adversary replaces only corrupted entries. -/
theorem broadcast_of_not_mem {l : Fin n} (hl : l ∉ A.corrupt) :
    broadcast S H coins A l = honestMsg S H coins l := by
  simp [broadcast, broadcastOf, hl]

/-- The share an honest sender `ℓ` delivers to any recipient `i` is its honest share
`honestShare`: the adversary chooses only the shares sent by corrupted participants. -/
theorem delivered_of_not_mem {l : Fin n} (hl : l ∉ A.corrupt) (i : Fin n) :
    delivered S H coins A l i = honestShare S coins l i := by
  simp [delivered, hl]

omit [DecidableEq G] in
/-- An honest sender's broadcast passes everyone's Round-1 check (proof completeness). -/
theorem round1Ok_of_not_mem {l : Fin n} (hl : l ∉ A.corrupt) :
    Round1Ok S H l (broadcast S H coins A l) := by
  rw [broadcast_of_not_mem S H coins A hl]
  exact pokVerify_pokProve S.g H l S.ctx (coins.coeffs l 0) (coins.nonce l)

/-- An honest sender's share passes the recipient's Round-2 check (Feldman completeness). -/
theorem round2Ok_of_not_mem {l : Fin n} (hl : l ∉ A.corrupt) (i : Fin n) :
    Round2Ok S i (broadcast S H coins A l) (delivered S H coins A l i) := by
  rw [broadcast_of_not_mem S H coins A hl, delivered_of_not_mem S H coins A hl]
  exact shareValid_honest S.g (coins.coeffs l) (S.pt i)

/-- If honest participant `i` finishes, every share it received, including its own, passes the
Feldman check against its sender's broadcast commitment. -/
theorem round2Ok_of_output {i : Fin n} (hi : i ∉ A.corrupt) {o : KeyShare n F G}
    (h : output S H coins A i = .ok o) (l : Fin n) :
    Round2Ok S i (broadcast S H coins A l) (delivered S H coins A l i) := by
  by_cases hl : l = i
  · subst hl; exact round2Ok_of_not_mem S H coins A hi l
  · exact ((run_eq_ok_iff _ _ _ _ _ _).1 h).2.1 l hl

/-- A finished participant's output is `finalize` of the broadcasts and its received shares. -/
theorem eq_finalize_of_output {i : Fin n} {o : KeyShare n F G}
    (h : output S H coins A i = .ok o) :
    o = finalize S (broadcast S H coins A) (fun l => delivered S H coins A l i) :=
  ((run_eq_ok_iff _ _ _ _ _ _).1 h).2.2

end Execution

end Frost.DKG
