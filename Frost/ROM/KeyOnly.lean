import Frost.DKG.Party
import VCVio.Schemes.Schnorr.Signature

/-!
  # Key-only unforgeability of FROST keys, end to end (PLAN-ROM.md)

  A machine-checked unforgeability chain down to the discrete-logarithm assumption, for a
  restricted adversary.

  **Setting.** All `n` participants run KeyGen Round 1 honestly; the adversary corrupts nobody,
  sees every broadcast, makes no signing queries, and must output a FROST/Schnorr signature
  `(m, (R, z))` valid under the group key `Y`. All hashing is one lazily sampled random oracle on
  `HMsg × G`, where `HMsg = (Fin n × Ctx × G) ⊕ (G × Msg)`. A KeyGen proof hash
  `H(i, Φ, φ, R)` is the point `(inl (i, Φ, φ), R)`, and the signature challenge `H₂(R, Y, m)` is
  the point `(inr (Y, m), R)`.

  **Reduction.** Given a Schnorr public key `ω`, the reduction:
  * plays participant `h` with constant term `ω`, obtaining `h`'s KeyGen proof from one
    signing-oracle query on message `inl (h, Φ, ω)`;
  * plays every other participant honestly, with known constant terms `aₗ₀`;
  * converts the adversary's forgery under `Y = ω + K • g` (with `K = ∑_{ℓ ≠ h} aₗ₀`) into
    `(inr (Y, m), (R, z - c K))`. That is a Schnorr forgery under `ω` on a message never
    signed.

  VCVio's `Schnorr.signature_euf_cma` turns this into a discrete-logarithm solver.

  **Scope.** This is not KG20 Theorem 1:
  * it has no corruptions, so no rogue keys and no extraction;
  * it has no signing queries.
  It is a special case of the full theorem (PLAN-ROM.md R4–R6), in which the KeyGen proofs of
  knowledge play no role.

  Checked claims:

  * `forgery_transfer`, `verify_transfer_iff`: a FROST forgery under `Y = ω + K • g` is a
    Schnorr forgery under `ω`, and conversely.
  * `randomOracle_bind_bind_self`: a repeated lazy random-oracle query hits the cache.
  * `unforgeableExperiment_reduction`: the reduction's EUF-CMA experiment, unfolded. Schnorr
    key generation and the one signing query reproduce `h`'s honest Round-1 coins exactly, and
    the forged message is fresh.
  * `keyOnly_eq_schnorr`: the adversary's key-only advantage **equals** the EUF-CMA advantage
    of the named `reduction` against Schnorr signatures over the same random oracle.
  * `reduction_queryBound`: the reduction makes one signing query and at most `n + q_A + 1`
    hash queries when the adversary makes at most `q_A` random-oracle queries.
  * `keyOnly_dlog`: the end-to-end bound to discrete log for the named solver `dlogSolver`,
    via VCVio's `Schnorr.signature_euf_cma` (generalized forking, simulation of signing).

  The experiment runs the honest participants in one fixed order (`h` first, then the others by
  index), each sampling its constant term before its other coefficients. Other orders give the
  same distribution of broadcasts, but that is not proved here: the theorems are about this
  experiment.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.KeyOnly

open Frost Frost.DKG

/-- Run `f 0, …, f (k-1)` in order and collect the results. -/
def seqFin {m : Type → Type} [Monad m] {β : Type} : {k : ℕ} → (Fin k → m β) → m (Fin k → β)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let b ← f 0
    let bs ← seqFin fun i => f i.succ
    pure (Fin.cons b bs)

/-- Simulating a sequence of computations is the sequence of the simulations. -/
theorem simulateQ_seqFin {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {β : Type} :
    ∀ {k : ℕ} (f : Fin k → OracleComp spec β),
      simulateQ impl (seqFin f) = seqFin fun i => simulateQ impl (f i)
  | 0, _ => by simp [seqFin]
  | k + 1, f => by
    simp only [seqFin, simulateQ_bind, simulateQ_pure]
    congr 1; funext b
    rw [simulateQ_seqFin impl (fun i => f i.succ)]

/-- A sequence of `k` computations, each with at most `m` `p`-queries, makes at most `k * m`. -/
theorem isQueryBoundP_seqFin {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    {β : Type} {m : ℕ} : ∀ {k : ℕ} (f : Fin k → OracleComp spec β),
      (∀ i, (f i).IsQueryBoundP p m) → (seqFin f).IsQueryBoundP p (k * m)
  | 0, _, _ => by simp [seqFin]
  | k + 1, f, hf => by
    simp only [seqFin]
    refine (isQueryBoundP_bind (hf 0) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_seqFin (fun i => f i.succ) fun i => hf i.succ)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
    rw [Nat.succ_mul]; omega

/-- No computation makes a query satisfying the false predicate. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α) :
    oa.IsQueryBoundP (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih => simp

/-- The message space of the single random oracle: KeyGen proof hashes and signature
challenges. -/
abbrev HMsg (n : ℕ) (G Ctx Msg : Type) := (Fin n × Ctx × G) ⊕ (G × Msg)

/-- The oracles: uniform sampling and the random oracle on `HMsg × G`. -/
abbrev Spec (n : ℕ) (F G Ctx Msg : Type) := unifSpec + (HMsg n G Ctx Msg × G →ₒ F)

variable {F G Ctx Msg : Type} [Field F] [AddCommGroup G] [Module F G] {n t : ℕ} [NeZero t]

/-- **A FROST forgery transfers to the Schnorr key `ω`.** If `Y = ω + K • g` and
`z • g = R + c • Y`, then `(z - c K) • g = R + c • ω`. -/
theorem forgery_transfer {g ω Y R : G} {K c z : F} (hY : Y = ω + K • g)
    (h : z • g = R + c • Y) : (z - c * K) • g = R + c • ω := by
  rw [sub_smul, h, hY, smul_add, mul_smul]
  abel

/-- The verification equation under `Y = X + K • g` is the verification equation of the
converted signature `(R, z - c K)` under `X` (the converse of `forgery_transfer` included). -/
theorem verify_transfer_iff (g R X : G) (z c K : F) :
    (z • g = R + c • (X + K • g)) ↔ ((z - c * K) • g = R + c • X) := by
  rw [sub_smul, mul_smul, sub_eq_iff_eq_add, smul_add, add_assoc]

/-- **Repeated random-oracle queries agree.** Under the lazy random oracle, querying the same
point twice gives the same answer both times. -/
theorem randomOracle_bind_bind_self {ι : Type} [DecidableEq ι] {spec₀ : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec₀.Range t)] {β : Type} (q : spec₀.Domain)
    (f : spec₀.Range q → spec₀.Range q → StateT spec₀.QueryCache ProbComp β) :
    (spec₀.randomOracle q >>= fun c => spec₀.randomOracle q >>= fun c' => f c c') =
      spec₀.randomOracle q >>= fun c => f c c := by
  apply StateT.ext
  intro s
  simp only [StateT.run_bind, randomOracle.run_eq]
  cases hs : s q with
  | some u => simp [hs]
  | none => simp [QueryCache.cacheQuery_self]

/-- A participant's Round-1 coins and proof challenge: coefficients (constant term `a₀`
overriding `a 0`), proof nonce `k`, and challenge `c`. -/
structure Coins (t : ℕ) (F : Type) where
  /-- The sampled coefficient vector (its entry `0` is overridden by `a₀`). -/
  a : Fin t → F
  /-- The constant coefficient. -/
  a₀ : F
  /-- The proof nonce. -/
  k : F
  /-- The proof challenge `H(l, Φ, a₀ • g, k • g)`. -/
  c : F

/-- The Round-1 broadcast determined by a participant's coins (KG20 Fig. 1, steps 1–3):
commitments `φⱼ = aⱼ • g` with `a₀` in slot `0`, and proof `(k • g, k + c * a₀)`. It is the
Feldman commitment to `Function.update a 0 a₀` (`msgOf_eq_commit`). -/
def msgOf (S : Setup n F G Ctx) (co : Coins t F) : Round1Msg t F G :=
  ⟨fun j => if j = 0 then co.a₀ • S.g else co.a j • S.g, ⟨co.k • S.g, co.k + co.c * co.a₀⟩⟩

/-- `msgOf` is the Feldman commitment to the coefficients with constant term `a₀`, together with
the Schnorr proof `(k • g, k + a₀ * c)` of KG20 Fig. 1. -/
theorem msgOf_eq_commit (S : Setup n F G Ctx) (co : Coins t F) :
    msgOf S co =
      ⟨commit S.g (Function.update co.a 0 co.a₀), ⟨co.k • S.g, co.k + co.a₀ * co.c⟩⟩ := by
  simp only [msgOf, mul_comm co.c co.a₀]
  congr 1
  funext j
  by_cases hj : j = 0
  · subst hj; simp [commit]
  · simp [commit, hj]

/-- The broadcasts: `h` broadcasts `mh`, every other participant the message of its coins. -/
def broadcasts (S : Setup n F G Ctx) (h : Fin n) (mh : Round1Msg t F G) (ps : Fin n → Coins t F) :
    Fin n → Round1Msg t F G :=
  fun l => if l = h then mh else msgOf S (ps l)

/-- The group key of the broadcasts is `x • g + K • g`, with `x` the constant term of `h` and
`K = ∑_{ℓ ≠ h} aₗ₀`. -/
theorem groupKey_broadcasts (S : Setup n F G Ctx) (h : Fin n) (co : Coins t F)
    (ps : Fin n → Coins t F) :
    groupKey (broadcasts S h (msgOf S co) ps) =
      co.a₀ • S.g + (∑ l, if l = h then 0 else (ps l).a₀) • S.g := by
  have hsplit : ∀ l, (broadcasts S h (msgOf S co) ps l).commitment 0 =
      (if l = h then co.a₀ • S.g else 0) + (if l = h then 0 else (ps l).a₀) • S.g := by
    intro l
    by_cases hl : l = h <;> simp [broadcasts, msgOf, hl]
  simp only [groupKey, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_smul]

section Games

variable [SampleableType F]

/-- An honest participant `l` with constant coefficient `a₀`: sample the other coefficients and
the nonce `k`, and query the proof challenge `H(l, Φ, a₀ • g, k • g)`. -/
def party (S : Setup n F G Ctx) (l : Fin n) (a₀ : F) :
    OracleComp (Spec n F G Ctx Msg) (Coins t F) := do
  let a ← liftComp ($ᵗ (Fin t → F)) (Spec n F G Ctx Msg)
  let k ← liftComp ($ᵗ F) (Spec n F G Ctx Msg)
  let c ← HasQuery.query (spec := HMsg n G Ctx Msg × G →ₒ F) (Sum.inl (l, S.ctx, a₀ • S.g), k • S.g)
  pure ⟨a, a₀, k, c⟩

/-- The participants other than `h`, run honestly in index order (with uniform constant terms);
`h`'s slot is a placeholder. This subprogram is shared by the experiment and the reduction. -/
def others (S : Setup n F G Ctx) (h : Fin n) :
    OracleComp (Spec n F G Ctx Msg) (Fin n → Coins t F) :=
  seqFin fun l => if l = h then pure ⟨0, 0, 0, 0⟩ else do
    let a₀ ← liftComp ($ᵗ F) (Spec n F G Ctx Msg)
    party S l a₀

/-- A key-only adversary: from all Round-1 broadcasts, with oracle access, output a message and a
signature `(R, z)`. -/
abbrev KeyOnlyAdversary (n t : ℕ) (F G Ctx Msg : Type) [Field F] [AddCommGroup G]
    [Module F G] :=
  (Fin n → Round1Msg t F G) → OracleComp (Spec n F G Ctx Msg) (Msg × G × F)

/-- **The key-only unforgeability experiment.** All participants run KeyGen Round 1 honestly
(`h` first, with its constant term `x` sampled first); the adversary sees every broadcast and
outputs `(m, (R, z))`; it wins if `z • g = R + H₂(R, Y, m) • Y` for the group key `Y`. -/
def keyOnlyExp [DecidableEq G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) :
    OracleComp (Spec n F G Ctx Msg) Bool := do
  let x ← liftComp ($ᵗ F) (Spec n F G Ctx Msg)
  let ch ← party (Msg := Msg) S h x
  let ps ← others (Msg := Msg) S h
  let msgs := broadcasts S h (msgOf S ch) ps
  let out ← A msgs
  let c ← HasQuery.query (spec := HMsg n G Ctx Msg × G →ₒ F)
    (Sum.inr (groupKey msgs, out.1), out.2.1)
  pure (decide (out.2.2 • S.g = out.2.1 + c • groupKey msgs))

/-- The adversary's key-only advantage under the lazy random oracle. -/
noncomputable def keyOnlyAdvantage [DecidableEq G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) : ℝ≥0∞ :=
  (FiatShamir.runtime (Commit := G) (Chal := F) (HMsg n G Ctx Msg)).evalDist
    (keyOnlyExp S h A) {true}

/-- The Schnorr signature scheme over the shared random oracle. -/
abbrev schnorr [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx) :=
  Schnorr.signature F G S.g (HMsg n G Ctx Msg)

/-- Everything the reduction does after obtaining `h`'s message `mh`: run the other participants,
the adversary, and the challenge query, then convert the forgery. -/
def reductionRest (S : Setup n F G Ctx) (h : Fin n) (A : KeyOnlyAdversary n t F G Ctx Msg)
    (mh : Round1Msg t F G) : OracleComp (Spec n F G Ctx Msg) (HMsg n G Ctx Msg × (G × F)) := do
  let ps ← others (Msg := Msg) S h
  let msgs := broadcasts S h mh ps
  let out ← A msgs
  let c ← HasQuery.query (spec := HMsg n G Ctx Msg × G →ₒ F)
    (Sum.inr (groupKey msgs, out.1), out.2.1)
  pure (Sum.inr (groupKey msgs, out.1),
    (out.2.1, out.2.2 - c * ∑ l, if l = h then 0 else (ps l).a₀))

/-- Embed the experiment's oracles into the left summand of the signing game's oracles. -/
def embed : QueryImpl (Spec n F G Ctx Msg)
    (OracleComp (Spec n F G Ctx Msg + (HMsg n G Ctx Msg →ₒ G × F))) :=
  fun q => liftM ((Spec n F G Ctx Msg + (HMsg n G Ctx Msg →ₒ G × F)).query (Sum.inl q))

/-- **The reduction** to Schnorr EUF-CMA. Play participant `h` with constant term `ω` (the
Schnorr key): sample its other coefficients and obtain its KeyGen proof from **one**
signing-oracle query on `inl (h, Φ, ω)`. Then run `reductionRest`, which converts the
adversary's forgery under `Y = ω + K • g` into a forgery under `ω` on `inr (Y, m)`. -/
def reduction [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) :
    SignatureAlg.UnforgeableAdversary (schnorr (Msg := Msg) S) where
  main ω := do
    let a ← simulateQ embed (liftComp ($ᵗ (Fin t → F)) (Spec n F G Ctx Msg))
    let σ ← liftM ((Spec n F G Ctx Msg + (HMsg n G Ctx Msg →ₒ G × F)).query
      (Sum.inr (Sum.inl (h, S.ctx, ω))))
    simulateQ embed (reductionRest S h A
      ⟨fun j => if j = 0 then ω else a j • S.g, ⟨σ.1, σ.2⟩⟩)

/-! ## The reduction's experiment is the key-only experiment -/

/-- In the signing game, the embedded oracles are passed through untouched and log nothing. -/
theorem simulateQ_signing_embed [DecidableEq G] [SampleableType G] {α : Type} (S : Setup n F G Ctx)
    (pk : G) (sk : F)
    (oa : OracleComp (Spec n F G Ctx Msg) α) :
    simulateQ ((Spec n F G Ctx Msg).passthrough +
        (schnorr (Msg := Msg) S).signingOracle pk sk) (simulateQ embed oa) =
      (liftM oa : WriterT (QueryLog (HMsg n G Ctx Msg →ₒ G × F))
        (OracleComp (Spec n F G Ctx Msg)) α) := by
  rw [QueryImpl.passthrough_add, ← QueryImpl.simulateQ_compose]
  have : ((QueryImpl.id' (Spec n F G Ctx Msg)).liftTarget
        (WriterT (QueryLog (HMsg n G Ctx Msg →ₒ G × F)) (OracleComp (Spec n F G Ctx Msg))) +
        (schnorr (Msg := Msg) S).signingOracle pk sk) ∘ₛ
      (embed (F := F) (G := G) (Ctx := Ctx) (Msg := Msg) (n := n)) =
      (QueryImpl.id' (Spec n F G Ctx Msg)).liftTarget
        (WriterT (QueryLog (HMsg n G Ctx Msg →ₒ G × F)) (OracleComp (Spec n F G Ctx Msg))) := by
    funext q
    simp [QueryImpl.compose, embed]
  rw [this]
  apply WriterT.ext
  rw [writerT_run_simulateQ_liftTarget, simulateQ_id', WriterT.run_monadLift']

/-- The reduction run against the signing oracle: its single signing query is answered by a
real Schnorr signature on `inl (h, Φ, pk)`, which is the whole log. -/
theorem runWithSigningOracle_reduction [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx)
    (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) (pk : G) (sk : F) :
    (schnorr (Msg := Msg) S).runWithSigningOracle pk sk ((reduction S h A).main pk) =
      (do
        let a ← liftComp ($ᵗ (Fin t → F)) (Spec n F G Ctx Msg)
        let σ ← (schnorr (Msg := Msg) S).sign pk sk (Sum.inl (h, S.ctx, pk))
        let r ← reductionRest S h A ⟨fun j => if j = 0 then pk else a j • S.g, ⟨σ.1, σ.2⟩⟩
        pure (r, ([⟨Sum.inl (h, S.ctx, pk), σ⟩] : QueryLog (HMsg n G Ctx Msg →ₒ G × F)))) := by
  simp only [SignatureAlg.runWithSigningOracle_def, reduction, simulateQ_bind,
    simulateQ_signing_embed]
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_query_right, SignatureAlg.signingOracle,
    QueryImpl.withLogging_apply]
  simp only [WriterT.run_bind', WriterT.run_monadLift', bind_assoc,
    map_bind, pure_bind, bind_map_left, WriterT.run_tell, Functor.map_map]
  simp [Prod.map, map_eq_bind_pure_comp]

/-- The key-only experiment with the verifier's challenge query repeated and the forgery
converted: the shape of the reduction's EUF-CMA experiment. -/
def keyOnlyExp2 [DecidableEq G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) :
    OracleComp (Spec n F G Ctx Msg) Bool := do
  let x ← liftComp ($ᵗ F) (Spec n F G Ctx Msg)
  let ch ← party (Msg := Msg) S h x
  let ps ← others (Msg := Msg) S h
  let msgs := broadcasts S h (msgOf S ch) ps
  let out ← A msgs
  let c ← HasQuery.query (spec := HMsg n G Ctx Msg × G →ₒ F)
    (Sum.inr (groupKey msgs, out.1), out.2.1)
  let c' ← HasQuery.query (spec := HMsg n G Ctx Msg × G →ₒ F)
    (Sum.inr (groupKey msgs, out.1), out.2.1)
  pure (decide ((out.2.2 - c * ∑ l, if l = h then 0 else (ps l).a₀) • S.g =
    out.2.1 + c' • (x • S.g)))

/-- The reduction's EUF-CMA experiment, unfolded: Schnorr key generation and the signing query
reproduce participant `h`'s honest Round-1 coins, and the forged message `inr (Y, m)` is fresh
because the only signed message is `inl (h, Φ, pk)`. -/
theorem unforgeableExperiment_reduction [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx)
    (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) :
    SignatureAlg.unforgeableExperiment (reduction S h A) = keyOnlyExp2 S h A := by
  simp only [SignatureAlg.unforgeableExperiment, runWithSigningOracle_reduction]
  simp [schnorr, Schnorr.signature, FiatShamir, Schnorr.sigma, DiffieHellman.dlogGenerable,
    keyOnlyExp2, party, reductionRest, msgOf]

/-- Under the lazy random oracle, the key-only experiment and `keyOnlyExp2` are the same
stateful computation: the repeated challenge query hits the cache, and the converted forgery
verifies under `x • g` exactly when the original verifies under the group key. The oracle's
cache may use any decidable equality on its domain (the runtime uses the classical one). -/
theorem simulateQ_keyOnlyExp [DecidableEq G] (dec : DecidableEq (HMsg n G Ctx Msg × G))
    (S : Setup n F G Ctx)
    (h : Fin n) (A : KeyOnlyAdversary n t F G Ctx Msg) :
    simulateQ (@OracleSpec.romImpl _ (HMsg n G Ctx Msg × G →ₒ F) dec _) (keyOnlyExp S h A) =
      simulateQ (@OracleSpec.romImpl _ (HMsg n G Ctx Msg × G →ₒ F) dec _)
        (keyOnlyExp2 S h A) := by
  simp only [keyOnlyExp, keyOnlyExp2, party, simulateQ_bind, simulateQ_pure, bind_assoc,
    pure_bind, roSim.simulateQ_HasQuery_query, randomOracle_bind_bind_self,
    groupKey_broadcasts, verify_transfer_iff]

/-- **Key-only FROST unforgeability is Schnorr unforgeability.** The adversary's key-only
advantage *equals* the EUF-CMA advantage of the named `reduction`, which makes one signing
query, against Schnorr signatures over the same random oracle. -/
theorem keyOnly_eq_schnorr [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) :
    keyOnlyAdvantage S h A =
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := F)
        (HMsg n G Ctx Msg)) (reduction S h A) := by
  unfold keyOnlyAdvantage SignatureAlg.unforgeableAdvantage
  rw [unforgeableExperiment_reduction, FiatShamir.runtime_eq_runtimeWithCache_empty,
    FiatShamir.runtimeWithCache_evalDist, FiatShamir.runtimeWithCache_evalDist,
    simulateQ_keyOnlyExp]

/-! ## Query budget and the discrete-logarithm bound -/

/-- The random-oracle queries among the experiment's oracle queries. -/
abbrev roQ (n : ℕ) (F G Ctx Msg : Type) : (Spec n F G Ctx Msg).Domain → Prop := fun q => q.isRight

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
/-- A lifted sampling computation makes no random-oracle query. -/
theorem liftComp_bound {α : Type} (oa : ProbComp α) :
    (liftComp oa (Spec n F G Ctx Msg)).IsQueryBoundP (roQ n F G Ctx Msg) 0 := by
  rw [liftComp_eq_liftM]; exact isQueryBoundP_liftM_isRight oa

omit [NeZero t] in
/-- An honest participant makes one random-oracle query (its proof challenge). -/
theorem party_bound (S : Setup n F G Ctx) (l : Fin n) (a₀ : F) :
    (party (t := t) (Msg := Msg) S l a₀).IsQueryBoundP (roQ n F G Ctx Msg) 1 := by
  unfold party
  refine (isQueryBoundP_bind (liftComp_bound _) fun _ _ =>
    isQueryBoundP_bind (liftComp_bound _) fun _ _ =>
      isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
  change (liftM ((HMsg n G Ctx Msg × G →ₒ F).query _) :
    OracleComp (Spec n F G Ctx Msg) F).IsQueryBoundP _ 1
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query]
  simp

omit [NeZero t] in
/-- The participants other than `h` make at most `n` random-oracle queries. -/
theorem others_bound (S : Setup n F G Ctx) (h : Fin n) :
    (others (t := t) (Msg := Msg) S h).IsQueryBoundP (roQ n F G Ctx Msg) n := by
  have := isQueryBoundP_seqFin (p := roQ n F G Ctx Msg) (m := 1)
    (fun l => if l = h then pure ⟨0, 0, 0, 0⟩ else do
      let a₀ ← liftComp ($ᵗ F) (Spec n F G Ctx Msg)
      party (t := t) S l a₀) (fun l => by
        split
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_bind (liftComp_bound _) fun _ _ =>
            party_bound S l _).mono (by omega))
  rw [Nat.mul_one] at this
  unfold others
  exact this

/-- `reductionRest` makes at most `n + q_A + 1` random-oracle queries when the adversary makes
at most `q_A`. -/
theorem reductionRest_bound (S : Setup n F G Ctx) (h : Fin n) (A : KeyOnlyAdversary n t F G Ctx Msg)
    {qA : ℕ} (hA : ∀ msgs, (A msgs).IsQueryBoundP (roQ n F G Ctx Msg) qA) (mh : Round1Msg t F G) :
    (reductionRest S h A mh).IsQueryBoundP (roQ n F G Ctx Msg) (n + qA + 1) := by
  unfold reductionRest
  refine (isQueryBoundP_bind (others_bound S h) fun _ _ =>
    isQueryBoundP_bind (hA _) fun _ _ =>
      isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)
  change (liftM ((HMsg n G Ctx Msg × G →ₒ F).query _) :
    OracleComp (Spec n F G Ctx Msg) F).IsQueryBoundP _ 1
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query]
  simp

omit [Field F] [AddCommGroup G] [Module F G] [SampleableType F] in
/-- Embedding into the signing game's oracles preserves query bounds along `inl`. -/
theorem isQueryBoundP_simulateQ_embed {α : Type} {p : (Spec n F G Ctx Msg).Domain → Prop}
    [DecidablePred p]
    {q : (Spec n F G Ctx Msg + (HMsg n G Ctx Msg →ₒ G × F)).Domain → Prop} [DecidablePred q]
    (hq : ∀ t, q (Sum.inl t) ↔ p t) {k : ℕ} (oa : OracleComp (Spec n F G Ctx Msg) α)
    (hoa : oa.IsQueryBoundP p k) : (simulateQ embed oa).IsQueryBoundP q k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure x => simp
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    rw [simulateQ_bind, simulateQ_spec_query]
    simp only [embed]
    rw [isQueryBoundP_query_bind_iff]
    by_cases hp : p t
    · have hqt := (hq t).mpr hp
      simp only [hp, hqt, ite_true] at hoa ⊢
      exact ⟨hoa.1, fun u => ih u (hoa.2 u)⟩
    · have hqt : ¬ q (Sum.inl t) := fun h' => hp ((hq t).mp h')
      simp only [hp, hqt, ite_false] at hoa ⊢
      exact ⟨Or.inl not_false, fun u => ih u (hoa.2 u)⟩

/-- **The reduction's query budget**: one signing query and at most `n + q_A + 1` hash queries,
when the adversary makes at most `q_A` random-oracle queries. -/
theorem reduction_queryBound [DecidableEq G] [SampleableType G] (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg)
    {qA : ℕ} (hA : ∀ msgs, (A msgs).IsQueryBoundP (roQ n F G Ctx Msg) qA) (pk : G) :
    FiatShamir.signHashQueryBound (M := HMsg n G Ctx Msg) (Commit := G) (Chal := F)
      (S' := G × F) (oa := (reduction S h A).main pk) 1 (n + qA + 1) := by
  constructor
  · refine (isQueryBoundP_bind (n := 0)
      (isQueryBoundP_simulateQ_embed (p := fun _ => False) (fun t => by cases t <;> simp) _
        (isQueryBoundP_false _)) fun _ _ =>
      isQueryBoundP_bind (n := 1) (m := 0) (by simp) fun _ _ =>
        isQueryBoundP_simulateQ_embed (p := fun _ => False) (fun t => by cases t <;> simp) _
          (isQueryBoundP_false _)).mono (by omega)
  · refine (isQueryBoundP_bind (n := 0)
      (isQueryBoundP_simulateQ_embed (p := roQ n F G Ctx Msg) (fun t => by cases t <;> simp [roQ]) _
        (liftComp_bound _)) fun _ _ =>
      isQueryBoundP_bind (n := 0) (by simp) fun _ _ =>
        isQueryBoundP_simulateQ_embed (p := roQ n F G Ctx Msg)
          (fun t => by cases t <;> simp [roQ]) _
          (reductionRest_bound S h A hA _)).mono (by omega)

/-- The discrete-logarithm solver: VCVio's Schnorr forking reduction applied to `reduction`. -/
noncomputable def dlogSolver [DecidableEq G] [SampleableType G] [Fintype F] [DecidableEq F]
    [DecidableEq Ctx] [DecidableEq Msg]
    (S : Setup n F G Ctx) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg) (qH : ℕ) : DiffieHellman.DLogAdversary F G :=
  Schnorr.dlogReduction F G S.g (HMsg n G Ctx Msg) (reduction S h A) qH

/-- **Key-only FROST unforgeability from discrete log, end to end.** For a key-only adversary
making at most `q_A` random-oracle queries, with `ε` its key-only advantage minus the
simulation loss `(1 + q_H) / |F|` and `q_H = n + q_A + 1`, the named solver `dlogSolver`
computes discrete logarithms with probability at least `ε (ε / (q_H + 1) - 1/|F|)`.
It is `keyOnly_eq_schnorr` composed with VCVio's `Schnorr.signature_euf_cma`.

The subtraction is truncated, so the bound is vacuous when the advantage is at most
`(1 + q_H) / |F|`. No running time is claimed: the solver forks, running the adversary twice.
The statement holds for each `h`, which only fixes the experiment's sampling order. -/
theorem keyOnly_dlog [DecidableEq G] [SampleableType G] [Fintype F] [DecidableEq F]
    [DecidableEq Ctx] [DecidableEq Msg]
    (S : Setup n F G Ctx)
    (hg : Function.Bijective (· • S.g : F → G)) (h : Fin n)
    (A : KeyOnlyAdversary n t F G Ctx Msg)
    {qA : ℕ} (hA : ∀ msgs, (A msgs).IsQueryBoundP (roQ n F G Ctx Msg) qA) :
    let eps := keyOnlyAdvantage S h A -
      (1 + ((n + qA + 1 : ℕ) : ℝ≥0∞)) * (Fintype.card F : ℝ≥0∞)⁻¹
    eps * (eps / ((n + qA + 1 : ℕ) + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← DiffieHellman.dlogExperiment S.g (dlogSolver S h A (n + qA + 1))}[x = true] := by
  have key := Schnorr.signature_euf_cma F G S.g hg (HMsg n G Ctx Msg) (reduction S h A) 1
    (n + qA + 1) (reduction_queryBound S h A hA)
  simp only [Nat.cast_one, one_mul] at key
  rw [keyOnly_eq_schnorr]
  exact key

end Games

end Frost.ROM.KeyOnly
