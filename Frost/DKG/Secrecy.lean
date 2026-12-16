import Frost.DKG.Execution
import Frost.DKG.SimKeyGen

/-!
  # Secrecy of KeyGen against a static adversary, in the random-oracle model

  The full statement KG20 App. A.1 needs from KeyGen: in an execution of `Frost.DKG.Execution`
  against **any** static adversary corrupting fewer than `t` participants, everything the
  adversary sees can be simulated from `ω = g^{x}` alone, where `x` is an honest participant
  `h`'s secret. The simulation is exactly the paper's `SimKeyGen` (`Sim.simView`), including
  programming the random oracle at `(h, Φ, ω, R)`.

  **The random oracle.** The hash `H(i, Φ, φ, R)` is a uniformly random function
  `Oracle = Fin n × Ctx × G × G → F`, sampled once per execution. The adversary receives the
  **whole function**, at least as much as any number of queries, and its strategy may depend on
  it arbitrarily: `AF : Oracle → Adversary`. A randomized adversary is a mixture of such
  deterministic strategies, so equality in distribution carries over; this mixture argument is
  informal, not formalized.

  This is an information-theoretic model, which differs from the query-based random-oracle
  model of KG20's proof in three ways that matter:
  * **No failure term.** The simulation below is perfect. In a query-based model there is a
    `q_H/|G|` term for the adversary having queried `(h, Φ, ω, R)` before `h` broadcasts.
    Here the adversary acts only after the honest Round-1 messages, as a function of the whole
    oracle, so that event has no counterpart. The term is absent by modelling choice, not
    removed by a sharper proof.
  * **No efficiency.** The simulator samples and programs a whole function, so neither it nor
    the reduction is efficient, and nothing here bounds running time.
  * **No forking.** Forking needs query-indexed oracle access, which this model lacks. The
    open extraction step (`Frost.DKG.Secrecy.reduction_success`, PLAN.md §3.1 gap 2) cannot be
    closed in this model; it needs a query-based (VCVio `OracleComp`) game.

  **The view.** `AdvView` is the oracle, the honest Round-1 broadcasts (rushing), and the shares
  that honest participants who passed Round 1 send to corrupted participants. Everything else
  the adversary learns is a function of this view:
  * its own messages, by definition of `Adversary`;
  * every broadcast, by `broadcastOf_eq_ofView1`;
  * the group key and the verification shares, which are computed from the broadcasts;
  * every honest participant's abort or success, including whom it blames, by
    `outcome_eq_publicOutcome`.

  **Simulation.** `simGame` samples the oracle `O₀`, the coalition shares `x̄`, and `c, z`. It
  sets `R = z • g - c • ω`, programs `O = O₀[(h, Φ, ω, R) ↦ c]`, and gives the honest
  participant `h` the broadcast `(simCommit ω x̄, (R, z))` and the shares `x̄`. The other honest
  participants run honestly. Because the oracle is resampled at a point that depends on the
  simulator's fresh `R`, the programmed function is again uniform, and the simulation is
  **perfect**, with no failure term.

  **Coalition size.** The paper assumes without loss of generality that the adversary corrupts
  exactly `t - 1` participants. We allow any `|T| ≤ t - 1`: the coalition's points are embedded
  in `t - 1` distinct nonzero points (`CoalitionEmbedding`), which exist whenever `t ≤ |F|`
  (`CoalitionEmbedding.exists_of_card_le`).

  Checked claims:

  * `realPart_evalDistEq_simPart`: the oracle together with the honest participant's
    messages is distributed exactly as the simulator's programmed oracle and messages.
  * `realGame_evalDistEq_simGame`: the adversary's whole view of a real execution equals that
    of the simulated execution, in distribution.
  * `realGameC_evalDistEq_simGameC`: the same, jointly with the other honest participants'
    coins (what a reduction playing them knows).
  * `keyGen_secrecy`: for every static adversary with `|corrupt| < t`, the real view equals the
    **explicit** simulator `keyGenSimulator` (`simGame`), run on `ω = x • g`, in distribution.
    It is stated with the fixed simulator because an existential "`∃ sim`" version would be
    trivially true.
  * `outcome_eq_publicOutcome`, `realGame_outcome_eq`: a participant's abort or success,
    including the blamed participant, is a function of the adversary's view.
-/

open OracleComp Finset

namespace Frost.DKG.Secrecy

/-! ## Oracle, coins and the adversary's view -/

section Defs

variable (n d : ℕ) (F G Ctx : Type)

/-- The random oracle's input `(i, Φ, φ, R)`. -/
abbrev Query := Fin n × Ctx × G × G

/-- A random oracle: a function from queries to challenges. -/
abbrev Oracle := Query n G Ctx → F

/-- The honest participants' coins: all coefficient vectors and nonces. -/
abbrev Coins := (Fin n → Fin (d + 1) → F) × (Fin n → F)

/-- The adversary's view: the oracle, the honest Round-1 broadcasts, and the shares that
honest participants send to corrupted ones. -/
abbrev AdvView [Field F] [AddCommGroup G] [Module F G] :=
  Oracle n F G Ctx × (Fin n → Option (Round1Msg (d + 1) F G)) × (Fin n → Fin n → Option F)

end Defs

variable {F G Ctx : Type} [Field F] [Fintype F] [SampleableType F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx]
  {n d : ℕ}

/-- The hash function given by an oracle. -/
def hashOf (O : Oracle n F G Ctx) : ChallengeFn (Fin n) Ctx F G :=
  fun i Φ φ R => O (i, Φ, φ, R)

/-- The coins as an `HonestCoins` record. -/
def ofCoins (coins : Coins n d F) : HonestCoins n (d + 1) F :=
  ⟨coins.1, coins.2⟩

/-- The coins with participant `h`'s polynomial set to `cons x tail` (secret `x`) and its nonce
to `k`. -/
def withSecret (coins : Coins n d F) (h : Fin n) (x : F) (tail : Fin d → F) (k : F) :
    HonestCoins n (d + 1) F :=
  ⟨Function.update coins.1 h (Fin.cons x tail), Function.update coins.2 h k⟩

/-- How the coalition `T` sits among the simulator's `t - 1` points: each corrupted participant
has a slot whose point is its own evaluation point. -/
structure CoalitionEmbedding (S : Setup n F G Ctx) (T : Finset (Fin n)) (P : Sim.Points d F) where
  /-- The slot of each corrupted participant. -/
  slot : ∀ j ∈ T, Fin d
  /-- The slot's point is the participant's point. -/
  pt_slot : ∀ j (hj : j ∈ T), P.pt (slot j hj) = S.pt j

/-- Spread the simulator's slot shares to participants: `x̄` at corrupted participants' slots,
`0` elsewhere (those entries are never shown to the adversary). -/
def padShares {S : Setup n F G Ctx} {T : Finset (Fin n)} {P : Sim.Points d F}
    (emb : CoalitionEmbedding S T P) (xbar : Fin d → F) : Fin n → F :=
  fun j => if hj : j ∈ T then xbar (emb.slot j hj) else 0

/-! ## The real and the simulated execution -/

/-- **The real execution.** Sample the oracle and `h`'s higher coefficients and nonce, and all
other honest coins; run `Execution` with `h`'s secret set to `x`; return the adversary's view. -/
noncomputable def realGame (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    (h : Fin n) (x : F) : ProbComp (AdvView n d F G Ctx) := do
  let r ← $ᵗ (Oracle n F G Ctx × (Fin d → F) × F)
  let coins ← $ᵗ (Coins n d F)
  let c := withSecret coins h x r.2.1 r.2.2
  return (r.1, Execution.advView1 S (hashOf r.1) c (AF r.1),
    Execution.advView2 S (hashOf r.1) c (AF r.1))

/-- The oracle and the honest participant's messages in the real execution: commitment, shares at
the simulator's points, and the proof transcript with challenge `O(h, Φ, x • g, k • g)`. -/
noncomputable def realPart (S : Setup n F G Ctx) (P : Sim.Points d F) (h : Fin n) (x : F) :
    ProbComp (Oracle n F G Ctx × Sim.View d F G) :=
  (fun r : Oracle n F G Ctx × (Fin d → F) × F =>
      let c := r.1 (h, S.ctx, x • S.g, r.2.2 • S.g)
      (r.1, (commit S.g (Fin.cons x r.2.1), Sim.sharesOf P x r.2.1, r.2.2 • S.g, c,
        r.2.2 + x * c))) <$>
    ($ᵗ (Oracle n F G Ctx × (Fin d → F) × F))

/-- **`SimKeyGen` with oracle programming.** From `ω` only: sample `O₀, x̄, c, z`, set
`R = z • g - c • ω`, program `O₀` at `(h, Φ, ω, R)` to `c`, and output the simulated
commitment, shares and proof. -/
noncomputable def simPart (S : Setup n F G Ctx) (P : Sim.Points d F) (h : Fin n) (ω : G) :
    ProbComp (Oracle n F G Ctx × Sim.View d F G) :=
  (fun q : Oracle n F G Ctx × (Fin d → F) × F × F =>
      let R := q.2.2.2 • S.g - q.2.2.1 • ω
      (Function.update q.1 (h, S.ctx, ω, R) q.2.2.1,
        (Sim.simCommit S.g P ω q.2.1, q.2.1, R, q.2.2.1, q.2.2.2))) <$>
    ($ᵗ (Oracle n F G Ctx × (Fin d → F) × F × F))

/-- Assemble the adversary's view from the oracle, participant `h`'s messages, and the other
honest participants' coins. -/
def assemble (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} {P : Sim.Points d F} (emb : CoalitionEmbedding S T P) (h : Fin n)
    (p : Oracle n F G Ctx × Sim.View d F G) (coins : Coins n d F) : AdvView n d F G Ctx :=
  let H := hashOf p.1
  let msg := Function.update (Execution.honestMsg S H (ofCoins coins)) h
    ⟨p.2.1, ⟨p.2.2.2.1, p.2.2.2.2.2⟩⟩
  let sh := Function.update (Execution.honestShare S (ofCoins coins)) h (padShares emb p.2.2.1)
  (p.1, view1Of (AF p.1) msg, view2Of S H (AF p.1) msg sh)

/-- **The simulated execution**: `SimKeyGen(ω)` for participant `h`, honest runs for the other
honest participants. It uses `ω` and public data only. -/
noncomputable def simGame (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} {P : Sim.Points d F} (emb : CoalitionEmbedding S T P) (h : Fin n)
    (ω : G) : ProbComp (AdvView n d F G Ctx) := do
  let p ← simPart S P h ω
  let coins ← $ᵗ (Coins n d F)
  return assemble S AF emb h p coins

/-! ## The real view as `assemble` of `h`'s messages -/

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- The adversary's Round-2 view reads honest shares only at corrupted recipients. -/
theorem view2Of_congr_shares (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G)
    (A : Adversary n (d + 1) F G) (msg : Fin n → Round1Msg (d + 1) F G)
    {sh sh' : Fin n → Fin n → F} (hsh : ∀ l j, j ∈ A.corrupt → sh l j = sh' l j) :
    view2Of S H A msg sh = view2Of S H A msg sh' := by
  funext l j
  unfold view2Of
  split_ifs with hc
  · rw [hsh l j hc.1]
  · rfl

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- The real execution's adversary view is `assemble` applied to the real messages of `h`. -/
theorem realView_eq_assemble (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F}
    (emb : CoalitionEmbedding S T P) (h : Fin n) (x : F) (O : Oracle n F G Ctx)
    (tail : Fin d → F) (k : F) (coins : Coins n d F) :
    ((O, Execution.advView1 S (hashOf O) (withSecret coins h x tail k) (AF O),
        Execution.advView2 S (hashOf O) (withSecret coins h x tail k) (AF O)) :
        AdvView n d F G Ctx) =
      assemble S AF emb h (O, (commit S.g (Fin.cons x tail), Sim.sharesOf P x tail, k • S.g,
        O (h, S.ctx, x • S.g, k • S.g), k + x * O (h, S.ctx, x • S.g, k • S.g))) coins := by
  have hmsg : Execution.honestMsg S (hashOf O) (withSecret coins h x tail k) =
      Function.update (Execution.honestMsg S (hashOf O) (ofCoins coins)) h
        ⟨commit S.g (Fin.cons x tail),
          ⟨k • S.g, k + x * O (h, S.ctx, x • S.g, k • S.g)⟩⟩ := by
    funext l
    by_cases hl : l = h
    · subst hl
      simp [Execution.honestMsg, withSecret, round1, pokProve, hashOf]
    · simp [Execution.honestMsg, withSecret, ofCoins, hl]
  have hsh : Execution.honestShare S (withSecret coins h x tail k) =
      Function.update (Execution.honestShare S (ofCoins coins)) h
        (fun j => evalCoeffs (Fin.cons x tail : Fin (d + 1) → F) (S.pt j)) := by
    funext l j
    by_cases hl : l = h
    · subst hl; simp [Execution.honestShare, withSecret, round2Share]
    · simp [Execution.honestShare, withSecret, ofCoins, hl]
  simp only [assemble, Execution.advView1, Execution.advView2, hmsg, hsh]
  refine Prod.ext rfl (Prod.ext rfl (view2Of_congr_shares S _ _ _ fun l j hj => ?_))
  by_cases hl : l = h
  · subst hl
    rw [hT] at hj
    simp only [Function.update_self, padShares, hj, ↓reduceDIte, Sim.sharesOf, emb.pt_slot j hj]
  · simp [Function.update_of_ne hl]

/-! ## Perfect simulation with oracle programming -/

/-- A uniform pair, of which only the first component is used, is a uniform first component. -/
theorem map_fst_uniformSample {α β γ : Type} [SampleableType α] [SampleableType β] (f : α → γ) :
    (fun q : α × β => f q.1) <$> ($ᵗ (α × β)) =ᵈ f <$> ($ᵗ α) := by
  have hpair := (SampleableType.evalDistEq_uniformSample_pair_of_bijective (α := α) (β := β)
    (f := Prod.mk) Function.bijective_id).symm
  refine (EvalDistEq.map_congr _ hpair).trans ?_
  simp only [map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const _ _

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] in
/-- The change of variables behind the simulation: `((O, tail, k), u) ↦ (O[p ↦ u], shares,
O p, k + x · O p)` with `p = (h, Φ, x • g, k • g)`. It is injective, hence bijective. -/
theorem programming_injective (S : Setup n F G Ctx) (P : Sim.Points d F) (h : Fin n) (x : F) :
    Function.Injective fun q : (Oracle n F G Ctx × (Fin d → F) × F) × F =>
      let p : Query n G Ctx := (h, S.ctx, x • S.g, q.1.2.2 • S.g)
      ((Function.update q.1.1 p q.2, Sim.sharesOf P x q.1.2.1, q.1.1 p,
        q.1.2.2 + x * q.1.1 p) : Oracle n F G Ctx × (Fin d → F) × F × F) := by
  rintro ⟨⟨O, tail, k⟩, u⟩ ⟨⟨O', tail', k'⟩, u'⟩ heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hO, htail, hc, hz⟩ := heq
  obtain rfl := Sim.sharesOf_injective P x htail
  have hk : k = k' := by rw [hc] at hz; exact add_right_cancel hz
  subst hk
  have hu : u = u' := by simpa using congrFun hO (h, S.ctx, x • S.g, k • S.g)
  subst hu
  have : O = O' := by
    funext q
    by_cases hq : q = (h, S.ctx, x • S.g, k • S.g)
    · subst hq; exact hc
    · simpa [Function.update_of_ne hq] using congrFun hO q
  subst this
  rfl

/-- **Perfect simulation with oracle programming.** The random oracle together with the honest
participant's messages has exactly the distribution of `SimKeyGen(x • g)`'s programmed oracle
and messages. -/
theorem realPart_evalDistEq_simPart (S : Setup n F G Ctx) (P : Sim.Points d F) (h : Fin n)
    (x : F) : realPart S P h x =ᵈ simPart S P h (x • S.g) := by
  classical
  let e := fun q : (Oracle n F G Ctx × (Fin d → F) × F) × F =>
    let p : Query n G Ctx := (h, S.ctx, x • S.g, q.1.2.2 • S.g)
    ((Function.update q.1.1 p q.2, Sim.sharesOf P x q.1.2.1, q.1.1 p,
      q.1.2.2 + x * q.1.1 p) : Oracle n F G Ctx × (Fin d → F) × F × F)
  have he : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨programming_injective S P h x, by simp [Fintype.card_prod, mul_assoc]⟩
  have hcomp : (fun q : (Oracle n F G Ctx × (Fin d → F) × F) × F =>
      let c := q.1.1 (h, S.ctx, x • S.g, q.1.2.2 • S.g)
      ((q.1.1, (commit S.g (Fin.cons x q.1.2.1), Sim.sharesOf P x q.1.2.1, q.1.2.2 • S.g, c,
        q.1.2.2 + x * c)) : Oracle n F G Ctx × Sim.View d F G)) =
      (fun q : Oracle n F G Ctx × (Fin d → F) × F × F =>
        let R := q.2.2.2 • S.g - q.2.2.1 • (x • S.g)
        ((Function.update q.1 (h, S.ctx, x • S.g, R) q.2.2.1,
          (Sim.simCommit S.g P (x • S.g) q.2.1, q.2.1, R, q.2.2.1, q.2.2.2)) :
          Oracle n F G Ctx × Sim.View d F G)) ∘ e := by
    funext ⟨⟨O, tail, k⟩, u⟩
    have hR : (k + x * O (h, S.ctx, x • S.g, k • S.g)) • S.g -
        O (h, S.ctx, x • S.g, k • S.g) • (x • S.g) = k • S.g := by
      rw [add_smul, smul_smul, mul_comm x, add_sub_cancel_right]
    simp only [Function.comp, e, hR, Function.update_idem, Function.update_eq_self,
      Sim.simCommit_sharesOf]
  calc realPart S P h x
      =ᵈ (fun q : (Oracle n F G Ctx × (Fin d → F) × F) × F =>
          let c := q.1.1 (h, S.ctx, x • S.g, q.1.2.2 • S.g)
          ((q.1.1, (commit S.g (Fin.cons x q.1.2.1), Sim.sharesOf P x q.1.2.1, q.1.2.2 • S.g, c,
            q.1.2.2 + x * c)) : Oracle n F G Ctx × Sim.View d F G)) <$>
          ($ᵗ ((Oracle n F G Ctx × (Fin d → F) × F) × F)) :=
        (map_fst_uniformSample _).symm
    _ = _ <$> (e <$> ($ᵗ ((Oracle n F G Ctx × (Fin d → F) × F) × F))) := by
        rw [hcomp, comp_map]
    _ =ᵈ simPart S P h (x • S.g) :=
        EvalDistEq.map_congr _ (SampleableType.map_uniformSample_evalDistEq_of_bijective he)

/-- **Secrecy of KeyGen (KG20 App. A.1, for any `n`).** Against a static adversary corrupting
`T`, the adversary's view of the real execution in which honest participant `h` has secret `x`
is distributed exactly as the simulated execution on `ω = x • g`. -/
theorem realGame_evalDistEq_simGame (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) {T : Finset (Fin n)}
    (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F} (emb : CoalitionEmbedding S T P)
    (h : Fin n) (x : F) :
    realGame S AF h x =ᵈ simGame S AF emb h (x • S.g) := by
  have hreal : realGame S AF h x =
      (do let p ← realPart S P h x
          let coins ← $ᵗ (Coins n d F)
          return assemble S AF emb h p coins) := by
    simp only [realGame, realPart, bind_map_left]
    congr 1; funext r; congr 1; funext coins
    rw [realView_eq_assemble S AF hT emb h x r.1 r.2.1 r.2.2 coins]
  rw [hreal]
  exact EvalDistEq.bind_left (realPart_evalDistEq_simPart S P h x) _

/-! ## Existence of simulator points -/

omit [SampleableType F] [Fintype G] [DecidableEq G] [Fintype Ctx] [DecidableEq Ctx] in
/-- Simulator points embedding any coalition of at most `t - 1` participants exist as soon as
the field has at least `t` elements. -/
theorem CoalitionEmbedding.exists_of_card_le (S : Setup n F G Ctx) (T : Finset (Fin n))
    (hT : T.card ≤ d) (hF : d + 1 ≤ Fintype.card F) :
    ∃ P : Sim.Points d F, Nonempty (CoalitionEmbedding S T P) := by
  classical
  let U : Finset F := T.image S.pt
  have hU : U ⊆ Finset.univ.erase 0 := fun y hy => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨S.pt_ne_zero j, Finset.mem_univ _⟩
  have hUcard : U.card ≤ d := by
    rw [Finset.card_image_of_injective _ S.pt_injective]; exact hT
  have hcard : d ≤ (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨V, hUV, hV0, hVcard⟩ := Finset.exists_subsuperset_card_eq hU hUcard hcard
  let eV : V ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hVcard)
  refine ⟨⟨fun m => (eV.symm m : F), fun a b hab => eV.symm.injective (Subtype.ext hab),
    fun m => (Finset.mem_erase.1 (hV0 (eV.symm m).2)).1⟩,
    ⟨⟨fun j hj => eV ⟨S.pt j, hUV (Finset.mem_image_of_mem _ hj)⟩, fun j hj => by simp⟩⟩⟩

/-! ## Secrecy jointly with the other honest participants' coins -/

/-- The real execution, also returning the other honest participants' coins (as a reduction
that plays those participants itself knows them). `h`'s own secret is not among them:
`withSecret` overrides `h`'s entries. -/
noncomputable def realGameC (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    (h : Fin n) (x : F) : ProbComp (AdvView n d F G Ctx × Coins n d F) := do
  let r ← $ᵗ (Oracle n F G Ctx × (Fin d → F) × F)
  let coins ← $ᵗ (Coins n d F)
  let c := withSecret coins h x r.2.1 r.2.2
  return ((r.1, Execution.advView1 S (hashOf r.1) c (AF r.1),
    Execution.advView2 S (hashOf r.1) c (AF r.1)), coins)

/-- The simulated execution, also returning the other honest participants' coins. -/
noncomputable def simGameC (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} {P : Sim.Points d F} (emb : CoalitionEmbedding S T P) (h : Fin n)
    (ω : G) : ProbComp (AdvView n d F G Ctx × Coins n d F) := do
  let p ← simPart S P h ω
  let coins ← $ᵗ (Coins n d F)
  return (assemble S AF emb h p coins, coins)

/-- Secrecy, jointly with the other honest participants' coins: the adversary's view together
with those coins is distributed identically in the real execution with secret `x` and in the
simulated execution on `ω = x • g`. -/
theorem realGameC_evalDistEq_simGameC (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) {T : Finset (Fin n)}
    (hT : ∀ O, (AF O).corrupt = T) {P : Sim.Points d F} (emb : CoalitionEmbedding S T P)
    (h : Fin n) (x : F) :
    realGameC S AF h x =ᵈ simGameC S AF emb h (x • S.g) := by
  have hreal : realGameC S AF h x =
      (do let p ← realPart S P h x
          let coins ← $ᵗ (Coins n d F)
          return (assemble S AF emb h p coins, coins)) := by
    simp only [realGameC, realPart, bind_map_left]
    congr 1; funext r; congr 1; funext coins
    rw [realView_eq_assemble S AF hT emb h x r.1 r.2.1 r.2.2 coins]
  rw [hreal]
  exact EvalDistEq.bind_left (realPart_evalDistEq_simPart S P h x) _

/-! ## The explicit simulator and the secrecy theorem -/

/-- The KeyGen simulator for a coalition of at most `t - 1` participants: `simGame` with simulator
points chosen from public data (`CoalitionEmbedding.exists_of_card_le`). It is an explicit
algorithm in `ω`: `simGame` never computes a discrete logarithm. Its only non-computable
ingredients are the choice of points and the inverse of the evaluation map (`Sim.interp`);
both depend only on public data. -/
noncomputable def keyGenSimulator (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) (T : Finset (Fin n)) (hcard : T.card ≤ d)
    (hF : d + 1 ≤ Fintype.card F) (h : Fin n) (ω : G) : ProbComp (AdvView n d F G Ctx) :=
  simGame S AF (Classical.choice (CoalitionEmbedding.exists_of_card_le S T hcard hF).choose_spec)
    h ω

/-- **KeyGen secrecy.** Take any static adversary corrupting a fixed set `T` of fewer than `t`
participants; its strategy may depend on the random oracle arbitrarily. For every participant
`h` (the case of interest is `h ∉ T`; for `h ∈ T` both sides ignore `h`'s secret) and every
secret `x` of `h`, the adversary's view of the real execution equals, in distribution, the
explicit simulator `keyGenSimulator` (KG20's `SimKeyGen`) run on `ω = x • g`.

The simulator is a fixed definition, not an existential. A statement of the form
"`∃ sim, ∀ x, real x =ᵈ sim (x • g)`" would be trivial: a non-constructive `sim` could recover `x`
from `ω`. (Requires `t ≤ |F|`, true for every group of interest.) -/
theorem keyGen_secrecy (S : Setup n F G Ctx) (AF : Oracle n F G Ctx → Adversary n (d + 1) F G)
    {T : Finset (Fin n)} (hT : ∀ O, (AF O).corrupt = T) (hcard : T.card < d + 1)
    (hF : d + 1 ≤ Fintype.card F) (h : Fin n) (x : F) :
    realGame S AF h x =ᵈ keyGenSimulator S AF T (by omega) hF h (x • S.g) :=
  realGame_evalDistEq_simGame S AF hT _ h x

/-! ## Honest outcomes are functions of the adversary's view -/

section Outcome

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx]

/-- A participant's result, as the blame it carries (`none` when it finished). -/
def outcomeOf : Except (Blame n) (KeyShare n F G) → Option (Blame n)
  | .error b => some b
  | .ok _ => none

variable {t : ℕ} [NeZero t]

/-- The result of honest participant `i` as computed by the adversary from its view: it rebuilds
the broadcasts from its Round-1 view and runs `i`'s checks on the corrupted participants'
messages, since the honest ones always pass. -/
def publicOutcome (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G)
    (A : Adversary n t F G) (v1 : Fin n → Option (Round1Msg t F G))
    (v2 : Fin n → Fin n → Option F) (i : Fin n) : Option (Blame n) :=
  let bc : Fin n → Round1Msg t F G := fun l =>
    match v1 l with
    | some m => m
    | none => A.round1 v1 l
  match firstFailure (fun l => l ∈ A.corrupt ∧ l ≠ i ∧ ¬ Round1Ok S H l (bc l)) with
  | some l => some ⟨l, .one⟩
  | none =>
    match firstFailure
        (fun l => l ∈ A.corrupt ∧ l ≠ i ∧ ¬ Round2Ok S i (bc l) (A.round2 bc v2 l i)) with
    | some l => some ⟨l, .two⟩
    | none => none

theorem firstFailure_congr {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ l, p l ↔ q l) : firstFailure p = firstFailure q := by
  unfold firstFailure
  congr 1
  funext l
  exact decide_eq_decide.mpr (h l)

/-- **Honest outcomes are public.** For every participant `i` running the protocol (in particular
every honest one), whether it aborts, and whom it blames, is a function of the adversary's view
(`publicOutcome`). So the adversary learns
nothing from the honest participants' reactions beyond `AdvView`. -/
theorem outcome_eq_publicOutcome (S : Setup n F G Ctx) (H : ChallengeFn (Fin n) Ctx F G)
    (coins : HonestCoins n t F) (A : Adversary n t F G) (i : Fin n) :
    outcomeOf (Execution.output S H coins A i) =
      publicOutcome S H A (Execution.advView1 S H coins A) (Execution.advView2 S H coins A) i := by
  have hbc : (fun l => match Execution.advView1 S H coins A l with
      | some m => m
      | none => A.round1 (Execution.advView1 S H coins A) l) = Execution.broadcast S H coins A :=
    funext fun l => (broadcastOf_eq_ofView1 A _ l).symm
  have h1 : ∀ l, (l ≠ i ∧ ¬ Round1Ok S H l (Execution.broadcast S H coins A l)) ↔
      (l ∈ A.corrupt ∧ l ≠ i ∧ ¬ Round1Ok S H l (Execution.broadcast S H coins A l)) := by
    intro l
    by_cases hl : l ∈ A.corrupt
    · simp [hl]
    · simp [hl, Execution.round1Ok_of_not_mem S H coins A hl]
  have h2 : ∀ l, (l ≠ i ∧ ¬ Round2Ok S i (Execution.broadcast S H coins A l)
        (Execution.delivered S H coins A l i)) ↔
      (l ∈ A.corrupt ∧ l ≠ i ∧ ¬ Round2Ok S i (Execution.broadcast S H coins A l)
        (A.round2 (Execution.broadcast S H coins A) (Execution.advView2 S H coins A) l i)) := by
    intro l
    by_cases hl : l ∈ A.corrupt
    · simp [hl, Execution.delivered]
    · simp [hl, Execution.round2Ok_of_not_mem S H coins A hl i]
  unfold publicOutcome
  rw [hbc]
  dsimp only
  rw [Execution.output, run, firstFailure_congr h1, firstFailure_congr h2]
  rcases firstFailure (fun l => l ∈ A.corrupt ∧ l ≠ i ∧
      ¬ Round1Ok S H l (Execution.broadcast S H coins A l)) with _ | l1
  · rcases firstFailure (fun l => l ∈ A.corrupt ∧ l ≠ i ∧
        ¬ Round2Ok S i (Execution.broadcast S H coins A l)
          (A.round2 (Execution.broadcast S H coins A) (Execution.advView2 S H coins A) l i))
      with _ | l2 <;> rfl
  · rfl

omit [Fintype F] [SampleableType F] [Fintype G] [Fintype Ctx] [DecidableEq Ctx] in
/-- **Honest outcomes in the real game are functions of the adversary's view.** For every sample
of the real game (oracle `O`, `h`'s randomness, honest coins), every participant's result
is `publicOutcome` of the returned view. -/
theorem realGame_outcome_eq (S : Setup n F G Ctx)
    (AF : Oracle n F G Ctx → Adversary n (d + 1) F G) (h : Fin n) (x : F)
    (O : Oracle n F G Ctx) (tail : Fin d → F) (k : F) (coins : Coins n d F) (i : Fin n) :
    outcomeOf (Execution.output S (hashOf O) (withSecret coins h x tail k) (AF O) i) =
      publicOutcome S (hashOf O) (AF O)
        (Execution.advView1 S (hashOf O) (withSecret coins h x tail k) (AF O))
        (Execution.advView2 S (hashOf O) (withSecret coins h x tail k) (AF O)) i :=
  outcome_eq_publicOutcome S (hashOf O) _ (AF O) i

end Outcome

end Frost.DKG.Secrecy
