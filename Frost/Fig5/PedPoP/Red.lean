import Frost.Fig5.PedPoP.DealerList

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: the reduction to the trusted-dealer game

  `toB5 A Q N` is a forger in the trusted-dealer game (with the key-offset request) that runs the
  PedPoP forger `A`. It receives the dealer's key `Y` and the corrupted shares. One honest
  participant `h` plays the dealer's polynomial; the reduction plays every other honest
  participant itself with polynomials from its tape:

  * `h`'s commitment is interpolated in the exponent from `Y` and the corrupted shares (KG20
    App. A.1, `commitB`); every honest proof is simulated by programming: `H(h, Y, μ • g - c • Y)
    := c` for `h`, and the real proof point of each other honest participant with a challenge
    from the tape (`c0B`);
  * it answers the forger's KeyGen proof queries itself from a seed on its tape (`bImplH`), and
    forwards the signing hashes;
  * it extracts each corrupted participant's secret `aₗ₀` by rerunning KeyGen round 1 from the
    position of that participant's proof challenge, with up to `N` fresh rerun seeds (`extractB`);
  * it fixes the key offset `Δ = ∑ (secrets of the other honest participants and of the corrupted
    ones)` and the share offsets `δ i = ∑ (shares of `i` from everyone but `h`)`, so the honest
    signers of the dealer game sign with the PedPoP shares under the PedPoP key, and forwards the
    signing phase.
-/

open OracleComp OracleSpec

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP
    (runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB rB
    seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ}

section red

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  (S : Setup n F G Ctx) (e : Fin d ↪ Fin n) (h : Fin n)

/-- The reduction's tape. -/
structure BTape (A : PPForger5 n d π F G M) where
  /-- The forger's tape. -/
  ω : A.Tape
  /-- `h`'s simulated proof challenge. -/
  c : F
  /-- `h`'s simulated proof response. -/
  μ : F
  /-- The other honest participants' polynomials. -/
  aT : Fin n → Fin (d + 1) → F
  /-- Their proof nonces. -/
  kT : Fin n → F
  /-- Their proof challenges. -/
  cT : Fin n → F
  /-- The main seed. -/
  u : List F
  /-- The rerun seeds. -/
  vs : List (List F)

/-- The honest broadcasts (dummies for the corrupted participants). -/
noncomputable def hbsB {A : PPForger5 n d π F G M} (cs : Fin n → F) (Y : G) (τ : BTape A) :
    Fin n → Round1Msg (d + 1) F G := fun i =>
  if i ∈ corrSet e then dummyMsg
  else if i = h then ⟨commitB S e cs Y, ⟨rB S Y τ.c τ.μ, τ.μ⟩⟩
  else ⟨commit S.g (τ.aT i), ⟨τ.kT i • S.g, τ.kT i + τ.aT i 0 * τ.cT i⟩⟩

/-- The honest proof points. -/
def hpB {A : PPForger5 n d π F G M} (Y : G) (τ : BTape A) (i : Fin n) : KD n G :=
  if i = h then (h, Y, rB S Y τ.c τ.μ) else (i, τ.aT i 0 • S.g, τ.kT i • S.g)

/-- The honest proof challenges. -/
def hcB {A : PPForger5 n d π F G M} (τ : BTape A) (i : Fin n) : F := if i = h then τ.c else τ.cT i

/-- The programmed cache: every honest proof point answers its challenge. -/
def c0B {A : PPForger5 n d π F G M} (Y : G) (τ : BTape A) : (KD n G →ₒ F).QueryCache :=
  QueryCache.ofFn fun y =>
    if y.1 ∉ corrSet e ∧ y = hpB S h Y τ y.1 then some (hcB h τ y.1) else none

/-- The forger's hash queries: proof points from the seed, signing hashes forwarded. -/
def bImplH : QueryImpl (QH5 n π F G M) (StateT (SeedState (KD n G) F) (OracleComp (S5 n π F G M)))
  | .inl x => StateT.mk fun st => pure (seedStep x st)
  | .inr p => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M) (.inl p)) :
      OracleComp (S5 n π F G M) F) : StateT (SeedState (KD n G) F) (OracleComp _) F)

/-- The signing phase: hash queries as `bImplH`, signing requests forwarded. -/
def bImplM : QueryImpl (QSp5 n π F G M) (StateT (SeedState (KD n G) F) (OracleComp (S5 n π F G M)))
  | .inl x => bImplH (π := π) x
  | .inr (.prep1 i) => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M) (.inr (.prep1 i))) :
      OracleComp (S5 n π F G M) _) : StateT (SeedState (KD n G) F) (OracleComp _) _)
  | .inr (.prep2 i Ks) => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M)
      (.inr (.prep2 i Ks))) : OracleComp (S5 n π F G M) _) :
        StateT (SeedState (KD n G) F) (OracleComp _) _)
  | .inr (.prep3 i LJ) => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M)
      (.inr (.prep3 i LJ))) : OracleComp (S5 n π F G M) _) :
        StateT (SeedState (KD n G) F) (OracleComp _) _)
  | .inr (.sign1 i m B) => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M)
      (.inr (.sign1 i m B))) : OracleComp (S5 n π F G M) _) :
        StateT (SeedState (KD n G) F) (OracleComp _) _)
  | .inr (.sign2 i j ρs) => (liftM (liftM (OracleSpec.query (spec := S5 n π F G M)
      (.inr (.sign2 i j ρs))) : OracleComp (S5 n π F G M) _) :
        StateT (SeedState (KD n G) F) (OracleComp _) _)

/-- The result of KeyGen round 1 with the verification. -/
abbrev KGR (A : PPForger5 n d π F G M) := A.St × (Fin n → Round1Msg (d + 1) F G) × Bool

/-- The target of `l`'s proof. -/
def kgTgt {A : PPForger5 n d π F G M} (l : Fin n) (r : KGR A) : KD n G := kgPt r.2.1 l

/-- `l`'s proof is accepted with challenge `c`. -/
def kgValid (A : PPForger5 n d π F G M) (l : Fin n) (o : Obs (KGR A) (KD n G) F) (c : F) : Prop :=
  kgOk S.g o.1.2.1 l c

instance instDecKgValid (A : PPForger5 n d π F G M) :
    ∀ l o c, Decidable (kgValid S A l o c) :=
  fun _ _ _ => inferInstanceAs (Decidable (kgOk _ _ _ _))

/-- A seeded run of KeyGen round 1 with the verification, inside the reduction. -/
def kgRunB (A : PPForger5 n d π F G M) (ω : A.Tape) (hbs : Fin n → Round1Msg (d + 1) F G)
    (st : SeedState (KD n G) F) : OracleComp (S5 n π F G M) (KGR A × SeedState (KD n G) F) :=
  (simulateQ (bImplH (π := π)) (kgComp S e A ω hbs)).run st

/-- **Rewinding for `l`**: if `l`'s proof in the original observation `z` is valid and its
challenge was the `s`-th seed entry (`s < Q`), rerun from the first `s` seed entries followed by
each of the first `N` rerun seeds, and return the first good rerun. -/
def extractB (A : PPForger5 n d π F G M) (ω : A.Tape) (hbs : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F) (vs : List (List F))
    (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    OracleComp (S5 n π F G M) (Option (Obs (KGR A) (KD n G) F)) :=
  if ValidObs (kgTgt (A := A)) (kgValid S A) l z then
    match Frost.ROM.posOf (kgTgt (A := A)) l z with
    | some s =>
      if s < Q then do
        let bs ← (vs.take N).mapM fun v => seedObs <$> kgRunB S e A ω hbs (c0, u.take s ++ v, [])
        pure (bs.find? fun b => decide (Good (kgTgt (A := A)) (kgValid S A) l z b))
      else pure none
    | none => pure none
  else pure none

/-- The witness from two transcripts of `l`'s proof. -/
def kgWit {A : PPForger5 n d π F G M} (l : Fin n) (z b : Obs (KGR A) (KD n G) F) : F :=
  ((z.1.2.1 l).proof.response - (b.1.2.1 l).proof.response) /
    ((chalOf (kgTgt (A := A)) l z).getD 0 - (chalOf (kgTgt (A := A)) l b).getD 0)

/-- The sum of the extracted corrupted secrets. -/
def offC {A : PPForger5 n d π F G M} (z : Obs (KGR A) (KD n G) F)
    (es : List (Option (Obs (KGR A) (KD n G) F))) : F :=
  ∑ l, if l ∈ corrSet e then
    (match (es[l.1]?).join with
    | some b => kgWit l z b
    | none => 0) else 0

/-- The key offset: the other honest participants' secrets and the extracted corrupted ones. -/
def offB {A : PPForger5 n d π F G M} (τ : BTape A) (z : Obs (KGR A) (KD n G) F)
    (es : List (Option (Obs (KGR A) (KD n G) F))) : F :=
  (∑ i, if i ∈ corrSet e ∨ i = h then 0 else τ.aT i 0) + offC e z es

/-- The honest shares sent to the corrupted participants. -/
def hsB {A : PPForger5 n d π F G M} (cs : Fin n → F) (τ : BTape A) : Fin n → Fin n → F :=
  fun i l => if i ∉ corrSet e ∧ l ∈ corrSet e then
    (if i = h then cs l else evalCoeffs (τ.aT i) (S.pt l)) else 0

/-- The share offsets: every share of `i` except `h`'s. -/
def δB {A : PPForger5 n d π F G M} (τ : BTape A) (rcs : Fin n → Fin n → F) : Fin n → F :=
  fun i => ∑ l, if l ∈ corrSet e then rcs l i else if l = h then 0 else evalCoeffs (τ.aT l) (S.pt i)

/-- The offset request. -/
def setOffQ (Δ : F) (δ : Fin n → F) : OracleComp (S5 n π F G M) Unit :=
  liftM (OracleSpec.query (spec := S5 n π F G M) (.inr (.setOff Δ δ)))

/-- **The reduction's run**: simulated honest KeyGen, rewinding, the offsets, then the signing
phase. A failed KeyGen check gives a dummy forgery. -/
noncomputable def bMain [Inhabited M] (A : PPForger5 n d π F G M) (Q N : ℕ) (τ : BTape A)
    (cs : Fin n → F) (Y : G) : OracleComp (S5 n π F G M) (M × G × F) := do
  let hbs := hbsB S e h cs Y τ
  let c0 := c0B S e h Y τ
  let r ← kgRunB S e A τ.ω hbs (c0, τ.u, [])
  if r.1.2.2 then do
    let es ← (List.finRange n).mapM fun l =>
      if l ∈ corrSet e then extractB S e A τ.ω hbs c0 Q N τ.u τ.vs (seedObs r) l else pure none
    let r2 ← (simulateQ (bImplH (π := π)) (A.kg2 r.1.1 (hsB S e h cs τ))).run r.2
    if FeldOk S e r.1.2.1 r2.1.2 then do
      setOffQ (offB e h τ (seedObs r) es) (δB S e h τ r2.1.2)
      let z ← (simulateQ bImplM (A.main r2.1.1)).run r2.2
      pure z.1
    else pure (default, 0, 0)
  else pure (default, 0, 0)

/-- The reduction's randomness after the polynomials. -/
noncomputable def seedRest (A : PPForger5 n d π F G M) (Q N : ℕ) (ω : A.Tape)
    (aT : Fin n → Fin (d + 1) → F) : ProbComp (BTape A) := do
  let kT ← ($ᵗ (Fin n → F) : ProbComp _)
  let cT ← ($ᵗ (Fin n → F) : ProbComp _)
  let c ← ($ᵗ F : ProbComp F)
  let μ ← ($ᵗ F : ProbComp F)
  let u ← unifList F Q
  let vs ← reps (unifList F Q) N
  pure ⟨ω, c, μ, aT, kT, cT, u, vs⟩

/-- The reduction's own randomness for a fixed forger tape: uniform polynomials, proof nonces and
challenges of the other honest participants, a uniform simulated proof for `h`, a uniform main
seed of length `Q` and `N` uniform rerun seeds of length `Q`. -/
noncomputable def seedExp (A : PPForger5 n d π F G M) (Q N : ℕ) (ω : A.Tape) :
    ProbComp (BTape A) :=
  ($ᵗ (Fin n → Fin (d + 1) → F) : ProbComp _) >>= seedRest A Q N ω

/-- The tape's distribution: the forger's tape, then the reduction's randomness. -/
noncomputable def bGen (A : PPForger5 n d π F G M) (Q N : ℕ) : ProbComp (BTape A) :=
  A.gen >>= seedExp A Q N

/-- **The reduction as a trusted-dealer forger.** -/
noncomputable def toB5 [Inhabited M] (A : PPForger5 n d π F G M) (Q N : ℕ) : Forger5 n π F G M where
  Tape := BTape A
  gen := bGen A Q N
  main τ cs Y _ := bMain S e h A Q N τ cs Y

end red

end Frost.Fig5.PedPoP
