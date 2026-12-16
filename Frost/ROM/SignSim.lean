import Frost.ROM.Interactive
import Frost.Group.PrimeOrder

/-!
  # Simulating the honest signer by programming `H₂` (R5, KG20 App. A.2, Algorithm 4)

  The hybrids between the real FROST-Interactive game (`realGame`) and the game in which the
  honest participant signs **without its secret share** (`simGame`):

  * `ghostImpl`: the real game, plus bookkeeping at signing round 1. It computes the session's
    group commitment `R` from the corrupted participants' VRF keys, records whether the point
    `H₂(R, Y, m)` is still unused (`prog`), and raises `bad` when it is not (a *programming
    collision*). The real game never reads these fields.
  * `earlyImpl`: as `ghostImpl`, and at round 1 it queries the random oracle at `H₂(R, Y, m)`
    when that point is unused (an early query; the answer is used only later).
  * `cbarImpl`: preprocessing also samples, for each honest tuple, a uniform effective challenge
    `c̄`; round 1 **programs** `H₂(R, Y, m) := c̄ / λₕ` instead of sampling it.
  * `simImpl`, the simulator of Algorithm 4: preprocessing publishes `D = z̄ • g - c̄ • Yₕ` for
    uniform `z̄, c̄`; round 1 programs `H₂(R, Y, m) := c̄ / λₕ`; round 2 answers `z̄ + e ρₕ`. It
    never
    reads the honest secret share.

  **Discrete logarithms.** To compute `R` at round 1 the simulator needs the corrupted
  participants' `ρₗ = aₗ + bₗ · H_ρ(m, B)`. KG20's simulator extracts `aₗ, bₗ` by rewinding the
  forger during preprocessing. Here, at this stage, they are the discrete logarithms of `Aₗ, Bₗ`
  (`IsGenerator.dlog`); R4 replaces them by extraction.

  Checked claims: none (definitions only).
-/

open OracleComp OracleSpec

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)

/-- Every participant's `ρ` in a session with binding hash `hρ`: the honest one from its secrets,
the corrupted ones from the discrete logarithms of their VRF key commitments. -/
noncomputable def magicRho (sl : Slot d F G) (hρ : F) : Fin (d + 1) → F := fun i =>
  if i = h then sl.sec.a + sl.sec.b * hρ
  else hg.dlog (sl.pub i).A + hg.dlog (sl.pub i).B * hρ

/-- Ghost bookkeeping of one signing session: its point `H₂(R, Y, m)` and whether it was unused
at round 1 (so that the analysis games program it). -/
structure GhostSess (d π : ℕ) (F G Ctx M : Type) where
  /-- The session point. -/
  pt : HDom d π F G Ctx M
  /-- The point was unused at round 1. -/
  prog : Bool

/-- Ghost bookkeeping: one record per signing session, and the collision flag. -/
structure Ghost (d π : ℕ) (F G Ctx M : Type) where
  /-- The sessions' records, in order. -/
  ses : List (GhostSess d π F G Ctx M)
  /-- A programming collision happened. -/
  bad : Bool

/-- No sessions, no collision. -/
def Ghost.init : Ghost d π F G Ctx M := ⟨[], false⟩

/-- The analysis games' state: the game state and the ghost bookkeeping. -/
abbrev XState (d π : ℕ) (F G Ctx M : Type) := GState d π F G Ctx M × Ghost d π F G Ctx M

/-- A programming collision at the point `x`: it is already cached, or it is the point of an
earlier programmed session. -/
def Collides (c : (HSpec d π F G Ctx M).QueryCache) (gh : Ghost d π F G Ctx M)
    (x : HDom d π F G Ctx M) : Prop :=
  (c x).isSome ∨ ∃ g ∈ gh.ses, g.prog = true ∧ g.pt = x

instance (c : (HSpec d π F G Ctx M).QueryCache) (gh : Ghost d π F G Ctx M)
    (x : HDom d π F G Ctx M) : Decidable (Collides c gh x) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The session point of a session on tuple `sl` with binding hash `hρ`, message `m`, key `Y`. -/
noncomputable def sessPt (Y : G) (m : M) (sl : Slot d F G) (hρ : F) : HDom d π F G Ctx M :=
  .two (groupCommit sl.pub (magicRho S h hg sl hρ)) Y m

/-- The ghost update after a signing round 1 on `m` from state `st` to `st'`. -/
noncomputable def ghostSign1Aux (m : M) (st st' : GState d π F G Ctx M)
    (gh : Ghost d π F G Ctx M) : Ghost d π F G Ctx M :=
  if st.2.ready then
    match st.2.slots[st.2.next]?, st'.2.sessions.getLast? with
    | some sl, some ss =>
      let x := sessPt S h hg st.2.Y m sl ss.hρ
      let col := decide (Collides st'.1 gh x)
      ⟨gh.ses ++ [⟨x, !col⟩], gh.bad || col⟩
    | _, _ => gh
  else gh

/-- The passive ghost update: only signing round 1 records anything. -/
noncomputable def ghostAux : (t : (Spec d π F G Ctx M).Domain) → GState d π F G Ctx M →
    (Spec d π F G Ctx M).Range t → GState d π F G Ctx M → Ghost d π F G Ctx M →
    Ghost d π F G Ctx M
  | .inr (.sign1 m), st, _, st', gh => ghostSign1Aux S h hg m st st' gh
  | _, _, _, _, gh => gh

/-- **The real game with ghost bookkeeping**: a passive extension of the real handler. -/
noncomputable def ghostImpl :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  (gameImpl (realProg S h)).extendState (ghostAux S h hg)

/-- Signing round 1 with bookkeeping, parametrized by what to do at an unused session point
(`act`: query it, or program it). -/
noncomputable def sign1With
    (act : (HSpec d π F G Ctx M).QueryCache → Slot d F G → HDom d π F G Ctx M →
      ProbComp (HSpec d π F G Ctx M).QueryCache)
    (m : M) : StateT (XState d π F G Ctx M) ProbComp (Option F) := fun st =>
  if st.1.2.ready then
    match st.1.2.slots[st.1.2.next]? with
    | none => pure (none, st)
    | some sl => do
      let z ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
        (.rho m (commitList sl.pub))).run st.1.1
      let x := sessPt S h hg st.1.2.Y m sl z.1
      let col := decide (Collides z.2 st.2 x)
      let c ← if col then pure z.2 else act z.2 sl x
      pure (some (sl.sec.a + sl.sec.b * z.1), ((c, { st.1.2 with
        next := st.1.2.next + 1
        sessions := st.1.2.sessions ++ [⟨m, st.1.2.next, z.1, true⟩]
        signed := m :: st.1.2.signed }), ⟨st.2.ses ++ [⟨x, !col⟩], st.2.bad || col⟩))
  else pure (none, st)

/-- Query the unused session point early. -/
noncomputable def earlySign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F) :=
  sign1With S h hg (fun c _ x => Prod.snd <$>
    ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M)) x).run c)

/-- Program the unused session point to `c̄ / λₕ`. -/
noncomputable def progSign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F) :=
  sign1With S h hg (fun c sl x => pure (c.cacheQuery x (sl.sec.cbar / lam S h)))

/-- Preprocessing round 1 sampling also the effective challenges `c̄` (analysis only). -/
def cbarPrep1Prog (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M) := do
  let r ← samp (Fin π → F × F × F × F)
  let cb ← samp (Fin π → F)
  let k ← samp (Fin π → F × F)
  let sec : Fin π → NonceSecrets F :=
    fun j => ⟨(r j).1, (r j).2.1, (r j).2.2.1, (r j).2.2.2, 0, cb j⟩
  let hpub : Fin π → PubTuple G := fun j => (sec j).pub S.g
  let Kh ← ro (.three (batchK S hpub k))
  pure (Kh, { s with pend := some ⟨sec, k, hpub, fun _ => Kh, 0⟩ })

/-- The simulator's preprocessing round 1 (Algorithm 4, lines 13–17): `z̄, c̄` uniform and
`D = z̄ • g - c̄ • Yₕ`; `e, a, b` and the proof nonces honest. -/
def simPrep1Prog (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M) := do
  let r ← samp (Fin π → F × F × F × F)
  let cb ← samp (Fin π → F)
  let k ← samp (Fin π → F × F)
  let sec : Fin π → NonceSecrets F :=
    fun j => ⟨0, (r j).2.1, (r j).2.2.1, (r j).2.2.2, (r j).1, cb j⟩
  let hpub : Fin π → PubTuple G := fun j =>
    ⟨(r j).1 • S.g - cb j • s.Yh, (sec j).e • S.g, (sec j).a • S.g, (sec j).b • S.g⟩
  let Kh ← ro (.three (batchK S hpub k))
  pure (Kh, { s with pend := some ⟨sec, k, hpub, fun _ => Kh, 0⟩ })

/-- The simulator's signing round 2 (Algorithm 4, line 31): `zₕ = z̄ + e ρₕ`. -/
def simSign2Prog (sid : ℕ) (ρ : Fin (d + 1) → F) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M) :=
  match sessionSlot s sid with
  | none => pure (none, s)
  | some (ss, sl) =>
    if ss.isOpen then
      let ρh := sl.sec.a + sl.sec.b * ss.hρ
      if decide (∀ l, l ≠ h → RhoOk S.g (sl.pub l) ss.hρ (ρ l)) then do
        let _ ← ro (.two (groupCommit sl.pub (Function.update ρ h ρh)) s.Y ss.m)
        pure (some (sl.sec.zbar + sl.sec.e * ρh), closeSession s sid ss)
      else pure (none, closeSession s sid ss)
    else pure (none, s)

/-- An analysis-game handler: the game handler of the honest programs `prog`, with the ghost
bookkeeping left unchanged, and signing round 1 replaced by `sign1`. -/
noncomputable def hybridImpl
    (prog : (x : GQuery d π F G M) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M))
    (sign1 : M → StateT (XState d π F G Ctx M) ProbComp (Option F)) :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.sign1 m) => sign1 m
  | t => fun st => do
    let z ← (gameImpl prog t).run st.1
    pure (z.1, (z.2, st.2))

/-- The honest programs with preprocessing round 1 and signing round 2 replaced. -/
noncomputable def progWith
    (prep1 : HState d π F G M → OracleComp (RSpec d π F G Ctx M) (F × HState d π F G M))
    (sign2 : ℕ → (Fin (d + 1) → F) → HState d π F G M →
      OracleComp (RSpec d π F G Ctx M) (Option F × HState d π F G M))
    (x : GQuery d π F G M) (s : HState d π F G M) :
    OracleComp (RSpec d π F G Ctx M) (GQuery.Range x × HState d π F G M) :=
  match x with
  | .prep1 => if s.ready then prep1 s else pure ((0 : F), s)
  | .sign2 sid ρ => if s.ready then sign2 sid ρ s else pure (none, s)
  | x => realProg S h x s

/-- The game with early queries at unused session points. -/
noncomputable def earlyImpl :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  hybridImpl (realProg S h) (earlySign1 S h hg)

/-- The game with pre-sampled effective challenges, programmed at round 1. -/
noncomputable def cbarImpl :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  hybridImpl (progWith S h (cbarPrep1Prog S) (sign2Prog S h)) (progSign1 S h hg)

/-- **The signing simulator** (KG20 Algorithm 4, signing part): the honest participant's
preprocessing and signing never read its secret share. KeyGen is still the real one. -/
noncomputable def simImpl :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  hybridImpl (progWith S h (simPrep1Prog S) (simSign2Prog S h)) (progSign1 S h hg)

end Frost.ROM.Interactive
