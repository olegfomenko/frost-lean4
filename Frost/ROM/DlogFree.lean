import Frost.ROM.DLFinal
import Frost.ROM.CDHMain

/-!
  # The reductions never compute a discrete logarithm (R6)

  The signing simulator `simImpl` (and its mirrored version `simImplB`) answers signing round 1
  with `progSign1`/`sign1PB`, whose session point `sessPt` reads the corrupted participants' `ρ`
  through `magicRho`, i.e. through the non-constructive discrete logarithm `IsGenerator.dlog`.
  Both named reductions of Theorem 1 mention these handlers: the DL adversary's body `bodyB`
  through `extImplWB`, and the CDH adversary `cdhAdv` through `implB → extImplW → simPImpl`.
  This module shows that the `dlog` branch is **dead** in both reductions: replacing the signing
  round 1 handler of the simulator by one that does not take the generator hypothesis at all
  (`simImpl0`, `simImplB0`, answering `none`) does not change the reductions.

  * `simulateQ_congr_of_isQueryBoundP`: two handlers that agree off a set `P` of queries give the
    same simulation of every computation that never queries `P` (any monad).
  * `isQueryBoundP_kgSeg_sign1`, `isQueryBoundP_prepSeg_sign1`: the KeyGen block and the
    preprocessing blocks never issue signing round 1.
  * `simImpl_eq_simImpl0`, `simImplB_eq_simImplB0`: the handlers agree off signing round 1;
    `simulateQ_simImpl_kgSeg`, `simulateQ_simImpl_prepSeg`, `simulateQ_simImplB_kgSeg`,
    `simulateQ_simImplB_prepSeg`: they give the same block runs.
  * `simPImpl_eq_simPImpl0`: the same for the block-form simulator, off signing round 1.
  * **DL path**: `extImplWB_eq_extImplWB0` and `bodyB_eq_bodyB0` — the DL reduction's game and
    body are equal to `extImplWB0`/`bodyB0`, which are built only from `simImplB0` (and the
    extraction steps `extKGB`, `extPrep0B`, `sign1PB` at the extracted-keys point `sessPtK`).
  * **CDH path**: `extImplW_eq_extImplW0`, `implB_eq_implB0` and `cdhAdv_eq_cdhAdv0` — the CDH
    reduction's game and adversary are equal to `extImplW0`/`implB0`/`cdhAdv0`, built only from
    `simPImpl0` (hence `simImpl0`) and the extraction steps `extKGW`, `extPrep0`, `extPrepU`,
    `sign1K`, `enterGen`.

  None of the definitions `simImpl0`, `simImplB0`, `simPImpl0`, `extImplW0`, `extImplWB0`,
  `implB0`, `bodyB0`, `cdhAdv0` takes the hypothesis `hg : IsGenerator F S.g`, and neither do the
  extraction steps they use; `IsGenerator.dlog` needs such a hypothesis, so it is not reachable
  from them. The ghost bookkeeping `ghostSign1Aux` (which also reads `sessPt`) belongs to
  `ghostImpl` only, which neither reduction mentions.
-/

open OracleComp OracleSpec

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

/-! ## Handlers that agree off the queries a computation never makes -/

/-- **Handlers agreeing off `P` simulate `P`-free computations alike.** If `impl₁` and `impl₂`
agree on every query outside `P`, and `oa` never queries `P`, then simulating `oa` with either
handler gives the same computation (in any lawful monad). -/
theorem simulateQ_congr_of_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {m : Type → Type _}
    [Monad m] [LawfulMonad m] (impl₁ impl₂ : QueryImpl spec m) (P : ι → Prop) [DecidablePred P]
    (h : ∀ t, ¬P t → impl₁ t = impl₂ t) {α : Type} (oa : OracleComp spec α)
    (hoa : oa.IsQueryBoundP P 0) : simulateQ impl₁ oa = simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬P t := by
      rcases hoa.1 with h' | h'
      · exact h'
      · omega
    simp only [simulateQ_bind, simulateQ_spec_query, h t ht]
    congr 1; funext u
    exact ih u (by simpa [ht] using hoa.2 u)

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (hg : IsGenerator F S.g)
  (A : Forger d π F G Ctx M)

/-! ## Signing round 1 queries -/

/-- Signing round 1, as a query of the composed run. -/
def IsSign1 : (Spec d π F G Ctx M).Domain → Prop
  | .inr (.sign1 _) => True
  | _ => False

instance : DecidablePred (IsSign1 (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) :=
  fun t => by
    rcases t with _ | q
    · exact isFalse id
    · cases q <;> simp only [IsSign1] <;> infer_instance

/-- Signing round 1, as a query of the block form. -/
def IsSign1B : (SpecB d π F G Ctx M A.St).Domain → Prop
  | .inr (.inl (.sign1 _)) => True
  | _ => False

instance : DecidablePred (IsSign1B (A := A)) := fun t => by
  rcases t with _ | q | _
  · exact isFalse id
  · cases q <;> simp only [IsSign1B] <;> infer_instance
  · exact isFalse id

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- **The KeyGen block never issues signing round 1.** -/
theorem isQueryBoundP_kgSeg_sign1 :
    A.kgSeg.IsQueryBoundP (IsSign1 (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M))
      0 := by
  classical
  unfold Forger.kgSeg
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsSign1]))
    fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftH _ _ (by simp [IsSign1])) fun _ _ =>
        (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsSign1]))
          fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono (by omega)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- **A preprocessing block never issues signing round 1.** -/
theorem isQueryBoundP_prepSeg_sign1 (σ : A.St) :
    (A.prepSeg σ).IsQueryBoundP
      (IsSign1 (d := d) (π := π) (F := F) (G := G) (Ctx := Ctx) (M := M)) 0 := by
  classical
  unfold Forger.prepSeg
  refine (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsSign1]))
    fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftH _ _ (by simp [IsSign1])) fun _ _ =>
      (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsSign1]))
        fun _ _ => (isQueryBoundP_bind (n := 0) (m := 0)
          (isQueryBoundP_liftH _ _ (by simp [IsSign1])) fun _ _ =>
          (isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_gq _ _ (by simp [IsSign1]))
            fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)).mono (by omega)).mono
              (by omega)).mono (by omega)).mono (by omega)

/-! ## The simulator without the discrete-logarithm branch -/

/-- **The signing simulator without discrete logarithms**: `simImpl` with signing round 1
answering `none` (it does not take the generator hypothesis). -/
noncomputable def simImpl0 :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) ProbComp) :=
  hybridImpl (progWith S h (simPrep1Prog S) (simSign2Prog S h)) (fun _ st => pure (none, st))

/-- **The mirrored simulator without discrete logarithms**: `simImplB` with signing round 1
answering `none`. -/
noncomputable def simImplB0 :
    QueryImpl (Spec d π F G Ctx M) (StateT (XState d π F G Ctx M) (MB d π F G Ctx M)) :=
  hybridImplB (progWith S h (simPrep1Prog S) (simSign2Prog S h)) (fun _ st => pure (none, st))

/-- `simImpl` and `simImpl0` agree on every query but signing round 1. -/
theorem simImpl_eq_simImpl0 (t : (Spec d π F G Ctx M).Domain) (ht : ¬IsSign1 t) :
    simImpl S h hg t = simImpl0 S h t := by
  rcases t with x | q
  · rfl
  · cases q <;> first | exact absurd trivial ht | rfl

/-- `simImplB` and `simImplB0` agree on every query but signing round 1. -/
theorem simImplB_eq_simImplB0 (t : (Spec d π F G Ctx M).Domain) (ht : ¬IsSign1 t) :
    simImplB S h hg t = simImplB0 S h t := by
  rcases t with x | q
  · rfl
  · cases q <;> first | exact absurd trivial ht | rfl

/-- **The KeyGen block run by the simulator never reaches the `dlog` branch.** -/
theorem simulateQ_simImpl_kgSeg :
    simulateQ (simImpl S h hg) A.kgSeg = simulateQ (simImpl0 S h) A.kgSeg :=
  simulateQ_congr_of_isQueryBoundP _ _ IsSign1 (simImpl_eq_simImpl0 S h hg) _
    (isQueryBoundP_kgSeg_sign1 A)

/-- **A preprocessing block run by the simulator never reaches the `dlog` branch.** -/
theorem simulateQ_simImpl_prepSeg (σ : A.St) :
    simulateQ (simImpl S h hg) (A.prepSeg σ) = simulateQ (simImpl0 S h) (A.prepSeg σ) :=
  simulateQ_congr_of_isQueryBoundP _ _ IsSign1 (simImpl_eq_simImpl0 S h hg) _
    (isQueryBoundP_prepSeg_sign1 A σ)

/-- **The KeyGen block run by the mirrored simulator never reaches the `dlog` branch.** -/
theorem simulateQ_simImplB_kgSeg :
    simulateQ (simImplB S h hg) A.kgSeg = simulateQ (simImplB0 S h) A.kgSeg :=
  simulateQ_congr_of_isQueryBoundP _ _ IsSign1 (simImplB_eq_simImplB0 S h hg) _
    (isQueryBoundP_kgSeg_sign1 A)

/-- **A preprocessing block run by the mirrored simulator never reaches the `dlog` branch.** -/
theorem simulateQ_simImplB_prepSeg (σ : A.St) :
    simulateQ (simImplB S h hg) (A.prepSeg σ) = simulateQ (simImplB0 S h) (A.prepSeg σ) :=
  simulateQ_congr_of_isQueryBoundP _ _ IsSign1 (simImplB_eq_simImplB0 S h hg) _
    (isQueryBoundP_prepSeg_sign1 A σ)

/-- **The block-form simulator without discrete logarithms**: `simPImpl` built on `simImpl0`. -/
noncomputable def simPImpl0 :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (PState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.2.ready then progBlock S h A σ st
    else (liftAux (blockImpl A (simImpl0 S h) (.inr (.inr (.prep σ))))).run st
  | t => liftAux (blockImpl A (simImpl0 S h) t)

/-- `simPImpl` and `simPImpl0` agree on every query but signing round 1. -/
theorem simPImpl_eq_simPImpl0 (t : (SpecB d π F G Ctx M A.St).Domain) (ht : ¬IsSign1B A t) :
    simPImpl S h hg A t = simPImpl0 S h A t := by
  rcases t with x | q | (_ | σ)
  · rfl
  · cases q <;> first | exact absurd trivial ht | rfl
  · change liftAux (simulateQ (simImpl S h hg) A.kgSeg) =
      liftAux (simulateQ (simImpl0 S h) A.kgSeg)
    rw [simulateQ_simImpl_kgSeg]
  · funext st
    change (if st.1.1.2.ready then progBlock S h A σ st
        else (liftAux (simulateQ (simImpl S h hg) (A.prepSeg σ))).run st) =
      (if st.1.1.2.ready then progBlock S h A σ st
        else (liftAux (simulateQ (simImpl0 S h) (A.prepSeg σ))).run st)
    rw [simulateQ_simImpl_prepSeg]

/-! ## The DL reduction -/

section DL

variable [Inhabited F] (Q N : ℕ)

/-- **The DL reduction's game without discrete logarithms**: `extImplWB` built on `simImplB0`. -/
noncomputable def extImplWB0 (pk : G) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) (MB d π F G Ctx M)) :=
  fun t => match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExtB (liftAuxB (simulateQ (simImplB0 S h) A.kgSeg))).run st
    else extKGB S h A Q N pk st
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrep0B S h A Q N σ st
    else (liftExtB (liftAuxB (simulateQ (simImplB0 S h) (A.prepSeg σ)))).run st
  | .inr (.inl (.sign1 m)) => fun st => do
    let w ← (sign1PB S h (fun Y m sl hρ => sessPtK (π := π) (Ctx := Ctx) h Y m (nextKeys st) sl hρ)
      m).run st.1.1
    pure (w.1, ((w.2, ⟨st.1.2.badP, st.1.2.steps + 1⟩), st.2))
  | .inr (.inl q) => if Standalone q then failExtB (liftExtB (liftAuxB (simImplB0 S h (.inr q))))
    else liftExtB (liftAuxB (simImplB0 S h (.inr q)))
  | .inl x => liftExtB (liftAuxB (simImplB0 S h (.inl x)))

/-- **The DL reduction's game is `dlog`-free**: `extImplWB` equals `extImplWB0`. -/
theorem extImplWB_eq_extImplWB0 (pk : G) :
    extImplWB S h hg A Q N pk = extImplWB0 S h A Q N pk := by
  funext t
  rcases t with x | q | (_ | σ)
  · rfl
  · cases q <;> rfl
  · funext st
    change (if st.1.1.1.2.ready then
        (liftExtB (liftAuxB (simulateQ (simImplB S h hg) A.kgSeg))).run st
        else extKGB S h A Q N pk st) =
      (if st.1.1.1.2.ready then
        (liftExtB (liftAuxB (simulateQ (simImplB0 S h) A.kgSeg))).run st
        else extKGB S h A Q N pk st)
    rw [simulateQ_simImplB_kgSeg]
  · funext st
    change (if st.1.1.1.2.ready then extPrep0B S h A Q N σ st
        else (liftExtB (liftAuxB (simulateQ (simImplB S h hg) (A.prepSeg σ)))).run st) =
      (if st.1.1.1.2.ready then extPrep0B S h A Q N σ st
        else (liftExtB (liftAuxB (simulateQ (simImplB0 S h) (A.prepSeg σ)))).run st)
    rw [simulateQ_simImplB_prepSeg]

/-- **The DL reduction's body without discrete logarithms.** -/
noncomputable def bodyB0 (pk : G) : MB d π F G Ctx M (HDom d π F G Ctx M × (G × F)) := do
  let q ← (simulateQ (extImplWB0 S h A Q N pk) A.toCompF).run EState.init
  convB h q.1 q.2

/-- **The DL reduction is `dlog`-free**: `bodyB` (the body of the DL adversary of Theorem 1)
equals `bodyB0`, which does not take the generator hypothesis. -/
theorem bodyB_eq_bodyB0 (pk : G) : bodyB S h hg A Q N pk = bodyB0 S h A Q N pk := by
  simp only [bodyB, bodyB0, extImplWB_eq_extImplWB0]

end DL

/-! ## The CDH reduction -/

section CDH

variable [Inhabited F] (Q N : ℕ)

/-- **The `ω`-game without discrete logarithms**: `extImplW` (with its layers `extImplK0`,
`extImplK`, `extImpl` unfolded) built on `simPImpl0`. -/
noncomputable def extImplW0 :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M) ProbComp) := fun t =>
  match t with
  | .inr (.inr .kg) => fun st =>
    if st.1.1.1.2.ready then (liftExt (simPImpl0 S h A (.inr (.inr .kg)))).run st
    else extKGW S h A Q N st
  | .inr (.inr (.prep σ)) => fun st =>
    if st.1.1.1.2.ready then extPrep0 S h A Q N σ st
    else (liftExt (simPImpl0 S h A (.inr (.inr (.prep σ))))).run st
  | .inr (.inl (.sign1 m)) => fun st => do
    let w ← (sign1K S h (nextKeys st) m).run st.1.1
    pure (w.1, ((w.2, ⟨st.1.2.badP, st.1.2.steps + 1⟩), st.2))
  | .inr (.inl q) => if Standalone q then failExt (liftExt (simPImpl0 S h A (.inr (.inl q))))
    else liftExt (simPImpl0 S h A (.inr (.inl q)))
  | .inl x => liftExt (simPImpl0 S h A (.inl x))

/-- **The `ω`-game is `dlog`-free**: `extImplW` equals `extImplW0`. -/
theorem extImplW_eq_extImplW0 : extImplW S h hg A Q N = extImplW0 S h A Q N := by
  funext t
  rcases t with x | q | (_ | σ)
  · rfl
  · cases q <;> rfl
  · funext st
    change (if st.1.1.1.2.ready then (liftExt (simPImpl S h hg A (.inr (.inr .kg)))).run st
        else extKGW S h A Q N st) =
      (if st.1.1.1.2.ready then (liftExt (simPImpl0 S h A (.inr (.inr .kg)))).run st
        else extKGW S h A Q N st)
    rw [simPImpl_eq_simPImpl0 S h hg A _ id]
  · funext st
    change (if st.1.1.1.2.ready then extPrep0 S h A Q N σ st
        else (liftExt (simPImpl S h hg A (.inr (.inr (.prep σ))))).run st) =
      (if st.1.1.1.2.ready then extPrep0 S h A Q N σ st
        else (liftExt (simPImpl0 S h A (.inr (.inr (.prep σ))))).run st)
    rw [simPImpl_eq_simPImpl0 S h hg A _ id]

/-- **The CDH reduction's game without discrete logarithms**: `implB` built on `extImplW0`. -/
noncomputable def implB0 (U V : G) (k : ℕ) :
    QueryImpl (SpecB d π F G Ctx M A.St) (StateT (EState d π F G Ctx M × Rec G) ProbComp) :=
  fun t => match t with
  | .inr (.inr (.prep σ)) => fun s =>
    if s.1.1.1.1.2.ready then (fun z => (z.1, (z.2, s.2))) <$> extPrepU S h A Q N U V k σ s.1
    else (liftR (extImplW0 S h A Q N (.inr (.inr (.prep σ))))).run s
  | .inr (.inl (.sign1 m)) => fun s =>
    if EnterCond k s then enterGen S h k U id m s
    else (liftR (extImplW0 S h A Q N (.inr (.inl (.sign1 m))))).run s
  | t => liftR (extImplW0 S h A Q N t)

/-- **The CDH reduction's game is `dlog`-free**: `implB` equals `implB0`. -/
theorem implB_eq_implB0 (U V : G) (k : ℕ) :
    implB S h hg A Q N U V k = implB0 S h A Q N U V k := by
  funext t
  rcases t with x | q | (_ | σ)
  · simp only [implB, implB0, extImplW_eq_extImplW0]
  · cases q <;> simp only [implB, implB0, extImplW_eq_extImplW0]
  · simp only [implB, implB0, extImplW_eq_extImplW0]
  · simp only [implB, implB0, extImplW_eq_extImplW0]

/-- **The CDH adversary without discrete logarithms.** -/
noncomputable def cdhAdv0 (qA k : ℕ) : DiffieHellman.CDHAdversary F G := fun _ U V => do
  let z ← (simulateQ (implB0 S h A Q N U V k) A.toCompB).run (EState.init, none)
  let i ← ($ᵗ (Fin (Lcap A (d := d) qA + 1)) : ProbComp _)
  pure ((z.2.2.getD []).getD i 0)

/-- **The CDH reduction is `dlog`-free**: `cdhAdv` (the CDH adversary of Theorem 1) equals
`cdhAdv0`, which does not take the generator hypothesis. -/
theorem cdhAdv_eq_cdhAdv0 (qA k : ℕ) : cdhAdv S h hg A Q N qA k = cdhAdv0 S h A Q N qA k := by
  funext g U V
  simp only [cdhAdv, cdhAdv0, implB_eq_implB0]

end CDH

end Frost.ROM.Interactive
