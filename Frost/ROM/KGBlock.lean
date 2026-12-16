import Frost.ROM.PrepBlock

/-!
  # The KeyGen block as one random-oracle computation (R4)

  In the simulator's game, the KeyGen block (honest round 1, the forger's round 1, the honest
  verification) is the honest sampling and proof query, then a lazy run of `kgComp` (the forger's
  round 1 and the verification queries), then the honest update (`simImpl_kgSeg_run`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)
  (hg : IsGenerator F S.g)

/-- The honest broadcast of KeyGen round 1 from the polynomial, the proof nonce and challenge. -/
def kgMsg (a : Fin (d + 1) → F) (k c : F) : Round1Msg (d + 1) F G :=
  ⟨commit S.g a, ⟨k • S.g, k + a 0 * c⟩⟩

/-- The honest state after round 1. -/
def kgHs (hs : HState d π F G M) (a : Fin (d + 1) → F) (msg : Round1Msg (d + 1) F G) :
    HState d π F G M :=
  { hs with coeffs := a, bcast := fun _ => msg }

/-- The honest shares released after an accepted round 1. -/
def kgSh (hs : HState d π F G M) (r : KGRes A) : Option (Fin (d + 1) → F) :=
  if r.2.2 then some fun j => if j = h then 0 else evalCoeffs hs.coeffs (S.pt j) else none

/-- The honest state after the verification. -/
def kgUpd (hs : HState d π F G M) (r : KGRes A) : HState d π F G M :=
  if r.2.2 then { hs with bcast := Function.update r.2.1 h (hs.bcast h) } else hs

/-- The honest verification as a stateful random-oracle computation. -/
def kgVfyS (bc : Fin (d + 1) → Round1Msg (d + 1) F G) :
    StateT (HSpec d π F G Ctx M).QueryCache ProbComp Bool :=
  (others h).allM fun l => do
    let c ← (OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
      (kgPt (π := π) (M := M) S bc l)
    pure (decide (kgOk S bc l c))

theorem simulateQ_lazyP_kgVerify (bc : Fin (d + 1) → Round1Msg (d + 1) F G) :
    simulateQ lazyP (kgVerify (π := π) (Ctx := Ctx) (M := M) S h bc) = kgVfyS S h bc := by
  rw [kgVerify, simulateQ_allM, kgVfyS]
  congr 1

theorem List.allM_congr' {m : Type → Type} [Monad m] {β : Type} {f g : β → m Bool} :
    ∀ {L : List β}, (∀ x ∈ L, f x = g x) → L.allM f = L.allM g
  | [], _ => rfl
  | x :: L, hfg => by
    simp only [List.allM]
    rw [hfg x (by simp)]
    congr 1; funext b
    cases b
    · rfl
    · exact List.allM_congr' fun y hy => hfg y (by simp [hy])

theorem mem_others {l : Fin (d + 1)} (hl : l ∈ others h) : l ≠ h := by
  simp only [others, ne_eq, decide_not, List.mem_filter, List.mem_finRange, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, true_and] at hl
  exact hl

theorem simulateQ_romImpl_kg2 (bc : Fin (d + 1) → Round1Msg (d + 1) F G)
    (b : Round1Msg (d + 1) F G) :
    simulateQ (OracleSpec.romImpl (HSpec d π F G Ctx M)) ((others h).allM fun l => do
      let c ← ro (π := π) (Ctx := Ctx) (M := M) (.kg l S.ctx
        ((Function.update bc h b l).commitment 0) (Function.update bc h b l).proof.commitment)
      pure (decide ((Function.update bc h b l).proof.response • S.g =
        (Function.update bc h b l).proof.commitment + c •
          (Function.update bc h b l).commitment 0))) = kgVfyS S h bc := by
  rw [simulateQ_allM, kgVfyS]
  refine List.allM_congr' fun l hl => ?_
  have hlh := mem_others h hl
  simp only [Function.update_of_ne hlh, simulateQ_bind, simulateQ_romImpl_ro, simulateQ_pure]
  rfl

/-- **The simulator's KeyGen block, factored** (before KeyGen has finished). -/
theorem simImpl_kgSeg_run (st : XState d π F G Ctx M) (hr : st.1.2.ready = false) :
    (simulateQ (simImpl S h hg) A.kgSeg).run st = (do
      let a ← $ᵗ (Fin (d + 1) → F)
      let k ← $ᵗ F
      let zc ← ((OracleSpec.randomOracle (spec := HSpec d π F G Ctx M))
        (.kg h S.ctx (a 0 • S.g) (k • S.g))).run st.1.1
      let z ← (simulateQ lazyP (kgComp S h A (kgMsg S a k zc.1))).run zc.2
      pure ((z.1.1, kgSh S h A (kgHs st.1.2 a (kgMsg S a k zc.1)) z.1),
        ((z.2, kgUpd h A (kgHs st.1.2 a (kgMsg S a k zc.1)) z.1), st.2))) := by
  simp only [Forger.kgSeg, simulateQ_bind, StateT.run_bind]
  rw [simImpl_gq_run S h hg _ (by simp)]
  simp only [progStep, progWith, realProg, hr, Bool.false_eq_true, ite_false, kg1Prog,
    simulateQ_bind, StateT.run_bind, run_samp, bind_assoc, bind_map_left, pure_bind,
    simulateQ_romImpl_ro, simulateQ_pure, StateT.run_pure]
  refine bind_congr (m := ProbComp) fun a => bind_congr (m := ProbComp) fun k => ?_
  refine bind_congr (m := ProbComp) fun zc => ?_
  simp only [kgComp, simulateQ_bind, StateT.run_bind, simulateQ_lazyP_bstage, simImpl_liftH_run,
    bind_assoc, pure_bind, simulateQ_lazyP_kgVerify, simulateQ_pure, StateT.run_pure]
  refine bind_congr (m := ProbComp) fun w => ?_
  rw [simImpl_gq_run S h hg _ (by simp)]
  simp only [progStep, progWith, realProg, Bool.false_eq_true, ite_false, kg2Prog,
    simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_romImpl_kg2]
  refine bind_congr (m := ProbComp) fun x => ?_
  obtain ⟨⟨c, hs⟩, gh⟩ := st
  cases hs
  simp only at hr
  subst hr
  cases hx : x.1 <;> simp [kgSh, kgUpd, kgHs, kgMsg]

end Frost.ROM.Interactive
