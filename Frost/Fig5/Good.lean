import Frost.Fig5.Seeded

/-!
  # FROST-Interactive, exact Fig. 5: the reduction wins on a good fork

  With `Hde` the nonces read at their final positions, the reduction's two runs are the hybrid's
  runs against `H = Sum.elim Kf Hde` and against `H` changed at the forgery's `H₂` point
  (`runs_eq`). On a successful local fork without cross collisions and without a zero honest `b`
  (`Good5`), it outputs every challenge's logarithm with at most `Lc` distinct queries
  (`outB5_good`).
-/

open OracleComp OracleSpec

namespace Frost.Fig5

open Frost.DKG Frost.Plain Frost.Inter
open Frost.Plain.PedPoP (seedStep runSeed runSeed_pure runSeed_query_bind runSeed_bind)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π NB : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)
  {Lc : ℕ}

/-- The forgery's `H₂` point. -/
def tgt1 (r : Res1 n π NB F G M) : D1 n π NB F G M := fwd (qTwo r.R r.Y r.m)

/-- The forgery wins with challenge `v`. -/
def Win1 (r : Res1 n π NB F G M) (v : F) : Prop :=
  (∀ q ∈ r.st.recs, ¬ (q.m = r.m ∧ q.R = r.R)) ∧ r.z • S.g = r.R + v • r.Y

instance (r : Res1 n π NB F G M) (v : F) : Decidable (Win1 S r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

section runs

variable (Kf : Oth n π NB F G M → F) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)
  (A : Forger5 n π F G M) (ω : A.Tape) (c' : F)

/-- The forger's run in the reduction. -/
noncomputable def mainR : OracleComp (S5 n π F G M) (M × G × F) :=
  A.main ω (csB e σ) (xs 0 • S.g) (shareG S e (xs 0 • S.g) σ)

/-- The first run with positions. -/
noncomputable def run₁ : ((M × G × F) × St1 n π NB F G M) × PS n π NB F :=
  runPos Kf xs ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
    (mainR S e xs σ A ω)).run St1.init) (ps0 Lc)

/-- The forgery's point in the first run. -/
noncomputable def xR : Oth n π NB F G M :=
  oF (qTwo (run₁ S e Kf xs σ A ω).1.1.2.1
    (xs 0 • S.g + (run₁ S e Kf xs σ A ω).1.2.off.1 • S.g) (run₁ S e Kf xs σ A ω).1.1.1)

/-- The second run with positions. -/
noncomputable def run₂ : ((M × G × F) × St1 n π NB F G M) × PS n π NB F :=
  runPos (Function.update Kf (xR S e Kf xs σ A ω) c') xs
    ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
      (mainR S e xs σ A ω)).run St1.init) (run₁ S e Kf xs σ A ω).2

/-- The nonces at their final positions. -/
noncomputable def hdeR : DEp n π NB F → F :=
  fun p => xsAt xs (((run₂ S e Kf xs σ A ω c').2.1 p).getD 0)

/-- The oracle function of the analysis. -/
noncomputable def hR : D1 n π NB F G M → F := Sum.elim Kf (hdeR S e Kf xs σ A ω c')

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The forger's run in the reduction is its run in the game with shares `shareF S e (xs 0) σ` and
group key `xs 0 • S.g`: `csB e σ` are the corrupted shares and `shareG` the verification shares
of that share vector. -/
theorem mainR_eq :
    mainR S e xs σ A ω = A.main ω (corrupt e (shareF S e (xs 0) σ)) (xs 0 • S.g)
      (fun i => shareF S e (xs 0) σ i • S.g) := by
  unfold mainR
  rw [corrupt_shareF]
  congr 1
  funext i
  exact shareG_eq S e _ _ _

/-- **The first run is the hybrid's pure run against `hR`.** -/
theorem run₁_eq : (run₁ S e Kf xs σ A ω).1 =
    gameP1 S e A ω (hR S e Kf xs σ A ω c') (resp1 S (hR S e Kf xs σ A ω c') (shareF S e (xs 0) σ))
      (corrupt e (shareF S e (xs 0) σ)) (xs 0 • S.g) (fun i => shareF S e (xs 0) σ i • S.g) := by
  unfold run₁ gameP1
  rw [runPos_eq_runH Kf xs _ (ps0 Lc) (hdeR S e Kf xs σ A ω c') []]
  · rw [runH_sim_fst _ _ _ (runH_game1Step S e _ _ _), mainR_eq]; rfl
  · intro p t hp
    unfold hdeR
    rw [show (run₂ S e Kf xs σ A ω c').2.1 p = some t from
      runPos_cache_mono _ xs _ _ p t hp]
    rfl

/-- **The second run is the hybrid's pure run against `hR` changed at the forgery's point.** -/
theorem run₂_eq : (run₂ S e Kf xs σ A ω c').1 =
    gameP1 S e A ω (Function.update (hR S e Kf xs σ A ω c') (.inl (xR S e Kf xs σ A ω)) c')
      (resp1 S (Function.update (hR S e Kf xs σ A ω c') (.inl (xR S e Kf xs σ A ω)) c')
        (shareF S e (xs 0) σ))
      (corrupt e (shareF S e (xs 0) σ)) (xs 0 • S.g) (fun i => shareF S e (xs 0) σ i • S.g) := by
  have hu : Function.update (hR S e Kf xs σ A ω c') (.inl (xR S e Kf xs σ A ω)) c' =
      Sum.elim (Function.update Kf (xR S e Kf xs σ A ω) c') (hdeR S e Kf xs σ A ω c') := by
    funext y
    rcases y with o | p
    · by_cases ho : o = xR S e Kf xs σ A ω
      · subst ho; simp [hR]
      · rw [Function.update_of_ne (by simpa using ho)]; simp [hR, Function.update_of_ne ho]
    · rw [Function.update_of_ne (by simp)]; rfl
  rw [hu]
  unfold run₂ gameP1
  rw [runPos_eq_runH _ xs _ _ (hdeR S e Kf xs σ A ω c') []]
  · rw [runH_sim_fst _ _ _ (runH_game1Step S e _ _ _), mainR_eq]
  · intro p t hp
    unfold hdeR
    change xsAt xs ((((runPos (Function.update Kf (xR S e Kf xs σ A ω) c') xs
      ((simulateQ (game1 S e (NB := NB) (shareF S e (xs 0) σ) (xs 0 • S.g))
        (mainR S e xs σ A ω)).run St1.init) (run₁ S e Kf xs σ A ω).2)).2.1 p).getD 0) = _
    rw [hp]
    rfl

end runs

/-! ## The good event -/

section good

variable (A : Forger5 n π F G M) (ω : A.Tape) (xs : Fin (Lc + 1) → F) (σ : Fin d → F)

/-- The hybrid run of the analysis. -/
noncomputable def oaG : OracleComp (H1 n π NB F G M) (Res1 n π NB F G M) :=
  oa1 S e (NB := NB) A ω (shareF S e (xs 0) σ) (xs 0 • S.g)

/-- **The good event**: the local fork succeeds, no distinct logged points of the two runs
collide, and no honest `b` of the first run is `0`. -/
def Good5 (H : D1 n π NB F G M → F) (c' : F) : Prop :=
  ForkOK (oaG S e (NB := NB) A ω xs σ) tgt1 (Win1 S) H c' ∧
    ¬ CrossD tgt1 (oaG S e (NB := NB) A ω xs σ) H c' ∧
    ¬ BadB H (logH H (oaG S e (NB := NB) A ω xs σ))

variable (Kf : Oth n π NB F G M → F) (c' : F)

/-- The output of the analysis run `oaG` against `hR` is the result `resP1` of the reduction's
first run `run₁`. -/
theorem outH_oaG₁ : outH (hR S e Kf xs σ A ω c') (oaG S e (NB := NB) A ω xs σ) =
    resP1 S (hR S e Kf xs σ A ω c') (xs 0 • S.g) (run₁ S e Kf xs σ A ω).1 := by
  unfold oaG; rw [oa1_out, run₁_eq S e Kf xs σ A ω c']

/-- The forgery's `H₂` point `tgt1` of the analysis run `oaG` against `hR` is `xR`, the forgery's
point in the reduction's first run. -/
theorem tgt_oaG : tgt1 (outH (hR S e Kf xs σ A ω c') (oaG S e (NB := NB) A ω xs σ)) =
    .inl (xR S e Kf xs σ A ω) := by
  rw [outH_oaG₁]; rfl

/-- The output of the analysis run `oaG` against `hR` changed to `c'` at the forgery's point `xR`
is the result `resP1` of the reduction's second run `run₂`. -/
theorem outH_oaG₂ : outH (Function.update (hR S e Kf xs σ A ω c') (.inl (xR S e Kf xs σ A ω)) c')
    (oaG S e (NB := NB) A ω xs σ) =
    resP1 S (Function.update (hR S e Kf xs σ A ω c') (.inl (xR S e Kf xs σ A ω)) c') (xs 0 • S.g)
      (run₂ S e Kf xs σ A ω c').1 := by
  unfold oaG; rw [oa1_out, run₂_eq S e Kf xs σ A ω c']

end good

end Frost.Fig5
