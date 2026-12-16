import Frost.Fig5.PedPoP.Ext

/-!
  # FROST-Interactive, exact Fig. 5, with PedPoP: query bounds

  `PPBounded5 A q₁ q₂ q_M q_S`: KeyGen round 1 makes at most `q₁` hash queries, round 2 at most
  `q₂`, and the signing phase at most `q_M` hash queries and `q_S` requests to the honest
  participants.

  * `ppBody_bound`: the PedPoP run after the honest broadcast, with the signing hashes fixed,
    makes at most `q₁ + d + q₂ + q_M` KeyGen proof queries (the seed must be that long).
  * `bMain_hash_bound`, `bMain_sign_bound`: the reduction makes at most `q₁ (1 + d N) + q₂ + q_M`
    hash queries and `q_S + 1` requests (the forger's and the key offset).
-/

open OracleComp OracleSpec

namespace Frost.Fig5.PedPoP

open Frost.DKG Frost.Plain Frost.ROM Frost.Inter Frost.Fig5
open Frost.Plain.PedPoP
    (shF runSeed_pure KD kgPt kgOk corrL hShares FeldOk keyPP shareOf dummyMsg hbOf hpt ptsC commitB
    rB seedStep seedDet runSeed runSeed_query_bind runSeed_bind seedStep_of_some seedStep_of_cons
    runH_fst_log outH_query_bind seed_eager seedRO₀_det seedRO_lift_det seedStep_cache_mono
    seedStep_cache_self runSeed_cache_mono LogInv logInv_seedStep logInv_runSeed seedStep_log_length
    runSeed_log_length length_of_mem_support_reps reps_map_evalDistEq bind_const_evalDistEq
    prEvent_bind_le_add bind_const_evalDistEq' unif_update_evalDistEq cacheP mask merge_cacheP_pt
    program_evalDistEq cov_bijective pair_cov sum_split commitB_zero allM_bound corrL_length
    bound_false mapM_bound sum_ite_corr commitB_eq)

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π : ℕ} {α : Type}

/-! ## The forger's query bounds -/

/-- Requests of the PedPoP forger to the honest participants. -/
def isSignS : (QSp5 n π F G M).Domain → Bool
  | .inr _ => true
  | _ => false

/-- **Query bounds of a PedPoP forger.** -/
structure PPBounded5 (A : PPForger5 n d π F G M) (q₁ q₂ qM qS : ℕ) : Prop where
  /-- KeyGen round 1 makes at most `q₁` hash queries. -/
  kg1 : ∀ ω hb, (A.kg1 ω hb).IsQueryBoundP (fun _ => True) q₁
  /-- KeyGen round 2 makes at most `q₂` hash queries. -/
  kg2 : ∀ σ shs, (A.kg2 σ shs).IsQueryBoundP (fun _ => True) q₂
  /-- The signing phase makes at most `qM` hash queries. -/
  mainH : ∀ σ, (A.main σ).IsQueryBoundP (fun t => t.isLeft = true) qM
  /-- The signing phase makes at most `qS` requests to the honest participants (preprocessing
  and signing rounds together). -/
  mainS : ∀ σ, (A.main σ).IsQueryBoundP (fun t => isSignS t = true) qS

/-! ## Substituted and coin-free computations -/

section subst

variable [DecidableEq F] [DecidableEq G] [DecidableEq M]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Substituting the signing hashes leaves only the KeyGen proof queries. -/
theorem subP_bound (Hp : D5 n π F G M → F) (oa : OracleComp (QH5 n π F G M) α) :
    ∀ n, oa.IsQueryBoundP (fun t => t.isLeft = true) n →
      (subP Hp oa).IsQueryBoundP (fun _ => True) n := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; trivial
  | query_bind t k ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    rcases t with x | p
    · simp only [Sum.isLeft_inl, ite_true, not_true_eq_false, false_or] at hn
      rw [subP_query_inl, isQueryBoundP_query_bind_iff]
      simp only [not_true_eq_false, false_or, ite_true]
      exact ⟨hn.1, fun v => ih v _ (hn.2 v)⟩
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false] at hn
      rw [subP_query_inr]
      exact ih _ _ (hn.2 _)

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem liftL_bound (oa : OracleComp (RS5 n π F G M) α) :
    (simulateQ liftL oa).IsQueryBoundP (fun t : QD5 n π F G M => t.isLeft = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rcases t with m | x
    · simp only [simulateQ_bind, simulateQ_spec_query, liftL, pure_bind]
      exact ih _
    · simp only [simulateQ_bind, simulateQ_spec_query, liftL]
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isLeft_inr, Bool.false_eq_true, not_false_eq_true, true_or, ite_false,
        true_and]
      exact fun v => ih v

/-! ## KeyGen round 1 with the verification -/

variable (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq F] [DecidableEq M] in
/-- The honest verification of the corrupted proofs makes at most `d` KeyGen proof queries (the
left points of `QD5`): one per corrupted participant. -/
theorem kgVerify_bound (bc : Fin n → Round1Msg (d + 1) F G) :
    (kgVerify S e (M := M) bc).IsQueryBoundP (fun t : QD5 n π F G M => t.isLeft = true) d := by
  unfold kgVerify
  refine (allM_bound _ _ (fun l => ?_) _).mono (le_of_eq (corrL_length e))
  simp only [kq]
  rw [isQueryBoundP_query_bind_iff]
  simp

omit [DecidableEq F] [DecidableEq M] in
/-- The honest verification of the corrupted proofs makes no signing-hash query (the right points
of `QD5`). -/
theorem kgVerify_boundR (bc : Fin n → Round1Msg (d + 1) F G) :
    (kgVerify S e (M := M) bc).IsQueryBoundP (fun t : QD5 n π F G M => t.isRight = true) 0 := by
  unfold kgVerify
  generalize corrL e = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.allM_cons]
    simp only [kq, bind_assoc, pure_bind]
    rw [isQueryBoundP_query_bind_iff]
    simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ite_false,
      true_and]
    intro v
    split
    · exact ih
    · trivial

variable {S e}

omit [DecidableEq F] [DecidableEq M] in
/-- For a bounded forger, KeyGen round 1 with the verification (`kgComp`) makes at most `q₁ + d`
KeyGen proof queries: the forger's `q₁` queries and the `d` of `kgVerify`. -/
theorem kgComp_boundL {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) :
    (kgComp S e A ω hb).IsQueryBoundP (fun t : QD5 n π F G M => t.isLeft = true) (q₁ + d) := by
  classical
  unfold kgComp
  exact (isQueryBoundP_bind ((hA.kg1 ω hb).of_imp fun _ _ => trivial) fun r _ =>
    isQueryBoundP_bind (kgVerify_bound S e r.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono le_rfl

omit [DecidableEq F] [DecidableEq M] in
/-- For a bounded forger, KeyGen round 1 with the verification (`kgComp`) makes at most `q₁`
signing-hash queries: `kgVerify` makes none. -/
theorem kgComp_boundR {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) :
    (kgComp S e A ω hb).IsQueryBoundP (fun t : QD5 n π F G M => t.isRight = true) q₁ := by
  classical
  unfold kgComp
  exact (isQueryBoundP_bind ((hA.kg1 ω hb).of_imp fun _ _ => trivial) fun r _ =>
    isQueryBoundP_bind (kgVerify_boundR S e r.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)

/-! ## The PedPoP run with the signing hashes fixed -/

variable [SampleableType F] in
omit [DecidableEq M] in
/-- One step of the list signing phase `ppImpl5L` makes at most one KeyGen proof query when `t`
is a hash query, and none when `t` is a request (the honest participants ask signing hashes
only). The step hypothesis of `ppBody_bound`. -/
theorem ppImpl_step_bound (s : Fin n → F) (Y : G) (t : (QSp5 n π F G M).Domain)
    (st : St5 n π F G M × List (Secs π F)) :
    ((ppImpl5L S e s Y t).run st).IsQueryBoundP (fun x : QD5 n π F G M => x.isLeft = true)
      (if t.isLeft = true then 1 else 0) := by
  rcases t with x | q
  · simp only [Sum.isLeft_inl, ite_true]
    change OracleComp.IsQueryBoundP ((fun v => (v, st)) <$>
      (liftM (OracleSpec.query (spec := QH5 n π F G M) x) : OracleComp (QH5 n π F G M) F)) _ 1
    rw [map_eq_bind_pure_comp, isQueryBoundP_query_bind_iff]
    simp
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q <;> exact liftL_bound _

variable [SampleableType F] in
/-- **The PedPoP run's KeyGen proof queries.** -/
theorem ppBody_bound {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
    (L : List (Secs π F)) (hb : Fin n → Round1Msg (d + 1) F G) (Hp : D5 n π F G M → F) :
    (subP Hp (ppBody5L S e A ω a L hb)).IsQueryBoundP (fun _ => True) (q₁ + d + q₂ + qM) := by
  refine subP_bound Hp _ _ ?_
  unfold ppBody5L
  refine (isQueryBoundP_bind (kgComp_boundL hA ω hb) fun r _ => ?_).mono
    (show q₁ + d + (q₂ + qM) ≤ _ by omega)
  split
  · refine isQueryBoundP_bind (hA.kg2 _ _ |>.of_imp fun _ _ => trivial) fun r2 _ => ?_
    split
    · refine (isQueryBoundP_bind (m := 0) (IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainH _)
        (fun t st => ppImpl_step_bound _ _ t st) _) fun z _ => ?_).mono (by simp)
      simp only [pq]
      rw [isQueryBoundP_query_bind_iff]
      simp
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

end subst

/-! ## One step of the reduction's handlers -/

section red

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  {S : Setup n F G Ctx} {e : Fin d ↪ Fin n} {h : Fin n}

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- One hash query of the forger, answered by the reduction (`bImplH`), costs one hash query in
the dealer game when it is a signing hash (forwarded), and none when it is a KeyGen proof query
(answered from the seed). -/
theorem bImplH_step (t : (QH5 n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplH (π := π) t).run st).IsQueryBoundP (fun x : (S5 n π F G M).Domain => x.isLeft = true)
      (if t.isRight = true then 1 else 0) := by
  rcases t with x | p
  · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
    trivial
  · simp only [Sum.isRight_inr, ite_true]
    change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := S5 n π F G M) (.inl p)) :
      OracleComp (S5 n π F G M) F) >>= fun v => pure (v, st)) _ 1
    rw [isQueryBoundP_query_bind_iff]
    simp

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- `bImplH` makes no request to the honest participants of the dealer game. The bound is stated
with the always-false predicate, as `IsQueryBoundP.simulateQ_run_StateT_of_step` takes it
together with `bound_false`. -/
theorem bImplH_stepS (t : (QH5 n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplH (π := π) t).run st).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true)
      (if (fun _ => False) t then 1 else 0) := by
  rcases t with x | p
  · trivial
  · change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := S5 n π F G M) (.inl p)) :
      OracleComp (S5 n π F G M) F) >>= fun v => pure (v, st)) _ _
    rw [isQueryBoundP_query_bind_iff]
    simp

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [Finite F] [SampleableType F] in
/-- A forwarded request: one request, no hash query. -/
theorem fwd_bound (q : Q5 n π F G M) (st : SeedState (KD n G) F) :
    OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := S5 n π F G M) (.inr q)) :
        OracleComp (S5 n π F G M) _) >>= fun v => pure (v, st))
      (fun x : (S5 n π F G M).Domain => x.isLeft = true) 0 ∧
    OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := S5 n π F G M) (.inr q)) :
        OracleComp (S5 n π F G M) _) >>= fun v => pure (v, st))
      (fun x : (S5 n π F G M).Domain => x.isRight = true) 1 := by
  constructor <;> (rw [isQueryBoundP_query_bind_iff]; simp)

omit [DecidableEq F] [DecidableEq M] [AddCommGroup G] [Module F G] [Finite F] [SampleableType F] in
/-- One step of the reduction's signing phase `bImplM` makes at most one hash query in the dealer
game when `t` is a hash query, and none when `t` is a request. -/
theorem bImplM_step (t : (QSp5 n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplM t).run st).IsQueryBoundP (fun x : (S5 n π F G M).Domain => x.isLeft = true)
      (if t.isLeft = true then 1 else 0) := by
  classical
  rcases t with x | q
  · simp only [Sum.isLeft_inl, ite_true]
    exact (bImplH_step x st).mono (by split <;> omega)
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep1 i => exact (fwd_bound (.prep1 i) st).1
    | prep2 i Ks => exact (fwd_bound (.prep2 i Ks) st).1
    | prep3 i LJ => exact (fwd_bound (.prep3 i LJ) st).1
    | sign1 i m B => exact (fwd_bound (.sign1 i m B) st).1
    | sign2 i j ρs => exact (fwd_bound (.sign2 i j ρs) st).1

omit [DecidableEq F] [DecidableEq M] [AddCommGroup G] [Module F G] [Finite F] [SampleableType F] in
/-- One step of the reduction's signing phase `bImplM` makes at most one request to the honest
participants of the dealer game when `t` is a request, and none when `t` is a hash query. -/
theorem bImplM_stepS (t : (QSp5 n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplM t).run st).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true)
      (if isSignS t = true then 1 else 0) := by
  classical
  rcases t with x | q
  · exact (bImplH_stepS x st).mono (by simp)
  · simp only [isSignS, ite_true]
    cases q with
    | prep1 i => exact (fwd_bound (.prep1 i) st).2
    | prep2 i Ks => exact (fwd_bound (.prep2 i Ks) st).2
    | prep3 i LJ => exact (fwd_bound (.prep3 i LJ) st).2
    | sign1 i m B => exact (fwd_bound (.sign1 i m B) st).2
    | sign2 i j ρs => exact (fwd_bound (.sign2 i j ρs) st).2

/-! ## The stages of the reduction -/

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- For a bounded forger, the reduction's seeded run of KeyGen round 1 (`kgRunB`) makes at most
`q₁` hash queries in the dealer game: the forwarded signing hashes of `kgComp`. -/
theorem kgRunB_bound {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded5 A q₁ q₂ qM qS)
    (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) (st : SeedState (KD n G) F) :
    (kgRunB S e A ω hb st).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isLeft = true) q₁ := by
  classical
  exact IsQueryBoundP.simulateQ_run_StateT_of_step (kgComp_boundR hA ω hb)
      (fun t s => bImplH_step t s) st

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- The reduction's seeded run of KeyGen round 1 (`kgRunB`) makes no request to the honest
participants of the dealer game. -/
theorem kgRunB_boundS (A : PPForger5 n d π F G M) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (st : SeedState (KD n G) F) :
    (kgRunB S e A ω hb st).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true) 0 := by
  classical
  exact IsQueryBoundP.simulateQ_run_StateT_of_step (bound_false _) (fun t s => bImplH_stepS t s) st

omit [DecidableEq M] [Finite F] in
/-- For a bounded forger, the rewinding for one participant (`extractB`) makes at most `N * q₁`
hash queries in the dealer game: at most `N` reruns of `kgRunB`. -/
theorem extractB_bound {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F) (vs : List (List F))
    (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    (extractB S e A ω hb c0 Q N u vs z l).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isLeft = true) (N * q₁) := by
  classical
  unfold extractB
  split_ifs
  · split
    · split_ifs
      · refine (isQueryBoundP_bind (mapM_bound _ _ (fun _ => q₁) (fun v => ?_) _) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono ?_
        · rw [isQueryBoundP_map_iff]; exact kgRunB_bound hA ω hb _
        · simp only [List.map_const', List.sum_replicate, smul_eq_mul, add_zero]
          exact Nat.mul_le_mul_right _ (List.length_take_le _ _)
      · trivial
    · trivial
  · trivial

omit [DecidableEq M] [Finite F] in
/-- The rewinding for one participant (`extractB`) makes no request to the honest participants of
the dealer game. -/
theorem extractB_boundS (A : PPForger5 n d π F G M) (ω : A.Tape)
    (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F) (vs : List (List F))
    (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    (extractB S e A ω hb c0 Q N u vs z l).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true) 0 := by
  classical
  unfold extractB
  split_ifs
  · split
    · split_ifs
      · refine (isQueryBoundP_bind (mapM_bound _ _ (fun _ => 0) (fun v => ?_) _) fun _ _ =>
          isQueryBoundP_pure _ _ 0).mono (by simp)
        rw [isQueryBoundP_map_iff]; exact kgRunB_boundS A ω hb _
      · trivial
    · trivial
  · trivial

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [Finite F] [SampleableType F] in
/-- The key-offset request `setOffQ` is no hash query. -/
theorem setOffQ_bound (Δ : F) (δ : Fin n → F) :
    (setOffQ (n := n) (π := π) (G := G) (M := M) Δ δ).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isLeft = true) 0 := by
  unfold setOffQ
  rw [show (liftM (OracleSpec.query (spec := S5 n π F G M) (.inr (.setOff Δ δ))) :
      OracleComp (S5 n π F G M) Unit) = liftM (OracleSpec.query (spec := S5 n π F G M)
        (.inr (.setOff Δ δ))) >>= pure from (bind_pure _).symm, isQueryBoundP_query_bind_iff]
  simp

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [Finite F] [SampleableType F] in
/-- The key-offset request `setOffQ` is one request to the honest participants: the `+ 1` of
`bMain_sign_bound`. -/
theorem setOffQ_boundS (Δ : F) (δ : Fin n → F) :
    (setOffQ (n := n) (π := π) (G := G) (M := M) Δ δ).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true) 1 := by
  unfold setOffQ
  rw [show (liftM (OracleSpec.query (spec := S5 n π F G M) (.inr (.setOff Δ δ))) :
      OracleComp (S5 n π F G M) Unit) = liftM (OracleSpec.query (spec := S5 n π F G M)
        (.inr (.setOff Δ δ))) >>= pure from (bind_pure _).symm, isQueryBoundP_query_bind_iff]
  simp

/-! ## The reduction's totals -/

omit [DecidableEq M] in
/-- **The reduction's hash queries.** -/
theorem bMain_hash_bound [Inhabited M] {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (Q N : ℕ) (τ : BTape A) (cs : Fin n → F) (Y : G) :
    (bMain S e h A Q N τ cs Y).IsQueryBoundP (fun x : (S5 n π F G M).Domain => x.isLeft = true)
      (q₁ * (1 + d * N) + q₂ + qM) := by
  classical
  unfold bMain
  refine (isQueryBoundP_bind (kgRunB_bound hA _ _ _) fun r _ => ?_).mono
    (show q₁ + (d * (N * q₁) + (q₂ + (0 + (qM + 0)))) ≤ _ by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm q₁ (d * N), mul_assoc]; omega)
  split
  · refine isQueryBoundP_bind ((mapM_bound _ _ (fun l => if l ∈ corrSet e then N * q₁ else 0)
      (fun l => ?_) _).mono (le_of_eq (sum_ite_corr (e := e) _))) fun es _ => ?_
    · split
      · exact extractB_bound hA _ _ _ _ _ _ _ _ _
      · trivial
    refine isQueryBoundP_bind (IsQueryBoundP.simulateQ_run_StateT_of_step
      ((hA.kg2 _ _).of_imp fun _ _ => trivial) (fun t s => bImplH_step t s) _) fun r2 _ => ?_
    split
    · exact isQueryBoundP_bind (setOffQ_bound _ _) fun _ _ => isQueryBoundP_bind
        (IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainH _) (fun t s => bImplM_step t s) _)
        fun _ _ => isQueryBoundP_pure _ _ 0
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

omit [DecidableEq M] in
/-- **The reduction's requests to the honest participants.** -/
theorem bMain_sign_bound [Inhabited M] {A : PPForger5 n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded5 A q₁ q₂ qM qS) (Q N : ℕ) (τ : BTape A) (cs : Fin n → F) (Y : G) :
    (bMain S e h A Q N τ cs Y).IsQueryBoundP
      (fun x : (S5 n π F G M).Domain => x.isRight = true) (qS + 1) := by
  classical
  unfold bMain
  refine (isQueryBoundP_bind (m := qS + 1) (kgRunB_boundS A _ _ _) fun r _ => ?_).mono (by simp)
  split
  · refine (isQueryBoundP_bind (m := qS + 1) ((mapM_bound _ _ (fun _ => 0) (fun l => ?_) _).mono
      (by simp)) fun es _ => ?_).mono (show 0 + (qS + 1) ≤ qS + 1 by omega)
    · split
      · exact extractB_boundS A _ _ _ _ _ _ _ _ _
      · trivial
    refine (isQueryBoundP_bind (m := qS + 1) (IsQueryBoundP.simulateQ_run_StateT_of_step
      (bound_false _) (fun t s => bImplH_stepS t s) _) fun r2 _ => ?_).mono
      (show 0 + (qS + 1) ≤ qS + 1 by omega)
    split
    · exact (isQueryBoundP_bind (m := qS + 0) (setOffQ_boundS _ _) fun _ _ => isQueryBoundP_bind
        (IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainS _) (fun t s => bImplM_stepS t s) _)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

end red

end Frost.Fig5.PedPoP
