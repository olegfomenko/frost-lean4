import Frost.Plain.PedPoP.Ext

/-!
  # Plain FROST with PedPoP: query bounds

  `PPBounded A q₁ q₂ q_M q_S`: KeyGen round 1 makes at most `q₁` hash queries, round 2 at most
  `q₂`, and the signing phase at most `q_M` hash queries and `q_S` signing requests.

  * `ppBody_bound`: the PedPoP run after the honest broadcast, with the signing hashes fixed,
    makes at most `q₁ + d + q₂ + q_M` KeyGen proof queries (the seed must be that long).
  * `bMain_hash_bound`, `bMain_sign_bound`: the reduction makes at most `q₁ (1 + d N) + q₂ + q_M`
    hash queries and `q_S` signing requests.
-/

open OracleComp OracleSpec

namespace Frost.Plain.PedPoP

open Frost.DKG Frost.Plain Frost.ROM

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ} {α : Type}

/-! ## The forger's query bounds -/

/-- Signing requests of the PedPoP forger. -/
def isSignS : (QSp n π F G M).Domain → Bool
  | .inr (.sign _ _ _) => true
  | _ => false

/-- **Query bounds of a PedPoP forger.** -/
structure PPBounded (A : PPForger n d π F G M) (q₁ q₂ qM qS : ℕ) : Prop where
  /-- KeyGen round 1 makes at most `q₁` hash queries. -/
  kg1 : ∀ ω hb, (A.kg1 ω hb).IsQueryBoundP (fun _ => True) q₁
  /-- KeyGen round 2 makes at most `q₂` hash queries. -/
  kg2 : ∀ σ shs, (A.kg2 σ shs).IsQueryBoundP (fun _ => True) q₂
  /-- The signing phase makes at most `qM` hash queries. -/
  mainH : ∀ σ, (A.main σ).IsQueryBoundP (fun t => t.isLeft = true) qM
  /-- The signing phase makes at most `qS` signing requests. -/
  mainS : ∀ σ, (A.main σ).IsQueryBoundP (fun t => isSignS t = true) qS

/-! ## KeyGen round 1 and the verification -/

section subst

variable [DecidableEq G] [DecidableEq M]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Substituting the signing hashes leaves only the KeyGen proof queries. -/
theorem subP_bound (Hp : PD n G M → F) (oa : OracleComp (QH n F G M) α) :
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

omit [DecidableEq G] [DecidableEq M] in
/-- `xs.allM f` makes at most `xs.length` queries satisfying `p` when each `f b` makes at most
one. -/
theorem allM_bound {β : Type} {ι : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p]
    (f : β → OracleComp spec Bool) (hf : ∀ b, (f b).IsQueryBoundP p 1) (xs : List β) :
    (xs.allM f).IsQueryBoundP p xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.allM_cons]
    refine (isQueryBoundP_bind (m := xs.length) (hf x) fun b _ => ?_).mono (by simp; omega)
    split
    · exact ih
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

/-- There are `d` corrupted participants: the list `corrL e` has length `d`. -/
theorem corrL_length (e : Fin d ↪ Fin n) : (corrL e).length = d := by
  unfold corrL
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  have : (Finset.univ.filter fun x => decide (x ∈ corrSet e) = true) = corrSet e := by
    ext x; simp
  rw [this]; simp [corrSet]

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- A signing-hash computation lifted to the joint oracle makes no KeyGen proof query. -/
theorem liftP_bound (oa : OracleComp (PH n F G M) α) :
    (liftP (F := F) oa).IsQueryBoundP (fun t : QD n G M => t.isLeft = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind p k ih =>
    simp only [liftP, simulateQ_bind, simulateQ_spec_query, pq]
    rw [isQueryBoundP_query_bind_iff]
    simp only [Sum.isLeft_inr, Bool.false_eq_true, not_false_eq_true, true_or, ite_false,
      true_and]
    exact fun v => ih v

variable (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq M] in
/-- The honest verification of the corrupted proofs makes at most `d` KeyGen proof queries, one
per corrupted participant. -/
theorem kgVerify_bound (bc : Fin n → Round1Msg (d + 1) F G) :
    (kgVerify S e (M := M) bc).IsQueryBoundP (fun t : QD n G M => t.isLeft = true) d := by
  unfold kgVerify
  refine (allM_bound _ _ (fun l => ?_) _).mono (le_of_eq (corrL_length e))
  simp only [kq]
  rw [isQueryBoundP_query_bind_iff]
  simp

omit [DecidableEq M] in
/-- The honest verification of the corrupted proofs makes no signing-hash query. -/
theorem kgVerify_boundR (bc : Fin n → Round1Msg (d + 1) F G) :
    (kgVerify S e (M := M) bc).IsQueryBoundP (fun t : QD n G M => t.isRight = true) 0 := by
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

omit [DecidableEq G] [DecidableEq M] in
/-- Every computation makes at most `0` queries satisfying the predicate that is always false. -/
theorem bound_false {ι : Type} {spec : OracleSpec ι} (oa : OracleComp spec α) :
    oa.IsQueryBoundP (fun _ => False) 0 := by
  simp

omit [DecidableEq G] [DecidableEq M] in
/-- `xs.mapM f` makes at most `∑ x ∈ xs, b x` queries satisfying `p` when each `f x` makes at most
`b x`. -/
theorem mapM_bound {β γ ι : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p]
    (f : β → OracleComp spec γ) (b : β → ℕ) (hf : ∀ x, (f x).IsQueryBoundP p (b x)) (xs : List β) :
    (xs.mapM f).IsQueryBoundP p (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (isQueryBoundP_bind (hf x) fun _ _ =>
      isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)

variable {S e}

omit [DecidableEq M] in
/-- For a bounded forger, KeyGen round 1 with the verification (`kgComp`) makes at most `q₁ + d`
KeyGen proof queries. -/
theorem kgComp_boundL {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) :
    (kgComp S e A ω hb).IsQueryBoundP (fun t : QD n G M => t.isLeft = true) (q₁ + d) := by
  classical
  unfold kgComp
  exact (isQueryBoundP_bind ((hA.kg1 ω hb).of_imp fun _ _ => trivial) fun r _ =>
    isQueryBoundP_bind (kgVerify_bound S e r.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono le_rfl

omit [DecidableEq M] in
/-- For a bounded forger, KeyGen round 1 with the verification (`kgComp`) makes at most `q₁`
signing-hash queries. -/
theorem kgComp_boundR {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) :
    (kgComp S e A ω hb).IsQueryBoundP (fun t : QD n G M => t.isRight = true) q₁ := by
  classical
  unfold kgComp
  exact (isQueryBoundP_bind ((hA.kg1 ω hb).of_imp fun _ _ => trivial) fun r _ =>
    isQueryBoundP_bind (kgVerify_boundR S e r.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)

/-! ## The PedPoP run -/

omit [DecidableEq M] in
/-- One step of the signing-phase handler `ppImpl` makes at most one KeyGen proof query, and none
unless the forger's request is a hash query. -/
theorem ppImpl_step_bound (s : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (QSp n π F G M).Domain)
    (st : PSt n F G M) :
    ((ppImpl S e s Y ns t).run st).IsQueryBoundP (fun x : QD n G M => x.isLeft = true)
      (if t.isLeft = true then 1 else 0) := by
  rcases t with x | q
  · simp only [Sum.isLeft_inl, ite_true]
    change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := QH n F G M) x) :
      OracleComp (QH n F G M) F) >>= fun v => pure (v, st)) _ 1
    rw [isQueryBoundP_query_bind_iff]
    simp
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep i => trivial
    | sign i m B => exact liftP_bound _

/-- **The PedPoP run's KeyGen proof queries.** -/
theorem ppBody_bound {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (ω : A.Tape) (a : Fin n → Fin (d + 1) → F)
        (ns : Fin n → Fin K → F × F)
    (hb : Fin n → Round1Msg (d + 1) F G) (Hp : PD n G M → F) :
    (subP Hp (ppBody S e A ω a ns hb)).IsQueryBoundP (fun _ => True) (q₁ + d + q₂ + qM) := by
  refine subP_bound Hp _ _ ?_
  unfold ppBody
  refine (isQueryBoundP_bind (kgComp_boundL hA ω hb) fun r _ => ?_).mono
    (show q₁ + d + (q₂ + qM) ≤ _ by omega)
  split
  · refine isQueryBoundP_bind (hA.kg2 _ _ |>.of_imp fun _ _ => trivial) fun r2 _ => ?_
    split
    · refine (isQueryBoundP_bind (m := 0) (IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainH _)
        (fun t st => ppImpl_step_bound _ _ _ t st) _) fun z _ => ?_).mono (by simp)
      simp only [pq]
      rw [isQueryBoundP_query_bind_iff]
      simp
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

end subst

/-! ## The reduction's handlers and rewinding -/

section red

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] [Finite F] [SampleableType F]
  {S : Setup n F G Ctx} {e : Fin d ↪ Fin n} {h : Fin n}

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- One step of the reduction's hash handler `bImplH` makes at most one hash query to the dealer
game, and none unless the forger's query is a signing hash (proof queries are answered from the
seed). -/
theorem bImplH_step (t : (QH n F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplH (π := π) t).run st).IsQueryBoundP (fun x : (PSp n π F G M).Domain => x.isLeft = true)
      (if t.isRight = true then 1 else 0) := by
  rcases t with x | p
  · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false]
    trivial
  · simp only [Sum.isRight_inr, ite_true]
    change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M) (.inl p)) :
      OracleComp (PSp n π F G M) F) >>= fun v => pure (v, st)) _ 1
    rw [isQueryBoundP_query_bind_iff]
    simp

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- One step of the reduction's hash handler `bImplH` makes no signing request to the dealer
game. -/
theorem bImplH_stepS (t : (QH n F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplH (π := π) t).run st).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true)
      (if (fun _ => False) t then 1 else 0) := by
  rcases t with x | p
  · trivial
  · change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M) (.inl p)) :
      OracleComp (PSp n π F G M) F) >>= fun v => pure (v, st)) _ _
    rw [isQueryBoundP_query_bind_iff]
    simp [Frost.Plain.isSignQ]

omit [DecidableEq F] [DecidableEq M] [AddCommGroup G] [Module F G] [Finite F] [SampleableType F] in
/-- One step of the reduction's signing-phase handler `bImplM` makes at most one hash query to the
dealer game, and none unless the forger's request is a hash query. -/
theorem bImplM_step (t : (QSp n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplM t).run st).IsQueryBoundP (fun x : (PSp n π F G M).Domain => x.isLeft = true)
      (if t.isLeft = true then 1 else 0) := by
  classical
  rcases t with x | q
  · simp only [Sum.isLeft_inl, ite_true]
    exact (bImplH_step x st).mono (by split <;> omega)
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false]
    cases q with
    | prep i =>
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.prep i))) : OracleComp (PSp n π F G M) _) >>= fun v => pure (v, st)) _ 0
      rw [isQueryBoundP_query_bind_iff]; simp
    | sign i m B =>
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.sign i m B))) : OracleComp (PSp n π F G M) _) >>= fun v => pure (v, st)) _ 0
      rw [isQueryBoundP_query_bind_iff]; simp

omit [DecidableEq F] [DecidableEq M] [AddCommGroup G] [Module F G] [Finite F] [SampleableType F] in
/-- One step of the reduction's signing-phase handler `bImplM` makes at most one signing request
to the dealer game, and none unless the forger's request is a signing request. -/
theorem bImplM_stepS (t : (QSp n π F G M).Domain) (st : SeedState (KD n G) F) :
    ((bImplM t).run st).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true)
      (if isSignS t = true then 1 else 0) := by
  classical
  rcases t with x | q
  · exact (bImplH_stepS x st).mono (by simp)
  · cases q with
    | prep i =>
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.prep i))) : OracleComp (PSp n π F G M) _) >>= fun v => pure (v, st)) _ _
      rw [isQueryBoundP_query_bind_iff]; simp [Frost.Plain.isSignQ, isSignS]
    | sign i m B =>
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.sign i m B))) : OracleComp (PSp n π F G M) _) >>= fun v => pure (v, st)) _ _
      rw [isQueryBoundP_query_bind_iff]; simp [Frost.Plain.isSignQ, isSignS]

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- For a bounded forger, a seeded run of KeyGen round 1 inside the reduction (`kgRunB`) makes at
most `q₁` hash queries to the dealer game. -/
theorem kgRunB_bound {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ} (hA : PPBounded A q₁ q₂ qM qS)
    (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G) (st : SeedState (KD n G) F) :
    (kgRunB S e A ω hb st).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => x.isLeft = true) q₁ := by
  classical
  exact IsQueryBoundP.simulateQ_run_StateT_of_step (kgComp_boundR hA ω hb)
      (fun t s => bImplH_step t s) st

omit [DecidableEq F] [DecidableEq M] [Finite F] [SampleableType F] in
/-- A seeded run of KeyGen round 1 inside the reduction (`kgRunB`) makes no signing request. -/
theorem kgRunB_boundS (A : PPForger n d π F G M) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (st : SeedState (KD n G) F) :
    (kgRunB S e A ω hb st).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true) 0 := by
  classical
  exact IsQueryBoundP.simulateQ_run_StateT_of_step (bound_false _) (fun t s => bImplH_stepS t s) st

omit [DecidableEq M] [Finite F] in
/-- For a bounded forger, the rewinding `extractB` for one participant makes at most `N * q₁` hash
queries to the dealer game: `q₁` for each of at most `N` reruns. -/
theorem extractB_bound {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F) (vs : List (List F))
    (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    (extractB S e A ω hb c0 Q N u vs z l).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => x.isLeft = true) (N * q₁) := by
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
/-- The rewinding `extractB` makes no signing request. -/
theorem extractB_boundS (A : PPForger n d π F G M) (ω : A.Tape) (hb : Fin n → Round1Msg (d + 1) F G)
    (c0 : (KD n G →ₒ F).QueryCache) (Q N : ℕ) (u : List F) (vs : List (List F))
    (z : Obs (KGR A) (KD n G) F) (l : Fin n) :
    (extractB S e A ω hb c0 Q N u vs z l).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true) 0 := by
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

/-! ## The reduction's totals -/

/-- Summing `c` for each corrupted participant and `0` for each honest one gives `d * c`. -/
theorem sum_ite_corr (c : ℕ) :
    ((List.finRange n).map fun l => if l ∈ corrSet e then c else 0).sum = d * c := by
  rw [← Fin.sum_univ_def, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
  simp [corrSet]

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [Finite F] [SampleableType F] in
/-- The key-offset request `setOffQ` makes no hash query. -/
theorem setOffQ_bound (Δ : F) (δ : Fin n → F) :
    (setOffQ (n := n) (π := π) (G := G) (M := M) Δ δ).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => x.isLeft = true) 0 := by
  unfold setOffQ
  rw [show (liftM (OracleSpec.query (spec := PSp n π F G M) (.inr (.setOff Δ δ))) :
      OracleComp (PSp n π F G M) Unit) = liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.setOff Δ δ))) >>= pure from (bind_pure _).symm, isQueryBoundP_query_bind_iff]
  simp

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M]
  [Finite F] [SampleableType F] in
/-- The key-offset request `setOffQ` is not a signing request. -/
theorem setOffQ_boundS (Δ : F) (δ : Fin n → F) :
    (setOffQ (n := n) (π := π) (G := G) (M := M) Δ δ).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true) 0 := by
  unfold setOffQ
  rw [show (liftM (OracleSpec.query (spec := PSp n π F G M) (.inr (.setOff Δ δ))) :
      OracleComp (PSp n π F G M) Unit) = liftM (OracleSpec.query (spec := PSp n π F G M)
        (.inr (.setOff Δ δ))) >>= pure from (bind_pure _).symm, isQueryBoundP_query_bind_iff]
  simp [Frost.Plain.isSignQ]

omit [DecidableEq M] in
/-- **The reduction's hash queries.** -/
theorem bMain_hash_bound [Inhabited M] {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (Q N : ℕ) (τ : BTape A) (cs : Fin n → F) (Y : G) :
    (bMain S e h A Q N τ cs Y).IsQueryBoundP (fun x : (PSp n π F G M).Domain => x.isLeft = true)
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
/-- **The reduction's signing requests.** -/
theorem bMain_sign_bound [Inhabited M] {A : PPForger n d π F G M} {q₁ q₂ qM qS : ℕ}
    (hA : PPBounded A q₁ q₂ qM qS) (Q N : ℕ) (τ : BTape A) (cs : Fin n → F) (Y : G) :
    (bMain S e h A Q N τ cs Y).IsQueryBoundP
      (fun x : (PSp n π F G M).Domain => Frost.Plain.isSignQ x = true) qS := by
  classical
  unfold bMain
  refine (isQueryBoundP_bind (m := qS) (kgRunB_boundS A _ _ _) fun r _ => ?_).mono (by simp)
  split
  · refine (isQueryBoundP_bind (m := qS) ((mapM_bound _ _ (fun _ => 0) (fun l => ?_) _).mono
      (by simp)) fun es _ => ?_).mono (show 0 + qS ≤ qS by omega)
    · split
      · exact extractB_boundS A _ _ _ _ _ _ _ _ _
      · trivial
    refine (isQueryBoundP_bind (m := qS) (IsQueryBoundP.simulateQ_run_StateT_of_step
      (bound_false _) (fun t s => bImplH_stepS t s) _) fun r2 _ => ?_).mono
      (show 0 + qS ≤ qS by omega)
    split
    · exact (isQueryBoundP_bind (m := qS + 0) (setOffQ_boundS _ _) fun _ _ => isQueryBoundP_bind
        (IsQueryBoundP.simulateQ_run_StateT_of_step (hA.mainS _) (fun t s => bImplM_stepS t s) _)
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp)
    · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)

end red

end Frost.Plain.PedPoP
