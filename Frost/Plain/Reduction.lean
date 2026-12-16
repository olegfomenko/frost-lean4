import Frost.Plain.Bridge
import Mathlib.LinearAlgebra.Lagrange

/-!
  # Plain FROST: the reduction's ingredients

  The OMDL reduction (`redBL`, `Lazy.lean`) gets `2nK + 1` challenges: `X` (used as the group
  key `Y`) and a pair `(Dᵢⱼ, Eᵢⱼ)` for every participant `i` and pair index `j < K`. It draws the
  `d` corrupted shares `σ`. The dealer's polynomial is then the one through `(0, log X)` and
  `(pt (e j), σ j)`, so every share is an affine function of `log X` (`shareF`) whose image under
  `· • g` is computable from `X` (`shareG`, Lagrange interpolation in the exponent). The reduction
  answers each signing request with one discrete-log query at
  `Dᵢⱼ + ρ Eᵢⱼ + (λᵢ,S c) • shareG X σ i` (`ptB`). After the local fork it learns `log X` and
  solves every pair (`solveP` with the true oracle; `compP` lists its queries).
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

section red

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- The pair `(i, j)` with `j < K` has index `i K + j` below `n K`, so both of its challenges lie
inside the challenge vector. -/
theorem pidx_lt {K : ℕ} (i : Fin n) {j : ℕ} (hj : j < K) : i.val * K + j < n * K :=
  lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)

/-- The honest commitment pairs from the challenges. -/
def chalPair (chal : Fin (2 * (n * K) + 1) → G) (i : Fin n) (j : ℕ) : G × G :=
  if hj : j < K then
    (chal ⟨2 * (i.val * K + j) + 1, by have := pidx_lt i hj; omega⟩,
      chal ⟨2 * (i.val * K + j) + 2, by have := pidx_lt i hj; omega⟩)
  else (0, 0)

/-- The interpolation nodes: `0` and the corrupted points. -/
def nodeV (o : Option (Fin d)) : F := o.elim 0 fun j => S.pt (e j)

/-- The values at the nodes: `y` at `0`, `σ` at the corrupted points. -/
def valR (y : F) (σ : Fin d → F) (o : Option (Fin d)) : F := o.elim y σ

/-- The Lagrange coefficient of node `o` at `x`. -/
noncomputable def kap (x : F) (o : Option (Fin d)) : F :=
  (Lagrange.basis Finset.univ (nodeV S e) o).eval x

/-- The share of `i` for the polynomial through `(0, y)` and `(pt (e j), σ j)`. -/
noncomputable def shareF (y : F) (σ : Fin d → F) (i : Fin n) : F :=
  (Lagrange.interpolate Finset.univ (nodeV S e) (valR y σ)).eval (S.pt i)

/-- Its image `shareF (log X) σ i • g`, computed from `X`. -/
noncomputable def shareG (X : G) (σ : Fin d → F) (i : Fin n) : G :=
  kap S e (S.pt i) none • X + (∑ j, kap S e (S.pt i) (some j) * σ j) • S.g

/-- The corrupted shares as the reduction hands them to the forger. -/
def csB (σ : Fin d → F) : Fin n → F := fun l =>
  match (List.finRange d).find? (fun j => decide (e j = l)) with
  | some j => σ j
  | none => 0

/-- The point whose logarithm is the honest response. -/
noncomputable def ptB (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ c : F) : G :=
  (chalPair chal i j).1 + ρ • (chalPair chal i j).2 + (lamS S B i * c) • shareG S e (chal 0) σ i

/-- A discrete-log query. -/
def dlq (P : G) : OracleComp (OSpec F G) F := liftM ((OSpec F G).query (.inr P))

/-- The responses of the true discrete-log oracle, plus the share offset's part. -/
noncomputable def respD (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ c δ : F) : F :=
  dlogOf S.g (ptB S e chal σ i j B ρ c) + lamS S B i * δ * c

/-- The query points of a state's records. -/
noncomputable def ptsOf (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (st : PSt n F G M) :
    Finset G :=
  (st.recs.map fun r => ptB S e chal σ r.i r.j r.B r.ρ r.c).toFinset

omit [DecidableEq M] [DecidableEq F] in
/-- The pure handler never removes a record: every record of `st` is still in the state after a
run of `oa` from `st`. -/
theorem implP_recs_mono (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) {α : Type}
    (oa : OracleComp (PSp n π F G M) α) (st : PSt n F G M) :
    ∀ r ∈ st.recs,
      r ∈ ((simulateQ (implP e (K := K) S.g H cp resp Y) oa).run st : Id _).2.recs := by
  refine sim_inv_id _ (fun st' => ∀ r ∈ st.recs, r ∈ st'.recs) (fun t st' hI => ?_) oa st
    (fun r hr => hr)
  intro r hr
  have := hI r hr
  rcases t with x | q
  · exact this
  · cases q with
    | prep i =>
      change r ∈ (prepH e (π := π) K cp st' i).2.recs
      unfold prepH; split_ifs <;> exact this
    | sign i m B =>
      change r ∈ (signP e S.g H cp resp Y i m B st').2.recs
      unfold signP
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact this
      · rw [ite_eq_right hc]
        cases findPair cp st' i B with
        | none => exact this
        | some j =>
          simp only
          by_cases hnz : NZ B
          · rw [ite_eq_left hnz]; exact List.mem_append_left _ this
          · rw [ite_eq_right hnz]; exact this
    | setOff Δ δ =>
      change r ∈ (setOffH st' Δ δ).recs
      unfold setOffH; split_ifs <;> exact this

omit [DecidableEq M] [DecidableEq F] in
/-- `ptsOf` is monotone: a state containing every record of `st` has every query point of `st`. -/
theorem ptsOf_mono (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) {st st' : PSt n F G M}
    (h' : ∀ r ∈ st.recs, r ∈ st'.recs) : ptsOf S e chal σ st ⊆ ptsOf S e chal σ st' := by
  intro P hP
  unfold ptsOf at hP ⊢
  simp only [List.mem_toFinset, List.mem_map] at hP ⊢
  obtain ⟨r, hr, rfl⟩ := hP
  exact ⟨r, h' r hr, rfl⟩

/-! ## Solving for the nonces -/

/-- `w = z - λᵢ,S c (sᵢ + δ)`: the response without the key part, for `log X = y`. -/
noncomputable def wOf (y : F) (σ : Fin d → F) (r : Rec n F G M) : F :=
  r.z - lamS S r.B r.i * r.c * (shareF S e y σ r.i + r.δ)

/-- Solving pair `(i, j)` from the records of the two runs, with the true discrete-log oracle. -/
noncomputable def solveP (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : F × F :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      (wOf S e y σ a - a.ρ * ((wOf S e y σ a - wOf S e y σ b) / (a.ρ - b.ρ)),
        (wOf S e y σ a - wOf S e y σ b) / (a.ρ - b.ρ))
    else (wOf S e y σ a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | some a, none =>
    (wOf S e y σ a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, some b =>
    (wOf S e y σ b - b.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, none => (dlogOf S.g (chalPair chal i j).1, dlogOf S.g (chalPair chal i j).2)

/-- The points at which the reduction queries its discrete-log oracle to finish pair `(i, j)`
(the queries of `solveC` in `Lazy.lean`; `solveP` is the same solving with the true logarithm). -/
def compP (chal : Fin (2 * (n * K) + 1) → G) (r₁ r₂ : Option (Rec n F G M)) (i : Fin n)
    (j : ℕ) : Finset G :=
  match r₁, r₂ with
  | some a, some b => if a.ρ ≠ b.ρ then ∅ else {(chalPair chal i j).2}
  | some _, none => {(chalPair chal i j).2}
  | none, some _ => {(chalPair chal i j).2}
  | none, none => {(chalPair chal i j).1, (chalPair chal i j).2}

/-- The record of pair `(i, j)`, if any. -/
def findR (L : List (Rec n F G M)) (i : Fin n) (j : ℕ) : Option (Rec n F G M) :=
  L.find? fun r => decide (r.i = i ∧ r.j = j)

/-- The answer vector: `y`, then `(dᵢⱼ, eᵢⱼ)` for each pair, pair `(i, j)` at `i K + j`. -/
def assemble (y : F) (sol : Fin n → ℕ → F × F) : Fin (2 * (n * K) + 1) → F := fun idx =>
  if idx.val = 0 then y
  else if h : (idx.val - 1) / 2 / K < n then
    if (idx.val - 1) % 2 = 0 then (sol ⟨(idx.val - 1) / 2 / K, h⟩ ((idx.val - 1) / 2 % K)).1
    else (sol ⟨(idx.val - 1) / 2 / K, h⟩ ((idx.val - 1) / 2 % K)).2
  else 0

/-- All pairs `(i, j)`, `j < K`. -/
def allPairs (K : ℕ) : Finset (Fin n × ℕ) := Finset.univ ×ˢ Finset.range K

variable [Fintype G] [Fintype M]

/-- A pure run of the reduction's game. -/
noncomputable def runP (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) : (M × G × F) × PSt n F G M :=
  gameP e (K := K) S.g A ω H (chalPair chal) (respD S e chal σ) (csB e σ) (chal 0)
    (shareG S e (chal 0) σ)

/-- The reduction's output and queried points, with the true discrete-log oracle. -/
noncomputable def outB (A : PForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (H : PD n G M → F) (c' : F) : (Fin (2 * (n * K) + 1) → F) × Finset G :=
  let z₁ := runP S e A ω H chal σ
  let x : PD n G M := .inr (z₁.1.2.1, chal 0 + z₁.2.off.1 • S.g, z₁.1.1)
  let z₂ := runP S e A ω (Function.update H x c') chal σ
  let y := (z₁.1.2.2 - z₂.1.2.2) / (H x - c') - z₁.2.off.1
  (assemble y fun i j => solveP S e chal y σ (findR z₁.2.recs i j) (findR z₂.2.recs i j) i j,
    ∅ ∪ ptsOf S e chal σ z₁.2 ∪ ptsOf S e chal σ z₂.2 ∪ (allPairs K).biUnion fun p =>
      compP chal (findR z₁.2.recs p.1 p.2) (findR z₂.2.recs p.1 p.2) p.1 p.2)

/-- A coin computation `p` run through `coinsI` is `p` itself, with the state `s` unchanged. -/
theorem coinsI_sim {σ' α : Type} (p : ProbComp α) (s : σ') :
    (simulateQ (coinsI (σ := σ')) p).run s = (fun x => (x, s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, coinsI_run, bind_map_left,
      ih, map_bind]

end red

end Frost.Plain
