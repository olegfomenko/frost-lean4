import Frost.Inter.Bridge
import Frost.Plain.Analysis

/-!
  # FROST-Interactive: the OMDL reduction and its correctness on a successful local fork

  The reduction gets `2nK + 1` challenges: `X` (the group key) and `(Dᵢⱼ, Eᵢⱼ)` for every
  participant `i` and tuple `j < K`. It draws the corrupted shares `σ`, the honest VRF keys
  `τᵢⱼ = (aᵢⱼ, bᵢⱼ)` and the proof nonces `κ`, so it publishes `(Dᵢⱼ, Eᵢⱼ, aᵢⱼ g, bᵢⱼ g)`, runs
  preprocessing honestly and computes every `ρᵢ = aᵢⱼ + bᵢⱼ H_ρ(m, B)` itself. A response is one
  discrete-log query at `Dᵢⱼ + ρᵢ Eᵢⱼ + (λᵢ,S c) • shareG X σ i` (`ptI`). After the local fork at
  the forgery's `H₂` point it learns `log X` and solves every tuple as in `Frost.Plain`.

  `outBI_good`: on a successful fork without cross collisions the output is every logarithm with
  at most `2nK` distinct queries. The key step: two records of the same tuple with the same `ρ`
  have the same `H_ρ` answer (`b ≠ 0`, checked by the honest signer through its own non-zero
  tuple), hence the same `(m, B)`, the same group commitment (the VRF check fixes every other
  `ρₗ`), and the same `c` (the forgery's point is not a record's), so the same query point.
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}
  [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-! ## The reduction's ingredients -/

/-- The reduction's tuple data: nonce commitments from the challenges, its own VRF keys `τ` and
proof nonces `κ`. -/
def honB (chal : Fin (2 * (n * K) + 1) → G) (τ κ : Fin n → Fin K → F × F) : Hon n F G :=
  ⟨fun i j => if hj : j < K then ((chalPair chal i j).1, (chalPair chal i j).2,
      (τ i ⟨j, hj⟩).1 • S.g, (τ i ⟨j, hj⟩).2 • S.g) else (0, 0, 0, 0),
    fun i j => if hj : j < K then τ i ⟨j, hj⟩ else (0, 0),
    fun i j => tk κ i j⟩

/-- The point whose logarithm is the honest response. -/
noncomputable def ptI (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (i : Fin n) (j : ℕ)
    (B : CLI n G) (ρ c : F) : G :=
  (chalPair chal i j).1 + ρ • (chalPair chal i j).2 + (lamI S B i * c) • shareG S e (chal 0) σ i

/-- The responses of the true discrete-log oracle, plus the share offset's part. -/
noncomputable def respDI (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (i : Fin n) (j : ℕ)
    (B : CLI n G) (ρ c δ : F) : F :=
  dlogOf S.g (ptI S e chal σ i j B ρ c) + lamI S B i * δ * c

/-- The query points of a state's records. -/
noncomputable def ptsOfI (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (st : ISt n F G M) :
    Finset G :=
  (st.recs.map fun r => ptI S e chal σ r.i r.j r.B r.ρ r.c).toFinset

/-- `w = z - λᵢ,S c (sᵢ + δ)` for `log X = y`. -/
noncomputable def wOfI (y : F) (σ : Fin d → F) (r : IRec n F G M) : F :=
  r.z - lamI S r.B r.i * r.c * (shareF S e y σ r.i + r.δ)

/-- Solving tuple `(i, j)` from the records of the two runs, with the true discrete-log oracle. -/
noncomputable def solvePI (chal : Fin (2 * (n * K) + 1) → G) (y : F) (σ : Fin d → F)
    (r₁ r₂ : Option (IRec n F G M)) (i : Fin n) (j : ℕ) : F × F :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      (wOfI S e y σ a - a.ρ * ((wOfI S e y σ a - wOfI S e y σ b) / (a.ρ - b.ρ)),
        (wOfI S e y σ a - wOfI S e y σ b) / (a.ρ - b.ρ))
    else (wOfI S e y σ a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | some a, none =>
    (wOfI S e y σ a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, some b =>
    (wOfI S e y σ b - b.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, none => (dlogOf S.g (chalPair chal i j).1, dlogOf S.g (chalPair chal i j).2)

/-- The points queried when solving. -/
def compPI (chal : Fin (2 * (n * K) + 1) → G) (r₁ r₂ : Option (IRec n F G M)) (i : Fin n)
    (j : ℕ) : Finset G :=
  match r₁, r₂ with
  | some a, some b => if a.ρ ≠ b.ρ then ∅ else {(chalPair chal i j).2}
  | some _, none => {(chalPair chal i j).2}
  | none, some _ => {(chalPair chal i j).2}
  | none, none => {(chalPair chal i j).1, (chalPair chal i j).2}

/-- The record of tuple `(i, j)`, if any. -/
def findRI (L : List (IRec n F G M)) (i : Fin n) (j : ℕ) : Option (IRec n F G M) :=
  L.find? fun r => decide (r.i = i ∧ r.j = j)

/-- A pure run of the reduction's game. -/
noncomputable def runPI (A : IForger n π F G M) (ω : A.Tape) (H : IDom n π F G M → F)
    (chal : Fin (2 * (n * K) + 1) → G) (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) :
    (M × G × F) × ISt n F G M :=
  gamePI S e (K := K) A ω (honB S chal τ κ) H (respDI S e chal σ) (csB e σ) (chal 0)
    (shareG S e (chal 0) σ)

/-- The reduction's output and queried points, with the true discrete-log oracle. -/
noncomputable def outBI (A : IForger n π F G M) (ω : A.Tape) (chal : Fin (2 * (n * K) + 1) → G)
    (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) (H : IDom n π F G M → F) (c' : F) :
    (Fin (2 * (n * K) + 1) → F) × Finset G :=
  let z₁ := runPI S e A ω H chal σ τ κ
  let x : IDom n π F G M := pTwo z₁.1.2.1 (chal 0 + z₁.2.off.1 • S.g) z₁.1.1
  let z₂ := runPI S e A ω (Function.update H x c') chal σ τ κ
  let y := (z₁.1.2.2 - z₂.1.2.2) / (H x - c') - z₁.2.off.1
  (assemble y fun i j => solvePI S e chal y σ (findRI z₁.2.recs i j) (findRI z₂.2.recs i j) i j,
    ∅ ∪ ptsOfI S e chal σ z₁.2 ∪ ptsOfI S e chal σ z₂.2 ∪ (allPairs K).biUnion fun p =>
      compPI chal (findRI z₁.2.recs p.1 p.2) (findRI z₂.2.recs p.1 p.2) p.1 p.2)

/-! ## The reduction's game is the real game -/

/-- The secrets encoded by the challenge logarithms and the VRF keys. -/
def nsI (xs : Fin (2 * (n * K) + 1) → F) (τ : Fin n → Fin K → F × F) :
    Fin n → Fin K → F × F × F × F := fun i j =>
  ((nsOf xs i j).1, (nsOf xs i j).2, (τ i j).1, (τ i j).2)

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem honB_eq (xs : Fin (2 * (n * K) + 1) → F) (τ κ : Fin n → Fin K → F × F) :
    honB S (fun i => xs i • S.g) τ κ = honR S (nsI xs τ) κ := by
  unfold honB honR
  congr 1
  · funext i j
    unfold pubOf tsec
    split_ifs with hj
    · rw [chalPair_lt S xs i hj]; rfl
    · simp
  · funext i j
    unfold tsec
    split_ifs <;> rfl

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem ptI_eq (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F) (τ : Fin n → Fin K → F × F)
    (i : Fin n) (j : ℕ) (B : CLI n G) (ρ c : F) :
    ptI S e (fun i => xs i • S.g) σ i j B ρ c =
      respRI S (nsI xs τ) (shareF S e (xs 0) σ) i j B ρ c 0 • S.g := by
  unfold ptI respRI
  rw [show (fun i => xs i • S.g) 0 = xs 0 • S.g from rfl, shareG_eq]
  unfold tsec
  split_ifs with hj
  · rw [chalPair_lt S xs i hj]
    simp only [add_zero, add_smul, smul_smul, nsI, nsOf]
    congr 2
    all_goals ring_nf
  · unfold chalPair
    rw [dite_eq_right hj]
    simp only [add_zero, smul_zero, zero_add, zero_mul, smul_smul]
    congr 1; ring

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem respDI_eq (hinj : Function.Injective (· • S.g : F → G)) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) (τ : Fin n → Fin K → F × F) :
    respDI S e (fun i => xs i • S.g) σ = respRI S (nsI xs τ) (shareF S e (xs 0) σ) := by
  classical
  funext i j B ρ c δ
  unfold respDI
  rw [ptI_eq S e xs σ τ, dlogOf_smul hinj]
  unfold respRI; ring

variable [SampleableType F] [Fintype G] [Fintype M]

omit [DecidableEq M] [SampleableType F] [Fintype G] [Fintype M] in
/-- **The reduction's game is the real game** with the dealer's polynomial through `(0, xs 0)`
and `(pt (e j), σ j)` and secrets `nsI xs τ`. -/
theorem runPI_eq (hinj : Function.Injective (· • S.g : F → G)) (A : IForger n π F G M)
    (ω : A.Tape) (H : IDom n π F G M → F) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F)
    (τ κ : Fin n → Fin K → F × F) :
    runPI S e A ω H (fun i => xs i • S.g) σ τ κ =
      gamePI S e (K := K) A ω (honR S (nsI xs τ) κ) H (respRI S (nsI xs τ) (shareF S e (xs 0) σ))
        (corrupt e (shareF S e (xs 0) σ)) (xs 0 • S.g)
        (fun i => shareF S e (xs 0) σ i • S.g) := by
  unfold runPI
  rw [honB_eq, respDI_eq S e hinj xs σ τ, corrupt_shareF]
  congr 1
  funext i
  exact shareG_eq S e _ _ _

/-- The game for the reduction's secrets. -/
noncomputable def oaRI (A : IForger n π F G M) (ω : A.Tape) (xs : Fin (2 * (n * K) + 1) → F)
    (σ : Fin d → F) (τ κ : Fin n → Fin K → F × F) : OracleComp (IH n π F G M) (IRes n F G M) :=
  oaI S e A ω (shareF S e (xs 0) σ) (xs 0 • S.g) (nsI xs τ) κ

omit [Fintype G] [Fintype M] [SampleableType F] in
/-- Against a fixed function `H`, the output of the real game for the reduction's secrets (`oaRI`)
is the result `resPI` of the reduction's pure run `runPI` on the challenges `xs i • g`
(`oaI_out`, then `runPI_eq`). `outBI_good` uses it for both runs of the fork. -/
theorem outH_oaRI [Finite M] [Finite G] (hinj : Function.Injective (· • S.g : F → G))
    (A : IForger n π F G M)
    (ω : A.Tape) (H : IDom n π F G M → F) (xs : Fin (2 * (n * K) + 1) → F) (σ : Fin d → F)
    (τ κ : Fin n → Fin K → F × F) :
    outH H (oaRI S e A ω xs σ τ κ) = resPI S H (xs 0 • S.g)
      (runPI S e A ω H (fun i => xs i • S.g) σ τ κ) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  unfold oaRI; rw [oaI_out, runPI_eq S e hinj]

end Frost.Inter
