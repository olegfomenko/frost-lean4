import Frost.Plain.Suf3.Coll

/-!
  # Plain FROST with fewer corruptions: the reduction with several unknown key dimensions

  The game has `c` corrupted participants `e` and threshold `c + m + 1`, so `m + 1` dimensions of
  the dealer's polynomial are unknown to the forger. The OMDL challenges are `X` (the value at `0`,
  used as the group key), a pair `(Dᵢⱼ, Eᵢⱼ)` per participant and index, and the shares `Xₐ` of
  `m` honest *anchors* `e' (c + a)`, where `e'` extends `e`. The reduction draws the corrupted
  shares `σ`; every share is then an affine function of the challenges, computable in the exponent
  (`shareGG`, Lagrange interpolation through `0`, the corrupted points and the anchors). It
  answers each signing request with one discrete-log query at
  `Dᵢⱼ + ρ Eᵢⱼ + (λᵢ,S c) • Yᵢ` (`ptA`), as in `Frost.Plain.Reduction`.

  After the local fork at the forgery's `H₂` point, a signer that answered the forged request in
  both runs (a *double*: same pair, same `ρ`, different `c`) reveals its share (`dShare`). The
  reduction knows the polynomial at `0` (from the two forgeries), at the corrupted points, at the
  doubles' points, and queries the shares of enough further anchors (`qList`) to have `c + m + 1`
  points; it interpolates (`recon`) and then solves every pair as before.

  Checked claims: `eA_anchor_honest`, `shareGG_eq`, `respDA_eq`, `corrupt_shareA`, `runPA_eq`.
-/

open OracleComp OracleSpec Polynomial

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c m π K : ℕ}

section red

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n)

/-- The main part of the challenge vector: `X` and the nonce pairs. -/
def cmA (chal : Fin (2 * (n * K) + m + 1) → G) : Fin (2 * (n * K) + 1) → G :=
  fun i => chal ⟨i.val, by omega⟩

/-- The anchors' challenges. -/
def caA (chal : Fin (2 * (n * K) + m + 1) → G) (a : Fin m) : G :=
  chal ⟨2 * (n * K) + 1 + a.val, by omega⟩

/-- The anchor `a`. -/
def ancA (a : Fin m) : Fin n := e' (Fin.natAdd c a)

/-- The values at the interpolation nodes, in the exponent: `σ` at the corrupted points, the
anchors' challenges at the anchors. -/
def sigG (σ : Fin c → F) (chal : Fin (2 * (n * K) + m + 1) → G) : Fin (c + m) → G :=
  Fin.addCases (fun j => σ j • S.g) (fun a => caA chal a)

/-- The share of `i` in the exponent, for `X` at `0` and `σG` at the nodes `e'`. -/
noncomputable def shareGG (X : G) (σG : Fin (c + m) → G) (i : Fin n) : G :=
  kap S e' (S.pt i) none • X + ∑ k, kap S e' (S.pt i) (some k) • σG k

/-- The point whose logarithm is the honest response. -/
noncomputable def ptA (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ cc : F) : G :=
  (chalPair (cmA chal) i j).1 + ρ • (chalPair (cmA chal) i j).2 +
    (lamS S B i * cc) • shareGG S e' (cmA chal 0) (sigG S σ chal) i

/-- The responses of the true discrete-log oracle, plus the share offset's part. -/
noncomputable def respDA (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) (i : Fin n)
    (j : ℕ) (B : CL n G) (ρ cc δ : F) : F :=
  dlogOf S.g (ptA S e' chal σ i j B ρ cc) + lamS S B i * δ * cc

/-- The query points of a state's records. -/
noncomputable def ptsA (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F)
    (st : PSt n F G M) : Finset G :=
  (st.recs.map fun r => ptA S e' chal σ r.i r.j r.B r.ρ r.c).toFinset

/-- A double: the same pair answered with the same binding factor and different challenges. -/
def isDbl (a b : Rec n F G M) : Prop := a.ρ = b.ρ ∧ a.c ≠ b.c

instance (a b : Rec n F G M) : Decidable (isDbl a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The share revealed by a double. -/
noncomputable def dShare (a b : Rec n F G M) : F :=
  ((a.z - b.z) / lamS S a.B a.i - a.δ * a.c + b.δ * b.c) / (a.c - b.c)

/-- The share of `i` revealed by one of its doubles, if any. -/
noncomputable def dval (L₁ L₂ : List (Rec n F G M)) (i : Fin n) : Option F :=
  (pairsL n K).findSome? fun p =>
    if p.1 = i then
      match findR L₁ p.1 p.2, findR L₂ p.1 p.2 with
      | some a, some b => if isDbl a b then some (dShare S a b) else none
      | _, _ => none
    else none

/-- The signers with a double. -/
noncomputable def Dset (L₁ L₂ : List (Rec n F G M)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (dval S (K := K) L₁ L₂ i).isSome

/-- The anchors whose shares are queried: the first `m − |D|` anchors without a double. -/
noncomputable def qList (L₁ L₂ : List (Rec n F G M)) : List (Fin m) :=
  ((List.finRange m).filter fun a => ancA e' a ∉ Dset S (K := K) L₁ L₂).take
    (m - (Dset S (K := K) L₁ L₂).card)

/-- The interpolation nodes: `0`, the corrupted points, the doubles and the queried anchors. -/
noncomputable def Nset (L₁ L₂ : List (Rec n F G M)) : Finset (Option (Fin n)) :=
  insert none ((corrSet e ∪ Dset S (K := K) L₁ L₂ ∪
    ((qList S e' (K := K) L₁ L₂).map (ancA e')).toFinset).map Function.Embedding.some)

/-- The point of a node. -/
def nodeO (o : Option (Fin n)) : F := o.elim 0 S.pt

/-- The anchor index of a participant, if it is one. -/
def ancIdx (i : Fin n) : Option (Fin m) := (List.finRange m).find? fun a => ancA e' a = i

/-- The values at the nodes, as the reduction computes them. -/
noncomputable def valsA (y : F) (σ : Fin c → F) (av : Fin m → F)
    (L₁ L₂ : List (Rec n F G M)) : Option (Fin n) → F
  | none => y
  | some i =>
    if i ∈ corrSet e then csB e σ i else
    match dval S (K := K) L₁ L₂ i with
    | some v => v
    | none => (ancIdx e' i).elim 0 av

/-- **The reconstructed polynomial.** -/
noncomputable def recon (y : F) (σ : Fin c → F) (av : Fin m → F)
    (L₁ L₂ : List (Rec n F G M)) : F[X] :=
  Lagrange.interpolate (Nset S e e' (K := K) L₁ L₂) (nodeO S) (valsA S e e' (K := K) y σ av L₁ L₂)

/-- `w = z − λᵢ,S c (sᵢ + δ)`. -/
noncomputable def wOfA (sh : Fin n → F) (r : Rec n F G M) : F :=
  r.z - lamS S r.B r.i * r.c * (sh r.i + r.δ)

/-- Solving pair `(i, j)` from the records of the two runs, given the shares `sh`. -/
noncomputable def solvePA (chal : Fin (2 * (n * K) + 1) → G) (sh : Fin n → F)
    (r₁ r₂ : Option (Rec n F G M)) (i : Fin n) (j : ℕ) : F × F :=
  match r₁, r₂ with
  | some a, some b =>
    if a.ρ ≠ b.ρ then
      (wOfA S sh a - a.ρ * ((wOfA S sh a - wOfA S sh b) / (a.ρ - b.ρ)),
        (wOfA S sh a - wOfA S sh b) / (a.ρ - b.ρ))
    else (wOfA S sh a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | some a, none =>
    (wOfA S sh a - a.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, some b =>
    (wOfA S sh b - b.ρ * dlogOf S.g (chalPair chal i j).2, dlogOf S.g (chalPair chal i j).2)
  | none, none => (dlogOf S.g (chalPair chal i j).1, dlogOf S.g (chalPair chal i j).2)

/-- The answer vector: `y`, the pairs, then the anchors' shares. -/
def assembleA (y : F) (sol : Fin n → ℕ → F × F) (κ : Fin m → F) :
    Fin (2 * (n * K) + m + 1) → F := fun idx =>
  if h : idx.val < 2 * (n * K) + 1 then assemble y sol ⟨idx.val, h⟩
  else κ ⟨idx.val - (2 * (n * K) + 1), by omega⟩

variable [Fintype G] [Fintype M]

/-- A pure run of the reduction's game. -/
noncomputable def runPA (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) : (M × G × F) × PSt n F G M :=
  gameP e (K := K) S.g A ω H (chalPair (cmA chal)) (respDA S e' chal σ) (csB e σ) (cmA chal 0)
    (shareGG S e' (cmA chal 0) (sigG S σ chal))

/-- **The reduction's output and queried points**, with the true discrete-log oracle. -/
noncomputable def outBA (A : PForger n π F G M) (ω : A.Tape)
    (chal : Fin (2 * (n * K) + m + 1) → G) (σ : Fin c → F) (H : PD n G M → F) (c' : F) :
    (Fin (2 * (n * K) + m + 1) → F) × Finset G :=
  let z₁ := runPA S e e' A ω H chal σ
  let x : PD n G M := .inr (z₁.1.2.1, cmA chal 0 + z₁.2.off.1 • S.g, z₁.1.1)
  let z₂ := runPA S e e' A ω (Function.update H x c') chal σ
  let y := (z₁.1.2.2 - z₂.1.2.2) / (H x - c') - z₁.2.off.1
  let P := recon S e e' (K := K) y σ (fun a => dlogOf S.g (caA chal a)) z₁.2.recs z₂.2.recs
  (assembleA y (fun i j => solvePA S (cmA chal) (fun i => P.eval (S.pt i)) (findR z₁.2.recs i j)
      (findR z₂.2.recs i j) i j) (fun a => P.eval (S.pt (ancA e' a))),
    ptsA S e' chal σ z₁.2 ∪ ptsA S e' chal σ z₂.2 ∪ (allPairs K).biUnion (fun p =>
      compP (cmA chal) (findR z₁.2.recs p.1 p.2) (findR z₂.2.recs p.1 p.2) p.1 p.2) ∪
      ((qList S e' (K := K) z₁.2.recs z₂.2.recs).map (caA chal)).toFinset)

end red

/-! ## Algebra of the embedding -/

section alg

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx)
  (e : Fin c ↪ Fin n) (e' : Fin (c + m) ↪ Fin n) (he' : ∀ j, e' (Fin.castAdd m j) = e j)

include he' in
omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- The anchors are honest. -/
theorem eA_anchor_honest (a : Fin m) : ancA e' a ∉ corrSet e := by
  intro h
  simp only [corrSet, Finset.mem_map, Finset.mem_univ, true_and] at h
  obtain ⟨j, hj⟩ := h
  rw [← he'] at hj
  have := e'.injective hj
  exact absurd this (by
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega)

/-- The full value vector at the nodes: `σ`, then the anchors' values. -/
def sigF (σ : Fin c → F) (κ : Fin m → F) : Fin (c + m) → F := Fin.addCases σ κ

/-- The anchors' values of a challenge vector. -/
def xsAnc (xs : Fin (2 * (n * K) + m + 1) → F) (a : Fin m) : F :=
  xs ⟨2 * (n * K) + 1 + a.val, by omega⟩

/-- The main part of a challenge vector of logarithms. -/
def xsMain (xs : Fin (2 * (n * K) + m + 1) → F) : Fin (2 * (n * K) + 1) → F :=
  fun i => xs ⟨i.val, by omega⟩

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem cmA_smul (xs : Fin (2 * (n * K) + m + 1) → F) :
    cmA (fun i => xs i • S.g) = fun i => xsMain xs i • S.g := rfl

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem sigG_smul (σ : Fin c → F) (xs : Fin (2 * (n * K) + m + 1) → F) (k : Fin (c + m)) :
    sigG S σ (fun i => xs i • S.g) k = sigF σ (xsAnc xs) k • S.g := by
  induction k using Fin.addCases with
  | left j => simp [sigG, sigF]
  | right a => simp [sigG, sigF, caA, xsAnc]

omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
/-- **The shares in the exponent are the shares of the interpolated polynomial.** -/
theorem shareGG_eq (y : F) (v : Fin (c + m) → F) (σG : Fin (c + m) → G)
    (hv : ∀ k, σG k = v k • S.g) (i : Fin n) :
    shareGG S e' (y • S.g) σG i = shareF S e' y v i • S.g := by
  rw [shareF_eq_sum]; unfold shareGG
  simp only [hv, smul_smul, add_smul, Finset.sum_smul]

omit [DecidableEq M] [DecidableEq G] [DecidableEq F] in
theorem respDA_eq (hinj : Function.Injective (· • S.g : F → G))
    (xs : Fin (2 * (n * K) + m + 1) → F) (σ : Fin c → F) :
    respDA S e' (fun i => xs i • S.g) σ =
      respR S (nsOf (xsMain xs)) (shareF S e' (xs 0) (sigF σ (xsAnc xs))) := by
  funext i j B ρ cc δ
  unfold respDA ptA
  rw [cmA_smul, chalPair_eq S (xsMain xs)]
  have hY : (fun i => xsMain xs i • S.g) 0 = xs 0 • S.g := rfl
  rw [hY, shareGG_eq S e' (xs 0) (sigF σ (xsAnc xs)) _ (sigG_smul S σ xs)]
  unfold cpair respR
  rw [show ((nonce (nsOf (xsMain xs)) i j).1 • S.g + ρ • (nonce (nsOf (xsMain xs)) i j).2 • S.g +
      (lamS S B i * cc) • shareF S e' (xs 0) (sigF σ (xsAnc xs)) i • S.g) =
      ((nonce (nsOf (xsMain xs)) i j).1 + (nonce (nsOf (xsMain xs)) i j).2 * ρ +
        lamS S B i * shareF S e' (xs 0) (sigF σ (xsAnc xs)) i * cc) • S.g by
    simp only [add_smul, smul_smul]
    congr 1
    · congr 1; rw [mul_comm]
    · ring_nf]
  rw [dlogOf_smul hinj]
  ring

include he' in
omit [DecidableEq G] [DecidableEq M] [DecidableEq F] in
theorem corrupt_shareA (y : F) (σ : Fin c → F) (κ : Fin m → F) :
    corrupt e (shareF S e' y (sigF σ κ)) = csB e σ := by
  funext l
  unfold corrupt csB corrSet
  cases hf : (List.finRange c).find? (fun j => decide (e j = l)) with
  | some j =>
    have hj : e j = l := by simpa using List.find?_some hf
    subst hj
    simp only [Finset.mem_map, Finset.mem_univ, true_and, exists_apply_eq_apply, ite_true]
    rw [← he', shareF_node]
    simp [sigF]
  | none =>
    have hn : ∀ j, e j ≠ l := by
      intro j hj
      have := List.find?_eq_none.1 hf j (List.mem_finRange j)
      simp [hj] at this
    simp [hn]

variable [Fintype G] [Fintype M]

include he' in
omit [Fintype G] [Fintype M] [DecidableEq M] [DecidableEq F] in
/-- **The reduction's game is the real game** (the analogue of `runP_eq`), when `e'` extends `e`:
the dealer's polynomial is the one through `(0, xs 0)`, the corrupted shares `σ` and the anchors'
values `xsAnc xs`, and the nonces are `nsOf (xsMain xs)`. -/
theorem runPA_eq (hinj : Function.Injective (· • S.g : F → G)) (A : PForger n π F G M)
    (ω : A.Tape) (H : PD n G M → F) (xs : Fin (2 * (n * K) + m + 1) → F) (σ : Fin c → F) :
    runPA S e e' A ω H (fun i => xs i • S.g) σ =
      gameP e (K := K) S.g A ω H (cpair S (nsOf (xsMain xs)))
        (respR S (nsOf (xsMain xs)) (shareF S e' (xs 0) (sigF σ (xsAnc xs))))
        (corrupt e (shareF S e' (xs 0) (sigF σ (xsAnc xs)))) (xs 0 • S.g)
        (fun i => shareF S e' (xs 0) (sigF σ (xsAnc xs)) i • S.g) := by
  classical
  unfold runPA
  rw [corrupt_shareA S e e' he', respDA_eq S e' hinj, cmA_smul, chalPair_eq S (xsMain xs)]
  congr 1
  funext i
  exact shareGG_eq S e' (xs 0) (sigF σ (xsAnc xs)) _ (sigG_smul S σ xs) i

end alg

end Frost.Plain
