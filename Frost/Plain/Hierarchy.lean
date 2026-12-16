import Frost.Plain.Theorem

/-!
  # The unforgeability hierarchy of Bellare–Crites–Komlo–Maller–Tessaro–Zhu (CRYPTO 2022)

  The notions TS-UF-0 … TS-UF-4 and TS-SUF-2 … TS-SUF-4 differ in which forgeries are *trivial*.
  The definitions follow the paper's game as restated by Wang, Tan, Chow, Chan, Zhao (arXiv
  2610.02805, Fig. 1 and Table 1, with Cremers et al.'s strengthened `tf₄`); the original paper's
  text was not available to check against. For a final state of the trusted-dealer game, a
  *leader request* `lr = (m, B)` (message and commitment list), and the forgery `(m*, R*, z*)`:

  * `S₁(m)`: honest participants that answered some request on `m`;
  * `S₂(lr)`: honest participants that answered `lr`;
  * `S₃(lr)`: honest members of `lr`'s signing set whose token in `lr` is one they published;
  * `S₄(lr)`: honest members of `lr`'s signing set;
  * `tf₀(m) : S₁(m) ≠ ∅`, `tf₁(m) : |S₁(m)| ≥ t − |CS|`, `tf₂(lr) : |S₂(lr)| ≥ t − |CS|`,
    `tf₃ = tf₂ ∧ S₂ = S₃`, `tf₄ = tf₂ ∧ S₂ = S₃ = S₄`;
  * strong verification `SVf(lr, σ)`: `σ`'s commitment is the one the honest signers computed for
    `lr` (`RofLR`).

  TS-UF-k is won by a valid forgery that is not trivial; TS-SUF-k by a valid forgery for which no
  request on `m*` is trivial *and* strongly verifies.

  Checked claims (with `|CS| = t − 1`, the corruption model of `Frost.Plain.Game`):

  * `winSUF2_iff`: on game outputs, TS-SUF-2's win condition is `Frost.Plain.Win`;
  * `win_of_UF`, `winSUF_of_UF`, `winSUF_anti`: the implications between the notions;
  * `plainFrost_tsSuf2`: plain FROST is TS-SUF-2 secure under OMDL, with the bound of
    `plainFrost_omdl` (since `tsSufGame 2 = realGame` in probability, `tsSufGame2_eq`).

  TS-SUF-3 and TS-SUF-4 are *not* proved here: they also count as non-trivial a forgery on a
  request that some honest signers answered while another honest member (with a published token)
  did not, and the reduction of `Frost.Plain.Theorem` does not cover that case. `Frost/Plain/Suf3/`
  proves TS-SUF-3u (TS-SUF-3 with tokens counted only while unused), for any number of
  corruptions, and hence TS-SUF-2 with fewer than `t − 1` corruptions.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

section defs

variable [DecidableEq G] [DecidableEq M] (e : Fin d ↪ Fin n)

/-- A leader request: a message and a commitment list. -/
abbrev LR (n : ℕ) (G M : Type) := M × CL n G

/-- Honest participants that answered a request on `m`. -/
def S1 (st : PSt n F G M) (m : M) : Finset (Fin n) :=
  ((st.recs.filter fun r => decide (r.m = m)).map Rec.i).toFinset

/-- Honest participants that answered `lr`. -/
def S2 (st : PSt n F G M) (lr : LR n G M) : Finset (Fin n) :=
  ((st.recs.filter fun r => decide (r.m = lr.1 ∧ r.B = lr.2)).map Rec.i).toFinset

/-- Honest members of `lr`'s signing set whose token in `lr` is one they published. -/
def S3 (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ corrSet e ∧ ∃ j < st.pub i, lr.2 i = some (cp i j)

/-- Honest members of `lr`'s signing set. -/
def S4 (lr : LR n G M) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ corrSet e ∧ (lr.2 i).isSome

/-- The group commitment the honest signers computed for `lr`, if one answered it. -/
def RofLR (st : PSt n F G M) (lr : LR n G M) : Option G :=
  (st.recs.find? fun r => decide (r.m = lr.1 ∧ r.B = lr.2)).map Rec.R

/-- The triviality predicates `tf₂`, `tf₃`, `tf₄` for a request, with `|CS| = d`, `t = d + 1`. -/
def trivLR (k : ℕ) (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M) : Prop :=
  1 ≤ (S2 st lr).card ∧ (3 ≤ k → S2 st lr = S3 e cp st lr) ∧ (4 ≤ k → S3 e cp st lr = S4 e lr)

/-- **TS-SUF-k** win (`k = 2, 3, 4`): valid, and no request on the forgery's message is trivial
and strongly verifies. -/
def WinSUF (S : Setup n F G Ctx) (k : ℕ) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (v : F) :
    Prop :=
  r.z • S.g = r.R + v • r.Y ∧
    ¬ ∃ lr : LR n G M, lr.1 = r.m ∧ trivLR e k cp r.st lr ∧ RofLR r.st lr = some r.R

/-- **TS-UF-k** win (`k = 2, 3, 4`): valid, and no request on the forgery's message is trivial. -/
def WinUF (S : Setup n F G Ctx) (k : ℕ) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (v : F) :
    Prop :=
  r.z • S.g = r.R + v • r.Y ∧ ¬ ∃ lr : LR n G M, lr.1 = r.m ∧ trivLR e k cp r.st lr

/-- **TS-UF-0** win (= TS-UF-1 when `t − |CS| = 1`): valid, and no honest participant answered a
request on the message (KG20's EUF-CMA). -/
def WinUF0 (S : Setup n F G Ctx) (r : PRes n F G M) (v : F) : Prop :=
  r.z • S.g = r.R + v • r.Y ∧ S1 r.st r.m = ∅

omit [DecidableEq G] [Field F] [AddCommGroup G] [Module F G] in
theorem S1_eq_empty {st : PSt n F G M} {m : M} : S1 st m = ∅ ↔ ∀ q ∈ st.recs, q.m ≠ m := by
  unfold S1
  rw [List.toFinset_eq_empty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  simp

omit [DecidableEq G] in
/-- KG20's notion implies the strong one (`Frost.Plain.Win`). -/
theorem win_of_UF0 (S : Setup n F G Ctx) (r : PRes n F G M) (v : F) (h : WinUF0 S r v) :
    Win S r v :=
  ⟨fun q hq hqm => S1_eq_empty.1 h.2 q hq hqm.1, h.1⟩

/-- Weak notions imply strong ones. -/
theorem winSUF_of_UF (S : Setup n F G Ctx) (k : ℕ) (cp : Fin n → ℕ → G × G) (r : PRes n F G M)
    (v : F) (h : WinUF e S k cp r v) : WinSUF e S k cp r v :=
  ⟨h.1, fun ⟨lr, h1, h2, _⟩ => h.2 ⟨lr, h1, h2⟩⟩

/-- Higher levels have fewer trivial forgeries. -/
theorem winSUF_anti (S : Setup n F G Ctx) {k k' : ℕ} (hk : k ≤ k') (cp : Fin n → ℕ → G × G)
    (r : PRes n F G M) (v : F) (h : WinSUF e S k cp r v) : WinSUF e S k' cp r v := by
  refine ⟨h.1, fun ⟨lr, h1, ⟨h2, h3, h4⟩, h5⟩ =>
    h.2 ⟨lr, h1, ⟨h2, fun hk3 => ?_, fun hk4 => ?_⟩, h5⟩⟩
  · exact h3 (le_trans hk3 hk)
  · exact h4 (le_trans hk4 hk)

end defs

section bridge

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

omit [DecidableEq F] in
/-- **TS-SUF-2 is the strong win condition** on game outputs (with `|CS| = t − 1`): the honest
records of one request all carry its group commitment. -/
theorem winSUF2_iff (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (st : PSt n F G M)
    (hI : RecInv e (K := K) g H cp resp Y st) (m : M) (R : G) :
    (¬ ∃ lr : LR n G M, lr.1 = m ∧ trivLR e 2 cp st lr ∧ RofLR st lr = some R) ↔
      ∀ q ∈ st.recs, ¬ (q.m = m ∧ q.R = R) := by
  obtain ⟨-, -, -, -, hr⟩ := hI
  constructor
  · intro h q hq ⟨hqm, hqR⟩
    apply h
    refine ⟨(m, q.B), rfl, ⟨?_, by omega, by omega⟩, ?_⟩
    · apply Finset.card_pos.2
      refine ⟨q.i, ?_⟩
      simp only [S2, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨q, ⟨hq, by simp [hqm]⟩, rfl⟩
    · unfold RofLR
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
        ⟨q, hq, by simp [hqm]⟩ : (st.recs.find? fun r => decide (r.m = (m, q.B).1 ∧
          r.B = (m, q.B).2)).isSome)
      rw [hq']
      have h1 := List.mem_of_find?_eq_some hq'
      have h2 : q'.m = m ∧ q'.B = q.B := by simpa using List.find?_some hq'
      simp only [Option.map_some, Option.some.injEq]
      rw [(hr q' h1).2.2.2.2.1, h2.1, h2.2, ← hqR, (hr q hq).2.2.2.2.1, hqm]
  · rintro h ⟨lr, hlr, ⟨hc, -, -⟩, hR⟩
    unfold RofLR at hR
    obtain ⟨q, hq, hqR⟩ := Option.map_eq_some_iff.1 hR
    have h1 := List.mem_of_find?_eq_some hq
    have h2 : q.m = lr.1 ∧ q.B = lr.2 := by simpa using List.find?_some hq
    exact h q h1 ⟨h2.1.trans hlr, hqR⟩

omit [DecidableEq F] in
theorem winSUF2_out_iff (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F) (v : F) :
    WinSUF e S 2 (cpair S ns) (outH H (oaGame S e A ω sh Y ns)) v ↔
      Win S (outH H (oaGame S e A ω sh Y ns)) v := by
  classical
  rw [oaGame_out]
  have hI := gameP_recInv e (K := K) S.g A ω H (cpair S ns) (respR S ns sh) (corrupt e sh) Y
    (fun i => sh i • S.g)
  unfold WinSUF Win
  rw [and_comm]
  exact and_congr (winSUF2_iff e S.g H (cpair S ns) (respR S ns sh) Y _ hI _ _) Iff.rfl

variable [SampleableType F] [Fintype G] [Fintype M]

open Classical in
/-- **The TS-SUF-k game of plain FROST** (trusted dealer, `|CS| = t − 1`). -/
noncomputable def tsSufGame (k : ℕ) (A : PForger n π F G M) : ProbComp Bool := do
  let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
  let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
  let ω ← A.gen
  let r ← (simulateQ (PH n F G M).randomOracle
    (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).run' ∅
  pure (decide (WinSUF e S k (cpair S ns) r r.c))

omit [DecidableEq F] [Fintype G] [Fintype M] in
/-- **The TS-SUF-2 game is the strong-win game.** -/
theorem tsSufGame2_eq [Finite M] [Finite G] (A : PForger n π F G M) :
    Pr{let b ← tsSufGame (K := K) S e 2 A}[b = true] =
      Pr{let b ← realGame (K := K) S e A}[b = true] := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  classical
  have key : ∀ (P : PRes n F G M → Prop) [DecidablePred P] (f : Fin (d + 1) → F)
      (ns : Fin n → Fin K → F × F) (ω : A.Tape),
      ((simulateQ (PH n F G M).randomOracle (oaGame S e A ω (fun i => evalCoeffs f (S.pt i))
        (f 0 • S.g) ns)).run' ∅ >>= fun r => (pure (decide (P r)) : ProbComp Bool)) =ᵈ
      (($ᵗ (PD n G M → F) : ProbComp _) >>= fun H => pure (decide (P (outH H
        (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns))))) := by
    intro P _ f ns ω
    have := (lazy_eq_eager (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
      ns)).bind_left (fun r => (pure (decide (P r)) : ProbComp Bool))
    rw [bind_map_left] at this
    exact this
  have e1 : tsSufGame (K := K) S e 2 A =ᵈ (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      pure (decide (Win S (outH H (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
        ns)) (outH H (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).c))) := by
    unfold tsSufGame
    refine EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
      EvalDistEq.bind_right _ fun ω => (key _ f ns ω).trans ?_
    simp only [winSUF2_out_iff]
    exact EvalDistEq.refl _
  have e2 : realGame (K := K) S e A =ᵈ (do
      let f ← ($ᵗ (Fin (d + 1) → F) : ProbComp _)
      let ns ← ($ᵗ (Fin n → Fin K → F × F) : ProbComp _)
      let ω ← A.gen
      let H ← ($ᵗ (PD n G M → F) : ProbComp _)
      pure (decide (Win S (outH H (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g)
        ns)) (outH H (oaGame S e A ω (fun i => evalCoeffs f (S.pt i)) (f 0 • S.g) ns)).c))) := by
    unfold realGame
    exact EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun ns =>
      EvalDistEq.bind_right _ fun ω => key _ f ns ω
  rw [e1.prEvent_eq, e2.prEvent_eq]

omit [Fintype G] [Fintype M] in
/-- **Plain FROST is TS-SUF-2 secure under OMDL** (trusted dealer, `t − 1` static corruptions),
with the bound of `plainFrost_omdl`. -/
theorem plainFrost_tsSuf2 [Finite M] [Finite G] [Fintype F]
    (hinj : Function.Injective (· • S.g : F → G))
    (A : PForger n π F G M) {qH qS : ℕ}
    (hH : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => t.isLeft = true) qH)
    (hS : ∀ ω cs Y Ys, (A.main ω cs Y Ys).IsQueryBoundP (fun t => isSignQ t = true) qS) :
    Pr{let b ← tsSufGame (K := K) S e 2 A}[b = true] *
        (Pr{let b ← tsSufGame (K := K) S e 2 A}[b = true] /
          ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞) - (Fintype.card F : ℝ≥0∞)⁻¹) -
      ((2 * ((qH + (n + 1) * qS + 1 : ℕ) : ℝ≥0∞)) ^ 2) * (Fintype.card F : ℝ≥0∞)⁻¹ ≤
      Pr{let b ← omdlExp S.g (2 * (n * K)) (cached (redBL S e A))}[b = true] := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite M
  rw [tsSufGame2_eq]
  exact plainFrost_omdl S e hinj A hH hS

end bridge

end Frost.Plain
