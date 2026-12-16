import Frost.ROM.SeedRO
import ToMathlib.Data.ENNReal.SumSquares
import VCVio.OracleComp.EvalDist.Sum

/-!
  # An eagerly sampled random oracle and the local forking lemma

  A computation `oa` with access to a random oracle `D →ₒ F` is evaluated *deterministically*
  against a fixed function `H : D → F` (`runH`), recording the points it queries, in order of
  their first query (the *log*). With `D` finite, the random oracle is `H` drawn uniformly
  (`lazy_eq_eager` relates this to VCVio's lazily sampled oracle).

  Checked claims:

  * `runH_agree`: two functions that agree except at `x` give the same run until `x` is first
    queried (so the log agrees up to and including `x`).
  * `resample_evalDistEq`: resampling the answer at the `j`-th logged point leaves the uniform
    function uniform.
  * `localFork`: **the local forking lemma** (Bellare–Dai–Li 2019). Rerunning with the answer at
    the target point resampled, and every other answer kept, succeeds twice on the same target with
    distinct answers with probability at least `acc (acc / q − 1/|F|)`.
  * `birthday`: the probability of two distinct logged points with equal answers is at most
    `q² / |F|`.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Frost.Plain

variable {D F α β σ : Type} [DecidableEq D]

/-- Evaluate `oa` against the function `H`, extending the log `L` with each newly queried point. -/
def runH (H : D → F) (oa : OracleComp (D →ₒ F) α) : List D → α × List D :=
  OracleComp.construct (C := fun _ => List D → α × List D)
    (fun a L => (a, L))
    (fun x _ r L => r (H x) (if x ∈ L then L else L ++ [x])) oa

/-- A run of a pure computation returns its value and leaves the log unchanged. -/
@[simp] theorem runH_pure (H : D → F) (a : α) (L : List D) :
    runH H (pure a : OracleComp (D →ₒ F) α) L = (a, L) := rfl

/-- A run answers a query at `x` with `H x`, appends `x` to the log if it is new, and continues
with the continuation. -/
@[simp] theorem runH_query_bind (H : D → F) (x : D) (k : F → OracleComp (D →ₒ F) α)
    (L : List D) :
    runH H ((liftM (OracleSpec.query (spec := D →ₒ F) x) : OracleComp (D →ₒ F) F) >>= k) L =
      runH H (k (H x)) (if x ∈ L then L else L ++ [x]) := rfl

/-- A run of `oa >>= ob` is the run of `oa` followed by the run of `ob` on its output, starting from
the log that `oa` left. -/
theorem runH_bind (H : D → F) (oa : OracleComp (D →ₒ F) α) (ob : α → OracleComp (D →ₒ F) β)
    (L : List D) :
    runH H (oa >>= ob) L = runH H (ob (runH H oa L).1) (runH H oa L).2 := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind x k ih => rw [bind_assoc, runH_query_bind, runH_query_bind, ih]

/-- The log only grows. -/
theorem runH_log_ext (H : D → F) (oa : OracleComp (D →ₒ F) α) :
    ∀ L, ∃ M, (runH H oa L).2 = L ++ M := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro L; exact ⟨[], by simp⟩
  | query_bind x k ih =>
    intro L
    simp only [runH_query_bind]
    split_ifs with hx
    · exact ih _ L
    · obtain ⟨M, hM⟩ := ih (H x) (L ++ [x])
      exact ⟨x :: M, by simp [hM]⟩

/-- The log has no repetitions. -/
theorem runH_log_nodup (H : D → F) (oa : OracleComp (D →ₒ F) α) :
    ∀ L, L.Nodup → (runH H oa L).2.Nodup := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro L hL; simpa using hL
  | query_bind x k ih =>
    intro L hL
    simp only [runH_query_bind]
    split_ifs with hx
    · exact ih _ L hL
    · exact ih _ _ (List.nodup_append.mpr ⟨hL, List.nodup_singleton x,
        by simpa using fun a (ha : a ∈ L) (h : a = x) => hx (h ▸ ha)⟩)

/-- **Prefix lemma.** If `H` and `H'` agree off `x`, the runs agree until `x` is first
queried. -/
theorem runH_agree (H H' : D → F) (x : D) (hag : ∀ y, y ≠ x → H y = H' y)
    (oa : OracleComp (D →ₒ F) α) :
    ∀ L, x ∉ L →
      (x ∉ (runH H oa L).2 → runH H' oa L = runH H oa L) ∧
      (∀ M N, x ∉ M → (runH H oa L).2 = L ++ M ++ x :: N →
        ∃ N', (runH H' oa L).2 = L ++ M ++ x :: N') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro L hL
    refine ⟨fun _ => rfl, fun M N _ hMN => ?_⟩
    simp only [runH_pure] at hMN
    have := congrArg List.length hMN
    simp at this
  | query_bind y k ih =>
    intro L hL
    simp only [runH_query_bind]
    by_cases hyx : y = x
    · subst hyx
      simp only [hL, ite_false]
      obtain ⟨R, hR⟩ := runH_log_ext H (k (H y)) (L ++ [y])
      refine ⟨fun h => absurd (by rw [hR]; simp) h, fun M N hM hMN => ?_⟩
      obtain ⟨R', hR'⟩ := runH_log_ext H' (k (H' y)) (L ++ [y])
      rw [hR] at hMN
      simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append] at hMN
      cases M with
      | nil => exact ⟨R', by simp [hR']⟩
      | cons m M =>
        simp only [List.cons_append, List.cons.injEq] at hMN
        exact absurd (hMN.1 ▸ List.mem_cons_self) hM
    · rw [← hag y hyx]
      by_cases hyL : y ∈ L
      · rw [ite_eq_left hyL]
        exact ih (H y) L hL
      · rw [ite_eq_right hyL]
        have hL1 : x ∉ L ++ [y] := by simp [hL, Ne.symm hyx]
        obtain ⟨ih1, ih2⟩ := ih (H y) _ hL1
        refine ⟨ih1, fun M N hM hMN => ?_⟩
        obtain ⟨R, hR⟩ := runH_log_ext H (k (H y)) (L ++ [y])
        cases M with
        | nil =>
          rw [hR] at hMN
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
              List.append_cancel_left_eq, List.cons.injEq] at hMN
          exact absurd hMN.1 hyx
        | cons m M =>
          have hmy : m = y := by
            rw [hR] at hMN
            simp only [List.append_assoc, List.cons_append, List.nil_append,
                List.append_cancel_left_eq, List.cons.injEq] at hMN
            exact hMN.1.symm
          subst hmy
          obtain ⟨N', hN'⟩ := ih2 M N (fun h => hM (List.mem_cons_of_mem _ h))
            (by rw [hMN]; simp)
          exact ⟨N', by rw [hN']; simp⟩

/-! ## Logs from the empty start, and resampling one logged answer -/

/-- The log of a run from the empty log. -/
def logH (H : D → F) (oa : OracleComp (D →ₒ F) α) : List D := (runH H oa []).2

/-- The output of a run. -/
def outH (H : D → F) (oa : OracleComp (D →ₒ F) α) : α := (runH H oa []).1

theorem logH_nodup (H : D → F) (oa : OracleComp (D →ₒ F) α) : (logH H oa).Nodup :=
  runH_log_nodup H oa [] List.nodup_nil

/-- Changing the answer at the `j`-th logged point keeps the log up to position `j`. -/
theorem logH_update_prefix (oa : OracleComp (D →ₒ F) α) {H : D → F} {j : ℕ} {x : D}
    (hx : (logH H oa)[j]? = some x) (c : F) :
    ∀ i ≤ j, (logH (Function.update H x c) oa)[i]? = (logH H oa)[i]? := by
  set L0 := logH H oa with hL0
  obtain ⟨hj, hjx⟩ := List.getElem?_eq_some_iff.mp hx
  have hsplit : L0 = L0.take j ++ x :: L0.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j L0]
    rw [List.drop_eq_getElem_cons hj, hjx]
  have hxM : x ∉ L0.take j := by
    intro hm
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
    have hi' : i < j := by simp at hi; omega
    have hnd := logH_nodup H oa
    rw [← hL0] at hnd
    have : L0[i] = L0[j] := by
      rw [hjx, ← hix, List.getElem_take]
    exact absurd ((hnd.getElem_inj_iff).mp this) (by omega)
  have hag : ∀ y, y ≠ x → H y = Function.update H x c y := fun y hy =>
    (Function.update_of_ne hy c H).symm
  obtain ⟨-, h2⟩ := runH_agree H (Function.update H x c) x hag oa [] (by simp)
  obtain ⟨N', hN'⟩ := h2 (L0.take j) (L0.drop (j + 1)) hxM
    (by simp only [List.nil_append]; exact hsplit)
  have hlen : (L0.take j).length = j := by simp; omega
  intro i hi
  change (runH (Function.update H x c) oa []).2[i]? = L0[i]?
  rw [hN', List.nil_append]
  rcases Nat.lt_or_ge i j with hij | hij
  · rw [List.getElem?_append_left (by rw [hlen]; exact hij)]
    simp [hij]
  · have hij' : i = j := le_antisymm hi hij
    subst hij'
    rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
    simp [hx]

/-- Resample the answer at the `j`-th logged point (no change if the log is shorter). -/
def rs (oa : OracleComp (D →ₒ F) α) (j : ℕ) (H : D → F) (c : F) : D → F :=
  match (logH H oa)[j]? with
  | some x => Function.update H x c
  | none => H

/-- The resampling map, recording the old answer: an involution. -/
def phiR (oa : OracleComp (D →ₒ F) α) (j : ℕ) (p : (D → F) × F) : (D → F) × F :=
  match (logH p.1 oa)[j]? with
  | some x => (Function.update p.1 x p.2, p.1 x)
  | none => p

/-- If the log has no `j`-th point, resampling at position `j` leaves `H` unchanged. -/
theorem rs_of_none (oa : OracleComp (D →ₒ F) α) {j : ℕ} {H : D → F} (hx : (logH H oa)[j]? = none)
    (c : F) : rs oa j H c = H := by
  simp [rs, hx]

/-- If the `j`-th logged point is `x`, resampling at position `j` sets the answer at `x` to `c`. -/
theorem rs_of_some (oa : OracleComp (D →ₒ F) α) {j : ℕ} {H : D → F} {x : D}
    (hx : (logH H oa)[j]? = some x) (c : F) : rs oa j H c = Function.update H x c := by
  simp [rs, hx]

theorem logH_rs (oa : OracleComp (D →ₒ F) α) (j : ℕ) (H : D → F) (c : F) :
    (logH (rs oa j H c) oa)[j]? = (logH H oa)[j]? := by
  cases hx : (logH H oa)[j]? with
  | none => rw [rs_of_none oa hx, hx]
  | some x => rw [rs_of_some oa hx, logH_update_prefix oa hx c j le_rfl, hx]

theorem rs_rs (oa : OracleComp (D →ₒ F) α) (j : ℕ) (H : D → F) (c c' : F) :
    rs oa j (rs oa j H c) c' = rs oa j H c' := by
  cases hx : (logH H oa)[j]? with
  | none => rw [rs_of_none oa hx, rs_of_none oa hx]
  | some x =>
    have hx' : (logH (Function.update H x c) oa)[j]? = some x := by
      rw [logH_update_prefix oa hx c j le_rfl, hx]
    rw [rs_of_some oa hx, rs_of_some oa hx', rs_of_some oa hx, Function.update_idem]

theorem phiR_phiR (oa : OracleComp (D →ₒ F) α) (j : ℕ) (p : (D → F) × F) :
    phiR oa j (phiR oa j p) = p := by
  obtain ⟨H, c⟩ := p
  unfold phiR
  cases hx : (logH H oa)[j]? with
  | none => simp [hx]
  | some x =>
    simp only
    rw [logH_update_prefix oa hx c j le_rfl, hx]
    simp

theorem phiR_fst (oa : OracleComp (D →ₒ F) α) (j : ℕ) (H : D → F) (c : F) :
    (phiR oa j (H, c)).1 = rs oa j H c := by
  unfold phiR rs
  cases (logH H oa)[j]? <;> rfl

variable [Fintype D] [SampleableType F]

/-- **Resampling invariance.** -/
theorem resample_evalDistEq (oa : OracleComp (D →ₒ F) α) (j : ℕ) (k : (D → F) → ProbComp β) :
    (do let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F); k (rs oa j H c)) =ᵈ
      (($ᵗ (D → F) : ProbComp _) >>= k) := by
  have hbij : Function.Bijective (phiR oa j) :=
    Function.Involutive.bijective (phiR_phiR oa j)
  have e := SampleableType.map_uniformSample_evalDistEq_of_bijective hbij
  have e2 := EvalDistEq.bind_left (f := fun p : (D → F) × F => k p.1) e
  rw [SampleableType.uniformSample_prod_eq_bind] at e2
  simp only [map_bind, bind_assoc, bind_pure_comp, Functor.map_map] at e2
  refine EvalDistEq.trans ?_ (e2.trans ?_)
  · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, phiR_fst]
    exact EvalDistEq.refl _
  · refine EvalDistEq.bind_right _ fun H => ?_
    simp only [bind_map_left]
    let : MeasurableSpace β := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)

/-- Resampling invariance after a secret draw. -/
theorem resample_evalDistEq' (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (j : ℕ)
    (k : σ → (D → F) → ProbComp β) :
    (do let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F);
        k s (rs (oa s) j H c)) =ᵈ
      (do let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); k s H) :=
  EvalDistEq.bind_right _ fun s => resample_evalDistEq (oa s) j (k s)

/-- **Local fork at a fixed position.** -/
theorem fork_pos (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (j : ℕ)
    (E : σ → (D → F) → Prop) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[E s H] ^ 2 ≤
      Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
        E s H ∧ E s (rs (oa s) j H c)] := by
  let U : ProbComp (D → F) := $ᵗ (D → F)
  let C : ProbComp F := $ᵗ F
  -- resample the first run
  have hR : Pr{let s ← S; let H ← U; let c ← C}[E s H ∧ E s (rs (oa s) j H c)] =
      prEvent (S >>= fun s => U >>= fun H => C >>= fun c0 =>
        (fun c => E s (rs (oa s) j H c0) ∧ E s (rs (oa s) j H c)) <$> C) := by
    have e := resample_evalDistEq' S oa j
      (fun s H => (fun c => E s H ∧ E s (rs (oa s) j H c)) <$> C)
    have := e.prEvent_eq (fun x => x)
    simp only [id_map', rs_rs] at this
    exact this.symm
  -- the marginal of one resampled run
  have hM : Pr{let s ← S; let H ← U}[E s H] =
      prEvent (S >>= fun s => U >>= fun H => (fun c => E s (rs (oa s) j H c)) <$> C) := by
    have e := resample_evalDistEq' S oa j (fun s H => (pure (E s H) : ProbComp Prop))
    have := e.prEvent_eq (fun x => x)
    simp only [id_map'] at this
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact this.symm
  have hJ := prEvent_bind_sq_le_bind_pair (do let s ← S; let H ← U; pure (s, H))
    (fun z => (fun c => E z.1 (rs (oa z.1) j z.2 c)) <$> C) (fun b => b)
  simp only [bind_assoc, pure_bind, map_bind, bind_map_left] at hJ
  rw [hR, hM]
  convert hJ using 2
  · simp only [id_map']
  · simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-! ## Probability helpers -/

section helpers

variable {γ ι : Type}

/-- Disjoint events implying `Q` have total probability at most that of `Q`. -/
theorem sum_prEvent_le_of_disjoint (T : Finset ι) (mx : ProbComp γ) (P : ι → γ → Prop)
    (Q : γ → Prop) (hPQ : ∀ i ∈ T, ∀ z, P i z → Q z)
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ z, P i z → ¬ P j z) :
    ∑ i ∈ T, Pr{let z ← mx}[P i z] ≤ Pr{let z ← mx}[Q z] := by
  let : MeasurableSpace γ := ⊤
  simp only [prEvent_eq_evalDist_of_discrete]
  rw [← measure_biUnion_finset (fun i hi j hj hij =>
    Set.disjoint_left.mpr fun z h1 h2 => hdis i hi j hj hij z h1 h2)
    (fun _ _ => MeasurableSet.of_discrete)]
  refine measure_mono fun z hz => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hz
  obtain ⟨i, hi, h⟩ := hz
  exact hPQ i hi z h

/-- An independent uniform value hits a given value with probability `1/|F|`. -/
theorem prEvent_and_eq_uniform_le [Fintype F] (mx : ProbComp γ) (P : γ → Prop) (f : γ → F) :
    Pr{let z ← mx; let c ← ($ᵗ F : ProbComp F)}[P z ∧ f z = c] ≤
      Pr{let z ← mx}[P z] * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have h1 : Pr{let z ← mx; let c ← ($ᵗ F : ProbComp F)}[P z ∧ f z = c] =
      ∑' z, Pr{let y ← mx}[y = z] * Pr{let c ← ($ᵗ F : ProbComp F)}[P z ∧ f z = c] :=
    prEvent_bind_eq_tsum_prEvent _ _
  have h2 : Pr{let z ← mx}[P z] = ∑' z, Pr{let y ← mx}[y = z] * (if P z then 1 else 0) := by
    rw [prEvent_eq_tsum_ite]
    congr 1; ext z; split_ifs <;> simp
  rw [h1, h2, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun z => ?_
  change _ * _ ≤ _ * _ * _
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  by_cases hP : P z
  · simp only [hP, true_and, ite_true, one_mul]
    rw [SampleableType.prEvent_uniformSample]
    have : (Finset.univ.filter (fun c => f z = c)).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨f z, by ext; simp [eq_comm]⟩
    rw [this]; simp
  · simp [hP]

end helpers

/-! ## The local forking lemma -/

/-- The local fork succeeds: the run on `H` accepts, and the rerun with the answer at its target
point `x` replaced by `c` accepts with the same target and the distinct answer `c`. -/
def ForkOK (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (H : D → F) (c : F) :
    Prop :=
  W (outH H oa) (H (tgt (outH H oa))) ∧
  tgt (outH (Function.update H (tgt (outH H oa)) c) oa) = tgt (outH H oa) ∧
  W (outH (Function.update H (tgt (outH H oa)) c) oa) c ∧
  H (tgt (outH H oa)) ≠ c

/-- A secret followed by a uniform function. -/
noncomputable def pairS (S : ProbComp σ) : ProbComp (σ × (D → F)) :=
  S >>= fun s => ($ᵗ (D → F) : ProbComp _) >>= fun H => pure (s, H)

omit [DecidableEq D] in
/-- The probability of an event over a secret and a uniform function, rewritten over the single
draw `pairS S`. -/
theorem pr2_eq (S : ProbComp σ) (P : σ → (D → F) → Prop) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[P s H] =
      Pr{let z ← pairS S}[P z.1 z.2] := by
  simp only [pairS, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

omit [DecidableEq D] in
theorem pr3_eq (S : ProbComp σ) (P : σ → (D → F) → F → Prop) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[P s H c] =
      Pr{let z ← pairS S; let c ← ($ᵗ F : ProbComp F)}[P z.1 z.2 c] := by
  simp only [pairS, bind_assoc, pure_bind]

/-- The run on `H` accepts. -/
def Acc (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (H : D → F) : Prop :=
  W (outH H oa) (H (tgt (outH H oa)))

/-- The run on `H` accepts, and its target is the `j`-th logged point. -/
def EPos (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (j : ℕ) (H : D → F) :
    Prop :=
  Acc oa tgt W H ∧ (logH H oa)[j]? = some (tgt (outH H oa))

/-- The fork at position `j` succeeds. -/
def FkPos (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (j : ℕ) (H : D → F)
    (c : F) : Prop :=
  EPos oa tgt W j H ∧ EPos oa tgt W j (rs oa j H c) ∧ H (tgt (outH H oa)) ≠ c

theorem acc_le_sum (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (tgt : α → D)
    (W : α → F → Prop) (q : ℕ) (hq : ∀ s H, (logH H (oa s)).length ≤ q)
    (hW : ∀ s H, Acc (oa s) tgt W H → tgt (outH H (oa s)) ∈ logH H (oa s)) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[Acc (oa s) tgt W H] ≤
      ∑ j ∈ Finset.range q, Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[
        EPos (oa s) tgt W j H] := by
  simp only [pr2_eq]
  refine le_trans (prEvent_mono (pairS S) (fun z => Acc (oa z.1) tgt W z.2)
    (fun z => ∃ j ∈ Finset.range q, EPos (oa z.1) tgt W j z.2) fun z hz => ?_)
    (prEvent_exists_finset_le (Finset.range q) (pairS S)
      (fun j z => EPos (oa z.1) tgt W j z.2))
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (hW z.1 z.2 hz)
  exact ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le hj (hq _ _)), hz,
    List.getElem?_eq_some_iff.mpr ⟨hj, hjx⟩⟩

theorem fork_pos_le [Fintype F] (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α)
    (tgt : α → D) (W : α → F → Prop) (j : ℕ) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[EPos (oa s) tgt W j H] ^ 2 -
      Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[EPos (oa s) tgt W j H] /
        (Fintype.card F : ℝ≥0∞) ≤
      Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
        FkPos (oa s) tgt W j H c] := by
  have h1 := fork_pos S oa j (fun s H => EPos (oa s) tgt W j H)
  have h3 := prEvent_and_eq_uniform_le (pairS S) (fun z => EPos (oa z.1) tgt W j z.2)
    (fun z => z.2 (tgt (outH z.2 (oa z.1))))
  rw [pr3_eq, pr2_eq] at h1
  rw [pr3_eq]
  rw [← div_eq_mul_inv] at h3
  rw [pr2_eq, tsub_le_iff_right]
  refine h1.trans ?_
  refine le_trans ?_ (add_le_add le_rfl h3)
  have hor := prEvent_or_le (pairS S >>= fun z => ($ᵗ F : ProbComp F) >>= fun c => pure (z, c))
    (fun w => FkPos (oa w.1.1) tgt W j w.1.2 w.2)
    (fun w => EPos (oa w.1.1) tgt W j w.1.2 ∧ w.1.2 (tgt (outH w.1.2 (oa w.1.1))) = w.2)
  have hm := prEvent_mono (pairS S >>= fun z => ($ᵗ F : ProbComp F) >>= fun c => pure (z, c))
    (fun w => EPos (oa w.1.1) tgt W j w.1.2 ∧ EPos (oa w.1.1) tgt W j (rs (oa w.1.1) j w.1.2 w.2))
    (fun w => FkPos (oa w.1.1) tgt W j w.1.2 w.2 ∨
      (EPos (oa w.1.1) tgt W j w.1.2 ∧ w.1.2 (tgt (outH w.1.2 (oa w.1.1))) = w.2))
    (fun w hw => by
      by_cases hc : w.1.2 (tgt (outH w.1.2 (oa w.1.1))) = w.2
      · exact Or.inr ⟨hw.1, hc⟩
      · exact Or.inl ⟨hw.1, hw.2, hc⟩)
  simp only [map_bind, map_pure] at hor hm
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact hm.trans hor

omit [Fintype D] [SampleableType F] in
theorem fkPos_forkOK (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (j : ℕ)
    (H : D → F) (c : F) (h : FkPos oa tgt W j H c) : ForkOK oa tgt W H c := by
  obtain ⟨⟨hA, hx⟩, ⟨hA', hx'⟩, hne⟩ := h
  rw [rs_of_some oa hx] at hA' hx'
  rw [logH_update_prefix oa hx c j le_rfl, hx] at hx'
  have ht : tgt (outH (Function.update H (tgt (outH H oa)) c) oa) = tgt (outH H oa) :=
    (Option.some.inj hx').symm
  refine ⟨hA, ht, ?_, hne⟩
  have := hA'
  unfold Acc at this
  rw [ht, Function.update_self] at this
  exact this

omit [Fintype D] [SampleableType F] in
theorem fkPos_disj (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (W : α → F → Prop) (i j : ℕ)
    (hij : i ≠ j) (H : D → F) (c c' : F) (hi : FkPos oa tgt W i H c) :
    ¬ FkPos oa tgt W j H c' := by
  intro hj
  obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp hi.1.2
  obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj.1.2
  exact hij ((logH_nodup H oa).getElem_inj_iff.mp (hi2.trans hj2.symm))

theorem sum_fkPos_le (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (tgt : α → D)
    (W : α → F → Prop) (T : Finset ℕ) :
    ∑ j ∈ T, Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
        FkPos (oa s) tgt W j H c] ≤
      Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
        ForkOK (oa s) tgt W H c] := by
  have := sum_prEvent_le_of_disjoint T
    (pairS S >>= fun z => ($ᵗ F : ProbComp F) >>= fun c => pure (z, c))
    (fun j w => FkPos (oa w.1.1) tgt W j w.1.2 w.2) (fun w => ForkOK (oa w.1.1) tgt W w.1.2 w.2)
    (fun j _ w h => fkPos_forkOK _ _ _ j _ _ h)
    (fun i _ j _ hij w h => fkPos_disj _ _ _ i j hij _ _ _ h)
  simp only [pairS, map_bind, map_pure, bind_assoc, pure_bind] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact this

/-- **The local forking lemma** (Bellare–Dai–Li 2019): with `acc` the acceptance probability
and every run logging at most `q` points, the local fork succeeds with probability at least
`acc (acc / q - 1/|F|)`. -/
theorem localFork [Fintype F] (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (tgt : α → D)
    (W : α → F → Prop) (q : ℕ) (hq : ∀ s H, (logH H (oa s)).length ≤ q)
    (hW : ∀ s H, Acc (oa s) tgt W H → tgt (outH H (oa s)) ∈ logH H (oa s)) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[Acc (oa s) tgt W H] *
      (Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[Acc (oa s) tgt W H] / q -
        (Fintype.card F : ℝ≥0∞)⁻¹) ≤
      Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
        ForkOK (oa s) tgt W H c] := by
  set a : ℕ → ℝ≥0∞ := fun j =>
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[EPos (oa s) tgt W j H] with ha
  have hacc := acc_le_sum S oa tgt W q hq hW
  have hfin : (∑ j ∈ Finset.range q, a j) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hcs := ENNReal.mul_tsub_inv_le_sum_sq_sub_div (Finset.range q) a
    (Fintype.card F : ℝ≥0∞) hfin
  rw [Finset.card_range] at hcs
  refine le_trans ?_ (le_trans hcs (le_trans (Finset.sum_le_sum fun j _ =>
    fork_pos_le S oa tgt W j) (sum_fkPos_le S oa tgt W (Finset.range q))))
  exact mul_le_mul' hacc (tsub_le_tsub_right (ENNReal.div_le_div_right hacc _) _)

/-! ## Collisions -/

/-- An independent uniform value equals a given optional value with probability at most
`1/|F|`. -/
theorem prEvent_some_eq_uniform_le {γ : Type} [Fintype F] (mx : ProbComp γ) (f : γ → Option F) :
    Pr{let z ← mx; let c ← ($ᵗ F : ProbComp F)}[f z = some c] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  rw [show Pr{let z ← mx; let c ← ($ᵗ F : ProbComp F)}[f z = some c] =
      ∑' z, Pr{let y ← mx}[y = z] * Pr{let c ← ($ᵗ F : ProbComp F)}[f z = some c] from
    prEvent_bind_eq_tsum_prEvent _ _]
  calc ∑' z, Pr{let y ← mx}[y = z] * Pr{let c ← ($ᵗ F : ProbComp F)}[f z = some c]
      ≤ ∑' z, Pr{let y ← mx}[y = z] * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun z => ?_
        refine mul_le_mul' le_rfl ?_
        rw [SampleableType.prEvent_uniformSample]
        have : (Finset.univ.filter (fun c => f z = some c)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Option.some.inj (ha.symm.trans hb)
        calc ((Finset.univ.filter (fun c => f z = some c)).card : ℝ≥0∞) /
              (Fintype.card F : ℝ≥0∞) ≤ 1 / (Fintype.card F : ℝ≥0∞) :=
              ENNReal.div_le_div_right (by exact_mod_cast this) _
          _ = _ := one_div _
    _ = (∑' z, Pr{let y ← mx}[y = z]) * (Fintype.card F : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
    _ ≤ 1 * (Fintype.card F : ℝ≥0∞)⁻¹ := mul_le_mul' (tsum_prEvent_le_one mx) le_rfl
    _ = _ := one_mul _

/-- Two fixed log positions `i < k` carry equal answers with probability at most `1/|F|`. -/
theorem collide_pos [Fintype F] (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (i k : ℕ)
    (hik : i < k) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[∃ a b, (logH H (oa s))[i]? = some a ∧
      (logH H (oa s))[k]? = some b ∧ H a = H b] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have e := resample_evalDistEq' S oa k (fun s H => (pure (∃ a b, (logH H (oa s))[i]? = some a ∧
      (logH H (oa s))[k]? = some b ∧ H a = H b) : ProbComp Prop))
  have := e.prEvent_eq (fun x => x)
  simp only [id_map'] at this
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [← this]
  have h2 := prEvent_some_eq_uniform_le (pairS S)
    (fun z => ((logH z.2 (oa z.1))[i]?).map z.2)
  simp only [pairS, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at h2
  refine le_trans ?_ h2
  have hm := prEvent_mono (S >>= fun s => ($ᵗ (D → F) : ProbComp _) >>= fun H =>
      ($ᵗ F : ProbComp F) >>= fun c => pure (s, H, c))
    (fun w => ∃ a b, (logH (rs (oa w.1) k w.2.1 w.2.2) (oa w.1))[i]? = some a ∧
      (logH (rs (oa w.1) k w.2.1 w.2.2) (oa w.1))[k]? = some b ∧
      rs (oa w.1) k w.2.1 w.2.2 a = rs (oa w.1) k w.2.1 w.2.2 b)
    (fun w => ((logH w.2.1 (oa w.1))[i]?).map w.2.1 = some w.2.2) (fun w hw => ?_)
  · simp only [map_bind, map_pure] at hm
    exact hm
  obtain ⟨s, H, c⟩ := w
  obtain ⟨a, b, ha, hb, hab⟩ := hw
  simp only at ha hb hab ⊢
  cases hk : (logH H (oa s))[k]? with
  | none => rw [rs_of_none _ hk] at hb; rw [hk] at hb; exact absurd hb (by simp)
  | some b' =>
    rw [rs_of_some _ hk] at ha hb hab
    rw [logH_update_prefix _ hk c k le_rfl, hk] at hb
    rw [logH_update_prefix _ hk c i hik.le] at ha
    obtain rfl := Option.some.inj hb
    have hab' : a ≠ b' := by
      intro h; subst h
      obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
      exact absurd ((logH_nodup H (oa s)).getElem_inj_iff.mp (hi2.trans hk2.symm)) hik.ne
    rw [Function.update_of_ne hab', Function.update_self] at hab
    rw [ha]; simp [hab]

/-- **Birthday bound.** Two distinct logged points with equal answers occur with probability at
most `q² / |F|`. -/
theorem birthday [Fintype F] (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α) (q : ℕ)
    (hq : ∀ s H, (logH H (oa s)).length ≤ q) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[∃ a ∈ logH H (oa s), ∃ b ∈ logH H (oa s),
      a ≠ b ∧ H a = H b] ≤ (q ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  set T := (Finset.range q ×ˢ Finset.range q).filter (fun p : ℕ × ℕ => p.1 < p.2)
  rw [pr2_eq]
  refine le_trans (prEvent_mono (pairS S) _ (fun z => ∃ p ∈ T, ∃ a b,
      (logH z.2 (oa z.1))[p.1]? = some a ∧ (logH z.2 (oa z.1))[p.2]? = some b ∧ z.2 a = z.2 b)
    fun z hz => ?_) ?_
  · obtain ⟨a, ha, b, hb, hne, hab⟩ := hz
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
    obtain ⟨k, hk, hkb⟩ := List.getElem_of_mem hb
    have hik : i ≠ k := fun h => hne (by subst h; exact hia.symm.trans hkb)
    have hiq := lt_of_lt_of_le hi (hq _ _)
    have hkq := lt_of_lt_of_le hk (hq _ _)
    rcases Nat.lt_or_gt_of_ne hik with h | h
    · exact ⟨(i, k), by simp [T, hiq, hkq, h], a, b, List.getElem?_eq_some_iff.mpr ⟨hi, hia⟩,
        List.getElem?_eq_some_iff.mpr ⟨hk, hkb⟩, hab⟩
    · exact ⟨(k, i), by simp [T, hiq, hkq, h], b, a, List.getElem?_eq_some_iff.mpr ⟨hk, hkb⟩,
        List.getElem?_eq_some_iff.mpr ⟨hi, hia⟩, hab.symm⟩
  · refine (prEvent_exists_finset_le T (pairS S) _).trans ?_
    have hT : (T.card : ℝ≥0∞) ≤ (q ^ 2 : ℝ≥0∞) := by
      have : T.card ≤ q ^ 2 := by
        calc T.card ≤ (Finset.range q ×ˢ Finset.range q).card := Finset.card_filter_le _ _
          _ = q ^ 2 := by simp [sq]
      exact_mod_cast this
    calc ∑ p ∈ T, Pr{let z ← pairS S}[∃ a b, (logH z.2 (oa z.1))[p.1]? = some a ∧
          (logH z.2 (oa z.1))[p.2]? = some b ∧ z.2 a = z.2 b]
        ≤ ∑ _p ∈ T, (Fintype.card F : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : p.1 < p.2 := by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp
            exact hp.2
          have := collide_pos S oa p.1 p.2 hp2
          rw [pr2_eq] at this
          exact this
      _ = T.card * (Fintype.card F : ℝ≥0∞)⁻¹ := by simp
      _ ≤ _ := mul_le_mul' hT le_rfl

/-! ## The two runs as one computation -/

/-- Answer `x` with `c` and forward every other query. -/
def ovImpl (x : D) (c : F) : QueryImpl (D →ₒ F) (OracleComp (D →ₒ F)) := fun y =>
  if y = x then pure c else liftM (OracleSpec.query (spec := D →ₒ F) y)

omit [Fintype D] [SampleableType F] in
/-- The output of a run does not depend on the initial log. -/
theorem runH_fst (H : D → F) (oa : OracleComp (D →ₒ F) α) (L L' : List D) :
    (runH H oa L).1 = (runH H oa L').1 := by
  induction oa using OracleComp.inductionOn generalizing L L' with
  | pure a => rfl
  | query_bind x k ih => simp only [runH_query_bind]; exact ih _ _ _

omit [Fintype D] [SampleableType F] in
/-- Running `oa` with the answer at `x` overridden by `c` (`ovImpl x c`) against `H` gives the
output of running `oa` against `Function.update H x c`, for any starting logs `L` and `L'`. Every
point the first run logs is in `L` or in the second run's log, and every point other than `x`
that the second run adds to `L'` is in the first run's log. -/
theorem runH_ov (H : D → F) (x : D) (c : F) (oa : OracleComp (D →ₒ F) α) :
    ∀ L L', (runH H (simulateQ (ovImpl x c) oa) L).1 = (runH (Function.update H x c) oa L').1 ∧
      (∀ y ∈ (runH H (simulateQ (ovImpl x c) oa) L).2,
        y ∈ L ∨ y ∈ (runH (Function.update H x c) oa L').2) ∧
      (∀ y ∈ (runH (Function.update H x c) oa L').2, y ∉ L' → y ≠ x →
        y ∈ (runH H (simulateQ (ovImpl x c) oa) L).2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro L L'
    simp only [simulateQ_pure, runH_pure]
    exact ⟨trivial, fun y hy => Or.inl hy, fun y hy hy' _ => absurd hy hy'⟩
  | query_bind y k ih =>
    intro L L'
    simp only [simulateQ_bind, simulateQ_spec_query, runH_query_bind]
    by_cases hyx : y = x
    · subst hyx
      simp only [ovImpl, ite_true, pure_bind, Function.update_self]
      obtain ⟨h1, h2, h3⟩ := ih c L (if y ∈ L' then L' else L' ++ [y])
      refine ⟨h1, fun z hz => ?_, fun z hz hz' hzx => h3 z hz ?_ hzx⟩
      · rcases h2 z hz with h | h
        · exact Or.inl h
        · exact Or.inr h
      · split_ifs <;> simp [hz', hzx]
    · simp only [ovImpl, hyx, ite_false]
      rw [show (liftM (OracleSpec.query (spec := D →ₒ F) y) >>= fun v =>
          simulateQ (ovImpl y c |> fun _ => ovImpl x c) (k v)) =
          (liftM (OracleSpec.query (spec := D →ₒ F) y) >>= fun v => simulateQ (ovImpl x c) (k v))
        from rfl, runH_query_bind, Function.update_of_ne hyx]
      obtain ⟨h1, h2, h3⟩ := ih (H y) (if y ∈ L then L else L ++ [y])
        (if y ∈ L' then L' else L' ++ [y])
      refine ⟨h1, fun z hz => ?_, fun z hz hz' hzx => ?_⟩
      · rcases h2 z hz with h | h
        · split_ifs at h with hyL
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inl h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
              right
              obtain ⟨M, hM⟩ := runH_log_ext (Function.update H x c) (k (H z))
                (if z ∈ L' then L' else L' ++ [z])
              rw [hM]; split_ifs with hzL' <;> simp [hzL']
        · exact Or.inr h
      · by_cases hzy : z = y
        · subst hzy
          obtain ⟨M, hM⟩ := runH_log_ext H (simulateQ (ovImpl x c) (k (H z)))
            (if z ∈ L then L else L ++ [z])
          rw [hM]; split_ifs with hzL <;> simp [hzL]
        · exact h3 z hz (by split_ifs <;> simp [hz', hzy]) hzx

/-- Both runs of the local fork, as one computation querying `H`. -/
noncomputable def comb (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (c : F) :
    OracleComp (D →ₒ F) (α × α) := do
  let a ← oa
  let b ← simulateQ (ovImpl (tgt a) c) oa
  pure (a, b)

omit [Fintype D] [SampleableType F] in
theorem logH_comb [Finite D] (oa : OracleComp (D →ₒ F) α) (tgt : α → D) (c : F) (H : D → F) :
    (∀ y ∈ logH H oa, y ∈ logH H (comb oa tgt c)) ∧
    (∀ y ∈ logH (Function.update H (tgt (outH H oa)) c) oa, y ≠ tgt (outH H oa) →
      y ∈ logH H (comb oa tgt c)) ∧
    (logH H (comb oa tgt c)).length ≤
      (logH H oa).length + (logH (Function.update H (tgt (outH H oa)) c) oa).length := by
  have := Fintype.ofFinite D
  have hc : runH H (comb oa tgt c) [] = runH H (simulateQ (ovImpl (tgt (outH H oa)) c) oa >>=
      fun b => pure (outH H oa, b)) (logH H oa) := by
    simp only [comb, runH_bind]; rfl
  obtain ⟨-, h2, h3⟩ := runH_ov H (tgt (outH H oa)) c oa (logH H oa) []
  have hlog : logH H (comb oa tgt c) =
      (runH H (simulateQ (ovImpl (tgt (outH H oa)) c) oa) (logH H oa)).2 := by
    unfold logH; rw [hc, runH_bind]; rfl
  refine ⟨fun y hy => ?_, fun y hy hyx => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := runH_log_ext H (simulateQ (ovImpl (tgt (outH H oa)) c) oa) (logH H oa)
    rw [hlog, hM]; exact List.mem_append_left _ hy
  · rw [hlog]; exact h3 y hy (by simp) hyx
  · rw [hlog]
    have hnd : (runH H (simulateQ (ovImpl (tgt (outH H oa)) c) oa) (logH H oa)).2.Nodup :=
      runH_log_nodup _ _ _ (logH_nodup H oa)
    have hsub := hnd.subperm (l₂ := logH H oa ++
      logH (Function.update H (tgt (outH H oa)) c) oa) fun y hy => by
        rcases h2 y hy with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
    simpa using hsub.length_le

/-- **Collisions across the two runs.** A point of the first run and a point of the rerun (other
than the target) with equal answers occur with probability at most `(2q)² / |F|`. -/
theorem crossCollision [Fintype F] (S : ProbComp σ) (oa : σ → OracleComp (D →ₒ F) α)
    (tgt : α → D) (q : ℕ) (hq : ∀ s H, (logH H (oa s)).length ≤ q) :
    Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
      ∃ a ∈ logH H (oa s), ∃ b ∈ logH (Function.update H (tgt (outH H (oa s))) c) (oa s),
        b ≠ tgt (outH H (oa s)) ∧ a ≠ b ∧ H a = H b] ≤
      ((2 * q) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  -- draw `c` first
  have hswap : Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _); let c ← ($ᵗ F : ProbComp F)}[
      ∃ a ∈ logH H (oa s), ∃ b ∈ logH (Function.update H (tgt (outH H (oa s))) c) (oa s),
        b ≠ tgt (outH H (oa s)) ∧ a ≠ b ∧ H a = H b] =
      Pr{let c ← ($ᵗ F : ProbComp F); let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[
      ∃ a ∈ logH H (oa s), ∃ b ∈ logH (Function.update H (tgt (outH H (oa s))) c) (oa s),
        b ≠ tgt (outH H (oa s)) ∧ a ≠ b ∧ H a = H b] := by
    have e1 : ∀ s : σ, (($ᵗ (D → F) : ProbComp _) >>= fun H => ($ᵗ F : ProbComp F) >>= fun c =>
        pure (s, H, c)) =ᵈ (($ᵗ F : ProbComp F) >>= fun c => ($ᵗ (D → F) : ProbComp _) >>=
        fun H => pure (s, H, c)) := fun s => EvalDistEq.bind_bind_swap _ _ _
    have e2 := (EvalDistEq.bind_right S e1).trans (EvalDistEq.bind_bind_swap S
      ($ᵗ F : ProbComp F) (fun s c => ($ᵗ (D → F) : ProbComp _) >>= fun H => pure (s, H, c)))
    have := e2.prEvent_eq (fun w => ∃ a ∈ logH w.2.1 (oa w.1),
      ∃ b ∈ logH (Function.update w.2.1 (tgt (outH w.2.1 (oa w.1))) w.2.2) (oa w.1),
        b ≠ tgt (outH w.2.1 (oa w.1)) ∧ a ≠ b ∧ w.2.1 a = w.2.1 b)
    simp only [map_bind, map_pure] at this
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact this
  rw [hswap]
  have key : ∀ c : F, Pr{let s ← S; let H ← ($ᵗ (D → F) : ProbComp _)}[
      ∃ a ∈ logH H (oa s), ∃ b ∈ logH (Function.update H (tgt (outH H (oa s))) c) (oa s),
        b ≠ tgt (outH H (oa s)) ∧ a ≠ b ∧ H a = H b] ≤
      ((2 * q) ^ 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    intro c
    have hb := birthday S (fun s => comb (oa s) tgt c) (2 * q) fun s H => by
      have := (logH_comb (oa s) tgt c H).2.2
      have h1 := hq s H
      have h2 := hq s (Function.update H (tgt (outH H (oa s))) c)
      omega
    push_cast at hb
    refine le_trans ?_ hb
    rw [pr2_eq, pr2_eq]
    exact prEvent_mono (pairS S) _ _ fun w hw => by
      obtain ⟨a, ha, b, hb, hbx, hab, hH⟩ := hw
      exact ⟨a, (logH_comb _ tgt c _).1 a ha, b, (logH_comb _ tgt c _).2.1 b hb hbx, hab, hH⟩
  have := prEvent_bind_le_of_forall_le ($ᵗ F : ProbComp F)
    (fun c => S >>= fun s => ($ᵗ (D → F) : ProbComp _) >>= fun H => pure (∃ a ∈ logH H (oa s),
      ∃ b ∈ logH (Function.update H (tgt (outH H (oa s))) c) (oa s),
        b ≠ tgt (outH H (oa s)) ∧ a ≠ b ∧ H a = H b)) (fun b => b)
    (fun c => by
      have := key c
      simp only [map_eq_bind_pure_comp, Function.comp_def] at this
      simpa using this)
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  simpa using this

/-! ## The lazy random oracle is the eager one -/

/-- The function seen by a computation whose cache is `c` and whose fresh answers come from `H`. -/
def merge (c : (D →ₒ F).QueryCache) (H : D → F) : D → F := fun x => (c x).getD (H x)

omit [Fintype D] [SampleableType F] in
/-- Caching the answer `v` at an uncached point `x` changes the merged function exactly as
updating `H` at `x` to `v` does. -/
theorem merge_cacheQuery (c : (D →ₒ F).QueryCache) (H : D → F) {x : D} (hx : c x = none)
    (v : F) : merge (c.cacheQuery x v) H = merge c (Function.update H x v) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [merge, hx]
  · simp [merge, hy]

/-- Resampling the answer at a fixed point leaves the uniform function uniform. -/
theorem update_evalDistEq (x : D) (k : (D → F) → F → ProbComp β) :
    (do let v ← ($ᵗ F : ProbComp F); let H ← ($ᵗ (D → F) : ProbComp _);
        k (Function.update H x v) v) =ᵈ
      (do let H ← ($ᵗ (D → F) : ProbComp _); k H (H x)) := by
  have hinv : Function.Involutive (fun p : (D → F) × F => (Function.update p.1 x p.2, p.1 x)) := by
    intro p; simp
  have e := SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective
  have e2 := EvalDistEq.bind_left (f := fun p : (D → F) × F => k p.1 (p.1 x)) e
  rw [SampleableType.uniformSample_prod_eq_bind] at e2
  simp only [map_bind, bind_assoc, bind_pure_comp, Functor.map_map] at e2
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) (EvalDistEq.trans ?_ (e2.trans ?_))
  · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
      Function.update_self]
    exact EvalDistEq.refl _
  · refine EvalDistEq.bind_right _ fun H => ?_
    simp only [bind_map_left]
    let : MeasurableSpace β := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)

theorem lazy_eq_eager_aux (oa : OracleComp (D →ₒ F) α) :
    ∀ c : (D →ₒ F).QueryCache,
      Prod.fst <$> (simulateQ (D →ₒ F).randomOracle oa).run c =ᵈ
        (fun H => outH (merge c H) oa) <$> ($ᵗ (D → F) : ProbComp _) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    let : MeasurableSpace α := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_map_const _ _).symm
  | query_bind x k ih =>
    intro c
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have hq : ∀ H, outH H (liftM (OracleSpec.query (spec := D →ₒ F) x) >>= k) = outH H (k (H x)) :=
      fun H => by unfold outH; rw [runH_query_bind]; exact runH_fst _ _ _ _
    simp only [hq]
    cases hx : c x with
    | some v =>
      rw [QueryImpl.withCaching_run_some _ hx, pure_bind]
      have hm : ∀ H, merge c H x = v := fun H => by simp [merge, hx]
      simp only [hm]
      exact ih v c
    | none =>
      rw [QueryImpl.withCaching_run_none _ hx, bind_map_left]
      refine (EvalDistEq.bind_right _ fun v => ih v _).trans ?_
      simp only [merge_cacheQuery c _ hx, map_eq_bind_pure_comp, Function.comp_def]
      have := update_evalDistEq (β := α) x (fun H v => pure (outH (merge c H) (k v)))
      have hmx : ∀ H, merge c H x = H x := fun H => by simp [merge, hx]
      simp only [hmx]
      exact this

/-- **Lazy equals eager.** Running against VCVio's lazily sampled random oracle from the empty
cache has the output distribution of the run against a uniform function. -/
theorem lazy_eq_eager (oa : OracleComp (D →ₒ F) α) :
    (simulateQ (D →ₒ F).randomOracle oa).run' ∅ =ᵈ
      (fun H => outH H oa) <$> ($ᵗ (D → F) : ProbComp _) := by
  have := lazy_eq_eager_aux oa ∅
  have hm : ∀ H : D → F, merge (∅ : (D →ₒ F).QueryCache) H = H := fun H => by
    funext y; simp [merge]
  simp only [hm] at this
  exact this

end Frost.Plain
