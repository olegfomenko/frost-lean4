import Frost.ROM.SeedRO
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
  # Extraction by rewinding with retries (R4)

  A generic extractor for a proof whose challenge is the random-oracle answer at a *target point*
  chosen by the prover: run the prover's computation `oa` against a uniform seed; if the proof
  is valid, find the position `s` at which the target point was first answered, and rerun `oa`
  up to `N` times from the first `s` seed entries with fresh entries after them. A rerun is *good*
  when its proof is valid, its target sits at the same position, and its challenge differs.

  Checked claims:

  * `pos_target_eq`: a rerun whose target sits at the same position `s < Q` has the same target
    (`seedRO_log_take`).
  * `prEvent_extractOne_fail_le`: the probability that the original proof is valid, its target
    was answered by one of the first `Q` seed entries, and no rerun is good, is at most
    `Q / (N + 1) + Q N / |F|`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM

variable {D F ι α : Type} [DecidableEq D] [DecidableEq F] [SampleableType F]

/-! ## Observations and the extractor -/

/-- An observation of a seeded run: output, final cache, log of fresh points. -/
abbrev Obs (α D F : Type) := α × (D →ₒ F).QueryCache × List D

variable (tgt : ι → α → D) (valid : ι → Obs α D F → F → Prop) [∀ l o c, Decidable (valid l o c)]

/-- The challenge of `l`'s proof in an observation: the cached answer at its target. -/
def chalOf (l : ι) (o : Obs α D F) : Option F := o.2.1 (tgt l o.1)

/-- `l`'s proof is valid in an observation. -/
def ValidObs (l : ι) (o : Obs α D F) : Prop :=
  ∃ c, chalOf tgt l o = some c ∧ valid l o c

instance (l : ι) (o : Obs α D F) : Decidable (ValidObs tgt valid l o) := by
  unfold ValidObs
  cases h : chalOf tgt l o with
  | none => exact isFalse (by simp)
  | some c =>
    exact if hv : valid l o c then isTrue ⟨c, rfl, hv⟩ else isFalse (by simpa using hv)

/-- The position of `l`'s target in the log. -/
def posOf (l : ι) (o : Obs α D F) : Option ℕ := o.2.2.idxOf? (tgt l o.1)

/-- A rerun `b` is good for the original run `z`. -/
def Good (l : ι) (z b : Obs α D F) : Prop :=
  ValidObs tgt valid l b ∧ posOf tgt l b = posOf tgt l z ∧ chalOf tgt l b ≠ chalOf tgt l z

instance (l : ι) (z b : Obs α D F) : Decidable (Good tgt valid l z b) := by
  unfold Good; infer_instance

/-- Rewind for `l`: given the seed and the original observation, rerun from the target's
position and return a good rerun, if any. -/
def extractOne (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache) (Q N : ℕ) (l : ι)
    (u : List F) (z : Obs α D F) : ProbComp (Option (Obs α D F)) :=
  if ValidObs tgt valid l z then
    match posOf tgt l z with
    | some s =>
      if s < Q then do
        let bs ← reps (seedRerun oa c₀ Q (u.take s)) N
        pure (bs.find? fun b => Good tgt valid l z b)
      else pure none
    | none => pure none
  else pure none

/-! ## Target positions and the challenges of reruns -/

omit [DecidableEq F] [∀ l o c, Decidable (valid l o c)] [SampleableType F] in
/-- The position of `l`'s target in the log locates it. -/
theorem posOf_spec {l : ι} {o : Obs α D F} {s : ℕ} (h : posOf tgt l o = some s) :
    ∃ hs : s < o.2.2.length, o.2.2[s] = tgt l o.1 := by
  obtain ⟨hs, he, -⟩ := List.idxOf?_eq_some_iff.1 h
  exact ⟨hs, he⟩

omit [∀ l o c, Decidable (valid l o c)] in
/-- In a run from a seed whose first `s` entries are `pre`, a target at position `s` has the
challenge `u'[0]`, the first fresh entry. -/
theorem chalOf_rerun {oa : OracleComp (PSpec D F) α} {c₀ : (D →ₒ F).QueryCache} {pre u' : List F}
    {l : ι} {z : α × SeedState D F}
    (hz : z ∈ support ((simulateQ seedRO oa).run (c₀, pre ++ u', [])))
    (hpos : posOf tgt l (seedObs z) = some pre.length) (hu : 0 < u'.length) :
    chalOf tgt l (seedObs z) = u'[0]? := by
  obtain ⟨hs, he⟩ := posOf_spec tgt hpos
  have := seedRO_cache_log oa c₀ (pre ++ u') [] pre.length (by simp; omega) (by simp) z hz
    (by simpa [seedObs] using hs)
  simp only [chalOf, seedObs] at he ⊢
  rw [← he]
  have e : (pre ++ u')[pre.length]'(by simp; omega) = u'[0] := by simp
  rw [List.getElem?_eq_getElem hu, ← e]
  convert this using 3; simp

/-- A rerun's challenge at the original target position equals a given value with probability at
most `1/|F|`. -/
theorem prEvent_rerun_chal_le [Fintype F] (oa : OracleComp (PSpec D F) α)
    (c₀ : (D →ₒ F).QueryCache) (Q : ℕ) (hQ : 0 < Q) (pre : List F) (l : ι) (v : F) :
    Pr{let b ← seedRerun oa c₀ Q pre}[posOf tgt l b = some pre.length ∧ chalOf tgt l b = some v] ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  unfold seedRerun
  simp only [unifList, bind_assoc, pure_bind]
  -- the event forces the first fresh entry to be `v`
  calc _ ≤ Pr{let w ← (($ᵗ F : ProbComp F) >>= pure)}[w = v] := by
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w _ => ?_
        rw [prEvent_pure]
        by_cases hw : w = v
        · simp only [hw, ite_true]; exact prEvent_le_one _
        · simp only [hw, ite_false, nonpos_iff_eq_zero]
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hb' => hw ?_
          simp only [mem_support_bind_iff, support_map, Set.mem_image] at hb
          obtain ⟨vs, _, z, hz, rfl⟩ := hb
          have := chalOf_rerun tgt hz hb'.1 (by simp)
          rw [hb'.2] at this
          simpa using this.symm
    _ = _ := by rw [bind_pure]; exact SampleableType.prEvent_uniformSample_eq_singleton v

/-! ## The failure probability of the extractor -/

/-- The extraction experiment: seeded original run, then rewinding for `l`. -/
def extractExp (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache) (Q N : ℕ) (l : ι) :
    ProbComp (Obs α D F × Option (Obs α D F)) := do
  let u ← unifList F Q
  let z ← seedObs <$> (simulateQ seedRO oa).run (c₀, u, [])
  let e ← extractOne tgt valid oa c₀ Q N l u z
  pure (z, e)

/-- The fixed-position experiment: seeded original run, then `N` reruns from position `s`. -/
def forkExp (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache) (Q N s : ℕ) :
    ProbComp (Obs α D F × List (Obs α D F)) := do
  let u ← unifList F Q
  let z ← seedObs <$> (simulateQ seedRO oa).run (c₀, u, [])
  let bs ← reps (seedRerun oa c₀ Q (u.take s)) N
  pure (z, bs)

/-- **Failure of the extractor.** The original proof is valid, its target was answered by one of
the first `Q` seed entries, and no rerun is good: probability at most `Q (1/(N+1) + N/|F|)`. -/
theorem prEvent_extractOne_fail_le [Fintype F] (oa : OracleComp (PSpec D F) α)
    (c₀ : (D →ₒ F).QueryCache) (Q N : ℕ) (l : ι) :
    Pr{let r ← extractExp tgt valid oa c₀ Q N l}[ValidObs tgt valid l r.1 ∧
        (∃ s < Q, posOf tgt l r.1 = some s) ∧ r.2 = none] ≤
      Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) := by
  -- union over the position
  have hU : Pr{let r ← extractExp tgt valid oa c₀ Q N l}[ValidObs tgt valid l r.1 ∧
        (∃ s < Q, posOf tgt l r.1 = some s) ∧ r.2 = none] ≤
      Pr{let r ← extractExp tgt valid oa c₀ Q N l}[∃ s ∈ Finset.range Q,
        ValidObs tgt valid l r.1 ∧ posOf tgt l r.1 = some s ∧ r.2 = none] :=
    prEvent_mono _ _ _ fun r ⟨hv, ⟨s, hs, hp⟩, he⟩ => ⟨s, Finset.mem_range.2 hs, hv, hp, he⟩
  refine hU.trans ((prEvent_exists_finset_le _ _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ =>
    ((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) fun s hs => ?_).trans
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_add])
  have hsQ : s < Q := Finset.mem_range.1 hs
  -- couple with the fixed-position experiment
  let Ps : Obs α D F → Prop := fun o => ValidObs tgt valid l o ∧ posOf tgt l o = some s
  have hC : Pr{let r ← extractExp tgt valid oa c₀ Q N l}[ValidObs tgt valid l r.1 ∧
        posOf tgt l r.1 = some s ∧ r.2 = none] ≤
      Pr{let r ← forkExp oa c₀ Q N s}[(Ps r.1 ∧ ∀ b ∈ r.2, ¬ Ps b) ∨
        (Ps r.1 ∧ ∃ b ∈ r.2, posOf tgt l b = some (s) ∧ chalOf tgt l b = chalOf tgt l r.1)] := by
    unfold extractExp forkExp
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun u _ => ?_
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z _ => ?_
    by_cases hz : ValidObs tgt valid l z ∧ posOf tgt l z = some s
    · simp only [extractOne, hz.1, ite_true, hz.2, hsQ, bind_assoc, pure_bind]
      refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun bs _ => ?_
      simp only [prEvent_pure]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        have hnone := h1.2.2
        rw [List.find?_eq_none] at hnone
        by_cases hall : ∀ b ∈ bs, ¬ Ps b
        · exact Or.inl ⟨hz, hall⟩
        · push Not at hall
          obtain ⟨b, hb, hPb⟩ := hall
          refine Or.inr ⟨hz, b, hb, hPb.2, ?_⟩
          by_contra hne
          exact hnone b hb (by simpa [Good, hz.2] using ⟨hPb.1, hPb.2, hne⟩)
      · exact zero_le
      · exact le_rfl
    · have : Pr{let r ← (do let e ← extractOne tgt valid oa c₀ Q N l u z; pure (z, e))}[
          ValidObs tgt valid l r.1 ∧ posOf tgt l r.1 = some s ∧ r.2 = none] = 0 := by
        simp only [prEvent_norm]
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun e _ h => hz ⟨h.1, h.2.1⟩
      rw [this]; exact zero_le
  refine hC.trans ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · exact prEvent_seedRetry_le oa c₀ Q s N hsQ.le Ps
  · unfold forkExp
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u hu => ?_
    have hlen := length_of_mem_support_unifList hu
    have htl : (u.take s).length = s := by simp; omega
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z _ => ?_
    by_cases hz : Ps z
    · obtain ⟨c, hc, -⟩ := hz.1
      have key := prEvent_reps_exists_le (seedRerun oa c₀ Q (u.take s))
        (fun b => posOf tgt l b = some (u.take s).length ∧ chalOf tgt l b = some c) N
      have hone := prEvent_rerun_chal_le tgt oa c₀ Q (by omega) (u.take s) l c
      calc _ ≤ Pr{let bs ← reps (seedRerun oa c₀ Q (u.take s)) N}[∃ b ∈ bs,
            posOf tgt l b = some (u.take s).length ∧ chalOf tgt l b = some c] := by
            simp only [prEvent_norm, htl, hc]
            exact prEvent_mono _ _ _ fun bs ⟨_, hb⟩ => hb
        _ ≤ _ := key.trans (mul_le_mul_right hone _)
    · simp [prEvent_norm, hz]

/-! ## What the extractor returns -/

omit [∀ l o c, Decidable (valid l o c)] in
/-- **A good rerun proves the same target.** The original run (seed `u`) and a rerun from the
first `s` entries of `u` agree on their first `s + 1` logged points, so a target at position `s`
in both is the same point. -/
theorem tgt_eq_of_pos {oa : OracleComp (PSpec D F) α} {c₀ : (D →ₒ F).QueryCache} {u u' : List F}
    {s : ℕ} (hs : s ≤ u.length) {l : ι} {z b : α × SeedState D F}
    (hz : z ∈ support ((simulateQ seedRO oa).run (c₀, u, [])))
    (hb : b ∈ support ((simulateQ seedRO oa).run (c₀, u.take s ++ u', [])))
    (hpz : posOf tgt l (seedObs z) = some s) (hpb : posOf tgt l (seedObs b) = some s) :
    tgt l z.1 = tgt l b.1 := by
  obtain ⟨h1, e1⟩ := posOf_spec tgt hpz
  obtain ⟨h2, e2⟩ := posOf_spec tgt hpb
  have ht := seedRO_log_take oa s c₀ u (u.take s ++ u') []
    (by simp [hs]) hs (by simp; omega) z hz b hb
  simp only [List.length_nil, Nat.zero_add] at ht
  simp only [seedObs] at e1 e2 h1 h2
  rw [← e1, ← e2]
  have := congrArg (fun l => l[s]?) ht
  simp only [List.getElem?_take, show s < s + 1 by omega, ite_true] at this
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact Option.some.inj this

omit [DecidableEq D] [DecidableEq F] [SampleableType F] in
/-- Every entry of an outcome of `reps f N` (`N` independent runs of `f`) is an outcome of `f`. -/
theorem mem_support_of_mem_reps {β : Type} {f : ProbComp β} {N : ℕ} {bs : List β}
    (hbs : bs ∈ support (reps f N)) : ∀ b ∈ bs, b ∈ support f := by
  induction N generalizing bs with
  | zero => simp [reps] at hbs; simp [hbs]
  | succ N ih =>
    simp only [reps, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbs
    obtain ⟨b₀, hb₀, bs', hbs', rfl⟩ := hbs
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hb₀
    · exact ih hbs' b hb

/-- **What the extractor returns.** A returned rerun is good and proves the same target. -/
theorem extractOne_spec (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache) (Q N : ℕ)
    (l : ι) {u : List F} (hu : u.length = Q) {z' : α × SeedState D F}
    (hz' : z' ∈ support ((simulateQ seedRO oa).run (c₀, u, [])))
    {b : Obs α D F}
    (hb : some b ∈ support (extractOne tgt valid oa c₀ Q N l u (seedObs z'))) :
    ValidObs tgt valid l (seedObs z') ∧ Good tgt valid l (seedObs z') b ∧
      tgt l (seedObs z').1 = tgt l b.1 := by
  unfold extractOne at hb
  split_ifs at hb with hv
  · cases hp : posOf tgt l (seedObs z') with
    | none => simp [hp] at hb
    | some s =>
      simp only [hp] at hb
      split_ifs at hb with hsQ
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
        obtain ⟨bs, hbs, hfind⟩ := hb
        have hgood := List.find?_some hfind.symm
        have hmem := List.mem_of_find?_eq_some hfind.symm
        refine ⟨hv, by simpa using hgood, ?_⟩
        have hbsupp := mem_support_of_mem_reps hbs b hmem
        unfold seedRerun at hbsupp
        simp only [mem_support_bind_iff, support_map, Set.mem_image] at hbsupp
        obtain ⟨u', _, b', hb', rfl⟩ := hbsupp
        have hg : Good tgt valid l (seedObs z') (seedObs b') := by simpa using hgood
        exact tgt_eq_of_pos tgt (by omega) hz' hb' hp (hg.2.1.trans hp)
      · simp at hb
  · simp at hb

omit [DecidableEq D] [DecidableEq F] [SampleableType F] in
/-- In an outcome `es` of `L.mapM f`, the `i`-th entry exists and is an outcome of `f L[i]`. -/
theorem mem_support_mapM_getElem {β γ : Type} {f : β → ProbComp γ} :
    ∀ {L : List β} {es : List γ}, es ∈ support (L.mapM f) →
      ∀ (i : ℕ) (hi : i < L.length), ∃ hi' : i < es.length, es[i] ∈ support (f L[i])
  | [], es, hes, i, hi => by simp at hi
  | x :: L, es, hes, i, hi => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hes
    obtain ⟨e, he, es', hes', rfl⟩ := hes
    cases i with
    | zero => exact ⟨by simp, he⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := mem_support_mapM_getElem hes' i (by simpa using hi)
      exact ⟨by simpa using h1, h2⟩

omit [DecidableEq D] [DecidableEq F] [SampleableType F] in
/-- The `i`-th component of a `mapM` is distributed as the `i`-th computation. -/
theorem mapM_getElem?_evalDistEq {β γ : Type} (f : β → ProbComp γ) :
    ∀ (L : List β) (i : ℕ) (hi : i < L.length),
      (fun es => es[i]?) <$> L.mapM f =ᵈ some <$> f L[i]
  | [], i, hi => by simp at hi
  | x :: L, i, hi => by
    let : MeasurableSpace (Option γ) := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    simp only [List.mapM_cons, map_bind, map_pure]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, List.getElem_cons_zero, map_eq_bind_pure_comp]
      refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
      exact OracleComp.evalDist_bind_const _ _
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      rw [OracleComp.evalDist_bind_const]
      have := (mapM_getElem?_evalDistEq f L i (by simpa using hi)).evalDist_eq
      simpa [map_eq_bind_pure_comp] using this

/-- **What the extractor returns, with its run.** A returned rerun is the observation of a run
from the first `s` seed entries and a fresh tail, where `s` is the target's position. -/
theorem extractOne_run (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache) (Q N : ℕ)
    (l : ι) (u : List F) (z : Obs α D F) {b : Obs α D F}
    (hb : some b ∈ support (extractOne tgt valid oa c₀ Q N l u z)) :
    ∃ s, posOf tgt l z = some s ∧ s < Q ∧ ∃ u' ∈ support (unifList F Q),
      ∃ br ∈ support ((simulateQ seedRO oa).run (c₀, u.take s ++ u', [])), b = seedObs br := by
  unfold extractOne at hb
  split_ifs at hb with hv
  · cases hp : posOf tgt l z with
    | none => simp [hp] at hb
    | some s =>
      simp only [hp] at hb
      split_ifs at hb with hsQ
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
        obtain ⟨bs, hbs, hfind⟩ := hb
        have hmem := List.mem_of_find?_eq_some hfind.symm
        have hbsupp := mem_support_of_mem_reps hbs b hmem
        unfold seedRerun at hbsupp
        simp only [mem_support_bind_iff, support_map, Set.mem_image] at hbsupp
        obtain ⟨u', hu', br, hbr, rfl⟩ := hbsupp
        exact ⟨s, rfl, hsQ, u', hu', br, hbr, rfl⟩
      · simp at hb
  · simp at hb

/-- **A returned rerun rarely has a property every rerun rarely has.** -/
theorem prEvent_extractOne_some_le (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache)
    (Q N : ℕ) (l : ι) (u : List F) (z : Obs α D F) (P : Obs α D F → Prop) {ε : ℝ≥0∞}
    (hP : ∀ s, posOf tgt l z = some s → s < Q →
      Pr{let b ← seedRerun oa c₀ Q (u.take s)}[P b] ≤ ε) :
    Pr{let e ← extractOne tgt valid oa c₀ Q N l u z}[∃ b, e = some b ∧ P b] ≤ N * ε := by
  unfold extractOne
  split_ifs with hv
  · cases hp : posOf tgt l z with
    | none => simp
    | some s =>
      simp only
      split_ifs with hsQ
      · rw [show Pr{let e ← (reps (seedRerun oa c₀ Q (u.take s)) N >>= fun bs =>
            pure (bs.find? fun b => Good tgt valid l z b))}[∃ b, e = some b ∧ P b] =
            Pr{let bs ← reps (seedRerun oa c₀ Q (u.take s)) N}[∃ b, bs.find? (fun b =>
              Good tgt valid l z b) = some b ∧ P b] by simp [prEvent_norm]]
        refine (prEvent_mono _ _ (fun bs => ∃ b ∈ bs, P b) fun bs hbs => ?_).trans
          ((prEvent_reps_exists_le _ _ N).trans (mul_le_mul_right (hP s hp hsQ) _))
        obtain ⟨b, hb, hPb⟩ := hbs
        exact ⟨b, List.mem_of_find?_eq_some hb, hPb⟩
      · simp
  · simp

/-! ## Rewinding from the logged answers -/

/-- The answers of the logged fresh points of an observation, in order. -/
def logVals [Inhabited F] (z : Obs α D F) : List F := z.2.2.map fun x =>
  ((z.2.1 x : Option F)).getD default

/-- **Rewinding needs only the logged answers.** -/
theorem extractOne_logVals [Inhabited F] (oa : OracleComp (PSpec D F) α) (c₀ : (D →ₒ F).QueryCache)
    (Q N : ℕ)
    (l : ι) {u : List F} (hu : u.length = Q) {zr : α × SeedState D F}
    (hz : zr ∈ support ((simulateQ seedRO oa).run (c₀, u, []))) :
    extractOne tgt valid oa c₀ Q N l u (seedObs zr) =
      extractOne tgt valid oa c₀ Q N l (logVals (seedObs zr)) (seedObs zr) := by
  unfold extractOne
  split_ifs with hv
  · cases hp : posOf tgt l (seedObs zr) with
    | none => rfl
    | some s =>
      simp only
      split_ifs with hsQ
      · obtain ⟨hs, -⟩ := posOf_spec tgt hp
        have e : u.take s = (logVals (seedObs zr)).take s := by
          refine List.ext_getElem (by simp [logVals]; omega) fun i h1 h2 => ?_
          simp only [List.length_take] at h1
          simp only [List.getElem_take, logVals, List.getElem_map]
          have hi : i < zr.2.2.2.length := by simp [seedObs] at hs; omega
          have := seedRO_cache_log oa c₀ u [] i (by omega) (by simp) zr hz (by simpa using hi)
          simp only [seedObs]
          have e2 : zr.2.1 (zr.2.2.2[i]) = some (u[i]'(by omega)) := by
            convert this using 3; simp
          erw [e2]; rfl
        rw [e]
      · rfl
  · rfl

end Frost.ROM
