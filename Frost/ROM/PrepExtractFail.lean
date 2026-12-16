import Frost.ROM.PrepBinding
import Frost.ROM.Extract

/-!
  # Failure of preprocessing extraction (R4)

  `prepExtract_fail_le`: every corrupted batch proof is valid and its target was answered by one
  of the first `Q` seed entries, the honest programming succeeded, the original run's cache has no
  `H₃` collision, and yet some key was not extracted: probability at most
  `d (Q (1/(N+1) + N/|F|) + N Q (d + 4)/|F|)`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- The hit set as a finite set. -/
def hitFin (z : PObs d π F G Ctx M A.St) (c v₀ : F) : Finset F :=
  {z.1.Φ, z.1.ch, v₀ - c + z.1.ch} ∪ Finset.univ.image z.1.Ks

omit [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem mem_hitFin {z : PObs d π F G Ctx M A.St} {c v₀ v : F} :
    v ∈ hitFin A z c v₀ ↔ v ∈ hitSet A z c v₀ := by
  simp [hitFin, hitSet, or_assoc]

omit [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem card_hitFin (z : PObs d π F G Ctx M A.St) (c v₀ : F) : (hitFin A z c v₀).card ≤ d + 4 := by
  unfold hitFin
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ({z.1.Φ, z.1.ch, v₀ - c + z.1.ch} : Finset F).card ≤ 3 := Finset.card_le_three
  have h2 : (Finset.univ.image z.1.Ks).card ≤ d + 1 :=
    Finset.card_image_le.trans (by simp)
  omega

variable (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)

/-- **A rerun rarely hits.** -/
theorem rerun_hit_le [Fintype F] (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q : ℕ)
    (hQ : (prepCompP S h A σ hpub Kh μh).IsQueryBoundP roQuery Q)
    (z : PObs d π F G Ctx M A.St) (s : ℕ) (c : F) (pre : List F) (hpre : pre.length = s) :
    Pr{let b ← seedRerun (prepCompP S h A σ hpub Kh μh) c₀ Q pre}[BadRerun A z b s c] ≤
      Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let T : List F → Finset F := fun L => match L with
    | [] => ∅
    | v₀ :: _ => hitFin A z c v₀
  have hT : ∀ L, (T L).card ≤ d + 4 := fun L => by
    cases L with
    | nil => simp [T]
    | cons v₀ _ => exact card_hitFin A z c v₀
  refine le_trans ?_ (prEvent_unifList_hit T (d + 4) hT Q [])
  unfold seedRerun
  refine prEvent_bind_le_prEvent_of_support _ _ _ _ fun u' hu' hhit => ?_
  have hlen := length_of_mem_support_unifList hu'
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbad => hhit ?_
  simp only [support_map, Set.mem_image] at hb
  obtain ⟨br, hbr, rfl⟩ := hb
  obtain ⟨i, x, v, hsi, hx, hv, hall⟩ := hbad
  simp only [seedObs] at hx hv hall
  have hlog := seedRO_log_length_le _ hQ _ br hbr
  simp only [List.length_nil, Nat.zero_add] at hlog
  obtain ⟨hi, rfl⟩ : ∃ hi : i < br.2.2.2.length, br.2.2.2[i] = x := by
    rcases List.getElem?_eq_some_iff.1 hx with ⟨hi, he⟩; exact ⟨hi, he⟩
  have hs : s < br.2.2.2.length := by omega
  have hcl : ∀ k (hk : k < br.2.2.2.length),
      br.2.1 (br.2.2.2[k]) = some ((pre ++ u')[k]'(by simp; omega)) := fun k hk => by
    have := seedRO_cache_log _ c₀ (pre ++ u') [] k (by simp; omega) (by simp) br hbr
      (by simpa using hk)
    convert this using 3; simp
  have hv₀ := hcl s hs
  have hvi := hcl i hi
  rw [hvi] at hv
  cases hv
  have hmem := hall _ _ (List.getElem?_eq_getElem hs) hv₀
  have e1 : (pre ++ u')[i]'(by simp; omega) = u'[i - s]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; simp [hpre]
  have e2 : (pre ++ u')[s]'(by simp; omega) = u'[0]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; simp [hpre]
  rw [e1, e2] at hmem
  refine ⟨i - s, by omega, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, i - s = k + 1 := ⟨i - s - 1, by omega⟩
  simp only [List.nil_append]
  have htake : ∃ rest, u'.take (i - s) = u'[0]'(by omega) :: rest := by
    rw [hk]
    cases u' with
    | nil => simp at hlen; omega
    | cons a r => exact ⟨r.take k, by simp⟩
  obtain ⟨rest, hr⟩ := htake
  rw [hr]
  exact (mem_hitFin A).2 hmem

/-- One corrupted participant's extraction, with the seed and the original run. -/
def prepOne (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ) (l : Fin (d + 1)) :
    ProbComp (List F × (PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F) ×
      Option (PObs d π F G Ctx M A.St)) := do
  let u ← unifList F Q
  let zr ← (simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])
  let e ← extractOne (prepTgt A) (prepValid S h A) (prepCompP S h A σ hpub Kh μh) c₀ Q N l u
    (seedObs zr)
  pure (u, zr, e)

/-- **Failure of one participant's extraction.** -/
theorem prepOne_fail_le [Fintype F] (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ)
    (hQ : (prepCompP S h A σ hpub Kh μh).IsQueryBoundP roQuery Q) (l : Fin (d + 1)) (hl : l ≠ h) :
    Pr{let r ← prepOne S h A σ hpub Kh μh c₀ Q N l}[
      ValidObs (prepTgt A) (prepValid S h A) l (seedObs r.2.1) ∧
      (∃ s < Q, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs r.2.1) = some s) ∧
      r.2.1.1.fresh = true ∧ ¬CollTP r.2.1.2.1 ∧
      (r.2.2.bind fun b => prepKeys S A (seedObs r.2.1) b l) = none] ≤
      Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) +
        N * (Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹) := by
  -- split into "no good rerun" and "a returned rerun hits"
  refine (prEvent_mono_of_support _ _ (fun r =>
      (ValidObs (prepTgt A) (prepValid S h A) l (seedObs r.2.1) ∧
        (∃ s < Q, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs r.2.1) = some s) ∧
        r.2.2 = none) ∨
      ∃ b, r.2.2 = some b ∧ ∃ s, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs r.2.1) =
          some s ∧
        BadRerun A (seedObs r.2.1) b s
          ((chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs r.2.1)).getD 0)) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · intro r hr ⟨hv, hpos, hfr, hcoll, hnone⟩
    simp only [prepOne, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨u, hu, zr, hz, e, he, rfl⟩ := hr
    cases e with
    | none => exact Or.inl ⟨hv, hpos, rfl⟩
    | some b =>
      right
      refine ⟨b, rfl, ?_⟩
      obtain ⟨s, hps, hsQ, u', hu', br, hbr, rfl⟩ :=
        extractOne_run _ _ _ c₀ Q N l u _ he
      refine ⟨s, hps, ?_⟩
      by_contra hbad
      have hlen := length_of_mem_support_unifList hu
      obtain ⟨-, hgood, -⟩ := extractOne_spec _ _ _ c₀ Q N l hlen hz he
      have := prepKeys_isSome S h A σ hpub Kh μh l hl c₀ u u' s (by omega) zr br hz hbr hps
        (hgood.2.1.trans hps) hv hgood.1 hgood.2.2 hfr hcoll hbad
      simp only [Option.bind_some] at hnone
      rw [hnone] at this
      exact absurd this (by simp)
  · -- no good rerun: the generic extractor bound
    have hmap : (fun r : List F × (PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F) ×
        Option (PObs d π F G Ctx M A.St) => (seedObs r.2.1, r.2.2)) <$>
        prepOne S h A σ hpub Kh μh c₀ Q N l =
        extractExp (prepTgt A) (prepValid S h A) (prepCompP S h A σ hpub Kh μh) c₀ Q N l := by
      simp [prepOne, extractExp, map_bind]
    have := prEvent_extractOne_fail_le (prepTgt A) (prepValid S h A)
      (prepCompP S h A σ hpub Kh μh) c₀ Q N l
    rw [← hmap, prEvent_map] at this
    exact this
  · -- a returned rerun hits
    unfold prepOne
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u hu => ?_
    have hlen := length_of_mem_support_unifList hu
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun zr _ => ?_
    have key := prEvent_extractOne_some_le (prepTgt A) (prepValid S h A)
      (prepCompP S h A σ hpub Kh μh) c₀ Q N l u (seedObs zr)
      (fun b => ∃ s, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr) = some s ∧
        BadRerun A (seedObs zr) b s
          ((chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr)).getD 0))
      (ε := Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹) fun s hs hsQ => by
        refine le_trans (prEvent_mono _ _ (fun b => BadRerun A (seedObs zr) b s
          ((chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr)).getD 0)) fun b hb => ?_) ?_
        · obtain ⟨s', hs', hb'⟩ := hb
          rw [hs] at hs'; cases hs'; exact hb'
        · exact rerun_hit_le S h A σ hpub Kh μh c₀ Q hQ _ s _ (u.take s) (by simp; omega)
    simpa [prEvent_norm] using key

/-- **Failure of preprocessing extraction.** -/
theorem prepExtract_fail_le [Fintype F] (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ)
    (hQ : (prepCompP S h A σ hpub Kh μh).IsQueryBoundP roQuery Q) :
    Pr{let r ← prepExtract S h A σ hpub Kh μh c₀ Q N}[(∀ l, l ≠ h →
        ValidObs (prepTgt A) (prepValid S h A) l r.1 ∧
          ∃ s < Q, posOf (prepTgt (Ctx := Ctx) (M := M) A) l r.1 = some s) ∧
        r.1.1.fresh = true ∧ ¬CollTP r.1.2.1 ∧ r.2 = none] ≤
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) +
        N * (Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  let Dc : ProbComp (List F × (PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F) ×
      List (Option (PObs d π F G Ctx M A.St))) := do
    let u ← unifList F Q
    let zr ← (simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])
    let es ← prepRewind S h A σ hpub Kh μh c₀ Q N u (seedObs zr)
    pure (u, zr, es)
  have h1 : prepExtract S h A σ hpub Kh μh c₀ Q N =
      (fun r => (seedObs r.2.1, prepSecrets S h A (seedObs r.2.1) r.2.2)) <$> Dc := by
    simp [prepExtract, Dc, map_bind]
  let E : Fin (d + 1) → List F × (PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F) ×
      Option (PObs d π F G Ctx M A.St) → Prop := fun l r =>
    ValidObs (prepTgt A) (prepValid S h A) l (seedObs r.2.1) ∧
      (∃ s < Q, posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs r.2.1) = some s) ∧
      r.2.1.1.fresh = true ∧ ¬CollTP r.2.1.2.1 ∧
      (r.2.2.bind fun b => prepKeys S A (seedObs r.2.1) b l) = none
  rw [h1, prEvent_map]
  calc _ ≤ Pr{let r ← Dc}[∃ l ∈ Finset.univ.erase h, E l (r.1, r.2.1, (r.2.2[l.1]?).join)] := by
        refine prEvent_mono _ _ _ fun r hr => ?_
        obtain ⟨hall, hfr, hcoll, hnone⟩ := hr
        simp only [prepSecrets, optAll] at hnone
        split_ifs at hnone with hc
        push Not at hc
        obtain ⟨l, hl⟩ := hc
        have hlh : l ≠ h := by
          intro e; subst e; simp at hl
        simp only [hlh, ite_false, Option.isSome_iff_ne_none, ne_eq, not_not] at hl
        exact ⟨l, Finset.mem_erase.2 ⟨hlh, Finset.mem_univ _⟩, (hall l hlh).1, (hall l hlh).2,
          hfr, hcoll, hl⟩
    _ ≤ ∑ l ∈ Finset.univ.erase h, Pr{let r ← Dc}[E l (r.1, r.2.1, (r.2.2[l.1]?).join)] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _l ∈ Finset.univ.erase h, (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹) +
        N * (Q * (d + 4 : ℕ) * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlh : l ≠ h := Finset.ne_of_mem_erase hl
        have hCl : (fun r => (r.1, r.2.1, (r.2.2[l.1]?).join)) <$> Dc =ᵈ
            prepOne S h A σ hpub Kh μh c₀ Q N l := by
          simp only [Dc, prepOne, map_bind, map_pure]
          refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun zr => ?_
          have hm := mapM_getElem?_evalDistEq (fun l' : Fin (d + 1) =>
            if l' = h then (pure none : ProbComp _) else
              extractOne (prepTgt A) (prepValid S h A) (prepCompP S h A σ hpub Kh μh) c₀ Q N l' u
                (seedObs zr))
            (List.finRange (d + 1)) l.1 (by simp; omega)
          simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, hlh, ite_false] at hm
          have := hm.bind_left fun x => (pure (u, zr, x.join) : ProbComp _)
          simpa [prepRewind, map_eq_bind_pure_comp, bind_assoc] using this
        rw [← prEvent_map, hCl.prEvent_eq]
        exact prepOne_fail_le S h A σ hpub Kh μh c₀ Q N hQ l hlh
    _ = _ := by
        have hcard : (Finset.univ.erase h).card = d := by simp
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

end Frost.ROM.Interactive
