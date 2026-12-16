import Frost.ROM.PrepExtract

/-!
  # Binding of the batch commitments in a rerun (R4)

  The deterministic core of the preprocessing-extraction failure bound. For the original seeded
  run `z` of a batch and a rerun `b` from the first `s` seed entries, where `s` is the position of
  corrupted participant `ℓ`'s target `H₄(ℓ, Φ)`: if both proofs are valid, the challenges differ,
  the honest programming succeeded in `z`, the final cache of `z` has no collision among its `H₃`
  points (`CollTP`), and no post-fork fresh answer of `b` hits one of `d + 4` values fixed by `z`
  (`BadRerun`), then the checked extractor succeeds (`prepKeys_isSome`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- The points whose answers must not collide: `H₃` on batches and on round-1 values. -/
def IsTP : HDom d π F G Ctx M → Prop
  | .three _ => True
  | .phi _ => True
  | _ => False

/-- A collision among the `H₃` points of a cache. -/
def CollTP (c : (HSpec d π F G Ctx M).QueryCache) : Prop :=
  ∃ x y, x ≠ y ∧ IsTP x ∧ IsTP y ∧ ∃ v, c x = some v ∧ c y = some v

/-- The values fixed by the original run that a rerun's post-fork answers must avoid, given the
rerun's first fresh answer `v₀`. -/
def hitSet (z : PObs d π F G Ctx M A.St) (c v₀ : F) : Set F :=
  {z.1.Φ, z.1.ch, v₀ - c + z.1.ch} ∪ Set.range z.1.Ks

/-- A post-fork fresh answer of the rerun `b` hits `hitSet`. -/
def BadRerun (z b : PObs d π F G Ctx M A.St) (s : ℕ) (c : F) : Prop :=
  ∃ i x v, s < i ∧ b.2.2[i]? = some x ∧ b.2.1 x = some v ∧
    ∀ x₀ v₀, b.2.2[s]? = some x₀ → b.2.1 x₀ = some v₀ → v ∈ hitSet A z c v₀

/-! ## Algebra -/

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem special_sound {g X : G} {m m' c c' : F} (hc : c ≠ c')
    (h : m' • g - c' • X = m • g - c • X) : ((m - m') / (c - c')) • g = X := by
  have hne : c - c' ≠ 0 := sub_ne_zero.2 hc
  have e : (m - m') • g = (c - c') • X := by
    linear_combination (norm := module) -h
  rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ hne, one_smul]

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem special_sound_copy {g X : G} {m m' mh c c' ch ch' : F}
    (hden : (c - c') - (ch - ch') ≠ 0)
    (h₁ : m • g - c • X = mh • g - ch • X) (h₂ : m' • g - c' • X = mh • g - ch' • X) :
    ((m - m') / ((c - c') - (ch - ch'))) • g = X := by
  have e : (m - m') • g = ((c - c') - (ch - ch')) • X := by
    linear_combination (norm := module) h₁ - h₂
  rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-! ## Structure of a seeded batch run -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- A random-oracle query of a block computation makes no programming query. -/
theorem noProg_bro (x : HDom d π F G Ctx M) : NoProg (bro (π := π) (Ctx := Ctx) (M := M) x) := by
  classical
  exact noProg_query x

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq Ctx]
  [DecidableEq M] [SampleableType F] in
/-- A forger stage inside a block computation makes no programming query. -/
theorem noProg_bstage {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) : NoProg
    (bstage oa) := by
  classical
  exact noProg_liftComp oa

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
open scoped Classical in
/-- `L.allM f` makes no programming query if no `f x` does. -/
theorem noProg_allM {D R β : Type} [SampleableType R]
    (f : β → OracleComp (PSpec D R) Bool) (hf : ∀ x, NoProg (f x)) :
    ∀ L : List β, NoProg (L.allM f)
  | [] => NoProg.pure _
  | x :: L => by
    simp only [List.allM]
    refine NoProg.bind (hf x) fun b => ?_
    cases b
    · exact NoProg.pure _
    · exact noProg_allM f hf L

omit [DecidableEq Ctx] [DecidableEq M] in
theorem noProg_prepVerify (LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)) (Φ : F)
    (Ks : Fin (d + 1) → F) : NoProg (prepVerify (Ctx := Ctx) (M := M) S h LJ Φ Ks) := by
  classical
  exact noProg_allM _ (fun _ => NoProg.bind (noProg_bro _) fun _ =>
      NoProg.bind (noProg_bro _) fun _ => NoProg.pure _) _

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- The part of a batch before the honest round-2 response, `prepPre`, makes no programming
query. -/
theorem noProg_prepPre (σ : A.St) (Kh : F) : NoProg (prepPre h A σ Kh) := by
  classical
  exact NoProg.bind (noProg_bstage _) fun _ => NoProg.bind (noProg_bro _) fun _ =>
      NoProg.bind (noProg_bro _) fun _ => NoProg.pure _

omit [DecidableEq Ctx] [DecidableEq M] in
/-- The part of a batch after the honest response, `prepTail`, makes no programming query. -/
theorem noProg_prepTail (hpub : Fin π → PubTuple G) (μ : Fin π → F × F)
    (x : A.St × (Fin (d + 1) → F) × F × F) (fr : Bool) :
    NoProg (prepTail S h A hpub μ x fr) := by
  classical
  exact NoProg.bind (noProg_bstage _) fun _ => NoProg.bind (noProg_prepVerify S h _ _ _) fun _ =>
      NoProg.pure _

theorem prepTail_seed_res {hpub : Fin π → PubTuple G} {μ : Fin π → F × F}
    {x : A.St × (Fin (d + 1) → F) × F × F} {fr : Bool} {st : SeedState (HDom d π F G Ctx M) F}
    {z : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F}
    (hz : z ∈ support ((simulateQ seedRO (prepTail S h A hpub μ x fr)).run st)) :
    z.1.Ks = x.2.1 ∧ z.1.Φ = x.2.2.1 ∧ z.1.ch = x.2.2.2 ∧ z.1.fresh = fr := by
  simp only [prepTail, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  exact ⟨rfl, rfl, rfl, rfl⟩

variable (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)

/-- **Provenance in a seeded batch run**: an answer of the final cache is from the initial cache,
at a logged point, or the programmed honest batch point (holding `Kₕ`). -/
theorem prepCompP_seed_prov (st : SeedState (HDom d π F G Ctx M) F)
    (z : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F)
    (hz : z ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run st))
    (x : HDom d π F G Ctx M) (v : F) (hx : z.2.1 x = some v) :
    st.1 x = some v ∨ (∃ i, ∃ hi : i < z.2.2.2.length, z.2.2.2[i] = x) ∨
      (x = progPt S hpub μh z.1.ch ∧ v = Kh) := by
  rw [prepCompP_eq] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, hz⟩ := hz
  rw [show simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (bprog (π := π) (Ctx := Ctx) (M := M) (progPt S hpub μh w₁.1.2.2.2) Kh) =
      seedRO (.inr (progPt S hpub μh w₁.1.2.2.2, Kh)) by simp [bprog], seedRO_run_prog] at hw₂
  simp only [support_pure, Set.mem_singleton_iff] at hw₂
  subst hw₂
  have hres := prepTail_seed_res S h A hz
  have hlog₂ := seedRO_log_prefix _ _ z hz
  rcases seedRO_cache_noProg _ (noProg_prepTail S h A _ _ _ _) _ z hz x v hx with h1 | h1
  · simp only at h1
    by_cases hxP : x = progPt S hpub μh w₁.1.2.2.2
    · by_cases hc : (w₁.2.1 x).isSome
      · rw [hxP] at hc h1 ⊢
        simp only [progC, hc, ite_true] at h1
        rcases seedRO_cache_noProg _ (noProg_prepPre h A σ Kh) st w₁ hw₁ _ v h1 with h2 | h2
        · exact Or.inl (hxP ▸ h2)
        · obtain ⟨i, _, hi, he⟩ := h2
          right; left
          refine ⟨i, lt_of_lt_of_le hi hlog₂.length_le, ?_⟩
          rw [← hxP] at he ⊢
          rw [← he]
          exact (List.IsPrefix.getElem hlog₂ hi).symm
      · rw [hxP] at hc h1
        simp only [progC, hc, Bool.false_eq_true, ite_false, QueryCache.cacheQuery_self] at h1
        right; right
        exact ⟨hxP.trans (by rw [hres.2.2.1]), (Option.some.inj h1).symm⟩
    · rw [progC_apply_of_ne _ _ hxP] at h1
      rcases seedRO_cache_noProg _ (noProg_prepPre h A σ Kh) st w₁ hw₁ x v h1 with h2 | h2
      · exact Or.inl h2
      · obtain ⟨i, _, hi, he⟩ := h2
        right; left
        refine ⟨i, lt_of_lt_of_le hi hlog₂.length_le, ?_⟩
        rw [← he]
        exact (List.IsPrefix.getElem hlog₂ hi).symm
  · obtain ⟨i, _, hi, he⟩ := h1
    exact Or.inr (Or.inl ⟨i, hi, he⟩)

/-- After a successful programming, the honest batch point holds `Kₕ` in the final cache. -/
theorem prepCompP_seed_fresh (st : SeedState (HDom d π F G Ctx M) F)
    (z : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F)
    (hz : z ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run st))
    (hf : z.1.fresh = true) : z.2.1 (progPt S hpub μh z.1.ch) = some Kh := by
  rw [prepCompP_eq] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, hz⟩ := hz
  rw [show simulateQ (seedRO (D := HDom d π F G Ctx M) (R := F))
      (bprog (π := π) (Ctx := Ctx) (M := M) (progPt S hpub μh w₁.1.2.2.2) Kh) =
      seedRO (.inr (progPt S hpub μh w₁.1.2.2.2, Kh)) by simp [bprog], seedRO_run_prog] at hw₂
  simp only [support_pure, Set.mem_singleton_iff] at hw₂
  subst hw₂
  have hres := prepTail_seed_res S h A hz
  dsimp only at hres hz
  rw [hres.2.2.1]
  have hok : progOk w₁.2.1 (progPt S hpub μh w₁.1.2.2.2, Kh) = true := hres.2.2.2 ▸ hf
  refine seedRO_cache_mono _ _ z hz ?_
  simp only
  cases hy : w₁.2.1 (progPt S hpub μh w₁.1.2.2.2) with
  | none => rw [progC_of_none (p := (progPt S hpub μh w₁.1.2.2.2, Kh)) hy]; simp
  | some w =>
    simp only [progOk, hy, decide_eq_true_eq] at hok
    subst hok
    rw [progC_of_some (p := (progPt S hpub μh w₁.1.2.2.2, w)) hy, hy]

/-- Where an answer of the rerun comes from, seen from the original run. -/
theorem rerun_cases (c₀ : (HSpec d π F G Ctx M).QueryCache) (u u' : List F) (s : ℕ)
    (hs : s ≤ u.length) (l : Fin (d + 1))
    (zr br : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F)
    (hz : zr ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])))
    (hb : br ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run
      (c₀, u.take s ++ u', [])))
    (hpz : posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr) = some s)
    (x : HDom d π F G Ctx M) (v : F) (hx : br.2.1 x = some v) :
    zr.2.1 x = some v ∨ (∃ i, ∃ _ : s < i, ∃ hi : i < br.2.2.2.length, br.2.2.2[i] = x) ∨
      (∃ hi : s < br.2.2.2.length, br.2.2.2[s] = x) ∨
      (x = progPt S hpub μh br.1.ch ∧ v = Kh) := by
  rcases prepCompP_seed_prov S h A σ hpub Kh μh _ br hb x v hx with h1 | ⟨i, hi, he⟩ | h1
  · exact Or.inl (seedRO_cache_mono _ _ zr hz h1)
  · rcases lt_trichotomy i s with his | rfl | his
    · left
      obtain ⟨hzs, -⟩ := posOf_spec (prepTgt (Ctx := Ctx) (M := M) A) hpz
      have ht := seedRO_log_take _ s c₀ u (u.take s ++ u') []
        (by simp [hs]) hs (by simp; omega) zr hz br hb
      simp only [List.length_nil, Nat.zero_add] at ht
      simp only [seedObs] at hzs
      have hzi : i < zr.2.2.2.length := by omega
      have hlog : zr.2.2.2[i] = br.2.2.2[i] := by
        have := congrArg (fun L => L[i]?) ht
        simp only [List.getElem?_take, show i < s + 1 by omega, ite_true,
          List.getElem?_eq_getElem hzi, List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      have hvz := seedRO_cache_log _ c₀ u [] i (by omega) (by simp) zr hz (by simpa using hzi)
      have hvb := seedRO_cache_log _ c₀ (u.take s ++ u') [] i (by simp; omega) (by simp) br hb
        (by simpa using hi)
      have hvz' : zr.2.1 (zr.2.2.2[i]) = some (u[i]'(by omega)) := by
        convert hvz using 3; simp
      have hvb' : br.2.1 (br.2.2.2[i]) = some ((u.take s ++ u')[i]'(by simp; omega)) := by
        convert hvb using 3; simp
      rw [← he] at hx
      rw [hx, List.getElem_append_left (by simp; omega), List.getElem_take] at hvb'
      rw [← he, ← hlog, hvz', ← hvb']
    · exact Or.inr (Or.inr (Or.inl ⟨hi, he⟩))
    · exact Or.inr (Or.inl ⟨i, his, hi, he⟩)
  · exact Or.inr (Or.inr (Or.inr h1))

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem recPt_eq_recPt {LJ LJ' : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)}
    {l : Fin (d + 1)} {c c' : F}
    (h : recPt (Ctx := Ctx) (M := M) S LJ l c = recPt (Ctx := Ctx) (M := M) S LJ' l c')
        (j : Fin π) :
    (LJ l).1 j = (LJ' l).1 j ∧
      ((LJ' l).2 j).1 • S.g - c' • ((LJ l).1 j).A = ((LJ l).2 j).1 • S.g - c • ((LJ l).1 j).A ∧
      ((LJ' l).2 j).2 • S.g - c' • ((LJ l).1 j).B = ((LJ l).2 j).2 • S.g - c • ((LJ l).1 j).B := by
  have := congrFun (HDom.three.inj h) j
  simp only [recompute, KTuple.mk.injEq] at this
  obtain ⟨hp, ha, hb⟩ := this
  refine ⟨hp, ?_, ?_⟩
  · rw [← hp] at ha; exact ha.symm
  · rw [← hp] at hb; exact hb.symm

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
theorem recPt_eq_progPt {LJ : Fin (d + 1) → (Fin π → PubTuple G) × (Fin π → F × F)}
    {l : Fin (d + 1)} {c ch : F} {hpub : Fin π → PubTuple G} {μ : Fin π → F × F}
    (h : recPt (Ctx := Ctx) (M := M) S LJ l c = progPt S hpub μ ch) (j : Fin π) :
    (LJ l).1 j = hpub j ∧
      ((LJ l).2 j).1 • S.g - c • (hpub j).A = (μ j).1 • S.g - ch • (hpub j).A ∧
      ((LJ l).2 j).2 • S.g - c • (hpub j).B = (μ j).2 • S.g - ch • (hpub j).B := by
  have := congrFun (HDom.three.inj h) j
  simp only [recompute, batchKR, KTuple.mk.injEq] at this
  obtain ⟨hp, ha, hb⟩ := this
  rw [hp] at ha hb
  exact ⟨hp, ha, hb⟩

/-- **Binding.** Under the conditions of the failure analysis, the checked extractor finds every
key of corrupted participant `l` from the original run and a good rerun. -/
theorem prepKeys_isSome (l : Fin (d + 1)) (hl : l ≠ h) (c₀ : (HSpec d π F G Ctx M).QueryCache)
    (u u' : List F) (s : ℕ) (hs : s ≤ u.length)
    (zr br : PrepRes d π F G A.St × SeedState (HDom d π F G Ctx M) F)
    (hz : zr ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])))
    (hb : br ∈ support ((simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run
      (c₀, u.take s ++ u', [])))
    (hpz : posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr) = some s)
    (hpb : posOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs br) = some s)
    (hvz : ValidObs (prepTgt A) (prepValid S h A) l (seedObs zr))
    (hvb : ValidObs (prepTgt A) (prepValid S h A) l (seedObs br))
    (hc : chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs br) ≠
      chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr))
    (hfr : zr.1.fresh = true) (hcoll : ¬CollTP zr.2.1)
    (hbad : ¬BadRerun A (seedObs zr) (seedObs br) s
      ((chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr)).getD 0)) :
    (prepKeys S A (seedObs zr) (seedObs br) l).isSome := by
  obtain ⟨c, hcz, ⟨hφz, hchz, hXz⟩⟩ := hvz
  obtain ⟨c', hcb, ⟨hφb, hchb, hXb⟩⟩ := hvb
  have hcc : c ≠ c' := fun e => hc (by rw [hcb, hcz, e])
  have e1 : (chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs zr)).getD 0 = c := by
    rw [hcz]; rfl
  have e2 : (chalOf (prepTgt (Ctx := Ctx) (M := M) A) l (seedObs br)).getD 0 = c' := by
    rw [hcb]; rfl
  rw [e1] at hbad
  simp only [BadRerun, seedObs] at hbad
  simp only [seedObs, chalOf] at hcz hcb hφz hchz hXz hφb hchb hXb hpz hpb
  -- the same target, so the same `Φ`
  have htgt := tgt_eq_of_pos (prepTgt (Ctx := Ctx) (M := M) A) hs hz hb hpz hpb
  simp only [prepTgt, HDom.four.injEq, true_and] at htgt
  -- the rerun's target is at position `s`
  obtain ⟨hbs, hbt⟩ := posOf_spec (prepTgt (Ctx := Ctx) (M := M) A) hpb
  simp only [prepTgt] at hbs hbt
  -- a post-fork answer avoids the hit set
  have hpost : ∀ i (hsi : s < i) (hi : i < br.2.2.2.length) v, br.2.1 (br.2.2.2[i]) = some v →
      v ∉ hitSet A (seedObs zr) c c' := by
    intro i hsi hi v hv hmem
    refine hbad ⟨i, _, v, hsi, List.getElem?_eq_getElem hi, hv, fun x₀ v₀ hx₀ hv₀' => ?_⟩
    rw [List.getElem?_eq_getElem hbs, hbt] at hx₀
    cases hx₀
    simp only [prepTgt] at hcb
    rw [hcb] at hv₀'
    cases hv₀'
    exact hmem
  have cases := rerun_cases S h A σ hpub Kh μh c₀ u u' s hs l zr br hz hb hpz
  -- the round-1 values agree
  have hKs : br.1.Ks = zr.1.Ks := by
    rw [htgt.symm] at hφb
    rcases cases _ _ hφb with h1 | ⟨i, hsi, hi, he⟩ | ⟨hi, he⟩ | ⟨he, -⟩
    · by_contra hne
      exact hcoll ⟨_, _, fun e => hne (HDom.phi.inj e), trivial, trivial, _, h1, hφz⟩
    · exact absurd (by simp [hitSet, seedObs]) (hpost i hsi hi _ (he ▸ hφb))
    · rw [hbt] at he; cases he
    · cases he
  rw [hKs] at hXb
  -- the case analysis on the rerun's batch point
  have key : ∀ j, (candW S ((zr.1.LJ l).1 j).A ((zr.1.LJ l).2 j).1 ((br.1.LJ l).2 j).1 (c - c')
        ((c - c') - (zr.1.ch - br.1.ch))).isSome ∧
      (candW S ((zr.1.LJ l).1 j).B ((zr.1.LJ l).2 j).2 ((br.1.LJ l).2 j).2 (c - c')
        ((c - c') - (zr.1.ch - br.1.ch))).isSome := by
    -- the standard case: the same batch point
    have std : recPt (Ctx := Ctx) (M := M) S zr.1.LJ l c = recPt S br.1.LJ l c' → ∀ j,
        (candW S ((zr.1.LJ l).1 j).A ((zr.1.LJ l).2 j).1 ((br.1.LJ l).2 j).1 (c - c')
          ((c - c') - (zr.1.ch - br.1.ch))).isSome ∧
        (candW S ((zr.1.LJ l).1 j).B ((zr.1.LJ l).2 j).2 ((br.1.LJ l).2 j).2 (c - c')
          ((c - c') - (zr.1.ch - br.1.ch))).isSome := by
      intro heq j
      obtain ⟨_, ha, hb'⟩ := recPt_eq_recPt S heq j
      exact ⟨by simp [candW, special_sound hcc ha], by simp [candW, special_sound hcc hb']⟩
    rcases cases _ _ hXb with h1 | ⟨i, hsi, hi, he⟩ | ⟨hi, he⟩ | ⟨he, hKh⟩
    · by_cases heq : recPt (Ctx := Ctx) (M := M) S zr.1.LJ l c = recPt S br.1.LJ l c'
      · exact std heq
      · exact absurd ⟨_, _, heq, trivial, trivial, _, hXz, h1⟩ hcoll
    · exact absurd (by simp [hitSet, seedObs]) (hpost i hsi hi _ (he ▸ hXb))
    · rw [hbt] at he; cases he
    · -- the copy case
      have hP := prepCompP_seed_fresh S h A σ hpub Kh μh _ zr hz hfr
      rw [← hKh] at hP
      have hXP : recPt (Ctx := Ctx) (M := M) S zr.1.LJ l c = progPt S hpub μh zr.1.ch := by
        by_contra hne
        exact hcoll ⟨_, _, hne, trivial, trivial, _, hXz, hP⟩
      rw [htgt.symm] at hchb
      rcases cases _ _ hchb with h1 | ⟨i, hsi, hi, he'⟩ | ⟨hi, he'⟩ | ⟨he', -⟩
      · -- the honest challenge is the same: the standard case
        rw [hchz] at h1
        have e := Option.some.inj h1
        rw [e] at hXP
        exact std (hXP.trans he.symm)
      · have hne : br.1.ch ≠ c' - c + zr.1.ch := fun e =>
          hpost i hsi hi _ (he' ▸ hchb) (by simp [hitSet, seedObs, e])
        have hden : (c - c') - (zr.1.ch - br.1.ch) ≠ 0 := by
          intro e; apply hne; linear_combination e
        intro j
        obtain ⟨hp, ha, hb'⟩ := recPt_eq_progPt S hXP j
        obtain ⟨-, ha', hb''⟩ := recPt_eq_progPt S he j
        rw [hp]
        refine ⟨?_, ?_⟩
        · have := special_sound_copy hden ha ha'
          unfold candW; split_ifs <;> simp_all
        · have := special_sound_copy hden hb' hb''
          unfold candW; split_ifs <;> simp_all
      · rw [hbt] at he'
        exact absurd (HDom.four.inj he').1 hl
      · cases he'
  simp only [prepKeys]
  rw [e1, e2]
  simp only [seedObs]
  refine optAll_isSome fun j => ?_
  obtain ⟨ha, hb'⟩ := key j
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨b, hb''⟩ := Option.isSome_iff_exists.1 hb'
  rw [ha', hb'']
  rfl

end Frost.ROM.Interactive
