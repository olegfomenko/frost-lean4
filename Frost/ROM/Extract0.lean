import Frost.ROM.GExt2

/-!
  # Extraction from a lazily logged run (R4)

  The block extractions with the original run made against an **empty** seed (a lazy run that
  logs its fresh points) and the rewinding seeded by the logged answers (`kgExtract0`,
  `prepExtract0`) have the distributions of `kgExtract`, `prepExtract`. A reduction can run these
  with its random-oracle answers coming from elsewhere.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG Frost.ROM

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  [Inhabited F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- Marginalizing the seed: a continuation of the original run that depends only on the
observation sees the empty-seed run. -/
theorem seed_marginal {D R α β : Type} [DecidableEq D] [SampleableType R] [DecidableEq R]
    (oa : OracleComp (PSpec D R) α) (n : ℕ) (c : (D →ₒ R).QueryCache)
    (k : Obs α D R → ProbComp β) :
    (do
      let u ← unifList R n
      let z ← seedObs <$> (simulateQ seedRO oa).run (c, u, [])
      k z) =ᵈ (do
      let z ← seedObs <$> (simulateQ seedRO oa).run (c, [], [])
      k z) := by
  have := (seedRO_append_evalDist oa n c [] []).bind_left k
  simpa [bind_assoc] using this

/-- KeyGen extraction from the lazily logged run. -/
def kgExtract0 (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G) (Q N : ℕ) :
    ProbComp (Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)) := do
  let z ← seedObs <$> (simulateQ seedRO (kgComp S h A hb)).run (c₁, [], [])
  let es ← kgRewind S h A c₁ hb Q N (logVals z) z
  pure (z, kgSecrets S h A z es)

theorem kgRewind_logVals (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G)
    (Q N : ℕ) {u : List F} (hu : u.length = Q)
    {zr : KGRes A × SeedState (HDom d π F G Ctx M) F}
    (hz : zr ∈ support ((simulateQ seedRO (kgComp S h A hb)).run (c₁, u, []))) :
    kgRewind S h A c₁ hb Q N u (seedObs zr) =
      kgRewind S h A c₁ hb Q N (logVals (seedObs zr)) (seedObs zr) := by
  unfold kgRewind
  congr 1; funext l
  split_ifs
  · rfl
  · exact extractOne_logVals _ _ _ c₁ Q N l hu hz

/-- KeyGen extraction from the lazily logged run, `kgExtract0`, has the distribution of
`kgExtract`: rewinding needs only the logged answers (`kgRewind_logVals`), and the seed of the
original run is then marginalized (`seed_marginal`). -/
theorem kgExtract_eq0 (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G)
    (Q N : ℕ) : kgExtract S h A c₁ hb Q N =ᵈ kgExtract0 S h A c₁ hb Q N := by
  let : MeasurableSpace (Obs (KGRes A) (HDom d π F G Ctx M) F × Option (Fin (d + 1) → F)) := ⊤
  have e : kgExtract S h A c₁ hb Q N =ᵈ (do
      let u ← unifList F Q
      let z ← seedObs <$> (simulateQ seedRO (kgComp S h A hb)).run (c₁, u, [])
      let es ← kgRewind S h A c₁ hb Q N (logVals z) z
      pure (z, kgSecrets S h A z es)) := by
    refine EvalDistEq.of_evalDist_eq ?_
    unfold kgExtract
    refine evalDist_bind_congr_of_support _ _ _ fun u hu => ?_
    have hlen := length_of_mem_support_unifList hu
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine evalDist_bind_congr_of_support _ _ _ fun zr hz => ?_
    rw [kgRewind_logVals S h A c₁ hb Q N hlen hz]
  exact e.trans (seed_marginal _ Q c₁ _)

/-- Preprocessing extraction from the lazily logged run. -/
def prepExtract0 (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ) :
    ProbComp (PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) := do
  let z ← seedObs <$> (simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, [], [])
  let es ← prepRewind S h A σ hpub Kh μh c₀ Q N (logVals z) z
  pure (z, prepSecrets S h A z es)

/-- Preprocessing extraction from the lazily logged run, `prepExtract0`, has the distribution of
`prepExtract`: rewinding needs only the logged answers (`extractOne_logVals`), and the seed of the
original run is then marginalized (`seed_marginal`). -/
theorem prepExtract_eq0 (σ : A.St) (hpub : Fin π → PubTuple G) (Kh : F) (μh : Fin π → F × F)
    (c₀ : (HSpec d π F G Ctx M).QueryCache) (Q N : ℕ) :
    prepExtract S h A σ hpub Kh μh c₀ Q N =ᵈ prepExtract0 S h A σ hpub Kh μh c₀ Q N := by
  let : MeasurableSpace (PObs d π F G Ctx M A.St × Option (Fin (d + 1) → Fin π → F × F)) := ⊤
  have e : prepExtract S h A σ hpub Kh μh c₀ Q N =ᵈ (do
      let u ← unifList F Q
      let z ← seedObs <$> (simulateQ seedRO (prepCompP S h A σ hpub Kh μh)).run (c₀, u, [])
      let es ← prepRewind S h A σ hpub Kh μh c₀ Q N (logVals z) z
      pure (z, prepSecrets S h A z es)) := by
    refine EvalDistEq.of_evalDist_eq ?_
    unfold prepExtract
    refine evalDist_bind_congr_of_support _ _ _ fun u hu => ?_
    have hlen := length_of_mem_support_unifList hu
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine evalDist_bind_congr_of_support _ _ _ fun zr hz => ?_
    have : prepRewind S h A σ hpub Kh μh c₀ Q N u (seedObs zr) =
        prepRewind S h A σ hpub Kh μh c₀ Q N (logVals (seedObs zr)) (seedObs zr) := by
      unfold prepRewind
      congr 1; funext l
      split_ifs
      · rfl
      · exact extractOne_logVals _ _ _ c₀ Q N l hlen hz
    rw [this]
  exact e.trans (seed_marginal _ Q c₀ _)

end Frost.ROM.Interactive
