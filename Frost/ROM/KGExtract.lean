import Frost.ROM.Extract
import Frost.ROM.Interactive
import Frost.ROM.KeyGen

/-!
  # Extracting the corrupted participants' KeyGen secrets (R4)

  The forger's KeyGen round-1 stage, followed by the honest participant's verification queries,
  is a pure random-oracle computation (`kgComp`). For each corrupted participant `ℓ`, its proof's
  challenge is the answer at `H(ℓ, Φ, φₗ₀, Rₗ)`. The generic extractor of `Frost/ROM/Extract.lean`
  rewinds `kgComp` at that point; two accepting transcripts with distinct challenges give
  `aₗ₀ = (μ - μ') / (c - c')` with `aₗ₀ • g = φₗ₀` (`kgWitness_spec`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.ROM.Interactive

open Frost.DKG

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]
  (S : Setup (d + 1) F G Ctx) (h : Fin (d + 1)) (A : Forger d π F G Ctx M)

/-- The proof point of participant `l` in a broadcast. -/
def kgPt (bc : Fin (d + 1) → Round1Msg (d + 1) F G) (l : Fin (d + 1)) : HDom d π F G Ctx M :=
  .kg l S.ctx ((bc l).commitment 0) (bc l).proof.commitment

/-- A random-oracle query in a block computation. -/
def bro (x : HDom d π F G Ctx M) : OracleComp (PSpec (HDom d π F G Ctx M) F) F :=
  liftM ((PSpec (HDom d π F G Ctx M) F).query (Sum.inl x))

/-- A programming query in a block computation. -/
def bprog (x : HDom d π F G Ctx M) (v : F) : OracleComp (PSpec (HDom d π F G Ctx M) F) Bool :=
  liftM ((PSpec (HDom d π F G Ctx M) F).query (Sum.inr (x, v)))

/-- A forger stage inside a block computation. -/
def bstage {α : Type} (oa : OracleComp (HSpec d π F G Ctx M) α) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) α :=
  liftComp oa (PSpec (HDom d π F G Ctx M) F)

/-- `l`'s KeyGen proof verifies with challenge `c`. -/
def kgOk (bc : Fin (d + 1) → Round1Msg (d + 1) F G) (l : Fin (d + 1)) (c : F) : Prop :=
  (bc l).proof.response • S.g = (bc l).proof.commitment + c • (bc l).commitment 0

instance (bc : Fin (d + 1) → Round1Msg (d + 1) F G) (l : Fin (d + 1)) (c : F) :
    Decidable (kgOk S bc l c) :=
  inferInstanceAs (Decidable (_ = _))

/-- The honest participant's verification of the corrupted KeyGen proofs (the queries of
`kg2Prog`, in its order). -/
def kgVerify (bc : Fin (d + 1) → Round1Msg (d + 1) F G) :
    OracleComp (PSpec (HDom d π F G Ctx M) F) Bool :=
  (others h).allM fun l => do
    let c ← bro (kgPt (π := π) (M := M) S bc l)
    pure (decide (kgOk S bc l c))

/-- KeyGen round 1 of the forger followed by the honest verification, as a pure random-oracle
computation: the forger's state, the corrupted broadcasts, and whether they were accepted. -/
def kgComp (hb : Round1Msg (d + 1) F G) :
    OracleComp (PSpec (HDom d π F G Ctx M) F)
      (A.St × (Fin (d + 1) → Round1Msg (d + 1) F G) × Bool) := do
  let (σ, bc) ← bstage (A.kg1 hb)
  let ok ← kgVerify S h bc
  pure (σ, bc, ok)

/-- The block's result type. -/
abbrev KGRes := A.St × (Fin (d + 1) → Round1Msg (d + 1) F G) × Bool

/-- The target of `l`'s proof. -/
def kgTgt (l : Fin (d + 1)) (r : KGRes A) : HDom d π F G Ctx M := kgPt S r.2.1 l

/-- `l`'s proof is accepted with challenge `c`. -/
def kgValid (l : Fin (d + 1)) (o : Obs (KGRes A) (HDom d π F G Ctx M) F) (c : F) : Prop :=
  kgOk S o.1.2.1 l c

instance (l : Fin (d + 1)) (o : Obs (KGRes A) (HDom d π F G Ctx M) F) (c : F) :
    Decidable (kgValid S A l o c) :=
  inferInstanceAs (Decidable (kgOk _ _ _ _))

/-- The witness from two transcripts of `l`'s proof. -/
def kgWitness (l : Fin (d + 1)) (z b : Obs (KGRes A)
    (HDom d π F G Ctx M) F) : F :=
  ((z.1.2.1 l).proof.response - (b.1.2.1 l).proof.response) /
    ((chalOf (kgTgt S A) l z).getD 0 - (chalOf (kgTgt S A) l b).getD 0)

omit [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F] in
/-- **Special soundness for KeyGen proofs.** Two accepted transcripts of the same target with
distinct challenges give the discrete logarithm of `φₗ₀`. -/
theorem kgWitness_spec (l : Fin (d + 1))
    (z b : Obs (KGRes A) (HDom d π F G Ctx M) F)
    (hz : ValidObs (kgTgt S A) (kgValid S A) l z) (hb : ValidObs (kgTgt S A) (kgValid S A) l b)
    (ht : kgTgt S A l z.1 = kgTgt S A l b.1)
    (hc : chalOf (kgTgt S A) l b ≠ chalOf (kgTgt S A) l z) :
    kgWitness S A l z b • S.g = (z.1.2.1 l).commitment 0 := by
  obtain ⟨cz, hcz, hvz⟩ := hz
  obtain ⟨cb, hcb, hvb⟩ := hb
  simp only [kgTgt, kgPt, HDom.kg.injEq] at ht
  obtain ⟨-, -, hφ, hR⟩ := ht
  unfold kgValid kgOk at hvz hvb
  rw [← hφ, ← hR] at hvb
  have hne : cz - cb ≠ 0 := sub_ne_zero.2 fun e => hc (by rw [hcb, hcz, e])
  simp only [kgWitness, hcz, hcb, Option.getD_some]
  rw [div_eq_inv_mul, mul_smul, sub_smul, hvz, hvb]
  rw [show (z.1.2.1 l).proof.commitment + cz • (z.1.2.1 l).commitment 0 -
      ((z.1.2.1 l).proof.commitment + cb • (z.1.2.1 l).commitment 0) =
      (cz - cb) • (z.1.2.1 l).commitment 0 by rw [sub_smul]; abel]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Extraction results for every participant (none for the honest one). -/
def kgRewind (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G) (Q N : ℕ)
    (u : List F) (z : Obs (KGRes A) (HDom d π F G Ctx M) F) :
    ProbComp (List (Option (Obs (KGRes A)
      (HDom d π F G Ctx M) F))) :=
  (List.finRange (d + 1)).mapM fun l =>
    if l = h then pure none else
      extractOne (kgTgt S A) (kgValid S A) (kgComp S h A hb) c₁ Q N l u z

/-- The extracted secrets, if every corrupted participant was extracted. -/
def kgSecrets (z : Obs (KGRes A) (HDom d π F G Ctx M) F)
    (es : List (Option (Obs (KGRes A)
      (HDom d π F G Ctx M) F))) : Option (Fin (d + 1) → F) :=
  if ∀ l : Fin (d + 1), l ≠ h → (es[l.1]?).join.isSome then
    some fun l => match (es[l.1]?).join with
      | some b => kgWitness S A l z b
      | none => 0
  else none

/-- **KeyGen extraction**: the seeded run of the forger's round 1 and the verification queries,
then rewinding for every corrupted participant. -/
def kgExtract (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G) (Q N : ℕ) :
    ProbComp (Obs (KGRes A) (HDom d π F G Ctx M) F ×
      Option (Fin (d + 1) → F)) := do
  let u ← unifList F Q
  let z ← seedObs <$> (simulateQ seedRO (kgComp S h A hb)).run (c₁, u, [])
  let es ← kgRewind S h A c₁ hb Q N u z
  pure (z, kgSecrets S h A z es)

/-- **Correctness of KeyGen extraction**: extracted secrets are the discrete logarithms of the
corrupted participants' `φₗ₀`. -/
theorem kgExtract_correct (c₁ : (HSpec d π F G Ctx M).QueryCache) (hb : Round1Msg (d + 1) F G)
    (Q N : ℕ) {r : _} (hr : r ∈ support (kgExtract S h A c₁ hb Q N)) {sec : Fin (d + 1) → F}
    (hsec : r.2 = some sec) (l : Fin (d + 1)) (hl : l ≠ h) :
    sec l • S.g = (r.1.1.2.1 l).commitment 0 := by
  simp only [kgExtract, mem_support_bind_iff, support_map, Set.mem_image, support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨u, hu, _, ⟨z', hz', rfl⟩, es, hes, rfl⟩ := hr
  have hlen := length_of_mem_support_unifList hu
  simp only [kgSecrets] at hsec
  split_ifs at hsec with hall
  obtain rfl := Option.some.inj hsec.symm
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1 (hall l hl)
  simp only [hb']
  obtain ⟨hi, hmem⟩ := mem_support_mapM_getElem hes l.1 (by simp; omega)
  have hel : es[l.1]? = some es[l.1] := List.getElem?_eq_getElem hi
  rw [hel, Option.join] at hb'
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, hl, ite_false] at hmem
  rw [show es[l.1] = some b by simpa using hb'] at hmem
  obtain ⟨hv, hgood, ht⟩ := extractOne_spec (kgTgt S A) (kgValid S A) (kgComp S h A hb) c₁ Q N l
    hlen hz' hmem
  exact kgWitness_spec S A l _ b hv hgood.1 ht hgood.2.2

/-- **Failure of KeyGen extraction.** Every corrupted proof is valid and was answered by one of
the first `Q` seed entries, yet some secret was not extracted: probability at most
`d Q (1/(N+1) + N/|F|)`. -/
theorem kgExtract_fail_le [Fintype F] (c₁ : (HSpec d π F G Ctx M).QueryCache)
    (hb : Round1Msg (d + 1) F G) (Q N : ℕ) :
    Pr{let r ← kgExtract S h A c₁ hb Q N}[(∀ l, l ≠ h →
        ValidObs (kgTgt S A) (kgValid S A) l r.1 ∧ ∃ s < Q, posOf (kgTgt S A) l r.1 = some s) ∧
        r.2 = none] ≤
      d * (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
  let E : Fin (d + 1) → Obs (KGRes A)
      (HDom d π F G Ctx M) F × Option (Obs (KGRes A)
      (HDom d π F G Ctx M) F) → Prop := fun l r =>
    ValidObs (kgTgt S A) (kgValid S A) l r.1 ∧
      (∃ s < Q, posOf (kgTgt S A) l r.1 = some s) ∧ r.2 = none
  let C : Fin (d + 1) → ProbComp _ := fun l => do
    let u ← unifList F Q
    let z ← seedObs <$> (simulateQ seedRO (kgComp S h A hb)).run (c₁, u, [])
    let es ← kgRewind S h A c₁ hb Q N u z
    pure (z, (es[l.1]?).join)
  have hstep : Pr{let r ← kgExtract S h A c₁ hb Q N}[(∀ l, l ≠ h →
        ValidObs (kgTgt S A) (kgValid S A) l r.1 ∧ ∃ s < Q, posOf (kgTgt S A) l r.1 = some s) ∧
        r.2 = none] ≤ ∑ l ∈ Finset.univ.erase h, Pr{let r ← C l}[E l r] := by
    let Dc : ProbComp _ := do
      let u ← unifList F Q
      let z ← seedObs <$> (simulateQ seedRO (kgComp S h A hb)).run (c₁, u, [])
      let es ← kgRewind S h A c₁ hb Q N u z
      pure (z, es)
    have h1 : kgExtract S h A c₁ hb Q N = (fun r => (r.1, kgSecrets S h A r.1 r.2)) <$> Dc := by
      simp [kgExtract, Dc, map_bind]
    have hC : ∀ l, C l = (fun r => (r.1, (r.2[l.1]?).join)) <$> Dc := fun l => by
      simp [C, Dc, map_bind]
    rw [h1, prEvent_map]
    calc _ ≤ Pr{let r ← Dc}[∃ l ∈ Finset.univ.erase h, E l (r.1, (r.2[l.1]?).join)] := by
          refine prEvent_mono _ _ _ fun r hr => ?_
          obtain ⟨hall, hnone⟩ := hr
          simp only [kgSecrets] at hnone
          split_ifs at hnone with hc
          push Not at hc
          obtain ⟨l, hl, hjoin⟩ := hc
          refine ⟨l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩, (hall l hl).1, (hall l hl).2, ?_⟩
          simpa using hjoin
      _ ≤ _ := (prEvent_exists_finset_le _ _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun l _ => by rw [hC, prEvent_map]))
  refine hstep.trans ?_
  have hcard : (Finset.univ.erase h).card = d := by simp
  calc _ ≤ ∑ _l ∈ Finset.univ.erase h,
        (Q * (((N : ℝ≥0∞) + 1)⁻¹ + N * (Fintype.card F : ℝ≥0∞)⁻¹)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlh : l ≠ h := Finset.ne_of_mem_erase hl
        have hCl : C l =ᵈ extractExp (kgTgt S A) (kgValid S A) (kgComp S h A hb) c₁ Q N l := by
          simp only [C, extractExp]
          refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun z => ?_
          have hm := mapM_getElem?_evalDistEq (fun l' : Fin (d + 1) =>
            if l' = h then (pure none : ProbComp _) else
              extractOne (kgTgt S A) (kgValid S A) (kgComp S h A hb) c₁ Q N l' u z)
            (List.finRange (d + 1)) l.1 (by simp; omega)
          simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, hlh, ite_false] at hm
          have := hm.bind_left fun x => (pure (z, x.join) : ProbComp _)
          simpa [kgRewind, map_eq_bind_pure_comp, bind_assoc] using this
        rw [hCl.prEvent_eq]
        exact prEvent_extractOne_fail_le _ _ _ _ _ _ _
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

end Frost.ROM.Interactive
