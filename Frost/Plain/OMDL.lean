import Frost.Plain.Eager
import VCVio.OracleComp.SimSemantics.Append

/-!
  # The one-more discrete-logarithm (OMDL) assumption

  An OMDL adversary gets `k + 1` uniformly random group elements `xᵢ • g` and a discrete-log
  oracle, and must output every `xᵢ` while making at most `k` oracle queries (`omdlExp`, each
  query counts). This is the assumption under which plain FROST is proved (Bellare, Crites,
  Komlo, Maller, Tessaro, Zhu, CRYPTO 2022).

  Checked claims:

  * `dlogOf_smul`: the oracle answers the true discrete logarithm.
  * `omdlExp_cached`: an adversary wrapped with a cache of its oracle answers (`cached`) wins the
    standard experiment exactly when the bare adversary wins the experiment that counts *distinct*
    queried points (`omdlDist`).
-/

open OracleComp OracleSpec

namespace Frost.Plain

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The discrete-log oracle. -/
abbrev DLS (F G : Type) := G →ₒ F

/-- An OMDL adversary's oracles: coins and the discrete-log oracle. -/
abbrev OSpec (F G : Type) := unifSpec + DLS F G

open Classical in
/-- The discrete logarithm of `P` to the base `g` (`0` if there is none). -/
noncomputable def dlogOf (g P : G) : F := if hP : ∃ a : F, a • g = P then hP.choose else 0

/-- When `· • g` is injective, the discrete logarithm of `a • g` is `a`: the oracle answers the true
logarithm. -/
theorem dlogOf_smul {g : G} (hinj : Function.Injective (· • g : F → G)) (a : F) :
    dlogOf g (a • g) = a := by
  have hP : ∃ b : F, b • g = a • g := ⟨a, rfl⟩
  classical
  unfold dlogOf
  rw [dite_eq_left hP]
  exact hinj hP.choose_spec

/-- An OMDL adversary against `k + 1` challenges. -/
abbrev OMDLAdv (F G : Type) (k : ℕ) :=
  (Fin (k + 1) → G) → OracleComp (OSpec F G) (Fin (k + 1) → F)

/-- Forward the coins. -/
def coinsI {σ : Type} : QueryImpl unifSpec (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)

/-- The discrete-log oracle counting its queries. -/
noncomputable def countDL (g : G) : QueryImpl (DLS F G) (StateT ℕ ProbComp) := fun P =>
  StateT.mk fun n => pure (dlogOf g P, n + 1)

variable [SampleableType F] [DecidableEq F]

/-- **The OMDL experiment**: all `k + 1` logarithms, with at most `k` oracle queries. -/
noncomputable def omdlExp (g : G) (k : ℕ) (B : OMDLAdv F G k) : ProbComp Bool := do
  let xs ← ($ᵗ (Fin (k + 1) → F) : ProbComp _)
  let z ← (simulateQ (coinsI (σ := ℕ) + countDL g) (B fun i => xs i • g)).run 0
  pure (decide (z.1 = xs ∧ z.2 ≤ k))

variable [DecidableEq G]

/-- The discrete-log oracle recording the set of queried points. -/
noncomputable def distDL (g : G) : QueryImpl (DLS F G) (StateT (Finset G) ProbComp) := fun P =>
  StateT.mk fun S => pure (dlogOf g P, insert P S)

/-- The experiment counting distinct queried points. -/
noncomputable def omdlDist (g : G) (k : ℕ) (B : OMDLAdv F G k) : ProbComp Bool := do
  let xs ← ($ᵗ (Fin (k + 1) → F) : ProbComp _)
  let z ← (simulateQ (coinsI (σ := Finset G) + distDL g) (B fun i => xs i • g)).run ∅
  pure (decide (z.1 = xs ∧ z.2.card ≤ k))

/-- Answer repeated discrete-log queries from a cache. -/
def cacheI : QueryImpl (OSpec F G) (StateT (List (G × F)) (OracleComp (OSpec F G)))
  | .inl n => (liftM (liftM ((OSpec F G).query (.inl n)) : OracleComp (OSpec F G) _) :
      StateT (List (G × F)) (OracleComp (OSpec F G)) _)
  | .inr P => StateT.mk fun c =>
    match c.lookup P with
    | some z => pure (z, c)
    | none => do
      let z ← (liftM ((OSpec F G).query (.inr P)) : OracleComp (OSpec F G) F)
      pure (z, (P, z) :: c)

/-- The adversary with a cache in front of the discrete-log oracle. -/
def cached {k : ℕ} (B : OMDLAdv F G k) : OMDLAdv F G k := fun chal =>
  (simulateQ cacheI (B chal)).run' []

/-- `coinsI` forwards a coin query and leaves the state unchanged. -/
theorem coinsI_run {σ : Type} (n : ℕ) (s : σ) :
    (coinsI (σ := σ) n).run s =
      (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp [coinsI, QueryImpl.liftTarget]

/-- The cache holds true logarithms, of distinct points, forming the set `S`. -/
def CInv (g : G) (c : List (G × F)) (S : Finset G) : Prop :=
  (∀ e ∈ c, e.2 = dlogOf g e.1) ∧ (c.map Prod.fst).Nodup ∧ (c.map Prod.fst).toFinset = S

omit [SampleableType F] [DecidableEq F] in
/-- The inductive core of `omdlExp_cached`. From a cache `c` satisfying `CInv g c S`, running the
cached computation against the counting oracle with the counter at `c.length`, and keeping the
output and the final counter, is running the bare computation against the oracle recording
distinct points from `S`, and keeping the output and the number of recorded points. -/
theorem cached_run {α : Type} (g : G) (oa : OracleComp (OSpec F G) α) :
    ∀ c S, CInv g c S →
      (fun z => (z.1.1, z.2)) <$> (simulateQ (coinsI (σ := ℕ) + countDL g)
          ((simulateQ cacheI oa).run c)).run c.length =
        (fun z => (z.1, z.2.card)) <$>
            (simulateQ (coinsI (σ := Finset G) + distDL g) oa).run S := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c S hI
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rw [← hI.2.2, List.toFinset_card_of_nodup hI.2.1, List.length_map]
  | query_bind t k ih =>
    intro c S hI
    rcases t with n | P
    · simp only [simulateQ_bind, simulateQ_spec_query, cacheI, StateT.run_bind]
      rw [StateT.run_monadLift]
      simp only [monadLift_self, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
        QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_pure,
        map_bind, pure_bind, bind_assoc]
      rw [coinsI_run, coinsI_run]
      simp only [bind_map_left]
      congr 1
      funext u
      exact ih u c S hI
    · simp only [simulateQ_bind, simulateQ_spec_query, cacheI, StateT.run_bind]
      have hd : ∀ T : Finset G, (distDL (F := F) g P).run T = pure (dlogOf g P, insert P T) :=
        fun T => rfl
      simp only [QueryImpl.add_apply_inr, hd, pure_bind]
      cases hl : c.lookup P with
      | some z =>
        obtain ⟨l₁, l₂, hc, -⟩ := List.lookup_eq_some_iff.mp hl
        have hmem : (P, z) ∈ c := by rw [hc]; simp
        have hz : z = dlogOf g P := hI.1 _ hmem
        have hPS : P ∈ S := by
          rw [← hI.2.2]
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨_, hmem, rfl⟩
        simp only [StateT.run_mk, hl, simulateQ_pure, StateT.run_pure, pure_bind,
          Finset.insert_eq_of_mem hPS]
        rw [← hz]
        exact ih z c S hI
      | none =>
        simp only [StateT.run_mk, hl, simulateQ_bind, simulateQ_spec_query, QueryImpl.add_apply_inr,
          simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        have hcnt : (countDL (F := F) g P).run c.length = pure (dlogOf g P, c.length + 1) := rfl
        rw [hcnt, pure_bind]
        have hP : P ∉ c.map Prod.fst := by
          intro hm
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          have := List.lookup_eq_none_iff.mp hl e he
          simp at this
        have hI' : CInv g ((P, dlogOf g P) :: c) (insert P S) := by
          refine ⟨fun e he => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp he with rfl | he
            · rfl
            · exact hI.1 e he
          · simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hP, hI.2.1⟩
          · rw [← hI.2.2]; simp
        have := ih (dlogOf (F := F) g P) _ _ hI'
        simpa using this

/-- **Caching.** The cached adversary wins the standard OMDL experiment exactly when the bare
adversary wins with at most `k` *distinct* queried points. -/
theorem omdlExp_cached (g : G) (k : ℕ) (B : OMDLAdv F G k) :
    omdlExp g k (cached B) = omdlDist g k B := by
  unfold omdlExp omdlDist cached
  congr 1
  funext xs
  have := cached_run g (B fun i => xs i • g) [] ∅ ⟨by simp, by simp, by simp⟩
  simp only [List.length_nil] at this
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
  calc ((Prod.map Prod.fst id) <$> (simulateQ (coinsI (σ := ℕ) + countDL g)
          ((simulateQ cacheI (B fun i => xs i • g)).run [])).run 0) >>=
        (fun z => pure (decide (z.1 = xs ∧ z.2 ≤ k)))
      = ((fun z => (z.1.1, z.2)) <$> (simulateQ (coinsI (σ := ℕ) + countDL g)
          ((simulateQ cacheI (B fun i => xs i • g)).run [])).run 0) >>=
        (fun z => pure (decide (z.1 = xs ∧ z.2 ≤ k))) := rfl
    _ = ((fun z => (z.1, z.2.card)) <$> (simulateQ (coinsI (σ := Finset G) + distDL g)
          (B fun i => xs i • g)).run ∅) >>=
        (fun z => pure (decide (z.1 = xs ∧ z.2 ≤ k))) := by rw [this]
    _ = _ := by simp only [bind_map_left]

end Frost.Plain
