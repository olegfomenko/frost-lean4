import Frost.Plain.Game
import Frost.Plain.OMDL

/-!
  # Plain FROST: deterministic semantics of a game run

  Against a fixed random-oracle function `H`, a game run is deterministic. This module gives the
  honest participants' *pure* semantics (`implP`, a handler into `StateT _ Id`) and shows that
  the real run evaluated against `H` (`runH`) has the same output (`oaGame_out`), and that the
  honest participants' records satisfy the expected invariants.
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-! ## Generic facts about deterministic runs of simulations -/

section generic

variable {D ι σ α : Type} [DecidableEq D] {spec : OracleSpec ι}

omit [Field F] in
/-- If every step of the stateful handler `impl`, evaluated against `H` from any log, gives the
result and state of the pure handler `implP`, then so does every simulated computation. -/
theorem runH_sim_fst (H : D → F) (impl : QueryImpl spec (StateT σ (OracleComp (D →ₒ F))))
    (implP : QueryImpl spec (StateT σ Id))
    (hstep : ∀ t st L, (runH H ((impl t).run st) L).1 = ((implP t).run st : Id _))
    (oa : OracleComp spec α) :
    ∀ st L, (runH H ((simulateQ impl oa).run st) L).1 = ((simulateQ implP oa).run st : Id _) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L; rfl
  | query_bind t k ih =>
    intro st L
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runH_bind]
    rw [hstep, ih]
    rfl

omit [Field F] in
/-- An invariant `I` of the handler's state and the log that every step of `impl` preserves
(evaluated against `H`) is preserved by every simulated computation. -/
theorem runH_sim_inv (H : D → F) (impl : QueryImpl spec (StateT σ (OracleComp (D →ₒ F))))
    (I : σ → List D → Prop)
    (hstep : ∀ t st L, I st L →
      I (runH H ((impl t).run st) L).1.2 (runH H ((impl t).run st) L).2)
    (oa : OracleComp spec α) :
    ∀ st L, I st L → I (runH H ((simulateQ impl oa).run st) L).1.2
      (runH H ((simulateQ impl oa).run st) L).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st L h; exact h
  | query_bind t k ih =>
    intro st L hI
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runH_bind]
    exact ih _ _ _ (hstep t st L hI)

/-- A state invariant preserved by every step of a pure handler is preserved by every simulated
computation. -/
theorem sim_inv_id (implP : QueryImpl spec (StateT σ Id)) (I : σ → Prop)
    (hstep : ∀ t st, I st → I ((implP t).run st : Id _).2) (oa : OracleComp spec α) :
    ∀ st, I st → I ((simulateQ implP oa).run st : Id _).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro st h; exact h
  | query_bind t k ih =>
    intro st hI
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact ih _ _ (hstep t st hI)

end generic

/-! ## The honest participants' pure semantics -/

section pure

variable [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- All binding factors `H₁(ℓ, m, B)` (`0` outside the signing set), from a fixed function. -/
def rhoOf (H : PD n G M → F) (m : M) (B : CL n G) : List F :=
  (List.finRange n).map fun l => if (B l).isSome then H (.inl (l, m, B)) else 0

/-- Signing against a fixed function, with commitments `cp` and responses `resp i j B ρ c δ`,
under the key `Y + Δ • g` for the offset `(Δ, δ)` in force. -/
def signP (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (i : Fin n) (m : M) (B : CL n G)
    (st : PSt n F G M) : Option F × PSt n F G M :=
  if i ∈ corrSet e then (none, st) else
  match findPair cp st i B with
  | none => (none, st)
  | some j =>
    if NZ B then
      (some (resp i j B ((rhoOf H m B).getD i 0)
          (H (.inr (groupR B (rhoOf H m B), Y + st.off.1 • g, m))) (st.off.2 i)),
        { st with
          used := (i, j) :: st.used
          recs := st.recs ++ [⟨i, j, m, B, (rhoOf H m B).getD i 0,
            H (.inr (groupR B (rhoOf H m B), Y + st.off.1 • g, m)),
            resp i j B ((rhoOf H m B).getD i 0)
              (H (.inr (groupR B (rhoOf H m B), Y + st.off.1 • g, m))) (st.off.2 i),
            st.off.2 i, groupR B (rhoOf H m B)⟩]
          fix := true })
    else (none, st)

/-- The game's handler against a fixed function. -/
def implP (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) :
    QueryImpl (PSp n π F G M) (StateT (PSt n F G M) Id)
  | .inl x => pure (H x)
  | .inr (.prep i) => fun st => pure (prepH e (π := π) K cp st i)
  | .inr (.sign i m B) => fun st => pure (signP e g H cp resp Y i m B st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffH st Δ δ)

/-- The real responses (share `sh i + δ`). -/
noncomputable def respR (ns : Fin n → Fin K → F × F) (sh : Fin n → F) (i : Fin n) (j : ℕ)
    (B : CL n G) (ρ c δ : F) : F :=
  (nonce ns i j).1 + (nonce ns i j).2 * ρ + lamS S B i * (sh i + δ) * c

omit [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- A random-oracle query at `x`, evaluated against `H`, returns `H x` and logs `x` if it is new. -/
theorem runH_hq [DecidableEq G] [DecidableEq M] (H : PD n G M → F) (x : PD n G M)
    (L : List (PD n G M)) :
    runH H (hq (F := F) x) L = (H x, if x ∈ L then L else L ++ [x]) := by
  rw [show hq (F := F) x = (liftM (OracleSpec.query (spec := PH n F G M) x) >>= pure) from
    (bind_pure _).symm, runH_query_bind, runH_pure]
  congr

omit [AddCommGroup G] [Module F G] in
theorem runH_rq (H : PD n G M → F) (m : M) (B : CL n G) (l : Fin n) (L : List (PD n G M)) :
    (runH H (rq (F := F) m B l) L).1 = (if (B l).isSome then H (.inl (l, m, B)) else 0) ∧
      ((B l).isSome → (.inl (l, m, B) : PD n G M) ∈ (runH H (rq (F := F) m B l) L).2) ∧
      ∀ y ∈ L, y ∈ (runH H (rq (F := F) m B l) L).2 := by
  unfold rq
  split_ifs with hl
  · rw [runH_hq]
    refine ⟨rfl, fun _ => ?_, fun y hy => ?_⟩
    · split_ifs with hx
      · exact hx
      · simp
    · split_ifs
      · exact hy
      · exact List.mem_append_left _ hy
  · simp [hl]

omit [AddCommGroup G] [Module F G] in
/-- The binding-factor queries of the participants `xs`, evaluated against `H`: the result is the
list of `H₁(ℓ, m, B)` (`0` outside the signing set), the binding point of every member of `xs` in
the signing set is logged, and no point leaves the log. -/
theorem runH_mapM_rq (H : PD n G M → F) (m : M) (B : CL n G) (xs : List (Fin n)) :
    ∀ L, (runH H (xs.mapM fun l => rq (F := F) m B l) L).1 =
        xs.map (fun l => if (B l).isSome then H (.inl (l, m, B)) else 0) ∧
      (∀ l ∈ xs, (B l).isSome →
        (.inl (l, m, B) : PD n G M) ∈ (runH H (xs.mapM fun l => rq (F := F) m B l) L).2) ∧
      ∀ y ∈ L, y ∈ (runH H (xs.mapM fun l => rq (F := F) m B l) L).2 := by
  induction xs with
  | nil => intro L; simp
  | cons a as ih =>
    intro L
    simp only [List.mapM_cons, runH_bind, runH_pure]
    obtain ⟨r1, r2, r3⟩ := runH_rq H m B a L
    obtain ⟨i1, i2, i3⟩ := ih (runH H (rq (F := F) m B a) L).2
    rw [i1, r1]
    refine ⟨rfl, fun l hl hs => ?_, fun y hy => i3 _ (r3 y hy)⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact i3 _ (r2 hs)
    · exact i2 l hl hs

omit [AddCommGroup G] [Module F G] in
theorem runH_rhoList (H : PD n G M → F) (m : M) (B : CL n G) (L : List (PD n G M)) :
    (runH H (rhoList (F := F) m B) L).1 = rhoOf H m B :=
  (runH_mapM_rq H m B _ L).1

/-- Signing evaluated against `H` (from any log) is the pure `signP` with the commitments
`cpair S ns` and the real responses `respR S ns sh`. -/
theorem runH_signH (H : PD n G M → F) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (i : Fin n) (m : M) (B : CL n G) (st : PSt n F G M) (L : List (PD n G M)) :
    (runH H (signH S e sh Y ns i m B st) L).1 =
      signP e S.g H (cpair S ns) (respR S ns sh) Y i m B st := by
  unfold signH signP
  by_cases hc : i ∈ corrSet e
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases hf : findPair (cpair S ns) st i B with
    | none => rfl
    | some j =>
      simp only
      by_cases hnz : NZ B
      · rw [ite_eq_left hnz, ite_eq_left hnz, runH_bind, runH_rhoList, runH_bind, runH_hq,
          runH_pure]
        rfl
      · rw [ite_eq_right hnz, ite_eq_right hnz]; rfl

theorem runH_gameStep (H : PD n G M → F) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (PSp n π F G M).Domain) (st : PSt n F G M) (L : List (PD n G M)) :
    (runH H ((gameImpl S e sh Y ns t).run st) L).1 =
      ((implP e (K := K) S.g H (cpair S ns) (respR S ns sh) Y t).run st : Id _) := by
  rcases t with x | q
  · change (runH H (((liftM (hq (F := F) x) : StateT (PSt n F G M) (OracleComp (PH n F G M)) F)
      ).run st) L).1 = _
    rw [StateT.run_monadLift, runH_bind]
    simp only [monadLift_self]
    rw [runH_hq, runH_pure]
    rfl
  · cases q with
    | prep i => rfl
    | sign i m B => exact runH_signH S e H sh Y ns i m B st L
    | setOff Δ δ => rfl

/-- A pure game run. -/
def gameP (g : G) (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (cp : Fin n → ℕ → G × G) (resp : Fin n → ℕ → CL n G → F → F → F → F) (cs : Fin n → F)
    (Y : G) (Ys : Fin n → G) : (M × G × F) × PSt n F G M :=
  ((simulateQ (implP e (K := K) g H cp resp Y) (A.main ω cs Y Ys)).run PSt.init : Id _)

/-- The result of a pure game run. -/
def resP (g : G) (H : PD n G M → F) (Y : G) (z : (M × G × F) × PSt n F G M) : PRes n F G M :=
  ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, H (.inr (z.1.2.1, Y + z.2.off.1 • g, z.1.1)),
    Y + z.2.off.1 • g⟩

/-- **The real run against `H` is the pure run.** -/
theorem oaGame_out (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    outH H (oaGame S e A ω sh Y ns) = resP S.g H Y (gameP e (K := K) S.g A ω H (cpair S ns)
      (respR S ns sh) (corrupt e sh) Y (fun i => sh i • S.g)) := by
  unfold outH oaGame resP gameP
  rw [runH_bind, runH_sim_fst H _ _ (runH_gameStep S e H sh Y ns), runH_bind, runH_hq,
    runH_pure]

omit [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M] in
/-- The entry of `rhoOf H m B` for participant `l` is `H₁(l, m, B)` if `l` is in the signing set and
`0` otherwise. -/
theorem rhoOf_getD (H : PD n G M → F) (m : M) (B : CL n G) (l : Fin n) :
    (rhoOf H m B).getD l 0 = if (B l).isSome then H (.inl (l, m, B)) else 0 := by
  unfold rhoOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  simp

/-- The honest records are consistent: each uses a distinct published pair of an honest
participant with matching commitments, and its values are those of the run under the offset in
force, which is fixed once a session exists. -/
def RecInv (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (st : PSt n F G M) : Prop :=
  (∀ i, st.pub i ≤ K) ∧ (∀ p ∈ st.used, p.2 < st.pub p.1) ∧
  (st.recs.map fun r => (r.i, r.j)).Nodup ∧ (st.recs ≠ [] → st.fix = true) ∧
  ∀ r ∈ st.recs, (r.i, r.j) ∈ st.used ∧ r.i ∉ corrSet e ∧ r.B r.i = some (cp r.i r.j) ∧
    r.ρ = H (.inl (r.i, r.m, r.B)) ∧ r.R = groupR r.B (rhoOf H r.m r.B) ∧
    r.c = H (.inr (r.R, Y + st.off.1 • g, r.m)) ∧ r.δ = st.off.2 r.i ∧
    r.z = resp r.i r.j r.B r.ρ r.c r.δ

omit [DecidableEq G] [DecidableEq M] in
theorem recInv_init (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) :
    RecInv e (K := K) g H cp resp Y PSt.init := by
  simp [RecInv, PSt.init]

omit [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem findPair_spec {cp : Fin n → ℕ → G × G} {st : PSt n F G M} {i : Fin n} {B : CL n G}
    {j : ℕ} (hf : findPair cp st i B = some j) :
    j < st.pub i ∧ (i, j) ∉ st.used ∧ B i = some (cp i j) := by
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  exact ⟨List.mem_range.mp hmem, hp.1, hp.2⟩

omit [DecidableEq M] in
theorem recInv_step (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (t : (PSp n π F G M).Domain)
    (st : PSt n F G M) (hI : RecInv e (K := K) g H cp resp Y st) :
    RecInv e (K := K) g H cp resp Y
      ((implP e (K := K) g H cp resp Y t).run st : Id _).2 := by
  classical
  obtain ⟨hK, hu, hnd, hfx, hr⟩ := hI
  rcases t with x | q
  · exact ⟨hK, hu, hnd, hfx, hr⟩
  · cases q with
    | prep i =>
      change RecInv e g H cp resp Y (prepH e (π := π) K cp st i).2
      unfold prepH
      split_ifs with hp
      · refine ⟨fun k => ?_, fun p hpu => ?_, hnd, hfx, hr⟩
        · simp only
          by_cases hk : k = i
          · subst hk; simp [hp.2]
          · rw [Function.update_of_ne hk]; exact hK k
        · have := hu p hpu
          simp only
          by_cases hk : p.1 = i
          · simp only [hk, Function.update_self] at this ⊢; omega
          · simp only [Function.update_of_ne hk]; exact this
      · exact ⟨hK, hu, hnd, hfx, hr⟩
    | setOff Δ δ =>
      change RecInv e g H cp resp Y (setOffH st Δ δ)
      unfold setOffH
      split_ifs with hf
      · exact ⟨hK, hu, hnd, hfx, hr⟩
      · have hnil : st.recs = [] := by
          by_contra hne; exact hf (hfx hne)
        refine ⟨hK, hu, hnd, fun _ => rfl, ?_⟩
        intro r hrm
        simp only [hnil, List.not_mem_nil] at hrm
    | sign i m B =>
      change RecInv e g H cp resp Y (signP e g H cp resp Y i m B st).2
      unfold signP
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact ⟨hK, hu, hnd, hfx, hr⟩
      rw [ite_eq_right hc]
      cases hf : findPair cp st i B with
      | none => exact ⟨hK, hu, hnd, hfx, hr⟩
      | some j =>
        obtain ⟨hjp, hju, hjc⟩ := findPair_spec hf
        simp only
        split_ifs with hnz
        · refine ⟨hK, fun p hp => ?_, ?_, fun _ => rfl, fun r hrm => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact hjp
            · exact hu p hp
          · simp only [List.map_append, List.map_cons, List.map_nil]
            refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            intro hab
            obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
            exact hju (hab ▸ (hr r hr').1)
          · rcases List.mem_append.mp hrm with hrm | hrm
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hr r hrm
              exact ⟨List.mem_cons_of_mem _ a1, a2, a3, a4, a5, a6, a7, a8⟩
            · simp only [List.mem_singleton] at hrm
              subst hrm
              refine ⟨List.mem_cons_self, hc, hjc, ?_, rfl, rfl, rfl, rfl⟩
              rw [rhoOf_getD, hjc]; rfl
        · exact ⟨hK, hu, hnd, hfx, hr⟩

omit [DecidableEq M] in
/-- The records of a pure game run are consistent. -/
theorem gameP_recInv (g : G) (A : PForger n π F G M) (ω : A.Tape) (H : PD n G M → F)
    (cp : Fin n → ℕ → G × G) (resp : Fin n → ℕ → CL n G → F → F → F → F) (cs : Fin n → F)
    (Y : G) (Ys : Fin n → G) :
    RecInv e (K := K) g H cp resp Y (gameP e (K := K) g A ω H cp resp cs Y Ys).2 := by
  classical
  exact sim_inv_id _ _ (fun t st hI => recInv_step e g H cp resp Y t st hI) _ _
      (recInv_init e g H cp resp Y)

omit [Field F] [AddCommGroup G] [Module F G] in
/-- A run against `H` never removes a point from the log. -/
theorem runH_log_mono {α : Type} (H : PD n G M → F) (oa : OracleComp (PH n F G M) α)
    (L : List (PD n G M)) : ∀ y ∈ L, y ∈ (runH H oa L).2 := by
  intro y hy
  obtain ⟨M', hM'⟩ := runH_log_ext H oa L
  rw [hM']; exact List.mem_append_left _ hy

/-- Every record's binding point was queried. -/
def LogInv (st : PSt n F G M) (L : List (PD n G M)) : Prop :=
  ∀ r ∈ st.recs, (.inl (r.i, r.m, r.B) : PD n G M) ∈ L

theorem logInv_step (H : PD n G M → F) (sh : Fin n → F) (Y : G) (ns : Fin n → Fin K → F × F)
    (t : (PSp n π F G M).Domain) (st : PSt n F G M) (L : List (PD n G M))
    (hI : LogInv st L) :
    LogInv (runH H ((gameImpl S e sh Y ns t).run st) L).1.2
      (runH H ((gameImpl S e sh Y ns t).run st) L).2 := by
  rcases t with x | q
  · have hx : (gameImpl S e (π := π) sh Y ns (Sum.inl x)).run st =
        (hq (F := F) x >>= fun v => pure (v, st)) := by
      change ((liftM (hq (F := F) x) : StateT (PSt n F G M) (OracleComp (PH n F G M)) F)).run st = _
      rw [StateT.run_monadLift]
      simp only [monadLift_self]
    rw [hx, runH_bind, runH_hq, runH_pure]
    intro r hr
    have := hI r hr
    simp only at hr ⊢
    split_ifs <;> simp [this]
  · cases q with
    | prep i =>
      change LogInv (runH H (pure (prepH e (π := π) K (cpair S ns) st i)) L).1.2
        (runH H (pure (prepH e (π := π) K (cpair S ns) st i)) L).2
      rw [runH_pure]
      unfold prepH
      split_ifs <;> exact hI
    | setOff Δ δ =>
      change LogInv (runH H (pure ((), setOffH st Δ δ)) L).1.2
        (runH H (pure ((), setOffH st Δ δ)) L).2
      rw [runH_pure]
      unfold setOffH
      split_ifs <;> exact hI
    | sign i m B =>
      change LogInv (runH H (signH S e sh Y ns i m B st) L).1.2
        (runH H (signH S e sh Y ns i m B st) L).2
      unfold signH
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact hI
      rw [ite_eq_right hc]
      cases hf : findPair (cpair S ns) st i B with
      | none => exact hI
      | some j =>
        obtain ⟨-, -, hjc⟩ := findPair_spec hf
        simp only
        split_ifs with hnz
        · rw [runH_bind, runH_bind, runH_pure]
          set L1 := (runH H (rhoList (F := F) m B) L).2
          obtain ⟨-, hpt', hL1⟩ := runH_mapM_rq H m B (List.finRange n) L
          have hpt : (.inl (i, m, B) : PD n G M) ∈ L1 :=
            hpt' i (List.mem_finRange i) (by rw [hjc]; rfl)
          have hL2 := runH_log_mono H (hq (F := F) (.inr (groupR B (runH H (rhoList (F := F) m B)
            L).1, Y + st.off.1 • S.g, m))) L1
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hL2 _ (hL1 _ (hI r hr))
          · simp only [List.mem_singleton] at hr; subst hr; exact hL2 _ hpt
        · exact hI

/-- **The binding points of the honest records were queried** in the real run. -/
theorem oaGame_logged (A : PForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F) (H : PD n G M → F) :
    ∀ r ∈ (outH H (oaGame S e A ω sh Y ns)).st.recs,
      (.inl (r.i, r.m, r.B) : PD n G M) ∈ logH H (oaGame S e A ω sh Y ns) := by
  unfold outH logH oaGame
  rw [runH_bind, runH_bind, runH_hq, runH_pure]
  have := runH_sim_inv H (gameImpl S e sh Y ns) LogInv
    (fun t st L hI => logInv_step S e H sh Y ns t st L hI)
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) PSt.init [] (by simp [LogInv, PSt.init])
  intro r hr
  have h1 := this r hr
  split_ifs <;> simp_all

end pure

end Frost.Plain
