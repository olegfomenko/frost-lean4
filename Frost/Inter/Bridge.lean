import Frost.Inter.Game
import Frost.Plain.Bridge

/-!
  # FROST-Interactive: deterministic semantics of a game run

  Against a fixed random-oracle function `H` a game run is deterministic. `implPI` is the honest
  participants' pure semantics, parametrised by the public tuples, VRF keys and proof nonces of
  the honest tuples (`Hon`) and by the response function, so the same handler describes the real
  game and the OMDL reduction's game. `oaI_out`: the real run against `H` is the pure run.
-/

open OracleComp OracleSpec

namespace Frost.Inter

open Frost.DKG Frost.Plain

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n d π K : ℕ}

/-- The honest participants' tuple data: public tuples, VRF keys `(a, b)`, proof nonces. -/
structure Hon (n : ℕ) (F G : Type) where
  pub : Fin n → ℕ → PT G
  ab : Fin n → ℕ → F × F
  k : Fin n → ℕ → F × F

section pure

variable [DecidableEq F] [DecidableEq G] [DecidableEq M] (S : Setup n F G Ctx) (e : Fin d ↪ Fin n)

/-- Preprocessing round 1 against a fixed function. -/
def prep1P (hn : Hon n F G) (H : IDom n π F G M → F) (i : Fin n) (st : ISt n F G M) :
    Option F × ISt n F G M :=
  if i ∉ corrSet e ∧ st.pend i = none ∧ st.nxt i + π ≤ K then
    (some (H (pThree fun k : Fin π => ktOf S (hn.pub i (st.nxt i + k)) (hn.k i (st.nxt i + k)))),
      { st with
        nxt := Function.update st.nxt i (st.nxt i + π)
        pend := Function.update st.pend i (some ⟨st.nxt i,
          H (pThree fun k : Fin π => ktOf S (hn.pub i (st.nxt i + k)) (hn.k i (st.nxt i + k))),
          none, fun _ => 0⟩) })
  else (none, st)

/-- Preprocessing round 2 against a fixed function. -/
def prep2P (hn : Hon n F G) (H : IDom n π F G M → F) (i : Fin n) (Ks : Fin n → F)
    (st : ISt n F G M) : Option ((Fin π → PT G) × (Fin π → F × F)) × ISt n F G M :=
  match st.pend i with
  | some p =>
    if p.Φ = none then
      (some (fun k : Fin π => hn.pub i (p.start + k),
          fun k : Fin π => ((hn.k i (p.start + k)).1 + (hn.ab i (p.start + k)).1 *
              H (pFour i (H (pPhi (Function.update Ks i p.Kh)))),
            (hn.k i (p.start + k)).2 + (hn.ab i (p.start + k)).2 *
              H (pFour i (H (pPhi (Function.update Ks i p.Kh)))))),
        { st with pend := Function.update st.pend i (some { p with
          Φ := some (H (pPhi (Function.update Ks i p.Kh))), Ks := Function.update Ks i p.Kh }) })
    else (none, st)
  | none => (none, st)

/-- The verification of one batch against a fixed function. -/
def batchOk (H : IDom n π F G M → F) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (l : Fin n) : Bool :=
  decide ((∀ k, NZT ((LJ l).1 k)) ∧
    H (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) (H (pFour l Φ))) = Ks l)

/-- Preprocessing verification against a fixed function. -/
def prep3P (H : IDom n π F G M → F) (i : Fin n) (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F))
    (st : ISt n F G M) : Bool × ISt n F G M :=
  match st.pend i with
  | some p =>
    match p.Φ with
    | some Φ =>
      ((othersI i).all (batchOk S H Φ p.Ks LJ), { st with
        pend := Function.update st.pend i none
        slots := if (othersI i).all (batchOk S H Φ p.Ks LJ) then Function.update st.slots i
          (st.slots i ++ (List.range π).map fun k => p.start + k) else st.slots })
    | none => (false, st)
  | none => (false, st)

/-- Signing round 1 against a fixed function. -/
noncomputable def sign1P (hn : Hon n F G) (H : IDom n π F G M → F) (i : Fin n) (m : M)
    (B : CLI n G) (st : ISt n F G M) : Option F × ISt n F G M :=
  if i ∈ corrSet e then (none, st) else
  match findSlot hn.pub st i B with
  | none => (none, st)
  | some j =>
    if NZL i B then
      (some ((hn.ab i j).1 + (hn.ab i j).2 * H (pRho m B)), { st with
        used := (i, j) :: st.used
        sess :=
            Function.update st.sess i (Function.update (st.sess i) j (some (m, B, H (pRho m B))))
        })
    else (none, st)

/-- Signing round 2 against a fixed function, responses `resp i j B ρ c δ`. -/
noncomputable def sign2P (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (i : Fin n) (j : ℕ)
    (ρs : Fin n → F) (st : ISt n F G M) : Option F × ISt n F G M :=
  match st.sess i j with
  | none => (none, st)
  | some (m, B, hρ) =>
    if VrfOk S i B hρ ρs then
      (some (resp i j B ((hn.ab i j).1 + (hn.ab i j).2 * hρ)
          (H (pTwo (gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ)))
            (Y + st.off.1 • S.g) m)) (st.off.2 i)),
        { closeS st i j with
          recs := st.recs ++ [⟨i, j, m, B, hρ, (hn.ab i j).1 + (hn.ab i j).2 * hρ,
            H (pTwo (gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ)))
              (Y + st.off.1 • S.g) m),
            resp i j B ((hn.ab i j).1 + (hn.ab i j).2 * hρ)
              (H (pTwo (gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ)))
                (Y + st.off.1 • S.g) m)) (st.off.2 i),
            st.off.2 i, gR B (Function.update ρs i ((hn.ab i j).1 + (hn.ab i j).2 * hρ))⟩]
          fix := true })
    else (none, closeS st i j)

/-- The game's handler against a fixed function. -/
noncomputable def implPI (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) :
    QueryImpl (ISp n π F G M) (StateT (ISt n F G M) Id)
  | .inl x => pure (H x)
  | .inr (.prep1 i) => fun st => pure (prep1P S e (K := K) hn H i st)
  | .inr (.prep2 i Ks) => fun st => pure (prep2P hn H i Ks st)
  | .inr (.prep3 i LJ) => fun st => pure (prep3P S H i LJ st)
  | .inr (.sign1 i m B) => fun st => pure (sign1P e hn H i m B st)
  | .inr (.sign2 i j ρs) => fun st => pure (sign2P S hn H resp Y i j ρs st)
  | .inr (.setOff Δ δ) => fun st => pure ((), setOffI st Δ δ)

/-- The real game's tuple data. -/
def honR (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) : Hon n F G :=
  ⟨fun i j => pubOf S (tsec ns i j), fun i j => ((tsec ns i j).2.2.1, (tsec ns i j).2.2.2),
    fun i j => tk ks i j⟩

/-- The real responses (share `sh i + δ`). -/
noncomputable def respRI (ns : Fin n → Fin K → F × F × F × F) (sh : Fin n → F) (i : Fin n)
    (j : ℕ) (B : CLI n G) (ρ c δ : F) : F :=
  (tsec ns i j).1 + (tsec ns i j).2.1 * ρ + lamI S B i * (sh i + δ) * c

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem runH_iq [DecidableEq F] [DecidableEq G] [DecidableEq M] (H : IDom n π F G M → F)
    (x : IDom n π F G M) (L : List (IDom n π F G M)) :
    runH H (iq (F := F) x) L = (H x, if x ∈ L then L else L ++ [x]) := by
  rw [show iq (F := F) x = (liftM (OracleSpec.query (spec := IH n π F G M) x) >>= pure) from
    (bind_pure _).symm, runH_query_bind, runH_pure]

theorem runH_allM (H : IDom n π F G M → F) (Φ : F) (Ks : Fin n → F)
    (LJ : Fin n → (Fin π → PT G) × (Fin π → F × F)) (xs : List (Fin n))
        (L : List (IDom n π F G M)) :
    (runH H (xs.allM fun l => do
        let c ← iq (pFour l Φ)
        let Kl ← iq (pThree fun k => recomp S ((LJ l).1 k) ((LJ l).2 k) c)
        pure (decide ((∀ k, NZT ((LJ l).1 k)) ∧ Kl = Ks l))) L).1 =
      xs.all (batchOk S H Φ Ks LJ) := by
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM_cons, List.all_cons]
    simp only [bind_assoc, pure_bind]
    rw [runH_bind, runH_iq, runH_bind, runH_iq]
    dsimp only
    unfold batchOk
    by_cases h1 : (∀ k, NZT ((LJ x).1 k)) ∧
        H (pThree fun k => recomp S ((LJ x).1 k) ((LJ x).2 k) (H (pFour x Φ))) = Ks x
    · have hd := decide_eq_true h1
      rw [ite_eq_left hd, hd, Bool.true_and]; exact ih _
    · have hd := decide_eq_false h1
      rw [ite_eq_right (by rw [hd]; simp), hd, Bool.false_and, runH_pure]

/-- One request of the real game against a fixed function `H`: the answer and new state of `gameI`
evaluated by `runH H` (from any log `L`) are those of the pure handler `implPI` with the real
tuple data `honR` and the real responses `respRI`. It is the step hypothesis of `runH_sim_fst` in
`oaI_out`. -/
theorem runH_gameStepI (H : IDom n π F G M → F) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (t : (ISp n π F G M).Domain) (st : ISt n F G M) (L : List (IDom n π F G M)) :
    (runH H ((gameI S e sh Y ns ks t).run st) L).1 =
      ((implPI S e (K := K) (honR S ns ks) H (respRI S ns sh) Y t).run st : Id _) := by
  rcases t with x | q
  · change (runH H (((liftM (iq (F := F) x) : StateT (ISt n F G M) (OracleComp (IH n π F G M)) F)
      ).run st) L).1 = _
    rw [StateT.run_monadLift, runH_bind]
    simp only [monadLift_self]
    rw [runH_iq, runH_pure]
    rfl
  · cases q with
    | prep1 i =>
      change (runH H (prep1I S e (π := π) ns ks i st) L).1 =
          prep1P S e (K := K) (honR S ns ks) H i st
      unfold prep1I prep1P
      split_ifs
      · rw [runH_bind, runH_iq, runH_pure]; rfl
      · rfl
    | prep2 i Ks =>
      change (runH H (prep2I S (π := π) ns ks i Ks st) L).1 = prep2P (honR S ns ks) H i Ks st
      unfold prep2I prep2P
      rcases hp : st.pend i with _ | p
      · simp only [runH_pure]
      · simp only
        split_ifs
        · rw [runH_bind, runH_iq, runH_bind, runH_iq, runH_pure]; rfl
        · rw [runH_pure]
    | prep3 i LJ =>
      change (runH H (prep3I S i LJ st) L).1 = prep3P S H i LJ st
      unfold prep3I prep3P
      rcases hp : st.pend i with _ | p
      · simp only [runH_pure]
      · simp only
        rcases hΦ : p.Φ with _ | Φ
        · simp only [runH_pure]
        · simp only
          rw [runH_bind, runH_allM, runH_pure]
    | sign1 i m B =>
      change (runH H (sign1I S e (π := π) ns i m B st) L).1 = sign1P e (honR S ns ks) H i m B st
      unfold sign1I sign1P
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, ite_eq_left hc]; rfl
      rw [ite_eq_right hc, ite_eq_right hc]
      rw [show findSlot (fun i j => pubOf S (tsec ns i j)) st i B =
        findSlot (honR S ns ks).pub st i B from rfl]
      cases findSlot (honR S ns ks).pub st i B with
      | none => rfl
      | some j =>
        simp only
        by_cases hnz : NZL i B
        · rw [ite_eq_left hnz, ite_eq_left hnz, runH_bind, runH_iq, runH_pure]; rfl
        · rw [ite_eq_right hnz, ite_eq_right hnz]; rfl
    | sign2 i j ρs =>
      change (runH H (sign2I S (π := π) sh Y ns i j ρs st) L).1 =
        sign2P S (honR S ns ks) H (respRI S ns sh) Y i j ρs st
      unfold sign2I sign2P
      rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩
      · simp only [runH_pure]
      · simp only
        split_ifs
        · rw [runH_bind, runH_iq, runH_pure]; rfl
        · rw [runH_pure]
    | setOff Δ δ => rfl

/-- A pure game run. -/
noncomputable def gamePI (A : IForger n π F G M) (ω : A.Tape) (hn : Hon n F G)
    (H : IDom n π F G M → F) (resp : Fin n → ℕ → CLI n G → F → F → F → F) (cs : Fin n → F)
    (Y : G) (Ys : Fin n → G) : (M × G × F) × ISt n F G M :=
  ((simulateQ (implPI S e (K := K) hn H resp Y) (A.main ω cs Y Ys)).run ISt.init : Id _)

/-- The result of a pure game run. -/
def resPI (H : IDom n π F G M → F) (Y : G) (z : (M × G × F) × ISt n F G M) : IRes n F G M :=
  ⟨z.1.1, z.1.2.1, z.1.2.2, z.2, H (pTwo z.1.2.1 (Y + z.2.off.1 • S.g) z.1.1),
    Y + z.2.off.1 • S.g⟩

/-- **The real run against `H` is the pure run.** -/
theorem oaI_out (A : IForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (H : IDom n π F G M → F) :
    outH H (oaI S e A ω sh Y ns ks) = resPI S H Y (gamePI S e (K := K) A ω (honR S ns ks) H
      (respRI S ns sh) (corrupt e sh) Y (fun i => sh i • S.g)) := by
  unfold outH oaI resPI gamePI
  rw [runH_bind, runH_sim_fst H _ _ (runH_gameStepI S e H sh Y ns ks), runH_bind, runH_iq,
    runH_pure]

/-! ## Record invariants -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem closeS_sess (st : ISt n F G M) (i : Fin n) (j : ℕ) (i' : Fin n) (j' : ℕ) :
    (closeS st i j).sess i' j' = if i' = i ∧ j' = j then none else st.sess i' j' := by
  unfold closeS
  simp only
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    by_cases hj : j' = j
    · subst hj; simp
    · rw [Function.update_of_ne hj]; simp [hj]
  · rw [Function.update_of_ne hi]; simp [hi]

omit [DecidableEq F] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem findSlot_spec {cp : Fin n → ℕ → PT G} {st : ISt n F G M} {i : Fin n} {B : CLI n G}
    {j : ℕ} (hf : findSlot cp st i B = some j) :
    j ∈ st.slots i ∧ (i, j) ∉ st.used ∧ B i = some (cp i j) := by
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  exact ⟨hmem, hp.1, hp.2⟩

/-- **The honest participants' state is consistent**: tuples below `K`; one record per tuple;
open sessions on used tuples of honest participants, listing their tuple, with non-zero tuples
and the binding hash of their message and list; and each record's values are those of the run
under the offset in force, which is fixed once a record exists. -/
def RecInvI (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (st : ISt n F G M) : Prop :=
  (∀ i p, st.pend i = some p → p.start + π ≤ K) ∧
  (∀ i, ∀ j ∈ st.slots i, j < K) ∧
  (∀ p ∈ st.used, p.2 < K) ∧
  (st.recs.map fun r => (r.i, r.j)).Nodup ∧ (st.recs ≠ [] → st.fix = true) ∧
  (∀ i j v, st.sess i j = some v → (i, j) ∈ st.used ∧ i ∉ corrSet e ∧
    v.2.1 i = some (hn.pub i j) ∧ NZL i v.2.1 ∧ v.2.2 = H (pRho v.1 v.2.1)) ∧
  (∀ r ∈ st.recs, st.sess r.i r.j = none) ∧
  ∀ r ∈ st.recs, (r.i, r.j) ∈ st.used ∧ r.i ∉ corrSet e ∧ r.B r.i = some (hn.pub r.i r.j) ∧
    NZL r.i r.B ∧ r.hρ = H (pRho r.m r.B) ∧ r.ρ = (hn.ab r.i r.j).1 + (hn.ab r.i r.j).2 * r.hρ ∧
    (∃ ρs, VrfOk S r.i r.B r.hρ ρs ∧ r.R = gR r.B (Function.update ρs r.i r.ρ)) ∧
    r.c = H (pTwo r.R (Y + st.off.1 • S.g) r.m) ∧ r.δ = st.off.2 r.i ∧
    r.z = resp r.i r.j r.B r.ρ r.c r.δ

omit [DecidableEq F] [DecidableEq M] in
theorem recInvI_init (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) :
    RecInvI S e (K := K) hn H resp Y ISt.init := by
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_, ?_, fun h => ?_, fun _ _ _ h => ?_,
    fun _ h => ?_, fun _ h => ?_⟩ <;> simp_all [ISt.init]

omit [DecidableEq M] in
theorem recInvI_step (hn : Hon n F G) (H : IDom n π F G M → F)
    (resp : Fin n → ℕ → CLI n G → F → F → F → F) (Y : G) (t : (ISp n π F G M).Domain)
    (st : ISt n F G M) (hI : RecInvI S e (K := K) hn H resp Y st) :
    RecInvI S e (K := K) hn H resp Y ((implPI S e (K := K) hn H resp Y t).run st : Id _).2 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  rcases t with x | q
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases q with
    | prep1 i =>
      change RecInvI S e (K := K) hn H resp Y (prep1P S e (K := K) hn H i st).2
      unfold prep1P
      split_ifs with hc
      · refine ⟨fun k p hp => ?_, h2, h3, h4, h5, h6, h7, h8⟩
        simp only at hp
        by_cases hk : k = i
        · subst hk; rw [Function.update_self] at hp; cases hp; exact hc.2.2
        · rw [Function.update_of_ne hk] at hp; exact h1 k p hp
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    | prep2 i Ks =>
      change RecInvI S e (K := K) hn H resp Y (prep2P hn H i Ks st).2
      unfold prep2P
      rcases hp : st.pend i with _ | p
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · simp only
        split_ifs
        · refine ⟨fun k p' hp' => ?_, h2, h3, h4, h5, h6, h7, h8⟩
          simp only at hp'
          by_cases hk : k = i
          · subst hk; rw [Function.update_self] at hp'; cases hp'; exact h1 k p hp
          · rw [Function.update_of_ne hk] at hp'; exact h1 k p' hp'
        · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    | prep3 i LJ =>
      change RecInvI S e (K := K) hn H resp Y (prep3P S H i LJ st).2
      unfold prep3P
      rcases hp : st.pend i with _ | p
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · simp only
        rcases hΦ : p.Φ with _ | Φ
        · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        · simp only
          refine ⟨fun k p' hp' => ?_, fun k j hj => ?_, h3, h4, h5, h6, h7, h8⟩
          · simp only at hp'
            by_cases hk : k = i
            · subst hk; rw [Function.update_self] at hp'; cases hp'
            · rw [Function.update_of_ne hk] at hp'; exact h1 k p' hp'
          · simp only at hj
            split_ifs at hj
            · by_cases hk : k = i
              · subst hk
                rw [Function.update_self] at hj
                rcases List.mem_append.mp hj with hj | hj
                · exact h2 k j hj
                · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
                  have := h1 k p hp
                  rw [List.mem_range] at ha
                  omega
              · rw [Function.update_of_ne hk] at hj; exact h2 k j hj
            · exact h2 k j hj
    | sign1 i m B =>
      change RecInvI S e (K := K) hn H resp Y (sign1P e hn H i m B st).2
      unfold sign1P
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [ite_eq_right hc]
      rcases hf : findSlot hn.pub st i B with _ | j
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · obtain ⟨hjs, hju, hjB⟩ := findSlot_spec hf
        simp only
        split_ifs with hnz
        · refine ⟨h1, h2, fun p hp => ?_, h4, h5, fun i' j' v hv => ?_, fun r hr => ?_,
            fun r hr => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact h2 _ _ hjs
            · exact h3 p hp
          · simp only at hv
            by_cases hi : i' = i
            · subst hi
              rw [Function.update_self] at hv
              by_cases hj : j' = j
              · subst hj
                rw [Function.update_self] at hv
                cases hv
                exact ⟨List.mem_cons_self, hc, hjB, hnz, rfl⟩
              · rw [Function.update_of_ne hj] at hv
                obtain ⟨a1, a2⟩ := h6 i' j' v hv
                exact ⟨List.mem_cons_of_mem _ a1, a2⟩
            · rw [Function.update_of_ne hi] at hv
              obtain ⟨a1, a2⟩ := h6 i' j' v hv
              exact ⟨List.mem_cons_of_mem _ a1, a2⟩
          · simp only
            have hne : (r.i, r.j) ≠ (i, j) := fun h => hju (h ▸ (h8 r hr).1)
            by_cases hi : r.i = i
            · have hj : r.j ≠ j := fun hj => hne (Prod.ext hi hj)
              rw [hi, Function.update_self, Function.update_of_ne hj, ← hi]
              exact h7 r hr
            · rw [Function.update_of_ne hi]; exact h7 r hr
          · obtain ⟨a1, a2⟩ := h8 r hr
            exact ⟨List.mem_cons_of_mem _ a1, a2⟩
        · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    | sign2 i j ρs =>
      change RecInvI S e (K := K) hn H resp Y (sign2P S hn H resp Y i j ρs st).2
      unfold sign2P
      rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · obtain ⟨u1, u2, u3, u4, u5⟩ := h6 i j _ hs
        simp only at u3 u4 u5
        have hsess : ∀ i' j' v, (closeS st i j).sess i' j' = some v →
            (i', j') ∈ st.used ∧ i' ∉ corrSet e ∧ v.2.1 i' = some (hn.pub i' j') ∧ NZL i' v.2.1 ∧
              v.2.2 = H (pRho v.1 v.2.1) := by
          intro i' j' v hv
          rw [closeS_sess] at hv
          split_ifs at hv
          exact h6 i' j' v hv
        have hnone : ∀ r ∈ st.recs, (closeS st i j).sess r.i r.j = none := by
          intro r hr
          rw [closeS_sess]; split_ifs
          · rfl
          · exact h7 r hr
        simp only
        split_ifs with hv
        · refine ⟨h1, h2, h3, ?_, fun _ => rfl, hsess, fun r hr => ?_, fun r hr => ?_⟩
          · simp only [List.map_append, List.map_cons, List.map_nil]
            refine List.nodup_append.mpr ⟨h4, List.nodup_singleton _, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            intro hab
            obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
            simp only [Prod.mk.injEq] at hab
            have := h7 r hr'
            rw [hab.1, hab.2, hs] at this
            cases this
          · rcases List.mem_append.mp hr with hr | hr
            · exact hnone r hr
            · simp only [List.mem_singleton] at hr
              subst hr
              rw [closeS_sess]; simp
          · rcases List.mem_append.mp hr with hr | hr
            · exact h8 r hr
            · simp only [List.mem_singleton] at hr
              subst hr
              exact ⟨u1, u2, u3, u4, u5, rfl, ⟨ρs, hv, rfl⟩, rfl, rfl, rfl⟩
        · exact ⟨h1, h2, h3, h4, h5, hsess, hnone, h8⟩
    | setOff Δ δ =>
      change RecInvI S e (K := K) hn H resp Y (setOffI st Δ δ)
      unfold setOffI
      split_ifs with hf
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · have hnil : st.recs = [] := by
          by_contra hne; exact hf (h5 hne)
        refine ⟨h1, h2, h3, h4, fun _ => rfl, h6, h7, fun r hr => ?_⟩
        simp only [hnil, List.not_mem_nil] at hr

omit [DecidableEq M] in
/-- The records of a pure game run are consistent. -/
theorem gamePI_recInv (A : IForger n π F G M) (ω : A.Tape) (hn : Hon n F G)
    (H : IDom n π F G M → F) (resp : Fin n → ℕ → CLI n G → F → F → F → F) (cs : Fin n → F)
    (Y : G) (Ys : Fin n → G) :
    RecInvI S e (K := K) hn H resp Y (gamePI S e (K := K) A ω hn H resp cs Y Ys).2 := by
  classical
  exact sim_inv_id _ _ (fun t st hI => recInvI_step S e hn H resp Y t st hI) _ _
      (recInvI_init S e hn H resp Y)

/-! ## Logged points -/

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
theorem mem_ite_log {D : Type} [DecidableEq D] (x : D) (L : List D) :
    ∀ y ∈ L, y ∈ (if x ∈ L then L else L ++ [x]) := by
  intro y hy; split_ifs <;> simp [hy]

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem runH_log_monoI [DecidableEq F] [DecidableEq G] [DecidableEq M] {α : Type}
    (H : IDom n π F G M → F) (oa : OracleComp (IH n π F G M) α) (L : List (IDom n π F G M)) :
    ∀ y ∈ L, y ∈ (runH H oa L).2 := by
  intro y hy
  obtain ⟨M', hM'⟩ := runH_log_ext H oa L
  rw [hM']; exact List.mem_append_left _ hy

/-- Every open session's and every record's binding point was queried. -/
def LogInvI (st : ISt n F G M) (L : List (IDom n π F G M)) : Prop :=
  (∀ i j v, st.sess i j = some v → (pRho v.1 v.2.1 : IDom n π F G M) ∈ L) ∧
  ∀ r ∈ st.recs, (pRho r.m r.B : IDom n π F G M) ∈ L

omit [DecidableEq F] [DecidableEq G] [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
theorem logInvI_of {st st' : ISt n F G M} {L L' : List (IDom n π F G M)} (hs : st'.sess = st.sess)
    (hr : st'.recs = st.recs) (hI : LogInvI st L) (hL : ∀ y ∈ L, y ∈ L') : LogInvI st' L' :=
  ⟨fun i j v hv => hL _ (hI.1 i j v (hs ▸ hv)), fun r hrm => hL _ (hI.2 r (hr ▸ hrm))⟩

theorem logInvI_step (H : IDom n π F G M → F) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F)
    (t : (ISp n π F G M).Domain) (st : ISt n F G M) (L : List (IDom n π F G M))
    (hI : LogInvI st L) :
    LogInvI (runH H ((gameI S e sh Y ns ks t).run st) L).1.2
      (runH H ((gameI S e sh Y ns ks t).run st) L).2 := by
  have hmono := runH_log_monoI H ((gameI S e sh Y ns ks t).run st) L
  rcases t with x | q
  · refine logInvI_of ?_ ?_ hI hmono <;> rw [runH_gameStepI] <;> rfl
  · cases q with
    | prep1 i =>
      refine logInvI_of ?_ ?_ hI hmono <;> rw [runH_gameStepI]
      · change (prep1P S e (K := K) (honR S ns ks) H i st).2.sess = st.sess
        unfold prep1P; split_ifs <;> rfl
      · change (prep1P S e (K := K) (honR S ns ks) H i st).2.recs = st.recs
        unfold prep1P; split_ifs <;> rfl
    | prep2 i Ks =>
      refine logInvI_of ?_ ?_ hI hmono <;> rw [runH_gameStepI]
      · change (prep2P (honR S ns ks) H i Ks st).2.sess = st.sess
        unfold prep2P; split <;> (try split_ifs) <;> rfl
      · change (prep2P (honR S ns ks) H i Ks st).2.recs = st.recs
        unfold prep2P; split <;> (try split_ifs) <;> rfl
    | prep3 i LJ =>
      refine logInvI_of ?_ ?_ hI hmono <;> rw [runH_gameStepI]
      · change (prep3P S H i LJ st).2.sess = st.sess
        unfold prep3P; split <;> (try split) <;> rfl
      · change (prep3P S H i LJ st).2.recs = st.recs
        unfold prep3P; split <;> (try split) <;> rfl
    | setOff Δ δ =>
      refine logInvI_of ?_ ?_ hI hmono <;> rw [runH_gameStepI]
      · change (setOffI st Δ δ).sess = st.sess
        unfold setOffI; split_ifs <;> rfl
      · change (setOffI st Δ δ).recs = st.recs
        unfold setOffI; split_ifs <;> rfl
    | sign1 i m B =>
      change LogInvI (runH H (sign1I S e (π := π) ns i m B st) L).1.2
        (runH H (sign1I S e (π := π) ns i m B st) L).2
      unfold sign1I
      by_cases hc : i ∈ corrSet e
      · rw [ite_eq_left hc, runH_pure]; exact hI
      rw [ite_eq_right hc]
      rcases hf : findSlot (fun i j => pubOf S (tsec ns i j)) st i B with _ | j
      · simp only [runH_pure]; exact hI
      · simp only
        split_ifs with hnz
        · rw [runH_bind, runH_iq, runH_pure]
          simp only
          have hsub := mem_ite_log (pRho (π := π) (F := F) m B) L
          have hin : (pRho m B : IDom n π F G M) ∈
              (if pRho m B ∈ L then L else L ++ [pRho m B]) := by
            split_ifs with h <;> simp [h]
          refine ⟨fun i' j' v hv => ?_, fun r hr => hsub _ (hI.2 r hr)⟩
          simp only at hv
          by_cases hi : i' = i
          · subst hi
            rw [Function.update_self] at hv
            by_cases hj : j' = j
            · subst hj; rw [Function.update_self] at hv; cases hv; exact hin
            · rw [Function.update_of_ne hj] at hv; exact hsub _ (hI.1 _ _ _ hv)
          · rw [Function.update_of_ne hi] at hv; exact hsub _ (hI.1 _ _ _ hv)
        · rw [runH_pure]; exact hI
    | sign2 i j ρs =>
      change LogInvI (runH H (sign2I S (π := π) sh Y ns i j ρs st) L).1.2
        (runH H (sign2I S (π := π) sh Y ns i j ρs st) L).2
      unfold sign2I
      rcases hs : st.sess i j with _ | ⟨m, B, hρ⟩
      · simp only [runH_pure]; exact hI
      · simp only
        have hcl : ∀ L' : List (IDom n π F G M), (∀ y ∈ L, y ∈ L') → ∀ i' j' v,
            (closeS st i j).sess i' j' = some v → (pRho v.1 v.2.1 : IDom n π F G M) ∈ L' := by
          intro L' hL' i' j' v hv
          rw [closeS_sess] at hv
          split_ifs at hv
          exact hL' _ (hI.1 _ _ _ hv)
        split_ifs with hv
        · rw [runH_bind, runH_iq, runH_pure]
          simp only
          have hsub := mem_ite_log (pTwo (π := π) (F := F) (gR B (Function.update ρs i
            ((tsec ns i j).2.2.1 + (tsec ns i j).2.2.2 * hρ))) (Y + st.off.1 • S.g) m) L
          refine ⟨hcl _ hsub, fun r hr => ?_⟩
          rcases List.mem_append.mp hr with hr | hr
          · exact hsub _ (hI.2 r hr)
          · simp only [List.mem_singleton] at hr
            subst hr
            exact hsub _ (hI.1 i j _ hs)
        · rw [runH_pure]; exact ⟨hcl L fun _ h => h, hI.2⟩

/-- **The binding points of the honest records were queried** in the real run. -/
theorem oaI_logged (A : IForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (H : IDom n π F G M → F) :
    ∀ r ∈ (outH H (oaI S e A ω sh Y ns ks)).st.recs,
      (pRho r.m r.B : IDom n π F G M) ∈ logH H (oaI S e A ω sh Y ns ks) := by
  unfold outH logH oaI
  rw [runH_bind, runH_bind, runH_iq, runH_pure]
  have := runH_sim_inv H (gameI S e sh Y ns ks) LogInvI
    (fun t st L hI => logInvI_step S e H sh Y ns ks t st L hI)
    (A.main ω (corrupt e sh) Y (fun i => sh i • S.g)) ISt.init [] ⟨fun _ _ _ h => by
      simp [ISt.init] at h, fun _ h => by simp [ISt.init] at h⟩
  intro r hr
  exact mem_ite_log _ _ _ (this.2 r hr)

/-- The forgery's hash point is queried by the game. -/
theorem oaI_tgt_logged (A : IForger n π F G M) (ω : A.Tape) (sh : Fin n → F) (Y : G)
    (ns : Fin n → Fin K → F × F × F × F) (ks : Fin n → Fin K → F × F) (H : IDom n π F G M → F) :
    tgtI (outH H (oaI S e A ω sh Y ns ks)) ∈ logH H (oaI S e A ω sh Y ns ks) := by
  unfold outH logH oaI
  rw [runH_bind, runH_bind, runH_iq, runH_pure]
  simp only [tgtI]
  split_ifs with hx
  · exact hx
  · simp

end pure

end Frost.Inter
