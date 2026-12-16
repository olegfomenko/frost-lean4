import Frost.Plain.Hierarchy

/-!
  # Plain FROST, TS-SUF-3: definitions and the case split

  The trusted-dealer game of `Frost.Plain.Game` with corrupted participants `e : Fin c ↪ Fin n`
  and threshold `T + 1` (`c ≤ T`; the dealer's polynomial has `T + 1` coefficients).

  **The notion.** BCKMTZ22's TS-SUF-3 (as restated in arXiv 2610.02805, see `Hierarchy.lean`)
  calls a request `lr` trivial (`tf₃`) when at least `t − |CS|` honest participants answered it
  and every honest member whose token in `lr` is one it published answered it. Here a token
  counts only while it is *unused*: `Fresh e cp st lr i` says that the honest member `i` lists in
  `lr` one of its published pairs that it has not used to answer any request. The resulting
  triviality predicate `trivLRu` (`tf₃` with unused tokens) sits between `tf₂` and `tf₃`, so the
  notion TS-SUF-3u (`WinSUF3u`) is implied by TS-SUF-3 and implies TS-SUF-2 (`trivLRu_of_tf3`,
  `tf2_of_trivLRu`).

  **The case split** (`win3u_split`, on game outputs, with `c = T`, i.e. `t − |CS| = 1`): a
  TS-SUF-3u forgery `(m*, R*, z*)` either wins the strong game of `plainFrost_omdl` (no honest
  participant answered `m*` with commitment `R*`, `Frost.Plain.Win`), or there is a first honest
  record on `m*` with commitment `R*`, whose list `B*` has an honest member `j*` with an unused
  published token that did not answer `(m*, B*)` (`pickB`). The second case is handled by the
  reduction of `RedB.lean`, which forks at `H₁(j*, m*, B*)`.

  Checked claims: `trivLRu_of_tf3`, `tf2_of_trivLRu`, `pickB_spec`, `win3u_split`.
-/

open OracleComp OracleSpec

namespace Frost.Plain

open Frost.DKG

variable {F G M Ctx : Type} [Field F] [AddCommGroup G] [Module F G] {n c π K T : ℕ}

section defs

variable [DecidableEq G] [DecidableEq M] (e : Fin c ↪ Fin n)

/-- The first unused published pair of `i` whose commitments are `B i`. -/
def freshIdx (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (B : CL n G) (i : Fin n) : Option ℕ :=
  (List.range (st.pub i)).find? fun jj => decide (B i = some (cp i jj) ∧ (i, jj) ∉ st.used)

/-- The honest member `i` of `lr` lists in `lr` an unused pair it published. -/
def Fresh (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M) (i : Fin n) : Prop :=
  i ∉ corrSet e ∧ ∃ jj < st.pub i, lr.2 i = some (cp i jj) ∧ (i, jj) ∉ st.used

/-- **`tf₃` with unused tokens**: at least `T + 1 − c` honest participants answered `lr`, and
every honest member listing an unused token of its own answered it. -/
def trivLRu (T : ℕ) (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M) : Prop :=
  T + 1 - c ≤ (S2 st lr).card ∧ ∀ i, Fresh e cp st lr i → i ∈ S2 st lr

/-- **TS-SUF-3u** win: valid, and no request on the forgery's message is trivial (`trivLRu`) and
strongly verifies. -/
def WinSUF3u (S : Setup n F G Ctx) (T : ℕ) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (v : F) :
    Prop :=
  r.z • S.g = r.R + v • r.Y ∧
    ¬ ∃ lr : LR n G M, lr.1 = r.m ∧ trivLRu e T cp r.st lr ∧ RofLR r.st lr = some r.R

omit [Field F] [AddCommGroup G] [Module F G] in
/-- `tf₃` (with `|CS| = c`, `t = T + 1`) implies `tf₃` with unused tokens. -/
theorem trivLRu_of_tf3 (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M)
    (h2 : T + 1 - c ≤ (S2 st lr).card) (h3 : S2 st lr = S3 e cp st lr) :
    trivLRu e T cp st lr := by
  refine ⟨h2, fun i hf => ?_⟩
  obtain ⟨hi, jj, hjj, hB, -⟩ := hf
  rw [h3]
  simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hi, jj, hjj, hB⟩

omit [Field F] [AddCommGroup G] [Module F G] in
/-- `tf₃` with unused tokens implies `tf₂`. -/
theorem tf2_of_trivLRu (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (lr : LR n G M)
    (h : trivLRu e T cp st lr) : T + 1 - c ≤ (S2 st lr).card :=
  h.1

omit [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- What `freshIdx` returns: the index `jj` of a published pair of `i` whose commitments are
`B i` and which is unused. -/
theorem freshIdx_spec {cp : Fin n → ℕ → G × G} {st : PSt n F G M} {B : CL n G} {i : Fin n}
    {jj : ℕ} (h : freshIdx cp st B i = some jj) :
    jj < st.pub i ∧ B i = some (cp i jj) ∧ (i, jj) ∉ st.used := by
  unfold freshIdx at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨List.mem_range.1 hm, hp⟩

omit [DecidableEq M] [Field F] [AddCommGroup G] [Module F G] in
/-- Conversely, `freshIdx` finds an index as soon as some published, unused pair of `i` has the
commitments `B i`. -/
theorem freshIdx_isSome {cp : Fin n → ℕ → G × G} {st : PSt n F G M} {B : CL n G} {i : Fin n}
    {jj : ℕ} (hjj : jj < st.pub i) (hB : B i = some (cp i jj)) (hu : (i, jj) ∉ st.used) :
    (freshIdx cp st B i).isSome := by
  unfold freshIdx
  rw [List.find?_isSome]
  exact ⟨jj, List.mem_range.2 hjj, by simp [hB, hu]⟩

/-- The member chosen for the fork: honest, with an unused published token in `B`, and not
having answered `(m, B)`. -/
def candB (cp : Fin n → ℕ → G × G) (st : PSt n F G M) (m : M) (B : CL n G) (i : Fin n) : Bool :=
  decide (i ∉ corrSet e) && (freshIdx cp st B i).isSome &&
    !(st.recs.any fun r => decide (r.i = i ∧ r.m = m ∧ r.B = B))

/-- **The fork target of the second case**: the list `B*` of the first honest record on the
forgery's message with its commitment, and the first member `j*` of `B*` with an unused published
token that did not answer `(m*, B*)`. -/
def pickB (cp : Fin n → ℕ → G × G) (r : PRes n F G M) : Option (Fin n × CL n G) :=
  match r.st.recs.find? (fun q => decide (q.m = r.m ∧ q.R = r.R)) with
  | none => none
  | some a =>
    match (List.finRange n).find? (candB e cp r.st r.m a.B) with
    | none => none
    | some j => some (j, a.B)

omit [Field F] [AddCommGroup G] [Module F G] in
/-- What `pickB` guarantees. -/
theorem pickB_spec {cp : Fin n → ℕ → G × G} {r : PRes n F G M} {j : Fin n} {B : CL n G}
    (h : pickB e cp r = some (j, B)) :
    (∃ a ∈ r.st.recs, a.m = r.m ∧ a.R = r.R ∧ a.B = B) ∧ j ∉ corrSet e ∧
      (∃ jj, freshIdx cp r.st B j = some jj) ∧
      ∀ q ∈ r.st.recs, ¬ (q.i = j ∧ q.m = r.m ∧ q.B = B) := by
  unfold pickB at h
  split at h
  · exact absurd h (by simp)
  · rename_i a ha
    split at h
    · exact absurd h (by simp)
    · rename_i j' hj'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hp := List.find?_some ha
      simp only [decide_eq_true_eq] at hp
      have hc := List.find?_some hj'
      simp only [candB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false, Option.isSome_iff_exists] at hc
      obtain ⟨⟨hcorr, jj, hjj⟩, hno⟩ := hc
      exact ⟨⟨a, List.mem_of_find?_eq_some ha, hp.1, hp.2, rfl⟩, hcorr, ⟨jj, hjj⟩,
        fun q hq => by simpa using hno q hq⟩

/-- The fork target: `H₁(j*, m*, B*)` (the forgery's `H₂` point if there is none). -/
def tgtB (cp : Fin n → ℕ → G × G) (r : PRes n F G M) : PD n G M :=
  match pickB e cp r with
  | some p => .inl (p.1, r.m, p.2)
  | none => .inr (r.R, r.Y, r.m)

/-- **The second case is accepted**: the forgery is valid and `pickB` finds a target. Validity
uses the game's challenge `r.c`; the argument `_v` (the answer at the fork target, here an `H₁`
point) is ignored and is there only to give `WinB` the shape the local fork expects. -/
def WinB (S : Setup n F G Ctx) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (_v : F) : Prop :=
  r.z • S.g = r.R + r.c • r.Y ∧ (pickB e cp r).isSome

instance (S : Setup n F G Ctx) (cp : Fin n → ℕ → G × G) (r : PRes n F G M) (v : F) :
    Decidable (WinB e S cp r v) :=
  inferInstanceAs (Decidable (_ ∧ _))

end defs

section split

variable [DecidableEq G] [DecidableEq M] [DecidableEq F] (S : Setup n F G Ctx) (e : Fin c ↪ Fin n)

omit [DecidableEq F] in
/-- **The case split** (with `c = T`): on a state satisfying the record invariant, a TS-SUF-3u
win with the game's challenge either wins the strong game or is accepted in the second case. -/
theorem win3u_split (g : G) (H : PD n G M → F) (cp : Fin n → ℕ → G × G)
    (resp : Fin n → ℕ → CL n G → F → F → F → F) (Y : G) (hcT : c = T) (r : PRes n F G M)
    (hI : RecInv e (K := K) g H cp resp Y r.st) (hw : WinSUF3u e S T cp r r.c) :
    Win S r r.c ∨ WinB e S cp r r.c := by
  by_cases hrec : ∃ q ∈ r.st.recs, q.m = r.m ∧ q.R = r.R
  · right
    refine ⟨hw.1, ?_⟩
    obtain ⟨-, -, -, -, hr⟩ := hI
    -- the first such record
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
      (p := fun q : Rec n F G M => decide (q.m = r.m ∧ q.R = r.R)) |>.2
      (by obtain ⟨q, hq, h1, h2⟩ := hrec; exact ⟨q, hq, by simp [h1, h2]⟩))
    have haM := List.mem_of_find?_eq_some ha
    have hap : a.m = r.m ∧ a.R = r.R := by simpa using List.find?_some ha
    -- the request `(m, a.B)` strongly verifies, so it is not trivial
    have hRof : RofLR r.st (r.m, a.B) = some r.R := by
      unfold RofLR
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
        (p := fun q : Rec n F G M => decide (q.m = (r.m, a.B).1 ∧ q.B = (r.m, a.B).2)) |>.2
        ⟨a, haM, by simp [hap.1]⟩)
      rw [hq]
      have h1 := List.mem_of_find?_eq_some hq
      have h2 : q.m = r.m ∧ q.B = a.B := by simpa using List.find?_some hq
      change some q.R = some r.R
      rw [(hr q h1).2.2.2.2.1, h2.1, h2.2, ← hap.2, (hr a haM).2.2.2.2.1, hap.1]
    have hS2 : 1 ≤ (S2 r.st (r.m, a.B)).card := by
      apply Finset.card_pos.2
      refine ⟨a.i, ?_⟩
      simp only [S2, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨haM, by simp [hap.1]⟩, rfl⟩
    have hnt : ¬ trivLRu e T cp r.st (r.m, a.B) := fun ht => hw.2 ⟨_, rfl, ht, hRof⟩
    have hex : ∃ i, Fresh e cp r.st (r.m, a.B) i ∧ i ∉ S2 r.st (r.m, a.B) := by
      by_contra hno
      push Not at hno
      exact hnt ⟨by rw [← hcT]; simpa using hS2, hno⟩
    obtain ⟨i, ⟨hic, jj, hjj, hB, hu⟩, hiS2⟩ := hex
    have hcand : candB e cp r.st r.m a.B i = true := by
      simp only [candB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false]
      refine ⟨⟨hic, freshIdx_isSome hjj hB hu⟩, fun q hq hq' => hiS2 ?_⟩
      simp only [S2, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨q, ⟨hq, by simp [hq'.2.1, hq'.2.2]⟩, hq'.1⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
      (p := candB e cp r.st r.m a.B) |>.2 ⟨i, List.mem_finRange i, hcand⟩)
    unfold pickB
    rw [ha]
    simp only
    rw [hj]
    rfl
  · left
    push Not at hrec
    exact ⟨fun q hq hqm => hrec q hq hqm.1 hqm.2, hw.1⟩

end split

end Frost.Plain
