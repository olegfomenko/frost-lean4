import Frost.Fewer.ROM.Wrap
import Frost.Fewer.ROM.Tape
import Frost.Fewer.ROM.Average

/-!
  # KG20 Theorem 1 with fewer corruptions

  `theorem1_fewer`: KG20 Theorem 1 (FROST-Interactive is EUF-CMA under DL and CDH in the
  random-oracle model) for the game `realGameP S H h A` of `Game.lean`, in which the forger
  corrupts only the participants outside an arbitrary honest set `H ∋ h` (any number
  `0 ≤ c ≤ t − 1` of corruptions, with `n = t = d + 1` as in Phase 3), controls the network,
  and must forge under `h`'s key.

  **Reduction.** The wrapper `wrapP S H h A τ` (`Wrap.lean`) is a Phase 3 forger corrupting all
  participants but `h`. It plays the honest participants of `H` other than `h` itself, with the
  coins on the tape `τ`, and forwards everything concerning `h`.
  * `realGameP_eq_tape` (`Tape.lean`): drawing those participants' coins up front
    (`tapeDist A.q`) does not change the game.
  * `realGamePT_eq_wrap` (`Wrap.lean`): with the coins `τ` fixed, the game is Phase 3's game
    against `wrapP … τ`, run for run.
  * `wrapP_bounded`: every stage of the wrapper makes at most `qA + 2 (d + 1)²` hash queries.
  * `theorem1_avg` (`Average.lean`): Theorem 1 for the randomized forger `τ ← tapeDist A.q;
    wrapP … τ`, with reductions that draw `τ` first.

  The bound is Theorem 1's with the per-stage query bound `qA + 2 (d + 1)²`; the CDH adversaries
  and the DL solver draw the tape and run Theorem 1's reductions on the wrapper.

  Checked claims:
  * `tapeDist_support`: every tape in the support of `tapeDist L` has KeyGen coins and `L` batches.
  * `realGameP_prob_eq_avg`: the winning probability of `A` is the average, over the tape, of the
    wrapper's winning probability in Phase 3's game.
  * `theorem1_fewer`: KG20 Theorem 1 with any honest set.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Frost.Fewer.ROM

open Frost.DKG Frost.ROM Frost.ROM.Interactive

variable {F G Ctx M : Type} [Field F] [AddCommGroup G] [Module F G] {d π : ℕ}
  [DecidableEq F] [DecidableEq G] [DecidableEq Ctx] [DecidableEq M] [SampleableType F]

theorem unifList_length {α : Type} [SampleableType α] :
    ∀ (L : ℕ) (xs : List α), xs ∈ support (unifList α L) → xs.length = L
  | 0, xs, hx => by simp [unifList] at hx; simp [hx]
  | L + 1, xs, hx => by
    simp only [unifList, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨x, -, ys, hys, rfl⟩ := hx
    simp [unifList_length L ys hys]

omit [Field F] [DecidableEq F] in
/-- Every tape of `tapeDist L` has KeyGen coins and `L` batches. -/
theorem tapeDist_support (L : ℕ) (τ : TapeP d π F) (hτ : τ ∈ support (tapeDist L)) :
    τ.kg.isSome ∧ τ.batches.length = L := by
  simp only [tapeDist, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hτ
  obtain ⟨kg, -, bs, hbs, rfl⟩ := hτ
  exact ⟨rfl, unifList_length L bs hbs⟩

variable (S : Setup (d + 1) F G Ctx) (H : Finset (Fin (d + 1))) (h : Fin (d + 1))
  (A : ForgerP d π F G Ctx M)

/-- **The game with several honest participants is the averaged wrapper game.** -/
theorem realGameP_eq_avg :
    realGameP S H h A =ᵈ (tapeDist A.q >>= fun τ => realGame S h (wrapP S H h A τ)) := by
  refine (realGameP_eq_tape S H h A A.q).trans ?_
  refine EvalDistEq.bind_congr_of_support _ fun τ hτ => ?_
  obtain ⟨hk, hl⟩ := tapeDist_support A.q τ hτ
  exact realGamePT_eq_wrap S H h A τ hl.ge hk

/-- `realGameP_eq_avg` for the winning probability. -/
theorem realGameP_prob_eq_avg :
    Pr{let b ← realGameP S H h A}[b = true] =
      Pr{let b ← (tapeDist A.q >>= fun τ => realGame S h (wrapP S H h A τ))}[b = true] :=
  (realGameP_eq_avg S H h A).prEvent_eq _

/-- The tape whose constants name the bound (any tape gives the same constants). -/
def tape₀ : TapeP d π F := ⟨none, []⟩

/-- **KG20 Theorem 1 with fewer corruptions.** Let the forger `A` corrupt the participants
outside the honest set `H ∋ h`, control the network, and make at most `qA` hash queries per
stage. Write `W := wrapP S H h A` for the wrapper, `D := tapeDist A.q` for its coin
distribution, and `qW := qA + 2 (d + 1)²` for the wrapper's per-stage bound; with
`Q ≥ 2 qW + 2 d + 4`, `N` and

* `cdhTermAvg …`: the CDH loss `∑_{k ≤ nR} (Lcap + 1) · Adv_CDH(cdhAvg … k)` of the named CDH
  adversaries (each draws `τ ← D` and runs Theorem 1's `k`-th CDH adversary on `W τ`),
* `statW …`: Theorem 1's statistical loss for a forger with `A.q` main steps and bound `qW`,
* `ε = Pr[A wins realGameP S H h A] − cdhTermAvg − 3 · statW` (truncated),

the named discrete-logarithm solver `dlogAvg …` (draw `τ ← D`, run Theorem 1's solver on `W τ`)
succeeds with probability at least `ε (ε / (qB + 1) − 1/|F|)`. -/
theorem theorem1_fewer [Inhabited F] (hg : IsGenerator F S.g) [Fintype F] [SampleableType G]
    (hπ : 0 < π) (Q N : ℕ) {qA : ℕ} (hA : A.Bounded qA)
    (hQ : 2 * (qA + 2 * (d + 1) * (d + 1)) + 2 * d + 4 ≤ Q) :
    let W := wrapP S H h A
    let D := tapeDist (d := d) (π := π) (F := F) A.q
    let qW := qA + 2 * (d + 1) * (d + 1)
    let eps := Pr{let x ← realGameP S H h A}[x = true] -
      (cdhTermAvg S h D W Q N tape₀ qW + 3 * statW (W tape₀) Q N qW)
    eps * (eps / ((qB (W tape₀) (d := d) qW : ℕ) + 1 : ℝ≥0∞) -
        FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← DiffieHellman.dlogExperiment S.g (dlogAvg S h D W Q N qW)}[x = true] := by
  intro W D qW eps
  have key := theorem1_avg S h D W Q N hg hπ tape₀ (fun τ => wrapP_bounded S H h A τ hA)
    (fun τ => rfl) hQ
  simp only at key
  rw [← realGameP_prob_eq_avg S H h A] at key
  exact key

end Frost.Fewer.ROM
