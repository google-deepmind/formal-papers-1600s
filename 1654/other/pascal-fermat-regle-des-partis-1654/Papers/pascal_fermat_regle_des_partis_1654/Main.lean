/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Lettre de Pascal à Fermat (24 août 1654) — La Règle des Partis

Formalization of Blaise Pascal's letter of 24 August 1654 to Pierre de Fermat
(*Œuvres de Blaise Pascal*, Tome III, pp. 399–412) on the Problem of Points
(*règle des partis*) for two and multiple players.

## Main Results Formalized
1. **Decision horizon & Pigeonhole**: `decisionHorizon r = (∑ i, (r i - 1)) + 1` is the
   sharp minimum number of rounds guaranteeing that some player reaches their target
   (`winners_nonempty_of_ge_horizon`, `exists_no_winner_before_horizon`).
2. **Pascal's Universal Recursive Method** (`pascalShare`) and its fundamental properties:
   nonnegativity, conservation of total stake (`pascalShare_sum_eq_one`), uniqueness
   (`pascalShare_unique`), and permutation symmetry (`pascalShare_comp_equiv`).
3. **Equivalence of Pascal's recursive method and natural stopping-time counting**
   (`naturalShare_eq_pascalShare`), resolving Roberval's objection in full generality
   (`roberval_horizon_independence`).
4. **Feigned fixed-length combinatorial condition** (`feignedShare`) and its equivalence
   with Pascal's recursive method applied to the feigned rule (`feignedRec_eq_feignedShare`).
5. **Exact characterization of no double wins** (`no_double_win_iff`,
   `no_double_win_horizon_iff_three_or_more`): why the feigned and natural conditions agree
   outcome-by-outcome for all two-player games (`two_player_all_methods_agree`,
   `two_player_binomial_formula`) and generally whenever `∀ i ≠ j, N < r i + r j`
   (`methods_agree_of_no_double_win`).
6. **All concrete examples from Pascal's letter**:
   - Two players lacking `(2, 3)` rounds: `N = 4`, `16` outcomes, `(11/16, 5/16)`
     (`example_two_players_shares`).
   - Three players lacking `(1, 2, 2)` rounds: `N = 3`, `27` outcomes, naive counts `(19, 7, 7)`,
     feigned breakdown `(13, 6, 8)` / `(4, 3, 20)` giving `(16/27, 11/54, 11/54)`, natural
     division `(17/27, 5/27, 5/27)`, and Pascal's refutation (`pascal_refutation_three_players`).
   - Three players lacking `(1, 1, 2)` rounds: `N = 2`, both methods yield `(4/9, 4/9, 1/9)`
     (`example_three_players_112_agreement`), while double wins still occur on `ab`/`ba`
     (`example_three_players_112_double_win_exists`).
-/

public section

namespace Papers.pascal_fermat_regle_des_partis_1654

/-! ### Section 1: Game States, Outcomes, and Decision Horizon -/

/-- A game state `r : Fin m → ℕ` is active (`AllPos r`) when every player still lacks
at least one round to win. -/
def AllPos {m : ℕ} (r : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, 0 < r i

/-- Decrement player `k`'s remaining required rounds by `1` (saturating at `0`). -/
def decPlayer {m : ℕ} (r : Fin m → ℕ) (k : Fin m) : Fin m → ℕ :=
  Function.update r k (r k - 1)

/-- The set of players whose remaining deficit is already `0`. -/
def zeroSet {m : ℕ} (r : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => r j = 0)

/-- Total remaining deficits across all players (termination measure for Pascal's recursion). -/
def totalDeficit {m : ℕ} (r : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, r i

/-- The maximum number of rounds in which the game is necessarily decided
(*en combien de parties le jeu sera décidé absolument*):
`N(r) = (∑ i, (r i - 1)) + 1`. -/
def decisionHorizon {m : ℕ} (r : Fin m → ℕ) : ℕ :=
  (∑ i : Fin m, (r i - 1)) + 1

/-- Number of rounds won by player `i` in a sequence `ω : Fin N → Fin m` of `N` throws
(*assiette* of `N` throws of an `m`-sided die). -/
def winCount {m N : ℕ} (ω : Fin N → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun t : Fin N => ω t = i)).card

/-- Number of rounds won by player `i` up to and including round `t : Fin N`. -/
def prefixWinCount {m N : ℕ} (ω : Fin N → Fin m) (t : Fin N) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun s : Fin N => s ≤ t ∧ ω s = i)).card

/-- Set of players who reach or exceed their required number of wins in the fixed-length
outcome `ω : Fin N → Fin m`. -/
def winners {m N : ℕ} (r : Fin m → ℕ) (ω : Fin N → Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => r i ≤ winCount ω i)

/-- Under the natural stopping rule (*condition véritable*: play stops as soon as some player
reaches their required number of rounds), returns `some i` for the first player to reach `0`
remaining rounds in `ω`, or `none` if no player reaches their target within `N` rounds. -/
def firstWinner {m : ℕ} : {N : ℕ} → (Fin m → ℕ) → (Fin N → Fin m) → Option (Fin m)
  | 0, _, _ => none
  | _ + 1, r, ω =>
    let k := ω 0
    if r k ≤ 1 then some k
    else firstWinner (decPlayer r k) (Fin.tail ω)

/-- Basic evaluation of `decPlayer` at the winning player `k`. -/
lemma decPlayer_self {m : ℕ} (r : Fin m → ℕ) (k : Fin m) :
    decPlayer r k k = r k - 1 := by
  simp [decPlayer]

/-- Basic evaluation of `decPlayer` at any other player `j ≠ k`. -/
lemma decPlayer_ne {m : ℕ} (r : Fin m → ℕ) {j k : Fin m} (h : j ≠ k) :
    decPlayer r k j = r j := by
  simp [decPlayer, h]

/-- Decrementing a player with strictly positive deficit strictly decreases `totalDeficit`. -/
lemma totalDeficit_decPlayer_lt {m : ℕ} (r : Fin m → ℕ) (k : Fin m) (hk : 0 < r k) :
    totalDeficit (decPlayer r k) < totalDeficit r := by
  unfold totalDeficit decPlayer
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hjk]
  · refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Function.update_self]
    omega

/-- The decision horizon is always strictly positive. -/
lemma decisionHorizon_pos {m : ℕ} (r : Fin m → ℕ) : 0 < decisionHorizon r :=
  Nat.succ_pos _

/-- If every player has positive deficit and `r k ≥ 2`, decrementing `k` preserves `AllPos`. -/
lemma allPos_decPlayer_of_ge_two {m : ℕ} (r : Fin m → ℕ) (hr : AllPos r) (k : Fin m)
    (hk : 2 ≤ r k) : AllPos (decPlayer r k) := by
  intro j
  by_cases hjk : j = k
  · subst hjk; rw [decPlayer_self]; omega
  · rw [decPlayer_ne r hjk]; exact hr j

/-- If `r k ≥ 2`, decrementing `k` reduces `decisionHorizon` by exactly `1`. -/
lemma decisionHorizon_decPlayer_of_ge_two {m : ℕ} (r : Fin m → ℕ) (k : Fin m)
    (hk : 2 ≤ r k) : decisionHorizon (decPlayer r k) + 1 = decisionHorizon r := by
  unfold decisionHorizon
  have h1 := Finset.add_sum_erase Finset.univ (fun i => decPlayer r k i - 1) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => r i - 1) (Finset.mem_univ k)
  have h3 : ∑ i ∈ Finset.univ.erase k, (decPlayer r k i - 1) =
      ∑ i ∈ Finset.univ.erase k, (r i - 1) :=
    Finset.sum_congr rfl fun j hj => by rw [decPlayer_ne r (Finset.ne_of_mem_erase hj)]
  rw [decPlayer_self] at h1
  omega

/-- For two active players, `decisionHorizon r = r 0 + r 1 - 1`. -/
lemma decisionHorizon_two_players (r : Fin 2 → ℕ) (hr : AllPos r) :
    decisionHorizon r = r 0 + r 1 - 1 := by
  unfold decisionHorizon
  rw [Fin.sum_univ_two]
  have h0 := hr 0
  have h1 := hr 1
  omega

/-! ### Section 2: Win Counts, Pigeonhole Principle, and No-Double-Win Characterization -/

/-- The win counts of all players over an `N`-round sequence sum to `N`. -/
lemma sum_winCount_eq {m N : ℕ} (ω : Fin N → Fin m) :
    ∑ i : Fin m, winCount ω i = N := by
  unfold winCount
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Prepending a round won by player `k` increases `k`'s win count by `1` and leaves others
unchanged. -/
lemma winCount_cons {m N : ℕ} (k : Fin m) (ω : Fin N → Fin m) (i : Fin m) :
    winCount (Fin.cons k ω) i = winCount ω i + if i = k then 1 else 0 := by
  unfold winCount
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : i = k
  · subst h
    simp [add_comm]
  · simp [h, Ne.symm h]

/-- Prepending a round won by `k` shifts the set of fixed-length winners to `decPlayer r k`. -/
lemma winners_cons_eq_decPlayer {m N : ℕ} (r : Fin m → ℕ) (k : Fin m) (ω : Fin N → Fin m) :
    winners r (Fin.cons k ω) = winners (decPlayer r k) ω := by
  ext i
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, winCount_cons]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, decPlayer_self]
    omega
  · simp [hik, decPlayer_ne r hik]

/-- **Pigeonhole / Guaranteed Decision Theorem** (Letter of 24 Aug 1654):
In any sequence of at least `decisionHorizon r` rounds, at least one player reaches their
required number of wins. -/
theorem winners_nonempty_of_ge_horizon {m N : ℕ} (r : Fin m → ℕ)
    (hN : decisionHorizon r ≤ N) (ω : Fin N → Fin m) :
    (winners r ω).Nonempty := by
  by_contra h
  have hle : ∀ i : Fin m, winCount ω i ≤ r i - 1 := by
    intro i
    have hi : i ∉ winners r ω := fun hi => h ⟨i, hi⟩
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  have hsum : N ≤ ∑ i : Fin m, (r i - 1) := by
    rw [← sum_winCount_eq ω]
    exact Finset.sum_le_sum (fun i _ => hle i)
  unfold decisionHorizon at hN
  omega

/-- **Sharpness of the Decision Horizon** (Letter of 24 Aug 1654):
In `decisionHorizon r - 1` rounds, there exists an outcome in which no player has yet
reached their target. -/
theorem exists_no_winner_before_horizon {m : ℕ} (r : Fin m → ℕ) (hr : AllPos r) :
    ∃ ω : Fin (decisionHorizon r - 1) → Fin m, winners r ω = ∅ := by
  have hcard : Fintype.card (Σ i : Fin m, Fin (r i - 1)) = decisionHorizon r - 1 := by
    simp [decisionHorizon]
  let e : (Σ i : Fin m, Fin (r i - 1)) ≃ Fin (decisionHorizon r - 1) :=
    Fintype.equivFinOfCardEq hcard
  refine ⟨fun t => (e.symm t).1, ?_⟩
  ext i
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Finset.notMem_empty, iff_false, not_le]
  have hwc : winCount (fun t => (e.symm t).1) i = r i - 1 := by
    unfold winCount
    symm
    rw [← Fintype.card_fin (r i - 1), ← Finset.card_univ]
    refine Finset.card_bij (fun (k : Fin (r i - 1)) _ => e ⟨i, k⟩) ?_ ?_ ?_
    · intro k _
      simp
    · intro k₁ _ k₂ _ h
      have h' := e.injective h
      simpa using h'
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases he : e.symm t with ⟨j, k⟩
      rw [he] at ht
      dsimp at ht
      subst ht
      exact ⟨k, Finset.mem_univ k, by rw [← he, Equiv.apply_symm_apply]⟩
  rw [hwc]
  have hi := hr i
  omega

/-- **Exact Characterization of No Double Wins** (Letter of 24 Aug 1654):
No two distinct players can both reach their required counts in `N` rounds if and only if
`N < r i + r j` for all `i ≠ j`. -/
theorem no_double_win_iff {m N : ℕ} (r : Fin m → ℕ) :
    (∀ ω : Fin N → Fin m, (winners r ω).card ≤ 1) ↔
      ∀ i j : Fin m, i ≠ j → N < r i + r j := by
  constructor
  · intro h i j hij
    by_contra hle
    push Not at hle
    let ω : Fin N → Fin m := fun t => if t.val < r i then i else j
    have hi : i ∈ winners r ω := by
      simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold winCount
      let f : Fin (r i) → Fin N := fun k => ⟨k.val, by omega⟩
      have hf : Function.Injective f := fun a b hab =>
        Fin.ext (by simpa [f] using congrArg Fin.val hab)
      calc r i = (Finset.univ : Finset (Fin (r i))).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf).symm
        _ ≤ (Finset.univ.filter (fun t : Fin N => ω t = i)).card := by
            apply Finset.card_le_card
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
            simp [f, ω, k.isLt]
    have hj : j ∈ winners r ω := by
      simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold winCount
      let g : Fin (r j) → Fin N := fun k => ⟨r i + k.val, by omega⟩
      have hg : Function.Injective g := fun a b hab => by
        have : r i + a.val = r i + b.val := by simpa [g] using congrArg Fin.val hab
        exact Fin.ext (by omega)
      calc r j = (Finset.univ : Finset (Fin (r j))).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg).symm
        _ ≤ (Finset.univ.filter (fun t : Fin N => ω t = j)).card := by
            apply Finset.card_le_card
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
            simp [g, ω]
    have hcard : 2 ≤ (winners r ω).card := by
      calc 2 = ({i, j} : Finset (Fin m)).card := (Finset.card_pair hij).symm
        _ ≤ (winners r ω).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
    have hle1 := h ω
    omega
  · intro h ω
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have hlt := h i j hij
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hsum : winCount ω i + winCount ω j ≤ N := by
      calc winCount ω i + winCount ω j
          = ∑ k ∈ ({i, j} : Finset (Fin m)), winCount ω k := (Finset.sum_pair hij).symm
        _ ≤ ∑ k ∈ Finset.univ, winCount ω k :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = N := sum_winCount_eq ω
    omega

/-- **Why Two Players Are Special** (Letter of 24 Aug 1654):
For three or more active players (`m ≥ 3`), double wins are impossible at `N = decisionHorizon r`
if and only if every player lacks only `1` round (so the game lasts `1` round). -/
theorem no_double_win_horizon_iff_three_or_more (m : ℕ) (hm : 3 ≤ m) (r : Fin m → ℕ)
    (hr : AllPos r) :
    (∀ i j : Fin m, i ≠ j → decisionHorizon r < r i + r j) ↔ ∀ k : Fin m, r k = 1 := by
  constructor
  · intro h k
    have hcard : 1 < (Finset.univ.erase k).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hsum : (r i - 1) + ((r j - 1) + (r k - 1)) ≤ ∑ x : Fin m, (r x - 1) := by
      have hle : ∑ x ∈ ({i, j, k} : Finset (Fin m)), (r x - 1) ≤ ∑ x : Fin m, (r x - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      simpa [Finset.sum_insert, Finset.sum_singleton, hij, hik, hjk] using hle
    have hlt := h i j hij
    unfold decisionHorizon at hlt
    have hi_pos := hr i
    have hj_pos := hr j
    have hk_pos := hr k
    omega
  · intro h1 i j _
    simp [decisionHorizon, h1]

/-! ### Section 3: First-Winner Semantics of the Natural Stopping Rule -/

/-- Any player declared winner by `firstWinner` reaches their target within the sequence. -/
lemma firstWinner_mem_winners {m N : ℕ} (r : Fin m → ℕ) (ω : Fin N → Fin m) (i : Fin m)
    (h : firstWinner r ω = some i) : i ∈ winners r ω := by
  induction N generalizing r with
  | zero => simp [firstWinner] at h
  | succ N ih =>
    rw [← Fin.cons_self_tail ω, winners_cons_eq_decPlayer]
    simp only [firstWinner] at h
    split_ifs at h with hk
    · cases h
      simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, decPlayer_self]
      omega
    · exact ih (decPlayer r (ω 0)) (Fin.tail ω) h

/-- For an active game state, if at least one player reaches their target in `ω`, then
`firstWinner r ω` returns a definite winner. -/
lemma firstWinner_isSome_of_winners_nonempty {m N : ℕ} (r : Fin m → ℕ) (hr : AllPos r)
    (ω : Fin N → Fin m) (hw : (winners r ω).Nonempty) :
    (firstWinner r ω).isSome := by
  induction N generalizing r with
  | zero =>
    obtain ⟨i, hi⟩ := hw
    simp [winners, winCount] at hi
    have hpos := hr i
    omega
  | succ N ih =>
    simp only [firstWinner]
    split_ifs with h
    · simp
    · apply ih (decPlayer r (ω 0)) (allPos_decPlayer_of_ge_two r hr (ω 0) (by omega)) (Fin.tail ω)
      rw [← winners_cons_eq_decPlayer, Fin.cons_self_tail]
      exact hw

/-- If `winners r ω` is a singleton `{i}` in an active game, then `i` is the first winner. -/
lemma firstWinner_eq_unique_winner {m N : ℕ} (r : Fin m → ℕ) (hr : AllPos r)
    (ω : Fin N → Fin m) (i : Fin m) (hw : winners r ω = {i}) :
    firstWinner r ω = some i := by
  have hsome := firstWinner_isSome_of_winners_nonempty r hr ω
    (by rw [hw]; exact Finset.singleton_nonempty i)
  cases h : firstWinner r ω with
  | none => simp [h] at hsome
  | some j =>
    have hmem := firstWinner_mem_winners r ω j h
    rw [hw, Finset.mem_singleton] at hmem
    subst hmem
    rfl

/-- **Stopping-Time Equivalence**: For an active game, `firstWinner r ω = some i` if and only
if there is a round `t : Fin N` at which player `i` reaches `r i` wins while no player had
reached their target in any strictly earlier round `s < t`. -/
theorem firstWinner_eq_some_iff_minimal_round {m N : ℕ} (r : Fin m → ℕ) (hr : AllPos r)
    (ω : Fin N → Fin m) (i : Fin m) :
    firstWinner r ω = some i ↔
      ∃ t : Fin N, ω t = i ∧ prefixWinCount ω t i = r i ∧
        ∀ s : Fin N, s < t → ∀ j : Fin m, prefixWinCount ω s j < r j := by
  induction N generalizing r with
  | zero =>
    simp [firstWinner]
  | succ N ih =>
    have h0 : ∀ j : Fin m, prefixWinCount ω 0 j = if j = ω 0 then 1 else 0 := by
      intro j
      unfold prefixWinCount
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have htail : ∑ x : Fin N, (if x.succ ≤ 0 ∧ ω x.succ = j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [Fin.succ_ne_zero]
      rw [htail, add_zero]
      simp [eq_comm]
    have hsucc : ∀ (s : Fin N) (j : Fin m),
        prefixWinCount ω s.succ j = prefixWinCount (Fin.tail ω) s j + if j = ω 0 then 1 else 0 := by
      intro s j
      unfold prefixWinCount
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro x _
        by_cases h : x ≤ s ∧ ω x.succ = j <;> simp [Fin.tail, Fin.succ_le_succ_iff, h]
      · simp [eq_comm]
    unfold firstWinner
    dsimp only
    by_cases hk : r (ω 0) ≤ 1
    · rw [ite_eq_left hk]
      have hk1 : r (ω 0) = 1 := by have := hr (ω 0); omega
      constructor
      · intro h
        have hi : ω 0 = i := Option.some.inj h
        refine ⟨0, hi, ?_, ?_⟩
        · rw [h0, ite_eq_left hi.symm, ← hi, hk1]
        · intro s hs
          exact absurd hs (Fin.not_lt_zero s)
      · rintro ⟨t, ht, hcnt, hmin⟩
        have ht0 : t = 0 := by
          by_contra hne
          have hpos : (0 : Fin (N + 1)) < t := Fin.pos_of_ne_zero hne
          have hlt := hmin 0 hpos (ω 0)
          rw [h0, ite_eq_left rfl, hk1] at hlt
          omega
        subst ht0
        rw [ht]
    · rw [ite_eq_right hk]
      have hk2 : 2 ≤ r (ω 0) := by omega
      have hr' : AllPos (decPlayer r (ω 0)) := allPos_decPlayer_of_ge_two r hr (ω 0) hk2
      have hdec : ∀ j : Fin m, decPlayer r (ω 0) j + (if j = ω 0 then 1 else 0) = r j := by
        intro j
        by_cases hj : j = ω 0
        · subst hj; rw [decPlayer_self, ite_eq_left rfl]; omega
        · rw [decPlayer_ne r hj, ite_eq_right hj, add_zero]
      have h0lt : ∀ j : Fin m, prefixWinCount ω 0 j < r j := by
        intro j
        rw [h0]
        by_cases hj : j = ω 0
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; exact hr j
      rw [ih (decPlayer r (ω 0)) hr' (Fin.tail ω)]
      constructor
      · rintro ⟨t, ht, hcnt, hmin⟩
        refine ⟨t.succ, ht, ?_, ?_⟩
        · rw [hsucc, hcnt, hdec]
        · intro s hs j
          refine Fin.cases ?_ ?_ s hs
          · intro _; exact h0lt j
          · intro s' hs'
            rw [hsucc]
            have hlt := hmin s' (Fin.succ_lt_succ_iff.mp hs') j
            have hd := hdec j
            omega
      · rintro ⟨t, ht, hcnt, hmin⟩
        refine Fin.cases ?_ ?_ t ht hcnt hmin
        · intro _ hcnt0 _
          have := h0lt i
          omega
        · intro t' ht' hcnt' hmin'
          refine ⟨t', ht', ?_, ?_⟩
          · rw [hsucc] at hcnt'
            have hd := hdec i
            omega
          · intro s' hs' j
            have hlt := hmin' s'.succ (Fin.succ_lt_succ_iff.mpr hs') j
            rw [hsucc] at hlt
            have hd := hdec j
            omega

/-! ### Section 4: Pascal's Universal Method, Natural Counting, and Feigned Counting -/

/-- **Pascal's Universal Recursive Method** (*ma méthode générale / universelle*):
When every player still needs at least one round, player `i`'s fair share of a unit stake
is the average over all `m` equally likely next-round winners `k` of player `i`'s share after
decrementing `k`. When one or more players have already reached `0`, those players split the
unit stake equally. -/
def pascalShare {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℚ :=
  if h : ∀ k : Fin m, 0 < r k then
    (∑ k : Fin m, pascalShare (decPlayer r k) i) / (m : ℚ)
  else
    if r i = 0 then 1 / ((zeroSet r).card : ℚ) else 0
termination_by totalDeficit r
decreasing_by
  exact totalDeficit_decPlayer_lt r k (h k)

/-- Count of length-`N` outcomes in which player `i` is the first to reach their target under
the natural stopping rule. -/
def naturalCount {m : ℕ} (N : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun ω : Fin N → Fin m => firstWinner r ω = some i)).card

/-- Fair share of player `i` computed by counting first-winners over all `m ^ N` sequences
of length `N`. -/
def naturalShare {m : ℕ} (N : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℚ :=
  (naturalCount N r i : ℚ) / ((m : ℚ) ^ N)

/-- Naive combinatorial count of length-`N` outcomes in which player `i` reaches at least
`r i` wins (double-counting outcomes where multiple players reach their targets). -/
def naiveCount {m : ℕ} (N : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun ω : Fin N → Fin m => i ∈ winners r ω)).card

/-- Payoff to player `i` on a fixed-length outcome `ω` under the **feigned condition**
(*condition feinte*): all players reaching their targets split the unit stake equally. -/
def feignedPayoff {m N : ℕ} (r : Fin m → ℕ) (ω : Fin N → Fin m) (i : Fin m) : ℚ :=
  if i ∈ winners r ω then 1 / ((winners r ω).card : ℚ) else 0

/-- Fair share of player `i` under the **feigned fixed-length combinatorial condition**
(*condition feinte*): average of `feignedPayoff` over all `m ^ N` equally likely outcomes. -/
def feignedShare {m : ℕ} (N : ℕ) (r : Fin m → ℕ) (i : Fin m) : ℚ :=
  (∑ ω : Fin N → Fin m, feignedPayoff r ω i) / ((m : ℚ) ^ N)

/-- **Pascal's Universal Method Applied to the Feigned Condition** (Letter of 24 Aug 1654):
Computes the feigned division recursively over `n` forced remaining rounds without enumerating
combinations (*« qui détermine aussi qu'en la condition précédente il en faut 16 au premier,
5 1/2 au second, et 5 1/2 au troisième, sans se servir des combinaisons »*). -/
def feignedRec {m : ℕ} : ℕ → (Fin m → ℕ) → Fin m → ℚ
  | 0, r, i =>
    if r i = 0 then 1 / ((zeroSet r).card : ℚ) else 0
  | n + 1, r, i =>
    (∑ k : Fin m, feignedRec n (decPlayer r k) i) / (m : ℚ)

/-- Unfolding equation for `pascalShare` on an active game state (`AllPos r`). -/
lemma pascalShare_of_allPos {m : ℕ} (r : Fin m → ℕ) (hr : AllPos r) (i : Fin m) :
    pascalShare r i = (∑ k : Fin m, pascalShare (decPlayer r k) i) / (m : ℚ) := by
  rw [pascalShare]
  exact dite_eq_left hr

/-- Unfolding equation for `pascalShare` when at least one player has already reached `0`. -/
lemma pascalShare_of_not_allPos {m : ℕ} (r : Fin m → ℕ) (hr : ¬ AllPos r) (i : Fin m) :
    pascalShare r i = if r i = 0 then 1 / ((zeroSet r).card : ℚ) else 0 := by
  rw [pascalShare]
  exact dite_eq_right hr

/-- Boundary value of `pascalShare` when a unique player `j` has reached `0` remaining rounds. -/
lemma pascalShare_of_unique_zero {m : ℕ} (r : Fin m → ℕ) (j : Fin m)
    (hj : r j = 0) (hothers : ∀ k : Fin m, k ≠ j → 0 < r k) (i : Fin m) :
    pascalShare r i = if i = j then 1 else 0 := by
  have hnot : ¬ AllPos r := by
    intro h
    have := h j
    omega
  have hzero : zeroSet r = {j} := by
    ext k
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hne
      have := hothers k hne
      omega
    · rintro rfl
      exact hj
  rw [pascalShare_of_not_allPos r hnot i, hzero, Finset.card_singleton]
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · have hne : r i ≠ 0 := Nat.ne_of_gt (hothers i hij)
    simp [hij, hne]

/-- Every player's Pascal share is nonnegative. -/
theorem pascalShare_nonneg {m : ℕ} (r : Fin m → ℕ) (i : Fin m) :
    0 ≤ pascalShare r i := by
  induction hn : totalDeficit r using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases hr : AllPos r
    · rw [pascalShare_of_allPos r hr i]
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro k _
        exact ih (totalDeficit (decPlayer r k)) (hn ▸ totalDeficit_decPlayer_lt r k (hr k))
          (decPlayer r k) rfl
      · positivity
    · rw [pascalShare_of_not_allPos r hr i]
      split_ifs
      · positivity
      · exact le_rfl

/-- **Conservation of Total Stake** (Letter of 24 Aug 1654):
The fair shares given by Pascal's universal method sum to `1`. -/
theorem pascalShare_sum_eq_one {m : ℕ} (hm : 0 < m) (r : Fin m → ℕ) :
    ∑ i : Fin m, pascalShare r i = 1 := by
  suffices h : ∀ n : ℕ, ∀ r : Fin m → ℕ, totalDeficit r = n → ∑ i : Fin m, pascalShare r i = 1 by
    exact h (totalDeficit r) r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr_eq
    by_cases hr : AllPos r
    · simp_rw [pascalShare_of_allPos r hr]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hinner : ∀ k : Fin m, ∑ i : Fin m, pascalShare (decPlayer r k) i = 1 := by
        intro k
        apply ih (totalDeficit (decPlayer r k))
        · rw [← hr_eq]
          exact totalDeficit_decPlayer_lt r k (hr k)
        · rfl
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      exact div_self hm'
    · simp_rw [pascalShare_of_not_allPos r hr]
      rw [← Finset.sum_filter]
      change ∑ _i ∈ zeroSet r, (1 / ((zeroSet r).card : ℚ)) = 1
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hne : (zeroSet r).Nonempty := by
        unfold AllPos at hr
        push Not at hr
        obtain ⟨j, hj⟩ := hr
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.eq_zero_of_le_zero hj⟩⟩
      have hcard : ((zeroSet r).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
      exact div_self hcard

/-- Every player's Pascal share is at most `1`. -/
theorem pascalShare_le_one {m : ℕ} (hm : 0 < m) (r : Fin m → ℕ) (i : Fin m) :
    pascalShare r i ≤ 1 := by
  rw [← pascalShare_sum_eq_one hm r]
  exact Finset.single_le_sum (fun j _ => pascalShare_nonneg r j) (Finset.mem_univ i)

/-- **Uniqueness of Pascal's Recurrence** (*« qui porte sa démonstration avec soy »*):
Any function satisfying Pascal's averaging equation on active states and the unit boundary
condition when a single player reaches `0` must equal `pascalShare` on all active states. -/
theorem pascalShare_unique {m : ℕ} (f : (Fin m → ℕ) → Fin m → ℚ)
    (hstep : ∀ r, AllPos r → ∀ i, f r i = (∑ k : Fin m, f (decPlayer r k) i) / (m : ℚ))
    (hbase : ∀ r j, r j = 0 → (∀ k, k ≠ j → 0 < r k) → ∀ i, f r i = if i = j then 1 else 0) :
    ∀ r, AllPos r → ∀ i, f r i = pascalShare r i := by
  suffices ∀ n r, totalDeficit r = n → AllPos r → ∀ i, f r i = pascalShare r i from
    fun r hr i => this (totalDeficit r) r rfl hr i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hrn hr i
    rw [hstep r hr i, pascalShare_of_allPos r hr i]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : r k = 1
    · have h0 : decPlayer r k k = 0 := by rw [decPlayer_self, hk]
      have hothers : ∀ j, j ≠ k → 0 < decPlayer r k j := by
        intro j hjk
        rw [decPlayer_ne r hjk]
        exact hr j
      rw [hbase (decPlayer r k) k h0 hothers i,
          pascalShare_of_unique_zero (decPlayer r k) k h0 hothers i]
    · have hk2 : 2 ≤ r k := by have := hr k; omega
      have hpos : AllPos (decPlayer r k) := allPos_decPlayer_of_ge_two r hr k hk2
      have hlt : totalDeficit (decPlayer r k) < n := by
        rw [← hrn]
        exact totalDeficit_decPlayer_lt r k (hr k)
      exact ih _ hlt (decPlayer r k) rfl hpos i

/-- **Permutation Symmetry of `pascalShare`**:
Relabeling players permutes their fair shares accordingly. -/
theorem pascalShare_comp_equiv {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin m → ℕ) (i : Fin m) :
    pascalShare (r ∘ σ) i = pascalShare r (σ i) := by
  suffices ∀ n : ℕ, ∀ r : Fin m → ℕ, totalDeficit r = n → ∀ i : Fin m,
      pascalShare (r ∘ σ) i = pascalShare r (σ i) from
    this (totalDeficit r) r rfl i
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro r hn i
  have hall : AllPos (r ∘ σ) ↔ AllPos r := by
    constructor
    · intro h j
      simpa using h (σ.symm j)
    · intro h j
      exact h (σ j)
  by_cases hr : AllPos r
  · have hr' : AllPos (r ∘ σ) := hall.mpr hr
    rw [pascalShare_of_allPos _ hr', pascalShare_of_allPos _ hr]
    congr 1
    have hdec : ∀ k : Fin m, decPlayer (r ∘ σ) k = decPlayer r (σ k) ∘ σ := by
      intro k
      funext j
      by_cases hjk : j = k
      · subst hjk
        simp [decPlayer]
      · have hne : σ j ≠ σ k := fun h => hjk (σ.injective h)
        simp [decPlayer, hjk, hne]
    calc
      ∑ k : Fin m, pascalShare (decPlayer (r ∘ σ) k) i
          = ∑ k : Fin m, pascalShare (decPlayer r (σ k)) (σ i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hdec k]
            exact ih (totalDeficit (decPlayer r (σ k)))
              (hn ▸ totalDeficit_decPlayer_lt r (σ k) (hr (σ k)))
              (decPlayer r (σ k)) rfl i
      _ = ∑ k : Fin m, pascalShare (decPlayer r k) (σ i) :=
            Equiv.sum_comp σ (fun k => pascalShare (decPlayer r k) (σ i))
  · have hr' : ¬ AllPos (r ∘ σ) := fun h => hr (hall.mp h)
    rw [pascalShare_of_not_allPos _ hr', pascalShare_of_not_allPos _ hr]
    have hcard : (zeroSet (r ∘ σ)).card = (zeroSet r).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact σ.injective h
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply] at hj ⊢
        simpa using hj
    simp only [Function.comp_apply, hcard]

/-- Players with equal remaining deficits receive equal Pascal shares. -/
theorem pascalShare_eq_of_deficit_eq {m : ℕ} (r : Fin m → ℕ) (i j : Fin m)
    (h : r i = r j) : pascalShare r i = pascalShare r j := by
  have hcomp : r ∘ Equiv.swap i j = r := by
    funext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [h]
    · by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have heq := pascalShare_comp_equiv (Equiv.swap i j) r i
  rw [hcomp, Equiv.swap_apply_left] at heq
  exact heq

/-! ### Section 5: Equivalence Theorems and Roberval's Objection -/

/-- One-step recurrence for `naturalCount` by splitting off the first round outcome. -/
lemma naturalCount_succ {m N : ℕ} (r : Fin m → ℕ) (hr : AllPos r) (i : Fin m) :
    naturalCount (N + 1) r i =
      ∑ k : Fin m, if r k = 1 then (if i = k then m ^ N else 0)
        else naturalCount N (decPlayer r k) i := by
  unfold naturalCount
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Fin m))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpos : 0 < r k := hr k
  by_cases hk : r k = 1
  · have hk' : r k ≤ 1 := by omega
    simp only [hk, ↓reduceIte, Fin.consEquiv_apply, firstWinner, Fin.cons_zero]
    by_cases hik : i = k
    · subst hik
      simp [Fintype.card_fin]
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  · have hk' : ¬ r k ≤ 1 := by omega
    simp only [hk, ↓reduceIte, Fin.consEquiv_apply, firstWinner, Fin.cons_zero, hk', Fin.tail_cons]
    rw [Finset.card_filter]

/-- **Equivalence of Pascal's Universal Method and Natural Stopping-Time Counting**
(Letter of 24 Aug 1654):
For any `m > 0`, any active state `r`, and any horizon `N ≥ decisionHorizon r`, counting
first-winners over all `m ^ N` sequences yields the exact same division as `pascalShare`. -/
theorem naturalShare_eq_pascalShare {m : ℕ} (hm : 0 < m) (N : ℕ) (r : Fin m → ℕ)
    (hr : AllPos r) (hN : decisionHorizon r ≤ N) (i : Fin m) :
    naturalShare N r i = pascalShare r i := by
  induction N generalizing r with
  | zero =>
    have := decisionHorizon_pos r
    omega
  | succ N ih =>
    rw [naturalShare, naturalCount_succ r hr i, pascalShare_of_allPos r hr i]
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have hpow_ne : (m : ℚ) ^ N ≠ 0 := pow_ne_zero N hm_ne
    rw [Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk1 : r k = 1
    · rw [ite_eq_left hk1]
      have hzero : decPlayer r k k = 0 := by rw [decPlayer_self]; omega
      have hothers : ∀ j : Fin m, j ≠ k → 0 < decPlayer r k j := by
        intro j hjk
        rw [decPlayer_ne r hjk]
        exact hr j
      rw [pascalShare_of_unique_zero (decPlayer r k) k hzero hothers i]
      split_ifs
      · simp [hpow_ne]
      · simp
    · rw [ite_eq_right hk1]
      have hk2 : 2 ≤ r k := by have := hr k; omega
      have hpos' : AllPos (decPlayer r k) := allPos_decPlayer_of_ge_two r hr k hk2
      have hN' : decisionHorizon (decPlayer r k) ≤ N := by
        have hdec := decisionHorizon_decPlayer_of_ge_two r k hk2
        omega
      exact ih (decPlayer r k) hpos' hN'

/-- **Resolution of Roberval's Objection in Full Generality** (Letter of 24 Aug 1654):
Under the natural stopping rule, extending the horizon to any fixed `N ≥ decisionHorizon r`
produces the exact same fair division, independent of `N`. -/
theorem roberval_horizon_independence {m : ℕ} (hm : 0 < m) (N₁ N₂ : ℕ) (r : Fin m → ℕ)
    (hr : AllPos r) (hN₁ : decisionHorizon r ≤ N₁) (hN₂ : decisionHorizon r ≤ N₂) (i : Fin m) :
    naturalShare N₁ r i = naturalShare N₂ r i := by
  rw [naturalShare_eq_pascalShare hm N₁ r hr hN₁, naturalShare_eq_pascalShare hm N₂ r hr hN₂]

/-- **Equivalence of Pascal's Recursive Feigned Method and Combinatorial Feigned Counting**
(Letter of 24 Aug 1654):
For every `m > 0`, `N`, and `r`, `feignedRec N r i = feignedShare N r i`. -/
theorem feignedRec_eq_feignedShare {m : ℕ} (_hm : 0 < m) (N : ℕ) (r : Fin m → ℕ) (i : Fin m) :
    feignedRec N r i = feignedShare N r i := by
  induction N generalizing r with
  | zero =>
    simp only [feignedRec, feignedShare, pow_zero, div_one, Fintype.sum_unique]
    have hw : winners r (default : Fin 0 → Fin m) = zeroSet r := by
      ext j
      simp [winners, zeroSet, winCount]
    simp [feignedPayoff, hw, zeroSet]
  | succ N ih =>
    simp only [feignedRec, feignedShare, ih, ← Finset.sum_div, div_div, ← pow_succ]
    congr 1
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Fin m)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
    simp [feignedPayoff, winners_cons_eq_decPlayer]

/-- Under the feigned condition with `N ≥ decisionHorizon r`, all players' shares sum to `1`. -/
theorem feignedShare_sum_eq_one {m : ℕ} (hm : 0 < m) (N : ℕ) (r : Fin m → ℕ)
    (hN : decisionHorizon r ≤ N) :
    ∑ i : Fin m, feignedShare N r i = 1 := by
  simp only [feignedShare, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hsum : ∀ ω : Fin N → Fin m, ∑ i : Fin m, feignedPayoff r ω i = 1 := by
    intro ω
    have hne : (winners r ω).Nonempty := winners_nonempty_of_ge_horizon r hN ω
    have hpos : (0 : ℚ) < ((winners r ω).card : ℚ) := by
      exact_mod_cast hne.card_pos
    simp only [feignedPayoff, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_one_div_cancel hpos.ne'
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact div_self (pow_ne_zero N (Nat.cast_ne_zero.mpr hm.ne'))

/-- **Permutation Symmetry of `feignedShare`**:
Relabeling players permutes their feigned shares accordingly. -/
theorem feignedShare_comp_equiv {m : ℕ} (σ : Equiv.Perm (Fin m)) (N : ℕ) (r : Fin m → ℕ)
    (i : Fin m) :
    feignedShare N (r ∘ σ) i = feignedShare N r (σ i) := by
  unfold feignedShare
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => σ) _ _ fun ω => ?_
  have hpi : (Equiv.piCongrRight fun _ : Fin N => σ) ω = fun t => σ (ω t) := funext fun _ => rfl
  rw [hpi]
  have hwin : ∀ j, winCount (fun t => σ (ω t)) (σ j) = winCount ω j := by
    intro j
    simp [winCount]
  have hwinners : winners r (fun t => σ (ω t)) = (winners (r ∘ σ) ω).map σ.toEmbedding := by
    ext j
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Function.comp_apply]
    constructor
    · intro hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      have := hwin (σ.symm j)
      rw [σ.apply_symm_apply] at this
      rwa [← this, σ.apply_symm_apply]
    · rintro ⟨k, hk, rfl⟩
      rwa [hwin]
  have hmem : σ i ∈ winners r (fun t => σ (ω t)) ↔ i ∈ winners (r ∘ σ) ω := by
    simp [hwinners]
  simp only [feignedPayoff, hmem]
  rw [hwinners, Finset.card_map]

/-- Players with equal remaining deficits receive equal feigned shares. -/
theorem feignedShare_eq_of_deficit_eq {m : ℕ} (N : ℕ) (r : Fin m → ℕ) (i j : Fin m)
    (h : r i = r j) : feignedShare N r i = feignedShare N r j := by
  have hcomp : r ∘ Equiv.swap i j = r := by
    funext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [h]
    · by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h1 := feignedShare_comp_equiv (Equiv.swap i j) N r i
  rw [hcomp, Equiv.swap_apply_left] at h1
  exact h1

/-- **Pascal's Equivalence Theorem Under No Double Wins** (Letter of 24 Aug 1654):
Whenever `decisionHorizon r ≤ N` and no two players can both reach their targets in `N` rounds
(`∀ i ≠ j, N < r i + r j`), the natural stopping condition and the feigned fixed-length
condition agree outcome-by-outcome, so Pascal's method, natural counting, feigned counting,
and naive combinatorial proportions all coincide. -/
theorem methods_agree_of_no_double_win {m : ℕ} (hm : 0 < m) (N : ℕ) (r : Fin m → ℕ)
    (hr : AllPos r) (hN : decisionHorizon r ≤ N)
    (hndw : ∀ i j : Fin m, i ≠ j → N < r i + r j) (i : Fin m) :
    pascalShare r i = naturalShare N r i ∧
      naturalShare N r i = feignedShare N r i ∧
      feignedShare N r i = (naiveCount N r i : ℚ) / ((m : ℚ) ^ N) := by
  have h1 : pascalShare r i = naturalShare N r i :=
    (naturalShare_eq_pascalShare hm N r hr hN i).symm
  have hcard : ∀ ω : Fin N → Fin m, (winners r ω).card = 1 := by
    intro ω
    have hle : (winners r ω).card ≤ 1 := ((no_double_win_iff r).mpr hndw) ω
    have hpos : 0 < (winners r ω).card := (winners_nonempty_of_ge_horizon r hN ω).card_pos
    omega
  have hfeigned : feignedShare N r i = (naiveCount N r i : ℚ) / ((m : ℚ) ^ N) := by
    unfold feignedShare naiveCount
    congr 1
    have hsum : ∑ ω : Fin N → Fin m, feignedPayoff r ω i =
        ∑ ω : Fin N → Fin m, if i ∈ winners r ω then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold feignedPayoff
      rw [hcard ω]
      simp
    rw [hsum, Finset.sum_boole]
  have hnat : naturalShare N r i = (naiveCount N r i : ℚ) / ((m : ℚ) ^ N) := by
    unfold naturalShare naturalCount naiveCount
    congr 2
    refine congrArg Finset.card (Finset.filter_congr fun ω _ => ?_)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard ω)
    rw [firstWinner_eq_unique_winner r hr ω j hj, hj]
    simp [eq_comm]
  exact ⟨h1, hnat.trans hfeigned.symm, hfeigned⟩

/-! ### Section 6: Two-Player Theory and Binomial Formula -/

/-- **Two-Player Unique Winner Theorem** (Letter of 24 Aug 1654):
For two active players and `N = decisionHorizon r = r 0 + r 1 - 1`, every outcome has
a unique winner (*« jamais deux n'auront leur compte »*). -/
theorem two_player_unique_winner (r : Fin 2 → ℕ) (hr : AllPos r)
    (ω : Fin (decisionHorizon r) → Fin 2) :
    (winners r ω).card = 1 := by
  have hne : (winners r ω).Nonempty := winners_nonempty_of_ge_horizon r le_rfl ω
  have hpos : 0 < (winners r ω).card := hne.card_pos
  have hle : (winners r ω).card ≤ 1 := by
    refine (no_double_win_iff (N := decisionHorizon r) r).mpr ?_ ω
    intro i j hij
    rw [decisionHorizon_two_players r hr]
    have h0 := hr 0
    have h1 := hr 1
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one]; omega
    · fin_cases j
      · simp only [Fin.zero_eta, Fin.mk_one]; omega
      · exact absurd rfl hij
  omega

/-- **Pascal's Proof of Fermat's Combinatorial Method for Two Players** (Letter of 24 Aug 1654):
For any two active players, Pascal's universal method, natural counting, feigned counting,
and Fermat's naive combinatorial proportion all yield the exact same fair division. -/
theorem two_player_all_methods_agree (r : Fin 2 → ℕ) (hr : AllPos r) (i : Fin 2) :
    pascalShare r i = naturalShare (decisionHorizon r) r i ∧
      naturalShare (decisionHorizon r) r i = feignedShare (decisionHorizon r) r i ∧
      feignedShare (decisionHorizon r) r i =
        (naiveCount (decisionHorizon r) r i : ℚ) / (2 : ℚ) ^ (decisionHorizon r) := by
  have h := methods_agree_of_no_double_win (by omega : 0 < 2) (decisionHorizon r) r hr le_rfl ?_ i
  · simpa using h
  · intro a b hab
    rw [decisionHorizon_two_players r hr]
    have h0 := hr 0
    have h1 := hr 1
    fin_cases a
    · fin_cases b
      · exact absurd rfl hab
      · simp only [Fin.zero_eta, Fin.mk_one]; omega
    · fin_cases b
      · simp only [Fin.zero_eta, Fin.mk_one]; omega
      · exact absurd rfl hab

/-- For two players over `N` rounds, the number of outcomes in which player `0` wins at least
`r₀` rounds equals the binomial tail sum `∑ k ∈ Finset.Icc r₀ N, N.choose k`. -/
lemma two_player_naiveCount_binomial (N r₀ r₁ : ℕ) :
    naiveCount N ![r₀, r₁] 0 = ∑ k ∈ Finset.Icc r₀ N, N.choose k := by
  unfold naiveCount winners winCount
  have hbij :
      (Finset.univ.filter (fun ω : Fin N → Fin 2 =>
        (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 =>
          (![r₀, r₁] : Fin 2 → ℕ) i ≤ (Finset.univ.filter (fun t : Fin N => ω t = i)).card))).card =
      (Finset.univ.filter (fun s : Finset (Fin N) => r₀ ≤ s.card)).card := by
    refine Finset.card_bij (fun ω _ => Finset.univ.filter (fun t : Fin N => ω t = 0)) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ h
      funext t
      have ht : ω₁ t = 0 ↔ ω₂ t = 0 := by
        simpa using Finset.ext_iff.mp h t
      ext
      have h1 := (ω₁ t).isLt
      have h2 := (ω₂ t).isLt
      simp only [Fin.ext_iff, Fin.val_zero] at ht
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hfilt :
          Finset.univ.filter (fun t : Fin N => (if t ∈ s then (0 : Fin 2) else 1) = 0) = s := by
        ext t
        by_cases ht : t ∈ s <;> simp [ht]
      refine ⟨fun t => if t ∈ s then (0 : Fin 2) else 1, ?_, hfilt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero, hfilt]
      exact hs
  rw [hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc r₀ N)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : r₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hset :
        (Finset.univ.filter (fun s : Finset (Fin N) => r₀ ≤ s.card)).filter (fun s => s.card = k) =
          (Finset.univ : Finset (Fin N)).powersetCard k := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hk_le, h⟩⟩
    rw [hset, Finset.card_powersetCard, Finset.card_fin]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, ?_⟩)
    simpa [Finset.card_fin] using Finset.card_le_card (Finset.subset_univ s)

/-- **Closed-Form Binomial Formula for Two Players**:
For two players lacking `r₀ > 0` and `r₁ > 0` rounds (`N = r₀ + r₁ - 1`), player `0` receives
`(∑_{k=r₀}^{N} C(N, k)) / 2^N` and player `1` receives `(∑_{k=0}^{r₀-1} C(N, k)) / 2^N`. -/
theorem two_player_binomial_formula (r₀ r₁ : ℕ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) :
    pascalShare ![r₀, r₁] 0 =
      (∑ k ∈ Finset.Icc r₀ (r₀ + r₁ - 1), ((r₀ + r₁ - 1).choose k : ℚ)) /
        (2 : ℚ) ^ (r₀ + r₁ - 1) ∧
    pascalShare ![r₀, r₁] 1 =
      (∑ k ∈ Finset.range r₀, ((r₀ + r₁ - 1).choose k : ℚ)) /
        (2 : ℚ) ^ (r₀ + r₁ - 1) := by
  have hr : AllPos ![r₀, r₁] := by
    intro i
    fin_cases i <;> simpa
  have hN : decisionHorizon ![r₀, r₁] = r₀ + r₁ - 1 := by
    simpa using decisionHorizon_two_players ![r₀, r₁] hr
  have h0_eq :
      pascalShare ![r₀, r₁] 0 =
        (∑ k ∈ Finset.Icc r₀ (r₀ + r₁ - 1), ((r₀ + r₁ - 1).choose k : ℚ)) /
          (2 : ℚ) ^ (r₀ + r₁ - 1) := by
    have hagree := two_player_all_methods_agree ![r₀, r₁] hr 0
    rw [hagree.1, hagree.2.1, hagree.2.2, hN, two_player_naiveCount_binomial, Nat.cast_sum]
  refine ⟨h0_eq, ?_⟩
  have hsum : pascalShare ![r₀, r₁] 0 + pascalShare ![r₀, r₁] 1 = 1 := by
    simpa [Fin.sum_univ_two] using pascalShare_sum_eq_one (by omega : 0 < 2) ![r₀, r₁]
  set N := r₀ + r₁ - 1
  have hdisj : Disjoint (Finset.range r₀) (Finset.Icc r₀ N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  have hunion : Finset.range r₀ ∪ Finset.Icc r₀ N = Finset.range (N + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hchoose :
      (∑ k ∈ Finset.range r₀, (N.choose k : ℚ)) +
        (∑ k ∈ Finset.Icc r₀ N, (N.choose k : ℚ)) = (2 : ℚ) ^ N := by
    rw [← Finset.sum_union hdisj, hunion, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    rfl
  have h2pow : (2 : ℚ) ^ N ≠ 0 := by positivity
  have hdiv :
      (∑ k ∈ Finset.range r₀, (N.choose k : ℚ)) / (2 : ℚ) ^ N +
        (∑ k ∈ Finset.Icc r₀ N, (N.choose k : ℚ)) / (2 : ℚ) ^ N = 1 := by
    rw [← add_div, hchoose, div_self h2pow]
  rw [h0_eq] at hsum
  linarith

/-! ### Section 7: Concrete Examples and Refutations from the Letter of 24 August 1654 -/

/-- Example 1 (Two players lacking `2` and `3` rounds): the game is decided in `4` rounds. -/
theorem example_two_players_horizon : decisionHorizon ![2, 3] = 4 := by
  decide

/-- Example 1: four throws of a two-sided die have `16` equally likely outcomes. -/
theorem example_two_players_total_outcomes : Fintype.card (Fin 4 → Fin 2) = 16 := by
  simp

/-- Example 1 (Letter of 24 Aug 1654, pp. 401–402):
Out of `16` outcomes, `11` are favorable to player 1 and `5` to player 2. -/
theorem example_two_players_naive_counts :
    naiveCount 4 ![2, 3] 0 = 11 ∧ naiveCount 4 ![2, 3] 1 = 5 := by
  decide

/-- Example 1 (Letter of 24 Aug 1654, pp. 401–404):
For two players lacking `(2, 3)` rounds, Pascal's method, natural stopping-time counting,
and the feigned combinatorial method all yield the exact proportion `11/16` to `5/16`. -/
theorem example_two_players_shares :
    pascalShare ![2, 3] 0 = 11 / 16 ∧ pascalShare ![2, 3] 1 = 5 / 16 ∧
    naturalShare 4 ![2, 3] 0 = 11 / 16 ∧ naturalShare 4 ![2, 3] 1 = 5 / 16 ∧
    feignedShare 4 ![2, 3] 0 = 11 / 16 ∧ feignedShare 4 ![2, 3] 1 = 5 / 16 := by
  have hr : AllPos ![2, 3] := by
    intro i
    fin_cases i <;> decide
  have h0 := two_player_all_methods_agree ![2, 3] hr 0
  have h1 := two_player_all_methods_agree ![2, 3] hr 1
  rw [example_two_players_horizon] at h0 h1
  obtain ⟨hc0, hc1⟩ := example_two_players_naive_counts
  rw [hc0] at h0
  rw [hc1] at h1
  obtain ⟨hp0, hn0, hf0⟩ := h0
  obtain ⟨hp1, hn1, hf1⟩ := h1
  norm_num at hf0 hf1
  exact ⟨hp0.trans (hn0.trans hf0), hp1.trans (hn1.trans hf1),
    hn0.trans hf0, hn1.trans hf1, hf0, hf1⟩

/-- Example 2 (Three players lacking `1`, `2`, `2` rounds): the game is decided in `3` rounds. -/
theorem example_three_players_horizon : decisionHorizon ![1, 2, 2] = 3 := by
  decide

/-- Example 2: three throws of a three-sided die have `27` equally likely outcomes. -/
theorem example_three_players_total_outcomes : Fintype.card (Fin 3 → Fin 3) = 27 := by
  simp

/-- Example 2 (Letter of 24 Aug 1654, p. 406):
Naive combinatorial counts for `(1, 2, 2)` in `3` rounds are `19`, `7`, and `7`,
summing to `33 ≠ 27` due to the `6` shared outcomes (`abb, bab, bba, acc, cac, cca`). -/
theorem example_three_players_naive_counts :
    naiveCount 3 ![1, 2, 2] 0 = 19 ∧
    naiveCount 3 ![1, 2, 2] 1 = 7 ∧
    naiveCount 3 ![1, 2, 2] 2 = 7 ∧
    naiveCount 3 ![1, 2, 2] 0 + naiveCount 3 ![1, 2, 2] 1 + naiveCount 3 ![1, 2, 2] 2 = 33 := by
  have h0 : naiveCount 3 ![1, 2, 2] 0 = 19 := by decide
  have h1 : naiveCount 3 ![1, 2, 2] 1 = 7 := by decide
  have h2 : naiveCount 3 ![1, 2, 2] 2 = 7 := by decide
  refine ⟨h0, h1, h2, ?_⟩
  omega

/-- Example 2 (Letter of 24 Aug 1654, pp. 407–408):
Exact feigned-condition outcome breakdown out of `27` outcomes:
- Player 1: `13` full wins (`1`), `6` half wins (`1/2`), `8` losses (`0`);
- Player 2: `4` full wins (`1`), `3` half wins (`1/2`), `20` losses (`0`);
- Player 3: `4` full wins (`1`), `3` half wins (`1/2`), `20` losses (`0`). -/
theorem example_three_players_feigned_breakdown :
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 0 = 1)).card = 13 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 0 = 1 / 2)).card = 6 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 0 = 0)).card = 8 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 1 = 1)).card = 4 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 1 = 1 / 2)).card = 3 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 1 = 0)).card = 20 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 2 = 1)).card = 4 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 2 = 1 / 2)).card = 3 ∧
    (Finset.univ.filter (fun ω : Fin 3 → Fin 3 => feignedPayoff ![1, 2, 2] ω 2 = 0)).card = 20 := by
  have h1 : ∀ (ω : Fin 3 → Fin 3) (i : Fin 3),
      feignedPayoff ![1, 2, 2] ω i = 1 ↔
        i ∈ winners ![1, 2, 2] ω ∧ (winners ![1, 2, 2] ω).card = 1 := by
    intro ω i
    unfold feignedPayoff
    split_ifs with hi
    · have hpos : (0 : ℚ) < ((winners ![1, 2, 2] ω).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
      constructor
      · intro h
        refine ⟨hi, ?_⟩
        have : ((winners ![1, 2, 2] ω).card : ℚ) = 1 := by
          field_simp at h; linarith
        exact_mod_cast this
      · rintro ⟨_, hc⟩
        simp [hc]
    · simp [hi]
  have h2 : ∀ (ω : Fin 3 → Fin 3) (i : Fin 3),
      feignedPayoff ![1, 2, 2] ω i = 1 / 2 ↔
        i ∈ winners ![1, 2, 2] ω ∧ (winners ![1, 2, 2] ω).card = 2 := by
    intro ω i
    unfold feignedPayoff
    split_ifs with hi
    · have hpos : (0 : ℚ) < ((winners ![1, 2, 2] ω).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
      constructor
      · intro h
        refine ⟨hi, ?_⟩
        have : ((winners ![1, 2, 2] ω).card : ℚ) = 2 := by
          field_simp at h; linarith
        exact_mod_cast this
      · rintro ⟨_, hc⟩
        simp [hc]
    · simp [hi]
  have h0 : ∀ (ω : Fin 3 → Fin 3) (i : Fin 3),
      feignedPayoff ![1, 2, 2] ω i = 0 ↔ i ∉ winners ![1, 2, 2] ω := by
    intro ω i
    unfold feignedPayoff
    split_ifs with hi
    · have hpos : (0 : ℚ) < ((winners ![1, 2, 2] ω).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
      simp [hi, ne_of_gt hpos]
    · simp [hi]
  simp only [h1, h2, h0]
  decide


private lemma decPlayer_vec3_0 (a b c : ℕ) : decPlayer ![a, b, c] 0 = ![a - 1, b, c] := by
  ext i; fin_cases i <;> simp [decPlayer]

private lemma decPlayer_vec3_1 (a b c : ℕ) : decPlayer ![a, b, c] 1 = ![a, b - 1, c] := by
  ext i; fin_cases i <;> simp [decPlayer]

private lemma decPlayer_vec3_2 (a b c : ℕ) : decPlayer ![a, b, c] 2 = ![a, b, c - 1] := by
  ext i; fin_cases i <;> simp [decPlayer]

private lemma zeroSet_card_vec3 (a b c : ℕ) :
    (zeroSet ![a, b, c]).card =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) := by
  rw [zeroSet, Finset.card_filter, Fin.sum_univ_three]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

/-- Example 2 (Letter of 24 Aug 1654, pp. 407–410):
Under the feigned condition (computed either combinatorially or by Pascal's recursive method),
the shares for `(1, 2, 2)` are `16/27`, `5.5/27 = 11/54`, and `5.5/27 = 11/54`. -/
theorem example_three_players_feigned_shares :
    feignedShare 3 ![1, 2, 2] 0 = 16 / 27 ∧
    feignedShare 3 ![1, 2, 2] 1 = 11 / 54 ∧
    feignedShare 3 ![1, 2, 2] 2 = 11 / 54 ∧
    feignedRec 3 ![1, 2, 2] 0 = 16 / 27 ∧
    feignedRec 3 ![1, 2, 2] 1 = 11 / 54 ∧
    feignedRec 3 ![1, 2, 2] 2 = 11 / 54 := by
  have h0 : feignedRec 3 ![1, 2, 2] 0 = 16 / 27 := by
    simp only [feignedRec, Fin.sum_univ_three, decPlayer_vec3_0, decPlayer_vec3_1, decPlayer_vec3_2,
      Nat.reduceSub, zeroSet_card_vec3]
    norm_num
  have hs0 : feignedShare 3 ![1, 2, 2] 0 = 16 / 27 := by
    rw [← feignedRec_eq_feignedShare (by omega)]
    exact h0
  have h12 : feignedShare 3 ![1, 2, 2] 1 = feignedShare 3 ![1, 2, 2] 2 :=
    feignedShare_eq_of_deficit_eq 3 ![1, 2, 2] 1 2 rfl
  have hsum : ∑ i : Fin 3, feignedShare 3 ![1, 2, 2] i = 1 :=
    feignedShare_sum_eq_one (by omega) 3 ![1, 2, 2] (by rw [example_three_players_horizon])
  rw [Fin.sum_univ_three, hs0, ← h12] at hsum
  have hs1 : feignedShare 3 ![1, 2, 2] 1 = 11 / 54 := by linarith
  have hs2 : feignedShare 3 ![1, 2, 2] 2 = 11 / 54 := by rw [← h12, hs1]
  refine ⟨hs0, hs1, hs2, h0, ?_, ?_⟩
  · rw [feignedRec_eq_feignedShare (by omega)]; exact hs1
  · rw [feignedRec_eq_feignedShare (by omega)]; exact hs2

/-- Example 2 (Letter of 24 Aug 1654, p. 410):
Under the true/natural stopping condition (computed either by Pascal's universal recursive
method or by first-winner counting), the fair shares for `(1, 2, 2)` are `17/27`, `5/27`,
and `5/27`. -/
theorem example_three_players_natural_shares :
    pascalShare ![1, 2, 2] 0 = 17 / 27 ∧
    pascalShare ![1, 2, 2] 1 = 5 / 27 ∧
    pascalShare ![1, 2, 2] 2 = 5 / 27 ∧
    naturalShare 3 ![1, 2, 2] 0 = 17 / 27 ∧
    naturalShare 3 ![1, 2, 2] 1 = 5 / 27 ∧
    naturalShare 3 ![1, 2, 2] 2 = 5 / 27 := by
  have hr : AllPos ![1, 2, 2] := by
    intro i
    fin_cases i <;> decide
  have hN : decisionHorizon ![1, 2, 2] ≤ 3 := by
    rw [example_three_players_horizon]
  have hc0 : naturalCount 3 ![1, 2, 2] 0 = 17 := by decide
  have hc1 : naturalCount 3 ![1, 2, 2] 1 = 5 := by decide
  have hc2 : naturalCount 3 ![1, 2, 2] 2 = 5 := by decide
  have h0 : naturalShare 3 ![1, 2, 2] 0 = 17 / 27 := by
    unfold naturalShare
    rw [hc0]
    norm_num
  have h1 : naturalShare 3 ![1, 2, 2] 1 = 5 / 27 := by
    unfold naturalShare
    rw [hc1]
    norm_num
  have h2 : naturalShare 3 ![1, 2, 2] 2 = 5 / 27 := by
    unfold naturalShare
    rw [hc2]
    norm_num
  refine ⟨?_, ?_, ?_, h0, h1, h2⟩
  · rw [← naturalShare_eq_pascalShare (by omega) 3 _ hr hN 0]; exact h0
  · rw [← naturalShare_eq_pascalShare (by omega) 3 _ hr hN 1]; exact h1
  · rw [← naturalShare_eq_pascalShare (by omega) 3 _ hr hN 2]; exact h2

/-- **Pascal's Refutation of the Feigned Combinatorial Method for Three Players**
(Letter of 24 Aug 1654, pp. 408–410):
For `(1, 2, 2)`, the feigned combinatorial division `(16/27, 11/54, 11/54)` strictly differs
from the true division `(17/27, 5/27, 5/27)` by `1/27` for player 1 and `-1/54` for players
2 and 3. -/
theorem pascal_refutation_three_players :
    feignedShare 3 ![1, 2, 2] 0 ≠ pascalShare ![1, 2, 2] 0 ∧
    feignedShare 3 ![1, 2, 2] 1 ≠ pascalShare ![1, 2, 2] 1 ∧
    feignedShare 3 ![1, 2, 2] 2 ≠ pascalShare ![1, 2, 2] 2 ∧
    pascalShare ![1, 2, 2] 0 - feignedShare 3 ![1, 2, 2] 0 = 1 / 27 ∧
    feignedShare 3 ![1, 2, 2] 1 - pascalShare ![1, 2, 2] 1 = 1 / 54 := by
  obtain ⟨hf0, hf1, hf2, -, -, -⟩ := example_three_players_feigned_shares
  obtain ⟨hp0, hp1, hp2, -, -, -⟩ := example_three_players_natural_shares
  rw [hf0, hf1, hf2, hp0, hp1, hp2]
  norm_num

/-- Example 3 (Letter of 24 Aug 1654, p. 411):
For three players lacking `(1, 1, 2)` rounds, the decision horizon is `2` and both the natural
stopping condition and the feigned combinatorial condition yield the exact same fair division
`(4/9, 4/9, 1/9)`. -/
theorem example_three_players_112_agreement :
    decisionHorizon ![1, 1, 2] = 2 ∧
    pascalShare ![1, 1, 2] 0 = 4 / 9 ∧
    pascalShare ![1, 1, 2] 1 = 4 / 9 ∧
    pascalShare ![1, 1, 2] 2 = 1 / 9 ∧
    ∀ i : Fin 3, feignedShare 2 ![1, 1, 2] i = pascalShare ![1, 1, 2] i := by
  have hhor : decisionHorizon ![1, 1, 2] = 2 := by decide
  have hall112 : AllPos ![1, 1, 2] := by
    intro i; fin_cases i <;> decide
  have hdec0 : ∀ i : Fin 3, pascalShare (decPlayer ![1, 1, 2] 0) i = if i = 0 then 1 else 0 :=
    pascalShare_of_unique_zero _ 0 (by decide) (by intro k hk; fin_cases k <;> simp_all [decPlayer])
  have hdec1 : ∀ i : Fin 3, pascalShare (decPlayer ![1, 1, 2] 1) i = if i = 1 then 1 else 0 :=
    pascalShare_of_unique_zero _ 1 (by decide) (by intro k hk; fin_cases k <;> simp_all [decPlayer])
  have hall111 : AllPos (decPlayer ![1, 1, 2] 2) := by
    intro i; fin_cases i <;> decide
  have hdec2 : ∀ i : Fin 3, pascalShare (decPlayer ![1, 1, 2] 2) i = 1 / 3 := by
    intro i
    rw [pascalShare_of_allPos _ hall111, Fin.sum_univ_three]
    have h20 : pascalShare (decPlayer (decPlayer ![1, 1, 2] 2) 0) i = if i = 0 then 1 else 0 :=
      pascalShare_of_unique_zero _ 0 (by decide)
        (by intro k hk; fin_cases k <;> simp_all [decPlayer]) i
    have h21 : pascalShare (decPlayer (decPlayer ![1, 1, 2] 2) 1) i = if i = 1 then 1 else 0 :=
      pascalShare_of_unique_zero _ 1 (by decide)
        (by intro k hk; fin_cases k <;> simp_all [decPlayer]) i
    have h22 : pascalShare (decPlayer (decPlayer ![1, 1, 2] 2) 2) i = if i = 2 then 1 else 0 :=
      pascalShare_of_unique_zero _ 2 (by decide)
        (by intro k hk; fin_cases k <;> simp_all [decPlayer]) i
    rw [h20, h21, h22]
    fin_cases i <;> norm_num
  have hp : ∀ i : Fin 3, pascalShare ![1, 1, 2] i =
      ((if i = 0 then (1 : ℚ) else 0) + (if i = 1 then 1 else 0) + 1 / 3) / 3 := by
    intro i
    rw [pascalShare_of_allPos _ hall112, Fin.sum_univ_three, hdec0, hdec1, hdec2]
    norm_num
  have hp0 : pascalShare ![1, 1, 2] 0 = 4 / 9 := by rw [hp 0]; norm_num
  have hp1 : pascalShare ![1, 1, 2] 1 = 4 / 9 := by rw [hp 1]; norm_num
  have hp2 : pascalShare ![1, 1, 2] 2 = 1 / 9 := by rw [hp 2]; norm_num
  refine ⟨hhor, hp0, hp1, hp2, fun i => ?_⟩
  rw [← feignedRec_eq_feignedShare (by omega) 2 ![1, 1, 2] i]
  match i with
  | 0 =>
    rw [hp0]
    simp [feignedRec, Fin.sum_univ_three, decPlayer, zeroSet]
    simp only [Finset.card_filter, Fin.sum_univ_three]
    norm_num
  | 1 =>
    rw [hp1]
    simp [feignedRec, Fin.sum_univ_three, decPlayer, zeroSet]
    simp only [Finset.card_filter, Fin.sum_univ_three]
    norm_num
  | 2 =>
    rw [hp2]
    simp [feignedRec, Fin.sum_univ_three, decPlayer, zeroSet]
    simp only [Finset.card_filter, Fin.sum_univ_three]
    norm_num

/-- Subtle remark on Pascal's closing example `(1, 1, 2)` (Letter of 24 Aug 1654, p. 411):
Although the feigned and natural divisions agree for `(1, 1, 2)`, there do exist `2`-round
outcomes (specifically `ab` and `ba`) in which two players both reach their required wins;
the equality of shares holds by symmetry of players 1 and 2 rather than impossibility of
double wins. -/
theorem example_three_players_112_double_win_exists :
    ∃ ω : Fin 2 → Fin 3, (winners ![1, 1, 2] ω).card = 2 := by
  exact ⟨![0, 1], by decide⟩

end Papers.pascal_fermat_regle_des_partis_1654
