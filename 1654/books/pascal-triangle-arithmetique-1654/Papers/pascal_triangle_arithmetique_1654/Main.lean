/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

public section

/-!
# Traité du triangle arithmétique (Blaise Pascal, 1654)

Faithful Lean 4 formalization of Blaise Pascal's *Traité du triangle arithmétique*
(1654, published 1665), covering:
1. The construction of the Arithmetic Triangle with arbitrary generator `g`, its nineteen
   consequences (*Conséquences 1–19*), and the closed-form *Problème*.
2. *Usage du Triangle Arithmétique pour les Ordres Numériques*.
3. *Usage du Triangle Arithmétique pour les Combinaisons* (*Lemmes 1–4*, *Propositions 1–3*).
4. *Usage du Triangle Arithmétique pour déterminer les Partys* (*Principes 1–2*, *Corollaires 1–2*,
   *Cas 1–7*, *Lemme*, *Problèmes / Propositions 1–4*).
5. *Usage du Triangle Arithmétique pour trouver les puissances des binômes et des apotômes*.
-/

namespace Papers.pascal_triangle_arithmetique_1654

open Finset

/-! ## Section 1: Definitions of the Arithmetic Triangle -/

/-- **Définition** (*Traité du triangle arithmétique*, pp. 446–448):
The value in the cell at 1-indexed parallel rank (row) `p` and perpendicular rank (column) `q`
of the Arithmetic Triangle with generator `g`. Indices `0` serve as empty boundary padding
matching Pascal's remark that cells in the first parallel or perpendicular rank have no
preceding cell in the orthogonal direction. -/
@[expose] def pascalCell (g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | 1, 1 => g
  | 1, q + 2 => pascalCell g 1 (q + 1)
  | p + 2, 1 => pascalCell g (p + 1) 1
  | p + 2, q + 2 => pascalCell g (p + 1) (q + 2) + pascalCell g (p + 2) (q + 1)

/-- **Définition** (*Traité*, pp. 447–448):
The base exponent of the cell at parallel rank `p` and perpendicular rank `q` is `p + q - 1`. -/
@[expose] def baseExponent (p q : ℕ) : ℕ := p + q - 1

/-- **Remarque** (*Traité*, pp. 447–448):
The sum of the parallel and perpendicular rank exponents of any cell exceeds its base exponent
by unity. -/
theorem baseExponent_relation (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p + q = baseExponent p q + 1 := by
  unfold baseExponent
  omega

/-- **Définition** (*Traité*, pp. 447–448):
The `(k + 1)`-th cell of base `b` (for `0 ≤ k < b`), traversing the base from the bottom-left
extremity `(b, 1)` to the top-right extremity `(1, b)` as in Pascal's notation (e.g., `D, B, θ,
    λ`). -/
@[expose] def baseCell (g b k : ℕ) : ℕ := pascalCell g (b - k) (k + 1)

/-- Sum of the first `m` contiguous cells of base `b` starting from the bottom-left extremity. -/
@[expose] def basePrefixSum (g b m : ℕ) : ℕ := ∑ k ∈ Finset.range m, baseCell g b k

/-- Sum of all `b` cells of base `b`. -/
@[expose] def baseSum (g b : ℕ) : ℕ := basePrefixSum g b b

/-- Sum of all cells in parallel rank `p` inside the `n`-th arithmetic triangle
(cells with base exponent at most `n`). -/
@[expose] def parallelRankSum (g n p : ℕ) : ℕ :=
  ∑ q ∈ Finset.Icc 1 (n + 1 - p), pascalCell g p q

/-- Sum of all cells in perpendicular rank `q` inside the `n`-th arithmetic triangle. -/
@[expose] def perpRankSum (g n q : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 (n + 1 - q), pascalCell g p q

/-- **Définition** (*Traité*, p. 455):
The `k`-th cell of the *Dividente* (the diagonal bisecting the right angle), i.e., `(k, k)`. -/
@[expose] def dividenteCell (g k : ℕ) : ℕ := pascalCell g k k

/-- Pascal's defining recurrence rule for every cell other than the generator `(1, 1)`. -/
lemma pascalCell_add_one (g p q : ℕ) (h : 0 < p ∨ 0 < q) :
    pascalCell g (p + 1) (q + 1) = pascalCell g p (q + 1) + pascalCell g (p + 1) q := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' => simp [pascalCell]
  | succ p' =>
    cases q with
    | zero => simp [pascalCell]
    | succ q' => simp [pascalCell]

/-- Scaling by the generator (*Traité*, p. 448): every cell in the triangle with generator `g`
equals `g` times the corresponding cell in the unit triangle. -/
theorem pascalCell_scale (g p q : ℕ) : pascalCell g p q = g * pascalCell 1 p q := by
  induction p generalizing q with
  | zero => simp [pascalCell]
  | succ p ihp =>
    induction q with
    | zero => simp [pascalCell]
    | succ q ihq =>
      by_cases h : 0 < p ∨ 0 < q
      · rw [pascalCell_add_one g p q h, pascalCell_add_one 1 p q h, ihp, ihq, mul_add]
      · have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp hq
        simp [pascalCell]

/-! ## Section 2: The Nineteen Consequences and the Closed-Form Problem -/

/-- **Conséquence première** (parallel rank, *Traité*, pp. 448–449):
Every cell in the first parallel rank equals the generator `g`. -/
theorem consequence_1_parallel (g q : ℕ) (hq : 1 ≤ q) : pascalCell g 1 q = g := by
  induction q with
  | zero => omega
  | succ q' ih =>
    cases q' with
    | zero => simp [pascalCell]
    | succ q'' => simp [pascalCell, ih (by omega)]

/-- **Conséquence première** (perpendicular rank, *Traité*, pp. 448–449):
Every cell in the first perpendicular rank equals the generator `g`. -/
theorem consequence_1_perp (g p : ℕ) (hp : 1 ≤ p) : pascalCell g p 1 = g := by
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero => simp [pascalCell]
    | succ p'' => simp [pascalCell, ih (by omega)]

/-- **Conséquence seconde** (*Traité*, pp. 449–450):
Every cell equals the sum of all cells in the preceding parallel rank from the first
perpendicular rank up to its own perpendicular rank inclusively. -/
theorem consequence_2 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g (p + 1) q = ∑ j ∈ Finset.Icc 1 q, pascalCell g p j := by
  induction q with
  | zero => omega
  | succ q' ih =>
    cases q' with
    | zero =>
      rw [Finset.Icc_self, Finset.sum_singleton, consequence_1_perp g (p + 1) (by omega),
        consequence_1_perp g p hp]
    | succ q'' =>
      rw [Finset.sum_Icc_succ_top (by omega), pascalCell_add_one g p (q'' + 1) (by omega),
        ih (by omega), add_comm]

/-- **Conséquence troisiesme** (*Traité*, p. 450):
Every cell equals the sum of all cells in the preceding perpendicular rank from the first
parallel rank up to its own parallel rank inclusively. -/
theorem consequence_3 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p (q + 1) = ∑ i ∈ Finset.Icc 1 p, pascalCell g i q := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp [consequence_1_parallel g (q + 1) (by omega), consequence_1_parallel g q hq]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, pascalCell_add_one g k q (by omega)]

/-- **Conséquence quatriesme** (additive form with *Advertissement*, *Traité*, pp. 450–451):
Every cell equals the generator plus the sum of all cells strictly between its parallel rank
and its perpendicular rank. -/
theorem consequence_4 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p q = g + ∑ i ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 q, pascalCell g i j := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp [consequence_1_parallel g q hq]
  | succ p hp ih =>
    have hIcc : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by
      ext x
      simp
    rw [consequence_2 g p q hp hq, hIcc, Finset.sum_Ico_succ_top hq,
      Finset.sum_Ico_succ_top hp, ← add_assoc, ← ih, add_comm]

/-- **Conséquence quatriesme** (subtraction form, *Traité*, pp. 450–451):
Every cell diminished by the generator equals the sum of all cells strictly between its
parallel rank and its perpendicular rank. -/
theorem consequence_4_sub (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p q - g = ∑ i ∈ Finset.Ico 1 p, ∑ j ∈ Finset.Ico 1 q, pascalCell g i j := by
  rw [consequence_4 g p q hp hq, Nat.add_sub_cancel_left]

/-- **Conséquence cinquiesme** (*Traité*, pp. 451–452):
Every cell equals its reciprocal cell across the diagonal. -/
theorem consequence_5 (g p q : ℕ) : pascalCell g p q = pascalCell g q p := by
  suffices h : ∀ n p q, p + q = n → pascalCell g p q = pascalCell g q p from h (p + q) p q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hne
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' => simp [pascalCell]
    | succ p' =>
      cases q with
      | zero => simp [pascalCell]
      | succ q' =>
        by_cases h0 : p' = 0 ∧ q' = 0
        · rcases h0 with ⟨rfl, rfl⟩
          rfl
        · have hpos1 : 0 < p' ∨ 0 < q' := by omega
          have hpos2 : 0 < q' ∨ 0 < p' := by omega
          rw [pascalCell_add_one g p' q' hpos1, pascalCell_add_one g q' p' hpos2]
          rw [ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl]
          rw [ih (p' + 1 + q') (by omega) (p' + 1) q' rfl]
          exact Nat.add_comm _ _

/-- **Conséquence sixiesme** (*Traité*, p. 452):
A parallel rank and a perpendicular rank having the same exponent in the `n`-th triangle
have identical cells and equal sums. -/
theorem consequence_6 (g n r : ℕ) :
    parallelRankSum g n r = perpRankSum g n r := by
  unfold parallelRankSum perpRankSum
  refine Finset.sum_congr rfl fun k _ => consequence_5 g r k

/-- Symmetry of cells along any base `b`: equidistant cells from the two extremities are equal. -/
lemma baseCell_symm (g b k : ℕ) (hk : k < b) :
    baseCell g b k = baseCell g b (b - 1 - k) := by
  unfold baseCell
  have h1 : b - (b - 1 - k) = k + 1 := by omega
  have h2 : b - 1 - k + 1 = b - k := by omega
  rw [h1, h2, consequence_5]

/-- **Conséquence dixiesme** (*Traité*, pp. 454–455):
The sum of the first `m` contiguous cells of base `b + 1` equals the sum of the first `m`
cells of base `b` plus the sum of the first `m - 1` cells of base `b`. -/
theorem consequence_10 (g b m : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    basePrefixSum g (b + 1) m = basePrefixSum g b m + basePrefixSum g b (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [basePrefixSum, Nat.zero_add, Nat.sub_self, Finset.sum_range_one,
        Finset.sum_range_zero, add_zero, baseCell, Nat.sub_zero]
      rw [consequence_1_perp g (b + 1) (by omega), consequence_1_perp g b hb]
    | succ m' =>
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      have hstep : baseCell g (b + 1) (m' + 1) = baseCell g b (m' + 1) + baseCell g b m' := by
        unfold baseCell
        have hsub1 : b + 1 - (m' + 1) = b - m' := by omega
        rw [hsub1]
        cases h : b - m' with
        | zero =>
          have hsub2 : b - (m' + 1) = 0 := by omega
          rw [hsub2]
          simp [pascalCell]
        | succ d =>
          have hsub2 : b - (m' + 1) = d := by omega
          rw [hsub2]
          exact pascalCell_add_one g d (m' + 1) (by omega)
      have h1 : basePrefixSum g (b + 1) (m' + 1 + 1) =
          basePrefixSum g (b + 1) (m' + 1) + baseCell g (b + 1) (m' + 1) :=
        Finset.sum_range_succ _ _
      have h2 : basePrefixSum g b (m' + 1 + 1) =
          basePrefixSum g b (m' + 1) + baseCell g b (m' + 1) :=
        Finset.sum_range_succ _ _
      have h3 : basePrefixSum g b (m' + 1) =
          basePrefixSum g b m' + baseCell g b m' :=
        Finset.sum_range_succ _ _
      rw [h1, h2, ih', hstep]
      omega

/-- **Conséquence septiesme** (*Traité*, pp. 452–453):
The sum of the cells of each base is double the sum of the cells of the preceding base. -/
theorem consequence_7 (g b : ℕ) (hb : 1 ≤ b) :
    baseSum g (b + 1) = 2 * baseSum g b := by
  unfold baseSum
  rw [consequence_10 g b (b + 1) hb (by omega)]
  have h : basePrefixSum g b (b + 1) = basePrefixSum g b b := by
    unfold basePrefixSum
    rw [Finset.sum_range_succ]
    simp [baseCell, pascalCell]
  rw [h, Nat.add_sub_cancel]
  ring

/-- **Conséquence huictiesme** (with *Advertissement*, *Traité*, pp. 453–454):
The sum of the cells of base `b` is the `b`-th term of the doubling progression starting at
the generator `g`, namely `g * 2 ^ (b - 1)`. -/
theorem consequence_8 (g b : ℕ) (hb : 1 ≤ b) :
    baseSum g b = g * 2 ^ (b - 1) := by
  induction b, hb using Nat.le_induction with
  | base =>
    simp [baseSum, basePrefixSum, baseCell, pascalCell]
  | succ k hk ih =>
    rw [consequence_7 g k hk, ih]
    have h : k + 1 - 1 = k - 1 + 1 := by omega
    rw [h, pow_succ]
    ring

/-- **Conséquence neufviesme** (additive form with *Advertissement*, *Traité*, p. 454):
The sum of base `b` equals the generator plus the sum of all preceding bases. -/
theorem consequence_9 (g b : ℕ) (hb : 1 ≤ b) :
    baseSum g b = g + ∑ k ∈ Finset.Ico 1 b, baseSum g k := by
  induction b, hb using Nat.le_induction with
  | base =>
    simp [consequence_8]
  | succ k hk ih =>
    rw [consequence_7 g k hk, Finset.sum_Ico_succ_top hk]
    omega

/-- **Conséquence neufviesme** (subtraction form, *Traité*, p. 454):
Each base diminished by the generator equals the sum of all preceding bases. -/
theorem consequence_9_sub (g b : ℕ) (hb : 1 ≤ b) :
    baseSum g b - g = ∑ k ∈ Finset.Ico 1 b, baseSum g k := by
  rw [consequence_9 g b hb, Nat.add_sub_cancel_left]

/-- **Conséquence onziesme** (parallel predecessor, *Traité*, p. 455):
Every cell of the Dividente is double the cell preceding it in its parallel rank. -/
theorem consequence_11_parallel (g k : ℕ) (hk : 1 ≤ k) :
    dividenteCell g (k + 1) = 2 * pascalCell g (k + 1) k := by
  unfold dividenteCell
  rw [pascalCell_add_one g k k (Or.inl hk), consequence_5 g k (k + 1), two_mul]

/-- **Conséquence onziesme** (perpendicular predecessor, *Traité*, p. 455):
Every cell of the Dividente is double the cell preceding it in its perpendicular rank. -/
theorem consequence_11_perp (g k : ℕ) (hk : 1 ≤ k) :
    dividenteCell g (k + 1) = 2 * pascalCell g k (k + 1) := by
  rw [consequence_11_parallel g k hk, consequence_5]

/-- Positivity of cells when the generator is positive. -/
lemma pascalCell_pos (g p q : ℕ) (hg : 0 < g) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    0 < pascalCell g p q := by
  rw [consequence_4 g p q hp hq]
  omega

/-- Helper for **Conséquence douziesme** (Pascal's *Second Lemme*, *Traité*, pp. 456–457):
If the contiguous-cell proportion holds throughout base `b`, it holds throughout base `b + 1`. -/
lemma consequence_12_step (g b : ℕ) (hb : 2 ≤ b)
    (ih : ∀ p q, 1 ≤ p → 1 ≤ q → p + q = b →
      pascalCell g p (q + 1) * q = pascalCell g (p + 1) q * p) :
    ∀ p q, 1 ≤ p → 1 ≤ q → p + q = b + 1 →
      pascalCell g p (q + 1) * q = pascalCell g (p + 1) q * p := by
  intro p q hp hq hpq
  by_cases hp1 : p = 1
  · subst hp1
    rw [consequence_1_parallel g (q + 1) (by omega), consequence_2 g 1 q (le_refl 1) hq, mul_one]
    have hsum : ∑ j ∈ Finset.Icc 1 q, pascalCell g 1 j = ∑ _j ∈ Finset.Icc 1 q, g :=
      Finset.sum_congr rfl fun j hj => consequence_1_parallel g j (Finset.mem_Icc.mp hj).1
    rw [hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : q + 1 - 1 = q := by omega
    rw [this, mul_comm]
  by_cases hq1 : q = 1
  · subst hq1
    rw [consequence_1_perp g (p + 1) (by omega), consequence_3 g p 1 hp (le_refl 1), mul_one]
    have hsum : ∑ i ∈ Finset.Icc 1 p, pascalCell g i 1 = ∑ _i ∈ Finset.Icc 1 p, g :=
      Finset.sum_congr rfl fun i hi => consequence_1_perp g i (Finset.mem_Icc.mp hi).1
    rw [hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : p + 1 - 1 = p := by omega
    rw [this, mul_comm]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 := ih p' (q' + 1) (by omega) (by omega) (by omega)
  have h2 := ih (p' + 1) q' (by omega) (by omega) (by omega)
  have h3 := pascalCell_add_one g p' (q' + 1) (Or.inl (by omega))
  have h4 := pascalCell_add_one g (p' + 1) q' (Or.inl (by omega))
  calc pascalCell g (p' + 1) (q' + 1 + 1) * (q' + 1)
      = (pascalCell g p' (q' + 1 + 1) + pascalCell g (p' + 1) (q' + 1)) * (q' + 1) := by rw [h3]
    _ = pascalCell g p' (q' + 1 + 1) * (q' + 1) + pascalCell g (p' + 1) (q' + 1) * (q' + 1)
        := by ring
    _ = pascalCell g (p' + 1) (q' + 1) * p' + pascalCell g (p' + 1) (q' + 1) * (q' + 1)
        := by rw [h1]
    _ = pascalCell g (p' + 1) (q' + 1) * (p' + 1) + pascalCell g (p' + 1) (q' + 1) * q' := by ring
    _ = pascalCell g (p' + 1) (q' + 1) * (p' + 1) + pascalCell g (p' + 1 + 1) q' * (p' + 1)
        := by rw [h2]
    _ = (pascalCell g (p' + 1) (q' + 1) + pascalCell g (p' + 1 + 1) q') * (p' + 1) := by ring
    _ = pascalCell g (p' + 1 + 1) (q' + 1) * (p' + 1) := by rw [← h4]

/-- **Conséquence douziesme** (*Traité*, pp. 455–457):
For any two contiguous cells `(p, q + 1)` (upper) and `(p + 1, q)` (lower) in the same base,
the upper is to the lower as `p` (number of cells from the upper to the top of the base) is to
`q` (number of cells from the lower to the bottom of the base). -/
theorem consequence_12 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p (q + 1) * q = pascalCell g (p + 1) q * p := by
  have h : ∀ b, 2 ≤ b → ∀ p q, 1 ≤ p → 1 ≤ q → p + q = b →
      pascalCell g p (q + 1) * q = pascalCell g (p + 1) q * p := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      intro p q hp hq hpq
      have hp1 : p = 1 := by omega
      have hq1 : q = 1 := by omega
      subst hp1 hq1
      rw [consequence_1_parallel g (1 + 1) (by omega), consequence_1_perp g (1 + 1) (by omega)]
    | succ b hb ih =>
      exact consequence_12_step g b hb ih
  exact h (p + q) (by omega) p q hp hq rfl

/-- **Conséquence douziesme** (rational proportion form, *Traité*, pp. 455–457). -/
theorem consequence_12_rat (g p q : ℕ) (hg : 0 < g) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (pascalCell g p (q + 1) : ℚ) / (pascalCell g (p + 1) q : ℚ) = (p : ℚ) / (q : ℚ) := by
  have hpos : 0 < pascalCell g (p + 1) q := pascalCell_pos g (p + 1) q hg (by omega) hq
  have h1 : (pascalCell g (p + 1) q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff h1 h2, mul_comm (p : ℚ)]
  exact_mod_cast consequence_12 g p q hp hq

/-- **Conséquence treiziesme** (*Traité*, pp. 457–458):
For two contiguous cells in the same perpendicular rank, the lower is to the upper as the
base exponent of the upper is to the parallel rank exponent of the upper. -/
theorem consequence_13 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g (p + 1) q * p = pascalCell g p q * baseExponent p q := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  cases q' with
  | zero =>
    simp [baseExponent, consequence_1_perp g (p + 1) (by omega), consequence_1_perp g p hp]
  | succ q'' =>
    have hrec := pascalCell_add_one g p (q'' + 1) (Or.inl (by omega))
    have h12 := consequence_12 g p (q'' + 1) hp (by omega)
    have hbe : baseExponent p (q'' + 1 + 1) = p + (q'' + 1) := by
      unfold baseExponent
      omega
    rw [hrec, hbe, add_mul, ← h12, ← mul_add]

/-- **Conséquence quatorziesme** (*Traité*, p. 458):
For two contiguous cells in the same parallel rank, the larger is to its predecessor as the
base exponent of the predecessor is to the perpendicular rank exponent of the predecessor. -/
theorem consequence_14 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p (q + 1) * q = pascalCell g p q * baseExponent p q := by
  rw [consequence_5 g p (q + 1), consequence_5 g p q, consequence_13 g q p hq hp]
  simp only [baseExponent, add_comm]

/-- **Conséquence quinziesme** (*Traité*, p. 459):
In the `n`-th triangle, the sum of cells of parallel rank `p` is to the last cell of that rank
as the exponent `n` of the triangle is to the rank exponent `p`. -/
theorem consequence_15 (g n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    parallelRankSum g n p * p = pascalCell g p (n + 1 - p) * n := by
  have hq : 1 ≤ n + 1 - p := by omega
  have hsum : parallelRankSum g n p = pascalCell g (p + 1) (n + 1 - p) := by
    unfold parallelRankSum
    exact (consequence_2 g p (n + 1 - p) hp hq).symm
  have hbe : baseExponent p (n + 1 - p) = n := by
    unfold baseExponent
    omega
  rw [hsum, consequence_13 g p (n + 1 - p) hp hq, hbe]

/-- **Conséquence seiziesme** (with *Advertissement*, *Traité*, pp. 459–460):
In the `n`-th triangle, parallel rank `p` is to the next lower parallel rank `p + 1` as
`p + 1` is to `n - p` (the number of cells in rank `p + 1`). -/
theorem consequence_16 (g n p : ℕ) (hp : 1 ≤ p) (hpn : p < n) :
    parallelRankSum g n p * (n - p) = parallelRankSum g n (p + 1) * (p + 1) := by
  unfold parallelRankSum
  have h1 : n + 1 - p = n - p + 1 := by omega
  have h2 : n + 1 - (p + 1) = n - p := by omega
  rw [h1, h2, ← consequence_2 g p (n - p + 1) hp (by omega),
    ← consequence_2 g (p + 1) (n - p) (by omega) (by omega)]
  exact consequence_12 g (p + 1) (n - p) (by omega) (by omega)

/-- **Conséquence dix-septiesme** (*Traité*, p. 460):
Any cell `(p, q)` together with all preceding cells of its perpendicular rank is to the same
cell together with all preceding cells of its parallel rank as `p` is to `q`. -/
theorem consequence_17 (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ i ∈ Finset.Icc 1 p, pascalCell g i q) * q =
      (∑ j ∈ Finset.Icc 1 q, pascalCell g p j) * p := by
  rw [← consequence_3 g p q hp hq, ← consequence_2 g p q hp hq]
  exact consequence_12 g p q hp hq

/-- **Conséquence dix-huictiesme** (with *Advertissement*, *Traité*, p. 461):
In the `n`-th triangle, two parallel ranks `p` and `n + 1 - p` equidistant from the ends
are to one another as the numbers of their cells (reciprocally as their exponents). -/
theorem consequence_18 (g n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    parallelRankSum g n p * p = parallelRankSum g n (n + 1 - p) * (n + 1 - p) := by
  rw [consequence_15 g n p hp hpn, consequence_15 g n (n + 1 - p) (by omega) (by omega)]
  have h : n + 1 - (n + 1 - p) = p := by omega
  rw [h, consequence_5]

/-- **Conséquence dernière (Conséquence dix-neufviesme)** (*Traité*, pp. 461–462):
For two contiguous cells of the Dividente, the lower is to four times the upper as the base
exponent `2k - 1` of the upper is to `2k`. -/
theorem consequence_19 (g k : ℕ) (hk : 1 ≤ k) :
    dividenteCell g (k + 1) * (2 * k) = 4 * dividenteCell g k * baseExponent k k := by
  rw [consequence_11_parallel g k hk]
  have h13 := consequence_13 g k k hk hk
  unfold dividenteCell
  calc
    2 * pascalCell g (k + 1) k * (2 * k)
      = 4 * (pascalCell g (k + 1) k * k) := by ring
    _ = 4 * (pascalCell g k k * baseExponent k k) := by rw [h13]
    _ = 4 * pascalCell g k k * baseExponent k k := by ring

/-- **Problème** (multiplicative form with *Advertissement*, *Traité*, pp. 462–464):
`(q - 1)!` times the cell `(p, q)` equals `g` times the rising product
`p * (p + 1) * ... * (p + q - 2)`. -/
theorem problem_closed_form_mul (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (q - 1).factorial * pascalCell g p q = g * ∏ i ∈ Finset.range (q - 1), (p + i) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp [consequence_1_perp g p hp]
  | succ m ih =>
    have hbe : baseExponent p (m + 1) = p + m := by
      unfold baseExponent
      omega
    calc
      (m + 1).factorial * pascalCell g p (m + 2)
          = m.factorial * (pascalCell g p (m + 2) * (m + 1)) := by
              rw [Nat.factorial_succ]
              ring
      _ = m.factorial * (pascalCell g p (m + 1) * baseExponent p (m + 1)) := by
              rw [consequence_14 g p (m + 1) hp (by omega)]
      _ = (m.factorial * pascalCell g p (m + 1)) * (p + m) := by
              rw [hbe]
              ring
      _ = (g * ∏ i ∈ Finset.range m, (p + i)) * (p + m) := by
              rw [ih (by omega)]
      _ = g * ∏ i ∈ Finset.range (m + 1), (p + i) := by
              rw [Finset.prod_range_succ]
              ring

/-- **Problème** (quotient form with *Advertissement*, *Traité*, pp. 462–464):
Direct closed-form computation of the cell `(p, q)` without constructing the triangle. -/
theorem problem_closed_form (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p q =
      g * ((∏ i ∈ Finset.range (q - 1), (p + i)) / (q - 1).factorial) := by
  have h := problem_closed_form_mul 1 p q hp hq
  rw [one_mul] at h
  rw [pascalCell_scale g p q, ← h, Nat.mul_div_cancel_left _ (Nat.factorial_pos (q - 1))]

/-- Identification of the Arithmetic Triangle cells with binomial coefficients:
`pascalCell g p q = g * Nat.choose (p + q - 2) (p - 1)`. -/
theorem pascalCell_eq_choose (g p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell g p q = g * Nat.choose (p + q - 2) (p - 1) := by
  induction p generalizing q with
  | zero => omega
  | succ p' ihp =>
    cases p' with
    | zero =>
      rw [consequence_1_parallel g q hq]
      simp
    | succ p'' =>
      induction q with
      | zero => omega
      | succ q' ihq =>
        cases q' with
        | zero =>
          rw [consequence_1_perp g (p'' + 2) (by omega)]
          have h1 : p'' + 2 + 1 - 2 = p'' + 1 := by omega
          have h2 : p'' + 2 - 1 = p'' + 1 := by omega
          rw [h1, h2, Nat.choose_self, mul_one]
        | succ q'' =>
          rw [pascalCell_add_one g (p'' + 1) (q'' + 1) (by omega)]
          rw [ihp (q'' + 2) (by omega) (by omega)]
          rw [ihq (by omega)]
          have h1 : p'' + 1 + (q'' + 2) - 2 = p'' + q'' + 1 := by omega
          have h2 : p'' + 2 + (q'' + 1) - 2 = p'' + q'' + 1 := by omega
          have h3 : p'' + 2 + (q'' + 2) - 2 = p'' + q'' + 2 := by omega
          have h4 : p'' + 1 - 1 = p'' := by omega
          have h5 : p'' + 2 - 1 = p'' + 1 := by omega
          rw [h1, h2, h3, h4, h5, ← mul_add, ← Nat.choose_succ_succ]

/-! ## Section 3: Usage pour les Ordres Numériques -/

/-- **Définition** (*Usage pour les Ordres Numériques*, pp. 465–467):
The `r`-th number (root `r`) of numerical order `k`:
order `1` consists of units (`1, 1, 1, ...`), and each subsequent order is formed by summing
the first `r` numbers of the preceding order. -/
@[expose] def numericOrder : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | 1, _ + 1 => 1
  | k + 2, r + 1 => ∑ j ∈ Finset.Icc 1 (r + 1), numericOrder (k + 1) j

/-- **Théorème des Ordres Numériques** (*Usage pour les Ordres Numériques*, pp. 467–468):
The `r`-th number of order `k` equals the cell at parallel rank `k` and perpendicular rank `r`
in the unit Arithmetic Triangle. -/
theorem numericOrder_eq_pascalCell (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    numericOrder k r = pascalCell 1 k r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        rw [numericOrder, consequence_1_parallel 1 (r + 1) (by omega)]
    | succ k =>
      cases r with
      | zero => omega
      | succ r =>
        rw [numericOrder, consequence_2 1 (k + 1) (r + 1) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact ih j (by omega) hj.1

/-- Numbers of the first order (*unités*, p. 465): `1, 1, 1, ...`. -/
theorem numericOrder_one (r : ℕ) (hr : 1 ≤ r) : numericOrder 1 r = 1 := by
  cases r with
  | zero => omega
  | succ _ => rfl

/-- Numbers of the second order (*naturels*, p. 465): `1, 2, 3, ...`. -/
theorem numericOrder_two (r : ℕ) (hr : 1 ≤ r) : numericOrder 2 r = r := by
  rw [numericOrder_eq_pascalCell 2 r (by omega) hr, consequence_5 1 2 r]
  have h := problem_closed_form_mul 1 r 2 hr (by omega)
  simpa using h

/-- Numbers of the third order (*triangulaires*, p. 465): `1, 3, 6, 10, ...`. -/
theorem numericOrder_three (r : ℕ) (hr : 1 ≤ r) : 2 * numericOrder 3 r = r * (r + 1) := by
  rw [numericOrder_eq_pascalCell 3 r (by omega) hr, consequence_5]
  have h := problem_closed_form_mul 1 r 3 hr (by omega)
  simp only [Nat.add_one_sub_one, Nat.factorial_two, prod_range_succ, range_one, prod_singleton,
      add_zero, one_mul] at h
  exact h

/-- Numbers of the fourth order (*pyramidaux*, p. 466): `1, 4, 10, 20, 35, ...`. -/
theorem numericOrder_four (r : ℕ) (hr : 1 ≤ r) :
    6 * numericOrder 4 r = r * (r + 1) * (r + 2) := by
  rw [numericOrder_eq_pascalCell 4 r (by omega) hr, consequence_5]
  have h := problem_closed_form_mul 1 r 4 hr (by omega)
  have h3 : Nat.factorial 3 = 6 := by decide
  simpa [Finset.prod_range_succ, h3] using h

/-! ## Section 4: Usage pour les Combinaisons -/

/-- **Définition** (*Usage pour les Combinaisons*, pp. 469–470):
The number of unordered combinations without repetition of `k` distinct objects chosen from `n`
objects, formalized canonically as the cardinality of `k`-element subsets of `Fin n`. -/
@[expose] def combCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).card

/-- Connection between `combCount` and `Nat.choose`. -/
theorem combCount_eq_choose (k n : ℕ) : combCount k n = Nat.choose n k := by
  unfold combCount
  rw [Finset.card_powersetCard, Finset.card_fin]

/-- **Lemme 1** (*Usage pour les Combinaisons*, p. 471):
A number does not combine in a smaller number. -/
theorem comb_lemma_1 (k n : ℕ) (h : n < k) : combCount k n = 0 := by
  rw [combCount_eq_choose, Nat.choose_eq_zero_of_lt h]

/-- **Lemme 2** (*Usage pour les Combinaisons*, p. 471):
Any number combines once in its equal. -/
theorem comb_lemma_2 (n : ℕ) : combCount n n = 1 := by
  rw [combCount_eq_choose, Nat.choose_self]

/-- **Lemme 3** (*Usage pour les Combinaisons*, p. 471):
Unity combines in any number `n` as many times as it contains units. -/
theorem comb_lemma_3 (n : ℕ) : combCount 1 n = n := by
  rw [combCount_eq_choose, Nat.choose_one_right]

/-- **Lemme 4** (*Usage pour les Combinaisons*, pp. 471–474):
The combinations of `k` in `n` plus the combinations of `k + 1` in `n` equal the combinations
of `k + 1` in `n + 1`. -/
theorem comb_lemma_4 (k n : ℕ) :
    combCount k n + combCount (k + 1) n = combCount (k + 1) (n + 1) := by
  rw [combCount_eq_choose, combCount_eq_choose, combCount_eq_choose, Nat.choose_succ_succ']

/-- Sum of all nonempty combinations in `n` objects (*Usage pour les Combinaisons*, pp. 470–471):
equals `2 ^ n - 1` (e.g., `4 + 6 + 4 + 1 = 15` for `n = 4`). -/
theorem comb_total_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, combCount k n = 2 ^ n - 1 := by
  simp_rw [combCount_eq_choose]
  have h := Nat.sum_range_choose n
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), Nat.choose_zero_right] at h
  omega

/-- **Proposition 1** (*Usage pour les Combinaisons*, pp. 474–476):
In the `n`-th unit arithmetic triangle, the sum of the cells of parallel rank `k` equals the
number of combinations of `k` in `n`. -/
theorem comb_prop_1 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    parallelRankSum 1 n k = combCount k n := by
  unfold parallelRankSum
  rw [← consequence_2 1 k (n + 1 - k) hk (by omega),
      pascalCell_eq_choose 1 (k + 1) (n + 1 - k) (by omega) (by omega),
      combCount_eq_choose, one_mul]
  have h1 : k + 1 + (n + 1 - k) - 2 = n := by omega
  have h2 : k + 1 - 1 = k := by omega
  rw [h1, h2]

/-- **Proposition 2** (*Usage pour les Combinaisons*, p. 476):
The number of any cell `(p, q)` equals the number of combinations of `p - 1` in
`baseExponent p q - 1`. -/
theorem comb_prop_2 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pascalCell 1 p q = combCount (p - 1) (baseExponent p q - 1) := by
  rw [pascalCell_eq_choose 1 p q hp hq, combCount_eq_choose, one_mul]
  unfold baseExponent
  rfl

/-- **Problème 1 — Proposition 3** (*Usage pour les Combinaisons*, pp. 476–477):
Two methods to compute the combinations of `k` in `n` via the Arithmetic Triangle:
(1) the sum of the `k`-th parallel rank of the `n`-th triangle, or
(2) the `(k + 1)`-th cell of the `(n + 1)`-th base. -/
theorem comb_prop_3 (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    combCount k n = parallelRankSum 1 n k ∧
      combCount k n = pascalCell 1 (k + 1) (n + 1 - k) := by
  refine ⟨(comb_prop_1 n k hk hkn).symm, ?_⟩
  rw [← comb_prop_1 n k hk hkn, consequence_2 1 k (n + 1 - k) hk (by omega)]
  rfl

/-! ## Section 5: Usage pour les Partys (Problem of Points) -/

/-- **Corollaire premier** (*Usage pour les Partys*, pp. 479–480):
Fair division (*le Party*) for a single fair game of pure chance where player 1 receives `win`
on victory and `loss` on defeat: player 1 takes the assured portion `loss` plus half the
excess `win - loss`. -/
@[expose] def fairSingleGame (win loss : ℚ) : ℚ := loss + (win - loss) / 2

/-- **Premier principe** (*Usage pour les Partys*, pp. 478–479):
An assured sum belonging to a player in both win and loss is taken whole without division. -/
theorem party_principle_1 (a : ℚ) : fairSingleGame a a = a := by
  unfold fairSingleGame
  ring

/-- **Second principe** (*Usage pour les Partys*, p. 479):
A sum going wholly to the winner of a fair game is divided in half. -/
theorem party_principle_2 (s : ℚ) : fairSingleGame s 0 = s / 2 := by
  unfold fairSingleGame
  ring

/-- **Corollaire second** (*Usage pour les Partys*, pp. 480–481):
The fair share equals half the sum of the win and loss outcomes. -/
theorem party_corollary_2 (win loss : ℚ) : fairSingleGame win loss = (win + loss) / 2 := by
  unfold fairSingleGame
  ring

/-- **Lemme** (*Usage pour les Partys*, pp. 486–487):
If win and loss shares are expressed as fractions `a / d` and `b / d` with common denominator
`d`, the fair share is `(a + b) / (2 * d)`. -/
theorem party_fraction_lemma (a b d : ℚ) (hd : d ≠ 0) :
    fairSingleGame (a / d) (b / d) = (a + b) / (2 * d) := by
  rw [party_corollary_2]
  field_simp [hd]

/-- **Méthode récursive des Partys** (*Usage pour les Partys*, pp. 481–485):
Fraction of the total pot belonging to player 1 when player 1 needs `r` more games and player 2
needs `s` more games to win the match. -/
@[expose] def partyShare : ℕ → ℕ → ℚ
  | 0, 0 => 1 / 2
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | r + 1, s + 1 => fairSingleGame (partyShare r (s + 1)) (partyShare (r + 1) s)

/-- Zero-sum symmetry: the fair shares of the two players always sum to the entire pot `1`. -/
theorem partyShare_add_symm (r s : ℕ) : partyShare r s + partyShare s r = 1 := by
  suffices ∀ n r s, r + s = n → partyShare r s + partyShare s r = 1 from
    this (r + s) r s rfl
  intro n
  induction n with
  | zero =>
    intro r s h
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr
    subst hs
    simp only [partyShare]
    norm_num
  | succ n ih =>
    intro r s h
    cases r with
    | zero =>
      cases s with
      | zero => omega
      | succ s' => simp [partyShare]
    | succ r' =>
      cases s with
      | zero => simp [partyShare]
      | succ s' =>
        simp only [partyShare, party_corollary_2]
        have h1 := ih r' (s' + 1) (by omega)
        have h2 := ih (r' + 1) s' (by omega)
        linarith

/-- **Premier cas** (*Usage pour les Partys*, p. 482):
If player 1 needs no games and player 2 still needs at least one, player 1 takes the entire pot. -/
theorem party_case_1 (s : ℕ) (hs : 1 ≤ s) : partyShare 0 s = 1 := by
  cases s with
  | zero => omega
  | succ _ => simp [partyShare]

/-- **Second cas** (*Usage pour les Partys*, pp. 482–483):
When both players need the same number of games, each takes half the pot. -/
theorem party_case_2 (r : ℕ) : partyShare r r = 1 / 2 := by
  have h := partyShare_add_symm r r
  linarith

/-- **Troisiesme cas** (*Usage pour les Partys*, pp. 483–484): `1` game vs `2` games gives `3/4`. -/
theorem party_case_3 : partyShare 1 2 = 3 / 4 := by
  have h11 : partyShare 1 1 = 1 / 2 := party_case_2 1
  simp only [partyShare, fairSingleGame, h11]
  norm_num

/-- **Quatriesme cas** (*Usage pour les Partys*, p. 484): `1` game vs `3` games gives `7/8`. -/
theorem party_case_4 : partyShare 1 3 = 7 / 8 := by
  simp only [partyShare, fairSingleGame]
  norm_num

/-- **Cinquiesme cas** (*Usage pour les Partys*,
    pp. 484–485): `1` game vs `4` games gives `15/16`. -/
theorem party_case_5 : partyShare 1 4 = 15 / 16 := by
  simp only [partyShare, fairSingleGame]
  norm_num

/-- **Sixiesme cas** (generalized `1` vs `s`, *Usage pour les Partys*, p. 485):
When player 1 needs `1` game and player 2 needs `s ≥ 1` games, player 1's share is `1 - 1 / 2^s`. -/
theorem party_case_6 (s : ℕ) (hs : 1 ≤ s) : partyShare 1 s = 1 - 1 / (2 : ℚ) ^ s := by
  induction s with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      rw [party_case_2 1]
      norm_num
    | succ s'' =>
      simp only [partyShare, party_corollary_2, ih (by omega)]
      field_simp
      ring

/-- **Septiesme cas** (*Usage pour les Partys*, p. 485): `2` games vs `3` games gives `11/16`. -/
theorem party_case_7 : partyShare 2 3 = 11 / 16 := by
  have h22 : partyShare 2 2 = 1 / 2 := party_case_2 2
  simp only [partyShare, h22, fairSingleGame]
  norm_num

/-- Extended form of **Problème 1 / Proposition 1** covering boundary states `r = 0` or `s = 0`
whenever at least one player still needs a game. -/
lemma party_prop_1_aux (r s : ℕ) (h : 0 < r ∨ 0 < s) :
    partyShare r s = (basePrefixSum 1 (r + s) s : ℚ) / (baseSum 1 (r + s) : ℚ) := by
  suffices ∀ n r s, r + s = n → (0 < r ∨ 0 < s) →
      partyShare r s = (basePrefixSum 1 (r + s) s : ℚ) / (baseSum 1 (r + s) : ℚ) from
    this (r + s) r s rfl h
  intro n
  induction n with
  | zero =>
    intro r s hrs h
    omega
  | succ n ih =>
    intro r s hrs h
    cases r with
    | zero =>
      cases s with
      | zero => omega
      | succ s' =>
        simp only [Nat.zero_add, partyShare, baseSum]
        have hpos : (basePrefixSum 1 (s' + 1) (s' + 1) : ℚ) ≠ 0 := by
          have h8 := consequence_8 1 (s' + 1) (by omega)
          unfold baseSum at h8
          rw [h8]
          push_cast
          positivity
        exact (div_self hpos).symm
    | succ r' =>
      cases s with
      | zero =>
        simp [partyShare, basePrefixSum]
      | succ s' =>
        have h1 := ih r' (s' + 1) (by omega) (by omega)
        have h2 := ih (r' + 1) s' (by omega) (by omega)
        simp only [partyShare]
        rw [h1, h2]
        have hsum_eq1 : r' + (s' + 1) = r' + s' + 1 := by omega
        have hsum_eq2 : r' + 1 + s' = r' + s' + 1 := by omega
        have hsum_eq3 : r' + 1 + (s' + 1) = (r' + s' + 1) + 1 := by omega
        rw [hsum_eq1, hsum_eq2, hsum_eq3]
        have hd : (baseSum 1 (r' + s' + 1) : ℚ) ≠ 0 := by
          rw [consequence_8 1 (r' + s' + 1) (by omega)]
          push_cast
          positivity
        rw [party_fraction_lemma _ _ _ hd]
        have hc10 := consequence_10 1 (r' + s' + 1) (s' + 1) (by omega) (by omega)
        have hc7 := consequence_7 1 (r' + s' + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hc10
        rw [hc10, hc7]
        push_cast
        rfl

/-- **Problesme 1. Proposition 1** (*Usage pour les Partys*, pp. 488–493):
When player 1 needs `r ≥ 1` games and player 2 needs `s ≥ 1` games, player 1's fair share of the
total pot is the sum of the first `s` cells of base `r + s` divided by the sum of all cells of
base `r + s`. -/
theorem party_prop_1 (r s : ℕ) (hr : 1 ≤ r) (_hs : 1 ≤ s) :
    partyShare r s = (basePrefixSum 1 (r + s) s : ℚ) / (baseSum 1 (r + s) : ℚ) :=
  party_prop_1_aux r s (Or.inl hr)

/-- **Problesme 1. Proposition 1** (ratio of advantages, *Usage pour les Partys*, pp. 488–489):
The ratio of player 1's share to player 2's share equals the sum of the first `s` cells of
base `r + s` divided by the sum of the first `r` cells of base `r + s`. -/
theorem party_prop_1_ratio (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    partyShare r s / partyShare s r =
      (basePrefixSum 1 (r + s) s : ℚ) / (basePrefixSum 1 (r + s) r : ℚ) := by
  rw [party_prop_1 r s hr hs, party_prop_1 s r hs hr, Nat.add_comm s r]
  have hne : (baseSum 1 (r + s) : ℚ) ≠ 0 := by
    rw [consequence_8 1 (r + s) (by omega)]
    push_cast
    positivity
  exact div_div_div_cancel_right₀ hne _ _

/-- Value of the last game on the loser's stake (equal initial stakes in an `n`-game match,
when player 1 leads `n - 1` to `0`). -/
@[expose] def lastGameValue (n : ℕ) : ℚ := 2 * (1 - partyShare 1 n)

/-- **Problesme 2. Proposition 2** (*Usage pour les Partys*, pp. 493–494):
The value of the last game on the loser's stake equals `1` divided by the sum of the `n`-th
base of the unit Arithmetic Triangle. -/
theorem party_prop_2 (n : ℕ) (hn : 1 ≤ n) :
    lastGameValue n = 1 / (baseSum 1 n : ℚ) := by
  unfold lastGameValue
  rw [party_case_6 n hn, consequence_8 1 n hn]
  cases n with
  | zero => omega
  | succ m =>
    push_cast
    simp only [one_mul, pow_succ]
    field_simp
    ring

/-- Value of the first game on the loser's stake (equal initial stakes in an `n`-game match,
going from `0–0` to `1–0`). -/
@[expose] def firstGameValue (n : ℕ) : ℚ := 2 * (partyShare (n - 1) n - 1 / 2)

/-- Helper: in odd base `2n - 1`, twice the first `n` cells equal the full base sum plus
the central Dividente cell `(n, n)`. -/
lemma basePrefixSum_odd_middle (n : ℕ) (hn : 1 ≤ n) :
    2 * basePrefixSum 1 (2 * n - 1) n = baseSum 1 (2 * n - 1) + dividenteCell 1 n := by
  cases n with
  | zero => omega
  | succ m =>
    have hb : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hb]
    have hmid : baseCell 1 (2 * m + 1) m = dividenteCell 1 (m + 1) := by
      unfold baseCell dividenteCell
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub]
    have hpref : basePrefixSum 1 (2 * m + 1) (m + 1) =
        basePrefixSum 1 (2 * m + 1) m + dividenteCell 1 (m + 1) := by
      unfold basePrefixSum
      rw [Finset.sum_range_succ, hmid]
    have htail : ∑ k ∈ Finset.range m, baseCell 1 (2 * m + 1) ((m + 1) + k) =
        basePrefixSum 1 (2 * m + 1) m := by
      unfold basePrefixSum
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [baseCell_symm 1 (2 * m + 1) k (by omega)]
      congr 1
      omega
    have hsum : baseSum 1 (2 * m + 1) =
        basePrefixSum 1 (2 * m + 1) (m + 1) + basePrefixSum 1 (2 * m + 1) m := by
      calc baseSum 1 (2 * m + 1)
          = ∑ k ∈ Finset.range ((m + 1) + m), baseCell 1 (2 * m + 1) k := by
            unfold baseSum basePrefixSum
            have hlen : 2 * m + 1 = (m + 1) + m := by omega
            rw [hlen]
        _ = basePrefixSum 1 (2 * m + 1) (m + 1) +
            ∑ k ∈ Finset.range m, baseCell 1 (2 * m + 1) ((m + 1) + k) := by
            rw [Finset.sum_range_add]
            rfl
        _ = basePrefixSum 1 (2 * m + 1) (m + 1) + basePrefixSum 1 (2 * m + 1) m := by
            rw [htail]
    omega

/-- **Problesme 3. Proposition 3** (*Usage pour les Partys*, pp. 494–496):
The value of the first game on the loser's stake in an `n`-game match equals the central
Dividente cell of base `2n - 1` divided by the sum of base `2n - 1`. -/
theorem party_prop_3 (n : ℕ) (hn : 1 ≤ n) :
    firstGameValue n = (dividenteCell 1 n : ℚ) / (baseSum 1 (2 * n - 1) : ℚ) := by
  unfold firstGameValue
  rw [party_prop_1_aux (n - 1) n (Or.inr hn)]
  have hidx : n - 1 + n = 2 * n - 1 := by omega
  rw [hidx]
  have hne : (baseSum 1 (2 * n - 1) : ℚ) ≠ 0 := by
    rw [consequence_8 1 (2 * n - 1) (by omega)]
    push_cast
    positivity
  have hmid : (2 : ℚ) * (basePrefixSum 1 (2 * n - 1) n : ℚ) =
      (baseSum 1 (2 * n - 1) : ℚ) + (dividenteCell 1 n : ℚ) := by
    exact_mod_cast basePrefixSum_odd_middle n hn
  field_simp [hne]
  linarith

/-- **Corollaire** (*Usage pour les Partys*, pp. 496–497):
In a 2-game match, the value of the first game on the loser's stake is `1 / 2`. -/
theorem party_prop_3_cor : firstGameValue 2 = 1 / 2 := by
  unfold firstGameValue
  rw [show 2 - 1 = 1 from rfl, party_case_3]
  norm_num

/-- Value of the second game on the loser's stake (equal initial stakes in an `n`-game match,
going from `1–0` to `2–0`). -/
@[expose] def secondGameValue (n : ℕ) : ℚ := 2 * (partyShare (n - 2) n - partyShare (n - 1) n)

/-- Helper: in even base `2n - 2` (`n ≥ 2`), twice the first `n` cells equal the full base sum
plus twice the cell `(n - 1, n)`. -/
lemma basePrefixSum_even_middle (n : ℕ) (hn : 2 ≤ n) :
    2 * basePrefixSum 1 (2 * n - 2) n = baseSum 1 (2 * n - 2) + 2 * pascalCell 1 (n - 1) n := by
  have hsplit : baseSum 1 (2 * n - 2) = 2 * basePrefixSum 1 (2 * n - 2) (n - 1) := by
    unfold baseSum basePrefixSum
    have h2 : 2 * n - 2 = (n - 1) + (n - 1) := by omega
    rw [h2, Finset.sum_range_add, two_mul]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => baseCell 1 (n - 1 + (n - 1)) k) (n - 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [baseCell_symm 1 (n - 1 + (n - 1)) (n - 1 + k) (by omega)]
    congr 1
    omega
  have hstep : basePrefixSum 1 (2 * n - 2) n =
      basePrefixSum 1 (2 * n - 2) (n - 1) + pascalCell 1 (n - 1) n := by
    unfold basePrefixSum
    have hn1 : Finset.range n = Finset.range (n - 1 + 1) := by congr 1; omega
    rw [hn1, Finset.sum_range_succ]
    congr 1
    unfold baseCell
    have h1 : 2 * n - 2 - (n - 1) = n - 1 := by omega
    have h2 : n - 1 + 1 = n := by omega
    rw [h1, h2]
  rw [hsplit, hstep]
  ring

/-- **Problesme 4. Proposition 4** (*Usage pour les Partys*, pp. 497–498):
In any match to `n ≥ 2` games, the value of the second game on the loser's stake equals the
value of the first game on the loser's stake. -/
theorem party_prop_4 (n : ℕ) (hn : 2 ≤ n) :
    secondGameValue n = firstGameValue n := by
  have h1 : 1 ≤ n := by omega
  have hadd : n - 2 + n = 2 * n - 2 := by omega
  have hsucc : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  have hS_pos : 0 < baseSum 1 (2 * n - 2) := by
    rw [consequence_8 1 (2 * n - 2) (by omega)]
    positivity
  have hS_ne : (baseSum 1 (2 * n - 2) : ℚ) ≠ 0 := by
    exact_mod_cast hS_pos.ne'
  have hS_double : baseSum 1 (2 * n - 1) = 2 * baseSum 1 (2 * n - 2) := by
    rw [← hsucc]
    exact consequence_7 1 (2 * n - 2) (by omega)
  have hdiv : dividenteCell 1 n = 2 * pascalCell 1 (n - 1) n := by
    unfold dividenteCell
    have hn_eq : n - 1 + 1 = n := by omega
    conv_lhs => rw [← hn_eq]
    rw [pascalCell_add_one 1 (n - 1) (n - 1) (Or.inl (by omega)), hn_eq,
      consequence_5 1 n (n - 1)]
    ring
  have hp1 : partyShare (n - 2) n =
      (basePrefixSum 1 (2 * n - 2) n : ℚ) / (baseSum 1 (2 * n - 2) : ℚ) := by
    rw [party_prop_1_aux (n - 2) n (Or.inr (by omega)), hadd]
  have hmid : (2 : ℚ) * (basePrefixSum 1 (2 * n - 2) n : ℚ) =
      (baseSum 1 (2 * n - 2) : ℚ) + 2 * (pascalCell 1 (n - 1) n : ℚ) := by
    exact_mod_cast basePrefixSum_even_middle n hn
  have hf3 : firstGameValue n =
      (pascalCell 1 (n - 1) n : ℚ) / (baseSum 1 (2 * n - 2) : ℚ) := by
    rw [party_prop_3 n h1, hdiv, hS_double]
    push_cast
    field_simp [hS_ne]
  have hp2 : partyShare (n - 1) n = (firstGameValue n + 1) / 2 := by
    unfold firstGameValue
    ring
  unfold secondGameValue
  rw [hp1, hp2, hf3]
  field_simp [hS_ne]
  linarith

/-- **Problesme 4. Proposition 4** (explicit triangle formula, *Usage pour les Partys*, p. 498). -/
theorem party_prop_4_formula (n : ℕ) (hn : 2 ≤ n) :
    secondGameValue n = (dividenteCell 1 n : ℚ) / (baseSum 1 (2 * n - 1) : ℚ) := by
  rw [party_prop_4 n hn, party_prop_3 n (by omega)]

/-! ## Section 6: Usage pour les Puissances des Binômes et des Apotômes -/

/-- **Puissances des binômes** (*Usage pour les Puissances des Binômes*, pp. 499–502):
The `n`-th power of a general binomial `a + b` expanded using the `(n + 1)`-th base of the
unit Arithmetic Triangle. -/
theorem binomial_pow {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (a + b) ^ n =
      ∑ k ∈ Finset.range (n + 1), (baseCell 1 (n + 1) k : R) * a ^ (n - k) * b ^ k := by
  have hbase : ∀ m k, k ≤ m → baseCell 1 (m + 1) k = Nat.choose m k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [baseCell, pascalCell]
    | succ m ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [baseCell, Nat.sub_zero, Nat.zero_add, Nat.choose_zero_right]
        exact consequence_1_perp 1 (m + 1 + 1) (by omega)
      | succ k =>
        by_cases hkm : k = m
        · rw [hkm]
          have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
          simp only [baseCell, h1, Nat.choose_self]
          exact consequence_1_parallel 1 (m + 1 + 1) (by omega)
        · have h1 : m + 1 + 1 - (k + 1) = (m - k) + 1 := by omega
          have h2 : baseCell 1 (m + 1 + 1) (k + 1) =
              pascalCell 1 ((m - k) + 1) ((k + 1) + 1) := by
            simp only [baseCell, h1]
          rw [h2, pascalCell_add_one 1 (m - k) (k + 1) (Or.inr (by omega))]
          have h3 : pascalCell 1 (m - k) (k + 1 + 1) = baseCell 1 (m + 1) (k + 1) := by
            unfold baseCell
            rw [show m + 1 - (k + 1) = m - k by omega]
          have h4 : pascalCell 1 (m - k + 1) (k + 1) = baseCell 1 (m + 1) k := by
            unfold baseCell
            rw [show m + 1 - k = m - k + 1 by omega]
          rw [h3, h4, ih (k + 1) (by omega), ih k (by omega), Nat.choose_succ_succ, add_comm]
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hbase n k (by omega)]
  ring

/-- **Puissances du binôme `a + 1`** (*Usage pour les Puissances des Binômes*, pp. 499–500):
The `n`-th power of `a + 1` expanded directly from the `(n + 1)`-th base. -/
theorem binomial_unit_pow {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (a + 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), (baseCell 1 (n + 1) k : R) * a ^ (n - k) := by
  simpa using binomial_pow a (1 : R) n

/-- **Puissances des apotômes** (*Usage pour les Puissances des Binômes et des Apotômes*, p. 499):
The `n`-th power of a difference `a - b` expanded with alternating signs from the `(n + 1)`-th
base of the unit Arithmetic Triangle. -/
theorem apotome_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (baseCell 1 (n + 1) k : R) * a ^ (n - k) * b ^ k := by
  rw [sub_eq_add_neg, binomial_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-! ## Section 7: Concrete Non-Vacuity Witness (Pascal's Historical Examples) -/

/-- Non-vacuity witness verifying Pascal's explicit numerical examples across all parts of the
treatise: cells `F = 10` and `ξ = 15`, triangular root `6` (`= 21`), pyramidal root `3` (`= 10`),
combinations `C(4,2) = 6` and `C(6,4) = 15`, fair division for `2` vs `4` games (`13/16`),
value of the last game in `4` (`1/8`), and value of the first game in `4` (`5/16 = 20/64`). -/
theorem pascal_examples_witness :
    pascalCell 1 4 3 = 10 ∧
    pascalCell 1 3 5 = 15 ∧
    numericOrder 3 6 = 21 ∧
    numericOrder 4 3 = 10 ∧
    combCount 2 4 = 6 ∧
    combCount 4 6 = 15 ∧
    partyShare 2 4 = 13 / 16 ∧
    lastGameValue 4 = 1 / 8 ∧
    firstGameValue 4 = 20 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pascalCell]
  · simp [pascalCell]
  · decide
  · decide
  · rw [combCount_eq_choose]
    decide
  · rw [combCount_eq_choose]
    decide
  · simp only [partyShare, fairSingleGame]
    norm_num
  · unfold lastGameValue
    rw [party_case_5]
    norm_num
  · rw [party_prop_3 4 (by omega)]
    have h1 : dividenteCell 1 4 = 20 := by simp [dividenteCell, pascalCell]
    have h2 : baseSum 1 (2 * 4 - 1) = 64 := by
      rw [consequence_8 1 (2 * 4 - 1) (by omega)]
      norm_num
    rw [h1, h2]
    norm_num

end Papers.pascal_triangle_arithmetique_1654
