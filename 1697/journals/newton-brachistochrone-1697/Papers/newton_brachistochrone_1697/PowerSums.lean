/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Ring

/-!
# Problem II. Coefficients and powers of signed intersections

The coordinates of the intersections are roots, counted with multiplicity. The
coefficient of the penultimate power has the opposite sign from their sum.
Newton's odd expressions therefore require attention to the choice of sign.
We evaluate the general symmetric polynomial identity and give explicit small
degree formulas that require no division by the number of intersections.
-/

@[expose] public section

namespace Papers.newton_brachistochrone_1697

variable {A : Type*} [CommRing A]

/-- Newton's rule evaluated on an arbitrary finite family of root coordinates.
The elementary symmetric functions are evaluated at exactly the same family. -/
theorem newton_power_sum {ι : Type*} [Fintype ι] (x : ι → A) (k : ℕ) (hk : 0 < k) :
    ∑ i, x i ^ k =
      (-1) ^ (k + 1) * (k : A) * MvPolynomial.eval x (MvPolynomial.esymm ι A k) -
        ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1) ^ a.1 * MvPolynomial.eval x (MvPolynomial.esymm ι A a.1) *
            ∑ i, x i ^ a.2 := by
  have h := congrArg (MvPolynomial.eval x)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum ι A k hk)
  simpa only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X,
    map_sub, map_mul, map_natCast, map_neg, map_one] using h

/-! ## Two intersections -/

/-- Factorization in a signed coordinate along the line through the pole. -/
theorem quadratic_factor (u v z : A) :
    z ^ 2 + (-(u + v)) * z + u * v = (z - u) * (z - v) := by
  ring

/-- Over a domain no third root is introduced by the coefficient construction. -/
theorem quadratic_root_iff [IsDomain A] (u v z : A) :
    z ^ 2 + (-(u + v)) * z + u * v = 0 ↔ z = u ∨ z = v := by
  rw [quadratic_factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two chosen coordinates are roots even if they coincide. -/
theorem quadratic_roots (u v : A) {q r : A} (hq : q = -(u + v)) (hr : r = u * v) :
    u ^ 2 + q * u + r = 0 ∧ v ^ 2 + q * v + r = 0 := by
  rw [hq, hr, quadratic_factor, quadratic_factor]
  simp

/-- The recurrence includes the step from powers zero and one to power two. -/
theorem quadratic_recurrence (u v : A) {q r : A} (hq : q = -(u + v)) (hr : r = u * v)
    (n : ℕ) :
    u ^ (n + 2) + v ^ (n + 2) =
      -q * (u ^ (n + 1) + v ^ (n + 1)) - r * (u ^ n + v ^ n) := by
  rw [hq, hr, pow_add, pow_add, pow_succ u n, pow_succ v n]
  ring

/-- Initial values and the coefficients of the four powers in the short note. -/
theorem quadratic_power_sums (u v : A) {q r : A} (hq : q = -(u + v)) (hr : r = u * v) :
    u ^ 0 + v ^ 0 = 2 ∧
    u + v = -q ∧
    u ^ 2 + v ^ 2 = q ^ 2 - 2 * r ∧
    u ^ 3 + v ^ 3 = -q ^ 3 + 3 * q * r ∧
    u ^ 4 + v ^ 4 = q ^ 4 - 4 * q ^ 2 * r + 2 * r ^ 2 := by
  rw [hq, hr]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Reversing the sign of the cubic expression changes the value of its
constant, preserving constancy for the whole family of lines. -/
theorem quadratic_cubic_constant_iff {ι : Type*} (u v q r : ι → A)
    (hq : ∀ i, q i = -(u i + v i)) (hr : ∀ i, r i = u i * v i) (c : A) :
    (∀ i, u i ^ 3 + v i ^ 3 = c) ↔
      ∀ i, q i ^ 3 - 3 * q i * r i = -c := by
  refine forall_congr' fun i ↦ ?_
  have h := (quadratic_power_sums (u i) (v i) (hq i) (hr i)).2.2.2.1
  rw [h, ← neg_inj (a := -q i ^ 3 + 3 * q i * r i), neg_add, neg_neg, sub_eq_add_neg]

/-! ## Three intersections -/

/-- The cubic is monic, with constant term the negative of the product. -/
theorem cubic_factor (u v w z : A) :
    z ^ 3 + (-(u + v + w)) * z ^ 2 + (u * v + u * w + v * w) * z + (-(u * v * w)) =
      (z - u) * (z - v) * (z - w) := by
  ring

/-- The displayed cubic has precisely the three stated roots over a domain,
allowing coincident coordinates in the power-sum formulas. -/
theorem cubic_root_iff [IsDomain A] (u v w z : A) :
    z ^ 3 + (-(u + v + w)) * z ^ 2 + (u * v + u * w + v * w) * z + (-(u * v * w)) = 0 ↔
      z = u ∨ z = v ∨ z = w := by
  rw [cubic_factor, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- The three-root recurrence, starting with the step to the cube. -/
theorem cubic_recurrence (u v w : A) {q r s : A} (hq : q = -(u + v + w))
    (hr : r = u * v + u * w + v * w) (hs : s = -(u * v * w)) (n : ℕ) :
    u ^ (n + 3) + v ^ (n + 3) + w ^ (n + 3) =
      -q * (u ^ (n + 2) + v ^ (n + 2) + w ^ (n + 2)) -
        r * (u ^ (n + 1) + v ^ (n + 1) + w ^ (n + 1)) -
          s * (u ^ n + v ^ n + w ^ n) := by
  simp only [hq, hr, hs, pow_add]
  ring

/-- Three roots, product, first three powers and the initial count. -/
theorem cubic_power_sums (u v w : A) {q r s : A} (hq : q = -(u + v + w))
    (hr : r = u * v + u * w + v * w) (hs : s = -(u * v * w)) :
    u * v * w = -s ∧
    u ^ 0 + v ^ 0 + w ^ 0 = 3 ∧
    u + v + w = -q ∧
    u ^ 2 + v ^ 2 + w ^ 2 = q ^ 2 - 2 * r ∧
    u ^ 3 + v ^ 3 + w ^ 3 = -q ^ 3 + 3 * q * r - 3 * s := by
  rw [hq, hr, hs]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end Papers.newton_brachistochrone_1697
