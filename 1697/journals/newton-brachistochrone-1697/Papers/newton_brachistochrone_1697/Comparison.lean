/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.Motion

/-!
# Problem I. A shifted family of comparison lines

Newton's 1697 note gives the construction but omits the analytic proof of minimality.
This is a modern argument inspired by the normals in G. Lawlor, American Mathematical
Monthly 103 (1996), 242–249. Translating time before differentiating avoids the cusp.
No graph parametrization, positive initial depth or Euler–Lagrange hypothesis is imposed.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Papers.newton_brachistochrone_1697

variable {g a e t D X Y l r s : ℝ} {x y : ℝ → ℝ}

/-- The shifted normal evaluated on a competing path. -/
def comparison (g a e : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t + y t * (cos ((t + e) / (2 * a)) / sin ((t + e) / (2 * a))) - g * a * t

/-- The shifted half-angle stays strictly between the two singular values. -/
theorem shift_angle {u : ℝ} (ha : 0 < a) (h₀ : 0 < l + e)
    (hπ : r + e < 2 * a * π) (hu : u ∈ Icc l r) :
    (u + e) / (2 * a) ∈ Ioo 0 π := by
  have hp : 0 < 2 * a := by positivity
  exact ⟨div_pos (by linarith [hu.1]) hp, (div_lt_iff₀ hp).mpr (by linarith [hu.2])⟩

/-- The chain and quotient rules on the regular part of the shifted comparison. -/
theorem hasDerivAt_shiftCot (h : sin ((t + e) / (2 * a)) ≠ 0) :
    HasDerivAt (fun z ↦ cos ((z + e) / (2 * a)) / sin ((z + e) / (2 * a)))
      (-(1 / (2 * a)) / sin ((t + e) / (2 * a)) ^ 2) t := by
  have hu := ((hasDerivAt_id' t).add_const e).div_const (2 * a)
  apply (hu.cos.fun_div hu.sin h).congr_deriv
  congr 1
  linear_combination -(1 / (2 * a)) * sin_sq_add_cos_sq ((t + e) / (2 * a))

/-- Pure algebra of the two velocity errors and the unused energy. -/
theorem squares_identity {S C : ℝ} (dX dY z : ℝ) (ha : 0 < a) (hne : S ≠ 0)
    (hcircle : S ^ 2 + C ^ 2 = 1) :
    -4 * g * a * S ^ 2 * (dX + (dY * (C / S) + z * (-(1 / (2 * a)) / S ^ 2)) - g * a) =
      (dX - 2 * g * a * S ^ 2) ^ 2 + (dY - 2 * g * a * S * C) ^ 2 +
        (2 * g * z - dX ^ 2 - dY ^ 2) := by
  calc
    _ = 2 * g * z - 4 * g * a * (S ^ 2 * dX + S * C * dY) + 4 * g ^ 2 * a ^ 2 * S ^ 2 := by
      field_simp
      ring
    _ = _ := by linear_combination -4 * g ^ 2 * a ^ 2 * S ^ 2 * hcircle

/-- Exact derivative identity at every regular point of differentiability. -/
theorem comparison_identity (ha : 0 < a) (hx : DifferentiableAt ℝ x t)
    (hy : DifferentiableAt ℝ y t) (hne : sin ((t + e) / (2 * a)) ≠ 0) :
    -4 * g * a * sin ((t + e) / (2 * a)) ^ 2 * deriv (comparison g a e x y) t =
      (deriv x t - 2 * g * a * sin ((t + e) / (2 * a)) ^ 2) ^ 2 +
      (deriv y t - 2 * g * a * sin ((t + e) / (2 * a)) *
        cos ((t + e) / (2 * a))) ^ 2 +
      (2 * g * y t - deriv x t ^ 2 - deriv y t ^ 2) := by
  have hd := (hx.hasDerivAt.fun_add
    (hy.hasDerivAt.fun_mul (hasDerivAt_shiftCot hne))).fun_sub
      ((hasDerivAt_id' t).const_mul (g * a))
  unfold comparison
  rw [hd.deriv, mul_one]
  exact squares_identity _ _ _ ha hne (sin_sq_add_cos_sq _)

/-- An interval with no zero of the denominator admits the product and FTC rules. -/
theorem comparison_ac (hlr : l ≤ r) (hx : AbsolutelyContinuousOnInterval x l r)
    (hy : AbsolutelyContinuousOnInterval y l r)
    (hsin : ∀ u ∈ Icc l r, sin ((u + e) / (2 * a)) ≠ 0) :
    AbsolutelyContinuousOnInterval (comparison g a e x y) l r := by
  have hu : ContDiffOn ℝ 1 (fun u ↦ (u + e) / (2 * a)) (uIcc l r) := by fun_prop
  have hc := hu.cos.div hu.sin (by rw [uIcc_of_le hlr]; exact hsin)
  have hlin : ContDiffOn ℝ 1 (fun u ↦ g * a * u) (uIcc l r) := by fun_prop
  exact (hx.add (hy.mul hc.absolutelyContinuousOnInterval)).sub
    hlin.absolutelyContinuousOnInterval

/-- The calibration formula and the sign of the full defect, a.e. on a
regular subinterval. Only absolute continuity and the speed bound are needed. -/
theorem Motion.ae_comparison_identity (m : Motion g D X Y x y) (ha : 0 < a)
    (hl : 0 ≤ l) (hr : r ≤ D)
    (hs : ∀ u ∈ Icc l r, sin ((u + e) / (2 * a)) ≠ 0) :
    ∀ᵐ u ∂volume.restrict (Icc l r),
      let θ := (u + e) / (2 * a)
      let slack := 2 * g * y u - deriv x u ^ 2 - deriv y u ^ 2
      let defect := (deriv x u - 2 * g * a * sin θ ^ 2) ^ 2 +
        (deriv y u - 2 * g * a * sin θ * cos θ) ^ 2 + slack
      (-4 : ℝ) * g * a * sin θ ^ 2 * deriv (comparison g a e x y) u = defect ∧ 0 ≤ defect := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [m.acX.ae_differentiableAt, m.acY.ae_differentiableAt,
    (ae_restrict_iff' measurableSet_Icc).mp m.speed] with u hx hy hb
  intro hu
  have huD := Icc_subset_Icc hl hr hu
  have hu' : u ∈ uIcc 0 D := by rwa [uIcc_of_le m.duration]
  exact ⟨comparison_identity ha (hx hu') (hy hu') (hs u hu),
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr (le_sub_iff_add_le'.mpr (hb huD)))⟩

/-- Nonincrease on any closed subinterval avoiding both singular times. -/
theorem Motion.comparison_le (m : Motion g D X Y x y) (hg : 0 < g) (ha : 0 < a)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ D) (h₀ : 0 < l + e)
    (hπ : r + e < 2 * a * π) :
    comparison g a e x y r ≤ comparison g a e x y l := by
  have hs : ∀ u ∈ Icc l r, sin ((u + e) / (2 * a)) ≠ 0 := by
    intro u hu
    have b := shift_angle ha h₀ hπ hu
    exact (sin_pos_of_pos_of_lt_pi b.1 b.2).ne'
  have hsub : uIcc l r ⊆ uIcc 0 D := by
    rw [uIcc_of_le m.duration, uIcc_of_le hlr]
    exact Icc_subset_Icc hl hr
  apply ac_nonincreasing hlr (comparison_ac hlr (m.acX.mono hsub) (m.acY.mono hsub) hs)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    m.ae_comparison_identity ha hl hr hs] with u hu hi
  have hneg : -4 * g * a * sin ((u + e) / (2 * a)) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) hg) ha) (sq_pos_of_ne_zero (hs u hu))
  exact nonpos_of_mul_nonneg_right (hi.2.trans_eq hi.1.symm) hneg

/-- Evaluate the comparison at the target, with the positive or zero time shift
chosen so that the final half-angle is exactly the one used in the construction. -/
theorem Motion.comparison_end (m : Motion g D X Y x y) (ha : 0 < a)
    (hs : 0 < s) (hπ : s < π)
    (hX : X = 2 * g * a ^ 2 * (s - sin s * cos s))
    (hY : Y = 2 * g * a ^ 2 * sin s ^ 2) (he : D + e = 2 * a * s) :
    comparison g a e x y D = g * a * (2 * a * s - D) := by
  have hu : (D + e) / (2 * a) = s := by rw [he]; field_simp
  have hn := (sin_pos_of_pos_of_lt_pi hs hπ).ne'
  rw [comparison, m.endX, m.endY, hu, hX, hY]
  field_simp
  ring

/-- Early arrival would turn the final comparison strictly positive. -/
theorem Motion.time_lower_bound (m : Motion g D X Y x y) (hg : 0 < g) (ha : 0 < a)
    (hs : 0 < s) (hπ : s < π)
    (hX : X = 2 * g * a ^ 2 * (s - sin s * cos s))
    (hY : Y = 2 * g * a ^ 2 * sin s ^ 2) : 2 * a * s ≤ D := by
  by_contra! h
  let e := 2 * a * s - D
  have he : 0 < e := sub_pos.mpr h
  have hend : D + e = 2 * a * s := by unfold e; ring
  have hlt : D + e < 2 * a * π := by
    rw [hend]
    exact mul_lt_mul_of_pos_left hπ (by positivity)
  have hle := m.comparison_le hg ha le_rfl m.duration le_rfl (by simpa using he) hlt
  rw [m.comparison_end ha hs hπ hX hY hend] at hle
  have hstart : comparison g a e x y 0 = 0 := by simp [comparison, m.startX, m.startY]
  exact (mul_pos (mul_pos hg ha) he).not_ge (hle.trans_eq hstart)

/-- At the second cusp the terminal depth vanishes. A shift strictly smaller
than the time gap keeps both endpoints of the comparison regular. -/
theorem Motion.level_lower_bound (m : Motion g D X 0 x y) (hg : 0 < g)
    (ha : 0 < a) (hX : X = 2 * g * a ^ 2 * π) : 2 * a * π ≤ D := by
  by_contra! h
  let e := (2 * a * π - D) / 2
  have hle := m.comparison_le (e := e) hg ha le_rfl m.duration le_rfl
    (by unfold e; linarith) (by unfold e; linarith)
  simp only [comparison, m.startX, m.startY, m.endX, m.endY, zero_mul, mul_zero,
    add_zero, sub_zero, hX] at hle
  have hpos := mul_pos (mul_pos hg ha) (sub_pos.mpr h)
  linarith

end Papers.newton_brachistochrone_1697
