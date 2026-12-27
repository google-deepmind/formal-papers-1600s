/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.Motion
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Real.Sqrt

/-!
# Problem I. Vertical descent, reflection and degenerate endpoints

The vertical comparison is a modern extension of the argument in the main problem.
For positive shifts the comparison is regular even at the initial point. We clear
the denominator before taking the shift to zero, so the bound also holds at time zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Papers.newton_brachistochrone_1697

variable {g D X Y : ℝ} {x y : ℝ → ℝ}

/-- Reflecting a motion in the vertical axis preserves speed and depth. -/
theorem Motion.reflect (m : Motion g D X Y x y) : Motion g D (-X) Y (-x) y := by
  refine ⟨m.duration, m.acX.neg, m.acY, ?_, m.startY, ?_, m.endY, m.depth, ?_⟩
  · simp only [Pi.neg_apply, m.startX, neg_zero]
  · exact congrArg Neg.neg m.endX
  · filter_upwards [m.speed] with t ht
    rwa [deriv.neg, neg_sq]

/-- The zero-duration constant trajectory realizes the common endpoint. -/
theorem originMotion (g : ℝ) : Motion g 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨le_rfl, .rfl, .rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ le_rfl, ?_⟩
  exact ae_of_all _ fun _ ↦ by simp

/-- Endpoints above the starting height are excluded by the depth constraint. -/
theorem not_motion_of_neg_depth (hY : Y < 0) : ¬ Motion g D X Y x y := by
  intro m
  have h := m.depth D ⟨m.duration, le_rfl⟩
  rw [m.endY] at h
  exact hY.not_ge h

/-- The shifted vertical comparison, used only when the denominator is positive. -/
def verticalComparison (g e : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t / (t + e) - g * t / 2

/-- Exact square completion at every point of differentiability of the depth. -/
theorem vertical_identity {e t : ℝ} (dx : ℝ) (hy : DifferentiableAt ℝ y t)
    (ht : 0 < t + e) :
    -2 * g * (t + e) ^ 2 * deriv (verticalComparison g e y) t =
      dx ^ 2 + (deriv y t - g * (t + e)) ^ 2 +
      (2 * g * y t - dx ^ 2 - deriv y t ^ 2) := by
  have hd : HasDerivAt (verticalComparison g e y)
      ((deriv y t * (t + e) - y t * 1) / (t + e) ^ 2 - g * 1 / 2) t :=
    (hy.hasDerivAt.fun_div ((hasDerivAt_id' t).add_const e) ht.ne').sub
      (((hasDerivAt_id' t).const_mul g).div_const 2)
  rw [hd.deriv]
  field_simp
  ring

/-- A positive time shift makes the reciprocal factor smooth on the closed interval. -/
theorem verticalComparison_ac {e : ℝ} (hD : 0 ≤ D) (he : 0 < e)
    (hy : AbsolutelyContinuousOnInterval y 0 D) :
    AbsolutelyContinuousOnInterval (verticalComparison g e y) 0 D := by
  have hi : ContDiffOn ℝ 1 (fun t ↦ (t + e)⁻¹) (uIcc 0 D) := by
    have ha : ContDiffOn ℝ 1 (fun t ↦ t + e) (uIcc 0 D) := by fun_prop
    apply ha.fun_inv
    intro t ht
    rw [uIcc_of_le hD] at ht
    exact (add_pos_of_nonneg_of_pos ht.1 he).ne'
  have hy' : AbsolutelyContinuousOnInterval (fun t ↦ y t / (t + e)) 0 D := by
    simp only [div_eq_mul_inv]
    exact hy.mul hi.absolutelyContinuousOnInterval
  have hl : ContDiffOn ℝ 1 (fun t ↦ g * t / 2) (uIcc 0 D) := by fun_prop
  exact hy'.sub hl.absolutelyContinuousOnInterval

/-- Apply the comparison on the full flight interval and clear the positive denominator. -/
theorem Motion.depth_bound_shift (m : Motion g D X Y x y) (hg : 0 < g)
    {e : ℝ} (he : 0 < e) : Y ≤ g * D / 2 * (D + e) := by
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 D),
      deriv (verticalComparison g e y) t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [m.acY.ae_differentiableAt, (ae_restrict_iff' measurableSet_Icc).mp m.speed]
      with t hdiff hspeed
    intro ht
    have ht' : 0 < t + e := add_pos_of_nonneg_of_pos ht.1 he
    have hy := hdiff (by rwa [uIcc_of_le m.duration])
    have hneg : -2 * g * (t + e) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hg) (pow_pos ht' 2)
    apply nonpos_of_mul_nonneg_right _ hneg
    rw [vertical_identity (deriv x t) hy ht']
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr (le_sub_iff_add_le'.mpr (hspeed ht)))
  have h := ac_nonincreasing m.duration (verticalComparison_ac m.duration he m.acY) hderiv
  simp only [verticalComparison, m.endY, m.startY, zero_div, mul_zero, sub_zero] at h
  exact (div_le_iff₀ (add_pos_of_nonneg_of_pos m.duration he)).mp (sub_nonpos.mp h)

/-- No admissible trajectory can descend further in a given time than free fall. -/
theorem Motion.depth_bound (m : Motion g D X Y x y) (hg : 0 < g) : Y ≤ g * D ^ 2 / 2 := by
  have hc : Continuous (fun e : ℝ ↦ g * D / 2 * (D + e)) := by fun_prop
  have hlim : Tendsto (fun e : ℝ ↦ g * D / 2 * (D + e)) (𝓝[>] 0)
      (𝓝 (g * D ^ 2 / 2)) := by
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 2
    ring
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  exact m.depth_bound_shift hg he

/-- Free fall realizes the depth bound at every nonnegative time. -/
theorem freeFallMotion (hg : 0 < g) (hD : 0 ≤ D) :
    Motion g D 0 (g * D ^ 2 / 2) (fun _ ↦ 0) (fun t ↦ g * t ^ 2 / 2) := by
  have hx : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) (uIcc 0 D) := by fun_prop
  have hy : ContDiffOn ℝ 1 (fun t ↦ g * t ^ 2 / 2) (uIcc 0 D) := by fun_prop
  refine ⟨hD, hx.absolutelyContinuousOnInterval, hy.absolutelyContinuousOnInterval, rfl,
    by simp, rfl, rfl, fun t _ ↦ by positivity, ?_⟩
  apply ae_of_all
  intro t
  have hd : HasDerivAt (fun u ↦ g * u ^ 2 / 2) (g * t) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).const_mul g).div_const 2 using 1
    norm_num
    ring
  rw [hd.deriv, deriv_const]
  apply le_of_eq
  ring

/-- Exact optimum at a strictly lower endpoint on the vertical axis. -/
theorem vertical_optimal (hg : 0 < g) (hY : 0 < Y) :
    Motion g (Real.sqrt (2 * Y / g)) 0 Y (fun _ ↦ 0) (fun t ↦ g * t ^ 2 / 2) ∧
    ∀ {D : ℝ} {x y : ℝ → ℝ}, Motion g D 0 Y x y → Real.sqrt (2 * Y / g) ≤ D := by
  constructor
  · have hm := freeFallMotion hg (Real.sqrt_nonneg (2 * Y / g))
    have he : g * Real.sqrt (2 * Y / g) ^ 2 / 2 = Y := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    rwa [he] at hm
  · intro D x y m
    refine Real.sqrt_le_iff.mpr ⟨m.duration, (div_le_iff₀ hg).mpr ?_⟩
    linarith [m.depth_bound hg]

end Papers.newton_brachistochrone_1697
