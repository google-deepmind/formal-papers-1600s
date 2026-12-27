/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-! # Time-parametrized trajectories in a uniform gravity field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Papers.newton_brachistochrone_1697

/-- Depth is positive downwards. A competitor can pause or move more slowly than
the free speed. The inequality is required only almost everywhere in flight. -/
structure Motion (g D X Y : ℝ) (x y : ℝ → ℝ) : Prop where
  duration : 0 ≤ D
  acX : AbsolutelyContinuousOnInterval x 0 D
  acY : AbsolutelyContinuousOnInterval y 0 D
  startX : x 0 = 0
  startY : y 0 = 0
  endX : x D = X
  endY : y D = Y
  depth : ∀ t ∈ Icc 0 D, 0 ≤ y t
  speed : ∀ᵐ t ∂volume.restrict (Icc 0 D), deriv x t ^ 2 + deriv y t ^ 2 ≤ 2 * g * y t

/-- The sign of the derivative controls the increments, including both endpoints.
Absolute continuity rules out an unaccounted singular part. -/
theorem ac_nonincreasing {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : AbsolutelyContinuousOnInterval f l r)
    (h : ∀ᵐ t ∂volume.restrict (Icc l r), deriv f t ≤ 0) : f r ≤ f l := by
  apply sub_nonpos.mp
  rw [← hf.integral_deriv_eq_sub, intervalIntegral.integral_of_le hlr]
  exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h)

end Papers.newton_brachistochrone_1697
