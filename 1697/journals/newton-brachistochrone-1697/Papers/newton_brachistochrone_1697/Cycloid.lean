/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.Angle
public import Papers.newton_brachistochrone_1697.Motion

/-!
# Problem I. Parametrization by physical time

The rightward cycloid of radius g a² is traversed with half-angle t/(2a).
The following computations establish reachability and the energy identity,
including at the initial cusp and at the end of a full arch.
-/

@[expose] public section
noncomputable section

namespace Papers.newton_brachistochrone_1697

open Real Set MeasureTheory Filter

/-- Horizontal coordinate at physical time t. -/
def cycloidX (g a t : ℝ) : ℝ :=
  2 * g * a ^ 2 * (t / (2 * a) - sin (t / (2 * a)) * cos (t / (2 * a)))

/-- Depth at physical time t. -/
def cycloidY (g a t : ℝ) : ℝ :=
  2 * g * a ^ 2 * sin (t / (2 * a)) ^ 2

theorem hasDerivAt_cycloidX {g a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (cycloidX g a) (2 * g * a * sin (t / (2 * a)) ^ 2) t := by
  have hu := (hasDerivAt_id' t).div_const (2 * a)
  refine ((hu.sub (hu.sin.mul hu.cos)).const_mul (2 * g * a ^ 2)).congr_deriv ?_
  have h :
      1 / (2 * a) - (cos (t / (2 * a)) * (1 / (2 * a)) * cos (t / (2 * a)) +
      sin (t / (2 * a)) * (-sin (t / (2 * a)) * (1 / (2 * a)))) =
      2 * sin (t / (2 * a)) ^ 2 * (1 / (2 * a)) := by
    linear_combination -(1 / (2 * a)) * (sin_sq_add_cos_sq (t / (2 * a)))
  rw [h]
  field_simp

theorem hasDerivAt_cycloidY {g a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (cycloidY g a)
      (2 * g * a * sin (t / (2 * a)) * cos (t / (2 * a))) t := by
  have hu := (hasDerivAt_id' t).div_const (2 * a)
  refine ((hu.sin.fun_pow 2).const_mul (2 * g * a ^ 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

theorem cycloid_at_rest {g a : ℝ} (ha : 0 < a) :
    deriv (cycloidX g a) 0 = 0 ∧ deriv (cycloidY g a) 0 = 0 := by
  rw [(hasDerivAt_cycloidX ha 0).deriv, (hasDerivAt_cycloidY ha 0).deriv]
  simp

/-- Kinetic energy equals the gravitational potential drop at every time. -/
theorem cycloid_energy {g a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv (cycloidX g a) t ^ 2 + deriv (cycloidY g a) t ^ 2 = 2 * g * cycloidY g a t := by
  rw [(hasDerivAt_cycloidX ha t).deriv, (hasDerivAt_cycloidY ha t).deriv]
  unfold cycloidY
  linear_combination (2 * g * a * sin (t / (2 * a))) ^ 2 * sin_sq_add_cos_sq (t / (2 * a))

theorem cycloid_ac (g a D : ℝ) :
    AbsolutelyContinuousOnInterval (cycloidX g a) 0 D ∧
      AbsolutelyContinuousOnInterval (cycloidY g a) 0 D := by
  have hx : ContDiff ℝ 1 (cycloidX g a) := by unfold cycloidX; fun_prop
  have hy : ContDiff ℝ 1 (cycloidY g a) := by unfold cycloidY; fun_prop
  exact ⟨hx.contDiffOn.absolutelyContinuousOnInterval, hy.contDiffOn.absolutelyContinuousOnInterval⟩

/-- The trajectory reaches the geometrically constructed point. -/
theorem cycloid_endpoint {g a : ℝ} (ha : 0 < a) (s : ℝ) :
    (cycloidX g a (2 * a * s), cycloidY g a (2 * a * s)) = cycloidPoint (g * a ^ 2) s := by
  have ht : 2 * a * s / (2 * a) = s := by field_simp
  simp only [cycloidX, cycloidY, ht]
  simp only [cycloidPoint, mul_assoc]

/-- The extremal is admissible even when the last part of the path rises. -/
theorem cycloidMotion {g a s : ℝ} (hg : 0 < g) (ha : 0 < a) (hs : 0 < s) :
    Motion g (2 * a * s) (2 * g * a ^ 2 * (s - sin s * cos s)) (2 * g * a ^ 2 * sin s ^ 2)
      (cycloidX g a) (cycloidY g a) where
  duration := (mul_pos (mul_pos two_pos ha) hs).le
  acX := (cycloid_ac g a _).1
  acY := (cycloid_ac g a _).2
  startX := by simp [cycloidX]
  startY := by simp [cycloidY]
  endX := by
    simpa only [cycloidPoint, mul_assoc] using
      congrArg Prod.fst (cycloid_endpoint (g := g) ha s)
  endY := by
    simpa only [cycloidPoint, mul_assoc] using
      congrArg Prod.snd (cycloid_endpoint (g := g) ha s)
  depth := by intro t _; unfold cycloidY; positivity
  speed := Eventually.of_forall fun t => (cycloid_energy ha t).le

end Papers.newton_brachistochrone_1697
