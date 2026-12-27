/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem I. Intersect a reference cycloid with the ray from A through B

Coordinates have origin A and positive depth. The parameter s is half the rolling
angle. The open interval is essential since the cusp itself is always a zero.
-/

@[expose] public section
noncomputable section

namespace Papers.newton_brachistochrone_1697

open Real Set

/-- The determinant testing collinearity, with the positive factor twice the radius removed. -/
def angleResidual (X Y s : ℝ) : ℝ :=
  X * sin s ^ 2 - Y * (s - sin s * cos s)

/-- The sign of this factor determines the sign of the derivative inside the first arch. -/
def angleSlope (X Y s : ℝ) : ℝ := X * cos s - Y * sin s

theorem hasDerivAt_angleResidual (X Y s : ℝ) :
    HasDerivAt (angleResidual X Y) (2 * sin s * angleSlope X Y s) s := by
  have h₁ := hasDerivAt_sin s
  have h₂ := hasDerivAt_cos s
  refine (((h₁.fun_pow 2).const_mul X).sub
    (((hasDerivAt_id' s).sub (h₁.mul h₂)).const_mul Y)).congr_deriv ?_
  simp only [angleSlope, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination Y * (sin_sq_add_cos_sq s)

/-- The derivative changes sign precisely once in the first arch. -/
theorem angleSlope_cut {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ c ∈ Ioo (0 : ℝ) (π / 2), angleSlope X Y c = 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) c, 0 < angleSlope X Y s) ∧
      (∀ s ∈ Ioo c π, angleSlope X Y s < 0) := by
  have hc : Continuous (angleSlope X Y) := by unfold angleSlope; fun_prop
  have hzero : 0 ∈ Ioo (angleSlope X Y (π / 2)) (angleSlope X Y 0) := by
    simp [angleSlope, hX, hY]
  obtain ⟨c, hcm, hc0⟩ := intermediate_value_Ioo' pi_div_two_pos.le hc.continuousOn hzero
  have hhalf : π / 2 < π := half_lt_self pi_pos
  have hanti : StrictAntiOn (angleSlope X Y) (Icc 0 (π / 2)) := by
    intro u hu v hv huv
    have hcos := strictAntiOn_cos ⟨hu.1, hu.2.trans hhalf.le⟩ ⟨hv.1, hv.2.trans hhalf.le⟩ huv
    have hsin := sin_lt_sin_of_lt_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans hu.1) hv.2 huv
    exact sub_lt_sub (mul_lt_mul_of_pos_left hcos hX) (mul_lt_mul_of_pos_left hsin hY)
  have hci : c ∈ Icc 0 (π / 2) := ⟨hcm.1.le, hcm.2.le⟩
  refine ⟨c, hcm, hc0, ?_, ?_⟩
  · intro s hs
    exact hc0 ▸ hanti ⟨hs.1.le, hs.2.le.trans hci.2⟩ hci hs.2
  · intro s hs
    rcases le_total s (π / 2) with h | h
    · exact hc0 ▸ hanti hci ⟨hci.1.trans hs.1.le, h⟩ hs.1
    · have hcos := cos_nonpos_of_pi_div_two_le_of_le h
        (hs.2.le.trans (le_add_of_nonneg_right pi_div_two_pos.le))
      have hsin := sin_pos_of_pos_of_lt_pi (hcm.1.trans hs.1) hs.2
      exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hX.le hcos).trans_lt
        (mul_pos hY hsin))

/-- For every strictly lower target to the right, there is exactly one non-cusp solution. -/
theorem existsUnique_angle {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃! s : ℝ, s ∈ Ioo (0 : ℝ) π ∧ angleResidual X Y s = 0 := by
  obtain ⟨c, hcm, _, hpos, hneg⟩ := angleSlope_cut hX hY
  have hcπ := hcm.2.trans (half_lt_self pi_pos)
  have hcont : Continuous (angleResidual X Y) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_angleResidual X Y t).continuousAt
  have hinc : StrictMonoOn (angleResidual X Y) (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_angleResidual X Y s).deriv]
    exact mul_pos (mul_pos two_pos (sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans hcπ))) (hpos s hs)
  have hdec : StrictAntiOn (angleResidual X Y) (Icc c π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_angleResidual X Y s).deriv]
    exact mul_neg_of_pos_of_neg
      (mul_pos two_pos (sin_pos_of_pos_of_lt_pi (hcm.1.trans hs.1) hs.2)) (hneg s hs)
  have hleft (s : ℝ) (hs : 0 < s) (hsc : s ≤ c) : 0 < angleResidual X Y s := by
    have h := hinc (left_mem_Icc.mpr hcm.1.le) ⟨hs.le, hsc⟩ hs
    simpa only [angleResidual, sin_zero, cos_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, sub_zero] using h
  have hend : angleResidual X Y π < 0 := by
    simpa [angleResidual] using mul_pos hY pi_pos
  have hz : 0 ∈ Ioo (angleResidual X Y π) (angleResidual X Y c) :=
    ⟨hend, hleft c hcm.1 le_rfl⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo' hcπ.le hcont.continuousOn hz
  refine ⟨s, ⟨⟨hcm.1.trans hs.1, hs.2⟩, hs0⟩, ?_⟩
  rintro t ⟨ht, ht0⟩
  have hct : c < t := lt_of_not_ge fun h => (hleft t ht.1 h).ne' ht0
  exact hdec.injOn ⟨hct.le, ht.2.le⟩ ⟨hs.1.le, hs.2.le⟩ (ht0.trans hs0.symm)

/-- The standard cycloid of radius R at rolling angle 2s. -/
def cycloidPoint (R s : ℝ) : ℝ × ℝ :=
  (2 * R * (s - sin s * cos s), 2 * R * sin s ^ 2)

theorem cycloidPoint_doubleAngle (R s : ℝ) :
    cycloidPoint R s = (R * (2 * s - sin (2 * s)), R * (1 - cos (2 * s))) := by
  rw [sin_two_mul, cos_two_mul_eq_one_sub]
  apply Prod.ext <;> simp only [cycloidPoint] <;> ring

/-- For the unique non-cusp intersection the target fixes the radius. -/
theorem radius_hits_target {X Y s : ℝ} (hs : s ∈ Ioo (0 : ℝ) π)
    (hz : angleResidual X Y s = 0) :
    cycloidPoint (Y / (2 * sin s ^ 2)) s = (X, Y) := by
  have hp : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  unfold angleResidual at hz
  apply Prod.ext <;> simp only [cycloidPoint]
  · field_simp
    linear_combination -hz
  · field_simp

/-- Newton's construction in coordinates. For any reference radius R₀, the point Q
lies on ray AB, and the dilation by R/R₀ takes Q to B. The scale is also AB/AQ. -/
theorem newton_similarity {X Y R₀ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hR₀ : 0 < R₀) :
    ∃ s ∈ Ioo (0 : ℝ) π, angleResidual X Y s = 0 ∧
      let R := Y / (2 * sin s ^ 2)
      let Q := cycloidPoint R₀ s
      0 < R ∧ cycloidPoint R s = (X, Y) ∧
      Q = (R₀ / R * X, R₀ / R * Y) ∧ (R / R₀ * Q.1, R / R₀ * Q.2) = (X, Y) ∧
      √(X ^ 2 + Y ^ 2) / √(Q.1 ^ 2 + Q.2 ^ 2) = R / R₀ := by
  obtain ⟨s, ⟨hs, hz⟩, _⟩ := existsUnique_angle hX hY
  refine ⟨s, hs, hz, ?_⟩
  let R := Y / (2 * sin s ^ 2)
  let Q := cycloidPoint R₀ s
  have hp := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hR : 0 < R := by unfold R; positivity
  have hB : cycloidPoint R s = (X, Y) := radius_hits_target hs hz
  have hQ : Q = (R₀ / R * X, R₀ / R * Y) := by
    have hx : X = 2 * R * (s - sin s * cos s) := (congrArg Prod.fst hB).symm
    have hy : Y = 2 * R * sin s ^ 2 := (congrArg Prod.snd hB).symm
    rw [hx, hy]
    apply Prod.ext <;> simp only [Q, cycloidPoint] <;> field_simp
  refine ⟨hR, hB, hQ, ?_, ?_⟩
  · change (R / R₀ * Q.1, R / R₀ * Q.2) = (X, Y)
    rw [hQ]
    apply Prod.ext <;> dsimp <;> field_simp
  · change √(X ^ 2 + Y ^ 2) / √(Q.1 ^ 2 + Q.2 ^ 2) = R / R₀
    have hl : Q.1 ^ 2 + Q.2 ^ 2 = (R₀ / R) ^ 2 * (X ^ 2 + Y ^ 2) := by
      rw [hQ]
      dsimp
      ring
    rw [hl, sqrt_mul (sq_nonneg _), sqrt_sq (div_pos hR₀ hR).le]
    have hb : 0 < √(X ^ 2 + Y ^ 2) := by positivity
    field_simp

/-- Explicit radius, time scale, and duration from the target. -/
theorem newton_parameters {g X Y : ℝ} (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) :
    ∃ s ∈ Ioo (0 : ℝ) π, angleResidual X Y s = 0 ∧
      let R := Y / (2 * sin s ^ 2)
      let a := √(R / g)
      let T := 2 * a * s
      0 < R ∧ 0 < a ∧ 0 < T ∧ g * a ^ 2 = R ∧ cycloidPoint (g * a ^ 2) s = (X, Y) := by
  obtain ⟨s, ⟨hs, hz⟩, _⟩ := existsUnique_angle hX hY
  refine ⟨s, hs, hz, ?_⟩
  let R := Y / (2 * sin s ^ 2)
  let a := √(R / g)
  have hp := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hR : 0 < R := by unfold R; positivity
  have ha : 0 < a := sqrt_pos.mpr (div_pos hR hg)
  have hr : g * a ^ 2 = R := by
    unfold a
    rw [sq_sqrt (div_pos hR hg).le]
    field_simp
  refine ⟨hR, ha, mul_pos (mul_pos two_pos ha) hs.1, hr, ?_⟩
  change cycloidPoint (g * a ^ 2) s = (X, Y)
  rw [hr]
  exact radius_hits_target hs hz

/-- The endpoint equations in the coordinates used for trajectories. -/
theorem exists_parameters {g X Y : ℝ} (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) :
    ∃ a s : ℝ, 0 < a ∧ 0 < s ∧ s < π ∧
      X = 2 * g * a ^ 2 * (s - sin s * cos s) ∧ Y = 2 * g * a ^ 2 * sin s ^ 2 := by
  obtain ⟨s, hs, _, _, ha, _, _, he⟩ := newton_parameters hg hX hY
  refine ⟨√(Y / (2 * sin s ^ 2) / g), s, ha, hs.1, hs.2, ?_, ?_⟩
  · simpa only [cycloidPoint, mul_assoc] using (congrArg Prod.fst he).symm
  · simpa only [cycloidPoint, mul_assoc] using (congrArg Prod.snd he).symm

end Papers.newton_brachistochrone_1697
