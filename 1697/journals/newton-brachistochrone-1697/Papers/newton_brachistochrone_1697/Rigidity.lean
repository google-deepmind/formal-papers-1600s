/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.Comparison
public import Papers.newton_brachistochrone_1697.Cycloid

/-!
# Problem I. Equality in the time bound

The limit in the shift is taken at each fixed positive interior time. Constancy
of the unshifted comparison then determines the two velocity components a.e.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Papers.newton_brachistochrone_1697

variable {g a t D X Y s : ℝ} {x y : ℝ → ℝ}

/-- First let the time shift tend to zero from above at a fixed positive time. -/
theorem Motion.comparison_nonpos (m : Motion g D X Y x y) (hg : 0 < g) (ha : 0 < a)
    (ht : 0 < t) (htD : t ≤ D) (htπ : t < 2 * a * π) : comparison g a 0 x y t ≤ 0 := by
  have hne : sin ((t + 0) / (2 * a)) ≠ 0 := by
    have hb := shift_angle (e := 0) (l := t) (r := t) (u := t) ha
      (by simpa) (by simpa) ⟨le_rfl, le_rfl⟩
    exact (sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  have hc : ContinuousAt (fun e ↦ comparison g a e x y t) 0 := by
    unfold comparison
    fun_prop (disch := exact hne)
  apply le_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htπ)] with e he
  have h := m.comparison_le (e := e) hg ha le_rfl ht.le htD
    (by simpa using he.1) (by linarith [he.2])
  have hstart : comparison g a e x y 0 = 0 := by simp [comparison, m.startX, m.startY]
  exact h.trans_eq hstart

/-- Comparing backwards from the target gives the opposite inequality. -/
theorem Motion.comparison_zero (m : Motion g (2 * a * s) X Y x y)
    (hg : 0 < g) (ha : 0 < a) (hs : 0 < s) (hπ : s < π)
    (hX : X = 2 * g * a ^ 2 * (s - sin s * cos s))
    (hY : Y = 2 * g * a ^ 2 * sin s ^ 2) :
    EqOn (comparison g a 0 x y) (fun _ ↦ 0) (Ioo 0 (2 * a * s)) := by
  intro u hu
  have hlt := mul_lt_mul_of_pos_left hπ (show 0 < 2 * a by positivity)
  refine le_antisymm (m.comparison_nonpos hg ha hu.1 hu.2.le (hu.2.trans hlt)) ?_
  have hle := m.comparison_le (e := 0) hg ha hu.1.le hu.2.le le_rfl
    (by simpa using hu.1) (by simpa using hlt)
  rw [m.comparison_end ha hs hπ hX hY (add_zero _), sub_self, mul_zero] at hle
  exact hle

/-- Each square must vanish, independently of how much energy the speed
constraint would otherwise have permitted the competitor to leave unused. -/
theorem velocity_rigidity (ha : 0 < a) (ht : 0 < t) (htπ : t < 2 * a * π)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hb : deriv x t ^ 2 + deriv y t ^ 2 ≤ 2 * g * y t)
    (hc : HasDerivAt (comparison g a 0 x y) 0 t) :
    HasDerivAt (x - cycloidX g a) 0 t ∧ HasDerivAt (y - cycloidY g a) 0 t := by
  have hu : 0 < t / (2 * a) := by positivity
  have hv : t / (2 * a) < π := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm π])
  have hn : sin ((t + 0) / (2 * a)) ≠ 0 := by
    rw [add_zero]
    exact (sin_pos_of_pos_of_lt_pi hu hv).ne'
  have hi := comparison_identity (g := g) ha hx hy hn
  rw [hc.deriv, mul_zero, add_zero] at hi
  have hslack : 0 ≤ 2 * g * y t - deriv x t ^ 2 - deriv y t ^ 2 := by linarith
  have hsq := (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    hslack).mp hi.symm
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq.1
  exact ⟨(hx.hasDerivAt.sub (hasDerivAt_cycloidX ha t)).congr_deriv (sq_eq_zero_iff.mp h₁),
    (hy.hasDerivAt.sub (hasDerivAt_cycloidY ha t)).congr_deriv (sq_eq_zero_iff.mp h₂)⟩

/-- Recover pointwise equality on the closed interval, using the common
initial value to fix the integration constant. -/
theorem eqOn_of_ac_difference (hx : AbsolutelyContinuousOnInterval x 0 D)
    (hy : AbsolutelyContinuousOnInterval y 0 D) (h₀ : x 0 = y 0)
    (hd : ∀ᵐ u : ℝ, u ∈ uIcc 0 D → HasDerivAt (x - y) 0 u) : EqOn x y (Icc 0 D) := by
  obtain ⟨c, hc⟩ := (hx.sub hy).const_of_ae_hasDerivAt_zero hd
  have hz := hc 0 left_mem_uIcc
  simp only [Pi.sub_apply, h₀, sub_self] at hz
  intro u hu
  exact sub_eq_zero.mp ((hc u (Icc_subset_uIcc hu)).trans hz.symm)

/-- Rigidity in the lower bound. Equality holds at every time, including the
initial cusp and the endpoint, even for paths allowed to stop or reverse. -/
theorem Motion.unique_cycloid (m : Motion g (2 * a * s) X Y x y)
    (hg : 0 < g) (ha : 0 < a) (hs : 0 < s) (hπ : s < π)
    (hX : X = 2 * g * a ^ 2 * (s - sin s * cos s))
    (hY : Y = 2 * g * a ^ 2 * sin s ^ 2) :
    EqOn x (cycloidX g a) (Icc 0 (2 * a * s)) ∧
    EqOn y (cycloidY g a) (Icc 0 (2 * a * s)) := by
  have hz := m.comparison_zero hg ha hs hπ hX hY
  have hd : ∀ᵐ u : ℝ, u ∈ uIcc 0 (2 * a * s) →
      HasDerivAt (x - cycloidX g a) 0 u ∧ HasDerivAt (y - cycloidY g a) 0 u := by
    filter_upwards [m.acX.ae_differentiableAt, m.acY.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).mp m.speed, volume.ae_ne 0,
      volume.ae_ne (2 * a * s)] with u hx hy hb hn hn'
    intro hu
    have hu' := hu
    rw [uIcc_of_le m.duration] at hu'
    have hl := lt_of_le_of_ne hu'.1 (Ne.symm hn)
    have hr := lt_of_le_of_ne hu'.2 hn'
    have hlt := hr.trans (mul_lt_mul_of_pos_left hπ (show 0 < 2 * a by positivity))
    have hc : HasDerivAt (comparison g a 0 x y) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (hz.eventuallyEq_of_mem (Ioo_mem_nhds hl hr))
    exact velocity_rigidity ha hl hlt (hx hu) (hy hu) (hb hu') hc
  have c := cycloidMotion hg ha hs
  exact ⟨eqOn_of_ac_difference m.acX c.acX (m.startX.trans c.startX.symm)
      (hd.mono fun _ h hu ↦ (h hu).1),
    eqOn_of_ac_difference m.acY c.acY (m.startY.trans c.startY.symm)
      (hd.mono fun _ h hu ↦ (h hu).2)⟩

end Papers.newton_brachistochrone_1697
