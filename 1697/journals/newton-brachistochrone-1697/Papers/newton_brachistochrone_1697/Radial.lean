/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.PowerSums
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem II. Realizing the coefficient conditions by plane curves

For each oriented unit vector we identify *all* real coordinates on its line
that belong to the trace of a positive radial graph. In particular every line
has exactly two intersections. The two possible readings of distance, signed
and unsigned, differ at odd exponents. The witnesses below are modern examples.
-/

@[expose] public section

noncomputable section

namespace Papers.newton_brachistochrone_1697

/-- A radial graph with the pole at the origin of the complex plane. -/
def radialPoint (r : Circle → ℝ) (w : Circle) : ℂ := (r w : ℂ) * (w : ℂ)

/-- Positive continuous radii, defined in every direction. -/
def PositiveRadial (r : Circle → ℝ) : Prop := Continuous r ∧ ∀ w, 0 < r w

variable {r : Circle → ℝ}

/-- For a unit direction the real parameter is the signed Euclidean distance. -/
theorem line_norm (t : ℝ) (w : Circle) : ‖(t : ℂ) * (w : ℂ)‖ = |t| := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A positive radial graph recovers its radius from the point. -/
theorem PositiveRadial.norm_point (hr : PositiveRadial r) (w : Circle) :
    ‖radialPoint r w‖ = r w := by
  rw [radialPoint, line_norm, abs_of_pos (hr.2 w)]

/-- Such a graph is a simple closed curve. Its direction parameter is injective
because equal points have equal strictly positive radii. -/
theorem PositiveRadial.closedEmbedding (hr : PositiveRadial r) :
    Topology.IsClosedEmbedding (radialPoint r) := by
  have hw : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  have hc : Continuous (radialPoint r) := (Complex.continuous_ofReal.comp hr.1).mul hw
  apply hc.isClosedEmbedding
  intro z w he
  have h : r z = r w := by rw [← hr.norm_point, he, hr.norm_point]
  unfold radialPoint at he
  rw [← h] at he
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr.2 z).ne') he)

/-- The whole line in direction w intersects the graph at precisely the
positive coordinate r(w) and the negative coordinate -r(-w). -/
theorem PositiveRadial.intersections (hr : PositiveRadial r) (w : Circle) (t : ℝ) :
    (t : ℂ) * (w : ℂ) ∈ Set.range (radialPoint r) ↔ t = r w ∨ t = -r (-w) := by
  constructor
  · rintro ⟨z, hz⟩
    have hnorm : r z = |t| := by rw [← hr.norm_point, hz, line_norm]
    have hn : (r z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.2 z).ne'
    unfold radialPoint at hz
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hnorm
      rw [← hnorm] at hz
      have he : z = w := Circle.ext (mul_left_cancel₀ hn hz)
      exact Or.inl (hnorm.symm.trans (congrArg r he))
    · rw [abs_of_nonpos ht] at hnorm
      have he : z = -w := by
        apply Circle.ext
        apply mul_left_cancel₀ hn
        rw [hz, hnorm, Complex.ofReal_neg, Circle.coe_neg, neg_mul_neg]
      right
      rw [← he, hnorm, neg_neg]
  · rintro (rfl | rfl)
    · exact ⟨w, rfl⟩
    · exact ⟨-w, by rw [radialPoint, Circle.coe_neg, Complex.ofReal_neg, neg_mul, mul_neg]⟩

/-- Each line has two actual distinct roots and its quadratic is equivalent to
membership in the curve. The coefficients are in the same signed coordinate. -/
theorem PositiveRadial.secant (hr : PositiveRadial r) (w : Circle) :
    let u := r w
    let v := -r (-w)
    let q := -(u + v)
    let p := u * v
    0 < u ∧ v < 0 ∧ u ≠ v ∧
      (u ^ 2 + q * u + p = 0 ∧ v ^ 2 + q * v + p = 0) ∧
      ∀ t : ℝ, (t : ℂ) * (w : ℂ) ∈ Set.range (radialPoint r) ↔
        t ^ 2 + q * t + p = 0 := by
  have hu := hr.2 w
  have hv := neg_neg_of_pos (hr.2 (-w))
  refine ⟨hu, hv, (hv.trans hu).ne', quadratic_roots _ _ rfl rfl, fun t ↦ ?_⟩
  exact (hr.intersections w t).trans (quadratic_root_iff _ _ t).symm

/-- Positive radial candidate with prescribed sum c and varying first projection. -/
def projectedRadius (k : ℕ) (c b : ℝ) (w : Circle) : ℝ :=
  (c / 2 + b * (w : ℂ).re) ^ (k : ℝ)⁻¹

variable {c b : ℝ} {k : ℕ}

/-- All radicands stay strictly positive, including the direction of real part -1. -/
theorem projection_pos (hb : 0 < b) (hbc : b < c / 2) (w : Circle) :
    0 < c / 2 + b * (w : ℂ).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (w : ℂ))).1
  rw [Circle.norm_coe] at h
  linarith [mul_le_mul_of_nonneg_left h hb.le]

/-- The prescribed real root gives a positive continuous radius. -/
theorem projectedRadius_positive (k : ℕ) (hb : 0 < b) (hbc : b < c / 2) :
    PositiveRadial (projectedRadius k c b) := by
  have hw : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  have hf : Continuous (fun w : Circle ↦ c / 2 + b * (w : ℂ).re) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp hw))
  exact ⟨hf.rpow_const (fun w ↦ Or.inl (projection_pos hb hbc w).ne'),
    fun w ↦ Real.rpow_pos_of_pos (projection_pos hb hbc w) _⟩

/-- The exponent k must be positive for the root to be inverted. -/
theorem projectedRadius_pow (hk : 0 < k) (hb : 0 < b) (hbc : b < c / 2) (w : Circle) :
    projectedRadius k c b w ^ k = c / 2 + b * (w : ℂ).re :=
  Real.rpow_inv_natCast_pow (projection_pos hb hbc w).le hk.ne'

/-- These examples are not circles centered at the pole. -/
theorem projectedRadius_asymmetric (hk : 0 < k) (hb : 0 < b) (hbc : b < c / 2) :
    projectedRadius k c b 1 ≠ projectedRadius k c b (-1) := by
  intro he
  have h := congrArg (fun a : ℝ ↦ a ^ k) he
  change projectedRadius k c b 1 ^ k = projectedRadius k c b (-1) ^ k at h
  rw [projectedRadius_pow hk hb hbc, projectedRadius_pow hk hb hbc, Circle.coe_neg,
    Circle.coe_one, Complex.neg_re, Complex.one_re] at h
  linarith

/-- The positive radii at opposite points have complementary kth powers. -/
theorem projectedRadius_complement (hk : 0 < k) (hb : 0 < b) (hbc : b < c / 2) (w : Circle) :
    projectedRadius k c b w ^ k + projectedRadius k c b (-w) ^ k = c := by
  rw [projectedRadius_pow hk hb hbc, projectedRadius_pow hk hb hbc, Circle.coe_neg,
    Complex.neg_re]
  ring

/-- An even power gives exactly the prescribed constant for signed distances.
The assumptions imply c is strictly positive. -/
theorem even_directed_curve (hk : 0 < k) (he : Even k) (hb : 0 < b) (hbc : b < c / 2) :
    let ρ := projectedRadius k c b
    PositiveRadial ρ ∧ ∀ w : Circle, ρ w ^ k + (-ρ (-w)) ^ k = c := by
  refine ⟨projectedRadius_positive k hb hbc, fun w ↦ ?_⟩
  rw [he.neg_pow]
  exact projectedRadius_complement hk hb hbc w

/-- With unsigned distances the construction works for every positive exponent,
including every odd exponent. -/
theorem unsigned_curve (hk : 0 < k) (hb : 0 < b) (hbc : b < c / 2) :
    let ρ := projectedRadius k c b
    PositiveRadial ρ ∧ ∀ w : Circle, |ρ w| ^ k + |-ρ (-w)| ^ k = c := by
  have hp := projectedRadius_positive k hb hbc
  refine ⟨hp, fun w ↦ ?_⟩
  rw [abs_neg, abs_of_pos (hp.2 w), abs_of_pos (hp.2 (-w))]
  exact projectedRadius_complement hk hb hbc w

/-- Reversing the oriented unit vector negates an odd signed sum. A value
independent of all oriented directions can therefore only be zero. -/
theorem odd_constant_zero (ho : Odd k) (h : ∀ w : Circle, r w ^ k + (-r (-w)) ^ k = c) :
    c = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  rw [ho.neg_pow] at h₁
  rw [neg_neg, ho.neg_pow] at h₂
  linarith

/-- Every centrally symmetric radial graph realizes this necessary zero. -/
theorem odd_symmetric_sum (ho : Odd k) (hs : ∀ w, r w = r (-w)) (w : Circle) :
    r w ^ k + (-r (-w)) ^ k = 0 := by
  rw [ho.neg_pow, ← hs w, add_neg_cancel]

/-- A circle witnesses existence at every positive odd exponent. -/
theorem odd_directed_curve (ho : Odd k) :
    ∃ ρ : Circle → ℝ, PositiveRadial ρ ∧ (∀ w, ρ w = ρ (-w)) ∧
      ∀ w, ρ w ^ k + (-ρ (-w)) ^ k = 0 := by
  exact ⟨fun _ ↦ 1, ⟨continuous_const, fun _ ↦ one_pos⟩, fun _ ↦ rfl,
    odd_symmetric_sum ho (fun _ ↦ rfl)⟩

/-- Every positive prescribed constant can actually be attained. Taking b = c/4
gives one graph for unsigned distances and also for even signed powers. -/
theorem prescribed_power_curve (hk : 0 < k) (hc : 0 < c) :
    ∃ ρ : Circle → ℝ, PositiveRadial ρ ∧ ρ 1 ≠ ρ (-1) ∧
      (∀ w, |ρ w| ^ k + |-ρ (-w)| ^ k = c) ∧
      (Even k → ∀ w, ρ w ^ k + (-ρ (-w)) ^ k = c) := by
  have hb : 0 < c / 4 := by positivity
  have hbc : c / 4 < c / 2 := by linarith
  exact ⟨projectedRadius k c (c / 4), projectedRadius_positive k hb hbc,
    projectedRadius_asymmetric hk hb hbc, (unsigned_curve hk hb hbc).2,
    fun he ↦ (even_directed_curve hk he hb hbc).2⟩

/-- Newton's auxiliary transversal can be chosen to be the line with real part
one. Its signed coordinate from the point 1 is the ratio of imaginary to real
part. In the parallel direction use the transversal with imaginary part one.
These coordinates locate the line, while its orientation is supplied by w. -/
theorem newton_transversal (w : Circle) :
    let z := (w : ℂ)
    (z.re ≠ 0 ∧ ∃ t : ℝ, ((t : ℂ) * z).re = 1 ∧ ((t : ℂ) * z).im = z.im / z.re) ∨
      (z.im ≠ 0 ∧ ∃ t : ℝ, ((t : ℂ) * z).im = 1 ∧ ((t : ℂ) * z).re = z.re / z.im) := by
  by_cases h : (w : ℂ).re = 0
  · have hn : (w : ℂ).im ≠ 0 := by
      intro hm
      exact w.coe_ne_zero (Complex.ext h hm)
    right
    refine ⟨hn, (w : ℂ).im⁻¹, ?_, ?_⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, hn, div_eq_mul_inv, mul_comm]
  · left
    refine ⟨h, (w : ℂ).re⁻¹, ?_, ?_⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, h, div_eq_mul_inv, mul_comm]

/-- A single curve with the specified relation on its two actual, oppositely
signed intersection coordinates. The same curve works for every line. -/
def RealizesSecants (r : Circle → ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  PositiveRadial r ∧ Topology.IsClosedEmbedding (radialPoint r) ∧
    ∀ w : Circle, ∃ u v q p : ℝ, 0 < u ∧ v < 0 ∧ q = -(u + v) ∧ p = u * v ∧
      (∀ t : ℝ, (t : ℂ) * (w : ℂ) ∈ Set.range (radialPoint r) ↔ t = u ∨ t = v) ∧
      (∀ t : ℝ, t ^ 2 + q * t + p = 0 ↔ t = u ∨ t = v) ∧ P u v

/-- The root and intersection equivalences identify the complete secant. -/
theorem PositiveRadial.realizes (hr : PositiveRadial r) {P : ℝ → ℝ → Prop}
    (h : ∀ w, P (r w) (-r (-w))) : RealizesSecants r P :=
  ⟨hr, hr.closedEmbedding, fun w ↦ ⟨r w, -r (-w), -(r w + -r (-w)), r w * -r (-w),
    hr.2 w, neg_neg_of_pos (hr.2 (-w)), rfl, rfl, hr.intersections w,
    quadratic_root_iff _ _, h w⟩⟩

/-- Problem II. A single asymmetric curve realizes any prescribed positive
unsigned sum, also directed when the power is even. At odd powers a symmetric
curve realizes the only possible constant directed sum, namely zero. -/
theorem problemII (hk : 0 < k) (hc : 0 < c) :
    (∃ ρ : Circle → ℝ, ρ 1 ≠ ρ (-1) ∧
      RealizesSecants ρ (fun u v ↦ |u| ^ k + |v| ^ k = c ∧ (Even k → u ^ k + v ^ k = c))) ∧
    (Odd k → ∃ σ : Circle → ℝ, (∀ w, σ w = σ (-w)) ∧
      RealizesSecants σ (fun u v ↦ u ^ k + v ^ k = 0)) := by
  obtain ⟨ρ, hp, ha, hu, he⟩ := prescribed_power_curve hk hc
  refine ⟨⟨ρ, ha, hp.realizes fun w ↦ ⟨hu w, fun h ↦ he h w⟩⟩, fun ho ↦ ?_⟩
  obtain ⟨σ, hs, hsym, hsum⟩ := odd_directed_curve ho
  exact ⟨σ, hsym, hs.realizes hsum⟩

end Papers.newton_brachistochrone_1697
