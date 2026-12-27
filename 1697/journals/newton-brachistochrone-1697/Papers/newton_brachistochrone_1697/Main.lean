/-
Copyright (c) 2026 Hirofumi Nakano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hirofumi Nakano

Source: Isaac Newton, Epistola missa, Acta Eruditorum (1697), 223–224, public domain.
https://archive.org/details/s1id13206640/page/223/mode/1up
-/
module

public import Papers.newton_brachistochrone_1697.Rigidity
public import Papers.newton_brachistochrone_1697.Vertical
public import Papers.newton_brachistochrone_1697.Radial

/-!
# Newton's two problems, Acta Eruditorum, May 1697

Problem I is solved below in physical time. The similarity construction is in
`newton_similarity`. The global comparison is a modern proof (see Comparison),
not a proof printed by Newton. For Problem II see `problemII` in Radial, and
the two recurrences and general Newton identities in PowerSums.
-/

@[expose] public section
noncomputable section

open Real Set

namespace Papers.newton_brachistochrone_1697

variable {g X Y T a s : ℝ} {x y : ℝ → ℝ}

/-- A witnessed minimum over all admissible motions to the given endpoint. -/
def Fastest (g X Y T : ℝ) (x y : ℝ → ℝ) : Prop :=
  Motion g T X Y x y ∧ ∀ {D : ℝ} {u v : ℝ → ℝ}, Motion g D X Y u v → T ≤ D

/-- Uniqueness concerns the flight interval. Values outside it are not physical data. -/
def UniqueFastest (g X Y T : ℝ) (x y : ℝ → ℝ) : Prop :=
  Fastest g X Y T x y ∧ ∀ {u v : ℝ → ℝ}, Motion g T X Y u v →
    EqOn u x (Icc 0 T) ∧ EqOn v y (Icc 0 T)

/-- Endpoints on the open first arch, including those beyond the bottom. -/
theorem cycloid_optimal (hg : 0 < g) (ha : 0 < a) (hs : 0 < s) (hπ : s < π)
    (hX : X = 2 * g * a ^ 2 * (s - sin s * cos s))
    (hY : Y = 2 * g * a ^ 2 * sin s ^ 2) :
    UniqueFastest g X Y (2 * a * s) (cycloidX g a) (cycloidY g a) := by
  refine ⟨⟨?_, fun m ↦ m.time_lower_bound hg ha hs hπ hX hY⟩,
    fun m ↦ m.unique_cycloid hg ha hs hπ hX hY⟩
  rw [hX, hY]
  exact cycloidMotion hg ha hs

/-- Problem I in the right half-plane. Both the selected angle and the optimal
time-parametrized trajectory are unique. The radius and time are explicit. -/
theorem problemI (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) :
    ∃! s : ℝ, s ∈ Ioo 0 π ∧ angleResidual X Y s = 0 ∧
      let R := Y / (2 * sin s ^ 2)
      let a := √(R / g)
      let T := 2 * a * s
      0 < R ∧ 0 < a ∧ 0 < T ∧ g * a ^ 2 = R ∧
        UniqueFastest g X Y T (cycloidX g a) (cycloidY g a) := by
  obtain ⟨s, hs, hz, hR, ha, hT, he, hp⟩ := newton_parameters hg hX hY
  refine ⟨s, ⟨hs, hz, hR, ha, hT, he, ?_⟩, ?_⟩
  · apply cycloid_optimal hg ha hs.1 hs.2
    · simpa only [cycloidPoint, mul_assoc] using (congrArg Prod.fst hp).symm
    · simpa only [cycloidPoint, mul_assoc] using (congrArg Prod.snd hp).symm
  · intro u hu
    exact (existsUnique_angle hX hY).unique ⟨hu.1, hu.2.1⟩ ⟨hs, hz⟩

/-- Reflection gives an equivalent minimization problem at the opposite abscissa. -/
theorem Fastest.reflect (h : Fastest g X Y T x y) : Fastest g (-X) Y T (-x) y := by
  refine ⟨h.1.reflect, ?_⟩
  intro D u v m
  have hm := m.reflect
  rw [neg_neg] at hm
  exact h.2 hm

/-- Uniqueness also transports through the reflection. -/
theorem UniqueFastest.reflect (h : UniqueFastest g X Y T x y) :
    UniqueFastest g (-X) Y T (-x) y := by
  refine ⟨h.1.reflect, ?_⟩
  intro u v m
  have hm := m.reflect
  rw [neg_neg] at hm
  obtain ⟨hx, hy⟩ := h.2 hm
  exact ⟨fun t ht ↦ neg_eq_iff_eq_neg.mp (hx ht), hy⟩

/-- The left-hand case with the reflected cycloid specified explicitly. -/
theorem problemI_left (hg : 0 < g) (hX : X < 0) (hY : 0 < Y) :
    ∃ a s : ℝ, 0 < a ∧ s ∈ Ioo 0 π ∧
      UniqueFastest g X Y (2 * a * s) (-(cycloidX g a)) (cycloidY g a) := by
  obtain ⟨a, s, ha, hs, hπ, hx, hy⟩ := exists_parameters hg (neg_pos.mpr hX) hY
  refine ⟨a, s, ha, ⟨hs, hπ⟩, ?_⟩
  simpa only [neg_neg] using (cycloid_optimal hg ha hs hπ hx hy).reflect

/-- The complete first arch gives a minimum for endpoints of the same height.
Neither the lower bound nor its attainment divides by the sine of π. -/
theorem level_optimal (hg : 0 < g) (hX : 0 < X) :
    let R := X / (2 * π)
    let a := √(R / g)
    0 < R ∧ 0 < a ∧ g * a ^ 2 = R ∧
      Fastest g X 0 (2 * a * π) (cycloidX g a) (cycloidY g a) := by
  let R := X / (2 * π)
  let a := √(R / g)
  have hR : 0 < R := by unfold R; positivity
  have ha : 0 < a := sqrt_pos.mpr (div_pos hR hg)
  have he : g * a ^ 2 = R := by
    unfold a
    rw [sq_sqrt (div_pos hR hg).le]
    field_simp
  have h : X = 2 * g * a ^ 2 * π := by
    rw [mul_assoc 2, he]
    unfold R
    field_simp
  refine ⟨hR, ha, he, ?_, fun m ↦ m.level_lower_bound hg ha h⟩
  have hm := cycloidMotion hg ha pi_pos
  simpa only [sin_pi, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, ← h] using hm

/-- The origin needs no positive travel time. -/
theorem origin_optimal (g : ℝ) : Fastest g 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨originMotion g, fun m ↦ m.duration⟩

/-- Complete reachability and minimum-time classification for all endpoints. -/
theorem has_fastest_iff (hg : 0 < g) (X Y : ℝ) :
    (∃ T x y, Fastest g X Y T x y) ↔ 0 ≤ Y := by
  constructor
  · rintro ⟨T, x, y, m, _⟩
    rw [← m.endY]
    exact m.depth T ⟨m.duration, le_rfl⟩
  intro hY
  rcases hY.eq_or_lt with he | hy
  · subst Y
    rcases lt_trichotomy X 0 with hx | hx | hx
    · obtain ⟨_, _, _, h⟩ := level_optimal hg (neg_pos.mpr hx)
      have h' := h.reflect
      rw [neg_neg] at h'
      exact ⟨_, _, _, h'⟩
    · subst X
      exact ⟨_, _, _, origin_optimal g⟩
    · obtain ⟨_, _, _, h⟩ := level_optimal hg hx
      exact ⟨_, _, _, h⟩
  · rcases lt_trichotomy X 0 with hx | hx | hx
    · obtain ⟨_, _, _, _, h⟩ := problemI_left hg hx hy
      exact ⟨_, _, _, h.1⟩
    · subst X
      exact ⟨_, _, _, vertical_optimal hg hy⟩
    · obtain ⟨_, ⟨_, _, _, _, _, _, h⟩, _⟩ := problemI hg hx hy
      exact ⟨_, _, _, h.1⟩

end Papers.newton_brachistochrone_1697
