/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1Loop

/-!
# Local `2×2` Crossing-Window Linearization for Inscribed Polygons

Near each transverse self-crossing `γ(t₁) = γ(t₂)` (`cross2 (vel t₁) (vel t₂) ≠ 0`), elementary
`2×2` Cramer's-rule linearization proves:
1. **Uniqueness & strict interiority (`crossing_window_unique`):** the ONLY pair of nearby chords
   that intersect is the unique pair straddling `(t₁, t₂)`, they meet strictly in their open
   interiors, and their intersection point lies within `2 * v_max * h` of `γ(t₁)`.
2. **Existence & sign preservation (`crossing_window_exists`):** that straddling pair DOES
   intersect strictly in its open interior, with `cross2` matching the exact sign of
   `cross2 (vel t₁) (vel t₂)`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace RegularC1ClosedCurve

variable (γ : RegularC1ClosedCurve)

/-- **Local Crossing-Window Uniqueness & Interiority:**
near a transverse crossing `pos t₁ = pos t₂` (`D = cross2 (vel t₁) (vel t₂) ≠ 0`), if two chords
`[pos a, pos (a + h)]` (near `t₁`) and `[pos a', pos (a' + h)]` (near `t₂`) share a point `p`,
and their grid endpoints stay `≥ c_gap * h` from `t₁` and `t₂`, then `a < t₁ < a + h`,
`a' < t₂ < a' + h`, `p` lies strictly in BOTH open segments, and `dist p (pos t₁) ≤ 2 * v_max * h`. -/
theorem crossing_window_unique {v_max t₁ t₂ δ c_gap h a a' s s' : ℝ}
    (hv_max : 0 < v_max) (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2)
    (hpos_eq : γ.pos t₁ = γ.pos t₂)
    (hD : cross2 (γ.vel t₁) (γ.vel t₂) ≠ 0)
    (hc_pos : 0 < c_gap) (hh_pos : 0 < h)
    (hvar1 : ∀ τ : ℝ, |τ - t₁| ≤ δ →
      |(γ.vel τ).1 - (γ.vel t₁).1| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.vel τ).2 - (γ.vel t₁).2| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (hvar2 : ∀ τ : ℝ, |τ - t₂| ≤ δ →
      |(γ.vel τ).1 - (γ.vel t₂).1| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
      |(γ.vel τ).2 - (γ.vel t₂).2| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max))
    (ha_in : |a - t₁| ≤ δ ∧ |a + h - t₁| ≤ δ)
    (ha'_in : |a' - t₂| ≤ δ ∧ |a' + h - t₂| ≤ δ)
    (hgap1 : c_gap * h ≤ |a - t₁| ∧ c_gap * h ≤ |a + h - t₁|)
    (hgap2 : c_gap * h ≤ |a' - t₂| ∧ c_gap * h ≤ |a' + h - t₂|)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hmeet : segPos (γ.pos a) (γ.pos (a + h)) s = segPos (γ.pos a') (γ.pos (a' + h)) s') :
    a < t₁ ∧ t₁ < a + h ∧ a' < t₂ ∧ t₂ < a' + h ∧
    0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
    dist (segPos (γ.pos a) (γ.pos (a + h)) s) (γ.pos t₁) ≤ 2 * v_max * h := by
  set D := cross2 (γ.vel t₁) (γ.vel t₂)
  have hD_abs : 0 < |D| := abs_pos.mpr hD
  set C_err : ℝ := min (1 / 8) (c_gap / 16)
  have hC_pos : 0 < C_err := lt_min (by norm_num) (by positivity)
  have hC_8 : C_err ≤ 1 / 8 := min_le_left _ _
  have hC_16 : C_err ≤ c_gap / 16 := min_le_right _ _
  set ε : ℝ := |D| * C_err / (2 * v_max)
  have hε_eq : 2 * v_max * ε / |D| = C_err := by
    dsimp only [ε]; field_simp [hv_max.ne', hD_abs.ne']
  have hv1_1 : |(γ.vel t₁).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd t₁)
  have hv1_2 : |(γ.vel t₁).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd t₁)
  have hv2_1 : |(γ.vel t₂).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd t₂)
  have hv2_2 : |(γ.vel t₂).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd t₂)
  let u₁ : ℝ × ℝ → ℝ := fun q => cross2 (sub2 q (γ.pos t₁)) (γ.vel t₂) / D
  let u₂ : ℝ × ℝ → ℝ := fun q => cross2 (γ.vel t₁) (sub2 q (γ.pos t₁)) / D
  -- Linearization bounds along strand 1 (`|x - t₁| ≤ δ`).
  have hstr1 : ∀ x : ℝ, |x - t₁| ≤ δ →
      |u₁ (γ.pos x) - (x - t₁)| ≤ C_err * |x - t₁| ∧ |u₂ (γ.pos x)| ≤ C_err * |x - t₁| := by
    intro x hx
    have hch : |((γ.pos x).1 - (γ.pos t₁).1) - (x - t₁) * (γ.vel t₁).1| ≤ |x - t₁| * ε ∧
        |((γ.pos x).2 - (γ.pos t₁).2) - (x - t₁) * (γ.vel t₁).2| ≤ |x - t₁| * ε := by
      rcases le_total t₁ x with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact γ.chord_approx hle fun τ hτ => hvar1 τ (by
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          exact (sub_le_sub_right hτ.2 t₁).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hx))
      · have hc := γ.chord_approx hle fun τ hτ => hvar1 τ (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          exact (sub_le_sub_left hτ.1 t₁).trans (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hx))
        rw [abs_sub_comm x t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨by have h := hc.1; rw [← abs_neg]
                  have heq : -((γ.pos x).1 - (γ.pos t₁).1 - (x - t₁) * (γ.vel t₁).1) =
                    (γ.pos t₁).1 - (γ.pos x).1 - (t₁ - x) * (γ.vel t₁).1 := by ring
                  rwa [heq],
               by have h := hc.2; rw [← abs_neg]
                  have heq : -((γ.pos x).2 - (γ.pos t₁).2 - (x - t₁) * (γ.vel t₁).2) =
                    (γ.pos t₁).2 - (γ.pos x).2 - (t₁ - x) * (γ.vel t₁).2 := by ring
                  rwa [heq]⟩
    set e₁ := ((γ.pos x).1 - (γ.pos t₁).1) - (x - t₁) * (γ.vel t₁).1
    set e₂ := ((γ.pos x).2 - (γ.pos t₁).2) - (x - t₁) * (γ.vel t₁).2
    have he_bnd : |e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1| ≤ 2 * v_max * (|x - t₁| * ε) := by
      have h1 : |e₁ * (γ.vel t₂).2| ≤ (|x - t₁| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.1 hv2_2 (abs_nonneg _) (by positivity)
      have h2 : |e₂ * (γ.vel t₂).1| ≤ (|x - t₁| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.2 hv2_1 (abs_nonneg _) (by positivity)
      linarith only [abs_sub (e₁ * (γ.vel t₂).2) (e₂ * (γ.vel t₂).1), h1, h2]
    have he_bnd2 : |(γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁| ≤ 2 * v_max * (|x - t₁| * ε) := by
      have h1 : |(γ.vel t₁).1 * e₂| ≤ v_max * (|x - t₁| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_1 hch.2 (abs_nonneg _) hv_max.le
      have h2 : |(γ.vel t₁).2 * e₁| ≤ v_max * (|x - t₁| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_2 hch.1 (abs_nonneg _) hv_max.le
      linarith only [abs_sub ((γ.vel t₁).1 * e₂) ((γ.vel t₁).2 * e₁), h1, h2]
    constructor
    · have hrew : u₁ (γ.pos x) - (x - t₁) = (e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1) / D := by
        dsimp only [u₁, e₁, e₂]; field_simp [hD]; dsimp only [D]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1| / |D|
          ≤ 2 * v_max * (|x - t₁| * ε) / |D| := div_le_div_of_nonneg_right he_bnd hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₁| := by ring
        _ = C_err * |x - t₁| := by rw [hε_eq]
    · have hrew : u₂ (γ.pos x) = ((γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁) / D := by
        dsimp only [u₂, e₁, e₂]; field_simp [hD]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |(γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁| / |D|
          ≤ 2 * v_max * (|x - t₁| * ε) / |D| := div_le_div_of_nonneg_right he_bnd2 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₁| := by ring
        _ = C_err * |x - t₁| := by rw [hε_eq]
  -- Linearization bounds along strand 2 (`|x - t₂| ≤ δ`, using `γ.pos t₁ = γ.pos t₂`).
  have hstr2 : ∀ x : ℝ, |x - t₂| ≤ δ →
      |u₁ (γ.pos x)| ≤ C_err * |x - t₂| ∧ |u₂ (γ.pos x) - (x - t₂)| ≤ C_err * |x - t₂| := by
    intro x hx
    have hch : |((γ.pos x).1 - (γ.pos t₂).1) - (x - t₂) * (γ.vel t₂).1| ≤ |x - t₂| * ε ∧
        |((γ.pos x).2 - (γ.pos t₂).2) - (x - t₂) * (γ.vel t₂).2| ≤ |x - t₂| * ε := by
      rcases le_total t₂ x with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact γ.chord_approx hle fun τ hτ => hvar2 τ (by
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          exact (sub_le_sub_right hτ.2 t₂).trans (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hx))
      · have hc := γ.chord_approx hle fun τ hτ => hvar2 τ (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          exact (sub_le_sub_left hτ.1 t₂).trans (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hx))
        rw [abs_sub_comm x t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨by have h := hc.1; rw [← abs_neg]
                  have heq : -((γ.pos x).1 - (γ.pos t₂).1 - (x - t₂) * (γ.vel t₂).1) =
                    (γ.pos t₂).1 - (γ.pos x).1 - (t₂ - x) * (γ.vel t₂).1 := by ring
                  rwa [heq],
               by have h := hc.2; rw [← abs_neg]
                  have heq : -((γ.pos x).2 - (γ.pos t₂).2 - (x - t₂) * (γ.vel t₂).2) =
                    (γ.pos t₂).2 - (γ.pos x).2 - (t₂ - x) * (γ.vel t₂).2 := by ring
                  rwa [heq]⟩
    set e₁ := ((γ.pos x).1 - (γ.pos t₂).1) - (x - t₂) * (γ.vel t₂).1
    set e₂ := ((γ.pos x).2 - (γ.pos t₂).2) - (x - t₂) * (γ.vel t₂).2
    have he_bnd : |e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1| ≤ 2 * v_max * (|x - t₂| * ε) := by
      have h1 : |e₁ * (γ.vel t₂).2| ≤ (|x - t₂| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.1 hv2_2 (abs_nonneg _) (by positivity)
      have h2 : |e₂ * (γ.vel t₂).1| ≤ (|x - t₂| * ε) * v_max := by
        rw [abs_mul]; exact mul_le_mul hch.2 hv2_1 (abs_nonneg _) (by positivity)
      linarith only [abs_sub (e₁ * (γ.vel t₂).2) (e₂ * (γ.vel t₂).1), h1, h2]
    have he_bnd2 : |(γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁| ≤ 2 * v_max * (|x - t₂| * ε) := by
      have h1 : |(γ.vel t₁).1 * e₂| ≤ v_max * (|x - t₂| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_1 hch.2 (abs_nonneg _) hv_max.le
      have h2 : |(γ.vel t₁).2 * e₁| ≤ v_max * (|x - t₂| * ε) := by
        rw [abs_mul]; exact mul_le_mul hv1_2 hch.1 (abs_nonneg _) hv_max.le
      linarith only [abs_sub ((γ.vel t₁).1 * e₂) ((γ.vel t₁).2 * e₁), h1, h2]
    constructor
    · have hrew : u₁ (γ.pos x) = (e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1) / D := by
        dsimp only [u₁, e₁, e₂]; rw [hpos_eq]; field_simp [hD]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |e₁ * (γ.vel t₂).2 - e₂ * (γ.vel t₂).1| / |D|
          ≤ 2 * v_max * (|x - t₂| * ε) / |D| := div_le_div_of_nonneg_right he_bnd hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₂| := by ring
        _ = C_err * |x - t₂| := by rw [hε_eq]
    · have hrew : u₂ (γ.pos x) - (x - t₂) = ((γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁) / D := by
        dsimp only [u₂, e₁, e₂]; rw [hpos_eq]; field_simp [hD]; dsimp only [D]; unfold cross2 sub2; ring
      rw [hrew, abs_div]
      calc |(γ.vel t₁).1 * e₂ - (γ.vel t₁).2 * e₁| / |D|
          ≤ 2 * v_max * (|x - t₂| * ε) / |D| := div_le_div_of_nonneg_right he_bnd2 hD_abs.le
        _ = (2 * v_max * ε / |D|) * |x - t₂| := by ring
        _ = C_err * |x - t₂| := by rw [hε_eq]
  -- Combine along the two segments at the intersection point `p`.
  set p := segPos (γ.pos a) (γ.pos (a + h)) s
  set τ₁ := (1 - s) * a + s * (a + h)
  set τ₂ := (1 - s') * a' + s' * (a' + h)
  have h1_a : |a - t₁| ≤ |τ₁ - t₁| + h := by
    have hdiff : |a - τ₁| ≤ h := by
      rw [show a - τ₁ = -(s * h) by dsimp only [τ₁]; ring, abs_neg, abs_mul,
        abs_of_nonneg hs.1, abs_of_pos hh_pos]; nlinarith only [hs.2, hh_pos]
    have htri := abs_add_le (a - τ₁) (τ₁ - t₁)
    rw [show (a - τ₁) + (τ₁ - t₁) = a - t₁ by ring] at htri; linarith only [htri, hdiff]
  have h1_b : |a + h - t₁| ≤ |τ₁ - t₁| + h := by
    have hdiff : |a + h - τ₁| ≤ h := by
      rw [show a + h - τ₁ = (1 - s) * h by dsimp only [τ₁]; ring, abs_mul,
        abs_of_nonneg (by linarith only [hs.2]), abs_of_pos hh_pos]; nlinarith only [hs.1, hh_pos]
    have htri := abs_add_le (a + h - τ₁) (τ₁ - t₁)
    rw [show (a + h - τ₁) + (τ₁ - t₁) = a + h - t₁ by ring] at htri; linarith only [htri, hdiff]
  have h2_a : |a' - t₂| ≤ |τ₂ - t₂| + h := by
    have hdiff : |a' - τ₂| ≤ h := by
      rw [show a' - τ₂ = -(s' * h) by dsimp only [τ₂]; ring, abs_neg, abs_mul,
        abs_of_nonneg hs'.1, abs_of_pos hh_pos]; nlinarith only [hs'.2, hh_pos]
    have htri := abs_add_le (a' - τ₂) (τ₂ - t₂)
    rw [show (a' - τ₂) + (τ₂ - t₂) = a' - t₂ by ring] at htri; linarith only [htri, hdiff]
  have h2_b : |a' + h - t₂| ≤ |τ₂ - t₂| + h := by
    have hdiff : |a' + h - τ₂| ≤ h := by
      rw [show a' + h - τ₂ = (1 - s') * h by dsimp only [τ₂]; ring, abs_mul,
        abs_of_nonneg (by linarith only [hs'.2]), abs_of_pos hh_pos]; nlinarith only [hs'.1, hh_pos]
    have htri := abs_add_le (a' + h - τ₂) (τ₂ - t₂)
    rw [show (a' + h - τ₂) + (τ₂ - t₂) = a' + h - t₂ by ring] at htri; linarith only [htri, hdiff]
  have hu1_p1 : |u₁ p - (τ₁ - t₁)| ≤ C_err * (|τ₁ - t₁| + h) := by
    have hlin : u₁ p - (τ₁ - t₁) = (1 - s) * (u₁ (γ.pos a) - (a - t₁)) + s * (u₁ (γ.pos (a + h)) - (a + h - t₁)) := by
      dsimp only [p, u₁, τ₁]; unfold cross2 sub2 segPos; field_simp [hD]; ring
    rw [hlin]
    exact abs_convex_le hs
      ((hstr1 a ha_in.1).1.trans (mul_le_mul_of_nonneg_left h1_a hC_pos.le))
      ((hstr1 (a + h) ha_in.2).1.trans (mul_le_mul_of_nonneg_left h1_b hC_pos.le))
  have hu2_p1 : |u₂ p| ≤ C_err * (|τ₁ - t₁| + h) := by
    have hlin : u₂ p = (1 - s) * u₂ (γ.pos a) + s * u₂ (γ.pos (a + h)) := by
      dsimp only [p, u₂]; unfold cross2 sub2 segPos; field_simp [hD]; ring
    rw [hlin]
    exact abs_convex_le hs
      ((hstr1 a ha_in.1).2.trans (mul_le_mul_of_nonneg_left h1_a hC_pos.le))
      ((hstr1 (a + h) ha_in.2).2.trans (mul_le_mul_of_nonneg_left h1_b hC_pos.le))
  have hu1_p2 : |u₁ p| ≤ C_err * (|τ₂ - t₂| + h) := by
    have hlin : u₁ p = (1 - s') * u₁ (γ.pos a') + s' * u₁ (γ.pos (a' + h)) := by
      rw [hmeet]; dsimp only [u₁]; field_simp [hD]; unfold cross2 sub2 segPos; ring
    rw [hlin]
    exact abs_convex_le hs'
      ((hstr2 a' ha'_in.1).1.trans (mul_le_mul_of_nonneg_left h2_a hC_pos.le))
      ((hstr2 (a' + h) ha'_in.2).1.trans (mul_le_mul_of_nonneg_left h2_b hC_pos.le))
  have hu2_p2 : |u₂ p - (τ₂ - t₂)| ≤ C_err * (|τ₂ - t₂| + h) := by
    have hlin : u₂ p - (τ₂ - t₂) = (1 - s') * (u₂ (γ.pos a') - (a' - t₂)) + s' * (u₂ (γ.pos (a' + h)) - (a' + h - t₂)) := by
      rw [hmeet]; dsimp only [u₂, τ₂]; field_simp [hD]; unfold cross2 sub2 segPos; ring
    rw [hlin]
    exact abs_convex_le hs'
      ((hstr2 a' ha'_in.1).2.trans (mul_le_mul_of_nonneg_left h2_a hC_pos.le))
      ((hstr2 (a' + h) ha'_in.2).2.trans (mul_le_mul_of_nonneg_left h2_b hC_pos.le))
  have hτ1 : |τ₁ - t₁| ≤ C_err * (|τ₁ - t₁| + |τ₂ - t₂| + 2 * h) := by
    have htri := abs_sub (u₁ p) (u₁ p - (τ₁ - t₁))
    rw [show u₁ p - (u₁ p - (τ₁ - t₁)) = τ₁ - t₁ by ring] at htri
    linarith only [htri, hu1_p1, hu1_p2]
  have hτ2 : |τ₂ - t₂| ≤ C_err * (|τ₁ - t₁| + |τ₂ - t₂| + 2 * h) := by
    have htri := abs_sub (u₂ p) (u₂ p - (τ₂ - t₂))
    rw [show u₂ p - (u₂ p - (τ₂ - t₂)) = τ₂ - t₂ by ring] at htri
    linarith only [htri, hu2_p1, hu2_p2]
  have hsum_small : |τ₁ - t₁| + |τ₂ - t₂| < c_gap * h := by
    have h1 : |τ₁ - t₁| + |τ₂ - t₂| ≤ 2 * C_err * (|τ₁ - t₁| + |τ₂ - t₂|) + 4 * C_err * h := by
      linarith only [hτ1, hτ2]
    have h2 : 2 * C_err * (|τ₁ - t₁| + |τ₂ - t₂|) ≤ (1 / 4 : ℝ) * (|τ₁ - t₁| + |τ₂ - t₂|) := by
      nlinarith only [hC_8, abs_nonneg (τ₁ - t₁), abs_nonneg (τ₂ - t₂)]
    have h3 : 4 * C_err * h ≤ (1 / 4 : ℝ) * (c_gap * h) := by
      nlinarith only [hC_16, hh_pos]
    have hpos : 0 < c_gap * h := mul_pos hc_pos hh_pos
    linarith only [h1, h2, h3, hpos]
  have hτ1_lt : |τ₁ - t₁| < c_gap * h := by linarith only [hsum_small, abs_nonneg (τ₂ - t₂)]
  have hτ2_lt : |τ₂ - t₂| < c_gap * h := by linarith only [hsum_small, abs_nonneg (τ₁ - t₁)]
  have hτ1_range : a ≤ τ₁ ∧ τ₁ ≤ a + h := ⟨by dsimp only [τ₁]; nlinarith only [hs.1, hh_pos],
    by dsimp only [τ₁]; nlinarith only [hs.2, hh_pos]⟩
  have hτ2_range : a' ≤ τ₂ ∧ τ₂ ≤ a' + h := ⟨by dsimp only [τ₂]; nlinarith only [hs'.1, hh_pos],
    by dsimp only [τ₂]; nlinarith only [hs'.2, hh_pos]⟩
  have ha_lt : a < t₁ := by
    by_contra hge; push Not at hge
    have h1 : c_gap * h ≤ a - t₁ := by have hg := hgap1.1; rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hg
    have h2 : τ₁ - t₁ ≤ |τ₁ - t₁| := le_abs_self _
    linarith only [h1, h2, hτ1_range.1, hτ1_lt]
  have ht1_lt : t₁ < a + h := by
    by_contra hge; push Not at hge
    have h1 : c_gap * h ≤ t₁ - (a + h) := by have hg := hgap1.2; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hg
    have h2 : t₁ - τ₁ ≤ |τ₁ - t₁| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith only [h1, h2, hτ1_range.2, hτ1_lt]
  have ha'_lt : a' < t₂ := by
    by_contra hge; push Not at hge
    have h1 : c_gap * h ≤ a' - t₂ := by have hg := hgap2.1; rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at hg
    have h2 : τ₂ - t₂ ≤ |τ₂ - t₂| := le_abs_self _
    linarith only [h1, h2, hτ2_range.1, hτ2_lt]
  have ht2_lt : t₂ < a' + h := by
    by_contra hge; push Not at hge
    have h1 : c_gap * h ≤ t₂ - (a' + h) := by have hg := hgap2.2; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hg
    have h2 : t₂ - τ₂ ≤ |τ₂ - t₂| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith only [h1, h2, hτ2_range.2, hτ2_lt]
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (fun h0 => by
    have : τ₁ = a := by dsimp only [τ₁]; rw [← h0]; ring
    rw [this] at hτ1_lt; linarith only [hτ1_lt, hgap1.1])
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h1 => by
    have : τ₁ = a + h := by dsimp only [τ₁]; rw [h1]; ring
    rw [this] at hτ1_lt; linarith only [hτ1_lt, hgap1.2])
  have hs'0 : 0 < s' := lt_of_le_of_ne hs'.1 (fun h0 => by
    have : τ₂ = a' := by dsimp only [τ₂]; rw [← h0]; ring
    rw [this] at hτ2_lt; linarith only [hτ2_lt, hgap2.1])
  have hs'1 : s' < 1 := lt_of_le_of_ne hs'.2 (fun h1 => by
    have : τ₂ = a' + h := by dsimp only [τ₂]; rw [h1]; ring
    rw [this] at hτ2_lt; linarith only [hτ2_lt, hgap2.2])
  have hdist_p : dist p (γ.pos t₁) ≤ 2 * v_max * h := by
    have hlip_a := γ.pos_lip hv_max.le hbnd t₁ a
    have hlip_b := γ.pos_lip hv_max.le hbnd t₁ (a + h)
    have hda : |a - t₁| ≤ h := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ha_lt)]; linarith only [ht1_lt]
    have hdb : |a + h - t₁| ≤ h := by rw [abs_of_pos (sub_pos.mpr ht1_lt)]; linarith only [ha_lt]
    rw [Prod.dist_eq, max_le_iff]; rw [Real.dist_eq, Real.dist_eq]
    have hvh : v_max * h ≤ 2 * v_max * h := by nlinarith only [hv_max, hh_pos]
    exact ⟨by
      rw [show p.1 - (γ.pos t₁).1 = (1 - s) * ((γ.pos a).1 - (γ.pos t₁).1) + s * ((γ.pos (a + h)).1 - (γ.pos t₁).1) by
        dsimp only [p]; unfold segPos; ring]
      exact (abs_convex_le hs (hlip_a.1.trans (mul_le_mul_of_nonneg_left hda hv_max.le))
        (hlip_b.1.trans (mul_le_mul_of_nonneg_left hdb hv_max.le))).trans hvh, by
      rw [show p.2 - (γ.pos t₁).2 = (1 - s) * ((γ.pos a).2 - (γ.pos t₁).2) + s * ((γ.pos (a + h)).2 - (γ.pos t₁).2) by
        dsimp only [p]; unfold segPos; ring]
      exact (abs_convex_le hs (hlip_a.2.trans (mul_le_mul_of_nonneg_left hda hv_max.le))
        (hlip_b.2.trans (mul_le_mul_of_nonneg_left hdb hv_max.le))).trans hvh⟩
  exact ⟨ha_lt, ht1_lt, ha'_lt, ht2_lt, hs0, hs1, hs'0, hs'1, hdist_p⟩

/-- **Local Crossing-Window Existence & Sign Preservation:**
the straddling chords `[pos a, pos (a + h)]` (`a + c_gap*h ≤ t₁ ≤ a + h - c_gap*h`) and
`[pos a', pos (a' + h)]` (`a' + c_gap*h ≤ t₂ ≤ a' + h - c_gap*h`) intersect transversely strictly
in their open interiors, with `cross2` matching the exact sign of `cross2 (vel t₁) (vel t₂)`. -/
theorem crossing_window_exists {v_max t₁ t₂ δ c_gap h a a' : ℝ}
    (hv_max : 0 < v_max) (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2)
    (hpos_eq : γ.pos t₁ = γ.pos t₂)
    (hD : cross2 (γ.vel t₁) (γ.vel t₂) ≠ 0)
    (hc_pos : 0 < c_gap) (hh_pos : 0 < h)
    (hvar1 : ∀ τ : ℝ, |τ - t₁| ≤ δ →
      |(γ.vel τ).1 - (γ.vel t₁).1| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 16) (c_gap / 32) / (2 * v_max) ∧
      |(γ.vel τ).2 - (γ.vel t₁).2| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 16) (c_gap / 32) / (2 * v_max))
    (hvar2 : ∀ τ : ℝ, |τ - t₂| ≤ δ →
      |(γ.vel τ).1 - (γ.vel t₂).1| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 16) (c_gap / 32) / (2 * v_max) ∧
      |(γ.vel τ).2 - (γ.vel t₂).2| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 16) (c_gap / 32) / (2 * v_max))
    (ha_in : |a - t₁| ≤ δ ∧ |a + h - t₁| ≤ δ)
    (ha'_in : |a' - t₂| ≤ δ ∧ |a' + h - t₂| ≤ δ)
    (hstrad1 : a + c_gap * h ≤ t₁ ∧ t₁ ≤ a + h - c_gap * h)
    (hstrad2 : a' + c_gap * h ≤ t₂ ∧ t₂ ≤ a' + h - c_gap * h) :
    let w₁ := sub2 (γ.pos (a + h)) (γ.pos a)
    let w₂ := sub2 (γ.pos (a' + h)) (γ.pos a')
    0 < cross2 (γ.vel t₁) (γ.vel t₂) * cross2 w₁ w₂ ∧
    ∃ s s' : ℝ, 0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
      segPos (γ.pos a) (γ.pos (a + h)) s = segPos (γ.pos a') (γ.pos (a' + h)) s' := by
  set D := cross2 (γ.vel t₁) (γ.vel t₂)
  have hD_abs : 0 < |D| := abs_pos.mpr hD
  set C_err : ℝ := min (1 / 16) (c_gap / 32)
  have hC_pos : 0 < C_err := lt_min (by norm_num) (by positivity)
  have hC_16 : C_err ≤ 1 / 16 := min_le_left _ _
  have hC_32 : C_err ≤ c_gap / 32 := min_le_right _ _
  set ε : ℝ := |D| * C_err / (2 * v_max)
  have hε_pos : 0 < ε := by positivity
  have hε_eq : 2 * v_max * ε = |D| * C_err := by
    dsimp only [ε]; field_simp [hv_max.ne']
  have hv1_1 : |(γ.vel t₁).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd t₁)
  have hv1_2 : |(γ.vel t₁).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd t₁)
  have hv2_1 : |(γ.vel t₂).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le (hbnd t₂)
  have hv2_2 : |(γ.vel t₂).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le (hbnd t₂)
  have hD_le : |D| ≤ 2 * v_max ^ 2 := by
    dsimp only [D]; unfold cross2
    have h1 : |(γ.vel t₁).1 * (γ.vel t₂).2| ≤ v_max ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hv1_1 hv2_2 (abs_nonneg _) hv_max.le
    have h2 : |(γ.vel t₁).2 * (γ.vel t₂).1| ≤ v_max ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hv1_2 hv2_1 (abs_nonneg _) hv_max.le
    linarith only [abs_sub ((γ.vel t₁).1 * (γ.vel t₂).2) ((γ.vel t₁).2 * (γ.vel t₂).1), h1, h2]
  have hε_le_v : ε ≤ v_max / 16 := by
    have h1 : 2 * v_max * ε ≤ 2 * v_max ^ 2 * (1 / 16) := by
      rw [hε_eq]; nlinarith only [hD_le, hC_16, hD_abs]
    nlinarith only [h1, hv_max]
  set w₁ := sub2 (γ.pos (a + h)) (γ.pos a)
  set w₂ := sub2 (γ.pos (a' + h)) (γ.pos a')
  have hch1 := γ.chord_approx (a := a) (b := a + h) (t₀ := t₁) (by linarith only [hh_pos])
    fun τ hτ => hvar1 τ (by
      have h1 := abs_le.mp ha_in.1; have h2 := abs_le.mp ha_in.2
      rw [abs_le]; exact ⟨by linarith only [h1.1, hτ.1], by linarith only [h2.2, hτ.2]⟩)
  have hch2 := γ.chord_approx (a := a') (b := a' + h) (t₀ := t₂) (by linarith only [hh_pos])
    fun τ hτ => hvar2 τ (by
      have h1 := abs_le.mp ha'_in.1; have h2 := abs_le.mp ha'_in.2
      rw [abs_le]; exact ⟨by linarith only [h1.1, hτ.1], by linarith only [h2.2, hτ.2]⟩)
  rw [show a + h - a = h by ring] at hch1
  rw [show a' + h - a' = h by ring] at hch2
  set r₁ : ℝ × ℝ := (w₁.1 - h * (γ.vel t₁).1, w₁.2 - h * (γ.vel t₁).2)
  set r₂ : ℝ × ℝ := (w₂.1 - h * (γ.vel t₂).1, w₂.2 - h * (γ.vel t₂).2)
  have hcr_bnd : ∀ {x y : ℝ × ℝ} {Bx By : ℝ}, 0 ≤ Bx → 0 ≤ By →
      |x.1| ≤ Bx → |x.2| ≤ Bx → |y.1| ≤ By → |y.2| ≤ By → |cross2 x y| ≤ 2 * Bx * By := by
    intro x y Bx By hBx _ hx1 hx2 hy1 hy2
    unfold cross2
    have h1 : |x.1 * y.2| ≤ Bx * By := by rw [abs_mul]; exact mul_le_mul hx1 hy2 (abs_nonneg _) hBx
    have h2 : |x.2 * y.1| ≤ Bx * By := by rw [abs_mul]; exact mul_le_mul hx2 hy1 (abs_nonneg _) hBx
    linarith only [abs_sub (x.1 * y.2) (x.2 * y.1), h1, h2]
  have hcr_diff : |cross2 w₁ w₂ - h ^ 2 * D| ≤ 3 * h ^ 2 * (|D| * C_err) := by
    have hrew : cross2 w₁ w₂ - h ^ 2 * D =
        h * cross2 (γ.vel t₁) r₂ + h * cross2 r₁ (γ.vel t₂) + cross2 r₁ r₂ := by
      dsimp only [r₁, r₂, D]; unfold cross2; ring
    rw [hrew]
    have hr1_1 : |r₁.1| ≤ h * ε := hch1.1
    have hr1_2 : |r₁.2| ≤ h * ε := hch1.2
    have hr2_1 : |r₂.1| ≤ h * ε := hch2.1
    have hr2_2 : |r₂.2| ≤ h * ε := hch2.2
    have h1 : |h * cross2 (γ.vel t₁) r₂| ≤ h ^ 2 * (|D| * C_err) := by
      rw [abs_mul, abs_of_pos hh_pos]
      have hb := hcr_bnd hv_max.le (mul_nonneg hh_pos.le hε_pos.le) hv1_1 hv1_2 hr2_1 hr2_2
      nlinarith only [hb, hh_pos, hε_eq]
    have h2 : |h * cross2 r₁ (γ.vel t₂)| ≤ h ^ 2 * (|D| * C_err) := by
      rw [abs_mul, abs_of_pos hh_pos]
      have hb := hcr_bnd (mul_nonneg hh_pos.le hε_pos.le) hv_max.le hr1_1 hr1_2 hv2_1 hv2_2
      nlinarith only [hb, hh_pos, hε_eq]
    have h3 : |cross2 r₁ r₂| ≤ h ^ 2 * (|D| * C_err) := by
      have hb := hcr_bnd (mul_nonneg hh_pos.le hε_pos.le) (mul_nonneg hh_pos.le hε_pos.le)
        hr1_1 hr1_2 hr2_1 hr2_2
      have hε2 : 2 * ε ^ 2 ≤ |D| * C_err := by nlinarith only [hε_le_v, hε_eq, hε_pos]
      nlinarith only [hb, hε2, sq_nonneg h]
    have htri1 := abs_add_le (h * cross2 (γ.vel t₁) r₂ + h * cross2 r₁ (γ.vel t₂)) (cross2 r₁ r₂)
    have htri2 := abs_add_le (h * cross2 (γ.vel t₁) r₂) (h * cross2 r₁ (γ.vel t₂))
    linarith only [htri1, htri2, h1, h2, h3]
  have h3c : 3 * h ^ 2 * (|D| * C_err) ≤ (3 / 16 : ℝ) * h ^ 2 * |D| := by
    have hh2 : 0 ≤ h ^ 2 * |D| := by positivity
    calc 3 * h ^ 2 * (|D| * C_err) = 3 * C_err * (h ^ 2 * |D|) := by ring
      _ ≤ 3 * (1 / 16 : ℝ) * (h ^ 2 * |D|) := mul_le_mul_of_nonneg_right (by linarith only [hC_16]) hh2
      _ = (3 / 16 : ℝ) * h ^ 2 * |D| := by ring
  have hcr_lb : (1 / 2 : ℝ) * h ^ 2 * |D| ≤ |cross2 w₁ w₂| := by
    have hrev := abs_sub_abs_le_abs_sub (h ^ 2 * D) (cross2 w₁ w₂)
    rw [abs_sub_comm, abs_mul, abs_of_pos (sq_pos_of_pos hh_pos)] at hrev
    have hpos : 0 < h ^ 2 * |D| := mul_pos (sq_pos_of_pos hh_pos) hD_abs
    linarith only [hrev, hcr_diff, h3c, hpos]
  have hcr_ne : cross2 w₁ w₂ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hcr_lb
    have : 0 < (1 / 2 : ℝ) * h ^ 2 * |D| := by positivity
    linarith only [hcr_lb, this]
  have hsign : 0 < D * cross2 w₁ w₂ := by
    have hbd := abs_le.mp (hcr_diff.trans h3c)
    rcases lt_or_gt_of_ne hD with hDn | hDp
    · rw [abs_of_neg hDn] at hbd
      have hneg : cross2 w₁ w₂ < 0 := by nlinarith only [hbd.2, sq_pos_of_pos hh_pos, hDn]
      exact mul_pos_of_neg_of_neg hDn hneg
    · rw [abs_of_pos hDp] at hbd
      have hpos : 0 < cross2 w₁ w₂ := by nlinarith only [hbd.1, sq_pos_of_pos hh_pos, hDp]
      exact mul_pos hDp hpos
  -- Cramer's-rule parameters `s, s'` and residual bound!
  let s : ℝ := cross2 (sub2 (γ.pos a') (γ.pos a)) w₂ / cross2 w₁ w₂
  let s' : ℝ := cross2 (sub2 (γ.pos a') (γ.pos a)) w₁ / cross2 w₁ w₂
  have hmeet : segPos (γ.pos a) (γ.pos (a + h)) s = segPos (γ.pos a') (γ.pos (a' + h)) s' := by
    ext
    · dsimp only [s, s', segPos]; field_simp [hcr_ne]; dsimp only [w₁, w₂]; unfold cross2 sub2; ring
    · dsimp only [s, s', segPos]; field_simp [hcr_ne]; dsimp only [w₁, w₂]; unfold cross2 sub2; ring
  -- Helper: bound `|s - (t₁ - a)/h|` (and symmetrically `|s' - (t₂ - a')/h|`).
  have hparam_bound : ∀ (b₁ b₂ c₁ c₂ : ℝ) (wb₁ wb₂ : ℝ × ℝ),
      wb₁ = sub2 (γ.pos (b₁ + h)) (γ.pos b₁) →
      wb₂ = sub2 (γ.pos (b₂ + h)) (γ.pos b₂) →
      γ.pos c₁ = γ.pos c₂ →
      |wb₂.1 - h * (γ.vel c₂).1| ≤ h * ε → |wb₂.2 - h * (γ.vel c₂).2| ≤ h * ε →
      |(γ.vel c₂).1| ≤ v_max → |(γ.vel c₂).2| ≤ v_max →
      (∀ τ : ℝ, |τ - c₁| ≤ δ → |(γ.vel τ).1 - (γ.vel c₁).1| ≤ ε ∧ |(γ.vel τ).2 - (γ.vel c₁).2| ≤ ε) →
      (∀ τ : ℝ, |τ - c₂| ≤ δ → |(γ.vel τ).1 - (γ.vel c₂).1| ≤ ε ∧ |(γ.vel τ).2 - (γ.vel c₂).2| ≤ ε) →
      |b₁ - c₁| ≤ δ → |b₁ + h - c₁| ≤ δ → |b₂ - c₂| ≤ δ →
      b₁ + c_gap * h ≤ c₁ → c₁ ≤ b₁ + h - c_gap * h →
      b₂ + c_gap * h ≤ c₂ → c₂ ≤ b₂ + h - c_gap * h →
      (1 / 2 : ℝ) * h ^ 2 * |D| ≤ |cross2 wb₁ wb₂| →
      0 < cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ / cross2 wb₁ wb₂ ∧
      cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ / cross2 wb₁ wb₂ < 1 := by
    intro b₁ b₂ c₁ c₂ wb₁ wb₂ hwb1 hwb2 hpeq hrb2_1 hrb2_2 hvc1 hvc2 hv1 hv2 hb1_in hb1h_in hb2_in hs1l hs1r hs2l hs2r hlb
    have hch_pos : 0 < c_gap * h := mul_pos hc_pos hh_pos
    have hcr_wb_ne : cross2 wb₁ wb₂ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hlb; have : 0 < (1 / 2 : ℝ) * h ^ 2 * |D| := by positivity
      linarith only [hlb, this]
    let s_star : ℝ := (c₁ - b₁) / h
    let s'_star : ℝ := (c₂ - b₂) / h
    have hs_star_lo : c_gap ≤ s_star := by
      dsimp only [s_star]; rw [le_div_iff₀ hh_pos]; linarith only [hs1l]
    have hs_star_hi : s_star ≤ 1 - c_gap := by
      dsimp only [s_star]; rw [div_le_iff₀ hh_pos]; linarith only [hs1r]
    have hs_star_mem : s_star ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hs_star_lo, hc_pos], by linarith only [hs_star_hi, hc_pos]⟩
    have hs'_star_mem : s'_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith only [hs2l, hch_pos]) hh_pos.le,
       (div_le_one hh_pos).mpr (by linarith only [hs2r, hch_pos])⟩
    -- Residual vector `segPos (pos b₁) (pos (b₁+h)) s_star - pos c₁` has components `≤ h * ε`!
    have hres1 : |(segPos (γ.pos b₁) (γ.pos (b₁ + h)) s_star).1 - (γ.pos c₁).1| ≤ h * ε ∧
        |(segPos (γ.pos b₁) (γ.pos (b₁ + h)) s_star).2 - (γ.pos c₁).2| ≤ h * ε := by
      have ha_c := γ.chord_approx (a := b₁) (b := c₁) (t₀ := c₁) (by linarith only [hs1l, hch_pos])
        fun τ hτ => hv1 τ (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          exact (sub_le_sub_left hτ.1 c₁).trans (by rwa [abs_sub_comm, abs_of_nonneg (by linarith only [hs1l, hch_pos])] at hb1_in))
      have hc_b := γ.chord_approx (a := c₁) (b := b₁ + h) (t₀ := c₁) (by linarith only [hs1r, hch_pos])
        fun τ hτ => hv1 τ (by
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          exact (sub_le_sub_right hτ.2 c₁).trans (by rwa [abs_of_nonneg (by linarith only [hs1r, hch_pos])] at hb1h_in))
      have hlin1 : (segPos (γ.pos b₁) (γ.pos (b₁ + h)) s_star).1 - (γ.pos c₁).1 =
          (1 - s_star) * (-(((γ.pos c₁).1 - (γ.pos b₁).1) - (c₁ - b₁) * (γ.vel c₁).1)) +
          s_star * (((γ.pos (b₁ + h)).1 - (γ.pos c₁).1) - (b₁ + h - c₁) * (γ.vel c₁).1) := by
        unfold segPos; dsimp only [s_star]; field_simp [hh_pos.ne']; ring
      have hlin2 : (segPos (γ.pos b₁) (γ.pos (b₁ + h)) s_star).2 - (γ.pos c₁).2 =
          (1 - s_star) * (-(((γ.pos c₁).2 - (γ.pos b₁).2) - (c₁ - b₁) * (γ.vel c₁).2)) +
          s_star * (((γ.pos (b₁ + h)).2 - (γ.pos c₁).2) - (b₁ + h - c₁) * (γ.vel c₁).2) := by
        unfold segPos; dsimp only [s_star]; field_simp [hh_pos.ne']; ring
      have hcb_le : c₁ - b₁ ≤ h := by linarith only [hs1r, hch_pos]
      have hbh_le : b₁ + h - c₁ ≤ h := by linarith only [hs1l, hch_pos]
      exact ⟨by rw [hlin1]; exact abs_convex_le hs_star_mem
                  (by rw [abs_neg]; exact ha_c.1.trans (mul_le_mul_of_nonneg_right hcb_le hε_pos.le))
                  (hc_b.1.trans (mul_le_mul_of_nonneg_right hbh_le hε_pos.le)),
             by rw [hlin2]; exact abs_convex_le hs_star_mem
                  (by rw [abs_neg]; exact ha_c.2.trans (mul_le_mul_of_nonneg_right hcb_le hε_pos.le))
                  (hc_b.2.trans (mul_le_mul_of_nonneg_right hbh_le hε_pos.le))⟩
    -- Residual on strand 2: `pos b₂ - pos c₂ = -(s'_star * h) • vel c₂ + e'` with `|e'| ≤ h * ε`!
    have hres2 := γ.chord_approx (a := b₂) (b := c₂) (t₀ := c₂) (by linarith only [hs2l, hch_pos])
      fun τ hτ => hv2 τ (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
        exact (sub_le_sub_left hτ.1 c₂).trans (by rwa [abs_sub_comm, abs_of_nonneg (by linarith only [hs2l, hch_pos])] at hb2_in))
    have hc2_le : c₂ - b₂ ≤ h := by linarith only [hs2r, hch_pos]
    set q₁ := sub2 (segPos (γ.pos b₁) (γ.pos (b₁ + h)) s_star) (γ.pos c₁)
    set e₂ : ℝ × ℝ := (-(((γ.pos c₂).1 - (γ.pos b₂).1) - (c₂ - b₂) * (γ.vel c₂).1),
                       -(((γ.pos c₂).2 - (γ.pos b₂).2) - (c₂ - b₂) * (γ.vel c₂).2))
    set rb₂ : ℝ × ℝ := (wb₂.1 - h * (γ.vel c₂).1, wb₂.2 - h * (γ.vel c₂).2)
    have hnum_rew : cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ - s_star * cross2 wb₁ wb₂ =
        -(c₂ - b₂) * cross2 (γ.vel c₂) rb₂ + cross2 e₂ wb₂ - cross2 q₁ wb₂ := by
      rw [hwb1]; dsimp only [q₁, e₂, rb₂]; rw [hpeq]; unfold cross2 sub2 segPos; ring
    have hwb2_bnd : |wb₂.1| ≤ 2 * v_max * h ∧ |wb₂.2| ≤ 2 * v_max * h := by
      have h1 : |wb₂.1| ≤ h * v_max + h * ε := by
        have htri := abs_add_le (wb₂.1 - h * (γ.vel c₂).1) (h * (γ.vel c₂).1)
        rw [show wb₂.1 - h * (γ.vel c₂).1 + h * (γ.vel c₂).1 = wb₂.1 by ring, abs_mul, abs_of_pos hh_pos] at htri
        nlinarith only [htri, hrb2_1, hvc1, hh_pos]
      have h2 : |wb₂.2| ≤ h * v_max + h * ε := by
        have htri := abs_add_le (wb₂.2 - h * (γ.vel c₂).2) (h * (γ.vel c₂).2)
        rw [show wb₂.2 - h * (γ.vel c₂).2 + h * (γ.vel c₂).2 = wb₂.2 by ring, abs_mul, abs_of_pos hh_pos] at htri
        nlinarith only [htri, hrb2_2, hvc2, hh_pos]
      exact ⟨by nlinarith only [h1, hε_le_v, hh_pos, hv_max], by nlinarith only [h2, hε_le_v, hh_pos, hv_max]⟩
    have ht1 : |-(c₂ - b₂) * cross2 (γ.vel c₂) rb₂| ≤ 2 * h ^ 2 * v_max * ε := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [hs2l, hch_pos])]
      have hrb1 : |rb₂.1| ≤ h * ε := hrb2_1
      have hrb2 : |rb₂.2| ≤ h * ε := hrb2_2
      have hb := hcr_bnd hv_max.le (mul_nonneg hh_pos.le hε_pos.le) hvc1 hvc2 hrb1 hrb2
      calc (c₂ - b₂) * |cross2 (γ.vel c₂) rb₂|
          ≤ h * (2 * v_max * (h * ε)) := mul_le_mul hc2_le hb (abs_nonneg _) hh_pos.le
        _ = 2 * h ^ 2 * v_max * ε := by ring
    have ht2 : |cross2 e₂ wb₂| ≤ 4 * h ^ 2 * v_max * ε := by
      have he1 : |e₂.1| ≤ h * ε := by dsimp only [e₂]; rw [abs_neg]; exact hres2.1.trans (mul_le_mul_of_nonneg_right hc2_le hε_pos.le)
      have he2 : |e₂.2| ≤ h * ε := by dsimp only [e₂]; rw [abs_neg]; exact hres2.2.trans (mul_le_mul_of_nonneg_right hc2_le hε_pos.le)
      have hb := hcr_bnd (mul_nonneg hh_pos.le hε_pos.le) (by positivity) he1 he2 hwb2_bnd.1 hwb2_bnd.2
      linarith only [hb, show 2 * (h * ε) * (2 * v_max * h) = 4 * h ^ 2 * v_max * ε by ring]
    have ht3 : |cross2 q₁ wb₂| ≤ 4 * h ^ 2 * v_max * ε := by
      have hq1 : |q₁.1| ≤ h * ε := hres1.1
      have hq2 : |q₁.2| ≤ h * ε := hres1.2
      have hb := hcr_bnd (mul_nonneg hh_pos.le hε_pos.le) (by positivity) hq1 hq2 hwb2_bnd.1 hwb2_bnd.2
      linarith only [hb, show 2 * (h * ε) * (2 * v_max * h) = 4 * h ^ 2 * v_max * ε by ring]
    have hnum_le : |cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ - s_star * cross2 wb₁ wb₂| ≤
        5 * h ^ 2 * (|D| * C_err) := by
      rw [hnum_rew]
      have htri1 := abs_sub (-(c₂ - b₂) * cross2 (γ.vel c₂) rb₂ + cross2 e₂ wb₂) (cross2 q₁ wb₂)
      have htri2 := abs_add_le (-(c₂ - b₂) * cross2 (γ.vel c₂) rb₂) (cross2 e₂ wb₂)
      have h10 : 10 * h ^ 2 * v_max * ε = 5 * h ^ 2 * (|D| * C_err) := by
        rw [show 10 * h ^ 2 * v_max * ε = 5 * h ^ 2 * (2 * v_max * ε) by ring, hε_eq]
      linarith only [htri1, htri2, ht1, ht2, ht3, h10]
    have hdiff_s : |cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ / cross2 wb₁ wb₂ - s_star| ≤ 10 * C_err := by
      rw [show cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ / cross2 wb₁ wb₂ - s_star =
          (cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ - s_star * cross2 wb₁ wb₂) / cross2 wb₁ wb₂ by
            field_simp [hcr_wb_ne], abs_div]
      rw [div_le_iff₀ (abs_pos.mpr hcr_wb_ne)]
      calc |cross2 (sub2 (γ.pos b₂) (γ.pos b₁)) wb₂ - s_star * cross2 wb₁ wb₂|
          ≤ 5 * h ^ 2 * (|D| * C_err) := hnum_le
        _ = 10 * C_err * ((1 / 2 : ℝ) * h ^ 2 * |D|) := by ring
        _ ≤ 10 * C_err * |cross2 wb₁ wb₂| := mul_le_mul_of_nonneg_left hlb (by positivity)
    have h10c : 10 * C_err < c_gap := by linarith only [hC_32, hc_pos]
    have hbd := abs_lt.mp (hdiff_s.trans_lt h10c)
    exact ⟨by linarith only [hbd.1, hs_star_lo],
           by linarith only [hbd.2, hs_star_hi]⟩
  have hs_in := hparam_bound a a' t₁ t₂ w₁ w₂ rfl rfl hpos_eq hch2.1 hch2.2 hv2_1 hv2_2 hvar1 hvar2
    ha_in.1 ha_in.2 ha'_in.1 hstrad1.1 hstrad1.2 hstrad2.1 hstrad2.2 hcr_lb
  have hs'_in : 0 < s' ∧ s' < 1 := by
    have hcr_swap : |cross2 w₂ w₁| = |cross2 w₁ w₂| := by rw [cross2_anticomm, abs_neg]
    have h := hparam_bound a' a t₂ t₁ w₂ w₁ rfl rfl hpos_eq.symm hch1.1 hch1.2 hv1_1 hv1_2 hvar2 hvar1
      ha'_in.1 ha'_in.2 ha_in.1 hstrad2.1 hstrad2.2 hstrad1.1 hstrad1.2 (hcr_swap.symm ▸ hcr_lb)
    have hrew : cross2 (sub2 (γ.pos a) (γ.pos a')) w₁ / cross2 w₂ w₁ = s' := by
      dsimp only [s']; unfold cross2 sub2
      have hne_sw : cross2 w₂ w₁ ≠ 0 := by intro h0; apply hcr_ne; rw [cross2_anticomm, h0, neg_zero]
      have h1 : cross2 (sub2 (γ.pos a) (γ.pos a')) w₁ = -cross2 (sub2 (γ.pos a') (γ.pos a)) w₁ := by
        unfold cross2 sub2; ring
      have h2 : cross2 w₂ w₁ = -cross2 w₁ w₂ := cross2_anticomm _ _
      change cross2 (sub2 (γ.pos a) (γ.pos a')) w₁ / cross2 w₂ w₁ = cross2 (sub2 (γ.pos a') (γ.pos a)) w₁ / cross2 w₁ w₂
      rw [h1, h2, neg_div_neg_eq]
    rwa [hrew] at h
  exact ⟨hsign, s, s', hs_in.1, hs_in.2, hs'_in.1, hs'_in.2, hmeet⟩

end RegularC1ClosedCurve

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
