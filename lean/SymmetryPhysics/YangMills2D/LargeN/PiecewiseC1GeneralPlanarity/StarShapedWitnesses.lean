/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1GeneralPlanarity.StarShapedEnclosure

/-!
# Family 1 Concrete Non-Circular Witnesses: General Ellipses (`a ≠ b`) and Wavy Deformed Stars

Instantiates the universal star-shaped theorem (`StarShapedLoop.lean` / `StarShapedEnclosure.lean`)
on two concrete non-circular smooth curves:

1. **General Ellipse (`ellipseRadialProfile a b ha hb`):**
   polar profile `r(θ) = a b / √(b² cos²θ + a² sin²θ)` for arbitrary semi-axes `a, b > 0`, with
   exact area `π a b`, concrete non-circular witness `a = 2, b = 1` (`area = 2π`), `FaceEnclosure`,
   and exact `U(N)`/`SU(N)` large-`N` limits for `k = 1` (`e^{-π}`), `k = 2` (`e^{-2π}(1 - 2π)`),
   and `k = 3` (`e^{-3π}(1 - 6π + 6π²)`).
2. **Wavy 3-Fold Deformed Star (`wavyStarRadialProfile`):**
   polar profile `r(θ) = 2 + cos(3θ)` (`r ≥ 1 > 0`), with exact area `9π / 2`, `FaceEnclosure`,
   and exact `U(N)`/`SU(N)` large-`N` limits for `k = 1` (`e^{-9π/4}`) and `k = 3`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. General Ellipse `r(θ) = a b / √(b² cos²θ + a² sin²θ)` (`a, b > 0`) -/

private lemma ellipse_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2 := by
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have h1 : min (a ^ 2) (b ^ 2) * (Real.cos θ) ^ 2 ≤ b ^ 2 * (Real.cos θ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h2 : min (a ^ 2) (b ^ 2) * (Real.sin θ) ^ 2 ≤ a ^ 2 * (Real.sin θ) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hsum : min (a ^ 2) (b ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) = min (a ^ 2) (b ^ 2) := by
    rw [Real.cos_sq_add_sin_sq, mul_one]
  linarith

/-- Polar radial profile `r(θ) = a b / √(b² cos²θ + a² sin²θ)` of the axis-aligned ellipse with
semi-axes `a, b > 0`. -/
def ellipseRadialProfile (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : StarShapedRadialProfile where
  r θ := a * b / Real.sqrt (b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2)
  dr θ := -(a * b) * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ /
    ((b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2) *
      Real.sqrt (b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2))
  hasDeriv θ := by
    let D : ℝ → ℝ := fun x => b ^ 2 * (Real.cos x) ^ 2 + a ^ 2 * (Real.sin x) ^ 2
    have hD_pos : 0 < D θ := ellipse_denom_pos ha hb θ
    have hD_deriv : HasDerivAt D (2 * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ) θ := by
      have h1 : HasDerivAt (fun x => b ^ 2 * (Real.cos x) ^ 2)
          (b ^ 2 * (2 * Real.cos θ * -Real.sin θ)) θ :=
        (((Real.hasDerivAt_cos θ).pow 2).const_mul (b ^ 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => a ^ 2 * (Real.sin x) ^ 2)
          (a ^ 2 * (2 * Real.sin θ * Real.cos θ)) θ :=
        (((Real.hasDerivAt_sin θ).pow 2).const_mul (a ^ 2)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have hsq_deriv : HasDerivAt (fun x => Real.sqrt (D x))
        ((a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ / Real.sqrt (D θ)) θ := by
      have h := hD_deriv.sqrt hD_pos.ne'
      exact h.congr_deriv (by field_simp [(Real.sqrt_pos.mpr hD_pos).ne'])
    have hquot := (hasDerivAt_const θ (a * b)).div hsq_deriv (Real.sqrt_pos.mpr hD_pos).ne'
    refine hquot.congr_deriv ?_
    have hsq : Real.sqrt (D θ) ^ 2 = D θ := Real.sq_sqrt hD_pos.le
    have hs_ne : Real.sqrt (D θ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hD_ne : D θ ≠ 0 := hD_pos.ne'
    dsimp only [D] at hsq hs_ne hD_ne ⊢
    rw [hsq]
    field_simp [hs_ne, hD_ne]
    ring
  cont_dr := by
    have hne : ∀ θ : ℝ,
        (b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2) *
          Real.sqrt (b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2) ≠ 0 := fun θ =>
      mul_ne_zero (ellipse_denom_pos ha hb θ).ne'
        (Real.sqrt_pos.mpr (ellipse_denom_pos ha hb θ)).ne'
    fun_prop (disch := assumption)
  periodic θ := by
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  pos θ := div_pos (mul_pos ha hb) (Real.sqrt_pos.mpr (ellipse_denom_pos ha hb θ))

/-- Exact enclosed area of `ellipseRadialProfile a b ha hb` is `π * a * b`. -/
theorem ellipseRadialProfile_area (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipseRadialProfile a b ha hb).area = Real.pi * a * b := by
  unfold StarShapedRadialProfile.area
  let D : ℝ → ℝ := fun θ => b ^ 2 * (Real.cos θ) ^ 2 + a ^ 2 * (Real.sin θ) ^ 2
  let num : ℝ → ℝ := fun θ => (b - a) * Real.sin (2 * θ)
  let den : ℝ → ℝ := fun θ => (b + a) + (b - a) * Real.cos (2 * θ)
  let u : ℝ → ℝ := fun θ => num θ / den θ
  let F : ℝ → ℝ := fun θ => a * b * (θ - Real.arctan (u θ))
  have hden_pos : ∀ θ : ℝ, 0 < den θ := fun θ => by
    have hrew : den θ = 2 * (b * (Real.cos θ) ^ 2 + a * (Real.sin θ) ^ 2) := by
      dsimp only [den]; rw [Real.cos_two_mul]
      linear_combination -(2 * a) * Real.sin_sq_add_cos_sq θ
    rw [hrew]
    have hmin : 0 < min a b := lt_min ha hb
    have h1 : min a b * (Real.cos θ) ^ 2 ≤ b * (Real.cos θ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h2 : min a b * (Real.sin θ) ^ 2 ≤ a * (Real.sin θ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hsum : min a b * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) = min a b := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (((ellipseRadialProfile a b ha hb).r θ) ^ 2) θ := fun θ => by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have hnum : HasDerivAt num (2 * (b - a) * Real.cos (2 * θ)) θ :=
      (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (b - a)).congr_deriv (by ring)
    have hden : HasDerivAt den (-2 * (b - a) * Real.sin (2 * θ)) θ :=
      ((((Real.hasDerivAt_cos (2 * θ)).comp θ h2).const_mul (b - a)).const_add (b + a)).congr_deriv
        (by ring)
    have hu : HasDerivAt u
        ((2 * (b - a) * Real.cos (2 * θ) * den θ - num θ * (-2 * (b - a) * Real.sin (2 * θ))) /
          (den θ) ^ 2) θ := hnum.div hden (hden_pos θ).ne'
    have hatan : HasDerivAt (fun x => Real.arctan (u x))
        (((2 * (b - a) * Real.cos (2 * θ) * den θ - num θ * (-2 * (b - a) * Real.sin (2 * θ))) /
          (den θ) ^ 2) / (1 + (u θ) ^ 2)) θ := by
      have h := (Real.hasDerivAt_arctan (u θ)).comp θ hu
      exact h.congr_deriv (by ring)
    have hF' := ((hasDerivAt_id θ).sub hatan).const_mul (a * b)
    refine hF'.congr_deriv ?_
    have hD_pos : 0 < D θ := ellipse_denom_pos ha hb θ
    have hden_ne : den θ ≠ 0 := (hden_pos θ).ne'
    have hsum_sq : (den θ) ^ 2 + (num θ) ^ 2 = 4 * D θ := by
      dsimp only [den, num, D]
      have hsc2 := Real.sin_sq_add_cos_sq (2 * θ)
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hc2 := Real.cos_two_mul θ
      linear_combination (b - a) ^ 2 * hsc2 + 2 * (b ^ 2 - a ^ 2) * hc2 - 4 * a ^ 2 * hsc1
    have h1u : 1 + (u θ) ^ 2 = 4 * D θ / (den θ) ^ 2 := by
      dsimp only [u]
      rw [div_pow, one_add_div (pow_ne_zero 2 hden_ne), hsum_sq]
    have hnum_alg : 2 * (b - a) * Real.cos (2 * θ) * den θ - num θ * (-2 * (b - a) * Real.sin (2 * θ)) =
        2 * (b - a) * ((b + a) * Real.cos (2 * θ) + (b - a)) := by
      dsimp only [den, num]
      linear_combination 2 * (b - a) ^ 2 * Real.sin_sq_add_cos_sq (2 * θ)
    have hsub_alg : 4 * D θ - 2 * (b - a) * ((b + a) * Real.cos (2 * θ) + (b - a)) = 4 * a * b := by
      dsimp only [D]
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hc2 := Real.cos_two_mul θ
      linear_combination 4 * a ^ 2 * hsc1 - 2 * (b ^ 2 - a ^ 2) * hc2
    change a * b * (1 -
      ((2 * (b - a) * Real.cos (2 * θ) * den θ - num θ * (-2 * (b - a) * Real.sin (2 * θ))) /
        (den θ) ^ 2) / (1 + (u θ) ^ 2)) =
      (a * b / Real.sqrt (D θ)) ^ 2
    rw [h1u, hnum_alg, div_pow (a * b), Real.sq_sqrt hD_pos.le]
    field_simp [hden_ne, hD_pos.ne']
    nlinarith [hsub_alg]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ => hF_deriv θ)
    (((ellipseRadialProfile a b ha hb).cont_r.pow 2).intervalIntegrable _ _)
  rw [hftc]
  have hu0 : u 0 = 0 := by simp [u, num]
  have hu2pi : u (2 * Real.pi) = 0 := by
    have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    simp [u, num, h4]
  simp only [F, hu0, hu2pi, Real.arctan_zero, sub_zero]
  ring

/-- Concrete non-circular ellipse witness (`a = 2, b = 1`, `area = 2π`, `a ≠ b`) with exact
Lebesgue `FaceEnclosure` and `U(N)`/`SU(N)` large-`N` limits for `k = 1, 2, 3`. -/
theorem ellipse_2_1_witness :
    let p := ellipseRadialProfile 2 1 (by norm_num) (by norm_num)
    let γ := p.toImmersedLoop
    let P := p.toPlanarMap
    p.r 0 ≠ p.r (Real.pi / 2) ∧
    p.area = 2 * Real.pi ∧
    volume p.toFaceEnclosure.region = ENNReal.ofReal (2 * Real.pi) ∧
    P.masterField γ.canonicalWalk = Real.exp (-Real.pi) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-Real.pi) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-Real.pi) : ℂ)) ∧
    P.masterField (p.kWindingWalk 2) = Real.exp (-(2 * Real.pi)) * (1 - 2 * Real.pi) ∧
    P.masterField (p.kWindingWalk 3) =
      Real.exp (-(3 * Real.pi)) * (1 - 6 * Real.pi + 6 * Real.pi ^ 2) := by
  intro p γ P
  have harea : p.area = 2 * Real.pi := by
    rw [ellipseRadialProfile_area]; ring
  have hnoncirc : p.r 0 ≠ p.r (Real.pi / 2) := by
    simp only [p, ellipseRadialProfile, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    norm_num
  obtain ⟨⟨_, _, hvol⟩, ⟨hmf1, hu1, hsu1⟩, ⟨hmf2, hmf3, _, _⟩⟩ := p.masterField_limit
  rw [harea] at hvol hmf1 hu1 hsu1 hmf2 hmf3
  have he1 : -(2 * Real.pi) / 2 = -Real.pi := by ring
  have he3 : -(3 / 2 : ℝ) * (2 * Real.pi) = -(3 * Real.pi) := by ring
  have hp3 : (1 : ℝ) - 3 * (2 * Real.pi) + (3 / 2 : ℝ) * (2 * Real.pi) ^ 2 =
      1 - 6 * Real.pi + 6 * Real.pi ^ 2 := by ring
  rw [he1] at hmf1 hu1 hsu1
  rw [he3, hp3] at hmf3
  exact ⟨hnoncirc, harea, hvol, hmf1, hu1, hsu1, hmf2, hmf3⟩

/-! ### 2. Wavy 3-Fold Deformed Star `r(θ) = 2 + cos(3θ)` (`area = 9π / 2`) -/

/-- Wavy 3-fold deformed star radial profile `r(θ) = 2 + cos(3θ)` (`1 ≤ r θ ≤ 3`). -/
def wavyStarRadialProfile : StarShapedRadialProfile where
  r θ := 2 + Real.cos (3 * θ)
  dr θ := -3 * Real.sin (3 * θ)
  hasDeriv θ := by
    have h3 : HasDerivAt (fun x : ℝ => 3 * x) 3 θ := by simpa using (hasDerivAt_id θ).const_mul 3
    exact (((Real.hasDerivAt_cos (3 * θ)).comp θ h3).const_add 2).congr_deriv (by ring)
  cont_dr := by fun_prop
  periodic θ := by
    dsimp only
    have hrew : 3 * (θ + 2 * Real.pi) = 3 * θ + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [hrew, Real.cos_add_nat_mul_two_pi]
  pos θ := by linarith [Real.neg_one_le_cos (3 * θ)]

/-- Exact enclosed area of `r(θ) = 2 + cos(3θ)` is `9 * π / 2`. -/
theorem wavyStarRadialProfile_area : wavyStarRadialProfile.area = 9 * Real.pi / 2 := by
  unfold StarShapedRadialProfile.area
  let G : ℝ → ℝ := fun θ =>
    (9 / 2 : ℝ) * θ + (4 / 3 : ℝ) * Real.sin (3 * θ) + (1 / 12 : ℝ) * Real.sin (6 * θ)
  have hG : ∀ θ : ℝ, HasDerivAt G ((2 + Real.cos (3 * θ)) ^ 2) θ := fun θ => by
    have h3 : HasDerivAt (fun x : ℝ => 3 * x) 3 θ := by simpa using (hasDerivAt_id θ).const_mul 3
    have h6 : HasDerivAt (fun x : ℝ => 6 * x) 6 θ := by simpa using (hasDerivAt_id θ).const_mul 6
    have d1 : HasDerivAt (fun x : ℝ => (9 / 2 : ℝ) * x) (9 / 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul (9 / 2 : ℝ)
    have d2 : HasDerivAt (fun x : ℝ => (4 / 3 : ℝ) * Real.sin (3 * x)) (4 * Real.cos (3 * θ)) θ :=
      (((Real.hasDerivAt_sin (3 * θ)).comp θ h3).const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
    have d3 : HasDerivAt (fun x : ℝ => (1 / 12 : ℝ) * Real.sin (6 * x)) ((1 / 2 : ℝ) * Real.cos (6 * θ)) θ :=
      (((Real.hasDerivAt_sin (6 * θ)).comp θ h6).const_mul (1 / 12 : ℝ)).congr_deriv (by ring)
    refine ((d1.add d2).add d3).congr_deriv ?_
    have hc6 : Real.cos (6 * θ) = 2 * (Real.cos (3 * θ)) ^ 2 - 1 := by
      rw [show 6 * θ = 2 * (3 * θ) by ring, Real.cos_two_mul]
    rw [hc6]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ => hG θ)
    ((wavyStarRadialProfile.cont_r.pow 2).intervalIntegrable _ _)
  change (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 + Real.cos (3 * θ)) ^ 2 = _
  rw [hftc]
  have hs3 : Real.sin (3 * (2 * Real.pi)) = 0 := by
    rw [show 3 * (2 * Real.pi) = (6 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  have hs6 : Real.sin (6 * (2 * Real.pi)) = 0 := by
    rw [show 6 * (2 * Real.pi) = (12 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  simp only [G, hs3, hs6, mul_zero, Real.sin_zero, add_zero, sub_zero]
  ring

/-- Concrete non-circular wavy star witness `r(θ) = 2 + cos(3θ)` (`area = 9π / 2`) with exact
Lebesgue `FaceEnclosure` and `U(N)`/`SU(N)` large-`N` limits (`k = 1` and `k = 3`). -/
theorem wavyStar_witness :
    let p := wavyStarRadialProfile
    let γ := p.toImmersedLoop
    let P := p.toPlanarMap
    p.r 0 = 3 ∧ p.r (Real.pi / 3) = 1 ∧
    p.area = 9 * Real.pi / 2 ∧
    volume p.toFaceEnclosure.region = ENNReal.ofReal (9 * Real.pi / 2) ∧
    P.masterField γ.canonicalWalk = Real.exp (-(9 * Real.pi / 4)) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [γ.canonicalWalk]) atTop
      (nhds (Real.exp (-(9 * Real.pi / 4)) : ℂ)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 [γ.canonicalWalk] else 0)
      atTop (nhds (Real.exp (-(9 * Real.pi / 4)) : ℂ)) ∧
    Tendsto (fun N : ℕ => P.uNLoopExpect N [p.kWindingWalk 3]) atTop
      (nhds ((Real.exp (-(27 * Real.pi / 4)) *
        (1 - 27 * Real.pi / 2 + 243 * Real.pi ^ 2 / 8) : ℝ) : ℂ)) := by
  intro p γ P
  have hr0 : p.r 0 = 3 := by simp [p, wavyStarRadialProfile]; norm_num
  have hrpi3 : p.r (Real.pi / 3) = 1 := by
    simp only [p, wavyStarRadialProfile, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
    norm_num
  have harea : p.area = 9 * Real.pi / 2 := wavyStarRadialProfile_area
  obtain ⟨⟨_, _, hvol⟩, ⟨hmf1, hu1, hsu1⟩, ⟨_, _, hu3, _⟩⟩ := p.masterField_limit
  rw [harea] at hvol hmf1 hu1 hsu1 hu3
  have he1 : -(9 * Real.pi / 2) / 2 = -(9 * Real.pi / 4) := by ring
  have he3 : -(3 / 2 : ℝ) * (9 * Real.pi / 2) = -(27 * Real.pi / 4) := by ring
  have hp3 : (1 : ℝ) - 3 * (9 * Real.pi / 2) + (3 / 2 : ℝ) * (9 * Real.pi / 2) ^ 2 =
      1 - 27 * Real.pi / 2 + 243 * Real.pi ^ 2 / 8 := by ring
  rw [he1] at hmf1 hu1 hsu1
  rw [he3, hp3] at hu3
  exact ⟨hr0, hrpi3, harea, hvol, hmf1, hu1, hsu1, hu3⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1GeneralPlanarity
