/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.OneLoopEWTranslator.BSMContentExtractor
import EverythingIsALie.Translators.Models.OneLoopEWTranslator.HiggsLoopFunctions
import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Occam.Runs.CorrelatedNumericalOccamLayer

/-!
# Exact 1-Loop Electroweak `(ΔS, ΔT)` and Spectrum-Derived Higgs Forward Maps

Proves the analytic properties of the Peskin–Takeuchi 1-loop custodial-splitting function `ptFunc`
and constructs the explicit real-valued 6-observable forward maps `Θ_BSM → Obs 6` targeting
`(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)` directly from `HiggsLoopFunctions` (`loopA0_re`, `loopAHalf_re`,
`loopA1_re`, `smGluonAmp`, `smPhotonAmp`):

1. **Peskin–Takeuchi Loop Function `ptFunc(x, y)`:** proves exact symmetry `ptFunc x y = ptFunc y x`,
   positive homogeneity `ptFunc (c x) (c y) = c ptFunc x y`, strict positivity `0 < ptFunc x y`
   for `x ≠ y > 0`, `ptFunc x y = 0 ↔ x = y`, and the logarithmic-mean upper bound
   `ptFunc x y ≤ (x - y)² / (2 (x + y))` directly from Mathlib `Real.log` derivatives.
2. **1-Loop Oblique `(ΔS, ΔT)` Formulas:** chiral fermion doublets `(m₁, m₂)`, decoupling
   vector-like fermion doublets `(M, y_H)` (with `M → ∞` decoupling proof), and real (`Y = 0`) /
   complex (`Y = 1`) `SU(2)_L` scalar triplets combining tree-level custodial-breaking
   `ΔT_tree(v_T)` with 1-loop `ptFunc` mass-splitting shifts.
3. **Finite-Mass Heavy-Scalar Decoupling & Exact Correlation Ratio:** derives `Δκ_g, Δκ_γ` from
   `loopA0_re (tauOfMass m_S)`, proves decoupling `m_S → ∞ ⇒ Δκ_g, Δκ_γ → 0`, and proves that
   leptoquark `S₁(3̄,1,1/3)` (`2/3`) and diquark `S₆(6,1,-2/3)` (`16/15`) predict strictly distinct
   parameter-free correlation rays at every mass `m_S ≥ m_H / 2`.
4. **Unified 6-Observable Forward Maps `Obs 6`:** `smForwardMap6`, `scalarPortalMap6`,
   `zeeBabuMap6`, `s1PlusHPlusMap6`, `tripletY1Map6`, `tripletY0Map6`, `twoHDMTypeIIMap6` (in the
   heavy-degenerate limit with loop-derived `κ_g, κ_γ`), `vlDoubletMap6`, and `chiral4GenMap6`
   (with both `κ_g` and `κ_γ` derived directly from `loopAHalf_re`).
-/

open Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters EverythingIsALie.Occam

namespace EverythingIsALie.Translators.OneLoopEW

/-! ## 1. Peskin–Takeuchi 1-Loop Function `ptFunc` and Exact Analytic Inequalities -/

/-- Exact Peskin–Takeuchi 1-loop custodial-splitting function
`F(x, y) = (x + y)/2 - (x y / (x - y)) log(x / y)` for `x ≠ y`, with removable diagonal `F(x, x) = 0`. -/
noncomputable def ptFunc (x y : ℝ) : ℝ :=
  if x = y then 0 else (x + y) / 2 - (x * y / (x - y)) * Real.log (x / y)

theorem ptFunc_self (x : ℝ) : ptFunc x x = 0 := by simp [ptFunc]

theorem ptFunc_symm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ptFunc x y = ptFunc y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [ptFunc, hxy, hyx, ↓reduceIte]
    have hlog : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']; ring
    rw [hlog]
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub' : y - x ≠ 0 := sub_ne_zero.mpr hyx
    field_simp [hsub, hsub']
    ring

theorem ptFunc_homog {c x y : ℝ} (hc : 0 < c) (_hx : 0 < x) (_hy : 0 < y) :
    ptFunc (c * x) (c * y) = c * ptFunc x y := by
  by_cases hxy : x = y
  · subst hxy; simp [ptFunc]
  · have hcx : c * x ≠ c * y := fun h => hxy (mul_left_cancel₀ hc.ne' h)
    simp only [ptFunc, hxy, hcx, ↓reduceIte]
    rw [mul_div_mul_left _ _ hc.ne']
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsubc : c * x - c * y ≠ 0 := sub_ne_zero.mpr hcx
    field_simp [hsub, hsubc]

/-- Strict logarithmic inequality `log t < (t - t⁻¹) / 2` for all `t > 1`. -/
theorem log_lt_half_sub_inv {t : ℝ} (ht : 1 < t) : Real.log t < (t - t⁻¹) / 2 := by
  let g : ℝ → ℝ := fun u => (u - u⁻¹) / 2 - Real.log u
  have hderiv : ∀ u ∈ interior (Ici (1 : ℝ)),
      HasDerivAt g ((u - 1) ^ 2 / (2 * u ^ 2)) u := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hu0 : u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => x - x⁻¹) (1 - (-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_id u).sub (hasDerivAt_inv hu0)
    have h2 : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2) ((1 - (-(u ^ 2)⁻¹)) / 2) u :=
      h1.div_const 2
    have h3 : HasDerivAt g ((1 - (-(u ^ 2)⁻¹)) / 2 - u⁻¹) u :=
      h2.sub (Real.hasDerivAt_log hu0)
    have heq : (1 - (-(u ^ 2)⁻¹)) / 2 - u⁻¹ = (u - 1) ^ 2 / (2 * u ^ 2) := by
      field_simp [hu0]; ring
    rwa [heq] at h3
  have hcont : ContinuousOn g (Ici (1 : ℝ)) := by
    intro u hu
    have hu0 : u ≠ 0 := by have : (1 : ℝ) ≤ u := hu; linarith
    exact (((continuousAt_id.sub (continuousAt_inv₀ hu0)).div_const 2).sub
      (Real.continuousAt_log hu0)).continuousWithinAt
  have hstrict : StrictMonoOn g (Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun u hu => ?_
    rw [(hderiv u hu).deriv]
    rw [interior_Ici] at hu
    have h1 : 0 < u - 1 := sub_pos.mpr hu
    have h2 : 0 < u := by linarith
    positivity
  have hlt : g 1 < g t := hstrict (mem_Ici.mpr le_rfl) (le_of_lt ht) ht
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at hlt
  linarith [show g t = (t - t⁻¹) / 2 - Real.log t from rfl]

/-- Logarithmic-mean lower bound `2 (t - 1) / (t + 1) ≤ log t` for all `t ≥ 1`. -/
theorem two_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) : 2 * (t - 1) / (t + 1) ≤ Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  let h : ℝ → ℝ := fun u => Real.log u - 2 * (u - 1) / (u + 1)
  have hderiv : ∀ u ∈ interior (Ici (1 : ℝ)),
      HasDerivAt h ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hu0 : u ≠ 0 := by linarith
    have hu1 : u + 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun x : ℝ => x + 1) 1 u := (hasDerivAt_id u).add_const 1
    have hq : HasDerivAt (fun x : ℝ => 2 * (x - 1) / (x + 1))
        ((2 * (u + 1) - 2 * (u - 1) * 1) / (u + 1) ^ 2) u := hnum.div hden hu1
    have htot := (Real.hasDerivAt_log hu0).sub hq
    have heq : u⁻¹ - (2 * (u + 1) - 2 * (u - 1) * 1) / (u + 1) ^ 2 =
        (u - 1) ^ 2 / (u * (u + 1) ^ 2) := by
      field_simp [hu0, hu1]; ring
    rwa [heq] at htot
  have hcont : ContinuousOn h (Ici (1 : ℝ)) := by
    intro u hu
    have hu0 : u ≠ 0 := by have : (1 : ℝ) ≤ u := hu; linarith
    have hu1 : u + 1 ≠ 0 := by have : (1 : ℝ) ≤ u := hu; linarith
    have hq : ContinuousAt (fun x : ℝ => 2 * (x - 1) / (x + 1)) u :=
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) hu1
    exact ((Real.continuousAt_log hu0).sub hq).continuousWithinAt
  have hmono : MonotoneOn h (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
      (fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [(hderiv u hu).deriv]
    rw [interior_Ici, mem_Ioi] at hu
    have hpos : 0 < u := by linarith
    positivity
  have hle : h 1 ≤ h t := hmono (mem_Ici.mpr le_rfl) ht ht
  have hh1 : h 1 = 0 := by simp [h]
  rw [hh1] at hle
  linarith [show h t = Real.log t - 2 * (t - 1) / (t + 1) from rfl]

private lemma ptFunc_one_pos {t : ℝ} (ht : 1 < t) : 0 < ptFunc t 1 := by
  have hne : t ≠ 1 := ne_of_gt ht
  simp only [ptFunc, hne, ↓reduceIte, mul_one, div_one]
  have hlog := log_lt_half_sub_inv ht
  have ht0 : 0 < t := by linarith
  have htm1 : 0 < t - 1 := sub_pos.mpr ht
  have hmul : (t / (t - 1)) * Real.log t < (t / (t - 1)) * ((t - t⁻¹) / 2) :=
    mul_lt_mul_of_pos_left hlog (div_pos ht0 htm1)
  have hsimp : (t / (t - 1)) * ((t - t⁻¹) / 2) = (t + 1) / 2 := by
    field_simp [ht0.ne', htm1.ne']; ring
  linarith

private lemma ptFunc_one_le {t : ℝ} (ht : 1 < t) : ptFunc t 1 ≤ (t - 1) ^ 2 / (2 * (t + 1)) := by
  have hne : t ≠ 1 := ne_of_gt ht
  simp only [ptFunc, hne, ↓reduceIte, mul_one, div_one]
  have hlog := two_sub_div_add_le_log ht.le
  have ht0 : 0 < t := by linarith
  have htm1 : 0 < t - 1 := sub_pos.mpr ht
  have htp1 : 0 < t + 1 := by linarith
  have hmul : (t / (t - 1)) * (2 * (t - 1) / (t + 1)) ≤ (t / (t - 1)) * Real.log t :=
    mul_le_mul_of_nonneg_left hlog (div_pos ht0 htm1).le
  have hsimp : (t + 1) / 2 - (t / (t - 1)) * (2 * (t - 1) / (t + 1)) =
      (t - 1) ^ 2 / (2 * (t + 1)) := by
    field_simp [htm1.ne', htp1.ne']; ring
  linarith

/-- **Strict Positivity of `ptFunc`:** `0 < ptFunc x y` whenever `x, y > 0` and `x ≠ y`. -/
theorem ptFunc_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) : 0 < ptFunc x y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ptFunc_symm hx hy]
    have h1 : 1 < y / x := (one_lt_div hx).mpr hlt
    have hhom : ptFunc y x = x * ptFunc (y / x) 1 := by
      have := ptFunc_homog hx (div_pos hy hx) zero_lt_one
      rwa [mul_div_cancel₀ _ hx.ne', mul_one] at this
    rw [hhom]
    exact mul_pos hx (ptFunc_one_pos h1)
  · have h1 : 1 < x / y := (one_lt_div hy).mpr hgt
    have hhom : ptFunc x y = y * ptFunc (x / y) 1 := by
      have := ptFunc_homog hy (div_pos hx hy) zero_lt_one
      rwa [mul_div_cancel₀ _ hy.ne', mul_one] at this
    rw [hhom]
    exact mul_pos hy (ptFunc_one_pos h1)

/-- **Nonnegativity of `ptFunc`:** `0 ≤ ptFunc x y` for all `x, y > 0`. -/
theorem ptFunc_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ ptFunc x y := by
  by_cases hxy : x = y
  · subst hxy; simp [ptFunc]
  · exact (ptFunc_pos hx hy hxy).le

/-- **Zero Characterization of `ptFunc`:** for `x, y > 0`, `ptFunc x y = 0 ↔ x = y`. -/
theorem ptFunc_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ptFunc x y = 0 ↔ x = y := by
  constructor
  · intro h0; by_contra hne; exact (ptFunc_pos hx hy hne).ne' h0
  · rintro rfl; exact ptFunc_self x

/-- **Quadratic Upper Bound on `ptFunc`:** `ptFunc x y ≤ (x - y)² / (2 (x + y))` for all `x, y > 0`. -/
theorem ptFunc_le_sq_div_two_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ptFunc x y ≤ (x - y) ^ 2 / (2 * (x + y)) := by
  by_cases hxy : x = y
  · subst hxy; simp [ptFunc]
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [ptFunc_symm hx hy]
      have h1 : 1 < y / x := (one_lt_div hx).mpr hlt
      have hhom : ptFunc y x = x * ptFunc (y / x) 1 := by
        have := ptFunc_homog hx (div_pos hy hx) zero_lt_one
        rwa [mul_div_cancel₀ _ hx.ne', mul_one] at this
      rw [hhom]
      have hle := mul_le_mul_of_nonneg_left (ptFunc_one_le h1) hx.le
      have hsimp : x * ((y / x - 1) ^ 2 / (2 * (y / x + 1))) = (x - y) ^ 2 / (2 * (x + y)) := by
        have hxy0 : x + y ≠ 0 := by linarith
        field_simp [hx.ne', hxy0]; ring
      rwa [hsimp] at hle
    · have h1 : 1 < x / y := (one_lt_div hy).mpr hgt
      have hhom : ptFunc x y = y * ptFunc (x / y) 1 := by
        have := ptFunc_homog hy (div_pos hx hy) zero_lt_one
        rwa [mul_div_cancel₀ _ hy.ne', mul_one] at this
      rw [hhom]
      have hle := mul_le_mul_of_nonneg_left (ptFunc_one_le h1) hy.le
      have hsimp : y * ((x / y - 1) ^ 2 / (2 * (x / y + 1))) = (x - y) ^ 2 / (2 * (x + y)) := by
        have hxy0 : x + y ≠ 0 := by linarith
        field_simp [hy.ne', hxy0]
      rwa [hsimp] at hle

/-! ## 2. Electroweak Constants and 1-Loop `(ΔS, ΔT)` Formulas -/

/-- PDG 2024 Z-boson mass `M_Z = 91.1876 GeV` and `cos²θ_W = 1 - sin²θ_W`. -/
def mzGeVPDG : ℚ := 911876 / 10000
def cos2ThetaWPDG : ℚ := 1 - sin2ThetaWPDG

/-- Common 1-loop custodial-breaking prefactor `1 / (16 π s_W² c_W² M_Z²)`. -/
noncomputable def obliqueTPrefactor : ℝ :=
  1 / (16 * Real.pi * (sin2ThetaWPDG : ℝ) * (cos2ThetaWPDG : ℝ) * (mzGeVPDG : ℝ) ^ 2)

theorem obliqueTPrefactor_pos : 0 < obliqueTPrefactor := by
  have hs : (0 : ℝ) < (sin2ThetaWPDG : ℝ) := by unfold sin2ThetaWPDG; norm_num
  have hc : (0 : ℝ) < (cos2ThetaWPDG : ℝ) := by unfold cos2ThetaWPDG sin2ThetaWPDG; norm_num
  have hm : (0 : ℝ) < (mzGeVPDG : ℝ) := by unfold mzGeVPDG; norm_num
  have hpi := Real.pi_pos
  unfold obliqueTPrefactor; positivity

/-- 1-loop Peskin–Takeuchi `ΔS` for a chiral fermion doublet `(m₁, m₂)` of color `N_c` and
hypercharge `Y`: `ΔS = (N_c / (6 π)) (1 - 2 Y log(m₁² / m₂²))`
(He–Polonsky–Su, *Phys. Rev. D* **64**, 053004 (2001), `arXiv:hep-ph/0102144` eq. 12;
Kribs et al., *Phys. Rev. D* **76**, 075016 (2007), `arXiv:0706.3718` eq. 8). -/
noncomputable def deltaS_chiralDoubletMass (N_c Y m1 m2 : ℝ) : ℝ :=
  (N_c / (6 * Real.pi)) * (1 - 2 * Y * Real.log (m1 ^ 2 / m2 ^ 2))

/-- 1-loop Peskin–Takeuchi `ΔT` for a chiral fermion doublet `(m₁, m₂)` of color `N_c`:
`ΔT = (N_c / (16 π s_W² c_W² M_Z²)) (m₁² + m₂² - (2 m₁² m₂² / (m₁² - m₂²)) log(m₁² / m₂²))`
`= 2 N_c obliqueTPrefactor ptFunc (m₁²) (m₂²)`. -/
noncomputable def deltaT_chiralDoubletMass (N_c m1 m2 : ℝ) : ℝ :=
  2 * N_c * obliqueTPrefactor * ptFunc (m1 ^ 2) (m2 ^ 2)

theorem chiralDoublet_ST_properties {N_c Y m1 m2 : ℝ} (hNc : 0 < N_c) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    deltaS_chiralDoubletMass N_c Y m1 m1 = deltaS_chiralDoublet N_c ∧
    deltaT_chiralDoubletMass N_c m1 m1 = 0 ∧
    0 ≤ deltaT_chiralDoubletMass N_c m1 m2 ∧
    (m1 ≠ m2 → 0 < deltaT_chiralDoubletMass N_c m1 m2) := by
  have hpre := obliqueTPrefactor_pos
  have h1sq : 0 < m1 ^ 2 := sq_pos_of_pos hm1
  have h2sq : 0 < m2 ^ 2 := sq_pos_of_pos hm2
  refine ⟨?_, ?_, mul_nonneg (mul_nonneg (by positivity) hpre.le) (ptFunc_nonneg h1sq h2sq), fun hne => ?_⟩
  · unfold deltaS_chiralDoubletMass deltaS_chiralDoublet
    rw [div_self h1sq.ne', Real.log_one]; ring
  · unfold deltaT_chiralDoubletMass; rw [ptFunc_self]; ring
  · have hsqne : m1 ^ 2 ≠ m2 ^ 2 := fun h => hne (by nlinarith)
    exact mul_pos (mul_pos (by positivity) hpre) (ptFunc_pos h1sq h2sq hsqne)

/-- Sanity check for `deltaT_chiralDoubletMass`: the top–bottom quark doublet
`(N_c = 3, m_t = 172.69 GeV, m_b = 4.18 GeV)` yields `ΔT ∈ (1.15, 1.25)` (textbook `≈ 1.19`). -/
theorem deltaT_topBottom_sanity_check :
    (115 / 100 : ℝ) < deltaT_chiralDoubletMass 3 (17269 / 100) (418 / 100) ∧
    deltaT_chiralDoubletMass 3 (17269 / 100) (418 / 100) < 125 / 100 := by
  set x : ℝ := (17269 / 100 : ℝ) ^ 2
  set y : ℝ := (418 / 100 : ℝ) ^ 2
  have hpt_eq : ptFunc x y = (x + y) / 2 - (x * y / (x - y)) * Real.log (x / y) :=
    if_neg (by simp only [x, y]; norm_num)
  have hlog_pos : 0 < Real.log (x / y) := Real.log_pos (by simp only [x, y]; norm_num)
  have hlog_le : Real.log (x / y) ≤ 11 := by
    have h1 : Real.log (x / y) ≤ Real.log ((2 : ℝ) ^ (11 : ℕ)) :=
      Real.log_le_log (by simp only [x, y]; positivity) (by simp only [x, y]; norm_num)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num at h1; linarith
  have hcoeff_pos : 0 < x * y / (x - y) := by simp only [x, y]; norm_num
  have hpt_num_lo : (14720 : ℝ) < ptFunc x y := by
    have h1 : (14720 : ℝ) < (x + y) / 2 - (x * y / (x - y)) * 11 := by simp only [x, y]; norm_num
    rw [hpt_eq]; nlinarith
  have hpt_num_hi : ptFunc x y < 14925 := by
    have h1 : (x + y) / 2 < (14925 : ℝ) := by simp only [x, y]; norm_num
    rw [hpt_eq]; nlinarith
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  set D : ℝ := 16 * Real.pi * (sin2ThetaWPDG : ℝ) * (cos2ThetaWPDG : ℝ) * (mzGeVPDG : ℝ) ^ 2
  have hD_pos : 0 < D := by
    have := Real.pi_pos; simp only [D, sin2ThetaWPDG, cos2ThetaWPDG, mzGeVPDG]; positivity
  have hD_lo : (74270 : ℝ) < D := by
    simp only [D, sin2ThetaWPDG, cos2ThetaWPDG, mzGeVPDG]; push_cast; nlinarith
  have hD_hi : D < 74520 := by
    simp only [D, sin2ThetaWPDG, cos2ThetaWPDG, mzGeVPDG]; push_cast; nlinarith
  have hval : deltaT_chiralDoubletMass 3 (17269 / 100) (418 / 100) = 6 * ptFunc x y / D := by
    unfold deltaT_chiralDoubletMass obliqueTPrefactor; simp only [x, y, D]; ring
  rw [hval]
  exact ⟨(lt_div_iff₀ hD_pos).mpr (by nlinarith), (div_lt_iff₀ hD_pos).mpr (by nlinarith)⟩

/-- Illustrative leading-order `O((y_H v / M)²)` decoupling scaling model for `ΔS` of a heavy
vector-like fermion doublet of Dirac mass `M` and Higgs Yukawa `y_H`, capturing the
`M → ∞` decoupling scaling (Lavoura & Silva, *Phys. Rev. D* **47**, 2046 (1993)) rather than the
full mixing-angle-dependent 1-loop oblique integral. -/
noncomputable def deltaS_vlDoublet (N_c M yH : ℝ) : ℝ :=
  (N_c / (3 * Real.pi)) * (yH * (ewVevGeV : ℝ) / M) ^ 2

/-- Illustrative leading-order `O((y_H v)⁴ / (M² M_Z²))` decoupling scaling model for `ΔT` of a
heavy vector-like fermion doublet of Dirac mass `M` and Higgs Yukawa `y_H`: because `ptFunc` is
quadratic in the mass-squared splitting `(y_H v)²`, `ΔT` scales as `(y_H v)⁴ / (M² M_Z²)` rather
than `(y_H v / M)²` (giving a different `y_H`-power from `ΔS` and hence `paramsOn = 2`). This
captures the `M → ∞` decoupling scaling (Lavoura & Silva, *Phys. Rev. D* **47**, 2046 (1993))
rather than the full mixing-angle-dependent 1-loop oblique integral. -/
noncomputable def deltaT_vlDoublet (N_c M yH : ℝ) : ℝ :=
  N_c * obliqueTPrefactor * ptFunc (M ^ 2) (M ^ 2 + (yH * (ewVevGeV : ℝ)) ^ 2)

/-- **Vector-Like Doublet Decoupling Theorem:** both `ΔS_VL` and `ΔT_VL` vanish at `y_H = 0`
and tend to `0` as `M → ∞` for every fixed `y_H`. -/
theorem vlDoublet_ST_decoupling (N_c yH : ℝ) (hNc : 0 < N_c) :
    (∀ M : ℝ, deltaS_vlDoublet N_c M 0 = 0 ∧ deltaT_vlDoublet N_c M 0 = 0) ∧
    Tendsto (fun M : ℝ => deltaS_vlDoublet N_c M yH) atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ => deltaT_vlDoublet N_c M yH) atTop (𝓝 0) := by
  refine ⟨fun M => ⟨by simp [deltaS_vlDoublet], by simp [deltaT_vlDoublet, ptFunc_self]⟩, ?_, ?_⟩
  · have h1 : Tendsto (fun M : ℝ => (yH * (ewVevGeV : ℝ)) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun M : ℝ => ((yH * (ewVevGeV : ℝ)) / M) ^ 2) atTop (𝓝 (0 ^ 2)) := h1.pow 2
    simpa [deltaS_vlDoublet] using h2.const_mul (N_c / (3 * Real.pi))
  · set δ : ℝ := (yH * (ewVevGeV : ℝ)) ^ 2
    set C : ℝ := N_c * obliqueTPrefactor
    have hC : 0 < C := mul_pos hNc obliqueTPrefactor_pos
    have hupper : Tendsto (fun M : ℝ => C * (δ ^ 2 / (4 * M ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun M : ℝ => 4 * M ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
      simpa using (tendsto_const_nhds.div_atTop hsq).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      exact mul_nonneg hC.le (ptFunc_nonneg (sq_pos_of_pos hM) (by positivity))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hpt := ptFunc_le_sq_div_two_add (sq_pos_of_pos hM) (by positivity : 0 < M ^ 2 + δ)
      have hle : (M ^ 2 - (M ^ 2 + δ)) ^ 2 / (2 * (M ^ 2 + (M ^ 2 + δ))) ≤ δ ^ 2 / (4 * M ^ 2) := by
        have hnum : (M ^ 2 - (M ^ 2 + δ)) ^ 2 = δ ^ 2 := by ring
        rw [hnum]
        refine div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) ?_
        linarith [sq_nonneg (yH * (ewVevGeV : ℝ))]
      exact mul_le_mul_of_nonneg_left (hpt.trans hle) hC.le

/-- Full `ΔT` for the real `Y = 0` scalar triplet `Δ₀` (`I = 1`): tree-level `+4 v_T² / (α v²)`
plus 1-loop mass-splitting shift `4 * obliqueTPrefactor * ptFunc (m₀²) (m₊²)`, where the factor
`4 = 2 |⟨I₃ + 1 | I₊ | I₃⟩|²` comes from the `I = 1` isospin raising-operator matrix element
(Lavoura–Li, *Phys. Rev. D* **49**, 1409 (1994)). -/
noncomputable def deltaT_realTripletFull (vT m0 mP : ℝ) : ℝ :=
  deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT +
    4 * obliqueTPrefactor * ptFunc (m0 ^ 2) (mP ^ 2)

/-- Full `ΔT` for the complex `Y = 1` scalar triplet `Δ₁` (`I = 1`): tree-level `-2 v_T² / (α v²)`
plus 1-loop mass-splitting shift `4 * obliqueTPrefactor * (ptFunc (m₀²) (m₊²) + ptFunc (m₊²) (m₊₊²))`,
where the factor `4 = 2 |⟨I₃ + 1 | I₊ | I₃⟩|²` per neighboring charge pair comes from the `I = 1`
isospin raising-operator matrix elements (Lavoura–Li, *Phys. Rev. D* **49**, 1409 (1994)). -/
noncomputable def deltaT_complexTripletFull (vT m0 mP mPP : ℝ) : ℝ :=
  deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) vT +
    4 * obliqueTPrefactor * (ptFunc (m0 ^ 2) (mP ^ 2) + ptFunc (mP ^ 2) (mPP ^ 2))

theorem scalarTripletFull_signs_and_zero (vT m : ℝ) :
    deltaT_realTripletFull 0 m m = 0 ∧
    deltaT_complexTripletFull 0 m m m = 0 ∧
    (vT ≠ 0 → 0 < deltaT_realTripletFull vT m m) ∧
    (vT ≠ 0 → deltaT_complexTripletFull vT m m m < 0) := by
  refine ⟨by simp [deltaT_realTripletFull, deltaT_realTriplet, ptFunc_self],
    by simp [deltaT_complexTripletFull, deltaT_complexTriplet, ptFunc_self],
    fun hv => ?_, fun hv => ?_⟩
  · simp only [deltaT_realTripletFull, ptFunc_self, mul_zero, add_zero, deltaT_realTriplet,
      alphaMZInvPDG, ewVevGeV]
    have hv2 : 0 < vT ^ 2 := sq_pos_of_ne_zero hv; positivity
  · simp only [deltaT_complexTripletFull, ptFunc_self, add_zero, mul_zero, deltaT_complexTriplet,
      alphaMZInvPDG, ewVevGeV]
    have hv2 : 0 < vT ^ 2 := sq_pos_of_ne_zero hv
    have hpos : (0 : ℝ) < (2 * ((12793 / 100 : ℚ) : ℝ)) * (vT ^ 2 / ((24622 / 100 : ℚ) : ℝ) ^ 2) := by
      positivity
    linarith

/-! ## 3. Exact Finite-Mass Scalar Decoupling and `S₁` vs. `S₆` Correlation Rays -/

/-- Effective finite-mass 1-loop scalar portal combination `A_0(τ(m_S)) · λ_{HS} v² / (2 m_S²)`. -/
noncomputable def effLoopDial (mS lamHS : ℝ) : ℝ :=
  loopA0_re (tauOfMass mS) * effPortalDial lamHS mS

theorem effLoopDial_decouples (lamHS : ℝ) :
    (∀ mS : ℝ, effLoopDial mS 0 = 0) ∧
    Tendsto (fun mS : ℝ => effLoopDial mS lamHS) atTop (𝓝 0) := by
  refine ⟨fun mS => by simp [effLoopDial, effPortalDial], ?_⟩
  have htau : Tendsto tauOfMass atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hden : Tendsto (fun mS : ℝ => 4 * mS ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hden
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with mS hmS
      show 0 < tauOfMass mS; unfold tauOfMass mhGeVPDG; positivity
  have hA0 : Tendsto (fun mS : ℝ => loopA0_re (tauOfMass mS)) atTop (𝓝 (1 / 3)) :=
    loopFormFactors_heavy_limits.1.comp htau
  have hportal : Tendsto (fun mS : ℝ => effPortalDial lamHS mS) atTop (𝓝 0) := by
    have hden : Tendsto (fun mS : ℝ => 2 * mS ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hden
  simpa [effLoopDial] using hA0.mul hportal

theorem s1_vs_s6_finite_mass_ratio_distinct {mS lamHS : ℝ}
    (hm : (mhGeVPDG : ℝ) / 2 ≤ mS) (hlam : lamHS ≠ 0) :
    deltaKappaGamma_scalarLoop 3 (1 / 9) mS lamHS / deltaKappaG_scalarLoop (1 / 2) mS lamHS =
      (smGluonAmp / smPhotonAmp) * (2 / 3) ∧
    deltaKappaGamma_scalarLoop 6 (4 / 9) mS lamHS / deltaKappaG_scalarLoop (5 / 2) mS lamHS =
      (smGluonAmp / smPhotonAmp) * (16 / 15) ∧
    deltaKappaGamma_scalarLoop 3 (1 / 9) mS lamHS / deltaKappaG_scalarLoop (1 / 2) mS lamHS ≠
      deltaKappaGamma_scalarLoop 6 (4 / 9) mS lamHS / deltaKappaG_scalarLoop (5 / 2) mS lamHS := by
  have h1 := scalarLoop_kappaGamma_to_kappaG_ratio (dimSU3 := 3) (effDynkin3 := 1 / 2)
    (effSumQ2 := 1 / 9) hm (by norm_num) hlam
  have h2 := scalarLoop_kappaGamma_to_kappaG_ratio (dimSU3 := 6) (effDynkin3 := 5 / 2)
    (effSumQ2 := 4 / 9) hm (by norm_num) hlam
  have hr1 : ((3 : ℝ) * (1 / 9)) / (1 / 2) = 2 / 3 := by norm_num
  have hr2 : ((6 : ℝ) * (4 / 9)) / (5 / 2) = 16 / 15 := by norm_num
  rw [hr1] at h1; rw [hr2] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hrat_ne : smGluonAmp / smPhotonAmp ≠ 0 :=
    div_ne_zero (by linarith [smLoopAmps_certified_bounds.1])
      (by linarith [smLoopAmps_certified_bounds.2.2])
  intro heq
  have hcancel := mul_left_cancel₀ hrat_ne heq
  norm_num at hcancel

/-! ## 4. Unified 6-Observable Forward Maps `Obs 6 := ![ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ]` -/

/-- Standard Model reference point `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ) = (0, 0, 1, 1, 1, 1)`. -/
def smPoint6 : Obs 6 := ![0, 0, 1, 1, 1, 1]

/-- Standard Model 0-dial forward map onto `Obs 6`. -/
def smForwardMap6 : Unit → Obs 6 := fun _ => smPoint6

/-- Single scalar portal forward map (`θ = ![m_S, λ_{HS}]`) derived directly from `loopA0_re`. -/
noncomputable def scalarPortalMap6 (dimSU3 effDynkin3 effSumQ2 : ℝ) (θ : Fin 2 → ℝ) : Obs 6 :=
  ![0, 0, 1, 1,
    1 + deltaKappaG_scalarLoop effDynkin3 (θ 0) (θ 1),
    1 + deltaKappaGamma_scalarLoop dimSU3 effSumQ2 (θ 0) (θ 1)]

/-- Complete Zee–Babu scalar pair `h⁺(1,1,1) + k⁺⁺(1,1,2)` (`θ = ![m_h, λ_h, m_k, λ_k]`). -/
noncomputable def zeeBabuMap6 (θ : Fin 4 → ℝ) : Obs 6 :=
  ![0, 0, 1, 1, 1,
    1 + deltaKappaGamma_scalarLoop 1 1 (θ 0) (θ 1) + deltaKappaGamma_scalarLoop 1 4 (θ 2) (θ 3)]

/-- Combined colored leptoquark `S₁(3̄,1,1/3)` + charged singlet `h⁺(1,1,1)` (`θ = ![m_1, λ_1, m_h, λ_h]`),
contrasting with Zee–Babu: `S₁` moves `(κ_g, κ_γ)` while `h⁺` moves `κ_γ` independently. -/
noncomputable def s1PlusHPlusMap6 (θ : Fin 4 → ℝ) : Obs 6 :=
  ![0, 0, 1, 1,
    1 + deltaKappaG_scalarLoop (1 / 2) (θ 0) (θ 1),
    1 + deltaKappaGamma_scalarLoop 3 (1 / 9) (θ 0) (θ 1) +
      deltaKappaGamma_scalarLoop 1 1 (θ 2) (θ 3)]

/-- Complex `Y = 1` scalar triplet `Δ₁` (`θ = ![v_T, m_Δ, λ_{HΔ}]`, degenerate triplet multiplet). -/
noncomputable def tripletY1Map6 (θ : Fin 3 → ℝ) : Obs 6 :=
  ![0, deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 0), 1, 1, 1,
    1 + deltaKappaGamma_scalarLoop 1 5 (θ 1) (θ 2)]

/-- Real `Y = 0` scalar triplet `Δ₀` (`θ = ![v_T, m_Δ, λ_{HΔ}]`, degenerate triplet multiplet). -/
noncomputable def tripletY0Map6 (θ : Fin 3 → ℝ) : Obs 6 :=
  ![0, deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (θ 0), 1, 1, 1,
    1 + deltaKappaGamma_scalarLoop 1 1 (θ 1) (θ 2)]

/-- 1-loop gluon-fusion modifier `κ_g(β, α)` in the heavy-degenerate Type-II 2HDM
(`m_H = m_A = m_{H±} → ∞`, top-loop dominance), computed from `κ_u = cos α / sin β` via
`loopAHalf_re`. -/
noncomputable def twoHDMKappaG (beta alpha : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * thdmTypeIKappaF beta alpha * loopAHalf_re (tauOfMass (mtGeVPDG : ℝ))) /
    smGluonAmp

/-- 1-loop diphoton modifier `κ_γ(β, α)` in the heavy-degenerate Type-II 2HDM
(`m_H = m_A = m_{H±} → ∞`, charged-Higgs loops decoupled), computed from `κ_W = sin(β - α)` and
`κ_u = cos α / sin β` via `loopA1_re` and `loopAHalf_re`. -/
noncomputable def twoHDMKappaGamma (beta alpha : ℝ) : ℝ :=
  (thdmKappaW beta alpha * loopA1_re (tauOfMass (mwGeVPDG : ℝ)) +
    3 * (2 / 3 : ℝ) ^ 2 * thdmTypeIKappaF beta alpha * loopAHalf_re (tauOfMass (mtGeVPDG : ℝ))) /
    smPhotonAmp

/-- Type-II 2HDM forward map (`θ = ![β, α]`) in the heavy-degenerate alignment-neighborhood limit
`m_H = m_A = m_{H±} → ∞` (so `ΔS = ΔT = 0` and charged-Higgs loops decouple): coordinate 2 is
`κ_V = sin(β - α)`, coordinate 3 uses the down-type Yukawa modifier `κ_F := κ_d = -sin α / cos β`,
and coordinates 4–5 compute the dependent loop couplings `κ_g(β, α)` and `κ_γ(β, α)` directly from
`κ_W` and `κ_u = cos α / sin β` via `loopA1_re` and `loopAHalf_re`. -/
noncomputable def twoHDMTypeIIMap6 (θ : Fin 2 → ℝ) : Obs 6 :=
  ![0, 0, thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1),
    twoHDMKappaG (θ 0) (θ 1), twoHDMKappaGamma (θ 0) (θ 1)]

/-- Vector-like fermion doublet forward map (`θ = ![M, y_H]`, color `N_c`). -/
noncomputable def vlDoubletMap6 (N_c : ℝ) (θ : Fin 2 → ℝ) : Obs 6 :=
  ![deltaS_vlDoublet N_c (θ 0) (θ 1), deltaT_vlDoublet N_c (θ 0) (θ 1), 1, 1, 1, 1]

/-- Derived 1-loop diphoton modifier `κ_γ(m_{t'}, m_{b'}, m_{τ'})` for a chiral 4th generation,
summing the 4th-generation quark loops (`N_c = 3`, `Q_{t'} = +2/3`, `Q_{b'} = -1/3`) and charged
lepton loop (`N_c = 1`, `Q_{τ'} = -1`) directly from `loopAHalf_re`. -/
noncomputable def kappaGamma_chiral4Gen (mT' mB' mTau' : ℝ) : ℝ :=
  (smPhotonAmp +
    3 * (2 / 3 : ℝ) ^ 2 * loopAHalf_re (tauOfMass mT') +
    3 * (-1 / 3 : ℝ) ^ 2 * loopAHalf_re (tauOfMass mB') +
    1 * (-1 : ℝ) ^ 2 * loopAHalf_re (tauOfMass mTau')) / smPhotonAmp

/-- Non-decoupling chiral 4th-generation forward map (`θ = ![m_{t'}, m_{b'}, m_{τ'}]`, with a
degenerate 4th-generation lepton doublet `m_{ν'} = m_{τ'}` in `(ΔS, ΔT)`): both `κ_g` and `κ_γ`
are derived directly from `loopAHalf_re`. -/
noncomputable def chiral4GenMap6 (θ : Fin 3 → ℝ) : Obs 6 :=
  ![deltaS_chiralDoubletMass 3 (1 / 6) (θ 0) (θ 1) + deltaS_chiralDoublet 1,
    deltaT_chiralDoubletMass 3 (θ 0) (θ 1),
    1, 1, kappaG_chiral4Gen (θ 0) (θ 1), kappaGamma_chiral4Gen (θ 0) (θ 1) (θ 2)]

/-! ## 5. Non-Overlapping Correlated Datasets (View A vs. View B, Strictly `.modelInferred`) -/

/-- ATLAS Run-2 LHC Higgs loop-coupling modifiers `(κ_g, κ_γ)` from HEPData record 130266,
Auxiliary Figure 19 (`arXiv:2207.00092`, *Nature* **607**, 52–59 (2022); tree-level SM couplings
fixed, `B_BSM = 0`, tagged `.modelInferred` and kept strictly separate from `atlasRun2HiggsKappaVF`):
- `κ_g = 1.015 (+0.050, -0.048)`, encoded with conservative symmetric upper-envelope uncertainty
  `σ_g = 50/1000 = 1/20`;
- `κ_γ = 1.022 (+0.045, -0.044)`, encoded with conservative symmetric upper-envelope uncertainty
  `σ_γ = 45/1000 = 9/200`;
- diagonal covariance is used because the approximate `-0.3` contour correlation visible in
  Auxiliary Figure 20 is not published as a numerical covariance entry. -/
def atlasRun2HiggsKappaGGamma : RatCovDataset 2 where
  label := "ATLAS Run-2 LHC Higgs Loop Couplings (kappa_g, kappa_gamma, HEPData 130266 Aux. Fig. 19)"
  mean := ![1015 / 1000, 1022 / 1000]
  cov := !![1 / 400, 0; 0, 81 / 40000]
  factorL := !![1, 0; 0, 1]
  invL := !![1, 0; 0, 1]
  diagD := ![1 / 400, 81 / 40000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  L_mul_invL := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  tags := ![.custom "higgsKappaG", .custom "higgsKappaGamma"]
  provenance := fun _ =>
    .modelInferred "LHC kappa-framework loop-coupling fit (tree-level SM couplings fixed, B_BSM = 0)"
      "ATLAS Collaboration, Nature 607, 52-59 (2022), arXiv:2207.00092, HEPData 130266 Aux. Fig. 19"

theorem atlasRun2HiggsKappaGGamma_ratChi2Cov_eval (kG kGam : ℚ) :
    atlasRun2HiggsKappaGGamma.ratChi2Cov ![kG, kGam] =
      400 * (kG - 1015 / 1000) ^ 2 + (40000 / 81) * (kGam - 1022 / 1000) ^ 2 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp only [atlasRun2HiggsKappaGGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pre-registered rational theory tolerances `(σ_th(κ_g), σ_th(κ_γ)) = (0.15, 0.05)` for
NLO QCD / finite-mass loop matching. -/
def kappaGGammaSigmaTh : Fin 2 → ℚ := ![15 / 100, 5 / 100]

/-- **View A (`ST + (κ_g, κ_γ)`, 4 dof, non-overlapping):** PDG 2024 `(S, T)` + ATLAS `(κ_g, κ_γ)`. -/
def viewAChi2Rat (stPred kGGamPred : Fin 2 → ℚ) : ℚ :=
  pdg2024ObliqueST.ratChi2Cov stPred + atlasRun2HiggsKappaGGamma.ratChi2Cov kGGamPred

/-- **View B (`ST + (κ_V, κ_F)`, 4 dof, non-overlapping):** PDG 2024 `(S, T)` + ATLAS `(κ_V, κ_F)`. -/
def viewBChi2Rat (stPred kVFPred : Fin 2 → ℚ) : ℚ :=
  pdg2024ObliqueST.ratChi2Cov stPred + atlasRun2HiggsKappaVF.ratChi2Cov kVFPred

/-- Real-valued View A `χ²` with quadrature theory tolerances `(0.15, 0.05)` on `(κ_g, κ_γ)`
against HEPData 130266 Aux. Fig. 19 (`1.015 ± 0.050`, `1.022 ± 0.045`). -/
noncomputable def viewAChi2WithThReal (y : Obs 6) : ℝ :=
  pdg2024ObliqueST.toCovMeasurement.chi2Cov ![y 0, y 1] +
    (y 4 - 1015 / 1000) ^ 2 / ((50 / 1000 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) +
    (y 5 - 1022 / 1000) ^ 2 / ((45 / 1000 : ℝ) ^ 2 + (5 / 100 : ℝ) ^ 2)

theorem sm_passes_viewA_and_viewB :
    viewAChi2Rat ![0, 0] ![1, 1] < 2 ∧ viewAChi2Rat ![0, 0] ![1, 1] ≤ chi2Crit4 ∧
    viewBChi2Rat ![0, 0] ![1, 1] < 6 ∧ viewBChi2Rat ![0, 0] ![1, 1] ≤ chi2Crit4 ∧
    (∀ i : Fin 2, (pdg2024ObliqueST.provenance i).isModelInferred = true ∧
      (atlasRun2HiggsKappaVF.provenance i).isModelInferred = true ∧
      (atlasRun2HiggsKappaGGamma.provenance i).isModelInferred = true) := by
  have hA : viewAChi2Rat ![0, 0] ![1, 1] < 2 := by
    simp only [viewAChi2Rat, pdg2024ObliqueST_ratChi2Cov_eval,
      atlasRun2HiggsKappaGGamma_ratChi2Cov_eval]; norm_num
  have hB : viewBChi2Rat ![0, 0] ![1, 1] < 6 := by
    simp only [viewBChi2Rat, pdg2024ObliqueST_ratChi2Cov_eval,
      atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num
  refine ⟨hA, by rw [chi2Crit4_eq]; linarith, hB, by rw [chi2Crit4_eq]; linarith, fun i => ?_⟩
  fin_cases i <;> decide +kernel

end EverythingIsALie.Translators.OneLoopEW
