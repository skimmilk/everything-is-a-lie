/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.A1SharpMassBound
import EverythingIsALie.Parameters.A2SharpMassBound
import EverythingIsALie.Parameters.TwoZeroA2Parameters
import EverythingIsALie.Parameters.QuarkAndUVSeesawParameters

/-!
# Local Surjectivity of Two-Zero Majorana Textures `A₁` and `A₂` onto `Obs 5`

Defines the named observable projections `obs9ToPhys8 : Obs 9 → Obs (5 + 3)`,
`obs9ToPhys8SixTwo : Obs 9 → Obs (6 + 2)`, and `obs9ToOsc6 : Obs 9 → Obs 6`, and proves that
the images of both `A1PhysicalLocus` and `A2PhysicalLocus` under `obs9ToMeasured5`
(`(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`) contain open neighborhoods in `Obs 5`, via the explicit
phase-free local right inverse constructed from `a1_exact_m1_sq_identity` and `a1_eq1_normSq`.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.FlavorNeutrinoOccam
noncomputable section

/-! ## 1. Named Observable Coordinate Maps (Measured vs. Future Separated) -/

/-- Named coordinates for the 5 well-measured neutrino oscillation observables. -/
def nuOsc5Names : Fin 5 → String :=
  !["Delta_m21_sq_eV2", "Delta_m31_sq_eV2", "theta12_rad", "theta23_rad", "theta13_rad"]

/-- Named coordinates for the 8 physical neutrino observables `(5 measured + 3 future/weak)`:
`(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃, δ_CP, Σm_ν, m_{ββ}²)`. -/
def nuPhys8Names : Fin 8 → String :=
  !["Delta_m21_sq_eV2", "Delta_m31_sq_eV2", "theta12_rad", "theta23_rad", "theta13_rad",
    "delta_CP_rad", "sum_m_nu_eV", "m_bb_sq_eV2"]

/-- Named coordinates for the full 9-dimensional Majorana neutrino space `Obs 9`. -/
def nuFull9Names : Fin 9 → String :=
  !["m1_eV", "m2_eV", "m3_eV", "theta12_rad", "theta23_rad", "theta13_rad",
    "delta_CP_rad", "alpha21_rad", "alpha31_rad"]

/-- Smooth projection from `Obs 9` to `Obs (5 + 3)`:
`(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃ | δ_CP, Σm_ν, m_{ββ}²)`. -/
def obs9ToPhys8 (y : Obs 9) : Obs (5 + 3) :=
  ![y 1 ^ 2 - y 0 ^ 2, y 2 ^ 2 - y 0 ^ 2, y 3, y 4, y 5, y 6,
    y 0 + y 1 + y 2, Complex.normSq (a1MEE y)]

/-- Same 8 physical coordinates grouped as `Obs (6 + 2)` (`6` oscillation incl. `δ_CP` + `2` future). -/
def obs9ToPhys8SixTwo (y : Obs 9) : Obs (6 + 2) :=
  ![y 1 ^ 2 - y 0 ^ 2, y 2 ^ 2 - y 0 ^ 2, y 3, y 4, y 5, y 6,
    y 0 + y 1 + y 2, Complex.normSq (a1MEE y)]

/-- Projection from `Obs 9` to the 6 oscillation coordinates `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃, δ_CP)`. -/
def obs9ToOsc6 (y : Obs 9) : Obs 6 :=
  ![y 1 ^ 2 - y 0 ^ 2, y 2 ^ 2 - y 0 ^ 2, y 3, y 4, y 5, y 6]

lemma testedProj_obs9ToPhys8 : testedProj 5 3 ∘ obs9ToPhys8 = obs9ToMeasured5 := by
  funext y i; fin_cases i <;> rfl

lemma testedProj_obs9ToPhys8SixTwo : testedProj 6 2 ∘ obs9ToPhys8SixTwo = obs9ToOsc6 := by
  funext y i; fin_cases i <;> rfl

private lemma a1MEE_contDiff : ContDiff ℝ 1 a1MEE := by
  have hp : ∀ i : Fin 9, ContDiff ℝ 1 (fun y : Obs 9 => y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).contDiff
  have hof : ∀ {f : Obs 9 → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun y => (f y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
  have hcis : ∀ {f : Obs 9 → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun y => cis (f y)) := fun hf =>
    (hof (Real.contDiff_cos.comp hf)).add ((hof (Real.contDiff_sin.comp hf)).mul contDiff_const)
  have hc := fun i => Real.contDiff_cos.comp (hp i); have hs := fun i => Real.contDiff_sin.comp (hp i)
  exact ((((hof ((hc 3).mul (hc 5))).pow 2).mul (hof (hp 0))).add
    (((hof ((hs 3).mul (hc 5))).pow 2).mul ((hof (hp 1)).mul (hcis (hp 7))))).add
    ((((hof (hs 5)).mul (hcis (hp 6).neg)).pow 2).mul ((hof (hp 2)).mul (hcis (hp 8))))

theorem obs9ToMeasured5_differentiable : Differentiable ℝ obs9ToMeasured5 := by
  have hp : ∀ i : Fin 9, Differentiable ℝ (fun y : Obs 9 => y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).differentiable
  refine differentiable_pi.mpr fun i => by
    fin_cases i
    · exact ((hp 1).pow 2).sub ((hp 0).pow 2)
    · exact ((hp 2).pow 2).sub ((hp 0).pow 2)
    · exact hp 3
    · exact hp 4
    · exact hp 5

theorem obs9ToPhys8_contDiff : ContDiff ℝ 1 obs9ToPhys8 := by
  have hp : ∀ i : Fin 9, ContDiff ℝ 1 (fun y : Obs 9 => y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).contDiff
  have hre : ContDiff ℝ 1 (fun y : Obs 9 => (a1MEE y).re) := Complex.reCLM.contDiff.comp a1MEE_contDiff
  have him : ContDiff ℝ 1 (fun y : Obs 9 => (a1MEE y).im) := Complex.imCLM.contDiff.comp a1MEE_contDiff
  have hns : ContDiff ℝ 1 (fun y : Obs 9 => Complex.normSq (a1MEE y)) := by
    have hEq : (fun y : Obs 9 => Complex.normSq (a1MEE y)) =
        fun y => (a1MEE y).re * (a1MEE y).re + (a1MEE y).im * (a1MEE y).im :=
      funext fun y => Complex.normSq_apply (a1MEE y)
    rw [hEq]; exact (hre.mul hre).add (him.mul him)
  refine contDiff_pi.mpr fun i => by
    fin_cases i
    · exact ((hp 1).pow 2).sub ((hp 0).pow 2)
    · exact ((hp 2).pow 2).sub ((hp 0).pow 2)
    · exact hp 3
    · exact hp 4
    · exact hp 5
    · exact hp 6
    · exact ((hp 0).add (hp 1)).add (hp 2)
    · exact hns

theorem obs9ToPhys8_differentiable : Differentiable ℝ obs9ToPhys8 :=
  obs9ToPhys8_contDiff.differentiable one_ne_zero

theorem obs9ToPhys8SixTwo_differentiable : Differentiable ℝ obs9ToPhys8SixTwo :=
  obs9ToPhys8_differentiable

/-! ## 2. Explicit Local Right Inverse on `Obs 5` for `A₁` and `A₂` -/

private def a1A (z : Obs 5) : ℝ := Real.cos (z 4) ^ 4 * Real.cos (z 3) ^ 2
private def a1B (z : Obs 5) : ℝ :=
  Real.sin (z 4) ^ 2 * (Real.sin (z 3) ^ 2 + Real.cos (z 3) ^ 2 * Real.sin (z 4) ^ 2)
private def a1InvM1Sq (z : Obs 5) : ℝ :=
  (z 1 * a1B z - z 0 * Real.sin (z 2) ^ 2 * a1A z) / (a1A z - a1B z)
private def a1InvCosDelta (z : Obs 5) : ℝ :=
  (Real.sin (z 2) ^ 2 * Real.sin (z 3) ^ 2 +
    Real.cos (z 2) ^ 2 * Real.cos (z 3) ^ 2 * Real.sin (z 4) ^ 2 -
    a1InvM1Sq z * Real.cos (z 2) ^ 2 * a1A z / ((a1InvM1Sq z + z 1) * Real.sin (z 4) ^ 2)) /
  (2 * Real.sin (z 2) * Real.cos (z 2) * Real.sin (z 3) * Real.cos (z 3) * Real.sin (z 4))
private def a1InvOsc5 (z : Obs 5) : Obs 5 :=
  ![Real.sqrt (a1InvM1Sq z), z 2, z 3, z 4, -Real.arccos (a1InvCosDelta z)]

private lemma a1_phys_mem_eq_zero {y : Obs 9} (hy : y ∈ A1PhysicalLocus) :
    a1MEE y = 0 ∧ a1MEMu y = 0 := by
  have h0 := congrFun hy.2 0; have h1 := congrFun hy.2 1
  have h2 := congrFun hy.2 2; have h3 := congrFun hy.2 3
  simp only [a1ConstraintMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2 h3
  exact ⟨Complex.ext (by simpa using h0) (by simpa using h1),
    Complex.ext (by simpa using h2) (by simpa using h3)⟩

private lemma a1_nondeg_of_physRegion {w : Obs 5} (hw : a1Solve w ∈ A1PhysRegion) :
    pmnsU2 (w 1) (w 3) ≠ 0 ∧ pmnsU3 (w 3) (w 4) ≠ 0 ∧
    pmnsU2 (w 1) (w 3) * pmnsV3 (w 2) (w 3) -
      pmnsU3 (w 3) (w 4) * pmnsV2 (w 1) (w 2) (w 3) (w 4) ≠ 0 := by
  rcases hw with ⟨_, _, _, h3l, h3u, h4l, h4u, h5l, h5u, htau⟩
  change 0 < w 1 at h3l; change w 1 < Real.pi / 2 at h3u
  change 0 < w 2 at h4l; change w 2 < Real.pi / 2 at h4u
  change 0 < w 3 at h5l; change w 3 < Real.pi / 2 at h5u
  change Real.cos (w 1) * Real.cos (w 2) * Real.sin (w 3) ≠ Real.sin (w 1) * Real.sin (w 2) at htau
  have hs3 := Real.sin_pos_of_pos_of_lt_pi h3l (by linarith [Real.pi_pos])
  have hc3 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3u⟩
  have hs4 := Real.sin_pos_of_pos_of_lt_pi h4l (by linarith [Real.pi_pos])
  have hc4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u⟩
  have hs5 := Real.sin_pos_of_pos_of_lt_pi h5l (by linarith [Real.pi_pos])
  have hc5 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5u⟩
  have hcis1 : ∀ φ : ℝ, Complex.normSq (cis φ) = 1 := fun φ => by
    simp only [cis, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]; linarith [Real.cos_sq_add_sin_sq φ]
  refine ⟨fun h => by have := congrArg Complex.re h; simp only [pmnsU2, Complex.ofReal_re, Complex.zero_re] at this; nlinarith,
    fun h => by have := congrArg Complex.normSq h; simp only [pmnsU3, map_mul, Complex.normSq_ofReal, hcis1, mul_one, map_zero] at this; nlinarith, ?_⟩
  have hfac : pmnsU2 (w 1) (w 3) * pmnsV3 (w 2) (w 3) -
      pmnsU3 (w 3) (w 4) * pmnsV2 (w 1) (w 2) (w 3) (w 4) =
      ((Real.sin (w 1) * Real.sin (w 2) : ℝ) : ℂ) -
      ((Real.cos (w 1) * Real.cos (w 2) * Real.sin (w 3) : ℝ) : ℂ) * cis (-w 4) := by
    apply Complex.ext <;> simp only [pmnsU2, pmnsU3, pmnsV2, pmnsV3, cis, Complex.sub_re,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Real.cos_neg, Real.sin_neg]
    · linear_combination Real.sin (w 1) * Real.sin (w 2) * Real.cos_sq_add_sin_sq (w 3) +
        Real.sin (w 1) * Real.sin (w 2) * Real.sin (w 3) ^ 2 * Real.cos_sq_add_sin_sq (w 4)
    · ring
  rw [hfac]; intro h; have hns := congrArg Complex.normSq h
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, cis,
    Complex.add_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
    add_zero, Real.cos_neg, Complex.sub_im, Complex.mul_im, Complex.add_im, zero_add,
    Real.sin_neg, zero_sub, mul_neg, map_zero] at hns
  set a := Real.sin (w 1) * Real.sin (w 2); set b := Real.cos (w 1) * Real.cos (w 2) * Real.sin (w 3)
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htau.symm)
  have hid : (a - b * Real.cos (w 4)) * (a - b * Real.cos (w 4)) + (b * Real.sin (w 4)) * (b * Real.sin (w 4)) =
      (a - b) ^ 2 + 2 * a * b * (1 - Real.cos (w 4)) := by
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq (w 4)
  have h2 : 0 ≤ 2 * a * b * (1 - Real.cos (w 4)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one (w 4)))
  linarith

private lemma a1Solve_zero_of_physRegion {w : Obs 5} (hw : a1Solve w ∈ A1PhysRegion) :
    a1Solve w ∈ A1PhysicalLocus := by
  have ⟨hu2, hu3, hdet⟩ := a1_nondeg_of_physRegion hw
  have hncis : ∀ z : ℂ, (‖z‖ : ℂ) * cis z.arg = z := fun z => by
    by_cases hz : z = 0; · simp [hz]
    · apply Complex.ext <;> simp [cis, Complex.cos_arg hz, Complex.sin_arg z,
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  set u1 := pmnsU1 (w 1) (w 3); set u2 := pmnsU2 (w 1) (w 3); set u3 := pmnsU3 (w 3) (w 4)
  set v1 := pmnsV1 (w 1) (w 2) (w 3) (w 4); set v2 := pmnsV2 (w 1) (w 2) (w 3) (w 4); set v3 := pmnsV3 (w 2) (w 3)
  set D := u2 * v3 - u3 * v2
  have hEE : a1MEE (a1Solve w) = 0 := by
    change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) +
      u3 ^ 2 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0
    rw [hncis, hncis]
    change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) +
      u3 ^ 2 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0
    field_simp [hu2, hu3, hdet]; simp only [D]; ring
  have hEMu : a1MEMu (a1Solve w) = 0 := by
    change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) +
      u3 * v3 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0
    rw [hncis, hncis]
    change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) +
      u3 * v3 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0
    field_simp [hu2, hu3, hdet]; simp only [D]; ring
  exact ⟨hw, by funext i; fin_cases i <;> simp [a1ConstraintMap, hEE, hEMu]⟩

private lemma a1Solve_coords (w : Obs 5) :
    a1Solve w 0 = w 0 ∧ a1Solve w 3 = w 1 ∧ a1Solve w 4 = w 2 ∧ a1Solve w 5 = w 3 ∧ a1Solve w 6 = w 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def strip9 (w : Obs 5) : Obs 9 :=
  ![w 0, ‖a1Z2 w‖, ‖a1Z3 w‖, w 1, w 2, w 3, w 4, 0, 0]

private lemma strip9_mem_iff (w : Obs 5) :
    strip9 w ∈ A1PhysRegion ↔ a1Solve w ∈ A1PhysRegion := by
  simp only [strip9, a1Solve, A1PhysRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private lemma a1_invOsc5_right_inv_abs (z : Obs 5) (y : Obs 9)
    (hLoc : y ∈ A1PhysicalLocus)
    (hy0sq : y 0 ^ 2 = a1InvM1Sq z) (hy3 : y 3 = z 2) (hy4 : y 4 = z 3) (hy5 : y 5 = z 4)
    (hy6cos : Real.cos (y 6) = a1InvCosDelta z)
    (hAB : 0 < a1A z - a1B z) (hm1p : 0 < a1InvM1Sq z) (hm3p : 0 < a1InvM1Sq z + z 1) :
    obs9ToMeasured5 y = z := by
  have ⟨hEE, hEMu⟩ := a1_phys_mem_eq_zero hLoc
  rcases hLoc.1 with ⟨_, _, _, h3l, h3u, h4l, h4u, h5l, h5u, _⟩
  rw [hy3] at h3l h3u; rw [hy4] at h4l h4u; rw [hy5] at h5l h5u
  have hs3 := Real.sin_pos_of_pos_of_lt_pi h3l (by linarith [Real.pi_pos])
  have hc3 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3u⟩
  have hs4 := Real.sin_pos_of_pos_of_lt_pi h4l (by linarith [Real.pi_pos])
  have hc4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u⟩
  have hs5 := Real.sin_pos_of_pos_of_lt_pi h5l (by linarith [Real.pi_pos])
  have hc5 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5u⟩
  have hApos : 0 < a1A z := mul_pos (pow_pos hc5 4) (pow_pos hc4 2)
  have hden : 2 * Real.sin (z 2) * Real.cos (z 2) * Real.sin (z 3) * Real.cos (z 3) * Real.sin (z 4) ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hs3) hc3) hs4) hc4) hs5).ne'
  have hy2sq : y 2 ^ 2 = a1InvM1Sq z + z 1 := by
    have heq1 := a1_eq1_normSq hEE hEMu; rw [hy0sq, hy3, hy4, hy5, hy6cos] at heq1
    have hK : Real.sin (z 2) ^ 2 * Real.sin (z 3) ^ 2 +
        Real.cos (z 2) ^ 2 * Real.cos (z 3) ^ 2 * Real.sin (z 4) ^ 2 -
        2 * Real.sin (z 2) * Real.cos (z 2) * Real.sin (z 3) * Real.cos (z 3) * Real.sin (z 4) *
          a1InvCosDelta z =
        a1InvM1Sq z * Real.cos (z 2) ^ 2 * a1A z / ((a1InvM1Sq z + z 1) * Real.sin (z 4) ^ 2) := by
      unfold a1InvCosDelta; field_simp [hden]; ring
    rw [hK] at heq1
    have hlhs_pos : 0 < a1InvM1Sq z * Real.cos (z 2) ^ 2 * a1A z :=
      mul_pos (mul_pos hm1p (pow_pos hc3 2)) hApos
    have hs4ne : Real.sin (z 4) ^ 2 ≠ 0 := (pow_pos hs5 2).ne'
    have hrew : a1InvM1Sq z * (Real.cos (z 2) ^ 2 * Real.cos (z 4) ^ 4 * Real.cos (z 3) ^ 2) =
        a1InvM1Sq z * Real.cos (z 2) ^ 2 * a1A z := by unfold a1A; ring
    rw [hrew] at heq1
    have hmul := congrArg (· * (a1InvM1Sq z + z 1)) heq1
    field_simp [hm3p.ne', hs4ne] at hmul; nlinarith
  have hy1sq : y 1 ^ 2 - y 0 ^ 2 = z 0 := by
    have hid := a1_exact_m1_sq_identity hEE hEMu; rw [hy0sq, hy2sq, hy3, hy4, hy5] at hid
    have hdef : a1InvM1Sq z * (a1A z - a1B z) = z 1 * a1B z - z 0 * Real.sin (z 2) ^ 2 * a1A z := by
      unfold a1InvM1Sq; field_simp [hAB.ne']
    have hcoeff : 0 < Real.sin (z 2) ^ 2 * a1A z := mul_pos (pow_pos hs3 2) hApos
    have hid' : a1InvM1Sq z * (a1A z - a1B z) =
        z 1 * a1B z - (y 1 ^ 2 - a1InvM1Sq z) * (Real.sin (z 2) ^ 2 * a1A z) := by
      unfold a1A a1B; linear_combination hid
    have hzero := (mul_eq_zero.mp (show ((y 1 ^ 2 - a1InvM1Sq z) - z 0) *
      (Real.sin (z 2) ^ 2 * a1A z) = 0 by linarith)).resolve_right hcoeff.ne'
    rw [hy0sq]; linarith
  funext i; fin_cases i
  · exact hy1sq
  · change y 2 ^ 2 - y 0 ^ 2 = z 1; rw [hy2sq, hy0sq]; ring
  · exact hy3
  · exact hy4
  · exact hy5

private lemma a1_obs5_mem_nhds_of_witness (w₀ : Obs 5)
    (hReg0 : a1Solve w₀ ∈ A1PhysRegion)
    (hAB0 : 0 < a1A (obs9ToMeasured5 (a1Solve w₀)) - a1B (obs9ToMeasured5 (a1Solve w₀)))
    (hDeltaNeg : -Real.pi < w₀ 4 ∧ w₀ 4 < 0) :
    obs9ToMeasured5 '' A1PhysicalLocus ∈ 𝓝 (obs9ToMeasured5 (a1Solve w₀)) := by
  set y₀ := a1Solve w₀; set z₀ := obs9ToMeasured5 y₀
  have hLoc0 : y₀ ∈ A1PhysicalLocus := a1Solve_zero_of_physRegion hReg0
  have ⟨hEE0, hEMu0⟩ := a1_phys_mem_eq_zero hLoc0
  have ⟨hu2ne0, hu3ne0, hdetne0⟩ := a1_nondeg_of_physRegion hReg0
  have hcw : y₀ 0 = w₀ 0 ∧ y₀ 3 = w₀ 1 ∧ y₀ 4 = w₀ 2 ∧ y₀ 5 = w₀ 3 ∧ y₀ 6 = w₀ 4 :=
    a1Solve_coords w₀
  rcases hReg0 with ⟨hm1pos0, _, hm3pos0, h3l0, h3u0, h4l0, h4u0, h5l0, h5u0, _⟩
  rw [hcw.1] at hm1pos0; rw [hcw.2.1] at h3l0 h3u0; rw [hcw.2.2.1] at h4l0 h4u0; rw [hcw.2.2.2.1] at h5l0 h5u0
  have hs30 := Real.sin_pos_of_pos_of_lt_pi h3l0 (by linarith [Real.pi_pos])
  have hc30 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3u0⟩
  have hs40 := Real.sin_pos_of_pos_of_lt_pi h4l0 (by linarith [Real.pi_pos])
  have hc40 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u0⟩
  have hs50 := Real.sin_pos_of_pos_of_lt_pi h5l0 (by linarith [Real.pi_pos])
  have hc50 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5u0⟩
  have hz0_c : z₀ 0 = y₀ 1 ^ 2 - y₀ 0 ^ 2 ∧ z₀ 1 = y₀ 2 ^ 2 - y₀ 0 ^ 2 ∧
      z₀ 2 = w₀ 1 ∧ z₀ 3 = w₀ 2 ∧ z₀ 4 = w₀ 3 :=
    ⟨rfl, rfl, hcw.2.1, hcw.2.2.1, hcw.2.2.2.1⟩
  have hm1sq0 : a1InvM1Sq z₀ = y₀ 0 ^ 2 := by
    have hid := a1_exact_m1_sq_identity hEE0 hEMu0
    unfold a1InvM1Sq; rw [div_eq_iff hAB0.ne']; unfold a1A a1B
    rw [hz0_c.1, hz0_c.2.1, hz0_c.2.2.1, hz0_c.2.2.2.1, hz0_c.2.2.2.2]
    rw [hcw.2.1, hcw.2.2.1, hcw.2.2.2.1] at hid
    linear_combination -hid
  have hm3sq0 : a1InvM1Sq z₀ + z₀ 1 = y₀ 2 ^ 2 := by rw [hm1sq0, hz0_c.2.1]; ring
  have hden0 : 0 < 2 * Real.sin (z₀ 2) * Real.cos (z₀ 2) * Real.sin (z₀ 3) * Real.cos (z₀ 3) *
      Real.sin (z₀ 4) := by
    rw [hz0_c.2.2.1, hz0_c.2.2.2.1, hz0_c.2.2.2.2]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hs30) hc30) hs40) hc40) hs50
  have hcos0 : a1InvCosDelta z₀ = Real.cos (w₀ 4) := by
    have heq1 := a1_eq1_normSq hEE0 hEMu0
    rw [hcw.2.1, hcw.2.2.1, hcw.2.2.2.1, hcw.2.2.2.2] at heq1
    unfold a1InvCosDelta; rw [hm3sq0, hm1sq0]; unfold a1A
    rw [hz0_c.2.2.1, hz0_c.2.2.2.1, hz0_c.2.2.2.2] at hden0 ⊢
    have hs4ne : Real.sin (w₀ 3) ^ 2 ≠ 0 := (pow_pos hs50 2).ne'
    have hm3ne : y₀ 2 ^ 2 ≠ 0 := (sq_pos_of_pos hm3pos0).ne'
    rw [div_eq_iff hden0.ne']
    have hdiv : y₀ 0 ^ 2 * Real.cos (w₀ 1) ^ 2 * (Real.cos (w₀ 3) ^ 4 * Real.cos (w₀ 2) ^ 2) /
        (y₀ 2 ^ 2 * Real.sin (w₀ 3) ^ 2) =
        Real.sin (w₀ 1) ^ 2 * Real.sin (w₀ 2) ^ 2 +
        Real.cos (w₀ 1) ^ 2 * Real.cos (w₀ 2) ^ 2 * Real.sin (w₀ 3) ^ 2 -
        2 * Real.sin (w₀ 1) * Real.cos (w₀ 1) * Real.sin (w₀ 2) * Real.cos (w₀ 2) *
          Real.sin (w₀ 3) * Real.cos (w₀ 4) := by
      rw [div_eq_iff (mul_ne_zero hm3ne hs4ne)]; linear_combination heq1
    linarith
  have hInv0 : a1InvOsc5 z₀ = w₀ := by
    funext i; fin_cases i
    · change Real.sqrt (a1InvM1Sq z₀) = w₀ 0; rw [hm1sq0, hcw.1]; exact Real.sqrt_sq hm1pos0.le
    · exact hz0_c.2.2.1
    · exact hz0_c.2.2.2.1
    · exact hz0_c.2.2.2.2
    · change -Real.arccos (a1InvCosDelta z₀) = w₀ 4
      rw [hcos0, ← Real.cos_neg (w₀ 4), Real.arccos_cos (by linarith) (by linarith)]; ring
  have hc : ∀ i : Fin 5, Continuous (fun z : Obs 5 => z i) := continuous_apply
  have hA_c : Continuous a1A := ((Real.continuous_cos.comp (hc 4)).pow 4).mul ((Real.continuous_cos.comp (hc 3)).pow 2)
  have hB_c : Continuous a1B := ((Real.continuous_sin.comp (hc 4)).pow 2).mul
    (((Real.continuous_sin.comp (hc 3)).pow 2).add (((Real.continuous_cos.comp (hc 3)).pow 2).mul ((Real.continuous_sin.comp (hc 4)).pow 2)))
  have hm1sq_ca : ContinuousAt a1InvM1Sq z₀ :=
    (((hc 1).mul hB_c).sub (((hc 0).mul ((Real.continuous_sin.comp (hc 2)).pow 2)).mul hA_c)).continuousAt.div
      (hA_c.sub hB_c).continuousAt hAB0.ne'
  have hcos_ca : ContinuousAt a1InvCosDelta z₀ := by
    have hden_ne : (a1InvM1Sq z₀ + z₀ 1) * Real.sin (z₀ 4) ^ 2 ≠ 0 := by
      rw [hm3sq0, hz0_c.2.2.2.2]; exact (mul_pos (sq_pos_of_pos hm3pos0) (pow_pos hs50 2)).ne'
    exact ((((((Real.continuous_sin.comp (hc 2)).pow 2).mul ((Real.continuous_sin.comp (hc 3)).pow 2)).add
        ((((Real.continuous_cos.comp (hc 2)).pow 2).mul ((Real.continuous_cos.comp (hc 3)).pow 2)).mul
          ((Real.continuous_sin.comp (hc 4)).pow 2))).continuousAt).sub
        (((hm1sq_ca.mul ((Real.continuous_cos.comp (hc 2)).pow 2).continuousAt).mul hA_c.continuousAt).div
          ((hm1sq_ca.add (hc 1).continuousAt).mul ((Real.continuous_sin.comp (hc 4)).pow 2).continuousAt) hden_ne)).div
      ((((((continuous_const.mul (Real.continuous_sin.comp (hc 2))).mul
        (Real.continuous_cos.comp (hc 2))).mul (Real.continuous_sin.comp (hc 3))).mul
        (Real.continuous_cos.comp (hc 3))).mul (Real.continuous_sin.comp (hc 4))).continuousAt) hden0.ne'
  have hInv_ca : ContinuousAt a1InvOsc5 z₀ := continuousAt_pi.mpr fun i => by
    fin_cases i
    · exact Real.continuous_sqrt.continuousAt.comp hm1sq_ca
    · exact (hc 2).continuousAt
    · exact (hc 3).continuousAt
    · exact (hc 4).continuousAt
    · exact (Real.continuous_arccos.continuousAt.comp hcos_ca).neg
  have hof : ∀ {f : Obs 5 → ℝ}, Continuous f → Continuous (fun w => (f w : ℂ)) := Complex.continuous_ofReal.comp
  have hccis : ∀ {f : Obs 5 → ℝ}, Continuous f → Continuous (fun w => cis (f w)) := fun hf =>
    (hof (Real.continuous_cos.comp hf)).add ((hof (Real.continuous_sin.comp hf)).mul continuous_const)
  have hco := fun i => Real.continuous_cos.comp (hc i); have hsi := fun i => Real.continuous_sin.comp (hc i)
  have hcu1 : Continuous (fun w : Obs 5 => pmnsU1 (w 1) (w 3)) := hof ((hco 1).mul (hco 3))
  have hcu2 : Continuous (fun w : Obs 5 => pmnsU2 (w 1) (w 3)) := hof ((hsi 1).mul (hco 3))
  have hcu3 : Continuous (fun w : Obs 5 => pmnsU3 (w 3) (w 4)) := (hof (hsi 3)).mul (hccis (hc 4).neg)
  have hcv3 : Continuous (fun w : Obs 5 => pmnsV3 (w 2) (w 3)) := hof ((hsi 2).mul (hco 3))
  have hcv1 : Continuous (fun w : Obs 5 => pmnsV1 (w 1) (w 2) (w 3) (w 4)) :=
    (hof ((hsi 1).mul (hco 2))).neg.sub ((hof (((hco 1).mul (hsi 2)).mul (hsi 3))).mul (hccis (hc 4)))
  have hcv2 : Continuous (fun w : Obs 5 => pmnsV2 (w 1) (w 2) (w 3) (w 4)) :=
    (hof ((hco 1).mul (hco 2))).sub ((hof (((hsi 1).mul (hsi 2)).mul (hsi 3))).mul (hccis (hc 4)))
  have hz2c : ContinuousAt (fun w => ‖a1Z2 w‖) w₀ := continuous_norm.continuousAt.comp
    ((((hof (hc 0)).mul hcu1).mul ((hcu3.mul hcv1).sub (hcu1.mul hcv3))).continuousAt.div
      (hcu2.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu2ne0 hdetne0))
  have hz3c : ContinuousAt (fun w => ‖a1Z3 w‖) w₀ := continuous_norm.continuousAt.comp
    ((((hof (hc 0)).mul hcu1).mul ((hcu1.mul hcv2).sub (hcu2.mul hcv1))).continuousAt.div
      (hcu3.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu3ne0 hdetne0))
  have hS0 : ContinuousAt strip9 w₀ := continuousAt_pi.mpr fun i => by
    fin_cases i <;> first | exact (hc _).continuousAt | exact hz2c | exact hz3c | exact continuousAt_const
  have hRegComp : ContinuousAt (strip9 ∘ a1InvOsc5) z₀ := (hInv0.symm ▸ hS0).comp hInv_ca
  have hMem0 : strip9 (a1InvOsc5 z₀) ∈ A1PhysRegion := by
    rw [hInv0, strip9_mem_iff]; exact hLoc0.1
  have hcosIoo0 : a1InvCosDelta z₀ ∈ Ioo (-1 : ℝ) 1 := by
    rw [hcos0]; constructor
    · have h1 := Real.strictAntiOn_cos (show -w₀ 4 ∈ Icc 0 Real.pi by constructor <;> linarith)
        (show Real.pi ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) (by linarith)
      rw [Real.cos_neg, Real.cos_pi] at h1; exact h1
    · have h1 := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
        (show -w₀ 4 ∈ Icc 0 Real.pi by constructor <;> linarith) (by linarith)
      rw [Real.cos_zero, Real.cos_neg] at h1; exact h1
  have hN1 := hRegComp.preimage_mem_nhds (isOpen_a1PhysRegion.mem_nhds hMem0)
  have hN2 := (hA_c.sub hB_c).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (0 : ℝ) < a1A z₀ - a1B z₀ from hAB0))
  have hN3 := hm1sq_ca.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (0 : ℝ) < a1InvM1Sq z₀ by rw [hm1sq0, hcw.1]; exact sq_pos_of_pos hm1pos0))
  have hN4 := (hm1sq_ca.add (hc 1).continuousAt).preimage_mem_nhds
    (isOpen_Ioi.mem_nhds (show (0 : ℝ) < a1InvM1Sq z₀ + z₀ 1 by rw [hm3sq0]; exact sq_pos_of_pos hm3pos0))
  have hN5 := hcos_ca.preimage_mem_nhds (isOpen_Ioo.mem_nhds hcosIoo0)
  refine Filter.mem_of_superset (Filter.inter_mem hN1 (Filter.inter_mem hN2
    (Filter.inter_mem hN3 (Filter.inter_mem hN4 hN5)))) fun z ⟨hReg, hAB, hm1p, hm3p, hcosIoo⟩ => ?_
  have hReg' : a1Solve (a1InvOsc5 z) ∈ A1PhysRegion := (strip9_mem_iff _).mp hReg
  have hLoc : a1Solve (a1InvOsc5 z) ∈ A1PhysicalLocus := a1Solve_zero_of_physRegion hReg'
  have hcz := a1Solve_coords (a1InvOsc5 z)
  have hy0sq : a1Solve (a1InvOsc5 z) 0 ^ 2 = a1InvM1Sq z := by
    rw [hcz.1]; exact Real.sq_sqrt (le_of_lt hm1p)
  have hy6cos : Real.cos (a1Solve (a1InvOsc5 z) 6) = a1InvCosDelta z := by
    rw [hcz.2.2.2.2]; change Real.cos (-Real.arccos (a1InvCosDelta z)) = a1InvCosDelta z
    rw [Real.cos_neg, Real.cos_arccos hcosIoo.1.le hcosIoo.2.le]
  exact ⟨a1Solve (a1InvOsc5 z), hLoc,
    a1_invOsc5_right_inv_abs z (a1Solve (a1InvOsc5 z)) hLoc hy0sq hcz.2.1 hcz.2.2.1 hcz.2.2.2.1 hy6cos hAB hm1p hm3p⟩

/-- **Local Surjectivity of `A₁` onto `Obs 5`:** instantiated at `a1DR2FreeWitness`. -/
theorem a1_obs5_mem_nhds :
    obs9ToMeasured5 '' A1PhysicalLocus ∈ 𝓝 (obs9ToMeasured5 a1DR2PhysWitness) := by
  have hcos : ∀ (s c : ℝ), -1 ≤ s → s ≤ 1 → 0 ≤ c → s ^ 2 + c ^ 2 = 1 →
      Real.sin (Real.arcsin s) = s ∧ Real.cos (Real.arcsin s) = c := fun s c h1 h2 hc hpy =>
    ⟨Real.sin_arcsin h1 h2, by rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc]⟩
  have h23 := hcos (319 / 481) (360 / 481) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := hcos (123 / 845) (836 / 845) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine a1_obs5_mem_nhds_of_witness a1DR2FreeWitness
    a1_desi_dr2_surviving_witness_and_window_cut.1.1 ?_ ?_
  · unfold a1A a1B
    have h3 : obs9ToMeasured5 (a1Solve a1DR2FreeWitness) 3 = Real.arcsin (319 / 481) := rfl
    have h4 : obs9ToMeasured5 (a1Solve a1DR2FreeWitness) 4 = Real.arcsin (123 / 845) := rfl
    rw [h3, h4, h23.1, h23.2, h13.1, h13.2]; norm_num
  · change -Real.pi < -Real.arcsin (12 / 13) ∧ -Real.arcsin (12 / 13) < 0
    exact ⟨by linarith [Real.arcsin_lt_pi_div_two.mpr (by norm_num : (12 / 13 : ℝ) < 1), Real.pi_pos],
      neg_lt_zero.mpr (Real.arcsin_pos.mpr (by norm_num))⟩

/-- **Local Surjectivity of `A₂` onto `Obs 5`:** transported from `A₁` via `θ₂₃ ↦ π/2 - θ₂₃`. -/
theorem a2_obs5_mem_nhds :
    obs9ToMeasured5 '' A2PhysicalLocus ∈ 𝓝 (obs9ToMeasured5 a2DR2PhysWitness) := by
  let flip5 : Obs 5 → Obs 5 := fun z => ![z 0, z 1, z 2, Real.pi / 2 - z 3, z 4]
  have hflip_cont : Continuous flip5 := continuous_pi fun i => by
    fin_cases i <;> first | exact continuous_apply _ | exact continuous_const.sub (continuous_apply 3)
  have hflip_inv : ∀ z : Obs 5, flip5 (flip5 z) = z := fun z => by
    funext i; fin_cases i <;> simp [flip5]
  have hflip_swap : ∀ y : Obs 9, flip5 (obs9ToMeasured5 (muTauSwapInv y)) = obs9ToMeasured5 y :=
    fun y => by funext i; fin_cases i <;> simp [flip5, obs9ToMeasured5, muTauSwapInv]
  have hEq : obs9ToMeasured5 '' A2PhysicalLocus = flip5 ⁻¹' (obs9ToMeasured5 '' A1PhysicalLocus) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨muTauSwap y, (mem_a1PhysicalLocus_muTauSwap_iff y).mpr hy,
        by funext i; fin_cases i <;> simp [obs9ToMeasured5, muTauSwap, flip5]⟩
    · rintro ⟨y, hy, hyEq⟩
      refine ⟨muTauSwapInv y, by rw [a2PhysicalLocus_eq_image_a1]; exact ⟨y, hy, rfl⟩, ?_⟩
      have h1 : obs9ToMeasured5 (muTauSwapInv y) = flip5 (obs9ToMeasured5 y) := by
        rw [← hflip_swap y, hflip_inv]
      rw [h1, hyEq, hflip_inv]
  rw [hEq]
  have hA1 := a1_obs5_mem_nhds
  rw [← hflip_swap a1DR2PhysWitness] at hA1
  exact hflip_cont.continuousAt.preimage_mem_nhds hA1

end
end EverythingIsALie.Occam.FlavorNeutrinoOccam
