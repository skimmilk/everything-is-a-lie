/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.S2xS2FractionalInstantons

/-!
# Smooth 3-Chart Affine Atlas, Fubini–Study Connections, and Non-Lifting Obstruction on `ℂℙ²`

This module constructs the explicit geometric bundle data on the closed simply-connected non-Spin
4-manifold `ℂℙ²`:

1. **Explicit 3-Chart Homogeneous Affine Atlas on `ℂℙ²`:**
   Constructs `cp2HomLift : Fin 3 → ℂ × ℂ → Fin 3 → ℂ`, holomorphic transition maps
   `cp2ChartTransitionC β α`, exact projective equivalence `cp2HomLift_transition`, exact
   triple-overlap cocycle `cp2ChartTransitionC_cocycle`, normalized `U(1)` transition cocycle
   `cp2U1Transition_cocycle`, and exact complex Fubini–Study pullback identity
   `cp2_fubiniStudy_pullback_complex` (`φ_{βα}^* α_FS = α_FS - d(arg Z_β)`) on all 9 chart pairs.
2. **Smooth Fubini–Study Connection & Kähler Volume Normalization:**
   Defines `cp2ScalarConn m`, proves `ContDiff ℝ 2`, computes exact curvature `cp2ScalarCurv m`
   and Levi-Civita contraction `∑ ε_{μνρσ} ω_{μν} ω_{ρσ} = 32 m² / (1 + ‖x‖²)³`, and proves
   `cp2_fubiniStudy_volume_normalized`: `(1 / (16 π²)) ∫_{ℝ⁴} ∑ ε ω_FS ω_FS = 1`.
3. **Smooth `SO(M)` and `PSU(N)` Connections & Genuine Non-Lifting Obstruction on `ℂℙ²`:**
   Constructs the maximal-torus (abelian) Fubini–Study connections `soCP2Conn`, `so3CP2Conn`, and
   `psunCP2Conn`, and proves directly from the `U₀ ∩ U₁` transition function restricted to
   `ℂℙ¹ ↪ ℂℙ²` that `SO(M)` (`M ≥ 3`) lifts to `CompactSpin M` iff `2 ∣ m`, and `PSU(N)` (`N ≥ 2`)
   lifts to `SU(N)` iff `N ∣ m`.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Explicit 3-Chart Homogeneous Affine Atlas on `ℂℙ²` -/

/-- Homogeneous lift of affine coordinates `z ∈ ℂ²` in chart `α ∈ Fin 3` of `ℂℙ²`:
`α = 0 ↦ [1 : z₁ : z₂]`, `α = 1 ↦ [z₁ : 1 : z₂]`, `α = 2 ↦ [z₁ : z₂ : 1]`. -/
def cp2HomLift (α : Fin 3) (z : ℂ × ℂ) : Fin 3 → ℂ :=
  match α with
  | 0 => ![1, z.1, z.2]
  | 1 => ![z.1, 1, z.2]
  | 2 => ![z.1, z.2, 1]

/-- Holomorphic transition map `φ_{βα} : U_α ∩ U_β → U_β` in affine `ℂ²` coordinates. -/
def cp2ChartTransitionC (β α : Fin 3) (z : ℂ × ℂ) : ℂ × ℂ :=
  match β, α with
  | 0, 0 => z
  | 1, 0 => (1 / z.1, z.2 / z.1)
  | 2, 0 => (1 / z.2, z.1 / z.2)
  | 0, 1 => (1 / z.1, z.2 / z.1)
  | 1, 1 => z
  | 2, 1 => (z.1 / z.2, 1 / z.2)
  | 0, 2 => (z.2 / z.1, 1 / z.1)
  | 1, 2 => (z.1 / z.2, 1 / z.2)
  | 2, 2 => z

/-- Exact projective equivalence on every chart overlap `(β, α)` of `ℂℙ²`:
`cp2HomLift β (φ_{βα}(z)) = (Z_β)⁻¹ • cp2HomLift α z`. -/
theorem cp2HomLift_transition (β α : Fin 3) (z : ℂ × ℂ)
    (h : cp2HomLift α z β ≠ 0) :
    cp2HomLift β (cp2ChartTransitionC β α z) =
      (cp2HomLift α z β)⁻¹ • cp2HomLift α z := by
  ext k
  match β, α, k with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [cp2HomLift, cp2ChartTransitionC]
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 2, 0, 0 | 2, 0, 1 | 2, 0, 2
  | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2
  | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 =>
    simp only [cp2HomLift, cp2ChartTransitionC, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
    field_simp [h]

/-- Exact triple-overlap cocycle identity `φ_{γβ}(φ_{βα}(z)) = φ_{γα}(z)` on `U₀ ∩ U₁ ∩ U₂`. -/
theorem cp2ChartTransitionC_cocycle (γ β α : Fin 3) (z : ℂ × ℂ)
    (hβ : cp2HomLift α z β ≠ 0) (hγ : cp2HomLift α z γ ≠ 0) :
    cp2ChartTransitionC γ β (cp2ChartTransitionC β α z) = cp2ChartTransitionC γ α z := by
  have h1 := cp2HomLift_transition β α z hβ
  have hγ' : cp2HomLift β (cp2ChartTransitionC β α z) γ ≠ 0 := by
    rw [h1]; simp [inv_ne_zero hβ, hγ]
  have h2 := cp2HomLift_transition γ β (cp2ChartTransitionC β α z) hγ'
  have h3 := cp2HomLift_transition γ α z hγ
  have hEq : cp2HomLift γ (cp2ChartTransitionC γ β (cp2ChartTransitionC β α z)) =
      cp2HomLift γ (cp2ChartTransitionC γ α z) := by
    rw [h2, h1, h3]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv, inv_inv]
    field_simp [hβ, hγ]
  fin_cases γ
  · exact Prod.ext (congrFun hEq 1) (congrFun hEq 2)
  · exact Prod.ext (congrFun hEq 0) (congrFun hEq 2)
  · exact Prod.ext (congrFun hEq 0) (congrFun hEq 1)

/-- Normalized `U(1)` line-bundle transition factor `u_{βα}(z) = Z_β / |Z_β|` on `U_α ∩ U_β`. -/
def cp2U1Transition (β α : Fin 3) (z : ℂ × ℂ) : ℂ :=
  cp2HomLift α z β / ((‖cp2HomLift α z β‖ : ℝ) : ℂ)

/-- Exact triple-overlap `U(1)` cocycle `u_{γβ}(φ_{βα}(z)) * u_{βα}(z) = u_{γα}(z)` on `ℂℙ²`. -/
theorem cp2U1Transition_cocycle (γ β α : Fin 3) (z : ℂ × ℂ)
    (hβ : cp2HomLift α z β ≠ 0) (hγ : cp2HomLift α z γ ≠ 0) :
    cp2U1Transition γ β (cp2ChartTransitionC β α z) * cp2U1Transition β α z =
      cp2U1Transition γ α z := by
  unfold cp2U1Transition
  rw [cp2HomLift_transition β α z hβ]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  have hnβ : (‖cp2HomLift α z β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
  have hnγ : (‖cp2HomLift α z γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ)
  push_cast; field_simp [hβ, hnβ, hnγ]

/-- Exact complex Fubini–Study 1-form pullback identity on EVERY chart overlap `(β, α)` of `ℂℙ²`:
`(∑ W̄_k dW_k) / ‖W‖² = (∑ Z̄_k dZ_k) / ‖Z‖² - dZ_β / Z_β`, whose imaginary part is
`φ_{βα}^* α_FS = α_FS - d(arg Z_β)`. -/
theorem cp2_fubiniStudy_pullback_complex (β α : Fin 3) (z v : ℂ × ℂ)
    (hβ : cp2HomLift α z β ≠ 0) :
    let Z : Fin 3 → ℂ := cp2HomLift α z
    let dZ : Fin 3 → ℂ := match α with
      | 0 => ![0, v.1, v.2]
      | 1 => ![v.1, 0, v.2]
      | 2 => ![v.1, v.2, 0]
    let lam : ℂ := Z β
    let dlam : ℂ := dZ β
    let W : Fin 3 → ℂ := fun k => lam⁻¹ * Z k
    let dW : Fin 3 → ℂ := fun k => lam⁻¹ * dZ k - lam⁻¹ * lam⁻¹ * Z k * dlam
    (∑ k : Fin 3, star (W k) * dW k) / (∑ k : Fin 3, ((Complex.normSq (W k) : ℝ) : ℂ)) =
      (∑ k : Fin 3, star (Z k) * dZ k) / (∑ k : Fin 3, ((Complex.normSq (Z k) : ℝ) : ℂ)) -
        dlam / lam := by
  intro Z dZ lam dlam W dW
  have hZpos : 0 < ∑ k : Fin 3, Complex.normSq (Z k) := by
    have h1 : 0 < Complex.normSq (Z β) := Complex.normSq_pos.mpr hβ
    have hnn : ∀ k : Fin 3, 0 ≤ Complex.normSq (Z k) := fun k => Complex.normSq_nonneg _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase β) => hnn k)]
  have hZne : (∑ k : Fin 3, ((Complex.normSq (Z k) : ℝ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hZpos.ne'
  have hlamns : Complex.normSq lam ≠ 0 := (Complex.normSq_pos.mpr hβ).ne'
  have hlamnsC : ((Complex.normSq lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamns
  have hstar_mul : star lam⁻¹ * lam⁻¹ = ((Complex.normSq lam : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hden : (∑ k : Fin 3, ((Complex.normSq (W k) : ℝ) : ℂ)) =
      ((Complex.normSq lam : ℝ) : ℂ)⁻¹ * (∑ k : Fin 3, ((Complex.normSq (Z k) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [W, map_mul, map_inv₀]; push_cast; ring
  have hnum : (∑ k : Fin 3, star (W k) * dW k) =
      ((Complex.normSq lam : ℝ) : ℂ)⁻¹ * (∑ k : Fin 3, star (Z k) * dZ k) -
      ((Complex.normSq lam : ℝ) : ℂ)⁻¹ * (∑ k : Fin 3, ((Complex.normSq (Z k) : ℝ) : ℂ)) * (dlam / lam) := by
    have hterm : ∀ k : Fin 3, star (W k) * dW k =
        ((Complex.normSq lam : ℝ) : ℂ)⁻¹ * (star (Z k) * dZ k) -
        ((Complex.normSq lam : ℝ) : ℂ)⁻¹ * ((Complex.normSq (Z k) : ℝ) : ℂ) * (dlam / lam) := fun k => by
      dsimp only [W, dW]
      rw [star_mul', mul_sub]
      have h1 : star lam⁻¹ * star (Z k) * (lam⁻¹ * dZ k) =
          (star lam⁻¹ * lam⁻¹) * (star (Z k) * dZ k) := by ring
      have h2 : star lam⁻¹ * star (Z k) * (lam⁻¹ * lam⁻¹ * Z k * dlam) =
          (star lam⁻¹ * lam⁻¹) * (star (Z k) * Z k) * (dlam / lam) := by
        rw [div_eq_mul_inv]; ring
      have h3 : star (Z k) * Z k = ((Complex.normSq (Z k) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [h1, h2, h3, hstar_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hnum, hden]
  field_simp [hlamnsC, hZne, hβ]

/-! ### 2. Smooth Fubini–Study Connection 1-Form and Curvature on `ℂℙ²` -/

/-- Scalar Fubini–Study connection 1-form `α_FS` on `U₀ ≅ ℝ⁴` with integer flux `m ∈ ℤ`. -/
def cp2ScalarConn (m : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let D := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  match ν with
  | 0 => -(m : ℝ) * x 1 / D
  | 1 =>  (m : ℝ) * x 0 / D
  | 2 => -(m : ℝ) * x 3 / D
  | 3 =>  (m : ℝ) * x 2 / D

lemma contDiff_two_cp2ScalarConn (m : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (cp2ScalarConn m ν) := by
  have hden : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :=
    (((contDiff_const.add ((contDiff_apply ℝ ℝ 0).pow 2)).add
      ((contDiff_apply ℝ ℝ 1).pow 2)).add
      ((contDiff_apply ℝ ℝ 2).pow 2)).add
      ((contDiff_apply ℝ ℝ 3).pow 2)
  have hne : ∀ x : Fin 4 → ℝ, 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := fun x =>
    (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)] :
      0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2).ne'
  fin_cases ν
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 3)).div hden hne
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 2)).div hden hne

/-- Exact Fubini–Study curvature 2-form `ω_{μν} = ∂_μ α_ν - ∂_ν α_μ` on `U₀ ≅ ℝ⁴`. -/
def cp2ScalarCurv (m : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let D := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  match μ, ν with
  | 0, 1 =>  2 * (m : ℝ) * (1 + x 2 ^ 2 + x 3 ^ 2) / D ^ 2
  | 1, 0 => -(2 * (m : ℝ) * (1 + x 2 ^ 2 + x 3 ^ 2) / D ^ 2)
  | 2, 3 =>  2 * (m : ℝ) * (1 + x 0 ^ 2 + x 1 ^ 2) / D ^ 2
  | 3, 2 => -(2 * (m : ℝ) * (1 + x 0 ^ 2 + x 1 ^ 2) / D ^ 2)
  | 0, 2 =>  2 * (m : ℝ) * (x 0 * x 3 - x 1 * x 2) / D ^ 2
  | 2, 0 => -(2 * (m : ℝ) * (x 0 * x 3 - x 1 * x 2) / D ^ 2)
  | 1, 3 =>  2 * (m : ℝ) * (x 0 * x 3 - x 1 * x 2) / D ^ 2
  | 3, 1 => -(2 * (m : ℝ) * (x 0 * x 3 - x 1 * x 2) / D ^ 2)
  | 0, 3 => -(2 * (m : ℝ) * (x 0 * x 2 + x 1 * x 3) / D ^ 2)
  | 3, 0 =>  2 * (m : ℝ) * (x 0 * x 2 + x 1 * x 3) / D ^ 2
  | 1, 2 =>  2 * (m : ℝ) * (x 0 * x 2 + x 1 * x 3) / D ^ 2
  | 2, 1 => -(2 * (m : ℝ) * (x 0 * x 2 + x 1 * x 3) / D ^ 2)
  | _, _ => 0

private lemma partialDeriv4_cp2ScalarConn (m : ℤ) (α β : Fin 4) (x : Fin 4 → ℝ) :
    let D := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    let num : Fin 4 → ℝ := ![-(m : ℝ) * x 1, (m : ℝ) * x 0, -(m : ℝ) * x 3, (m : ℝ) * x 2]
    let dnum : Fin 4 → Fin 4 → ℝ := fun a b =>
      match b with
      | 0 => if a = 1 then -(m : ℝ) else 0
      | 1 => if a = 0 then (m : ℝ) else 0
      | 2 => if a = 3 then -(m : ℝ) else 0
      | 3 => if a = 2 then (m : ℝ) else 0
    partialDeriv4 (cp2ScalarConn m β) α x = (dnum α β * D - num β * (2 * x α)) / D ^ 2 := by
  intro D num dnum
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hden_fd : HasFDerivAt (fun y : Fin 4 → ℝ => 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
       (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
       (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
       (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)) x := by
    have hp := fun i : Fin 4 => (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)
    refine (((((hasFDerivAt_const (1 : ℝ) x).add ((hp 0).pow 2)).add
      ((hp 1).pow 2)).add ((hp 2).pow 2)).add ((hp 3).pow 2)).congr_fderiv ?_
    ext v; simp [pow_one]
  let fnum : (Fin 4 → ℝ) → ℝ := fun y =>
    match β with
    | 0 => -(m : ℝ) * y 1
    | 1 =>  (m : ℝ) * y 0
    | 2 => -(m : ℝ) * y 3
    | 3 =>  (m : ℝ) * y 2
  let dfnum : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    match β with
    | 0 => (-(m : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)
    | 1 => (m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
    | 2 => (-(m : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)
    | 3 => (m : ℝ) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)
  have hnum_fd : HasFDerivAt fnum dfnum x := by
    fin_cases β
    · exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).hasFDerivAt (x := x)).const_smul (-(m : ℝ))
    · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).hasFDerivAt (x := x)).const_smul (m : ℝ)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)).hasFDerivAt (x := x)).const_smul (-(m : ℝ))
    · exact ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).hasFDerivAt (x := x)).const_smul (m : ℝ)
  let dD : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
    (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
    (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
    (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)
  have hden_inv : HasFDerivAt (fun y : Fin 4 → ℝ => (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)⁻¹)
      ((-(D ^ 2)⁻¹) • dD) x := by
    refine ((hasFDerivAt_inv hD.ne').comp x hden_fd).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      _root_.smul_apply, smul_eq_mul, dD, D]
    ring
  have hq : HasFDerivAt (cp2ScalarConn m β)
      ((D ^ 2)⁻¹ • (D • dfnum - (fnum x) • dD)) x := by
    have heq : cp2ScalarConn m β = fun y => fnum y * (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)⁻¹ := by
      funext y; fin_cases β <;> simp [cp2ScalarConn, fnum, div_eq_mul_inv]
    rw [heq]
    refine (hnum_fd.mul hden_inv).congr_fderiv ?_
    ext v; simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply, smul_eq_mul, dD, D]
    field_simp [hD.ne']; ring
  unfold partialDeriv4
  rw [hq.fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dD]
  have hdf : dfnum (Pi.single α 1) = dnum α β := by
    fin_cases β <;> fin_cases α <;> simp [dfnum, dnum]
  have hfn : fnum x = num β := by fin_cases β <;> rfl
  have hdx : (2 * x 0 * (Pi.single α (1 : ℝ) : Fin 4 → ℝ) 0 +
      2 * x 1 * (Pi.single α (1 : ℝ) : Fin 4 → ℝ) 1 +
      2 * x 2 * (Pi.single α (1 : ℝ) : Fin 4 → ℝ) 2 +
      2 * x 3 * (Pi.single α (1 : ℝ) : Fin 4 → ℝ) 3) = 2 * x α := by
    fin_cases α <;> simp
  rw [hdf, hfn, hdx]; ring

lemma cp2ScalarConn_curv (m : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (cp2ScalarConn m ν) μ x - partialDeriv4 (cp2ScalarConn m μ) ν x =
      cp2ScalarCurv m μ ν x := by
  have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  rw [partialDeriv4_cp2ScalarConn, partialDeriv4_cp2ScalarConn]
  match μ, ν with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [cp2ScalarCurv, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hD.ne']; ring

/-- Exact Fubini–Study 4-form Levi-Civita contraction:
`∑_{μνρσ} ε_{μνρσ} ω_{μν} ω_{ρσ} = 32 m² / (1 + x₀² + x₁² + x₂² + x₃²)³`. -/
theorem sum_leviCivita4_cp2ScalarCurv (m : ℤ) (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv m μ ν x * cp2ScalarCurv m ρ σ x) =
    32 * (m : ℝ) ^ 2 * (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) := by
  have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hskew : ∀ μ ν : Fin 4, cp2ScalarCurv m ν μ x = -cp2ScalarCurv m μ ν x := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [cp2ScalarCurv]
  have hpfaff :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv m μ ν x * cp2ScalarCurv m ρ σ x) =
      8 * (cp2ScalarCurv m 0 1 x * cp2ScalarCurv m 2 3 x -
           cp2ScalarCurv m 0 2 x * cp2ScalarCurv m 1 3 x +
           cp2ScalarCurv m 0 3 x * cp2ScalarCurv m 1 2 x) := by
    let F := fun μ ν => cp2ScalarCurv m μ ν x
    have hdiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by fin_cases μ <;> rfl
    change ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * F μ ν * F ρ σ =
      8 * (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)
    rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
    have h01 : F 1 0 = -F 0 1 := hskew 0 1
    have h02 : F 2 0 = -F 0 2 := hskew 0 2
    have h03 : F 3 0 = -F 0 3 := hskew 0 3
    have h12 : F 2 1 = -F 1 2 := hskew 1 2
    have h13 : F 3 1 = -F 1 3 := hskew 1 3
    have h23 : F 3 2 = -F 2 3 := hskew 2 3
    have hlc :
        leviCivita4 0 1 2 3 = 1 ∧ leviCivita4 0 1 3 2 = -1 ∧ leviCivita4 0 2 1 3 = -1 ∧
        leviCivita4 0 2 3 1 = 1 ∧ leviCivita4 0 3 1 2 = 1 ∧ leviCivita4 0 3 2 1 = -1 ∧
        leviCivita4 1 0 2 3 = -1 ∧ leviCivita4 1 0 3 2 = 1 ∧ leviCivita4 1 2 0 3 = 1 ∧
        leviCivita4 1 2 3 0 = -1 ∧ leviCivita4 1 3 0 2 = -1 ∧ leviCivita4 1 3 2 0 = 1 ∧
        leviCivita4 2 0 1 3 = 1 ∧ leviCivita4 2 0 3 1 = -1 ∧ leviCivita4 2 1 0 3 = -1 ∧
        leviCivita4 2 1 3 0 = 1 ∧ leviCivita4 2 3 0 1 = 1 ∧ leviCivita4 2 3 1 0 = -1 ∧
        leviCivita4 3 0 1 2 = -1 ∧ leviCivita4 3 0 2 1 = 1 ∧ leviCivita4 3 1 0 2 = 1 ∧
        leviCivita4 3 1 2 0 = -1 ∧ leviCivita4 3 2 0 1 = -1 ∧ leviCivita4 3 2 1 0 = 1 := by decide
    have hzero : ∀ μ ν ρ σ : Fin 4,
        (μ = ν ∨ μ = ρ ∨ μ = σ ∨ ν = ρ ∨ ν = σ ∨ ρ = σ) → leviCivita4 μ ν ρ σ = 0 := by
      decide
    simp only [hdiag, hzero, hlc, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, mul_zero,
      one_mul, neg_mul, add_zero, zero_add, h01, h02, h03, h12, h13, h23, true_or, or_true]
    ring
  rw [hpfaff]
  simp only [cp2ScalarCurv]
  field_simp [hD.ne']; ring

/-- **Exact Fubini–Study Kähler Normalization on `ℂℙ²`:**
`(1 / (16 π²)) ∫_{ℝ⁴} ∑_{μνρσ} ε_{μνρσ} ω_{FS, μν} ω_{FS, ρσ} d⁴x = 1`. -/
theorem cp2_fubiniStudy_volume_normalized :
    (1 / (16 * π ^ 2)) * ∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) * cp2ScalarCurv 1 μ ν x * cp2ScalarCurv 1 ρ σ x = 1 := by
  simp_rw [sum_leviCivita4_cp2ScalarCurv 1, integral_const_mul, integral_fubiniStudy_euclid4.2]
  field_simp [Real.pi_ne_zero]; norm_num

/-! ### 3. Smooth `SO(M)` and `PSU(N)` Connections & Non-Lifting Obstruction on `ℂℙ²` -/

/-- Abelian maximal-torus Fubini–Study `𝔰𝔬(M)` connection (`2 ≤ M`) on `ℂℙ²`. -/
def soCP2Conn {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  cp2ScalarConn m ν x • soBlockGen hM 0

/-- Abelian Fubini–Study `𝔰𝔬(3)` connection on `ℂℙ²`. -/
def so3CP2Conn (m : ℤ) : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  soCP2Conn (by omega : 2 * 1 ≤ 3) m

/-- Abelian maximal-torus Fubini–Study skew-Hermitian `𝔰𝔲(N)` connection on `ℂℙ²`. -/
def psunCP2Conn (N : ℕ) (m : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (((cp2ScalarConn m ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N

lemma contDiff_two_soCP2Conn {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (soCP2Conn hM m ν) :=
  (contDiff_two_cp2ScalarConn m ν).smul contDiff_const

lemma contDiff_two_psunCP2Conn (N : ℕ) (m : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (psunCP2Conn N m ν) :=
  (((Complex.ofRealCLM.contDiff.comp (contDiff_two_cp2ScalarConn m ν)).mul
    contDiff_const).div_const _).smul contDiff_const

lemma soCP2Conn_skew {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (soCP2Conn hM m ν x)ᵀ = -soCP2Conn hM m ν x := by
  unfold soCP2Conn; rw [Matrix.transpose_smul, soBlockGen_transpose, smul_neg]

lemma psunCP2Conn_mem_su {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (psunCP2Conn N m ν x)ᴴ = -psunCP2Conn N m ν x ∧
    Matrix.trace (psunCP2Conn N m ν x) = 0 := by
  have hH : (fundCocharacter N)ᴴ = fundCocharacter N := by
    unfold fundCocharacter; rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp
  unfold psunCP2Conn
  constructor
  · rw [Matrix.conjTranspose_smul, hH, ← neg_smul]
    congr 1; simp [div_eq_mul_inv]
  · rw [Matrix.trace_smul, fundCocharacter_trace hN, smul_zero]

/-- **Projective-Line Restriction Non-Lifting Obstruction on `ℂℙ²`:**
Restricting `cp2U1Transition 1 0` to `ℂℙ¹ ↪ ℂℙ²` (`z₂ = 0`) recovers `unitComplex x y`, so the
`U₀ ∩ U₁` transition restricted to `ℂℙ¹` lifts to `CompactSpin M` iff `2 ∣ m` and to `SU(N)`
iff `N ∣ m` (upgraded to the full 3-chart cocycle lifting equivalence across all overlaps and
triple overlaps in `CP2BundleLift.lean`). -/
theorem cp2_nonlifting_obstruction {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N) (m : ℤ) :
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      cp2U1Transition 1 0 ((x : ℂ) + (y : ℂ) * I, 0) = unitComplex x y) ∧
    ((∃ s : ℝ × ℝ → CompactSpin M,
      (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s z).1.val) {z | z ≠ 0}) ∧
      (∀ z, z ≠ 0 → (spinCoverHom M (s z)).1.1 =
        soSphereTransition (by omega : 2 * 1 ≤ M) m z.1 z.2)) ↔ (2 : ℤ) ∣ m) ∧
    ((∃ g : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ,
      ContinuousOn g {z | z ≠ 0} ∧
      (∀ z, z ≠ 0 → g z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ z, z ≠ 0 → ∀ X, g z * X * (g z)ᴴ =
        puSphereTransition N m z.1 z.2 * X * (puSphereTransition N m z.1 z.2)ᴴ)) ↔
      (N : ℤ) ∣ m) := by
  refine ⟨fun x y _ => ?_, soSphereTransition_lifts_to_Spin_iff hM m,
    puSphereTransition_lifts_to_SU_iff hN m⟩
  unfold cp2U1Transition cp2HomLift unitComplex
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1; congr 1
  rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
