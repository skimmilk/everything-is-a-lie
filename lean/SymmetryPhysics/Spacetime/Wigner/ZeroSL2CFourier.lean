/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.OtherOrbitsStrongContinuity
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Bruhat Generators & 2D Fourier Picture for `SL(2, ℂ)` Principal Series

Explicit upper-unipotent `upperUnipSL2`, diagonal `diagSL2C`, and Weyl `weylSL2C` generators of
`SL(2, ℂ)` with Bruhat decomposition `sl2c_bruhat_decomp`, bounded/unitary `L²(ℂ)` multiplication
operators, and the exact Fourier-space actions `fourier_upperUnip_eq` and `fourier_diagSL2_coeFn`
of `sl2cPrincipalSeriesRep ν m` under `sl2cFourier := Lp.fourierTransformₗᵢ ℂ ℂ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-! ### Section 1: `SL(2, ℂ)` Bruhat Generators & 2D Fourier Action -/

/-- Upper-unipotent transvection `[[1, b], [0, 1]] ∈ SL(2, ℂ)`. -/
def upperUnipSL2 (b : ℂ) : SL2C := ⟨!![1, b; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
/-- Diagonal element `[[a, 0], [0, a⁻¹]] ∈ SL(2, ℂ)`. -/
def diagSL2C (a : ℂ) (ha : a ≠ 0) : SL2C := ⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two]; simp [ha]⟩
/-- Weyl involution `[[0, 1], [-1, 0]] ∈ SL(2, ℂ)`. -/
def weylSL2C : SL2C := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; simp⟩

lemma upperUnipSL2_inv (b : ℂ) : (upperUnipSL2 b)⁻¹ = upperUnipSL2 (-b) :=
  inv_eq_of_mul_eq_one_left <| Subtype.ext <| by
    change (upperUnipSL2 (-b)).1 * (upperUnipSL2 b).1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnipSL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagSL2C_inv (a : ℂ) (ha : a ≠ 0) : (diagSL2C a ha)⁻¹ = diagSL2C a⁻¹ (inv_ne_zero ha) :=
  inv_eq_of_mul_eq_one_left <| Subtype.ext <| by
    change (diagSL2C a⁻¹ (inv_ne_zero ha)).1 * (diagSL2C a ha).1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL2C, Matrix.mul_apply, Fin.sum_univ_two, ha]

lemma weylSL2C_inv : weylSL2C⁻¹ = ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two]; simp⟩ :=
  inv_eq_of_mul_eq_one_left <| Subtype.ext <| by
    change !![(0 : ℂ), -1; 1, 0] * weylSL2C.1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylSL2C, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact Bruhat decomposition: every `A ∈ SL(2, ℂ)` is a product of `upperUnipSL2`, `diagSL2C`,
and at most one `weylSL2C`. -/
theorem sl2c_bruhat_decomp (A : SL2C) :
    (∃ (a : ℂ) (ha : a ≠ 0) (b : ℂ), A = upperUnipSL2 b * diagSL2C a ha) ∨
    (∃ (b₁ b₂ c : ℂ) (hc : c ≠ 0), A = upperUnipSL2 b₁ * weylSL2C * diagSL2C c hc * upperUnipSL2 b₂) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2; rwa [Matrix.det_fin_two] at h
  by_cases hc : A.1 1 0 = 0
  · have ha : A.1 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul, hc, mul_zero, sub_zero] at hdet; exact zero_ne_one hdet
    left; refine ⟨A.1 0 0, ha, A.1 0 1 * A.1 0 0, Subtype.ext ?_⟩
    change A.1 = (upperUnipSL2 _).1 * (diagSL2C _ _).1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperUnipSL2, diagSL2C, Matrix.mul_apply, Fin.sum_univ_two, hc, ha]
    · rw [hc, mul_zero, sub_zero] at hdet; field_simp [ha]; linear_combination hdet
  · right; refine ⟨A.1 0 0 / A.1 1 0, A.1 1 1 / A.1 1 0, -A.1 1 0, neg_ne_zero.mpr hc, Subtype.ext ?_⟩
    change A.1 = (((upperUnipSL2 _).1 * weylSL2C.1) * (diagSL2C _ _).1) * (upperUnipSL2 _).1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperUnipSL2, weylSL2C, diagSL2C, Matrix.mul_apply, Fin.sum_univ_two, hc]
    · field_simp [hc]; linear_combination -hdet
    · field_simp [hc]

/-- 2D unitary Fourier transform `L²(ℂ) ≃ₗᵢ[ℂ] L²(ℂ)`. -/
abbrev sl2cFourier : SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2 := Lp.fourierTransformₗᵢ ℂ ℂ

lemma real_inner_complex_eq (z w : ℂ) : ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]; simp [Complex.mul_re]; ring

lemma real_inner_complex_mul_left (c z w : ℂ) : ⟪c * z, w⟫_ℝ = ⟪z, star c * w⟫_ℝ := by
  simp only [real_inner_complex_eq, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

lemma det_complex_mul_real (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  change L.det = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = c.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = c.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = -c.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = c.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]; ring

lemma map_complex_mul_left {c : ℂ} (hc : c ≠ 0) :
    Measure.map (fun z : ℂ => c * z) (volume : Measure ℂ) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) • (volume : Measure ℂ) := by
  have hmeas : Measurable fun z : ℂ => c * z := (continuous_const.mul continuous_id).measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul]
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  have hL_eq : (fun z : ℂ => c * z) = L := funext fun z => by change c * z = z * c; ring
  have hL_det : L.det = ‖c‖ ^ 2 := det_complex_mul_real c
  rw [hL_eq, Measure.addHaar_preimage_linearMap volume (by rw [hL_det]; positivity) s, hL_det,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]

lemma integral_complex_mul_left {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) :
    ∫ z : ℂ, f (c * z) ∂(volume : Measure ℂ) = (((‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • ∫ w : ℂ, f w ∂volume := by
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z => c * z, invFun := fun w => c⁻¹ * w
      left_inv := fun z => by simp [hc], right_inv := fun w => by simp [hc]
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  rw [show (fun z => f (c * z)) = fun z => f (e z) from rfl, ← e.measurableEmbedding.integral_map f,
    show Measure.map e volume = Measure.map (fun z : ℂ => c * z) volume from rfl, map_complex_mul_left hc,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), Complex.real_smul, smul_eq_mul]

lemma lintegral_complex_mul_left {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z : ℂ, f (c * z) ∂(volume : Measure ℂ) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) * ∫⁻ w : ℂ, f w ∂volume := by
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z => c * z, invFun := fun w => c⁻¹ * w
      left_inv := fun z => by simp [hc], right_inv := fun w => by simp [hc]
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  rw [show (fun z => f (c * z)) = fun z => f (e z) from rfl, ← e.measurableEmbedding.lintegral_map f,
    show Measure.map e volume = Measure.map (fun z : ℂ => c * z) volume from rfl, map_complex_mul_left hc,
    lintegral_smul_measure, smul_eq_mul]

lemma qmp_complex_mul_left {c : ℂ} (hc : c ≠ 0) :
    Measure.QuasiMeasurePreserving (fun z : ℂ => c * z) (volume : Measure ℂ) volume := by
  refine ⟨(continuous_const.mul continuous_id).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [map_complex_mul_left hc, Measure.smul_apply, h0, smul_zero]

private lemma memLp_mulBounded {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ)
    (hC : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) (ψ : Lp ℂ 2 μ) : MemLp (fun z => φ z * ψ z) 2 μ := by
  obtain ⟨C, hC'⟩ := hC
  refine ⟨hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ), ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  have hle : eLpNorm (fun z => φ z * ψ z) 2 μ ≤ ENNReal.ofReal C * eLpNorm ψ 2 μ :=
    (eLpNorm_mono_ae (ae_of_all _ fun z => by
      change ‖φ z * ψ z‖ ≤ ‖(C • (ψ : ℂ → ℂ)) z‖
      rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hC' z) (norm_nonneg _))).trans_eq
      (by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0])
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ψ))

/-- Bounded multiplication operator on `Lp ℂ 2 μ`. -/
def mulBoundedLp {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let C₀ := Classical.choose hC; let hC₀ := Classical.choose_spec hC
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_mulBounded φ hφ hC ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext <| by
        filter_upwards [(memLp_mulBounded φ hφ hC (ψ₁ + ψ₂)).coeFn_toLp, (memLp_mulBounded φ hφ hC ψ₁).coeFn_toLp,
          (memLp_mulBounded φ hφ hC ψ₂).coeFn_toLp, Lp.coeFn_add ψ₁ ψ₂,
          Lp.coeFn_add ((memLp_mulBounded φ hφ hC ψ₁).toLp _) ((memLp_mulBounded φ hφ hC ψ₂).toLp _)] with z h12 h1 h2 ha1 ha2
        change ((memLp_mulBounded φ hφ hC (ψ₁ + ψ₂)).toLp _) z = (((memLp_mulBounded φ hφ hC ψ₁).toLp _) + ((memLp_mulBounded φ hφ hC ψ₂).toLp _)) z
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, h1, h2, mul_add]
      map_smul' := fun c ψ => Lp.ext <| by
        filter_upwards [(memLp_mulBounded φ hφ hC (c • ψ)).coeFn_toLp, (memLp_mulBounded φ hφ hC ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c ((memLp_mulBounded φ hφ hC ψ).toLp _)] with z h1 h2 hs1 hs2
        change ((memLp_mulBounded φ hφ hC (c • ψ)).toLp _) z = (c • ((memLp_mulBounded φ hφ hC ψ).toLp _)) z
        rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2]; ring }
    (max C₀ 0) fun ψ => by
      have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
      change ‖(memLp_mulBounded φ hφ hC ψ).toLp _‖ ≤ max C₀ 0 * ‖ψ‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top ψ).ne) ?_
      exact (eLpNorm_mono_ae (ae_of_all _ fun z => by
        change ‖φ z * ψ z‖ ≤ ‖((max C₀ 0) • (ψ : ℂ → ℂ)) z‖
        rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right ((hC₀ z).trans (le_max_left _ _)) (norm_nonneg _))).trans_eq
        (by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0])

lemma mulBoundedLp_coeFn {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ)
    (hC : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) (ψ : Lp ℂ 2 μ) :
    mulBoundedLp (μ := μ) φ hφ hC ψ =ᵐ[μ] fun z => φ z * ψ z := (memLp_mulBounded φ hφ hC ψ).coeFn_toLp

lemma mulBoundedLp_norm_le {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) (ψ : Lp ℂ 2 μ) :
    ‖mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ‖ ≤ C * ‖ψ‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : ‖mulBoundedLp (μ := μ) φ hφ ⟨C, hC⟩ ψ‖ = (eLpNorm (fun z => φ z * ψ z) 2 μ).toReal := by
    rw [Lp.norm_def]; exact congr_arg ENNReal.toReal (eLpNorm_congr_ae (mulBoundedLp_coeFn φ hφ ⟨C, hC⟩ ψ))
  rw [h1, Lp.norm_def, ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top ψ).ne) ?_
  exact (eLpNorm_mono_ae (ae_of_all _ fun z => by
    change ‖φ z * ψ z‖ ≤ ‖(C • (ψ : ℂ → ℂ)) z‖
    rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))).trans_eq
    (by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0])

lemma mulBoundedLp_congr {μ : Measure ℂ} {φ₁ φ₂ : ℂ → ℂ} (h₁ : Measurable φ₁) (h₂ : Measurable φ₂)
    (hC₁ : ∃ C : ℝ, ∀ z, ‖φ₁ z‖ ≤ C) (hC₂ : ∃ C : ℝ, ∀ z, ‖φ₂ z‖ ≤ C) (heq : φ₁ =ᵐ[μ] φ₂) (ψ : Lp ℂ 2 μ) :
    mulBoundedLp (μ := μ) φ₁ h₁ hC₁ ψ = mulBoundedLp (μ := μ) φ₂ h₂ hC₂ ψ :=
  Lp.ext (by filter_upwards [mulBoundedLp_coeFn φ₁ h₁ hC₁ ψ, mulBoundedLp_coeFn φ₂ h₂ hC₂ ψ, heq] with z h1 h2 h; rw [h1, h2, h])

private lemma memLp_mulUnitary {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ) (h1 : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (ψ : Lp ℂ 2 μ) : MemLp (fun z => φ z * ψ z) 2 μ :=
  ⟨hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ), by
    have hnorm : ∀ᵐ z ∂μ, ‖φ z * ψ z‖ = ‖ψ z‖ := by filter_upwards [h1] with z hz; rw [norm_mul, hz, one_mul]
    rw [eLpNorm_congr_norm_ae hnorm]; exact Lp.eLpNorm_lt_top ψ⟩

/-- Unitary multiplication operator on `Lp ℂ 2 μ` for an a.e.-unimodular measurable function `φ`. -/
def mulUnitaryLp {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ) (h1 : ∀ᵐ z ∂μ, ‖φ z‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { toFun := fun ψ => (memLp_mulUnitary φ hφ h1 ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext <| by
        filter_upwards [(memLp_mulUnitary φ hφ h1 (ψ₁ + ψ₂)).coeFn_toLp, (memLp_mulUnitary φ hφ h1 ψ₁).coeFn_toLp,
          (memLp_mulUnitary φ hφ h1 ψ₂).coeFn_toLp, Lp.coeFn_add ψ₁ ψ₂,
          Lp.coeFn_add ((memLp_mulUnitary φ hφ h1 ψ₁).toLp _) ((memLp_mulUnitary φ hφ h1 ψ₂).toLp _)] with z h12 h1' h2 ha1 ha2
        change ((memLp_mulUnitary φ hφ h1 (ψ₁ + ψ₂)).toLp _) z = (((memLp_mulUnitary φ hφ h1 ψ₁).toLp _) + ((memLp_mulUnitary φ hφ h1 ψ₂).toLp _)) z
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, h1', h2, mul_add]
      map_smul' := fun c ψ => Lp.ext <| by
        filter_upwards [(memLp_mulUnitary φ hφ h1 (c • ψ)).coeFn_toLp, (memLp_mulUnitary φ hφ h1 ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c ((memLp_mulUnitary φ hφ h1 ψ).toLp _)] with z h1' h2 hs1 hs2
        change ((memLp_mulUnitary φ hφ h1 (c • ψ)).toLp _) z = (c • ((memLp_mulUnitary φ hφ h1 ψ).toLp _)) z
        rw [h1', hs2, Pi.smul_apply, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2]; ring }
  norm_map' := fun ψ => by
    change ‖(memLp_mulUnitary φ hφ h1 ψ).toLp _‖ = ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (by filter_upwards [h1] with z hz; rw [norm_mul, hz, one_mul]))

lemma mulUnitaryLp_coeFn {μ : Measure ℂ} (φ : ℂ → ℂ) (hφ : Measurable φ) (h1 : ∀ᵐ z ∂μ, ‖φ z‖ = 1)
    (ψ : Lp ℂ 2 μ) : mulUnitaryLp (μ := μ) φ hφ h1 ψ =ᵐ[μ] fun z => φ z * ψ z := (memLp_mulUnitary φ hφ h1 ψ).coeFn_toLp

/-- Fourier phase function `ξ ↦ exp(-2π i ⟪b, ξ⟫_ℝ)`. -/
def fourierPhase2D (b : ℂ) (ξ : ℂ) : ℂ := Complex.exp (((-2 * Real.pi * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I)

lemma measurable_fourierPhase2D (b : ℂ) : Measurable (fourierPhase2D b) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).measurable

lemma norm_fourierPhase2D (b ξ : ℂ) : ‖fourierPhase2D b ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma fourier_schwartz_shift (b : ℂ) (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (fun z => f (z - b)) ξ = fourierPhase2D b ξ * (𝓕 f) ξ := by
  change ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b) ∂volume =
    fourierPhase2D b ξ * ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • f z ∂volume
  rw [← integral_add_right_eq_self (fun z => Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b)) b, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel_right, Circle.smul_def, Real.fourierChar_apply, fourierPhase2D,
    inner_add_left, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma sl2c_fourier_fubini_shift (b : ℂ) (f g : 𝓢(ℂ, ℂ)) :
    ∫ ξ : ℂ, (fourierPhase2D b ξ * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * star (g ξ) ∂volume =
      ∫ z : ℂ, f (z - b) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume := by
  have hshift : ∀ ξ : ℂ, fourierPhase2D b ξ * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
      ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b) ∂volume := fun ξ => by
    rw [← fourier_schwartz_shift b f ξ]; rfl
  simp_rw [hshift]
  have hf_int : Integrable (fun z : ℂ => f (z - b)) volume := (f.integrable).comp_sub_right b
  have hg_int : Integrable (fun ξ : ℂ => star (g ξ)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable
  have hc : Continuous fun p : ℂ × ℂ => (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst).neg)
  have hprod : Integrable (Function.uncurry fun ξ z : ℂ =>
      (Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b)) * star (g ξ)) (volume.prod volume) :=
    (hg_int.norm.mul_prod hf_int.norm).mono'
      ((hc.aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd).mul hg_int.aestronglyMeasurable.comp_fst)
      (ae_of_all _ fun ⟨ξ, z⟩ => by
        simp only [Function.uncurry, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm ‖star (g ξ)‖]; rfl)
  calc ∫ ξ : ℂ, (∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b) ∂volume) * star (g ξ) ∂volume
      = ∫ ξ : ℂ, ∫ z : ℂ, (Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b)) * star (g ξ) ∂volume ∂volume := by simp_rw [integral_mul_const]
    _ = ∫ z : ℂ, ∫ ξ : ℂ, (Real.fourierChar (-⟪z, ξ⟫_ℝ) • f (z - b)) * star (g ξ) ∂volume ∂volume := integral_integral_swap hprod
    _ = ∫ z : ℂ, f (z - b) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          have hstar : star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) =
              ∫ ξ : ℂ, (Real.fourierChar (-⟪z, ξ⟫_ℝ) : ℂ) * star (g ξ) ∂volume := by
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Complex.star_def, ← integral_conj]
            refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, map_mul, real_inner_comm, ← Circle.coe_inv_eq_conj,
              ← Real.fourierChar.map_neg_eq_inv]
          rw [hstar, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_); simp only [Circle.smul_def, smul_eq_mul]; ring

private lemma sl2c_fourier_inner_schwartz (g : 𝓢(ℂ, ℂ)) (φ : SL2CPrincipalSeriesL2) :
    ⟪g.toLp 2, sl2cFourier φ⟫_ℂ = ⟪(𝓕⁻ g).toLp 2, φ⟫_ℂ := by
  have h1 := sl2cFourier.inner_map_map (sl2cFourier.symm (g.toLp 2)) φ
  rw [sl2cFourier.apply_symm_apply] at h1
  have h2 : sl2cFourier.symm (g.toLp 2) = (𝓕⁻ g).toLp 2 := SchwartzMap.toLp_fourierInv_eq g
  rw [h2] at h1; exact h1

private lemma sl2c_toLpCLM_eq (g : 𝓢(ℂ, ℂ)) :
    SchwartzMap.toLpCLM ℝ ℂ 2 volume g = g.toLp 2 volume := rfl

private lemma sl2c_eq_of_inner_schwartz {φ₁ φ₂ : SL2CPrincipalSeriesL2}
    (h : ∀ g : 𝓢(ℂ, ℂ), ⟪g.toLp 2 volume, φ₁⟫_ℂ = ⟪g.toLp 2 volume, φ₂⟫_ℂ) : φ₁ = φ₂ := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  refine ext_inner_left ℂ fun χ => DenseRange.induction_on
    (p := fun χ => ⟪χ, φ₁⟫_ℂ = ⟪χ, φ₂⟫_ℂ) hdense χ
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) fun g => ?_
  simpa only [sl2c_toLpCLM_eq] using h g

private lemma sl2c_upperUnip_schwartz_eq (ν : ℝ) (m : ℤ) (b : ℂ) (f : 𝓢(ℂ, ℂ)) :
    sl2cPrincipalSeriesRep ν m (upperUnipSL2 b) (f.toLp 2) =
      ((f.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume b)).toLp _ := by
  have hmem_s := (f.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume b)
  have hinv : (upperUnipSL2 b)⁻¹ = upperUnipSL2 (-b) := upperUnipSL2_inv b
  have hden (z : ℂ) : mobiusDenom (upperUnipSL2 b)⁻¹ z = 1 := by rw [hinv]; simp [mobiusDenom, upperUnipSL2]
  have hact (z : ℂ) : mobiusAct (upperUnipSL2 b)⁻¹ z = z - b := by rw [hinv]; simp [mobiusAct, mobiusDenom, upperUnipSL2, sub_eq_add_neg]
  have hmem_toLp : MemLp (fun z => psChar ν m (mobiusDenom (upperUnipSL2 b)⁻¹ z) * (f.toLp 2 : ℂ → ℂ) (mobiusAct (upperUnipSL2 b)⁻¹ z)) 2 volume :=
    hmem_s.ae_eq (by
      filter_upwards [(measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume)] with z hz
      simp only [Function.comp_apply] at hz; rw [hden z, hact z, hz]; simp [psChar])
  apply Lp.ext
  filter_upwards [hmem_toLp.coeFn_toLp, hmem_s.coeFn_toLp,
    (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume)] with z h1 h2 h3
  simp only [Function.comp_apply] at h3
  change (hmem_toLp.toLp _ : ℂ → ℂ) z = (hmem_s.toLp _) z
  rw [h1, h2, hden z, hact z, h3]; simp [psChar]

private lemma fourier_upperUnip_schwartz (ν : ℝ) (m : ℤ) (b : ℂ) (f : 𝓢(ℂ, ℂ)) :
    sl2cFourier (sl2cPrincipalSeriesRep ν m (upperUnipSL2 b) (f.toLp 2)) =
      mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b))
        (sl2cFourier (f.toLp 2)) := by
  refine sl2c_eq_of_inner_schwartz fun g => ?_
  have hff_ae : (sl2cFourier (f.toLp 2) : ℂ → ℂ) =ᵐ[volume] ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := by
    have h1 : sl2cFourier (f.toLp 2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
    rw [h1]; exact (𝓕 f).coeFn_toLp 2 volume
  have hL_eq : ⟪(𝓕⁻ g).toLp 2, ((f.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume b)).toLp _⟫_ℂ =
      ∫ z : ℂ, f (z - b) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ g).coeFn_toLp 2 volume,
      ((f.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume b)).coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply]
  have hR_eq : ⟪g.toLp 2, mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b)
        (ae_of_all _ (norm_fourierPhase2D b)) (sl2cFourier (f.toLp 2))⟫_ℂ =
      ∫ ξ : ℂ, (fourierPhase2D b ξ * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * star (g ξ) ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume, mulUnitaryLp_coeFn _ _ _ (sl2cFourier (f.toLp 2)), hff_ae] with ξ h1 h2 h3
    rw [h1, h2, h3]; simp [RCLike.inner_apply]
  rw [sl2c_fourier_inner_schwartz, sl2c_upperUnip_schwartz_eq, hL_eq, hR_eq]
  exact (sl2c_fourier_fubini_shift b f g).symm

/-- Exact Fourier-space action of `upperUnipSL2 b` on `sl2cPrincipalSeriesRep ν m`. -/
theorem fourier_upperUnip_eq (ν : ℝ) (m : ℤ) (b : ℂ) (ψ : SL2CPrincipalSeriesL2) :
    sl2cFourier (sl2cPrincipalSeriesRep ν m (upperUnipSL2 b) ψ) =
      mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b) (ae_of_all _ (norm_fourierPhase2D b))
        (sl2cFourier ψ) := by
  let L₁ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    sl2cFourier.toLinearIsometry.toContinuousLinearMap ∘L
      (sl2cPrincipalSeriesRep ν m (upperUnipSL2 b)).toContinuousLinearMap
  let L₂ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    (mulUnitaryLp (fourierPhase2D b) (measurable_fourierPhase2D b)
      (ae_of_all _ (norm_fourierPhase2D b))).toContinuousLinearMap ∘L
      sl2cFourier.toLinearIsometry.toContinuousLinearMap
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  refine DenseRange.induction_on (p := fun χ => L₁ χ = L₂ χ) hdense ψ (isClosed_eq L₁.continuous L₂.continuous) fun f => ?_
  dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [sl2c_toLpCLM_eq]
  exact fourier_upperUnip_schwartz ν m b f

private lemma sl2c_fourier_fubini_dil (a : ℂ) (f g : 𝓢(ℂ, ℂ)) :
    ∫ ξ : ℂ, ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (star a ^ 2 * ξ) * star (g ξ) ∂volume =
      ∫ w : ℂ, f w * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (a ^ 2 * w)) ∂volume := by
  have hg_int : Integrable (fun ξ : ℂ => star (g ξ)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable
  have hc : Continuous fun p : ℂ × ℂ => (Real.fourierChar (-⟪p.2, star a ^ 2 * p.1⟫_ℝ) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_snd.inner (continuous_const.mul continuous_fst)).neg)
  have hprod : Integrable (Function.uncurry fun ξ w : ℂ =>
      (Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) • f w) * star (g ξ)) (volume.prod volume) :=
    (hg_int.norm.mul_prod f.integrable.norm).mono'
      ((hc.aestronglyMeasurable.mul f.integrable.aestronglyMeasurable.comp_snd).mul hg_int.aestronglyMeasurable.comp_fst)
      (ae_of_all _ fun ⟨ξ, w⟩ => by
        simp only [Function.uncurry, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm ‖star (g ξ)‖]; rfl)
  calc ∫ ξ : ℂ, ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (star a ^ 2 * ξ) * star (g ξ) ∂volume
      = ∫ ξ : ℂ, ∫ w : ℂ, (Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) • f w) * star (g ξ) ∂volume ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_); rw [SchwartzMap.fourier_coe]; exact (integral_mul_const _ _).symm
    _ = ∫ w : ℂ, ∫ ξ : ℂ, (Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) • f w) * star (g ξ) ∂volume ∂volume := integral_integral_swap hprod
    _ = ∫ w : ℂ, f w * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (a ^ 2 * w)) ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only
          have hstar : star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (a ^ 2 * w)) =
              ∫ ξ : ℂ, (Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) : ℂ) * star (g ξ) ∂volume := by
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Complex.star_def, ← integral_conj]
            refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, map_mul, real_inner_comm, real_inner_complex_mul_left,
              show star (a ^ 2) = star a ^ 2 by simp, ← Circle.coe_inv_eq_conj, ← Real.fourierChar.map_neg_eq_inv]
            rfl
          rw [hstar, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_); simp only [Circle.smul_def, smul_eq_mul]; ring

/-- Exact Fourier-space action of `diagSL2C a ha` on `sl2cPrincipalSeriesRep ν m`. -/
theorem fourier_diagSL2_coeFn (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0) (ψ : SL2CPrincipalSeriesL2) :
    sl2cFourier (sl2cPrincipalSeriesRep ν m (diagSL2C a ha) ψ) =ᵐ[volume]
      fun ξ => ((((‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m)) *
        (sl2cFourier ψ) (star a ^ 2 * ξ) := by
  let c₀ : ℂ := (((‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m)
  have hc₀_norm : ‖c₀‖ = ‖a‖ ^ 2 := by
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    simp only [c₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show ‖Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
      norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), div_self hna, _root_.one_zpow, mul_one]
  have hstar_ne : star a ^ 2 ≠ 0 := pow_ne_zero 2 (star_ne_zero.mpr ha)
  have hmp_dil : Measure.QuasiMeasurePreserving (fun ξ : ℂ => star a ^ 2 * ξ) volume volume := qmp_complex_mul_left hstar_ne
  have hnorm_dil (φ : SL2CPrincipalSeriesL2) : eLpNorm (fun ξ => c₀ * φ (star a ^ 2 * ξ)) 2 volume = eLpNorm φ 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    congr 1; simp only [ENNReal.toReal_ofNat]
    have hch := lintegral_complex_mul_left hstar_ne (fun w => ‖φ w‖ₑ ^ (2 : ℝ))
    rw [show ‖star a ^ 2‖ ^ 2 = ‖a‖ ^ 4 by rw [norm_pow, norm_star]; ring] at hch
    have heq : (fun ξ : ℂ => ‖c₀ * φ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ)) =
        fun ξ : ℂ => ENNReal.ofReal (‖a‖ ^ 4) * ‖φ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ) := funext fun ξ => by
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm, hc₀_norm,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg _), show (‖a‖ ^ 2) ^ 2 = ‖a‖ ^ 4 by ring]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hch, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  let hmem (φ : SL2CPrincipalSeriesL2) : MemLp (fun ξ => c₀ * φ (star a ^ 2 * ξ)) 2 volume :=
    ⟨aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving hmp_dil),
      (hnorm_dil φ).symm ▸ Lp.eLpNorm_lt_top φ⟩
  let D : SL2CPrincipalSeriesL2 →ₗᵢ[ℂ] SL2CPrincipalSeriesL2 :=
    { toLinearMap :=
        { toFun := fun φ => (hmem φ).toLp _
          map_add' := fun φ₁ φ₂ => Lp.ext <| by
            filter_upwards [(hmem (φ₁ + φ₂)).coeFn_toLp, (hmem φ₁).coeFn_toLp, (hmem φ₂).coeFn_toLp,
              hmp_dil.ae_eq_comp (Lp.coeFn_add φ₁ φ₂), Lp.coeFn_add ((hmem φ₁).toLp _) ((hmem φ₂).toLp _)] with ξ h12 h1 h2 ha1 ha2
            simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2
            change ((hmem (φ₁ + φ₂)).toLp _) ξ = (((hmem φ₁).toLp _) + ((hmem φ₂).toLp _)) ξ; rw [h12, ha2, ha1, h1, h2, mul_add]
          map_smul' := fun c φ => Lp.ext <| by
            filter_upwards [(hmem (c • φ)).coeFn_toLp, (hmem φ).coeFn_toLp,
              hmp_dil.ae_eq_comp (Lp.coeFn_smul c φ), Lp.coeFn_smul c ((hmem φ).toLp _)] with ξ h1 h2 hs1 hs2
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hs1 hs2
            change ((hmem (c • φ)).toLp _) ξ = (c • ((hmem φ).toLp _)) ξ; rw [h1, hs2, hs1, h2]; ring }
      norm_map' := fun φ => by change ‖(hmem φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def, hnorm_dil] }
  suffices hEq : sl2cFourier (sl2cPrincipalSeriesRep ν m (diagSL2C a ha) ψ) = D (sl2cFourier ψ) by
    rw [hEq]; exact (hmem (sl2cFourier ψ)).coeFn_toLp
  let L₁ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    sl2cFourier.toLinearIsometry.toContinuousLinearMap ∘L (sl2cPrincipalSeriesRep ν m (diagSL2C a ha)).toContinuousLinearMap
  let L₂ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    D.toContinuousLinearMap ∘L sl2cFourier.toLinearIsometry.toContinuousLinearMap
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  refine DenseRange.induction_on (p := fun χ => L₁ χ = L₂ χ) hdense ψ (isClosed_eq L₁.continuous L₂.continuous) fun f => ?_
  dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [sl2c_toLpCLM_eq]
  refine sl2c_eq_of_inner_schwartz fun g => ?_
  have hinv : (diagSL2C a ha)⁻¹ = diagSL2C a⁻¹ (inv_ne_zero ha) := diagSL2C_inv a ha
  have hden (z : ℂ) : mobiusDenom (diagSL2C a ha)⁻¹ z = a := by rw [hinv]; simp [mobiusDenom, diagSL2C]
  have hact (z : ℂ) : mobiusAct (diagSL2C a ha)⁻¹ z = (a ^ 2)⁻¹ * z := by
    rw [hinv]; simp only [mobiusAct, mobiusDenom, diagSL2C, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]; field_simp [ha]
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hfm : MemLp (fun z : ℂ => psChar ν m a * f ((a ^ 2)⁻¹ * z)) 2 volume := by
    refine ⟨aestronglyMeasurable_const.mul (f.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_complex_mul_left (inv_ne_zero ha2_ne))), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have heq : (fun z : ℂ => ‖psChar ν m a * f ((a ^ 2)⁻¹ * z)‖ₑ ^ (2 : ℝ)) =
        fun z : ℂ => ‖psChar ν m a‖ₑ ^ (2 : ℝ) * ‖f ((a ^ 2)⁻¹ * z)‖ₑ ^ (2 : ℝ) := funext fun z => by
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [heq, lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne,
      lintegral_complex_mul_left (inv_ne_zero ha2_ne) (fun w => ‖f w‖ₑ ^ (2 : ℝ))]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp (f.memLp 2 volume).2))
  have hmem_diag_toLp : MemLp (fun z => psChar ν m (mobiusDenom (diagSL2C a ha)⁻¹ z) * (f.toLp 2 : ℂ → ℂ) (mobiusAct (diagSL2C a ha)⁻¹ z)) 2 volume :=
    hfm.ae_eq (by
      filter_upwards [(qmp_complex_mul_left (inv_ne_zero ha2_ne)).ae_eq_comp (f.coeFn_toLp 2 volume)] with z hz
      simp only [Function.comp_apply] at hz; rw [hden z, hact z, hz])
  have hdiag_eq : sl2cPrincipalSeriesRep ν m (diagSL2C a ha) (f.toLp 2) = hfm.toLp _ := by
    apply Lp.ext
    filter_upwards [hmem_diag_toLp.coeFn_toLp, hfm.coeFn_toLp,
      (qmp_complex_mul_left (inv_ne_zero ha2_ne)).ae_eq_comp (f.coeFn_toLp 2 volume)] with z h1 h2 h3
    simp only [Function.comp_apply] at h3
    change (hmem_diag_toLp.toLp _ : ℂ → ℂ) z = (hfm.toLp _) z
    rw [h1, h2, hden z, hact z, h3]
  have hff_ae : (sl2cFourier (f.toLp 2) : ℂ → ℂ) =ᵐ[volume] ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) := by
    have h1 : sl2cFourier (f.toLp 2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
    rw [h1]; exact (𝓕 f).coeFn_toLp 2 volume
  have hL_eq : ⟪(𝓕⁻ g).toLp 2, hfm.toLp _⟫_ℂ =
      ∫ z : ℂ, (psChar ν m a * f ((a ^ 2)⁻¹ * z)) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ g).coeFn_toLp 2 volume, hfm.coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply]
  have hR_eq : ⟪g.toLp 2, (hmem (sl2cFourier (f.toLp 2))).toLp _⟫_ℂ =
      ∫ ξ : ℂ, (c₀ * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (star a ^ 2 * ξ)) * star (g ξ) ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume, (hmem (sl2cFourier (f.toLp 2))).coeFn_toLp,
      hmp_dil.ae_eq_comp hff_ae] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]; simp [RCLike.inner_apply]
  have hD_app : D (sl2cFourier (f.toLp 2)) = (hmem (sl2cFourier (f.toLp 2))).toLp _ := rfl
  rw [sl2c_fourier_inner_schwartz, hdiag_eq, hD_app, hL_eq, hR_eq]
  have hlhs_ch : ∫ z : ℂ, (psChar ν m a * f ((a ^ 2)⁻¹ * z)) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume =
      psChar ν m a * (((‖a‖ ^ 4 : ℝ) : ℂ) * ∫ w : ℂ, f w * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (a ^ 2 * w)) ∂volume) := by
    have h1 := integral_complex_mul_left ha2_ne (fun z => (psChar ν m a * f ((a ^ 2)⁻¹ * z)) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z))
    rw [show (‖a ^ 2‖ ^ 2 : ℝ) = ‖a‖ ^ 4 by rw [norm_pow]; ring] at h1
    have hmul : ∫ z : ℂ, (psChar ν m a * f ((a ^ 2)⁻¹ * z)) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z) ∂volume =
        (((‖a‖ ^ 4 : ℝ) : ℂ)) * ∫ w : ℂ, (psChar ν m a * f w) * star (((𝓕⁻ g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (a ^ 2 * w)) ∂volume := by
      have h2 := congr_arg (fun x : ℂ => (((‖a‖ ^ 4 : ℝ) : ℂ)) * x) h1
      simp only [smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (by positivity : (‖a‖ ^ 4 : ℝ) ≠ 0), Complex.ofReal_one, one_mul] at h2
      rw [← h2]; congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_); simp [ha2_ne]
    rw [hmul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); ring
  have hps_mul : psChar ν m a * ((‖a‖ ^ 4 : ℝ) : ℂ) = c₀ := by
    simp only [psChar, ha, ↓reduceIte, c₀]
    have hna : (‖a‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hcancel : (((‖a‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖a‖ ^ 4 : ℝ) : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp [hna]
    calc (((‖a‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m * ((‖a‖ ^ 4 : ℝ) : ℂ)
        = ((((‖a‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((‖a‖ ^ 4 : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m := by ring
      _ = c₀ := by rw [hcancel]
  rw [hlhs_ch, ← mul_assoc, hps_mul]
  have hcmul : ∫ ξ : ℂ, (c₀ * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (star a ^ 2 * ξ)) * star (g ξ) ∂volume =
      c₀ * ∫ ξ : ℂ, ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (star a ^ 2 * ξ) * star (g ξ) ∂volume := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
  rw [hcmul, sl2c_fourier_fubini_dil]

lemma schwartz_bounded_c (g : 𝓢(ℂ, ℂ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖g z‖ ≤ M := by
  obtain ⟨C, hC⟩ := g.decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have h1 := hC z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  exact h1.trans (le_max_left _ _)

end
end SymmetryPhysics.Spacetime.Wigner
