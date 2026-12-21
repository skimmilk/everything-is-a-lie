/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge

/-!
# Heteroscedastic Measurement Uncertainty, Covariance Whitening, and Occam Volume Fractions

General measurement-uncertainty primitives on `Obs n = Fin n → ℝ`:
1. `Measurement n` (`mean`, `sigma`, `sigma_pos`), computable rational `RatMeasurement n`,
   theory-error variance combination `Measurement.withTheoryError` (`σ_tot² = σ_meas² + σ_th²`),
   and general correlated covariance `CovMeasurement n` (`Σ_tot = L Lᵀ`, `whitenLin = L⁻¹`).
2. Affine whitening `whiten`, its continuous linear part `whitenLin`, inverse `unwhiten`,
   and exact invariance of `paramDim`, `paramsOn`, and `predictionsOn` (both diagonal and
   general correlated covariance).
3. Anisotropic coordinate boxes (`anisoBox`), `k`-sigma confidence boxes (`confBox`),
   weighted `χ²` statistic (`chi2`, `CovMeasurement.chi2Cov`) and ellipsoids (`chi2Ellipsoid`),
   sharp box-ellipsoid inclusions, and exact Lebesgue volumes (`volume_anisoBox`, `volume_confBox`).
4. Constant-Jacobian volume transformation (`volume_preimage_whiten`), volume-ratio invariance
   (`volume_ratio_preimage_whiten`, `CovMeasurement.volume_ratio_preimage_whiten`), anisotropic
   and `χ²` thickenings (`anisoThickening`, `chi2Thickening`), heteroscedastic Occam volume-fraction
   theorems (`aniso_occam_box_fraction_le`, `chi2_occam_box_fraction_le`), and explicit
   `M = models.length` look-elsewhere trials-penalty bounds (`finite_menu_aniso_occam_box_fraction_le`,
   `menu_aniso_occam_box_fraction_le`, `menu_chi2_occam_box_fraction_le`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
variable {n : ℕ}

/-! ## 1. Measurement Datasets, Theory-Error Covariance, and General Covariance -/

/-- A real-valued heteroscedastic measurement dataset on `Obs n` with strictly positive
coordinate standard deviations `sigma i > 0`. -/
structure Measurement (n : ℕ) where
  mean : Fin n → ℝ
  sigma : Fin n → ℝ
  sigma_pos : ∀ i, 0 < sigma i

/-- A computable rational measurement dataset on `Fin n` with strictly positive uncertainties. -/
structure RatMeasurement (n : ℕ) where
  mean : Fin n → ℚ
  sigma : Fin n → ℚ
  sigma_pos : ∀ i, 0 < sigma i

/-- Embed a rational measurement dataset into `Measurement n`. -/
def RatMeasurement.toMeasurement (D : RatMeasurement n) : Measurement n where
  mean := fun i => (D.mean i : ℝ)
  sigma := fun i => (D.sigma i : ℝ)
  sigma_pos := fun i => by exact_mod_cast D.sigma_pos i

/-- Combine measurement uncertainties `σ_meas` in quadrature with an explicit theory-error vector
`σ_th ≥ 0`, yielding total diagonal variance `σ_tot_i² = σ_meas_i² + σ_th_i²`. -/
noncomputable def Measurement.withTheoryError (D : Measurement n)
    (sigmaTh : Fin n → ℝ) (_hth : ∀ i, 0 ≤ sigmaTh i) : Measurement n where
  mean := D.mean
  sigma := fun i => Real.sqrt (D.sigma i ^ 2 + sigmaTh i ^ 2)
  sigma_pos := fun i =>
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (D.sigma_pos i)) (sq_nonneg _))

theorem Measurement.sigma_withTheoryError_sq (D : Measurement n)
    (sigmaTh : Fin n → ℝ) (hth : ∀ i, 0 ≤ sigmaTh i) (i : Fin n) :
    (D.withTheoryError sigmaTh hth).sigma i ^ 2 = D.sigma i ^ 2 + sigmaTh i ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Measurement.sigma_le_withTheoryError (D : Measurement n)
    (sigmaTh : Fin n → ℝ) (hth : ∀ i, 0 ≤ sigmaTh i) (i : Fin n) :
    D.sigma i ≤ (D.withTheoryError sigmaTh hth).sigma i := by
  have hsq : D.sigma i ^ 2 ≤ (D.withTheoryError sigmaTh hth).sigma i ^ 2 := by
    rw [Measurement.sigma_withTheoryError_sq]
    linarith [sq_nonneg (sigmaTh i)]
  nlinarith [D.sigma_pos i, (D.withTheoryError sigmaTh hth).sigma_pos i]

/-- General correlated measurement dataset specified by central value `mean` and an invertible
whitening linear map `whitenLin = L⁻¹` (corresponding to total covariance `Σ_tot = L Lᵀ`,
e.g. `Σ_tot = Σ_meas + Σ_th`). -/
structure CovMeasurement (n : ℕ) where
  mean : Obs n
  whitenLin : Obs n ≃L[ℝ] Obs n

/-- Affine whitening `y ↦ L⁻¹ (y - μ)` for a general correlated covariance dataset. -/
def CovMeasurement.whiten (C : CovMeasurement n) (y : Obs n) : Obs n :=
  C.whitenLin (y - C.mean)

/-- Inverse affine whitening `z ↦ μ + L z` for a general correlated covariance dataset. -/
def CovMeasurement.unwhiten (C : CovMeasurement n) (z : Obs n) : Obs n :=
  C.mean + C.whitenLin.symm z

/-- Full covariance quadratic form `χ²(y) = ‖L⁻¹ (y - μ)‖₂²`. -/
def CovMeasurement.chi2Cov (C : CovMeasurement n) (y : Obs n) : ℝ :=
  ∑ i : Fin n, (C.whiten y i) ^ 2

/-- Correlated `χ²` ellipsoid `{y | ‖L⁻¹ (y - μ)‖₂² ≤ τ²}`. -/
def CovMeasurement.chi2Ellipsoid (C : CovMeasurement n) (τ : ℝ) : Set (Obs n) :=
  {y | C.chi2Cov y ≤ τ ^ 2}

theorem CovMeasurement.unwhiten_whiten (C : CovMeasurement n) (y : Obs n) :
    C.unwhiten (C.whiten y) = y := by
  simp [CovMeasurement.unwhiten, CovMeasurement.whiten]

theorem CovMeasurement.whiten_unwhiten (C : CovMeasurement n) (z : Obs n) :
    C.whiten (C.unwhiten z) = z := by
  simp [CovMeasurement.whiten, CovMeasurement.unwhiten]

theorem CovMeasurement.whiten_differentiable (C : CovMeasurement n) :
    Differentiable ℝ C.whiten :=
  C.whitenLin.differentiable.comp (differentiable_id.sub (differentiable_const C.mean))

theorem CovMeasurement.unwhiten_differentiable (C : CovMeasurement n) :
    Differentiable ℝ C.unwhiten :=
  (differentiable_const C.mean).add C.whitenLin.symm.differentiable

/-- Exact invariance of `paramDim` under general correlated covariance whitening. -/
theorem CovMeasurement.paramDim_whiten_eq (C : CovMeasurement n) (S : Set (Obs n)) :
    paramDim (C.whiten '' S) = paramDim S :=
  paramDim_image_eq_of_inverse S C.whiten_differentiable C.unwhiten_differentiable
    (fun y _ => C.unwhiten_whiten y)

/-- Lebesgue volume ratios are invariant under general invertible covariance whitening. -/
theorem CovMeasurement.volume_ratio_preimage_whiten (C : CovMeasurement n) (A B : Set (Obs n)) :
    volume (C.whiten ⁻¹' A) / volume (C.whiten ⁻¹' B) = volume A / volume B := by
  have hpre : ∀ E : Set (Obs n),
      C.whiten ⁻¹' E = (fun w => -C.mean + w) ⁻¹' (C.whitenLin.symm '' E) := fun E => by
    ext y
    constructor
    · intro hy
      refine ⟨C.whiten y, hy, ?_⟩
      change C.whitenLin.symm (C.whitenLin (y - C.mean)) = -C.mean + y
      rw [C.whitenLin.symm_apply_apply]; abel
    · rintro ⟨z, hz, hy⟩
      have hy' : y = C.unwhiten z := by
        change C.whitenLin.symm z = -C.mean + y at hy
        dsimp [CovMeasurement.unwhiten]
        rw [hy]; abel
      change C.whiten y ∈ E
      rw [hy', C.whiten_unwhiten]; exact hz
  have hvol : ∀ E : Set (Obs n),
      volume (C.whiten ⁻¹' E) =
        ENNReal.ofReal |LinearMap.det (C.whitenLin.symm.toLinearEquiv.toLinearMap)| * volume E :=
    fun E => by
      rw [hpre E, measure_preimage_add]
      exact Measure.addHaar_image_linearMap volume C.whitenLin.symm.toLinearEquiv.toLinearMap E
  rw [hvol A, hvol B]
  have hdet : LinearMap.det (C.whitenLin.symm.toLinearEquiv.toLinearMap) ≠ 0 :=
    LinearEquiv.isUnit_det' C.whitenLin.symm.toLinearEquiv |>.ne_zero
  exact ENNReal.mul_div_mul_left (volume A) (volume B)
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne' ENNReal.ofReal_ne_top

/-! ## 2. Diagonal Affine Whitening and Exact Parameter-Dimension Invariance -/

/-- Affine whitening map `y ↦ (y - μ) / σ` sending `(μ, σ)` to standard coordinates `(0, 1)`. -/
noncomputable def whiten (D : Measurement n) (y : Obs n) : Obs n :=
  fun i => (y i - D.mean i) / D.sigma i

/-- Inverse whitening map `z ↦ μ + σ · z`. -/
def unwhiten (D : Measurement n) (z : Obs n) : Obs n :=
  fun i => D.mean i + D.sigma i * z i

/-- Linear part of whitening as a continuous linear equivalence `y ↦ y / σ`. -/
noncomputable def whitenLin (D : Measurement n) : Obs n ≃L[ℝ] Obs n :=
  ({ toFun := fun y i => y i / D.sigma i
     invFun := fun z i => D.sigma i * z i
     left_inv := fun y => funext fun i => mul_div_cancel₀ (y i) (D.sigma_pos i).ne'
     right_inv := fun z => funext fun i => mul_div_cancel_left₀ (z i) (D.sigma_pos i).ne'
     map_add' := fun x y => funext fun i => by dsimp; ring
     map_smul' := fun c x => funext fun i => by dsimp; ring } :
    Obs n ≃ₗ[ℝ] Obs n).toContinuousLinearEquiv

/-- Embed a diagonal measurement dataset `Measurement n` into `CovMeasurement n`. -/
noncomputable def CovMeasurement.ofDiag (D : Measurement n) : CovMeasurement n where
  mean := D.mean
  whitenLin := Foundations.RGAndLikelihood.whitenLin D

@[simp]
theorem whitenLin_apply (D : Measurement n) (y : Obs n) (i : Fin n) :
    whitenLin D y i = y i / D.sigma i := rfl

@[simp]
theorem whitenLin_symm_apply (D : Measurement n) (z : Obs n) (i : Fin n) :
    (whitenLin D).symm z i = D.sigma i * z i := rfl

theorem CovMeasurement.ofDiag_whiten (D : Measurement n) (y : Obs n) :
    (CovMeasurement.ofDiag D).whiten y = Foundations.RGAndLikelihood.whiten D y := rfl

theorem CovMeasurement.ofDiag_unwhiten (D : Measurement n) (z : Obs n) :
    (CovMeasurement.ofDiag D).unwhiten z = Foundations.RGAndLikelihood.unwhiten D z := rfl

theorem whiten_eq_whitenLin_sub (D : Measurement n) (y : Obs n) :
    whiten D y = whitenLin D (y - D.mean) := rfl

theorem unwhiten_eq_add_whitenLin_symm (D : Measurement n) (z : Obs n) :
    unwhiten D z = D.mean + (whitenLin D).symm z := rfl

theorem unwhiten_whiten (D : Measurement n) (y : Obs n) :
    unwhiten D (whiten D y) = y := by
  funext i; dsimp [unwhiten, whiten]; rw [mul_div_cancel₀ _ (D.sigma_pos i).ne']; ring

theorem whiten_unwhiten (D : Measurement n) (z : Obs n) :
    whiten D (unwhiten D z) = z := by
  funext i; dsimp [whiten, unwhiten]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (D.sigma_pos i).ne']

theorem whiten_differentiable (D : Measurement n) : Differentiable ℝ (whiten D) := by
  have h : whiten D = (CovMeasurement.ofDiag D).whiten := funext fun y => rfl
  rw [h]; exact (CovMeasurement.ofDiag D).whiten_differentiable

theorem unwhiten_differentiable (D : Measurement n) : Differentiable ℝ (unwhiten D) := by
  have h : unwhiten D = (CovMeasurement.ofDiag D).unwhiten := funext fun z => rfl
  rw [h]; exact (CovMeasurement.ofDiag D).unwhiten_differentiable

/-- Exact invariance of output-side parameter dimension under affine whitening. -/
theorem paramDim_whiten_eq (D : Measurement n) (S : Set (Obs n)) :
    paramDim (whiten D '' S) = paramDim S := by
  have h : whiten D = (CovMeasurement.ofDiag D).whiten := funext fun y => rfl
  rw [h]; exact (CovMeasurement.ofDiag D).paramDim_whiten_eq S

/-- Exact invariance of `paramsOn` under affine whitening. -/
theorem paramsOn_whiten_eq {α : Type*} (D : Measurement n) (f : α → Obs n) (S : Set α) :
    paramsOn (whiten D ∘ f) S = paramsOn f S := by
  unfold paramsOn; rw [Set.image_comp, paramDim_whiten_eq]

/-- Exact invariance of `predictionsOn` under affine whitening. -/
theorem predictionsOn_whiten_eq {α : Type*} (D : Measurement n) (f : α → Obs n) (S : Set α) :
    predictionsOn (whiten D ∘ f) S = predictionsOn f S := by
  unfold predictionsOn; rw [paramsOn_whiten_eq]

/-! ## 3. Anisotropic Boxes, `k`-Sigma Confidence Boxes, and `χ²` Ellipsoids -/

/-- Anisotropic coordinate box centered at `c` with coordinate half-widths `r`. -/
def anisoBox (c r : Obs n) : Set (Obs n) :=
  {y | ∀ i, |y i - c i| ≤ r i}

/-- Coordinate `k`-sigma confidence box around `D.mean`. -/
def confBox (D : Measurement n) (k : ℝ) : Set (Obs n) :=
  anisoBox D.mean (fun i => k * D.sigma i)

/-- Weighted `χ²` statistic `∑ᵢ ((yᵢ - μᵢ) / σᵢ)²`. -/
noncomputable def chi2 (D : Measurement n) (y : Obs n) : ℝ :=
  ∑ i : Fin n, ((y i - D.mean i) / D.sigma i) ^ 2

/-- Weighted `χ²` ellipsoid `{y | χ²(y) ≤ τ²}`. -/
def chi2Ellipsoid (D : Measurement n) (τ : ℝ) : Set (Obs n) :=
  {y | chi2 D y ≤ τ ^ 2}

theorem CovMeasurement.ofDiag_chi2Cov (D : Measurement n) (y : Obs n) :
    (CovMeasurement.ofDiag D).chi2Cov y = chi2 D y := rfl

theorem CovMeasurement.ofDiag_chi2Ellipsoid (D : Measurement n) (τ : ℝ) :
    (CovMeasurement.ofDiag D).chi2Ellipsoid τ = Foundations.RGAndLikelihood.chi2Ellipsoid D τ := rfl

theorem chi2_nonneg (D : Measurement n) (y : Obs n) : 0 ≤ chi2 D y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chi2_mean (D : Measurement n) : chi2 D D.mean = 0 := by
  simp [chi2]

theorem mean_mem_chi2Ellipsoid (D : Measurement n) (τ : ℝ) :
    D.mean ∈ chi2Ellipsoid D τ := by
  show chi2 D D.mean ≤ τ ^ 2
  rw [chi2_mean]; exact sq_nonneg τ

theorem mean_mem_confBox (D : Measurement n) {k : ℝ} (hk : 0 ≤ k) :
    D.mean ∈ confBox D k := fun i => by
  simp only [sub_self, abs_zero]; exact mul_nonneg hk (D.sigma_pos i).le

/-- Exact algebraic formula for `χ²` with quadrature theory error `σ_tot² = σ_meas² + σ_th²`
(free of square roots). -/
theorem chi2_withTheoryError (D : Measurement n) (sigmaTh : Fin n → ℝ)
    (hth : ∀ i, 0 ≤ sigmaTh i) (y : Obs n) :
    chi2 (D.withTheoryError sigmaTh hth) y =
      ∑ i : Fin n, (y i - D.mean i) ^ 2 / (D.sigma i ^ 2 + sigmaTh i ^ 2) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, Measurement.sigma_withTheoryError_sq]
  rfl

/-- Adding theory error never increases `χ²`. -/
theorem chi2_withTheoryError_le (D : Measurement n) (sigmaTh : Fin n → ℝ)
    (hth : ∀ i, 0 ≤ sigmaTh i) (y : Obs n) :
    chi2 (D.withTheoryError sigmaTh hth) y ≤ chi2 D y := by
  rw [chi2_withTheoryError]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (D.sigma_pos i))
    (by linarith [sq_nonneg (sigmaTh i)])

theorem mem_confBox_iff (D : Measurement n) (k : ℝ) (y : Obs n) :
    y ∈ confBox D k ↔ ∀ i, |y i - D.mean i| ≤ k * D.sigma i := Iff.rfl

theorem whiten_preimage_closedBall_zero (D : Measurement n) {k : ℝ} (hk : 0 ≤ k) :
    whiten D ⁻¹' Metric.closedBall 0 k = confBox D k := by
  ext y
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_pi_le_iff hk, Pi.zero_apply,
    Real.dist_eq, sub_zero, whiten, abs_div, abs_of_pos (D.sigma_pos _),
    div_le_iff₀ (D.sigma_pos _), mem_confBox_iff]

/-- Every point inside the `k`-sigma `χ²` ellipsoid lies inside the `k`-sigma confidence box. -/
theorem chi2Ellipsoid_subset_confBox (D : Measurement n) {k : ℝ} (hk : 0 ≤ k) :
    chi2Ellipsoid D k ⊆ confBox D k := by
  intro y hy i
  have hsingle : ((y i - D.mean i) / D.sigma i) ^ 2 ≤ chi2 D y :=
    Finset.single_le_sum (fun j _ => sq_nonneg ((y j - D.mean j) / D.sigma j)) (Finset.mem_univ i)
  have hsq : ((y i - D.mean i) / D.sigma i) ^ 2 ≤ k ^ 2 := hsingle.trans hy
  have habs : |(y i - D.mean i) / D.sigma i| ≤ k := by
    nlinarith [sq_abs ((y i - D.mean i) / D.sigma i), abs_nonneg ((y i - D.mean i) / D.sigma i)]
  rw [abs_div, abs_of_pos (D.sigma_pos i), div_le_iff₀ (D.sigma_pos i)] at habs
  exact habs

/-- Every point inside the `k`-sigma confidence box lies inside the `(k √n)`-radius `χ²` ellipsoid. -/
theorem confBox_subset_chi2Ellipsoid (D : Measurement n) {k : ℝ} (hk : 0 ≤ k) :
    confBox D k ⊆ chi2Ellipsoid D (k * Real.sqrt n) := by
  intro y hy
  show chi2 D y ≤ (k * Real.sqrt n) ^ 2
  have hterm : ∀ i : Fin n, ((y i - D.mean i) / D.sigma i) ^ 2 ≤ k ^ 2 := fun i => by
    have hi : |(y i - D.mean i) / D.sigma i| ≤ k := by
      rw [abs_div, abs_of_pos (D.sigma_pos i), div_le_iff₀ (D.sigma_pos i)]; exact hy i
    rw [← sq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg hk] using hi)
  calc chi2 D y = ∑ i : Fin n, ((y i - D.mean i) / D.sigma i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, k ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * k ^ 2 := by simp
    _ = (k * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]

theorem anisoBox_eq_pi_Icc (c r : Obs n) :
    anisoBox c r = Set.univ.pi (fun i => Set.Icc (c i - r i) (c i + r i)) := by
  ext y
  simp only [anisoBox, Set.mem_ofPred_eq, abs_sub_le_iff, Set.mem_pi, Set.mem_univ,
    forall_const, Set.mem_Icc]
  exact forall_congr' fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Exact Lebesgue volume of an anisotropic coordinate box `anisoBox c r`. -/
theorem volume_anisoBox (c r : Obs n) (hr : ∀ i, 0 ≤ r i) :
    volume (anisoBox c r) = ENNReal.ofReal (∏ i : Fin n, (2 * r i)) := by
  rw [anisoBox_eq_pi_Icc]
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin n, c i + r i - (c i - r i) = 2 * r i by intro i; ring]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hr i])]

/-- Exact Lebesgue volume of the `k`-sigma confidence box `confBox D k`. -/
theorem volume_confBox (D : Measurement n) {k : ℝ} (hk : 0 ≤ k) :
    volume (confBox D k) = ENNReal.ofReal ((2 * k) ^ n * ∏ i : Fin n, D.sigma i) := by
  rw [confBox, volume_anisoBox D.mean (fun i => k * D.sigma i)
    (fun i => mul_nonneg hk (D.sigma_pos i).le)]
  congr 1
  simp only [show ∀ i : Fin n, 2 * (k * D.sigma i) = (2 * k) * D.sigma i by intro i; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow]

/-! ## 4. Heteroscedastic Anisotropic & `χ²` Occam Volume-Fraction and Look-Elsewhere Theorems -/

/-- Determinant of the inverse whitening linear map `z ↦ σ · z` is `∏ i, σ i`. -/
theorem det_whitenLin_symm (D : Measurement n) :
    LinearMap.det ((whitenLin D).symm.toLinearEquiv.toLinearMap) = ∏ i : Fin n, D.sigma i := by
  have hmat : ((whitenLin D).symm.toLinearEquiv.toLinearMap) =
      Matrix.toLin' (Matrix.diagonal D.sigma) := by
    ext z i; simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [hmat, LinearMap.det_toLin', Matrix.det_diagonal]

/-- Preimage volume under `whiten D` scales by the constant Jacobian `∏ i, D.sigma i`. -/
theorem volume_preimage_whiten (D : Measurement n) (E : Set (Obs n)) :
    volume (whiten D ⁻¹' E) = ENNReal.ofReal (∏ i : Fin n, D.sigma i) * volume E := by
  have hpre : whiten D ⁻¹' E = (fun w => -D.mean + w) ⁻¹' ((whitenLin D).symm '' E) := by
    ext y; constructor
    · intro hy; refine ⟨whiten D y, hy, ?_⟩
      funext i; dsimp [whiten]; rw [mul_div_cancel₀ _ (D.sigma_pos i).ne']; ring
    · rintro ⟨z, hz, hy⟩
      have hy' : y = unwhiten D z := funext fun i => by
        have hi := congrFun hy i; dsimp [unwhiten] at hi ⊢; linarith
      change whiten D y ∈ E; rw [hy', whiten_unwhiten]; exact hz
  rw [hpre, measure_preimage_add]
  change volume (((whitenLin D).symm.toLinearEquiv.toLinearMap) '' E) = _
  rw [Measure.addHaar_image_linearMap, det_whitenLin_symm,
    abs_of_pos (Finset.prod_pos fun i _ => D.sigma_pos i)]

/-- Volume ratios are strictly invariant under diagonal affine whitening. -/
theorem volume_ratio_preimage_whiten (D : Measurement n) (A B : Set (Obs n)) :
    volume (whiten D ⁻¹' A) / volume (whiten D ⁻¹' B) = volume A / volume B := by
  have h : whiten D = (CovMeasurement.ofDiag D).whiten := funext fun y => rfl
  rw [h]; exact (CovMeasurement.ofDiag D).volume_ratio_preimage_whiten A B

/-- Anisotropic `k`-sigma thickening of `S ⊆ Obs n` with respect to measurement `D`. -/
def anisoThickening (D : Measurement n) (k : ℝ) (S : Set (Obs n)) : Set (Obs n) :=
  whiten D ⁻¹' Metric.thickening k (whiten D '' S)

/-- Open `χ²` tube of radius `τ` around `S ⊆ Obs n`: points within `χ² < τ²` of some `z ∈ S`. -/
def chi2Thickening (D : Measurement n) (τ : ℝ) (S : Set (Obs n)) : Set (Obs n) :=
  {y | ∃ z ∈ S, ∑ i : Fin n, ((y i - z i) / D.sigma i) ^ 2 < τ ^ 2}

theorem mem_anisoThickening_iff_dist (D : Measurement n) (k : ℝ) (S : Set (Obs n)) (y : Obs n) :
    y ∈ anisoThickening D k S ↔ ∃ z ∈ S, dist (whiten D y) (whiten D z) < k := by
  simp only [anisoThickening, Set.mem_preimage, Metric.mem_thickening_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨whiten D z, ⟨z, hz, rfl⟩, h⟩⟩

/-- For `k > 0`, `y ∈ anisoThickening D k S` iff some `z ∈ S` lies strictly within `k σᵢ`
of `y` in every coordinate. -/
theorem mem_anisoThickening_iff (D : Measurement n) {k : ℝ} (hk : 0 < k)
    (S : Set (Obs n)) (y : Obs n) :
    y ∈ anisoThickening D k S ↔ ∃ z ∈ S, ∀ i, |y i - z i| < k * D.sigma i := by
  rw [mem_anisoThickening_iff_dist]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [dist_pi_lt_iff hk]
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq, show whiten D y i - whiten D z i = (y i - z i) / D.sigma i by
    dsimp [whiten]; ring, abs_div, abs_of_pos (D.sigma_pos i), div_lt_iff₀ (D.sigma_pos i)]

/-- Every point inside the open `χ²` tube `chi2Thickening D τ S` lies inside `anisoThickening D τ S`. -/
theorem chi2Thickening_subset_anisoThickening (D : Measurement n) {τ : ℝ} (hτ : 0 < τ)
    (S : Set (Obs n)) : chi2Thickening D τ S ⊆ anisoThickening D τ S := by
  intro y ⟨z, hz, hchi⟩
  rw [mem_anisoThickening_iff D hτ]
  refine ⟨z, hz, fun i => ?_⟩
  have hsingle : ((y i - z i) / D.sigma i) ^ 2 ≤ ∑ j : Fin n, ((y j - z j) / D.sigma j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ((y j - z j) / D.sigma j)) (Finset.mem_univ i)
  have hsq : ((y i - z i) / D.sigma i) ^ 2 < τ ^ 2 := lt_of_le_of_lt hsingle hchi
  have habs : |(y i - z i) / D.sigma i| < τ := by
    nlinarith [sq_abs ((y i - z i) / D.sigma i), abs_nonneg ((y i - z i) / D.sigma i)]
  rw [abs_div, abs_of_pos (D.sigma_pos i), div_lt_iff₀ (D.sigma_pos i)] at habs
  exact habs

/-- **Heteroscedastic Anisotropic Occam Volume-Fraction Theorem:** inside `confBox D λ`, the
`k`-sigma anisotropic thickening of a `K`-Lipschitz (in whitened coordinates) `r`-parameter
family fills at most `2^n ((K + 2) R / λ)^r (k / λ)^{n - r}`. -/
theorem aniso_occam_box_fraction_le (D : Measurement n) {r : ℕ} (hrn : r ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R)
    {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K (whiten D ∘ g) (Metric.closedBall x₀ R))
    {k : ℝ} (hk : 0 < k) (hkR : k ≤ R) :
    volume (confBox D lam ∩ anisoThickening D k (g '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal (2 ^ n * (((K : ℝ) + 2) * R / lam) ^ r * (k / lam) ^ (n - r)) := by
  have hbox : confBox D lam = whiten D ⁻¹' Metric.closedBall 0 lam :=
    (whiten_preimage_closedBall_zero D hlam.le).symm
  have hth : anisoThickening D k (g '' Metric.closedBall x₀ R) =
      whiten D ⁻¹' Metric.thickening k ((whiten D ∘ g) '' Metric.closedBall x₀ R) := by
    simp only [anisoThickening, Set.image_comp]
  rw [hbox, hth, ← Set.preimage_inter, volume_ratio_preimage_whiten]
  exact occam_box_fraction_le_pow_codim hrn 0 hlam x₀ hR hg hk hkR

/-- **Heteroscedastic `χ²` Occam Volume-Fraction Theorem:** the open `χ² < τ²` tube around a
`K`-Lipschitz `r`-parameter family satisfies the exact `O((τ / λ)^{n - r})` bound. -/
theorem chi2_occam_box_fraction_le (D : Measurement n) {r : ℕ} (hrn : r ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R)
    {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K (whiten D ∘ g) (Metric.closedBall x₀ R))
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ ≤ R) :
    volume (confBox D lam ∩ chi2Thickening D τ (g '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal (2 ^ n * (((K : ℝ) + 2) * R / lam) ^ r * (τ / lam) ^ (n - r)) :=
  (ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_right _
    (chi2Thickening_subset_anisoThickening D hτ _))) _).trans
    (aniso_occam_box_fraction_le D hrn hlam x₀ hR hg hτ hτR)

/-- **Finite-Menu Heteroscedastic Occam Volume-Fraction Theorem (`Fin N`):** a menu of `N`
`K`-Lipschitz models scales the filled prior-box fraction by at most `N`. -/
theorem finite_menu_aniso_occam_box_fraction_le (D : Measurement n) {r N : ℕ} (hrn : r ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal}
    (g : Fin N → (Fin r → ℝ) → Obs n)
    (hg : ∀ j, LipschitzOnWith K (whiten D ∘ g j) (Metric.closedBall x₀ R))
    {k : ℝ} (hk : 0 < k) (hkR : k ≤ R) :
    volume (confBox D lam ∩
        ⋃ j : Fin N, anisoThickening D k (g j '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal ((N : ℝ) * 2 ^ n * (((K : ℝ) + 2) * R / lam) ^ r * (k / lam) ^ (n - r)) := by
  have hbox : confBox D lam = whiten D ⁻¹' Metric.closedBall 0 lam :=
    (whiten_preimage_closedBall_zero D hlam.le).symm
  have hth : (⋃ j : Fin N, anisoThickening D k (g j '' Metric.closedBall x₀ R)) =
      whiten D ⁻¹' (⋃ j : Fin N, Metric.thickening k ((whiten D ∘ g j) '' Metric.closedBall x₀ R)) := by
    simp only [anisoThickening, Set.preimage_iUnion, Set.image_comp]
  rw [hbox, hth, ← Set.preimage_inter, volume_ratio_preimage_whiten]
  exact finite_menu_occam_box_fraction_le hrn 0 hlam x₀ hR (fun j => whiten D ∘ g j) hg hk hkR

/-- **Look-Elsewhere / Trials-Penalty Bound (`List` menu of size `M = models.length`):**
searching over a list of `M` `K`-Lipschitz `r`-parameter models multiplies the `anisoThickening`
prior-box fraction by at most `M = models.length`. -/
theorem menu_aniso_occam_box_fraction_le (D : Measurement n) {r : ℕ} (hrn : r ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal}
    (models : List ((Fin r → ℝ) → Obs n))
    (hmodels : ∀ g ∈ models, LipschitzOnWith K (whiten D ∘ g) (Metric.closedBall x₀ R))
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ ≤ R) :
    volume (confBox D lam ∩
        ⋃ g ∈ models, anisoThickening D τ (g '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal
        ((models.length : ℝ) * 2 ^ n * (((K : ℝ) + 2) * R / lam) ^ r * (τ / lam) ^ (n - r)) := by
  have hsub : (⋃ g ∈ models, anisoThickening D τ (g '' Metric.closedBall x₀ R)) ⊆
      ⋃ j : Fin models.length, anisoThickening D τ (models.get j '' Metric.closedBall x₀ R) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨g, hg, hy'⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    exact Set.mem_iUnion.mpr ⟨j, hy'⟩
  exact (ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_right _ hsub)) _).trans
    (finite_menu_aniso_occam_box_fraction_le D hrn hlam x₀ hR (fun j => models.get j)
      (fun j => hmodels (models.get j) (List.get_mem models j)) hτ hτR)

/-- **Look-Elsewhere / Trials-Penalty Bound for `χ²` Tubes (`M = models.length`):**
union-bound trials penalty over an `M`-model menu under the `χ² < τ²` acceptance criterion. -/
theorem menu_chi2_occam_box_fraction_le (D : Measurement n) {r : ℕ} (hrn : r ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal}
    (models : List ((Fin r → ℝ) → Obs n))
    (hmodels : ∀ g ∈ models, LipschitzOnWith K (whiten D ∘ g) (Metric.closedBall x₀ R))
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ ≤ R) :
    volume (confBox D lam ∩
        ⋃ g ∈ models, chi2Thickening D τ (g '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal
        ((models.length : ℝ) * 2 ^ n * (((K : ℝ) + 2) * R / lam) ^ r * (τ / lam) ^ (n - r)) := by
  have hsub : (⋃ g ∈ models, chi2Thickening D τ (g '' Metric.closedBall x₀ R)) ⊆
      ⋃ g ∈ models, anisoThickening D τ (g '' Metric.closedBall x₀ R) :=
    Set.iUnion₂_mono fun _ _ => chi2Thickening_subset_anisoThickening D hτ _
  exact (ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_right _ hsub)) _).trans
    (menu_aniso_occam_box_fraction_le D hrn hlam x₀ hR models hmodels hτ hτR)

/-! ## 5. Whitened 1-Loop Gauge Unification and Sharpness Sanity Check -/

/-- Exact sup-norm Lipschitz constant of `whiten D ∘ gut b` in whitened coupling coordinates. -/
noncomputable def gutWhitenLipschitzConst (D : Measurement 3) (b : Fin 3 → ℝ) : NNReal :=
  ⟨max ((1 + |b 0|) / D.sigma 0) (max ((1 + |b 1|) / D.sigma 1) ((1 + |b 2|) / D.sigma 2)),
    le_max_of_le_left (div_nonneg (by positivity) (D.sigma_pos 0).le)⟩

theorem gut_whiten_lipschitzWith (D : Measurement 3) (b : Fin 3 → ℝ) :
    LipschitzWith (gutWhitenLipschitzConst D b) (whiten D ∘ gut b) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_pi_le_iff (by positivity)]; intro i
  have hbi : (1 + |b i|) / D.sigma i ≤ (gutWhitenLipschitzConst D b : ℝ) := by
    change (1 + |b i|) / D.sigma i ≤
      max ((1 + |b 0|) / D.sigma 0) (max ((1 + |b 1|) / D.sigma 1) ((1 + |b 2|) / D.sigma 2))
    fin_cases i <;> simp
  have h0 : |x 0 - y 0| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 0
  have h1 : |x 1 - y 1| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 1
  have hnum : |(x 0 - y 0) + b i * (x 1 - y 1)| ≤ (1 + |b i|) * dist x y := by
    calc |(x 0 - y 0) + b i * (x 1 - y 1)|
        ≤ |x 0 - y 0| + |b i| * |x 1 - y 1| := by
            simpa [abs_mul] using abs_add_le (x 0 - y 0) (b i * (x 1 - y 1))
      _ ≤ dist x y + |b i| * dist x y := by gcongr
      _ = (1 + |b i|) * dist x y := by ring
  calc dist ((whiten D ∘ gut b) x i) ((whiten D ∘ gut b) y i)
      = |((x 0 - y 0) + b i * (x 1 - y 1)) / D.sigma i| := by
          rw [Real.dist_eq]; congr 1; dsimp [whiten, gut]; ring
    _ = |(x 0 - y 0) + b i * (x 1 - y 1)| / D.sigma i := by
          rw [abs_div, abs_of_pos (D.sigma_pos i)]
    _ ≤ ((1 + |b i|) * dist x y) / D.sigma i :=
          div_le_div_of_nonneg_right hnum (D.sigma_pos i).le
    _ = ((1 + |b i|) / D.sigma i) * dist x y := by ring
    _ ≤ (gutWhitenLipschitzConst D b : ℝ) * dist x y := by gcongr

/-- **Heteroscedastic codimension-1 Occam bound for 1-loop gauge unification (`gut b`):**
under any heteroscedastic measurement `D : Measurement 3`, `n = 3, r = 2` yields linear
`O(k / λ)` filled fraction inside `confBox D λ`. -/
theorem gut_aniso_occam_box_fraction_linear (D : Measurement 3) (b : Fin 3 → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R)
    {k : ℝ} (hk : 0 < k) (hkR : k ≤ R) :
    volume (confBox D lam ∩ anisoThickening D k (gut b '' Metric.closedBall x₀ R)) /
        volume (confBox D lam) ≤
      ENNReal.ofReal (8 * (((gutWhitenLipschitzConst D b : ℝ) + 2) * R / lam) ^ 2 * (k / lam)) := by
  have h := aniso_occam_box_fraction_le D (r := 2) (by decide) hlam x₀ hR
    (gut_whiten_lipschitzWith D b).lipschitzOnWith hk hkR
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using h

/-- Sharpness sanity check: for unit measurement in `n = 2`, the corner `(1, 1)` lies in
`confBox D 1` and on the boundary of `chi2Ellipsoid D (1 * √2)`, but outside `chi2Ellipsoid D 1`. -/
theorem confBox_not_subset_chi2Ellipsoid_unit2 :
    let D : Measurement 2 := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
    let y : Obs 2 := fun _ => 1
    y ∈ confBox D 1 ∧ y ∉ chi2Ellipsoid D 1 ∧ y ∈ chi2Ellipsoid D (1 * Real.sqrt 2) := by
  intro D y
  refine ⟨fun i => by simp [D, y], ?_, ?_⟩
  · show ¬ (chi2 D y ≤ 1 ^ 2)
    have hchi : chi2 D y = 2 := by simp [chi2, D, y]
    rw [hchi]; norm_num
  · exact confBox_subset_chi2Ellipsoid D zero_le_one (fun i => by simp [D, y])

end EverythingIsALie.Foundations.RGAndLikelihood