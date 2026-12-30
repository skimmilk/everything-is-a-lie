/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CPrincipalKernel
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementaryAction

/-!
# Fourier-Multiplier Intertwiner & Position-Space Weyl Identity for `SL(2, ℂ)` Principal Series

Defines the unitary Fourier-multiplier equivalence
`sl2cPrincipalSeriesEquivSymm (ν : ℝ) (m : ℤ) : SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2`,
proves exact intertwining on the Borel generators `upperUnipSL2` and `diagSL2C`, constructs the
Schwartz Weyl-action and radial-regularization operators `weylActSchwartz` and `rpowMulSchwartz`,
and establishes the finite-`ε` position-space identity `principalRegKernel_weyl_identity`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform Classical
noncomputable section

/-- Unimodular Fourier multiplier `φ_{ν, m}(ξ) = e^{i ν log ‖ξ‖} (ξ / ‖ξ‖)^{-m}` (`ξ ≠ 0`). -/
def sl2cPrincipalPhase (ν : ℝ) (m : ℤ) (ξ : ℂ) : ℂ :=
  if ξ = 0 then 1 else
    Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ (-m)

lemma measurable_sl2cPrincipalPhase (ν : ℝ) (m : ℤ) : Measurable (sl2cPrincipalPhase ν m) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have h1 : Measurable fun ξ : ℂ => Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (Real.measurable_log.comp continuous_norm.measurable))))
  have h2 : Measurable fun ξ : ℂ => (ξ / (‖ξ‖ : ℂ)) ^ (-m) :=
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)).pow_const (-m)
  exact h1.mul h2

lemma norm_sl2cPrincipalPhase (ν : ℝ) (m : ℤ) (ξ : ℂ) : ‖sl2cPrincipalPhase ν m ξ‖ = 1 := by
  by_cases hξ : ξ = 0
  · simp [sl2cPrincipalPhase, hξ]
  · simp only [sl2cPrincipalPhase, hξ, ↓reduceIte, norm_mul, norm_zpow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg ξ), div_self (norm_ne_zero_iff.mpr hξ), _root_.one_zpow, mul_one]
    rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]

lemma sl2cPrincipalPhase_mul_neg (ν : ℝ) (m : ℤ) (ξ : ℂ) :
    sl2cPrincipalPhase (-ν) (-m) ξ * sl2cPrincipalPhase ν m ξ = 1 := by
  by_cases hξ : ξ = 0
  · simp [sl2cPrincipalPhase, hξ]
  · have hq : ξ / (‖ξ‖ : ℂ) ≠ 0 := div_ne_zero hξ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ))
    simp only [sl2cPrincipalPhase, hξ, ↓reduceIte, neg_neg]
    calc Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
          (Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ (-m))
        = (Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ))) *
          ((ξ / (‖ξ‖ : ℂ)) ^ m * (ξ / (‖ξ‖ : ℂ)) ^ (-m)) := by ring
      _ = 1 * 1 := by
          rw [← Complex.exp_add, ← zpow_add₀ hq, add_neg_cancel, zpow_zero,
            show I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ) + I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ) = 0 by push_cast; ring,
            Complex.exp_zero]
      _ = 1 := one_mul 1

lemma sl2cPrincipalPhase_star (ν : ℝ) (m : ℤ) (ξ : ℂ) :
    star (sl2cPrincipalPhase ν m ξ) = sl2cPrincipalPhase (-ν) (-m) ξ := by
  by_cases hξ : ξ = 0
  · simp [sl2cPrincipalPhase, hξ]
  · have hbar : star (ξ / (‖ξ‖ : ℂ)) = (ξ / (‖ξ‖ : ℂ))⁻¹ := by
      have h1 : (ξ / (‖ξ‖ : ℂ)) * star (ξ / (‖ξ‖ : ℂ)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg ξ), div_self (norm_ne_zero_iff.mpr hξ), Complex.ofReal_one, one_pow]
      exact eq_inv_of_mul_eq_one_right h1
    simp only [sl2cPrincipalPhase, hξ, ↓reduceIte, star_mul', neg_neg, Complex.star_def]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, map_zpow₀, ← Complex.star_def, hbar,
      _root_.inv_zpow, _root_.zpow_neg, inv_inv,
      show (-I) * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ) = I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ) by push_cast; ring]

/-- Unitary Fourier-multiplier linear isometry equivalence `L²(ℂ) ≃ₗᵢ[ℂ] L²(ℂ)`. -/
def sl2cPrincipalMultEquiv (ν : ℝ) (m : ℤ) : SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2 :=
  let M₁ := mulUnitaryLp (sl2cPrincipalPhase ν m) (measurable_sl2cPrincipalPhase ν m) (ae_of_all _ (norm_sl2cPrincipalPhase ν m))
  let M₂ := mulUnitaryLp (sl2cPrincipalPhase (-ν) (-m)) (measurable_sl2cPrincipalPhase (-ν) (-m)) (ae_of_all _ (norm_sl2cPrincipalPhase (-ν) (-m)))
  LinearIsometryEquiv.ofLinearIsometry M₁ M₂.toLinearMap
    (LinearMap.ext fun ψ => Lp.ext <| by
      filter_upwards [mulUnitaryLp_coeFn (sl2cPrincipalPhase ν m) (measurable_sl2cPrincipalPhase ν m)
          (ae_of_all _ (norm_sl2cPrincipalPhase ν m)) (M₂ ψ),
        mulUnitaryLp_coeFn (sl2cPrincipalPhase (-ν) (-m)) (measurable_sl2cPrincipalPhase (-ν) (-m))
          (ae_of_all _ (norm_sl2cPrincipalPhase (-ν) (-m))) ψ] with ξ h1 h2
      change (M₁ (M₂ ψ) : ℂ → ℂ) ξ = ψ ξ
      rw [h1, h2, ← mul_assoc, mul_comm (sl2cPrincipalPhase ν m ξ), sl2cPrincipalPhase_mul_neg, one_mul])
    (LinearMap.ext fun ψ => Lp.ext <| by
      filter_upwards [mulUnitaryLp_coeFn (sl2cPrincipalPhase (-ν) (-m)) (measurable_sl2cPrincipalPhase (-ν) (-m))
          (ae_of_all _ (norm_sl2cPrincipalPhase (-ν) (-m))) (M₁ ψ),
        mulUnitaryLp_coeFn (sl2cPrincipalPhase ν m) (measurable_sl2cPrincipalPhase ν m)
          (ae_of_all _ (norm_sl2cPrincipalPhase ν m)) ψ] with ξ h1 h2
      change (M₂ (M₁ ψ) : ℂ → ℂ) ξ = ψ ξ
      rw [h1, h2, ← mul_assoc, sl2cPrincipalPhase_mul_neg, one_mul])

lemma sl2cPrincipalMultEquiv_coeFn (ν : ℝ) (m : ℤ) (ψ : SL2CPrincipalSeriesL2) :
    (sl2cPrincipalMultEquiv ν m ψ : ℂ → ℂ) =ᵐ[volume] fun ξ => sl2cPrincipalPhase ν m ξ * ψ ξ :=
  mulUnitaryLp_coeFn (sl2cPrincipalPhase ν m) (measurable_sl2cPrincipalPhase ν m)
    (ae_of_all _ (norm_sl2cPrincipalPhase ν m)) ψ

/-- **Canonical Unitary Equivalence `(ν, m) ≃ (-ν, -m)` for `SL(2, ℂ)` Principal Series:**
`W_{ν, m} = 𝓕⁻¹ ∘ M_{φ_{ν, m}} ∘ 𝓕`. -/
def sl2cPrincipalSeriesEquivSymm (ν : ℝ) (m : ℤ) : SL2CPrincipalSeriesL2 ≃ₗᵢ[ℂ] SL2CPrincipalSeriesL2 :=
  sl2cFourier.trans ((sl2cPrincipalMultEquiv ν m).trans sl2cFourier.symm)

lemma sl2cPrincipalSeriesEquivSymm_fourier (ν : ℝ) (m : ℤ) (ψ : SL2CPrincipalSeriesL2) :
    sl2cFourier (sl2cPrincipalSeriesEquivSymm ν m ψ) = sl2cPrincipalMultEquiv ν m (sl2cFourier ψ) := by
  simp [sl2cPrincipalSeriesEquivSymm]

lemma sl2cPrincipalEquiv_upperUnip (ν : ℝ) (m : ℤ) (b : ℂ) (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m (upperUnipSL2 b) ψ) =
      sl2cPrincipalSeriesRep (-ν) (-m) (upperUnipSL2 b) (sl2cPrincipalSeriesEquivSymm ν m ψ) := by
  apply sl2cFourier.injective
  rw [sl2cPrincipalSeriesEquivSymm_fourier, fourier_upperUnip_eq, fourier_upperUnip_eq,
    sl2cPrincipalSeriesEquivSymm_fourier]
  apply Lp.ext
  filter_upwards [sl2cPrincipalMultEquiv_coeFn ν m _,
    mulUnitaryLp_coeFn (fourierPhase2D b) _ _ (sl2cFourier ψ),
    mulUnitaryLp_coeFn (fourierPhase2D b) _ _ _,
    sl2cPrincipalMultEquiv_coeFn ν m (sl2cFourier ψ)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

lemma sl2cPrincipalEquiv_diag (ν : ℝ) (m : ℤ) {a : ℂ} (ha : a ≠ 0) (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m (diagSL2C a ha) ψ) =
      sl2cPrincipalSeriesRep (-ν) (-m) (diagSL2C a ha) (sl2cPrincipalSeriesEquivSymm ν m ψ) := by
  apply sl2cFourier.injective
  rw [sl2cPrincipalSeriesEquivSymm_fourier]
  have hstar_ne : star a ^ 2 ≠ 0 := pow_ne_zero 2 (star_ne_zero.mpr ha)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  apply Lp.ext
  filter_upwards [sl2cPrincipalMultEquiv_coeFn ν m (sl2cFourier (sl2cPrincipalSeriesRep ν m (diagSL2C a ha) ψ)),
    fourier_diagSL2_coeFn ν m ha ψ, fourier_diagSL2_coeFn (-ν) (-m) ha (sl2cPrincipalSeriesEquivSymm ν m ψ),
    (qmp_complex_mul_left hstar_ne).ae_eq_comp (sl2cPrincipalMultEquiv_coeFn ν m (sl2cFourier ψ)),
    ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp)] with ξ h1 h2 h3 h4 hξ
  simp only [Function.comp_apply, sl2cPrincipalSeriesEquivSymm_fourier] at h3 h4
  rw [h1, h2, h3, h4]
  have hξ_ne : ξ ≠ 0 := hξ
  have haξ_ne : star a ^ 2 * ξ ≠ 0 := mul_ne_zero hstar_ne hξ_ne
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hphase_eq : sl2cPrincipalPhase ν m ξ *
        (Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m) =
      (Complex.exp (I * ((-ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ (-m)) *
        sl2cPrincipalPhase ν m (star a ^ 2 * ξ) := by
    simp only [sl2cPrincipalPhase, hξ_ne, haξ_ne, ↓reduceIte]
    have hlog : Real.log ‖star a ^ 2 * ξ‖ = 2 * Real.log ‖a‖ + Real.log ‖ξ‖ := by
      rw [norm_mul, norm_pow, norm_star, Real.log_mul (pow_pos hna 2).ne' hnξ.ne', Real.log_pow]; ring
    have hexp : Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) =
        Complex.exp (I * ((-ν * Real.log ‖a‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖star a ^ 2 * ξ‖ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hlog]; congr 1; push_cast; ring
    have hbar : star a / (‖a‖ : ℂ) = (a / (‖a‖ : ℂ))⁻¹ := by
      have h1 : (a / (‖a‖ : ℂ)) * (star a / (‖a‖ : ℂ)) = 1 := by
        rw [div_mul_div_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← sq,
          div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hna).ne')]
      exact eq_inv_of_mul_eq_one_right h1
    have hdir : (star a ^ 2 * ξ) / (‖star a ^ 2 * ξ‖ : ℂ) = ((a / (‖a‖ : ℂ))⁻¹) ^ 2 * (ξ / (‖ξ‖ : ℂ)) := by
      rw [norm_mul, norm_pow, norm_star, Complex.ofReal_mul, Complex.ofReal_pow, mul_div_mul_comm, ← div_pow, hbar]
    have hqa : a / (‖a‖ : ℂ) ≠ 0 := div_ne_zero ha (Complex.ofReal_ne_zero.mpr hna.ne')
    have hpow : (ξ / (‖ξ‖ : ℂ)) ^ (-m) * (a / (‖a‖ : ℂ)) ^ m =
        (a / (‖a‖ : ℂ)) ^ (-m) * ((star a ^ 2 * ξ) / (‖star a ^ 2 * ξ‖ : ℂ)) ^ (-m) := by
      rw [hdir, mul_zpow, inv_pow, _root_.inv_zpow, ← zpow_natCast (a / (‖a‖ : ℂ)) 2, ← _root_.zpow_mul,
        ← _root_.zpow_neg, mul_left_comm, ← mul_assoc, ← zpow_add₀ hqa, show -(((2 : ℕ) : ℤ) * -m) + -m = m by omega, mul_comm]
    calc Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ (-m) *
          (Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m)
        = (Complex.exp (I * ((ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ))) *
          ((ξ / (‖ξ‖ : ℂ)) ^ (-m) * (a / (‖a‖ : ℂ)) ^ m) := by ring
      _ = (Complex.exp (I * ((-ν * Real.log ‖a‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖star a ^ 2 * ξ‖ : ℝ) : ℂ))) *
          ((a / (‖a‖ : ℂ)) ^ (-m) * ((star a ^ 2 * ξ) / (‖star a ^ 2 * ξ‖ : ℂ)) ^ (-m)) := by rw [hexp, hpow]
      _ = _ := by ring
  calc sl2cPrincipalPhase ν m ξ *
        (((‖a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m * (sl2cFourier ψ) (star a ^ 2 * ξ))
      = ((‖a‖ ^ 2 : ℝ) : ℂ) * (sl2cPrincipalPhase ν m ξ * (Complex.exp (I * ((ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ m)) *
          (sl2cFourier ψ) (star a ^ 2 * ξ) := by ring
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((Complex.exp (I * ((-ν * Real.log ‖a‖ : ℝ) : ℂ)) * (a / (‖a‖ : ℂ)) ^ (-m)) *
          sl2cPrincipalPhase ν m (star a ^ 2 * ξ)) * (sl2cFourier ψ) (star a ^ 2 * ξ) := by rw [hphase_eq]
    _ = _ := by ring

private lemma integral_neg_inv_eq (F : ℂ → ℂ) :
    ∫ z : ℂ, F z ∂(volume : Measure ℂ) =
      ∫ u : ℂ, (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (-u⁻¹) ∂volume := by
  let S : Set ℂ := ({0} : Set ℂ)ᶜ
  have hS_open : IsOpen S := isOpen_compl_singleton
  have hS_compl : (volume : Measure ℂ) Sᶜ = 0 := by simp [S]
  have hbij : Set.BijOn (fun u : ℂ => -u⁻¹) S S :=
    ⟨fun u hu => neg_ne_zero.mpr (inv_ne_zero hu),
     fun u _ v _ h => inv_injective (neg_injective h),
     fun w hw => ⟨-w⁻¹, neg_ne_zero.mpr (inv_ne_zero hw), by simp⟩⟩
  have hderiv (u : ℂ) (hu : u ∈ S) :
      HasFDerivWithinAt (fun x : ℂ => -x⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ) S u :=
    (((hasDerivAt_inv hu).neg.congr_deriv (neg_neg _)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  calc ∫ z : ℂ, F z ∂volume
      = ∫ z in (Set.univ : Set ℂ), F z ∂volume := setIntegral_univ.symm
    _ = ∫ z in S, F z ∂volume := setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr hS_compl).symm
    _ = ∫ z in (fun u : ℂ => -u⁻¹) '' S, F z ∂volume := by rw [hbij.image_eq]
    _ = ∫ u in S, |((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ).det| • F (-u⁻¹) ∂volume :=
          integral_image_eq_integral_abs_det_fderiv_smul volume hS_open.measurableSet hderiv hbij.injOn F
    _ = ∫ u in S, (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (-u⁻¹) ∂volume :=
          setIntegral_congr_fun hS_open.measurableSet fun u _ => by
            rw [det_complex_mul_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow, inv_pow, Complex.real_smul, sq]
    _ = ∫ u in (Set.univ : Set ℂ), (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (-u⁻¹) ∂volume :=
          setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr hS_compl)
    _ = ∫ u : ℂ, (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * F (-u⁻¹) ∂volume := setIntegral_univ

private lemma qmp_neg_inv : Measure.QuasiMeasurePreserving (fun z : ℂ => -z⁻¹) (volume : Measure ℂ) volume := by
  have hm : Measurable fun z : ℂ => -z⁻¹ := measurable_id.inv.neg
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  let ann : ℕ → Set ℂ := fun n => Metric.closedBall (0 : ℂ) (n + 1 : ℝ) \ Metric.ball (0 : ℂ) ((n + 1 : ℝ)⁻¹)
  have hcov : (fun z : ℂ => -z⁻¹) ⁻¹' s ⊆ {0} ∪ ⋃ n : ℕ, ((fun z : ℂ => -z⁻¹) ⁻¹' s ∩ ann n) := fun z hz => by
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖z‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ‖z‖⁻¹
      let n : ℕ := max n₁ n₂
      refine Set.mem_iUnion.mpr ⟨n, hz, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
        linarith
      · simp only [Metric.mem_ball, dist_zero_right, not_lt]
        have h1 : ‖z‖⁻¹ < (n : ℝ) + 1 := by
          have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
          linarith
        exact ((inv_lt_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (norm_pos_iff.mpr hz0)).mpr h1).le
  rw [Measure.map_apply hm hs]
  refine measure_mono_null hcov (measure_union_null (measure_singleton 0) (measure_iUnion_null fun n => ?_))
  let tn : Set ℂ := (fun z : ℂ => -z⁻¹) ⁻¹' s ∩ ann n
  have htn_meas : MeasurableSet tn :=
    (hs.preimage hm).inter (measurableSet_closedBall.diff measurableSet_ball)
  have htn_ne (u : ℂ) (hu : u ∈ tn) : u ≠ 0 := by
    intro h0; subst h0
    have := hu.2.2; simp only [Metric.mem_ball, dist_zero_right, norm_zero, not_lt] at this
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hderiv (u : ℂ) (hu : u ∈ tn) :
      HasFDerivWithinAt (fun x : ℂ => -x⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ) tn u :=
    (((hasDerivAt_inv (htn_ne u hu)).neg.congr_deriv (neg_neg _)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hbij : Set.InjOn (fun u : ℂ => -u⁻¹) tn := fun u _ v _ h => inv_injective (neg_injective h)
  have himg_zero : ∫ _ in (fun u : ℂ => -u⁻¹) '' tn, (1 : ℝ) ∂volume = 0 := by
    have hsub : (fun u : ℂ => -u⁻¹) '' tn ⊆ s := by rintro _ ⟨u, hu, rfl⟩; exact hu.1
    rw [MeasureTheory.setIntegral_measure_zero _ (measure_mono_null hsub h0)]
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume htn_meas hderiv hbij (fun _ : ℂ => (1 : ℝ))
  rw [himg_zero] at hchg
  have htn_fin : volume tn < ∞ := lt_of_le_of_lt (measure_mono (fun u hu => hu.2.1)) measure_closedBall_lt_top
  let c : ℝ := (((n + 1 : ℝ) ^ 2)⁻¹ ^ 2)
  have hc_pos : 0 < c := by positivity
  have hint_c : IntegrableOn (fun _ : ℂ => c) tn volume := integrableOn_const htn_fin.ne
  have hint_det : IntegrableOn (fun u : ℂ => |((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ).det|) tn volume := by
    have heq : ∀ u ∈ tn, |((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ).det| = ((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) :=
      fun u _ => by rw [det_complex_mul_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow]
    refine IntegrableOn.congr_fun ?_ (fun u hu => (heq u hu).symm) htn_meas
    refine (integrableOn_const (C := ((n + 1 : ℝ) ^ 4)) htn_fin.ne).mono'
      (((continuous_norm.measurable.pow_const 2).inv).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem htn_meas] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlo : ((n + 1 : ℝ)⁻¹) ≤ ‖u‖ := by
      have := hu.2.2; simpa [Metric.mem_ball, dist_zero_right] using this
    have hinv_le : ‖u‖⁻¹ ≤ (n + 1 : ℝ) := by
      have hpos : 0 < ‖u‖ := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hlo
      exact (inv_le_comm₀ hpos (by positivity)).mpr hlo
    calc ((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) = (‖u‖⁻¹) ^ 4 := by rw [inv_pow]; ring
      _ ≤ (n + 1 : ℝ) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg u)) hinv_le 4
  have hle : ∫ _ in tn, c ∂volume ≤ ∫ u in tn, |((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ).det| ∂volume := by
    refine setIntegral_mono_on hint_c hint_det htn_meas fun u hu => ?_
    rw [det_complex_mul_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow]
    have hhi : ‖u‖ ≤ (n + 1 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2.1
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr (htn_ne u hu)
    have hsq_le : ‖u‖ ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    have hinv_ge : ((n + 1 : ℝ) ^ 2)⁻¹ ≤ (‖u‖ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hpos) hsq_le
    exact pow_le_pow_left₀ (by positivity) hinv_ge 2
  have hdet0 : ∫ u in tn, |((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)⁻¹).restrictScalars ℝ).det| ∂volume = 0 := by
    simpa only [smul_eq_mul, mul_one] using hchg.symm
  rw [hdet0, setIntegral_const, smul_eq_mul] at hle
  have hreal0 : (volume tn).toReal = 0 := le_antisymm (nonpos_of_mul_nonpos_left hle hc_pos) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (volume tn)).mp hreal0 |>.resolve_right htn_fin.ne

private lemma contDiffAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖) z := by
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ⟪w, w⟫_ℝ) z :=
    (contDiffAt_id (𝕜 := ℝ)).inner ℝ (contDiffAt_id (𝕜 := ℝ))
  have hpos : 0 < ⟪z, z⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Real.log ⟪w, w⟫_ℝ) z :=
    ContDiffAt.comp (f := fun w : ℂ => ⟪w, w⟫_ℝ) (g := Real.log) z (Real.contDiffAt_log.mpr hpos.ne') hsq
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Real.exp (((1 : ℝ) / 2) * Real.log ⟪w, w⟫_ℝ)) z :=
    Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hlog)
  refine hexp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => ?_)
  have hw0 : w ≠ 0 := hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.log_pow, show ((1 : ℝ) / 2) * ((2 : ℕ) * Real.log ‖w‖) = Real.log ‖w‖ by push_cast; ring,
    Real.exp_log hnw]

private lemma contDiffAt_psChar {ν : ℝ} {m : ℤ} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (psChar ν m) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ)) * (w / (‖w‖ : ℂ)) ^ m) z := by
    have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖) z := contDiffAt_norm_complex hz
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ((‖w‖ ^ 2)⁻¹ : ℝ)) z :=
      (hnorm.pow 2).inv (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne'
    have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ))) z :=
      Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul
          ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz)).comp z hnorm))))
    have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => w / (‖w‖ : ℂ)) z := by
      have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => w * ((‖w‖ : ℂ))⁻¹) z :=
        (contDiffAt_id (𝕜 := ℝ)).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hnorm).inv
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
      simpa only [div_eq_mul_inv] using hmul
    have hzpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ m) z := by
      cases m with
      | ofNat k => exact hdiv.pow k
      | negSucc k =>
        have hne : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
        have hinv_k : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ((w / (‖w‖ : ℂ)) ^ (k + 1))⁻¹) z :=
          ((contDiffAt_id (𝕜 := ℝ)).inv (pow_ne_zero (k + 1) hne)).comp z (hdiv.pow (k + 1))
        simpa only [zpow_negSucc] using hinv_k
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hinv).mul hexp).mul hzpow
  exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by
    have hw0 : w ≠ 0 := hw; simp [psChar, hw0])

def weylActSchwartz (ν : ℝ) (m : ℤ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) : 𝓢(ℂ, ℂ) :=
  let g : ℂ → ℂ := fun z => if z = 0 then 0 else psChar ν m z * f (-z⁻¹)
  have hg_supp : HasCompactSupport g := by
    obtain ⟨U, hU, hvan⟩ := hf_van 0 rfl
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r⁻¹) fun z hz => ?_
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (lt_trans (inv_pos.mpr hr_pos) hgt).ne'
    have hball : -z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_neg, norm_inv]
      exact (inv_lt_comm₀ hr_pos (norm_pos_iff.mpr hz0)).mp hgt
    exact hz (by simp [g, hz0, hvan (hr_sub hball)])
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z = 0
    · subst hz
      obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
      let r : ℝ := (max R 0 + 1)⁻¹
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < r)) fun w hw => ?_)
      by_cases hw0 : w = 0
      · simp [g, hw0]
      · have hgt : R < ‖-w⁻¹‖ := by
          simp only [Metric.mem_ball, dist_zero_right] at hw
          rw [norm_neg, norm_inv]
          have h1 : max R 0 + 1 < ‖w‖⁻¹ := (lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr hw0)).mpr hw
          linarith [le_max_left R 0]
        have hnot : -w⁻¹ ∉ tsupport f := fun hm => by
          have := hR hm; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
        simp [g, hw0, image_eq_zero_of_notMem_tsupport hnot]
    · have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => -w⁻¹) z := ((contDiffAt_id (𝕜 := ℝ)).inv hz).neg
      exact ((contDiffAt_psChar (ν := ν) (m := m) hz).mul (f.smooth'.contDiffAt.comp z hinv_cd)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by have hw0 : w ≠ 0 := hw; simp [g, hw0]; left; rfl)
  hg_supp.toSchwartzMap hg_smooth

lemma weylActSchwartz_apply (ν : ℝ) (m : ℤ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) (z : ℂ) :
    weylActSchwartz ν m f hf_supp hf_van z = if z = 0 then 0 else psChar ν m z * f (-z⁻¹) := rfl

lemma weylActSchwartz_hasCompactSupport (ν : ℝ) (m : ℤ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) :
    HasCompactSupport (weylActSchwartz ν m f hf_supp hf_van) := by
  obtain ⟨U, hU, hvan⟩ := hf_van 0 rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r⁻¹) fun z hz => ?_
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (lt_trans (inv_pos.mpr hr_pos) hgt).ne'
  have hball : -z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right, norm_neg, norm_inv]
    exact (inv_lt_comm₀ hr_pos (norm_pos_iff.mpr hz0)).mp hgt
  exact hz (by simp [weylActSchwartz_apply, hz0, hvan (hr_sub hball)])

lemma weylActSchwartz_vanishesNear (ν : ℝ) (m : ℤ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) :
    VanishesNear ({0} : Set ℂ) (weylActSchwartz ν m f hf_supp hf_van) := by
  rintro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let r : ℝ := (max R 0 + 1)⁻¹
  refine ⟨Metric.ball (0 : ℂ) r, Metric.ball_mem_nhds 0 (by positivity), fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · simp [weylActSchwartz_apply, hw0]
  · have hgt : R < ‖-w⁻¹‖ := by
      simp only [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_neg, norm_inv]
      have h1 : max R 0 + 1 < ‖w‖⁻¹ := (lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr hw0)).mpr hw
      linarith [le_max_left R 0]
    have hnot : -w⁻¹ ∉ tsupport f := fun hm => by
      have := hR hm; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
    simp [weylActSchwartz_apply, hw0, image_eq_zero_of_notMem_tsupport hnot]

def rpowMulSchwartz (ε : ℝ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) : 𝓢(ℂ, ℂ) :=
  let g : ℂ → ℂ := fun z => if z = 0 then 0 else ((‖z‖ ^ (-2 * ε) : ℝ) : ℂ) * f z
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun z hz => by
      by_contra hnot
      have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by simp [g, hf0])
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z = 0
    · subst hz
      obtain ⟨U, hU, hvan⟩ := hf_van 0 rfl
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hU fun w hw => by simp [g, hvan hw])
    · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖) z := contDiffAt_norm_complex hz
      have hrp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖ ^ (-2 * ε)) z := by
        have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Real.exp ((-2 * ε) * Real.log ‖w‖)) z :=
          Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz)).comp z hnorm))
        refine hexp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => ?_)
        have hw0 : w ≠ 0 := hw
        dsimp only
        rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hw0), mul_comm]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hrp).mul f.smooth'.contDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by have hw0 : w ≠ 0 := hw; simp [g, hw0]; left; rfl)
  hg_supp.toSchwartzMap hg_smooth

lemma rpowMulSchwartz_apply (ε : ℝ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) (z : ℂ) :
    rpowMulSchwartz ε f hf_supp hf_van z = if z = 0 then 0 else ((‖z‖ ^ (-2 * ε) : ℝ) : ℂ) * f z := rfl

lemma weylActSchwartz_toLp (ν : ℝ) (m : ℤ) (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) :
    (weylActSchwartz ν m f hf_supp hf_van).toLp 2 volume =
      sl2cPrincipalSeriesRep ν m weylSL2C (f.toLp 2 volume) := by
  have hden (z : ℂ) : mobiusDenom weylSL2C⁻¹ z = z := by rw [weylSL2C_inv]; simp [mobiusDenom]
  have hact (z : ℂ) : mobiusAct weylSL2C⁻¹ z = -z⁻¹ := by
    rw [weylSL2C_inv]; simp [mobiusAct, mobiusDenom, div_eq_mul_inv]
  have hmem : MemLp (fun z => psChar ν m (mobiusDenom weylSL2C⁻¹ z) * (f.toLp 2 volume : ℂ → ℂ) (mobiusAct weylSL2C⁻¹ z)) 2 volume :=
    ((weylActSchwartz ν m f hf_supp hf_van).memLp 2 volume).ae_eq (by
      filter_upwards [qmp_neg_inv.ae_eq_comp (f.coeFn_toLp 2 volume),
        ae_iff.mpr (show (volume : Measure ℂ) {z | ¬ z ≠ 0} = 0 by simp)] with z hz hne
      simp only [Function.comp_apply] at hz
      rw [weylActSchwartz_apply, if_neg hne, hden z, hact z, hz])
  apply Lp.ext
  filter_upwards [(weylActSchwartz ν m f hf_supp hf_van).coeFn_toLp 2 volume, hmem.coeFn_toLp,
    qmp_neg_inv.ae_eq_comp (f.coeFn_toLp 2 volume),
    ae_iff.mpr (show (volume : Measure ℂ) {z | ¬ z ≠ 0} = 0 by simp)] with z h1 h2 h3 hne
  simp only [Function.comp_apply] at h3
  change ((weylActSchwartz ν m f hf_supp hf_van).toLp 2 volume : ℂ → ℂ) z = (hmem.toLp _ : ℂ → ℂ) z
  rw [h1, h2, hden z, hact z, h3, weylActSchwartz_apply, if_neg hne]

/-- Exact finite-`ε` position-space Weyl change-of-variables identity for `principalRegKernel`. -/
theorem principalRegKernel_weyl_identity (ε ν : ℝ) (m : ℤ) (f g : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f)
    (hg_supp : HasCompactSupport g) (hg_van : VanishesNear ({0} : Set ℂ) g) :
    ∫ z : ℂ, ∫ w : ℂ, principalRegKernel ε ν m (z - w) *
        star (weylActSchwartz ν m f hf_supp hf_van z) * g w ∂volume ∂volume =
      (-1 : ℂ) ^ m *
        ∫ u : ℂ, ∫ v : ℂ, principalRegKernel ε ν m (u - v) *
          star (rpowMulSchwartz ε f hf_supp hf_van u) *
          rpowMulSchwartz ε (weylActSchwartz (-ν) (-m) g hg_supp hg_van)
            (weylActSchwartz_hasCompactSupport (-ν) (-m) g hg_supp hg_van)
            (weylActSchwartz_vanishesNear (-ν) (-m) g hg_supp hg_van) v ∂volume ∂volume := by
  rw [integral_neg_inv_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {u | ¬ u ≠ 0} = 0 by simp)] with u hu
  have hu0 : u ≠ 0 := hu
  rw [integral_neg_inv_eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {v | ¬ v ≠ 0} = 0 by simp)] with v hv
  have hv0 : v ≠ 0 := hv
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hsub_eq : -u⁻¹ - -v⁻¹ = (u - v) / (u * v) := by field_simp [hu0, hv0]; ring
  by_cases huv : u = v
  · subst huv; simp [principalRegKernel]
  · have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hfrac0 : (u - v) / (u * v) ≠ 0 := div_ne_zero huv0 (mul_ne_zero hu0 hv0)
    have hnuv : 0 < ‖u - v‖ := norm_pos_iff.mpr huv0
    have hu_inv : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu0)
    have hneg_inv_u : -(-u⁻¹)⁻¹ = u := by simp
    have hK_split : principalRegKernel ε ν m ((u - v) / (u * v)) =
        principalRegKernel ε ν m (u - v) *
        ((((‖u‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ (-m)) *
         (((‖v‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖v‖ : ℝ) : ℂ)) * (v / (‖v‖ : ℂ)) ^ (-m))) := by
      simp only [principalRegKernel, hfrac0, huv0, ↓reduceIte]
      have hnorm : ‖(u - v) / (u * v)‖ = ‖u - v‖ / (‖u‖ * ‖v‖) := by rw [norm_div, norm_mul]
      have hrp : ‖(u - v) / (u * v)‖ ^ (-2 + 2 * ε) =
          ‖u - v‖ ^ (-2 + 2 * ε) * ‖u‖ ^ (2 - 2 * ε) * ‖v‖ ^ (2 - 2 * ε) := by
        rw [hnorm, Real.div_rpow hnuv.le (mul_pos hnu hnv).le, Real.mul_rpow hnu.le hnv.le,
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg hnu.le, ← Real.rpow_neg hnv.le]
        have he : -(-2 + 2 * ε) = 2 - 2 * ε := by ring
        rw [he]; ring
      have hlog : Real.log ‖(u - v) / (u * v)‖ = Real.log ‖u - v‖ - Real.log ‖u‖ - Real.log ‖v‖ := by
        rw [hnorm, Real.log_div hnuv.ne' (mul_pos hnu hnv).ne', Real.log_mul hnu.ne' hnv.ne']; ring
      have hexp : Complex.exp (I * ((ν * Real.log ‖(u - v) / (u * v)‖ : ℝ) : ℂ)) =
          Complex.exp (I * ((ν * Real.log ‖u - v‖ : ℝ) : ℂ)) *
          Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) *
          Complex.exp (I * ((-ν * Real.log ‖v‖ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hlog]; congr 1; push_cast; ring
      have hdir : ((u - v) / (u * v)) / (‖(u - v) / (u * v)‖ : ℂ) =
          ((u - v) / (‖u - v‖ : ℂ)) * (u / (‖u‖ : ℂ))⁻¹ * (v / (‖v‖ : ℂ))⁻¹ := by
        rw [hnorm, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hu0, hv0, Complex.ofReal_ne_zero.mpr hnuv.ne', Complex.ofReal_ne_zero.mpr hnu.ne',
          Complex.ofReal_ne_zero.mpr hnv.ne']
      rw [hrp, hexp, hdir, mul_zpow, mul_zpow, _root_.inv_zpow, _root_.inv_zpow, ← _root_.zpow_neg, ← _root_.zpow_neg]
      push_cast; ring
    have hps_u : star (psChar ν m (-u⁻¹)) =
        (-1 : ℂ) ^ m * ((‖u‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ m := by
      simp only [psChar, hu_inv, ↓reduceIte, norm_neg, norm_inv, inv_pow, inv_inv, Real.log_inv,
        star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
      have hbar : (starRingEnd ℂ) (u / (‖u‖ : ℂ)) = (u / (‖u‖ : ℂ))⁻¹ := by
        have h1 : (u / (‖u‖ : ℂ)) * (starRingEnd ℂ) (u / (‖u‖ : ℂ)) = 1 := by
          rw [Complex.mul_conj', norm_div, Complex.norm_real, Real.norm_of_nonneg hnu.le,
            div_self hnu.ne', Complex.ofReal_one, one_pow]
        exact eq_inv_of_mul_eq_one_right h1
      have hdir : (-u⁻¹) / ((‖u‖⁻¹ : ℝ) : ℂ) = -(u / (‖u‖ : ℂ))⁻¹ := by
        rw [Complex.ofReal_inv]; field_simp [hu0, Complex.ofReal_ne_zero.mpr hnu.ne']
      rw [hdir, map_zpow₀, map_neg, map_inv₀, hbar, inv_inv, show -(u / (‖u‖ : ℂ)) = (-1 : ℂ) * (u / (‖u‖ : ℂ)) by ring,
        mul_zpow, show (-I) * ((ν * -Real.log ‖u‖ : ℝ) : ℂ) = I * ((ν * Real.log ‖u‖ : ℝ) : ℂ) by push_cast; ring]
      ring
    have hpow_u : (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ (-2 * ε) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_neg hnu.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hnu.le, ← Real.rpow_add hnu, ← Real.rpow_add hnu]
      congr 1; push_cast; ring
    have hpow_v : (((‖v‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ (2 - 2 * ε) : ℝ) : ℂ) =
        ((‖v‖ ^ (-2 * ε) : ℝ) : ℂ) * (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_neg hnv.le, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hnv.le, ← Real.rpow_add hnv, ← Real.rpow_add hnv]
      congr 1; push_cast; ring
    have hcancel_u : Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ (-m) *
        (Complex.exp (I * ((ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ m) = 1 := by
      have hqu : u / (‖u‖ : ℂ) ≠ 0 := div_ne_zero hu0 (Complex.ofReal_ne_zero.mpr hnu.ne')
      calc _ = (Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) * Complex.exp (I * ((ν * Real.log ‖u‖ : ℝ) : ℂ))) *
            ((u / (‖u‖ : ℂ)) ^ (-m) * (u / (‖u‖ : ℂ)) ^ m) := by ring
        _ = 1 * 1 := by
            rw [← Complex.exp_add, ← zpow_add₀ hqu, neg_add_cancel, zpow_zero,
              show I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ) + I * ((ν * Real.log ‖u‖ : ℝ) : ℂ) = 0 by push_cast; ring,
              Complex.exp_zero]
        _ = 1 := one_mul 1
    simp only [weylActSchwartz_apply, rpowMulSchwartz_apply, hu0, hv0, hu_inv, ↓reduceIte, hneg_inv_u, hsub_eq,
      star_mul', hK_split]
    rw [hps_u]
    simp only [psChar, hv0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    calc (((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((((‖v‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
          (principalRegKernel ε ν m (u - v) *
            ((((‖u‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ (-m)) *
             (((‖v‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖v‖ : ℝ) : ℂ)) * (v / (‖v‖ : ℂ)) ^ (-m))) *
            ((-1 : ℂ) ^ m * ((‖u‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ m *
              (starRingEnd ℂ) (f u)) *
            g (-v⁻¹)))
        = (-1 : ℂ) ^ m * (principalRegKernel ε ν m (u - v) *
            ((((‖u‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ (2 - 2 * ε) : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (I * ((-ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ (-m) *
              (Complex.exp (I * ((ν * Real.log ‖u‖ : ℝ) : ℂ)) * (u / (‖u‖ : ℂ)) ^ m)) *
            ((((‖v‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ (2 - 2 * ε) : ℝ) : ℂ)) *
            Complex.exp (I * ((-ν * Real.log ‖v‖ : ℝ) : ℂ)) * (v / (‖v‖ : ℂ)) ^ (-m) *
            (starRingEnd ℂ) (f u) * g (-v⁻¹)) := by ring
      _ = _ := by rw [hpow_u, hcancel_u, hpow_v]; ring

end
end SymmetryPhysics.Spacetime.Wigner
