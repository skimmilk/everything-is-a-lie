/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CRieszKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Holomorphic Monomial Gaussian 2D Fourier Transform & Complex Gamma–Gaussian Integral

Proves the exact 2D Fourier transform of the holomorphic monomial Gaussian `z^k e^{-π t |z|²}`
(`integral_complex_gaussian_zpow`), the 2D Gaussian–monomial convolution Plancherel identity
(`gaussian_zpow_conv_fourier_eq`), and the complex Gamma–Gaussian integral representations
(`complex_riesz_gaussian_integral`, `integral_Ioi_inv_complex_gaussian`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

lemma complex_gamma_ne_zero_of_re_pos {α : ℂ} (hα : 0 < α.re) : Complex.Gamma α ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos hα

lemma integrable_norm_pow_exp_gaussian {t : ℝ} (ht : 0 < t) (k : ℕ) (a : ℝ) :
    Integrable (fun z : ℂ => ‖z‖ ^ k * Real.exp (a * ‖z‖ - Real.pi * t * ‖z‖ ^ 2)) volume := by
  have hc : 0 < Real.pi * t / 2 := by positivity
  have hbound : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (a * r) ≤ C * Real.exp ((Real.pi * t / 2) * r ^ 2) := by
    let B : ℝ := (|a| + 1) / (Real.pi * t / 2)
    have hB : 0 ≤ B := by positivity
    refine ⟨(Nat.factorial k : ℝ) * Real.exp ((|a| + 1) * B) + B ^ k * Real.exp (|a| * B), fun r hr => ?_⟩
    have ha_le : a * r ≤ |a| * r := mul_le_mul_of_nonneg_right (le_abs_self a) hr
    have hrk : r ^ k ≤ (Nat.factorial k : ℝ) * Real.exp r := by
      have h1 := Real.pow_div_factorial_le_exp r hr k
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
      linarith
    by_cases hle : r ≤ B
    · have h1 : r ^ k * Real.exp (a * r) ≤ B ^ k * Real.exp (|a| * B) :=
        mul_le_mul (pow_le_pow_left₀ hr hle k)
          (Real.exp_le_exp.mpr (ha_le.trans (mul_le_mul_of_nonneg_left hle (abs_nonneg a))))
          (Real.exp_pos _).le (by positivity)
      have h2 : 1 ≤ Real.exp ((Real.pi * t / 2) * r ^ 2) := Real.one_le_exp (by positivity)
      have h3 : 0 ≤ (Nat.factorial k : ℝ) * Real.exp ((|a| + 1) * B) := by positivity
      have h4 : 0 ≤ B ^ k * Real.exp (|a| * B) := by positivity
      nlinarith
    · push Not at hle
      have hquad : (|a| + 1) * r ≤ (Real.pi * t / 2) * r ^ 2 := by
        have h1 : (|a| + 1) ≤ (Real.pi * t / 2) * r := by
          have := (div_lt_iff₀ hc).mp hle; linarith
        nlinarith
      have h1 : r ^ k * Real.exp (a * r) ≤ (Nat.factorial k : ℝ) * Real.exp ((|a| + 1) * r) := by
        calc r ^ k * Real.exp (a * r) ≤ ((Nat.factorial k : ℝ) * Real.exp r) * Real.exp (|a| * r) :=
              mul_le_mul hrk (Real.exp_le_exp.mpr ha_le) (Real.exp_pos _).le (by positivity)
          _ = (Nat.factorial k : ℝ) * Real.exp ((|a| + 1) * r) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h2 : Real.exp ((|a| + 1) * r) ≤ Real.exp ((Real.pi * t / 2) * r ^ 2) := Real.exp_le_exp.mpr hquad
      have h3 : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) * Real.exp ((|a| + 1) * B) + B ^ k * Real.exp (|a| * B) := by
        have : 1 ≤ Real.exp ((|a| + 1) * B) := Real.one_le_exp (by positivity)
        have : 0 ≤ B ^ k * Real.exp (|a| * B) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial k)]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
  obtain ⟨C, hC⟩ := hbound
  have hgauss : Integrable (fun z : ℂ => Real.exp (-(Real.pi * t / 2) * ‖z‖ ^ 2)) volume := by
    have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := ((Real.pi * t / 2 : ℝ) : ℂ))
      (by simpa using hc) 0 0).re
    refine h1.congr (ae_of_all _ fun z => ?_)
    change (Complex.exp (-((Real.pi * t / 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : ℂ), z⟫_ℝ : ℂ))).re = _
    rw [zero_mul, add_zero, show -((Real.pi * t / 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 =
      ((-(Real.pi * t / 2) * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  refine (hgauss.const_mul C).mono' ((continuous_norm.pow k).mul (Real.continuous_exp.comp
    ((continuous_const.mul continuous_norm).sub (continuous_const.mul (continuous_norm.pow 2))))).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ ^ k * Real.exp (a * ‖z‖ - Real.pi * t * ‖z‖ ^ 2)
      = (‖z‖ ^ k * Real.exp (a * ‖z‖)) * Real.exp (-Real.pi * t * ‖z‖ ^ 2) := by
        symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (C * Real.exp ((Real.pi * t / 2) * ‖z‖ ^ 2)) * Real.exp (-Real.pi * t * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hC ‖z‖ (norm_nonneg z)) (Real.exp_pos _).le
    _ = C * Real.exp (-(Real.pi * t / 2) * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integral_complex_gaussian_zpow_exp {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    ∀ (k : ℕ) (w : ℝ),
      ∫ z : ℂ, Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) *
          (z ^ k * Complex.exp ((w : ℂ) * z) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ)) ∂(volume : Measure ℂ) =
        (-I * ξ / (t : ℂ)) ^ k * ((t : ℂ)⁻¹) * Complex.exp (-I * ξ * (w : ℂ) / (t : ℂ)) *
          ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro w
    simpa only [pow_zero, one_mul] using integral_complex_gaussian_exp ht (w : ℂ) ξ
  | succ k ih =>
    intro w₀
    let F : ℝ → ℂ → ℂ := fun w z =>
      Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (z ^ k * Complex.exp ((w : ℂ) * z) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ))
    let F' : ℝ → ℂ → ℂ := fun w z =>
      Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (z ^ (k + 1) * Complex.exp ((w : ℂ) * z) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ))
    have hF_meas (w : ℝ) : AEStronglyMeasurable (F w) volume := by
      have hc : Continuous (F w) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
          (((continuous_id.pow k).mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))))
      exact hc.aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) volume := by
      have hc : Continuous (F' w₀) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
          (((continuous_id.pow (k + 1)).mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))))
      exact hc.aestronglyMeasurable
    have hF_int : Integrable (F w₀) volume :=
      (integrable_norm_pow_exp_gaussian ht k |w₀|).mono' (hF_meas w₀) (ae_of_all _ fun z => by
        dsimp only [F]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_pow,
          Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg z) k)
        have hre : ((w₀ : ℂ) * z).re ≤ |w₀| * ‖z‖ := by
          calc ((w₀ : ℂ) * z).re = w₀ * z.re := by simp
            _ ≤ |w₀ * z.re| := le_abs_self _
            _ = |w₀| * |z.re| := abs_mul _ _
            _ ≤ |w₀| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg w₀)
        linarith)
    have hbound_int : Integrable (fun z : ℂ => ‖z‖ ^ (k + 1) * Real.exp ((|w₀| + 1) * ‖z‖ - Real.pi * t * ‖z‖ ^ 2)) volume :=
      integrable_norm_pow_exp_gaussian ht (k + 1) (|w₀| + 1)
    have hderiv_pt (z : ℂ) (w : ℝ) : HasDerivAt (fun x : ℝ => F x z) (F' w z) w := by
      have he : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z)) (Complex.exp ((w : ℂ) * z) * z) w := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z w := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).mul_const z
        exact h1.cexp
      have h2 := ((he.const_mul (z ^ k)).mul_const ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ)).const_mul
        (Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I))
      exact h2.congr_deriv (by dsimp only [F']; rw [pow_succ]; ring)
    have hderiv_lhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℂ))
      (F := F) (F' := F') (bound := fun z => ‖z‖ ^ (k + 1) * Real.exp ((|w₀| + 1) * ‖z‖ - Real.pi * t * ‖z‖ ^ 2))
      (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun z w hw => by
        have hw_le : |w| ≤ |w₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hw
          have := abs_sub_abs_le_abs_sub w w₀; linarith
        dsimp only [F']
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_pow,
          Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg z) (k + 1))
        have hre : ((w : ℂ) * z).re ≤ (|w₀| + 1) * ‖z‖ := by
          calc ((w : ℂ) * z).re = w * z.re := by simp
            _ ≤ |w * z.re| := le_abs_self _
            _ = |w| * |z.re| := abs_mul _ _
            _ ≤ (|w₀| + 1) * ‖z‖ := mul_le_mul hw_le (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity)
        linarith)
      hbound_int (ae_of_all _ fun z w _ => hderiv_pt z w)).2
    have hderiv_rhs : HasDerivAt (fun w : ℝ => (-I * ξ / (t : ℂ)) ^ k * ((t : ℂ)⁻¹) *
          Complex.exp (-I * ξ * (w : ℂ) / (t : ℂ)) * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))
        ((-I * ξ / (t : ℂ)) ^ (k + 1) * ((t : ℂ)⁻¹) * Complex.exp (-I * ξ * (w₀ : ℂ) / (t : ℂ)) *
          ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ)) w₀ := by
      have harg : HasDerivAt (fun w : ℝ => -I * ξ * (w : ℂ) / (t : ℂ)) (-I * ξ / (t : ℂ)) w₀ := by
        simpa [mul_div_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := w₀)).const_mul (-I * ξ)).div_const (t : ℂ)
      have h1 := ((harg.cexp.const_mul ((-I * ξ / (t : ℂ)) ^ k * (t : ℂ)⁻¹)).mul_const
        ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))
      exact h1.congr_deriv (by rw [pow_succ]; ring)
    have hfun_eq : (fun w : ℝ => ∫ z : ℂ, F w z ∂volume) =
        fun w : ℝ => (-I * ξ / (t : ℂ)) ^ k * ((t : ℂ)⁻¹) * Complex.exp (-I * ξ * (w : ℂ) / (t : ℂ)) *
          ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := funext ih
    rw [hfun_eq] at hderiv_lhs
    exact hderiv_lhs.unique hderiv_rhs

/-- Exact 2D Fourier transform of the holomorphic monomial Gaussian `z^k e^{-π t |z|²}`. -/
theorem integral_complex_gaussian_zpow {t : ℝ} (ht : 0 < t) (k : ℕ) (ξ : ℂ) :
    ∫ z : ℂ, Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (z ^ k * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ)) ∂(volume : Measure ℂ) =
      (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
  have h := integral_complex_gaussian_zpow_exp ht ξ k 0
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero, mul_one] at h
  rw [h, div_pow, pow_succ, div_eq_mul_inv, mul_pow, inv_pow]; ring

/-- Exact complex Gamma–Gaussian integral representation of `(‖z‖ : ℂ)^{-2α}` (`Re(α) > 0, z ≠ 0`). -/
theorem complex_riesz_gaussian_integral {α : ℂ} (hα : 0 < α.re) {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖ : ℂ) ^ (-2 * α)) = ((Real.pi : ℂ) ^ α / Complex.Gamma α) *
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (α - 1)) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  set c : ℝ := Real.pi * ‖z‖ ^ 2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsub : ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (α - 1) =
      (c : ℂ) ^ α * ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (α - 1)) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    have hch := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (α - 1)) 0 hc
    simp only [mul_zero] at hch
    have hsm : ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(c * t)) : ℝ) : ℂ) * ((c * t : ℝ) : ℂ) ^ (α - 1) =
        (c : ℂ) ^ (α - 1) * ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (α - 1)) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le ht0.le]
      dsimp only [c]; ring_nf
    rw [hsm, Complex.real_smul] at hch
    have h1 := congr_arg ((c : ℂ) * ·) hch
    rw [← mul_assoc, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hc_ne, one_mul] at h1
    rw [← h1, show (c : ℂ) * (c : ℂ) ^ (α - 1) = (c : ℂ) ^ α by
      calc (c : ℂ) * (c : ℂ) ^ (α - 1) = (c : ℂ) ^ (1 : ℂ) * (c : ℂ) ^ (α - 1) := by rw [Complex.cpow_one]
        _ = (c : ℂ) ^ (1 + (α - 1)) := (Complex.cpow_add _ _ hc_ne).symm
        _ = (c : ℂ) ^ α := by ring_nf]
  have hpow : (c : ℂ) ^ α = (Real.pi : ℂ) ^ α * (‖z‖ : ℂ) ^ (2 * α) := by
    dsimp only [c]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg _)]
    congr 1
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hnz).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnz.ne'),
      ← Complex.ofReal_log (sq_nonneg _), ← Complex.ofReal_log hnz.le, Real.log_pow]
    push_cast; ring_nf
  have hGamma : Complex.Gamma α = ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (α - 1) := by
    rw [Complex.Gamma_eq_integral hα, Complex.GammaIntegral]
  rw [← hGamma, hpow] at hsub
  have hΓ_ne : Complex.Gamma α ≠ 0 := complex_gamma_ne_zero_of_re_pos hα
  have hz_ne : (‖z‖ : ℂ) ^ (2 * α) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'))
  have hneg : (‖z‖ : ℂ) ^ (-2 * α) = ((‖z‖ : ℂ) ^ (2 * α))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; ring
  set J := ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (α - 1)) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ)
  rw [hneg, eq_comm, div_mul_eq_mul_div, div_eq_iff hΓ_ne, hsub]
  calc (Real.pi : ℂ) ^ α * J
      = ((‖z‖ : ℂ) ^ (2 * α))⁻¹ * ((‖z‖ : ℂ) ^ (2 * α)) * ((Real.pi : ℂ) ^ α * J) := by
          rw [inv_mul_cancel₀ hz_ne, one_mul]
    _ = ((‖z‖ : ℂ) ^ (2 * α))⁻¹ * ((Real.pi : ℂ) ^ α * (‖z‖ : ℂ) ^ (2 * α) * J) := by ring

/-- 2D holomorphic monomial Gaussian convolution Plancherel identity. -/
theorem gaussian_zpow_conv_fourier_eq {t : ℝ} (ht : 0 < t) (k : ℕ) (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, ∫ w : ℂ, (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) *
        ∫ ξ : ℂ, ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
          star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
  have hker (z w : ℂ) : (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) =
      (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) *
        ∫ ξ : ℂ, ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
          (Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) *
            Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I)) ∂volume := by
    have h1 := integral_complex_gaussian_zpow (inv_pos.mpr ht) k (w - z)
    rw [norm_sub_rev w z, show -Real.pi * ‖z - w‖ ^ 2 / t⁻¹ = -Real.pi * t * ‖z - w‖ ^ 2 by field_simp [ht.ne'],
      Complex.ofReal_inv, inv_inv] at h1
    have hneg : (w - z) ^ k = (-1 : ℂ) ^ k * (z - w) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [hneg] at h1
    have h2 := congr_arg (fun x : ℂ => (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * x) h1
    have hcancel : (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * ((-I) ^ k * (t : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) = 1 := by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      calc (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * ((-I) ^ k * (t : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k)
          = ((-I) * (-I) * (-1)) ^ k * (((t : ℂ)⁻¹) * (t : ℂ)) ^ (k + 1) := by rw [mul_pow, mul_pow, mul_pow]; ring
        _ = 1 ^ k * 1 ^ (k + 1) := by
            rw [inv_mul_cancel₀ ht_ne, show (-I) * (-I) * (-1 : ℂ) = 1 by rw [neg_mul_neg, Complex.I_mul_I]; ring]
        _ = 1 := by simp
    have hlhs_eq : (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) *
        ((-I) ^ k * (t : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k * (z - w) ^ k) * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ)) =
        (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) := by
      calc _ = ((-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * ((-I) ^ k * (t : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k)) *
            ((z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hlhs_eq] at h2; rw [← h2]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
    rw [← Complex.exp_add, show -Real.pi * t⁻¹ * ‖ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 / t by ring]
    have hexp : Complex.exp (((-2 * Real.pi * ⟪ξ, w - z⟫_ℝ : ℝ) : ℂ) * I) =
        Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I + ((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) := by
      congr 1; rw [inner_sub_right, real_inner_comm ξ w, real_inner_comm ξ z]; push_cast; ring
    rw [hexp]; ring
  have hgt_int : Integrable (fun ξ : ℂ => ‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)) volume :=
    (integrable_norm_pow_exp_gaussian (inv_pos.mpr ht) k 0).congr (ae_of_all _ fun ξ => by
      dsimp only; congr 2; ring)
  let F : ℂ × ℂ × ℂ → ℂ := fun p => p.1 ^ k * ((Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t) : ℝ) : ℂ) *
      (Complex.exp (((2 * Real.pi * ⟪p.2.1, p.1⟫_ℝ : ℝ) : ℂ) * I) * star (f p.2.1)) *
      (Complex.exp (((-2 * Real.pi * ⟪p.2.2, p.1⟫_ℝ : ℝ) : ℂ) * I) * g p.2.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.prod volume)) := by
    have hc1 : Continuous fun p : ℂ × ℂ × ℂ => p.1 ^ k * ((Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t) : ℝ) : ℂ) :=
      (continuous_fst.pow k).mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.comp continuous_fst |>.pow 2)).div_const t)))
    have hc2 : Continuous fun p : ℂ × ℂ × ℂ => Complex.exp (((2 * Real.pi * ⟪p.2.1, p.1⟫_ℝ : ℝ) : ℂ) * I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_fst.comp continuous_snd).inner continuous_fst))).mul continuous_const)
    have hc3 : Continuous fun p : ℂ × ℂ × ℂ => Complex.exp (((-2 * Real.pi * ⟪p.2.2, p.1⟫_ℝ : ℝ) : ℂ) * I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_snd.comp continuous_snd).inner continuous_fst))).mul continuous_const)
    exact ((hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul (f.continuous.star.aestronglyMeasurable.comp_fst.comp_snd))).mul
      (hc3.aestronglyMeasurable.mul (g.continuous.aestronglyMeasurable.comp_snd.comp_snd)))
  have hF_int : Integrable F (volume.prod (volume.prod volume)) :=
    (hgt_int.mul_prod (f.integrable.norm.mul_prod g.integrable.norm)).mono' hF_meas (ae_of_all _ fun p => by
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]; ring_nf; exact le_rfl)
  have hlhs : ∫ z : ℂ, ∫ w : ℂ, (z - w) ^ k * ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      (-I) ^ k * ((t : ℂ)⁻¹) ^ (k + 1) * ∫ ξ : ℂ, ∫ p : ℂ × ℂ, F (ξ, p) ∂(volume.prod volume) ∂volume := by
    rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int, integral_prod _ hF_int.integral_prod_right, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only; rw [hker z w, mul_assoc, mul_assoc, ← integral_mul_const]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); simp only [F]; ring
  rw [hlhs]; congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
  have hF_xi : Integrable (fun p : ℂ × ℂ => F (ξ, p)) (volume.prod volume) := by
    have h1 : Integrable (fun z : ℂ => Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) * star (f z)) volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp f.integrable).norm.mono'
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul f.continuous.star.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact le_rfl)
    have h2 : Integrable (fun w : ℂ => Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) * g w) volume :=
      g.integrable.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
        (ae_of_all _ fun w => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact ((h1.mul_prod h2).const_mul (ξ ^ k * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))).congr
      (ae_of_all _ fun ⟨z, w⟩ => by simp only [F]; ring)
  rw [integral_prod _ hF_xi]
  have hstar_f : star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) =
      ∫ z : ℂ, Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) * star (f z) ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    rw [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring
  have hfg : ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
      ∫ w : ℂ, Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) * g w ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]; congr 2; push_cast; ring
  simp only [F, mul_assoc, integral_const_mul, ← integral_mul_const, hstar_f, hfg]

/-- Inverted Schwinger complex Gamma–Gaussian integral for `Re(β) > 0, ξ ≠ 0`. -/
theorem integral_Ioi_inv_complex_gaussian {β : ℂ} (hβ : 0 < β.re) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (-β - 1)) * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) =
      (Complex.Gamma β / (Real.pi : ℂ) ^ β) * ((‖ξ‖ : ℂ) ^ (-2 * β)) := by
  have hsub : ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (-β - 1)) * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (β - 1)) * ((Real.exp (-Real.pi * u * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    have hbij : Set.BijOn Inv.inv (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      ⟨fun _ hx => Set.mem_Ioi.mpr (inv_pos.mpr hx), fun _ _ _ _ h => inv_injective h,
       fun y hy => ⟨y⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr hy), inv_inv y⟩⟩
    have h_img := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt) hbij.injOn
      (fun u : ℝ => ((u : ℂ) ^ (β - 1)) * ((Real.exp (-Real.pi * u * ‖ξ‖ ^ 2) : ℝ) : ℂ))
    rw [hbij.image_eq] at h_img; rw [h_img]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), Complex.real_smul, ← mul_assoc,
      Complex.ofReal_inv, Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
      if_neg (by rw [Complex.arg_ofReal_of_nonneg ht0.le]; exact Real.pi_ne_zero.symm),
      Complex.ofReal_pow, ← Complex.cpow_natCast (t : ℂ) 2, ← Complex.cpow_neg, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ ht_ne, show -(2 : ℕ) + -(β - 1) = -β - 1 by push_cast; ring]
    congr 3; ring
  rw [hsub, complex_riesz_gaussian_integral hβ hξ]
  have hpi : (Real.pi : ℂ) ^ β ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG : Complex.Gamma β ≠ 0 := complex_gamma_ne_zero_of_re_pos hβ
  field_simp [hpi, hG]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf

end
end SymmetryPhysics.Spacetime.Wigner
