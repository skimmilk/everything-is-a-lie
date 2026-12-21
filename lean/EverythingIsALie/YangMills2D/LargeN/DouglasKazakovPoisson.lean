/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaWigner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Elementary Trigonometric and Poisson-Kernel Fourier Identities for 2D Yang–Mills

This module proves the elementary trigonometric integrals and circular Poisson-kernel
Fourier identities used in the strong-coupling Douglas–Kazakov saddle analysis.

## Main results

- `integral_one_div_sub_mul_sin_sq`:
  `∫_0^{π/2} 1 / (p - q sin² φ) dφ = π / (2 √(p (p - q)))` for `0 ≤ q < p`.
- `integral_one_div_cos_add_sqrt`:
  `∫_0^{π/2} 1 / (b cos φ + √(b² - s)) dφ = log ((b + √s) / (b - √s)) / (2 √s)`.
- `integral_log_abs_sub_sq`:
  `∫_0^b log |x² - t²| dt = (b - x) log (b - x) + (b + x) log (b + x) - 2 b`.
- `hasSum_poissonKernelNeg`, `integral_poissonKernelNeg`,
  `integral_poissonKernelNeg_mul_abelLogKernel`, `integral_poissonKernelNeg_mul_logSineKernel`:
  circular Poisson-kernel Fourier identities on `[-π, π]`.
-/

namespace EverythingIsALie.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.YangMills2D.GrossWittenWadia
open scoped Real

/-- Negative-shifted circular Poisson kernel `(1 - q²) / (1 + 2 q cos α + q²)`. -/
noncomputable def poissonKernelNeg (q α : ℝ) : ℝ :=
  (1 - q ^ 2) / (1 + 2 * q * Real.cos α + q ^ 2)

/-! ### Section 1: Elementary Trigonometric and Logarithmic Integrals -/

/-- Exact elementary integral `∫_0^{π/2} 1 / (p - q sin² φ) dφ = π / (2 √(p (p - q)))`. -/
theorem integral_one_div_sub_mul_sin_sq {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q < p) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / (p - q * Real.sin φ ^ 2) =
      Real.pi / (2 * Real.sqrt (p * (p - q))) := by
  have hp : 0 < p := lt_of_le_of_lt hq0 hqp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hden_pos : ∀ φ : ℝ, 0 < p - q * Real.sin φ ^ 2 := fun φ => by
    nlinarith [Real.sin_sq_le_one φ, sq_nonneg (Real.sin φ)]
  have hcont : Continuous (fun φ : ℝ => 1 / (p - q * Real.sin φ ^ 2)) :=
    continuous_const.div (by fun_prop) fun φ => (hden_pos φ).ne'
  let c : ℝ := Real.sqrt ((p - q) / p)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hpq hp)
  have hc_sq : c ^ 2 = (p - q) / p := Real.sq_sqrt (div_nonneg hpq.le hp.le)
  let s : ℝ := Real.sqrt (p * (p - q))
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hp hpq)
  have hcs : c * p = s := by
    dsimp only [c, s]; rw [Real.sqrt_div hpq.le, Real.sqrt_mul hp.le]
    field_simp [(Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]
  let F : ℝ → ℝ := fun φ => Real.arctan (c * Real.tan φ) / s
  have hF_eq : ∀ x ∈ Ico (0 : ℝ) (Real.pi / 2),
      ∫ φ in (0 : ℝ)..x, 1 / (p - q * Real.sin φ ^ 2) = F x := fun x hx => by
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) x, HasDerivAt F (1 / (p - q * Real.sin φ ^ 2)) φ := fun φ hφ => by
      rw [uIcc_of_le hx.1] at hφ
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hx.2⟩
      have hin : HasDerivAt (fun t => c * Real.tan t) (c / Real.cos φ ^ 2) φ :=
        ((Real.hasDerivAt_tan hcos_pos.ne').const_mul c).congr_deriv (by ring)
      refine (((Real.hasDerivAt_arctan (c * Real.tan φ)).comp φ hin).div_const s).congr_deriv ?_
      have h1 : 1 + (c * Real.tan φ) ^ 2 = (p - q * Real.sin φ ^ 2) / (p * Real.cos φ ^ 2) := by
        rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow, hc_sq]
        field_simp [hp.ne', hcos_pos.ne']; nlinarith [Real.cos_sq_add_sin_sq φ]
      rw [h1]; field_simp [hp.ne', hcos_pos.ne', (hden_pos φ).ne', hs.ne']; linarith [hcs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]; simp [F]
  have hlhs : Tendsto (fun x => ∫ φ in (0 : ℝ)..x, 1 / (p - q * Real.sin φ ^ 2))
      (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2)))
      (𝓝 (∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / (p - q * Real.sin φ ^ 2))) :=
    (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have htan_top : Tendsto Real.tan (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2))) atTop := by
    have hsin : Tendsto Real.sin (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2))) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2))) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds) ?_
      · filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))] with φ ⟨hhi, hlo⟩
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [mem_Ioi.mp hlo, Real.pi_pos], hhi⟩
    exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)).congr
      fun φ => by dsimp only [Function.comp_apply]; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hrhs : Tendsto F (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2))) (𝓝 (Real.pi / (2 * s))) := by
    simpa [F, div_div, mul_comm] using
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (htan_top.const_mul_atTop hc)).div_const s
  refine tendsto_nhds_unique (hlhs.congr' ?_) hrhs
  filter_upwards [inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))] with x ⟨hhi, hlo⟩
  exact hF_eq x ⟨(mem_Ioi.mp hlo).le, hhi⟩

/-- Exact inner-band antiderivative identity for `0 < s < b²`. -/
theorem integral_one_div_cos_add_sqrt {b s : ℝ} (hb : 0 < b) (hs0 : 0 < s) (hsb : s < b ^ 2) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / (b * Real.cos φ + Real.sqrt (b ^ 2 - s)) =
      Real.log ((b + Real.sqrt s) / (b - Real.sqrt s)) / (2 * Real.sqrt s) := by
  let x : ℝ := Real.sqrt s; let B : ℝ := Real.sqrt (b ^ 2 - s)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hs0
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hx_sq : x ^ 2 = s := Real.sq_sqrt hs0.le
  have hB_sq : B ^ 2 = b ^ 2 - s := Real.sq_sqrt (sub_pos.mpr hsb).le
  let U : ℝ → ℝ := fun φ => b + B * Real.cos φ
  let V : ℝ → ℝ := fun φ => x * Real.sin φ
  have hUV_sq : ∀ φ : ℝ, U φ ^ 2 - V φ ^ 2 = (b * Real.cos φ + B) ^ 2 := fun φ => by
    dsimp only [U, V]; nlinarith [Real.sin_sq_add_cos_sq φ, hx_sq, hB_sq]
  have hden_pos : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), 0 < b * Real.cos φ + B := fun φ hφ => by
    rw [uIcc_of_le (by positivity)] at hφ
    linarith [mul_nonneg hb.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)]
  let H : ℝ → ℝ := fun φ => Real.log ((U φ + V φ) / (U φ - V φ)) / (2 * x)
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt H (1 / (b * Real.cos φ + B)) φ := fun φ hφ => by
    have hd := hden_pos φ hφ; rw [uIcc_of_le (by positivity)] at hφ
    have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hadd_pos : 0 < U φ + V φ := by dsimp only [U, V]; nlinarith [mul_nonneg hB_pos.le hcos, mul_nonneg hx_pos.le hsin]
    have hprod : (U φ + V φ) * (U φ - V φ) = (b * Real.cos φ + B) ^ 2 := by linarith [hUV_sq φ]
    have hsub_pos : 0 < U φ - V φ := by nlinarith [sq_pos_of_pos hd]
    have hdU : HasDerivAt U (-B * Real.sin φ) φ := by
      simpa [U] using (hasDerivAt_const φ b).fun_add ((Real.hasDerivAt_cos φ).const_mul B)
    have hdV : HasDerivAt V (x * Real.cos φ) φ := by simpa [V] using (Real.hasDerivAt_sin φ).const_mul x
    refine ((((hdU.fun_add hdV).fun_div (hdU.fun_sub hdV) hsub_pos.ne').log
      (div_pos hadd_pos hsub_pos).ne').div_const (2 * x)).congr_deriv ?_
    have hnum : (-B * Real.sin φ + x * Real.cos φ) * (U φ - V φ) -
        (U φ + V φ) * (-B * Real.sin φ - x * Real.cos φ) = 2 * x * (b * Real.cos φ + B) := by
      have h1 : (-B * Real.sin φ + x * Real.cos φ) * (b + B * Real.cos φ - x * Real.sin φ) -
          (b + B * Real.cos φ + x * Real.sin φ) * (-B * Real.sin φ - x * Real.cos φ) =
          2 * x * (b * Real.cos φ + B * (Real.sin φ ^ 2 + Real.cos φ ^ 2)) := by ring
      rw [Real.sin_sq_add_cos_sq, mul_one] at h1; exact h1
    rw [hnum]; field_simp [hadd_pos.ne', hsub_pos.ne', hx_pos.ne', hd.ne']; nlinarith [hprod]
  have hint : IntervalIntegrable (fun φ => 1 / (b * Real.cos φ + B)) volume 0 (Real.pi / 2) :=
    (ContinuousOn.div continuousOn_const (by fun_prop : Continuous fun φ => b * Real.cos φ + B).continuousOn
      fun φ hφ => (hden_pos φ (by rwa [uIcc_of_le (by positivity)])).ne').intervalIntegrable_of_Icc (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show H 0 = 0 by simp [H, U, V, div_self (by linarith : b + B ≠ 0)],
    sub_zero, show H (Real.pi / 2) = Real.log ((b + x) / (b - x)) / (2 * x) by simp [H, U, V]]

/-- Exact elementary integral `∫_0^b log |x² - t²| dt = (b - x) log (b - x) + (b + x) log (b + x) - 2 b`. -/
theorem integral_log_abs_sub_sq (b x : ℝ) :
    ∫ t in (0 : ℝ)..b, Real.log |x ^ 2 - t ^ 2| =
      (b - x) * Real.log (b - x) + (b + x) * Real.log (b + x) - 2 * b := by
  have hae1 : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton x
  have hae2 : ∀ᵐ t ∂volume, t ≠ -x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton (-x)
  have hsplit : (∫ t in (0 : ℝ)..b, Real.log |x ^ 2 - t ^ 2|) =
      ∫ t in (0 : ℝ)..b, (Real.log (x - t) + Real.log (x + t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae1, hae2] with t h1 h2 _
    have hfac : |x ^ 2 - t ^ 2| = |x - t| * |x + t| := by rw [← abs_mul]; congr 1; ring
    rw [hfac, Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr h1.symm))
      (abs_ne_zero.mpr fun h => h2 (by linarith)), Real.log_abs, Real.log_abs]
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.log (x - t)) volume 0 b := by
    simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := x - b) (b := x - 0)).comp_sub_left x |>.symm
  have hi2 : IntervalIntegrable (fun t : ℝ => Real.log (x + t)) volume 0 b := by
    simpa [add_comm] using
      (intervalIntegral.intervalIntegrable_log' (a := 0 + x) (b := b + x)).comp_add_right x
  rw [hsplit, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_comp_sub_left Real.log x,
    intervalIntegral.integral_comp_add_left Real.log x, integral_log, integral_log,
    show x - b = -(b - x) by ring, show x + b = b + x by ring, Real.log_neg_eq_log, add_zero, sub_zero]
  ring

/-! ### Section 2: Poisson Kernel Fourier Expansion and Logarithmic Integrals -/

lemma one_add_two_mul_cos_add_sq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (α : ℝ) :
    0 < 1 + 2 * q * Real.cos α + q ^ 2 := by
  have h := one_sub_two_mul_cos_add_sq_pos hq0 hq1 (α - Real.pi)
  rwa [Real.cos_sub_pi, mul_neg, sub_neg_eq_add] at h

lemma continuous_poissonKernelNeg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Continuous (poissonKernelNeg q) :=
  continuous_const.div (by fun_prop) fun α => (one_add_two_mul_cos_add_sq_pos hq0 hq1 α).ne'

/-- Exact Fourier cosine expansion of `poissonKernelNeg q α - 1` for `0 ≤ q < 1`. -/
theorem hasSum_poissonKernelNeg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (α : ℝ) :
    HasSum (fun k : ℕ => 2 * (-q) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α))
      (poissonKernelNeg q α - 1) := by
  let w : ℂ := ((-q : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hw : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hq0,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq1
  have hgeom : HasSum (fun k : ℕ => (2 : ℂ) * w ^ (k + 1)) ((2 : ℂ) * (w * (1 - w)⁻¹)) :=
    (((hasSum_geometric_of_norm_lt_one hw).mul_left w).mul_left (2 : ℂ)).congr_fun fun k => by rw [pow_succ']
  have hre := hgeom.map Complex.reCLM Complex.reCLM.continuous
  have hre_w : w.re = -q * Real.cos α := by simp [w, Complex.exp_ofReal_mul_I_re]
  have him_w : w.im = -q * Real.sin α := by simp [w, Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : Complex.normSq (1 - w) = 1 + 2 * q * Real.cos α + q ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre_w, him_w]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hrhs : Complex.reCLM ((2 : ℂ) * (w * (1 - w)⁻¹)) = poissonKernelNeg q α - 1 := by
    change ((2 : ℂ) * (w * (1 - w)⁻¹)).re = poissonKernelNeg q α - 1
    rw [Complex.mul_re, Complex.mul_re, Complex.inv_re, Complex.inv_im, hnorm_sq]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, hre_w, him_w, zero_mul, sub_zero, zero_sub, neg_neg]
    unfold poissonKernelNeg; field_simp [(one_add_two_mul_cos_add_sq_pos hq0 hq1 α).ne']
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hterm : (Complex.reCLM ∘ fun k : ℕ => (2 : ℂ) * w ^ (k + 1)) =
      fun k : ℕ => 2 * (-q) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α) := by
    funext k; change ((2 : ℂ) * w ^ (k + 1)).re = _
    have hwpow : w ^ (k + 1) = (((-q) ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
      simp only [w, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [hwpow, ← Complex.ofReal_ofNat, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rwa [hrhs, hterm] at hre

private lemma integral_cos_mul_cos_sub (j n : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos ((j : ℝ) * α) * Real.cos ((n : ℝ) * (α - β)) =
      if j = n then Real.pi * Real.cos ((n : ℝ) * β) else 0 := by
  have hrew : ∀ α : ℝ, Real.cos ((j : ℝ) * α) * Real.cos ((n : ℝ) * (α - β)) =
      (1 / 2 : ℝ) * Real.cos ((((j : ℤ) + n : ℤ) : ℝ) * α + (-(n : ℝ) * β)) +
      (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - n : ℤ) : ℝ) * α + ((n : ℝ) * β)) := fun α => by
    rw [show (((j : ℤ) + n : ℤ) : ℝ) * α + (-(n : ℝ) * β) = (j : ℝ) * α + (n : ℝ) * (α - β) by push_cast; ring,
      show (((j : ℤ) - n : ℤ) : ℝ) * α + ((n : ℝ) * β) = (j : ℝ) * α - (n : ℝ) * (α - β) by push_cast; ring,
      Real.cos_add, Real.cos_sub]; ring
  simp_rw [hrew]
  have hi : ∀ (m : ℤ) (c : ℝ), IntervalIntegrable (fun α => (1 / 2 : ℝ) * Real.cos ((m : ℝ) * α + c))
      volume (-Real.pi) Real.pi := fun m c =>
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul_add (m := (j : ℤ) + n) (by omega)]
  by_cases hjn : j = n
  · subst hjn; simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  · simp only [hjn, ↓reduceIte]; rw [integral_cos_int_mul_add (m := (j : ℤ) - n) (by omega)]; ring

private lemma integral_tsum_circle_of_geom (F : ℕ → ℝ → ℝ) {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcont : ∀ k, Continuous (F k)) (hbdd : ∀ k α, |F k α| ≤ C * r ^ (k + 1)) :
    (∫ α in -Real.pi..Real.pi, ∑' k : ℕ, F k α) = ∑' k : ℕ, ∫ α in -Real.pi..Real.pi, F k α := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  have hF_int : ∀ k, Integrable (F k) (volume.restrict (Ioc (-Real.pi) Real.pi)) := fun k =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp ((hcont k).intervalIntegrable _ _)
  have hgeom : Summable (fun k : ℕ => r ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hF_norm : Summable (fun k : ℕ => ∫ α in Ioc (-Real.pi) Real.pi, ‖F k α‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hgeom.mul_right (C * (2 * Real.pi)))
    calc ∫ α in Ioc (-Real.pi) Real.pi, ‖F k α‖
        ≤ ∫ _ in Ioc (-Real.pi) Real.pi, C * r ^ (k + 1) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_of_all _ fun α => by
              dsimp only; rw [Real.norm_eq_abs]; exact hbdd k α)
      _ = r ^ (k + 1) * (C * (2 * Real.pi)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_norm).tsum_eq]
  congr 1; funext k; rw [intervalIntegral.integral_of_le hpi]

private lemma tendsto_integral_mul_abelLogKernel {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) :
    Tendsto (fun n : ℕ => ∫ α in -Real.pi..Real.pi,
        g α * abelLogKernel (1 - 1 / ((n : ℝ) + 2)) (α - β))
      atTop (𝓝 (∫ α in -Real.pi..Real.pi, g α * logSineKernel (α - β))) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_half : ∀ n, (1 / 2 : ℝ) ≤ rn n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [rn]; linarith
  have hrn_lt : ∀ n, rn n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rn]; linarith
  have hsin_ae : ∀ᵐ α ∂volume, Real.sin ((α - β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero β] with α hα
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]; exact neg_ne_zero.mpr hα
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max M0 0
  simp_rw [intervalIntegral.integral_of_le hpi]
  refine tendsto_integral_of_dominated_convergence (fun α => M * (|logSineKernel (β - α)| + Real.log 5)) ?_ ?_ ?_ ?_
  · intro n
    exact (hg.mul ((continuous_abelLogKernel (by linarith [hrn_half n]) (hrn_lt n)).comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable
  · change IntegrableOn (fun α => M * (|logSineKernel (β - α)| + Real.log 5)) (Ioc (-Real.pi) Real.pi) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    exact ((intervalIntegrable_logSineKernel β (-Real.pi) Real.pi).abs.add intervalIntegrable_const).const_mul M
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hsin_ae] with α hα hsin
    rw [Real.norm_eq_abs, abs_mul]
    have hg0 : |g α| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 α (Ioc_subset_Icc_self hα)
    have hsym : logSineKernel (α - β) = logSineKernel (β - α) := by
      simp only [logSineKernel]; rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    have habs := abs_abelLogKernel_le (hrn_half n) (hrn_lt n) hsin; rw [hsym] at habs
    exact mul_le_mul (hg0.trans (le_max_left _ _)) habs (abs_nonneg _) (le_max_right _ _)
  · filter_upwards [ae_restrict_of_ae hsin_ae] with α hsin
    exact tendsto_const_nhds.mul (tendsto_abelLogKernel hsin)

lemma integral_poissonKernelNeg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ α in -Real.pi..Real.pi, poissonKernelNeg q α = 2 * Real.pi := by
  suffices h : ∫ α in -Real.pi..Real.pi, (poissonKernelNeg q α - 1) = 0 by
    rw [intervalIntegral.integral_sub ((continuous_poissonKernelNeg hq0 hq1).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  simp_rw [fun α => (hasSum_poissonKernelNeg hq0 hq1 α).tsum_eq.symm]
  rw [integral_tsum_circle_of_geom (fun k α => 2 * (-q) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α))
    (C := 2) hq0 hq1
    (fun k => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (fun k α => by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))]
  have hzero : ∀ k : ℕ, ∫ α in -Real.pi..Real.pi, 2 * (-q) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α) = 0 := fun k => by
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_cos_int_mul_add (m := ((k + 1 : ℕ) : ℤ)) (by omega) 0
    simp only [Int.cast_natCast, add_zero] at h0; rw [h0, mul_zero]
  simp only [hzero, tsum_zero]

lemma integral_poissonKernelNeg_mul_cos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, poissonKernelNeg q α * Real.cos ((n : ℝ) * (α - β)) =
      2 * Real.pi * (-q) ^ n * Real.cos ((n : ℝ) * β) := by
  have h0 : ∫ α in -Real.pi..Real.pi, Real.cos ((n : ℝ) * (α - β)) = 0 := by
    refine Eq.trans ?_ (integral_cos_int_mul_add (m := (n : ℤ)) (by omega) (-(n : ℝ) * β))
    congr 1; funext α; congr 1; push_cast; ring
  have hsub : (∫ α in -Real.pi..Real.pi, poissonKernelNeg q α * Real.cos ((n : ℝ) * (α - β))) =
      ∫ α in -Real.pi..Real.pi, (poissonKernelNeg q α - 1) * Real.cos ((n : ℝ) * (α - β)) := by
    have hi1 : IntervalIntegrable (fun α => poissonKernelNeg q α * Real.cos ((n : ℝ) * (α - β))) volume (-Real.pi) Real.pi :=
      ((continuous_poissonKernelNeg hq0 hq1).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun α => Real.cos ((n : ℝ) * (α - β))) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    rw [show (fun α => (poissonKernelNeg q α - 1) * Real.cos ((n : ℝ) * (α - β))) =
        fun α => poissonKernelNeg q α * Real.cos ((n : ℝ) * (α - β)) - Real.cos ((n : ℝ) * (α - β))
        from funext fun _ => by ring, intervalIntegral.integral_sub hi1 hi2, h0, sub_zero]
  rw [hsub]
  simp_rw [fun α => show (poissonKernelNeg q α - 1) * Real.cos ((n : ℝ) * (α - β)) =
      ∑' k : ℕ, 2 * (-q) ^ (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * α) * Real.cos ((n : ℝ) * (α - β))) by
    rw [← (hasSum_poissonKernelNeg hq0 hq1 α).tsum_eq, ← tsum_mul_right]; congr 1; funext k; ring]
  rw [integral_tsum_circle_of_geom
    (fun k α => 2 * (-q) ^ (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * α) * Real.cos ((n : ℝ) * (α - β))))
    (C := 2) hq0 hq1
    (fun k => continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
    (fun k α => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * q ^ (k + 1) * (|Real.cos (((k + 1 : ℕ) : ℝ) * α)| * |Real.cos ((n : ℝ) * (α - β))|)
          ≤ 2 * q ^ (k + 1) * (1 * 1) := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
        _ = 2 * q ^ (k + 1) := by ring)]
  have hterm : ∀ k : ℕ, (∫ α in -Real.pi..Real.pi,
      2 * (-q) ^ (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * α) * Real.cos ((n : ℝ) * (α - β)))) =
      if k = n - 1 then 2 * Real.pi * (-q) ^ n * Real.cos ((n : ℝ) * β) else 0 := fun k => by
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_sub (k + 1) n (by omega) hn β]
    by_cases hk : k = n - 1
    · have hk1 : k + 1 = n := by omega
      rw [if_pos hk, if_pos hk1, hk1]; ring
    · rw [if_neg hk, if_neg (by omega), mul_zero]
  simp_rw [hterm]; rw [tsum_ite_eq]

/-- Poisson integral of the Abel-regularized log kernel on `[-π, π]`. -/
theorem integral_poissonKernelNeg_mul_abelLogKernel {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, poissonKernelNeg q α * abelLogKernel r (α - β) =
      2 * Real.pi * abelLogKernel (r * q) (β - Real.pi) := by
  have hP_bdd : ∀ α : ℝ, |poissonKernelNeg q α| ≤ (1 + q) / (1 - q) := fun α => by
    unfold poissonKernelNeg
    have h1q : 0 < 1 - q := by linarith
    have hnum_pos : 0 < 1 - q ^ 2 := by nlinarith
    rw [abs_of_pos (div_pos hnum_pos (one_add_two_mul_cos_add_sq_pos hq0 hq1 α))]
    calc (1 - q ^ 2) / (1 + 2 * q * Real.cos α + q ^ 2)
        ≤ (1 - q ^ 2) / (1 - q) ^ 2 := div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_pos h1q)
          (by nlinarith [Real.neg_one_le_cos α])
      _ = (1 + q) / (1 - q) := by field_simp [h1q.ne']; ring
  have hP_pos : 0 ≤ (1 + q) / (1 - q) := div_nonneg (by linarith) (by linarith)
  simp_rw [fun α => show poissonKernelNeg q α * abelLogKernel r (α - β) =
      ∑' k : ℕ, -(r ^ (k + 1) / (k + 1 : ℝ)) * (poissonKernelNeg q α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))) by
    rw [← (hasSum_abelLogKernel hr0 hr1 (α - β)).tsum_eq, ← tsum_mul_left]; congr 1; funext k; ring]
  rw [integral_tsum_circle_of_geom
    (fun k α => -(r ^ (k + 1) / (k + 1 : ℝ)) * (poissonKernelNeg q α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))))
    (C := (1 + q) / (1 - q)) hr0 hr1
    (fun k => continuous_const.mul ((continuous_poissonKernelNeg hq0 hq1).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
    (fun k α => by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      have hdiv : r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ (k + 1) := div_le_self (pow_nonneg hr0 _) (by linarith)
      calc r ^ (k + 1) / (k + 1 : ℝ) * (|poissonKernelNeg q α| * |Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))|)
          ≤ r ^ (k + 1) * (((1 + q) / (1 - q)) * 1) := by gcongr; exact hP_bdd α; exact Real.abs_cos_le_one _
        _ = (1 + q) / (1 - q) * r ^ (k + 1) := by ring)]
  have hterm : ∀ k : ℕ, (∫ α in -Real.pi..Real.pi,
      -(r ^ (k + 1) / (k + 1 : ℝ)) * (poissonKernelNeg q α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β)))) =
      2 * Real.pi * (-((r * q) ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (β - Real.pi))) := fun k => by
    rw [intervalIntegral.integral_const_mul, integral_poissonKernelNeg_mul_cos hq0 hq1 (k + 1) (by omega) β]
    have hcos_pi : Real.cos (((k + 1 : ℕ) : ℝ) * (β - Real.pi)) =
        (-1 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * β) := by
      rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
    rw [hcos_pi, mul_pow, show (-q) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * q ^ (k + 1) by rw [← mul_pow]; ring]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, (hasSum_abelLogKernel (mul_nonneg hr0 hq0) (by nlinarith) (β - Real.pi)).tsum_eq]

/-- Poisson integral of the singular circular log kernel on `[-π, π]`. -/
theorem integral_poissonKernelNeg_mul_logSineKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, poissonKernelNeg q α * logSineKernel (α - β) =
      2 * Real.pi * abelLogKernel q (β - Real.pi) := by
  have hlhs := tendsto_integral_mul_abelLogKernel (continuous_poissonKernelNeg hq0 hq1) β
  have heq : ∀ n : ℕ, (∫ α in -Real.pi..Real.pi,
      poissonKernelNeg q α * abelLogKernel (1 - 1 / ((n : ℝ) + 2)) (α - β)) =
      2 * Real.pi * abelLogKernel ((1 - 1 / ((n : ℝ) + 2)) * q) (β - Real.pi) := fun n =>
    integral_poissonKernelNeg_mul_abelLogKernel hq0 hq1
      (by have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith)
      (sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))) β
  simp_rw [heq] at hlhs
  have hrhs : Tendsto (fun n : ℕ => 2 * Real.pi * abelLogKernel ((1 - 1 / ((n : ℝ) + 2)) * q) (β - Real.pi))
      atTop (𝓝 (2 * Real.pi * abelLogKernel q (β - Real.pi))) := by
    have hr : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * q) atTop (𝓝 q) := by
      simpa using tendsto_one_sub_inv_add_two.mul_const q
    have harg : Tendsto (fun n : ℕ => 1 - 2 * ((1 - 1 / ((n : ℝ) + 2)) * q) * Real.cos (β - Real.pi) +
        ((1 - 1 / ((n : ℝ) + 2)) * q) ^ 2) atTop (𝓝 (1 - 2 * q * Real.cos (β - Real.pi) + q ^ 2)) :=
      (tendsto_const_nhds.sub ((hr.const_mul 2).mul_const _)).add (hr.pow 2)
    have hlog := (Real.continuousAt_log (one_sub_two_mul_cos_add_sq_pos hq0 hq1 (β - Real.pi)).ne').tendsto.comp harg
    simpa [abelLogKernel] using (hlog.const_mul (1 / 2 : ℝ)).const_mul (2 * Real.pi)
  exact tendsto_nhds_unique hlhs hrhs

lemma integral_abelLogKernel_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, abelLogKernel r (α - β) = 0 := by
  have h := integral_poissonKernelNeg_mul_abelLogKernel le_rfl zero_lt_one hr0 hr1 β
  have hP0 : ∀ α, poissonKernelNeg 0 α = 1 := fun α => by simp [poissonKernelNeg]
  have hA0 : abelLogKernel (r * 0) (β - Real.pi) = 0 := by simp [abelLogKernel]
  simp_rw [hP0, one_mul, hA0, mul_zero] at h; exact h

lemma integral_logSineKernel_zero (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, logSineKernel (α - β) = 0 := by
  have h := integral_poissonKernelNeg_mul_logSineKernel le_rfl zero_lt_one β
  have hP0 : ∀ α, poissonKernelNeg 0 α = 1 := fun α => by simp [poissonKernelNeg]
  have hA0 : abelLogKernel 0 (β - Real.pi) = 0 := by simp [abelLogKernel]
  simp_rw [hP0, one_mul, hA0, mul_zero] at h; exact h

lemma integral_cos_mul_abelLogKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos α * abelLogKernel r (α - β) = -Real.pi * r * Real.cos β := by
  simp_rw [fun α => show Real.cos α * abelLogKernel r (α - β) =
      ∑' k : ℕ, -(r ^ (k + 1) / (k + 1 : ℝ)) * (Real.cos α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))) by
    rw [← (hasSum_abelLogKernel hr0 hr1 (α - β)).tsum_eq, ← tsum_mul_left]; congr 1; funext k; ring]
  rw [integral_tsum_circle_of_geom
    (fun k α => -(r ^ (k + 1) / (k + 1 : ℝ)) * (Real.cos α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))))
    (C := 1) hr0 hr1
    (fun k => continuous_const.mul (Real.continuous_cos.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
    (fun k α => by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      have hdiv : r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ (k + 1) := div_le_self (pow_nonneg hr0 _) (by linarith)
      calc r ^ (k + 1) / (k + 1 : ℝ) * (|Real.cos α| * |Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))|)
          ≤ r ^ (k + 1) * (1 * 1) := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _
        _ = 1 * r ^ (k + 1) := by ring)]
  have hterm : ∀ k : ℕ, (∫ α in -Real.pi..Real.pi,
      -(r ^ (k + 1) / (k + 1 : ℝ)) * (Real.cos α * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β)))) =
      if k = 0 then -Real.pi * r * Real.cos β else 0 := fun k => by
    rw [intervalIntegral.integral_const_mul]
    have hc := integral_cos_mul_cos_sub 1 (k + 1) le_rfl (by omega) β
    simp only [Nat.cast_one, one_mul] at hc; rw [hc]
    by_cases hk : k = 0
    · subst hk; simp; ring
    · rw [if_neg hk, if_neg (by omega), mul_zero]
  simp_rw [hterm]; rw [tsum_ite_eq]

lemma integral_cos_mul_logSineKernel (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos α * logSineKernel (α - β) = -Real.pi * Real.cos β := by
  have hlhs := tendsto_integral_mul_abelLogKernel Real.continuous_cos β
  have heq : ∀ n : ℕ, (∫ α in -Real.pi..Real.pi,
      Real.cos α * abelLogKernel (1 - 1 / ((n : ℝ) + 2)) (α - β)) =
      -Real.pi * (1 - 1 / ((n : ℝ) + 2)) * Real.cos β := fun n =>
    integral_cos_mul_abelLogKernel
      (by have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith)
      (sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))) β
  simp_rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs (by simpa using (tendsto_one_sub_inv_add_two.const_mul (-Real.pi)).mul_const (Real.cos β))


end EverythingIsALie.YangMills2D
