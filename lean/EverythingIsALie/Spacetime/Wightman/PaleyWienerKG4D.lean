/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# 1D Paley–Wiener Engine for the 4D Klein–Gordon Kernel

Provides the reusable complex-analytic machinery for 4D massive microcausality:

1. **Entire Klein–Gordon Sinc Kernel `kgSinc`:** Defines
   `kgSinc M τ w = ∑' k, (-1)^k τ^(2k+1) (w² + M²)^k / (2k+1)! = sin(τ √(w² + M²)) / √(w² + M²)`,
   proves entireness (`differentiable_kgSinc`), exact real restriction (`kgSinc_ofReal`), and the
   exact uniform horizontal bound `‖kgSinc M τ z‖ ≤ |τ| * exp(|τ| * |z.im|)` (`norm_kgSinc_le`)
   via the algebraic inequality `|Im √(z² + M²)| ≤ |Im z|`.
2. **Cauchy Rectangle Paley–Wiener Vanishing (`kgSinc_paley_wiener_zero`):** Proves that for any
   entire `H : ℂ → ℂ` with upper-half-plane decay `‖H (u + i v)‖ ≤ C exp(-a v) / (1 + u²)` and
   `|τ| < a`, `∫ u : ℝ, kgSinc M τ u * H u = 0`.
3. **Compact-Support Integrals & 1D Laplace–Fourier Transform (`laplaceFourier`):** Proves
   entireness, upper-half-plane exponential bound, and exact integration by parts for compactly
   supported smooth functions.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open Complex MeasureTheory Filter
open scoped ENNReal Topology Interval
noncomputable section

/-! ### Section 1: Entire Kernel `kgSinc` & Uniform Imaginary Bound -/

/-- Taylor coefficient `(-1)^k τ^(2k+1) / (2k+1)!` of `sin(τ √(w² + M²)) / √(w² + M²)`. -/
def kgSincCoeff (τ : ℝ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k) * (τ : ℂ) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℂ)

/-- Entire function `kgSinc M τ w = sin(τ √(w² + M²)) / √(w² + M²)`, even in `w` and `M`. -/
def kgSinc (M τ : ℝ) (w : ℂ) : ℂ := ∑' k : ℕ, kgSincCoeff τ k * (w ^ 2 + (M : ℂ) ^ 2) ^ k

lemma summable_norm_kgSincCoeff (τ r : ℝ) : Summable fun k : ℕ => ‖kgSincCoeff τ k‖ * |r| ^ k := by
  have hexp : Summable fun k : ℕ => (|τ| ^ 2 * |r|) ^ k / (Nat.factorial k : ℝ) :=
    Real.summable_pow_div_factorial (|τ| ^ 2 * |r|)
  refine (hexp.mul_left |τ|).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hnorm : ‖kgSincCoeff τ k‖ = |τ| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
    simp [kgSincCoeff, Complex.norm_real]
  rw [hnorm]
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow : |τ| ^ (2 * k + 1) * |r| ^ k = |τ| * (|τ| ^ 2 * |r|) ^ k := by rw [pow_succ, pow_mul, mul_pow]; ring
  calc |τ| ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) * |r| ^ k
      = (|τ| * (|τ| ^ 2 * |r|) ^ k) / (Nat.factorial (2 * k + 1) : ℝ) := by rw [div_mul_eq_mul_div, hpow]
    _ ≤ (|τ| * (|τ| ^ 2 * |r|) ^ k) / (Nat.factorial k : ℝ) := div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
    _ = |τ| * ((|τ| ^ 2 * |r|) ^ k / (Nat.factorial k : ℝ)) := by ring

lemma differentiable_kgSinc (M τ : ℝ) : Differentiable ℂ (kgSinc M τ) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (kgSincCoeff τ)
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun R => p.le_radius_of_summable_norm ?_
    simpa [p, FormalMultilinearSeries.ofScalars_norm, abs_of_nonneg R.coe_nonneg] using summable_norm_kgSincCoeff τ (R : ℝ)
  have hdiff_g : Differentiable ℂ (fun ζ : ℂ => ∑' k : ℕ, kgSincCoeff τ k * ζ ^ k) := fun ζ => by
    have hana : AnalyticAt ℂ p.sum ζ := (p.hasFPowerSeriesOnBall (hrad ▸ WithTop.top_pos)).analyticAt_of_mem (by simp [hrad])
    have hfun : p.sum = fun z : ℂ => ∑' k : ℕ, kgSincCoeff τ k * z ^ k := funext fun z => by
      simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [hfun] at hana; exact hana.differentiableAt
  exact hdiff_g.comp ((differentiable_id.pow 2).add_const _)

lemma kgSinc_mul_eq_sin {M τ : ℝ} {z w : ℂ} (hw : w ^ 2 = z ^ 2 + (M : ℂ) ^ 2) :
    kgSinc M τ z * w = Complex.sin ((τ : ℂ) * w) := by
  unfold kgSinc; rw [← hw, Complex.sin_eq_tsum]
  have hs : Summable fun k : ℕ => kgSincCoeff τ k * (w ^ 2) ^ k :=
    Summable.of_norm ((summable_norm_kgSincCoeff τ (‖w ^ 2‖)).congr fun k => by
      rw [norm_mul, norm_pow, norm_pow, norm_pow, abs_of_nonneg (sq_nonneg ‖w‖)])
  rw [← tsum_mul_right]; refine tsum_congr fun k => ?_
  simp only [kgSincCoeff, pow_add, pow_mul, pow_one, mul_pow]; ring

lemma kgSinc_ofReal (M τ r : ℝ) (hω : 0 < Real.sqrt (r ^ 2 + M ^ 2)) :
    kgSinc M τ (r : ℂ) = Complex.sin ((τ * Real.sqrt (r ^ 2 + M ^ 2) : ℝ) : ℂ) / (Real.sqrt (r ^ 2 + M ^ 2) : ℂ) := by
  have hw2 : ((Real.sqrt (r ^ 2 + M ^ 2) : ℝ) : ℂ) ^ 2 = (r : ℂ) ^ 2 + (M : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hω.ne'), kgSinc_mul_eq_sin hw2, Complex.ofReal_mul]

private lemma exists_complex_sqrt (c : ℂ) : ∃ w : ℂ, w ^ 2 = c := by
  have hge1 : 0 ≤ (‖c‖ + c.re) / 2 := by linarith [neg_abs_le c.re, Complex.abs_re_le_norm c]
  have hge2 : 0 ≤ (‖c‖ - c.re) / 2 := by linarith [le_abs_self c.re, Complex.abs_re_le_norm c]
  let a : ℝ := Real.sqrt ((‖c‖ + c.re) / 2)
  let b : ℝ := if 0 ≤ c.im then Real.sqrt ((‖c‖ - c.re) / 2) else -Real.sqrt ((‖c‖ - c.re) / 2)
  refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    have ha2 : a ^ 2 = (‖c‖ + c.re) / 2 := Real.sq_sqrt hge1
    have hb2 : b ^ 2 = (‖c‖ - c.re) / 2 := by
      by_cases h : 0 ≤ c.im
      · simp only [b, h, ↓reduceIte]; exact Real.sq_sqrt hge2
      · simp only [b, h, ↓reduceIte, neg_sq]; exact Real.sq_sqrt hge2
    nlinarith
  · simp only [sq, Complex.mul_im]
    have hprod : Real.sqrt ((‖c‖ + c.re) / 2) * Real.sqrt ((‖c‖ - c.re) / 2) = |c.im| / 2 := by
      rw [← Real.sqrt_mul hge1]
      have hsq_norm : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hdiff : (‖c‖ + c.re) / 2 * ((‖c‖ - c.re) / 2) = (|c.im| / 2) ^ 2 := by rw [div_pow, sq_abs]; nlinarith
      rw [hdiff, Real.sqrt_sq (by positivity)]
    by_cases h : 0 ≤ c.im
    · simp only [b, h, ↓reduceIte, a]; rw [abs_of_nonneg h] at hprod; linarith
    · simp only [b, h, ↓reduceIte, a]; rw [abs_of_neg (not_le.mp h)] at hprod; linarith

/-- **Exact Uniform Horizontal Bound:** `‖kgSinc M τ z‖ ≤ |τ| * exp(|τ| * |z.im|)` for ALL `z ∈ ℂ`,
independent of `z.re`, via `(w.im² - z.im²)(w.im² + z.re²) + w.im² M² = 0`. -/
theorem norm_kgSinc_le (M τ : ℝ) (z : ℂ) : ‖kgSinc M τ z‖ ≤ |τ| * Real.exp (|τ| * |z.im|) := by
  obtain ⟨w, hw⟩ := exists_complex_sqrt (z ^ 2 + (M : ℂ) ^ 2)
  have him_le : |w.im| ≤ |z.im| := by
    have hre : w.re ^ 2 - w.im ^ 2 = z.re ^ 2 - z.im ^ 2 + M ^ 2 := by
      have := congr_arg Complex.re hw; simp [sq] at this; linarith
    have him : w.re * w.im = z.re * z.im := by
      have := congr_arg Complex.im hw; simp [sq] at this; linarith
    have hsq_im : w.re ^ 2 * w.im ^ 2 = z.re ^ 2 * z.im ^ 2 := by linear_combination (w.re * w.im + z.re * z.im) * him
    have hident : (w.im ^ 2 - z.im ^ 2) * (w.im ^ 2 + z.re ^ 2) + w.im ^ 2 * M ^ 2 = 0 := by
      linear_combination hsq_im - w.im ^ 2 * hre
    have hsq_le : w.im ^ 2 ≤ z.im ^ 2 := by
      by_cases hz : w.im ^ 2 + z.re ^ 2 = 0
      · have : w.im = 0 := by nlinarith [sq_nonneg w.im, sq_nonneg z.re]
        rw [this, zero_pow two_ne_zero]; exact sq_nonneg _
      · have hpos : 0 < w.im ^ 2 + z.re ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
        nlinarith [mul_nonneg (sq_nonneg w.im) (sq_nonneg M)]
    exact sq_le_sq.mp hsq_le
  by_cases hw0 : w = 0
  · have hval : kgSinc M τ z = (τ : ℂ) := by
      unfold kgSinc; rw [show z ^ 2 + (M : ℂ) ^ 2 = 0 by rw [← hw, hw0]; simp, tsum_eq_single 0]
      · simp [kgSincCoeff]
      · intro k hk; simp [zero_pow hk]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg τ) (Real.one_le_exp (by positivity))
  · have hftc : ∫ t in (0 : ℝ)..τ, Complex.cos ((t : ℂ) * w) = Complex.sin ((τ : ℂ) * w) / w := by
      have hderiv : ∀ t ∈ [[(0 : ℝ), τ]], HasDerivAt (fun s : ℝ => Complex.sin ((s : ℂ) * w) / w) (Complex.cos ((t : ℂ) * w)) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
        simpa [mul_div_cancel_right₀ _ hw0] using ((Complex.hasDerivAt_sin ((t : ℂ) * w)).comp t h1).div_const w
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_cos.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 τ)]; simp
    rw [eq_div_of_mul_eq hw0 (kgSinc_mul_eq_sin hw), ← hftc]
    have hcos_le : ∀ t ∈ [[(0 : ℝ), τ]], ‖Complex.cos ((t : ℂ) * w)‖ ≤ Real.exp (|τ| * |z.im|) := fun t ht => by
      have ht_le : |t| ≤ |τ| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have him_tw : |((t : ℂ) * w).im| ≤ |τ| * |z.im| := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul]
        exact mul_le_mul ht_le him_le (abs_nonneg _) (abs_nonneg _)
      rw [Complex.cos]
      calc ‖(Complex.exp ((t : ℂ) * w * I) + Complex.exp (-((t : ℂ) * w) * I)) / 2‖
          ≤ (‖Complex.exp ((t : ℂ) * w * I)‖ + ‖Complex.exp (-((t : ℂ) * w) * I)‖) / 2 := by
              rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ (Real.exp (|τ| * |z.im|) + Real.exp (|τ| * |z.im|)) / 2 := by
              rw [Complex.norm_exp, Complex.norm_exp, show (((t : ℂ) * w) * I).re = -((t : ℂ) * w).im by simp,
                show (-((t : ℂ) * w) * I).re = ((t : ℂ) * w).im by simp]
              exact div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr (by linarith [neg_abs_le ((t : ℂ) * w).im]))
                (Real.exp_le_exp.mpr (by linarith [le_abs_self ((t : ℂ) * w).im]))) (by norm_num)
        _ = Real.exp (|τ| * |z.im|) := by ring
    simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (C := Real.exp (|τ| * |z.im|)) (fun t ht => hcos_le t (Set.uIoc_subset_uIcc ht))

/-! ### Section 2: Cauchy Rectangle Paley–Wiener Vanishing -/

/-- **Paley–Wiener Vanishing via Cauchy Rectangle Shift:** if `H` is entire and decays as
`C * exp(-a * v) / (1 + u²)` in the upper half-plane with `|τ| < a`, then `∫ kgSinc M τ u * H u du = 0`. -/
theorem kgSinc_paley_wiener_zero {M τ a C : ℝ} (ha : |τ| < a) (hC : 0 ≤ C) {H : ℂ → ℂ}
    (hH_diff : Differentiable ℂ H)
    (hH_bound : ∀ u v : ℝ, 0 ≤ v → ‖H ((u : ℂ) + I * (v : ℂ))‖ ≤ C * Real.exp (-a * v) / (1 + u ^ 2)) :
    ∫ u : ℝ, kgSinc M τ (u : ℂ) * H (u : ℂ) = 0 := by
  let F : ℂ → ℂ := fun z => kgSinc M τ z * H z
  have hF_diff : Differentiable ℂ F := (differentiable_kgSinc M τ).mul hH_diff
  have hF_bound : ∀ u v : ℝ, 0 ≤ v → ‖F ((u : ℂ) + I * (v : ℂ))‖ ≤
      (|τ| * C) * Real.exp (-((a - |τ|) * v)) / (1 + u ^ 2) := fun u v hv => by
    have him : ((u : ℂ) + I * (v : ℂ)).im = v := by simp
    calc ‖F ((u : ℂ) + I * (v : ℂ))‖
        = ‖kgSinc M τ ((u : ℂ) + I * (v : ℂ))‖ * ‖H ((u : ℂ) + I * (v : ℂ))‖ := norm_mul _ _
      _ ≤ (|τ| * Real.exp (|τ| * |v|)) * (C * Real.exp (-a * v) / (1 + u ^ 2)) :=
            mul_le_mul (by simpa [him] using norm_kgSinc_le M τ ((u : ℂ) + I * (v : ℂ))) (hH_bound u v hv) (norm_nonneg _) (by positivity)
      _ = (|τ| * C) * Real.exp (-((a - |τ|) * v)) / (1 + u ^ 2) := by
            rw [abs_of_nonneg hv, mul_div_assoc', mul_mul_mul_comm, ← Real.exp_add]; congr 1; congr 1; congr 1; ring
  have hF_int : Integrable (fun u : ℝ => F (u : ℂ)) volume :=
    (integrable_inv_one_add_sq.const_mul (|τ| * C)).mono' (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (ae_of_all _ fun u => by simpa [div_eq_mul_inv] using hF_bound u 0 le_rfl)
  have hbot : Tendsto (fun R : ℝ => ∫ u in (-R)..R, F (u : ℂ)) atTop (𝓝 (∫ u : ℝ, F (u : ℂ))) :=
    intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id
  have htop : Tendsto (fun R : ℝ => ∫ u in (-R)..R, F ((u : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun R : ℝ => R * Real.exp (-((a - |τ|) * R))) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop (sub_pos.mpr ha) tendsto_id)).const_mul (a - |τ|)⁻¹
      simpa [pow_one, mul_assoc, inv_mul_cancel_left₀ (sub_pos.mpr ha).ne'] using h1
    refine squeeze_zero_norm' ?_ (by simpa using hdecay.const_mul (2 * |τ| * C))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hbd : ∀ u ∈ Set.uIoc (-R) R, ‖F ((u : ℂ) + (R : ℂ) * I)‖ ≤ (|τ| * C) * Real.exp (-((a - |τ|) * R)) := fun u _ => by
      rw [mul_comm (R : ℂ) I]; exact (hF_bound u R hR).trans (div_le_self (by positivity) (by nlinarith [sq_nonneg u]))
    calc ‖∫ u in (-R)..R, F ((u : ℂ) + (R : ℂ) * I)‖
        ≤ ((|τ| * C) * Real.exp (-((a - |τ|) * R))) * |R - -R| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (2 * |τ| * C) * (R * Real.exp (-((a - |τ|) * R))) := by
            rw [sub_neg_eq_add, abs_of_nonneg (show 0 ≤ R + R by linarith)]; ring
  have hside : ∀ s : ℝ → ℝ, (∀ R, 0 ≤ R → |s R| = R) →
      Tendsto (fun R : ℝ => I * ∫ v in (0 : ℝ)..R, F ((s R : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := fun s hs => by
    have hrat : Tendsto (fun R : ℝ => (|τ| * C) * (R / (1 + R ^ 2))) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => by positivity)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]; nlinarith) (by positivity))
        (by simpa using tendsto_inv_atTop_zero.const_mul (|τ| * C))
    refine squeeze_zero_norm' ?_ hrat
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ v ∈ Set.uIoc (0 : ℝ) R, ‖F ((s R : ℂ) + (v : ℂ) * I)‖ ≤ (|τ| * C) / (1 + R ^ 2) := fun v hv => by
      have hv0 : 0 ≤ v := by rw [Set.uIoc_of_le hR] at hv; exact hv.1.le
      rw [mul_comm (v : ℂ) I]
      have h1 := hF_bound (s R) v hv0
      have hsq : s R ^ 2 = R ^ 2 := by rw [← sq_abs, hs R hR]
      rw [hsq] at h1
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity))
    calc ‖∫ v in (0 : ℝ)..R, F ((s R : ℂ) + (v : ℂ) * I)‖
        ≤ ((|τ| * C) / (1 + R ^ 2)) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (|τ| * C) * (R / (1 + R ^ 2)) := by rw [sub_zero, abs_of_nonneg hR]; ring
  have hzero : ∀ R : ℝ, (∫ u in (-R)..R, F (u : ℂ)) =
      (∫ u in (-R)..R, F ((u : ℂ) + (R : ℂ) * I)) - I * (∫ v in (0 : ℝ)..R, F ((R : ℂ) + (v : ℂ) * I)) +
        I * (∫ v in (0 : ℝ)..R, F (((-R : ℝ) : ℂ) + (v : ℂ) * I)) := fun R => by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ((-R : ℝ) : ℂ) ((R : ℂ) + (R : ℂ) * I) hF_diff.differentiableOn
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
      Complex.ofReal_zero, zero_mul, smul_eq_mul] at hc
    linear_combination hc
  exact tendsto_nhds_unique hbot (by
    simp_rw [hzero]; simpa using (htop.sub (hside id fun R hR => abs_of_nonneg hR)).add (hside Neg.neg fun R hR => by rw [abs_neg, abs_of_nonneg hR]))

/-! ### Section 3: Compact-Support Integral Helpers & 1D Laplace–Fourier Transform -/

lemma integrable_of_compact_support {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {F : E → ℂ} {S : Set E}
    (hS : IsCompact S) (hF : Continuous F) (hsupp : ∀ x, F x ≠ 0 → x ∈ S) : Integrable F μ :=
  ((hF.continuousOn.integrableOn_compact hS).integrable_indicator hS.measurableSet).congr (ae_of_all _ fun x => by
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]; by_contra hne; exact hx (hsupp x (Ne.symm hne)))

lemma continuous_integral_compact_box {P E : Type*} [MetricSpace P] [ProperSpace P]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {F : P → E → ℂ} {S : Set E}
    (hS : IsCompact S) (hF : Continuous (Function.uncurry F)) (hsupp : ∀ p x, F p x ≠ 0 → x ∈ S) :
    Continuous fun p : P => ∫ x, F p x ∂μ := continuous_iff_continuousAt.mpr fun p₀ => by
  let K := Metric.closedBall p₀ 1
  have hKS : IsCompact (K ×ˢ S) := (isCompact_closedBall p₀ 1).prod hS
  have hbdd : BddAbove ((fun q : P × E => ‖F q.1 q.2‖) '' (K ×ˢ S)) := (hKS.image hF.norm).bddAbove
  let M : ℝ := max (sSup ((fun q : P × E => ‖F q.1 q.2‖) '' (K ×ˢ S))) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  refine continuousAt_of_dominated (bound := Set.indicator S (fun _ => M))
    (Eventually.of_forall fun p => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p₀ one_pos) fun p hp => ae_of_all _ fun x => by
      by_cases hx : F p x = 0
      · rw [hx, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM0) x
      · have hxS := hsupp p x hx; rw [Set.indicator_of_mem hxS]
        exact (le_csSup hbdd ⟨(p, x), ⟨hp, hxS⟩, rfl⟩).trans (le_max_left _ _))
    ((integrableOn_const (hs := hS.measure_lt_top.ne)).integrable_indicator hS.measurableSet)
    (ae_of_all _ fun x => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

lemma compact_deriv_supp {φ : ℝ → ℂ} {a b : ℝ} (hsupp : ∀ t, φ t ≠ 0 → t ∈ Set.Icc a b) :
    ∀ t, deriv φ t ≠ 0 → t ∈ Set.Icc a b := fun t ht => by
  by_contra hnot
  have hev : φ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) fun s hs => by
    by_contra hne; exact hs (hsupp s hne)
  exact ht (by rw [hev.deriv_eq]; simp)

/-- 1D complex Fourier–Laplace transform `∫ t, e^{i z t} φ(t) dt`. -/
def laplaceFourier (φ : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, Complex.exp (I * z * (t : ℂ)) * φ t

lemma differentiable_laplaceFourier {φ : ℝ → ℂ} {a b : ℝ} (hφ : Continuous φ)
    (hsupp : ∀ t : ℝ, φ t ≠ 0 → t ∈ Set.Icc a b) : Differentiable ℂ (laplaceFourier φ) := fun z₀ => by
  let R : ℝ := max |a| |b|
  have hR0 : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  have hbdd : BddAbove ((fun t : ℝ => ‖φ t‖) '' Set.Icc a b) := (isCompact_Icc.image hφ.norm).bddAbove
  let M : ℝ := max (sSup ((fun t : ℝ => ‖φ t‖) '' Set.Icc a b)) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hcont_exp : ∀ z, Continuous fun t : ℝ => Complex.exp (I * z * (t : ℂ)) * φ t := fun z =>
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hφ
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => Complex.exp (I * z * (t : ℂ)) * φ t)
    (F' := fun z t => I * (t : ℂ) * Complex.exp (I * z * (t : ℂ)) * φ t)
    (bound := Set.indicator (Set.Icc a b) (fun _ => R * Real.exp ((‖z₀‖ + 1) * R) * M))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hcont_exp z).aestronglyMeasurable)
    (integrable_of_compact_support isCompact_Icc (hcont_exp z₀) fun t ht => hsupp t (right_ne_zero_of_mul ht))
    ((((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul hφ).aestronglyMeasurable)
    (ae_of_all _ fun t z hz => by
      by_cases ht : φ t = 0
      · rw [ht, mul_zero, norm_zero]; exact Set.indicator_nonneg (fun _ _ => by positivity) t
      · have hmem := hsupp t ht
        have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hmem.2, le_abs_self b, le_max_right |a| |b|]⟩
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
          linarith [norm_sub_norm_le z z₀]
        rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (I * z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * R :=
          ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (by simp [Complex.norm_real]; exact mul_le_mul hz_norm htR (abs_nonneg _) (by positivity))
        exact mul_le_mul (mul_le_mul htR (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hR0)
          ((le_csSup hbdd ⟨t, hmem, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    ((integrableOn_const (μ := volume) (C := R * Real.exp ((‖z₀‖ + 1) * R) * M) (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc)
    (ae_of_all _ fun t z _ => by
      have h1 : HasDerivAt (fun w : ℂ => I * w * (t : ℂ)) (I * (t : ℂ)) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id z).const_mul I).mul_const (t : ℂ)
      have h2 := (h1.cexp).mul_const (φ t)
      have hmul : Complex.exp (I * z * (t : ℂ)) * (I * (t : ℂ)) * φ t = I * (t : ℂ) * Complex.exp (I * z * (t : ℂ)) * φ t := by ring
      rwa [hmul] at h2)
  exact hstep.2.differentiableAt

lemma norm_laplaceFourier_le {φ : ℝ → ℂ} {a : ℝ} (hφ : Integrable φ volume)
    (hsupp : ∀ t : ℝ, φ t ≠ 0 → a ≤ t) (u v : ℝ) (hv : 0 ≤ v) :
    ‖laplaceFourier φ ((u : ℂ) + I * (v : ℂ))‖ ≤ Real.exp (-a * v) * ∫ t : ℝ, ‖φ t‖ := by
  have hpt : ∀ t : ℝ, ‖Complex.exp (I * ((u : ℂ) + I * (v : ℂ)) * (t : ℂ)) * φ t‖ ≤ Real.exp (-a * v) * ‖φ t‖ := fun t => by
    by_cases ht : φ t = 0
    · simp [ht]
    · rw [norm_mul, Complex.norm_exp, show (I * ((u : ℂ) + I * (v : ℂ)) * (t : ℂ)).re = -v * t by simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hsupp t ht])) (norm_nonneg _)
  have hint_lhs : Integrable (fun t : ℝ => ‖Complex.exp (I * ((u : ℂ) + I * (v : ℂ)) * (t : ℂ)) * φ t‖) volume :=
    (hφ.norm.const_mul _).mono' (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mul hφ.aestronglyMeasurable).norm
      (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_lhs (hφ.norm.const_mul _) hpt).trans (integral_const_mul _ _).le)

lemma laplaceFourier_deriv {φ : ℝ → ℂ} {a b : ℝ} (hdiff : Differentiable ℝ φ)
    (hφ : Continuous φ) (hdφ : Continuous (deriv φ))
    (hsupp : ∀ t : ℝ, φ t ≠ 0 → t ∈ Set.Icc a b) (z : ℂ) :
    laplaceFourier (deriv φ) z = -I * z * laplaceFourier φ z := by
  have huv : Integrable (fun t : ℝ => Complex.exp (I * z * (t : ℂ)) * φ t) volume :=
    integrable_of_compact_support isCompact_Icc ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hφ)
      fun t ht => hsupp t (right_ne_zero_of_mul ht)
  have huv' : Integrable (fun t : ℝ => Complex.exp (I * z * (t : ℂ)) * deriv φ t) volume :=
    integrable_of_compact_support isCompact_Icc ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hdφ)
      fun t ht => compact_deriv_supp hsupp t (right_ne_zero_of_mul ht)
  have hu'v : Integrable (fun t : ℝ => (I * z * Complex.exp (I * z * (t : ℂ))) * φ t) volume :=
    (huv.const_mul (I * z)).congr (ae_of_all _ fun t => by ring)
  have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (I * z * (s : ℂ))) (I * z * Complex.exp (I * z * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => I * z * (s : ℂ)) (I * z) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * z)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h; exact h
    simpa [mul_comm] using h1.cexp
  unfold laplaceFourier
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hu t) (fun t _ => (hdiff t).hasDerivAt) huv' hu'v huv,
      show ∫ t : ℝ, (I * z * Complex.exp (I * z * (t : ℂ))) * φ t =
        I * z * ∫ t : ℝ, Complex.exp (I * z * (t : ℂ)) * φ t by rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun t => by ring)]
  ring

end
end EverythingIsALie.Spacetime.WightmanTube