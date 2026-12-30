/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftTorusSobolev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Continuous-Time Simple Random Walk Heat Kernel `rw1D` on `ℤ`

Defines the 1D continuous-time simple random walk kernel `rw1D t n = e^{-2t} I_n(2t)` on `ℤ`
via its nonnegative Poisson jump series and proves its exact analytic identities:

1. `rw1D_nonneg`, `summable_rw1D`, `tsum_rw1D`: `0 ≤ rw1D t n` and `∑'_{n : ℤ} rw1D t n = 1`.
2. `tsum_exp_mul_rw1D`: exact exponential moment `∑'_{n : ℤ} e^{λ n} rw1D t n = e^{2t (cosh λ - 1)}`.
3. `tsum_rw1D_mul_cexp`: exact Fourier series `∑'_{n : ℤ} rw1D t n * e^{i n θ} = e^{-4t sin²(θ/2)}`.
4. `rw1D_eq_integral`: `rw1D t n = (1 / (2π)) ∫_{(-π, π)} e^{-4t sin²(θ/2)} cos(n θ) dθ`.
5. `rw1D_le_one`, `rw1D_zero_le_inv_two_sqrt`, `rw1D_le_rw1D_zero`:
   `rw1D t n ≤ rw1D t 0 ≤ min 1 (1 / (2 √t))`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

noncomputable section

/-- 1D continuous-time simple random walk transition kernel `e^{-2t} I_n(2t)` on `ℤ`,
defined via the nonnegative Poisson jump series over `(a, b) ∈ ℕ × ℕ` with `a - b = n`. -/
def rw1D (t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-2 * t) *
    ∑' p : { ab : ℕ × ℕ // (ab.1 : ℤ) - (ab.2 : ℤ) = n },
      (t ^ p.1.1 / (p.1.1.factorial : ℝ)) * (t ^ p.1.2 / (p.1.2.factorial : ℝ))

lemma rw1D_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : 0 ≤ rw1D t n :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)

private lemma summable_pow_div_fact_real (x : ℝ) :
    Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
  have h := NormedSpace.expSeries_div_summable (𝔸 := ℝ) x
  simpa only [div_eq_mul_inv] using h

private lemma tsum_pow_div_fact_real (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma tsum_pow_div_fact_complex (z : ℂ) :
    (∑' k : ℕ, z ^ k / (k.factorial : ℂ)) = Complex.exp z := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma summable_rw1D_prod {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    Summable (fun ab : ℕ × ℕ =>
      Real.exp (-2 * t) * (((t * Real.exp lam) ^ ab.1 / (ab.1.factorial : ℝ)) *
        ((t * Real.exp (-lam)) ^ ab.2 / (ab.2.factorial : ℝ)))) :=
  ((summable_pow_div_fact_real (t * Real.exp lam)).mul_of_nonneg
    (summable_pow_div_fact_real (t * Real.exp (-lam)))
    (fun _ => by positivity) (fun _ => by positivity)).mul_left _

/-- Exact exponential moment of `rw1D t`: `∑'_{n : ℤ} e^{lam * n} rw1D t n = e^{2t (cosh lam - 1)}`. -/
theorem tsum_exp_mul_rw1D {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    Summable (fun n : ℤ => Real.exp (lam * (n : ℝ)) * rw1D t n) ∧
    (∑' n : ℤ, Real.exp (lam * (n : ℝ)) * rw1D t n) = Real.exp (2 * t * (Real.cosh lam - 1)) := by
  let g : ℕ × ℕ → ℝ := fun ab =>
    Real.exp (-2 * t) * (((t * Real.exp lam) ^ ab.1 / (ab.1.factorial : ℝ)) *
      ((t * Real.exp (-lam)) ^ ab.2 / (ab.2.factorial : ℝ)))
  have hSumG : Summable g := summable_rw1D_prod ht lam
  have hTotal : (∑' ab : ℕ × ℕ, g ab) = Real.exp (2 * t * (Real.cosh lam - 1)) := by
    dsimp only [g]; rw [tsum_mul_left]
    have hProd : (∑' ab : ℕ × ℕ, ((t * Real.exp lam) ^ ab.1 / (ab.1.factorial : ℝ)) *
          ((t * Real.exp (-lam)) ^ ab.2 / (ab.2.factorial : ℝ))) =
        (∑' a : ℕ, (t * Real.exp lam) ^ a / (a.factorial : ℝ)) *
          (∑' b : ℕ, (t * Real.exp (-lam)) ^ b / (b.factorial : ℝ)) :=
      (tsum_mul_tsum_of_summable_norm
        ((summable_pow_div_fact_real _).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)
        ((summable_pow_div_fact_real _).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)).symm
    rw [hProd, tsum_pow_div_fact_real, tsum_pow_div_fact_real, ← Real.exp_add, ← Real.exp_add,
      Real.cosh_eq]
    congr 1; ring
  let fib : ℕ × ℕ → ℤ := fun ab => (ab.1 : ℤ) - (ab.2 : ℤ)
  have hFibEq : ∀ n : ℤ, (∑' p : { ab : ℕ × ℕ // fib ab = n }, g p.1) =
      Real.exp (lam * (n : ℝ)) * rw1D t n := fun n => by
    unfold rw1D
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hn : (n : ℝ) = (p.1.1 : ℝ) - (p.1.2 : ℝ) := by
      have hp := p.2; dsimp only [fib] at hp; exact_mod_cast hp.symm
    have hExpN : Real.exp (lam * (n : ℝ)) = Real.exp lam ^ p.1.1 * Real.exp (-lam) ^ p.1.2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hn]; congr 1; ring
    dsimp only [g]
    rw [mul_pow, mul_pow, hExpN]; ring
  have hFibSum : ∀ n : ℤ, Summable (fun p : { ab : ℕ × ℕ // fib ab = n } => g p.1) := fun n =>
    hSumG.comp_injective Subtype.val_injective
  have hOuter : HasSum (fun n : ℤ => ∑' p : { ab : ℕ × ℕ // fib ab = n }, g p.1) (∑' ab : ℕ × ℕ, g ab) := by
    have h1 := (Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hSumG.hasSum
    exact h1.sigma fun n => (hFibSum n).hasSum
  have hOuter' : HasSum (fun n : ℤ => Real.exp (lam * (n : ℝ)) * rw1D t n) (Real.exp (2 * t * (Real.cosh lam - 1))) := by
    rw [← hTotal]; exact hOuter.congr_fun fun n => (hFibEq n).symm
  exact ⟨hOuter'.summable, hOuter'.tsum_eq⟩

lemma summable_rw1D {t : ℝ} (ht : 0 ≤ t) : Summable (rw1D t) := by
  simpa using (tsum_exp_mul_rw1D ht 0).1

lemma tsum_rw1D {t : ℝ} (ht : 0 ≤ t) : (∑' n : ℤ, rw1D t n) = 1 := by
  simpa using (tsum_exp_mul_rw1D ht 0).2

/-- Exact complex Fourier series of `rw1D t`: `∑'_{n : ℤ} rw1D t n * e^{i n θ} = e^{-4t sin²(θ/2)}`. -/
theorem tsum_rw1D_mul_cexp {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    (∑' n : ℤ, (rw1D t n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * θ : ℝ))) =
      (Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) := by
  let zP : ℂ := (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let zM : ℂ := (t : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
  let gC : ℕ × ℕ → ℂ := fun ab =>
    (Real.exp (-2 * t) : ℂ) * ((zP ^ ab.1 / (ab.1.factorial : ℂ)) * (zM ^ ab.2 / (ab.2.factorial : ℂ)))
  have hNormP : ‖zP‖ = t := by
    dsimp only [zP]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hNormM : ‖zM‖ = t := by
    dsimp only [zM]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSumN : Summable (fun ab : ℕ × ℕ => ‖gC ab‖) := by
    refine (summable_rw1D_prod ht 0).congr fun ab => ?_
    dsimp only [gC]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
      norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      hNormP, hNormM]
    simp
  have hSumGC : Summable gC := Summable.of_norm hSumN
  have hTotal : (∑' ab : ℕ × ℕ, gC ab) = (Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) := by
    dsimp only [gC]; rw [tsum_mul_left]
    have hProd : (∑' ab : ℕ × ℕ, (zP ^ ab.1 / (ab.1.factorial : ℂ)) * (zM ^ ab.2 / (ab.2.factorial : ℂ))) =
        (∑' a : ℕ, zP ^ a / (a.factorial : ℂ)) * (∑' b : ℕ, zM ^ b / (b.factorial : ℂ)) := by
      have hS1 : Summable (fun a : ℕ => ‖zP ^ a / (a.factorial : ℂ)‖) :=
        (summable_pow_div_fact_real t).congr fun a => by
          rw [norm_div, norm_pow, Complex.norm_natCast, hNormP]
      have hS2 : Summable (fun b : ℕ => ‖zM ^ b / (b.factorial : ℂ)‖) :=
        (summable_pow_div_fact_real t).congr fun b => by
          rw [norm_div, norm_pow, Complex.norm_natCast, hNormM]
      exact (tsum_mul_tsum_of_summable_norm hS1 hS2).symm
    rw [hProd, tsum_pow_div_fact_complex, tsum_pow_div_fact_complex, Complex.ofReal_exp,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hCos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (θ : ℂ),
        show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]
      ring
    have hHalf : 2 * Real.cos θ - 2 = -4 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hSC := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
    dsimp only [zP, zM]
    calc ((-2 * t : ℝ) : ℂ) + ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
            (t : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))))
        = ((-2 * t : ℝ) : ℂ) + (t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) +
            Complex.exp (-(Complex.I * (θ : ℂ)))) := by ring
      _ = ((-2 * t : ℝ) : ℂ) + (t : ℂ) * (2 * (Real.cos θ : ℂ)) := by rw [hCos]
      _ = ((t * (2 * Real.cos θ - 2) : ℝ) : ℂ) := by push_cast; ring
      _ = ((-4 * t * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) := by rw [hHalf]; push_cast; ring
  let fib : ℕ × ℕ → ℤ := fun ab => (ab.1 : ℤ) - (ab.2 : ℤ)
  have hFibEq : ∀ n : ℤ, (∑' p : { ab : ℕ × ℕ // fib ab = n }, gC p.1) =
      (rw1D t n : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * θ : ℝ)) := fun n => by
    unfold rw1D
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun p => ?_
    have hn : (n : ℝ) = (p.1.1 : ℝ) - (p.1.2 : ℝ) := by
      have hp := p.2; dsimp only [fib] at hp; exact_mod_cast hp.symm
    have hExpN : Complex.exp (Complex.I * ((n : ℝ) * θ : ℝ)) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ p.1.1 * Complex.exp (-(Complex.I * (θ : ℂ))) ^ p.1.2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hn]; congr 1; push_cast; ring
    dsimp only [gC, zP, zM]
    rw [mul_pow, mul_pow, hExpN]; push_cast; ring
  have hFibSum : ∀ n : ℤ, Summable (fun p : { ab : ℕ × ℕ // fib ab = n } => gC p.1) := fun n =>
    hSumGC.comp_injective Subtype.val_injective
  have hOuter : HasSum (fun n : ℤ => ∑' p : { ab : ℕ × ℕ // fib ab = n }, gC p.1) (∑' ab : ℕ × ℕ, gC ab) :=
    ((Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hSumGC.hasSum).sigma fun n => (hFibSum n).hasSum
  rw [← hTotal]; exact (hOuter.congr_fun fun n => (hFibEq n).symm).tsum_eq

/-- Exact Fourier integral representation of `rw1D t n`:
`rw1D t n = (1 / (2π)) ∫_{(-π, π)} e^{-4t sin²(θ/2)} cos(n θ) dθ`. -/
theorem rw1D_eq_integral {t : ℝ} (ht : 0 ≤ t) (m : ℤ) :
    rw1D t m = (1 / (2 * Real.pi)) *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos ((m : ℝ) * θ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  have hFin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let fC (n : ℤ) (θ : ℝ) : ℂ :=
    (rw1D t n : ℂ) * Complex.exp (Complex.I * (((n - m : ℤ) : ℝ) * θ : ℝ))
  have hMeas : ∀ n : ℤ, AEStronglyMeasurable (fC n) μ := fun n =>
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
  have hNormF : ∀ n : ℤ, ∀ θ : ℝ, ‖fC n θ‖ = rw1D t n := fun n θ => by
    dsimp only [fC]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rw1D_nonneg ht n),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hTop : (∑' n : ℤ, ∫⁻ θ, ‖fC n θ‖ₑ ∂μ) ≠ ⊤ := by
    have hEach : ∀ n : ℤ, (∫⁻ θ, ‖fC n θ‖ₑ ∂μ) = ENNReal.ofReal (2 * Real.pi * rw1D t n) := fun n => by
      have h1 : ∀ θ : ℝ, ‖fC n θ‖ₑ = ENNReal.ofReal (rw1D t n) := fun θ => by
        rw [← ofReal_norm, hNormF n θ]
      simp_rw [h1, lintegral_const, μ, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← ENNReal.ofReal_mul (rw1D_nonneg ht n), mul_comm]
    simp_rw [hEach]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (rw1D_nonneg ht n))
      ((summable_rw1D ht).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hOrth : ∀ k : ℤ, (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ))) = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := fun k => by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    by_cases hk : k = 0
    · subst hk; simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        ↓reduceIte, intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast; ring
    · rw [if_neg hk]
      let c : ℂ := Complex.I * (k : ℂ)
      have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
      have hDeriv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (θ : ℂ))) θ := fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
        exact ((h1.cexp).div_const c).congr_deriv (by field_simp [hc])
      have hInt : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume (-Real.pi) Real.pi :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
      have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
      have hFunEq : (fun θ : ℝ => Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ))) =
          fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := funext fun θ => by
        dsimp only [c]; congr 1; push_cast; ring
      rw [hFunEq, hEq, sub_eq_zero]; congr 1
      have hDiff : c * (Real.pi : ℂ) = c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [hDiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hSwap := integral_tsum hMeas hTop
  have hPt : ∀ θ : ℝ, (∑' n : ℤ, fC n θ) =
      (Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) *
        Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ))) := fun θ => by
    rw [← tsum_rw1D_mul_cexp ht θ, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp only [fC]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hC : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) *
          Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ))) =
      ((2 * Real.pi * rw1D t m : ℝ) : ℂ) := by
    simp_rw [← hPt]
    change ∫ θ, (∑' n : ℤ, fC n θ) ∂μ = _
    rw [hSwap]
    have hEach : ∀ n : ℤ, (∫ θ, fC n θ ∂μ) = if n = m then ((2 * Real.pi * rw1D t m : ℝ) : ℂ) else 0 := fun n => by
      dsimp only [fC, μ]; rw [integral_const_mul, hOrth (n - m)]
      by_cases hnm : n = m
      · subst hnm; simp only [sub_self, ↓reduceIte]; push_cast; ring
      · rw [if_neg (sub_ne_zero.mpr hnm), if_neg hnm, mul_zero]
    simp_rw [hEach, tsum_ite_eq]
  have hRe := congrArg Complex.re hC
  have hIntC : Integrable (fun θ : ℝ => (Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) *
      Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ)))) μ :=
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)))).mul
      (Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))))).integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  change (∫ θ, ((Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) *
      Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ)))) ∂μ).re = ((2 * Real.pi * rw1D t m : ℝ) : ℂ).re at hRe
  have hReEq := (Complex.reCLM.integral_comp_comm hIntC).symm
  simp only [Complex.reCLM_apply] at hReEq
  rw [hReEq, Complex.ofReal_re] at hRe
  have hRePt : (fun θ : ℝ => ((Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) : ℂ) *
      Complex.exp (-(Complex.I * ((m : ℝ) * θ : ℝ)))).re) =
      fun θ : ℝ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos ((m : ℝ) * θ) := funext fun θ => by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show -(Complex.I * ((m : ℝ) * θ : ℝ)) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hRePt] at hRe
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos ((m : ℝ) * θ)) = 2 * Real.pi * rw1D t m at hRe
  rw [hRe]; field_simp [Real.pi_ne_zero]

lemma rw1D_le_one {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : rw1D t n ≤ 1 := by
  rw [← tsum_rw1D ht]
  exact (summable_rw1D ht).le_tsum n fun _ _ => rw1D_nonneg ht _

lemma rw1D_zero_le_inv_two_sqrt {t : ℝ} (ht : 0 < t) :
    rw1D t 0 ≤ 1 / (2 * Real.sqrt t) := by
  rw [rw1D_eq_integral ht.le 0]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  set c : ℝ := 4 * t / Real.pi ^ 2
  have hc : 0 < c := by positivity
  have hPt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤ Real.exp (-c * θ ^ 2) := fun θ hθ => by
    refine Real.exp_le_exp.mpr ?_
    have hAbs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩
    have hHalf : |θ| / 2 ≤ Real.pi / 2 := by linarith
    have hJ := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) hHalf
    rw [show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by field_simp [Real.pi_ne_zero]] at hJ
    have hSinAbs : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]))]
      · rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -θ / 2 by linarith) (by linarith [hθ.1])
          rw [neg_div, Real.sin_neg] at this; linarith)]
    rw [hSinAbs] at hJ
    have hSq : (|θ| / Real.pi) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ |θ| / Real.pi by positivity]) hJ
    rw [sq_abs, div_pow, sq_abs] at hSq
    have hMul := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 4 * t)
    dsimp only [c]; linarith [show 4 * t * (θ ^ 2 / Real.pi ^ 2) = 4 * t / Real.pi ^ 2 * θ ^ 2 by ring]
  have hInt1 : IntegrableOn (fun θ : ℝ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) (Set.Ioo (-Real.pi) Real.pi) :=
    ((Real.continuous_exp.comp (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hIntG : Integrable (fun θ : ℝ => Real.exp (-c * θ ^ 2)) := integrable_exp_neg_mul_sq hc
  have hLe : (∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) ≤
      ∫ θ : ℝ, Real.exp (-c * θ ^ 2) :=
    (setIntegral_mono_on hInt1 hIntG.integrableOn measurableSet_Ioo hPt).trans
      (setIntegral_le_integral hIntG (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))
  rw [integral_gaussian c] at hLe
  have hSqrt : Real.sqrt (Real.pi / c) = Real.pi * Real.sqrt Real.pi / (2 * Real.sqrt t) := by
    have hEq : Real.pi / c = (Real.pi ^ 2 * Real.pi) / (4 * t) := by
      dsimp only [c]; field_simp [Real.pi_ne_zero, ht.ne']
    rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  rw [hSqrt] at hLe
  have hSqrtPi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  calc (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)
      ≤ (1 / (2 * Real.pi)) * (Real.pi * Real.sqrt Real.pi / (2 * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left hLe (by positivity)
    _ = Real.sqrt Real.pi / (4 * Real.sqrt t) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ 2 / (4 * Real.sqrt t) := div_le_div_of_nonneg_right hSqrtPi (by positivity)
    _ = 1 / (2 * Real.sqrt t) := by ring

lemma rw1D_le_rw1D_zero {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : rw1D t n ≤ rw1D t 0 := by
  rw [rw1D_eq_integral ht n, rw1D_eq_integral ht 0]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun θ _ => ?_
  · exact (((Real.continuous_exp.comp (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioo_subset_Icc_self
  · exact ((Real.continuous_exp.comp (continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2))).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioo_subset_Icc_self
  · exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
