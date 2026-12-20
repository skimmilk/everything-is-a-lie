/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusScaling
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries

/-!
# Periodic Heat Kernel and Heat-Kernel Regularized Green's Function on `T²`

Constructs the 1D and 2D periodic heat kernels on `T² = ℝ² / ℤ²`, proves their exact Poisson
summation mode expansions, and defines the heat-kernel regularized periodic Green's function
`unitGreenHeat`:

1. **1D and 2D periodic heat kernels (`heatKernel1D`, `heatKernel1D_eq_tsum_cos`,
   `heatKernel2D_eq_tsum_fourierBasis2D`):** exact Poisson summation via
   `Complex.tsum_exp_neg_quadratic`, positivity, periodicity, and symmetry.
2. **Heat-kernel Green's function (`unitGreenHeat`, `unitGreenHeat_eq_tsum_fourierBasis2D`,
   `tendsto_unitGreenHeat_box2D_uniform`):** exact mode expansion, uniform convergence of `box2D N`
   partial sums, nonnegativity, and monotonicity in the UV regulator `δ`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. 1D and 2D Periodic Heat Kernel via Poisson Summation -/

/-- 1D periodic heat kernel on `ℝ / ℤ`:
`K_t(u) = (4π t)^{-1/2} ∑_{n ∈ ℤ} exp(-(n - u)² / (4 t))`. -/
def heatKernel1D (t u : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * ∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / (4 * t))

theorem summable_one_div_one_add_int_sq :
    Summable (fun n : ℤ => ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left 2)
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
      push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2) hsq
    rw [mul_inv] at h1
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    simpa [Function.comp_apply, mul_comm, mul_left_comm, mul_assoc] using this
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩

theorem summable_exp_neg_sub_sq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable (fun n : ℤ => Real.exp (-((n : ℝ) - u) ^ 2 / (4 * t))) := by
  have hC : 0 < max (8 * t) (2 * u ^ 2 + 1) := lt_max_of_lt_left (by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (summable_one_div_one_add_int_sq.mul_left (max (8 * t) (2 * u ^ 2 + 1)))
  have h1 : Real.exp (-((n : ℝ) - u) ^ 2 / (4 * t)) ≤ (1 + ((n : ℝ) - u) ^ 2 / (4 * t))⁻¹ := by
    rw [show -((n : ℝ) - u) ^ 2 / (4 * t) = -(((n : ℝ) - u) ^ 2 / (4 * t)) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (((n : ℝ) - u) ^ 2 / (4 * t))])
  have h2 : (1 : ℝ) + (n : ℝ) ^ 2 ≤ max (8 * t) (2 * u ^ 2 + 1) * (1 + ((n : ℝ) - u) ^ 2 / (4 * t)) := by
    have hsq : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) - u) ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2 * u)]
    have hdiv : 2 * ((n : ℝ) - u) ^ 2 = (8 * t) * (((n : ℝ) - u) ^ 2 / (4 * t)) := by
      field_simp [ht.ne']; ring
    have h3 : (8 * t) * (((n : ℝ) - u) ^ 2 / (4 * t)) ≤
        max (8 * t) (2 * u ^ 2 + 1) * (((n : ℝ) - u) ^ 2 / (4 * t)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith [le_max_right (8 * t) (2 * u ^ 2 + 1)]
  have h3 := inv_anti₀ (by positivity : (0 : ℝ) < 1 + (n : ℝ) ^ 2) h2
  rw [mul_inv] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hC.le
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h4
  exact h1.trans (by simpa [mul_comm] using h4)

theorem summable_exp_neg_mode_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t)) := by
  refine (summable_exp_neg_sub_sq (t := (16 * Real.pi ^ 2 * t)⁻¹) (by positivity) 0).congr fun n => ?_
  congr 1; field_simp [ht.ne', Real.pi_ne_zero]; ring

theorem heatKernel1D_nonneg (t u : ℝ) : 0 ≤ heatKernel1D t u :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem heatKernel1D_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < heatKernel1D t u := by
  unfold heatKernel1D
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  exact lt_of_lt_of_le (Real.exp_pos _)
    (Summable.le_tsum (summable_exp_neg_sub_sq ht u) (0 : ℤ) fun _ _ => (Real.exp_pos _).le)

theorem heatKernel1D_periodic (t u : ℝ) (m : ℤ) : heatKernel1D t (u + m) = heatKernel1D t u := by
  unfold heatKernel1D; congr 1
  rw [← (Equiv.addRight m).tsum_eq (fun n : ℤ => Real.exp (-((n : ℝ) - (u + m)) ^ 2 / (4 * t)))]
  refine tsum_congr fun n => ?_
  have h : ((Equiv.addRight m n : ℤ) : ℝ) = (n : ℝ) + (m : ℝ) := by
    change ((n + m : ℤ) : ℝ) = _; push_cast; rfl
  rw [h]; congr 2; ring

theorem heatKernel1D_symm (t u : ℝ) : heatKernel1D t (-u) = heatKernel1D t u := by
  unfold heatKernel1D; congr 1
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => Real.exp (-((n : ℝ) - (-u)) ^ 2 / (4 * t)))]
  refine tsum_congr fun n => ?_
  congr 2; simp only [Equiv.neg_apply, Int.cast_neg]; ring

/-- Exact 1D Poisson summation identity for the periodic heat kernel `heatKernel1D`. -/
theorem heatKernel1D_eq_tsum_cos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (n : ℝ) * u) =
      heatKernel1D t u := by
  have ha_pos : (0 : ℝ) < 4 * Real.pi * t := by positivity
  have ha : (0 : ℝ) < ((4 * Real.pi * t : ℝ) : ℂ).re := by simpa using ha_pos
  have hpois := Complex.tsum_exp_neg_quadratic ha (Complex.I * (u : ℂ))
  have hsumL : Summable (fun n : ℤ =>
      Complex.exp (-↑Real.pi * ↑(4 * Real.pi * t) * (n : ℂ) ^ 2 +
        2 * ↑Real.pi * (Complex.I * (u : ℂ)) * (n : ℂ))) := by
    refine Summable.of_norm ((summable_exp_neg_mode_sq ht).congr fun n => ?_)
    rw [Complex.norm_exp]; congr 1
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pow_two]; ring
  have hsumR : Summable (fun n : ℤ =>
      Complex.exp (-↑Real.pi / ↑(4 * Real.pi * t) * ((n : ℂ) + Complex.I * (Complex.I * (u : ℂ))) ^ 2)) := by
    refine Summable.of_norm ((summable_exp_neg_sub_sq ht u).congr fun n => ?_)
    have hI : Complex.I * (Complex.I * (u : ℂ)) = -(u : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [hI, show -↑Real.pi / ↑(4 * Real.pi * t) * ((n : ℂ) + -(u : ℂ)) ^ 2 =
      ((-((n : ℝ) - u) ^ 2 / (4 * t) : ℝ) : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero, ht.ne']; ring,
      Complex.norm_exp_ofReal]
  have hre := congrArg Complex.re hpois
  have hL : (∑' n : ℤ, Complex.exp (-↑Real.pi * ↑(4 * Real.pi * t) * (n : ℂ) ^ 2 +
        2 * ↑Real.pi * (Complex.I * (u : ℂ)) * (n : ℂ))).re =
      ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (n : ℝ) * u) := by
    rw [Complex.re_tsum hsumL]
    refine tsum_congr fun n => ?_
    have h1 : -↑Real.pi * ↑(4 * Real.pi * t) * (n : ℂ) ^ 2 = ((-(2 * Real.pi * (n : ℝ)) ^ 2 * t : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : 2 * ↑Real.pi * (Complex.I * (u : ℂ)) * (n : ℂ) = ((2 * Real.pi * (n : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.exp_add, h1, h2, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  have hcpow : (1 : ℂ) / ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (((Real.sqrt (4 * Real.pi * t))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ha_pos.le,
      ← Real.sqrt_eq_rpow, one_div, ← Complex.ofReal_inv]
  have hR : (1 / ((4 * Real.pi * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-↑Real.pi / ↑(4 * Real.pi * t) *
          ((n : ℂ) + Complex.I * (Complex.I * (u : ℂ))) ^ 2)).re = heatKernel1D t u := by
    rw [hcpow, Complex.re_ofReal_mul, Complex.re_tsum hsumR]
    unfold heatKernel1D; congr 1
    refine tsum_congr fun n => ?_
    have hI : Complex.I * (Complex.I * (u : ℂ)) = -(u : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [hI, show -↑Real.pi / ↑(4 * Real.pi * t) * ((n : ℂ) + -(u : ℂ)) ^ 2 =
      ((-((n : ℝ) - u) ^ 2 / (4 * t) : ℝ) : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero, ht.ne']; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  linarith [hre]

/-- Exact 2D periodic heat-kernel mode expansion in the real orthonormal basis `fourierBasis2D`. -/
theorem heatKernel2D_eq_tsum_fourierBasis2D {t : ℝ} (ht : 0 < t) (x y : ℝ × ℝ) :
    ∑' k : ℤ × ℤ, Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * t) *
        fourierBasis2D k x * fourierBasis2D k y =
      heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2) := by
  let w : ℤ × ℤ → ℝ := fun k => Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * t)
  have hw_fac : ∀ k : ℤ × ℤ,
      w k = Real.exp (-(2 * Real.pi * (k.1 : ℝ)) ^ 2 * t) * Real.exp (-(2 * Real.pi * (k.2 : ℝ)) ^ 2 * t) := fun k => by
    dsimp [w]; rw [← Real.exp_add]; congr 1; ring
  have hw_neg : ∀ k : ℤ × ℤ, w (-k) = w k := fun k => by dsimp [w]; simp
  have hw_sum : Summable w :=
    ((summable_exp_neg_mode_sq ht).mul_of_nonneg (summable_exp_neg_mode_sq ht)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun k => (hw_fac k).symm
  have hsumF : Summable (fun k : ℤ × ℤ => w k * fourierBasis2D k x * fourierBasis2D k y) := by
    refine Summable.of_norm_bounded (hw_sum.mul_left 2) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc w k * |fourierBasis2D k x| * |fourierBasis2D k y|
        ≤ w k * Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k x) (Real.exp_pos _).le)
            (abs_fourierBasis2D_le k y) (abs_nonneg _) (by positivity)
      _ = 2 * w k := by linear_combination w k * hsq
  have hsumC : Summable (fun k : ℤ × ℤ =>
      w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))) :=
    Summable.of_norm_bounded hw_sum fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hpair : ∑' k : ℤ × ℤ, w k * fourierBasis2D k x * fourierBasis2D k y =
      ∑' k : ℤ × ℤ, w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
    have h2 : 2 * (∑' k : ℤ × ℤ, w k * fourierBasis2D k x * fourierBasis2D k y) =
        2 * (∑' k : ℤ × ℤ, w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))) := by
      rw [two_mul, two_mul]
      have hnegF : ∑' k : ℤ × ℤ, w (-k) * fourierBasis2D (-k) x * fourierBasis2D (-k) y =
          ∑' k : ℤ × ℤ, w k * fourierBasis2D k x * fourierBasis2D k y :=
        (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => w k * fourierBasis2D k x * fourierBasis2D k y)
      have hnegC : ∑' k : ℤ × ℤ, w (-k) * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) =
          ∑' k : ℤ × ℤ, w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) :=
        (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))))
      have hsumF_neg : Summable (fun k : ℤ × ℤ => w (-k) * fourierBasis2D (-k) x * fourierBasis2D (-k) y) :=
        hsumF.comp_injective neg_injective
      have hsumC_neg : Summable (fun k : ℤ × ℤ =>
          w (-k) * Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2)))) :=
        hsumC.comp_injective neg_injective
      conv_lhs => rhs; rw [← hnegF]
      conv_rhs => rhs; rw [← hnegC]
      rw [← hsumF.tsum_add hsumF_neg, ← hsumC.tsum_add hsumC_neg]
      refine tsum_congr fun k => ?_
      rw [hw_neg k, mul_assoc, mul_assoc, ← mul_add, ← mul_add, fourierBasis2D_pair_mul]
    linarith
  rw [hpair, ← heatKernel1D_eq_tsum_cos ht (x.1 - y.1), ← heatKernel1D_eq_tsum_cos ht (x.2 - y.2)]
  have hprod_c : Summable (fun k : ℤ × ℤ =>
      (Real.exp (-(2 * Real.pi * (k.1 : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (k.1 : ℝ) * (x.1 - y.1))) *
      (Real.exp (-(2 * Real.pi * (k.2 : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (k.2 : ℝ) * (x.2 - y.2)))) :=
    Summable.of_norm_bounded hw_sum fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), hw_fac]
      exact mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) (by positivity) (Real.exp_pos _).le
  have hprod_s : Summable (fun k : ℤ × ℤ =>
      (Real.exp (-(2 * Real.pi * (k.1 : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (k.1 : ℝ) * (x.1 - y.1))) *
      (Real.exp (-(2 * Real.pi * (k.2 : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (k.2 : ℝ) * (x.2 - y.2)))) :=
    Summable.of_norm_bounded hw_sum fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), hw_fac]
      exact mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) (by positivity) (Real.exp_pos _).le
  have hsin_zero : ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (n : ℝ) * (x.1 - y.1)) = 0 := by
    have hneg : ∑' n : ℤ, Real.exp (-(2 * Real.pi * ((-n : ℤ) : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * ((-n : ℤ) : ℝ) * (x.1 - y.1)) =
        ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (n : ℝ) * (x.1 - y.1)) :=
      (Equiv.neg ℤ).tsum_eq (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (n : ℝ) * (x.1 - y.1)))
    have hodd : ∑' n : ℤ, Real.exp (-(2 * Real.pi * ((-n : ℤ) : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * ((-n : ℤ) : ℝ) * (x.1 - y.1)) =
        -(∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (n : ℝ) * (x.1 - y.1))) := by
      rw [← tsum_neg]; refine tsum_congr fun n => ?_
      simp only [Int.cast_neg, mul_neg, neg_sq, neg_mul, Real.sin_neg]
    linarith
  have hsplit : (fun k : ℤ × ℤ => w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))) =
      fun k =>
        (Real.exp (-(2 * Real.pi * (k.1 : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (k.1 : ℝ) * (x.1 - y.1))) *
        (Real.exp (-(2 * Real.pi * (k.2 : ℝ)) ^ 2 * t) * Real.cos (2 * Real.pi * (k.2 : ℝ) * (x.2 - y.2))) -
        (Real.exp (-(2 * Real.pi * (k.1 : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (k.1 : ℝ) * (x.1 - y.1))) *
        (Real.exp (-(2 * Real.pi * (k.2 : ℝ)) ^ 2 * t) * Real.sin (2 * Real.pi * (k.2 : ℝ) * (x.2 - y.2))) := by
    ext k; rw [hw_fac, show 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)) =
      2 * Real.pi * (k.1 : ℝ) * (x.1 - y.1) + 2 * Real.pi * (k.2 : ℝ) * (x.2 - y.2) by ring, Real.cos_add]; ring
  rw [hsplit, hprod_c.tsum_sub hprod_s, hprod_c.tsum_prod' fun _ => hprod_c.prod_factor _,
    hprod_s.tsum_prod' fun _ => hprod_s.prod_factor _]
  simp_rw [tsum_mul_left, tsum_mul_right, hsin_zero, zero_mul, sub_zero]

/-! ### 2. Heat-Kernel Regularized Periodic Green's Function `unitGreenHeat` -/

/-- Heat-kernel regularized periodic Green's function on `T²`:
`G_{m_L, δ}(x, y) = ∫_{t > δ} exp(-m_L² t) K_t(x₁ - y₁) K_t(x₂ - y₂) dt`. -/
def unitGreenHeat (mL δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi δ, Real.exp (-(mL ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)

theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    ∫ t in Set.Ioi δ, Real.exp (-a * t) = Real.exp (-a * δ) * a⁻¹ := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := δ)
    (f := fun t => -a⁻¹ * Real.exp (-a * t)) (f' := fun t => Real.exp (-a * t)) (m := 0)
    (fun t _ => by
      have h1 : HasDerivAt (fun s => -a * s) (-a) t := by simpa using (hasDerivAt_id t).const_mul (-a)
      exact (h1.exp.const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne']))
    (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) δ)
    (by
      have ht : Tendsto (fun t => Real.exp (-a * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using ht.const_mul (-a⁻¹))
  simpa [sub_neg_eq_add, zero_add, mul_comm] using h

theorem summable_exp_neg_mul_gffEig_inv {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 < δ) :
    Summable (fun k : ℤ × ℤ => Real.exp (-δ * gffEig mL k) * (gffEig mL k)⁻¹) := by
  have h2d : Summable (fun k : ℤ × ℤ =>
      Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * δ)) :=
    ((summable_exp_neg_mode_sq hδ).mul_of_nonneg (summable_exp_neg_mode_sq hδ)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun k => by
        rw [← Real.exp_add]; congr 1; ring
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hmL k).le))
    (fun k => ?_) (h2d.mul_left (Real.exp (-δ * mL ^ 2) * (mL ^ 2)⁻¹))
  have heig : mL ^ 2 ≤ gffEig mL k := by
    unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have hexp : Real.exp (-δ * gffEig mL k) =
      Real.exp (-δ * mL ^ 2) * Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * δ) := by
    unfold gffEig; rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hinv := inv_anti₀ (sq_pos_of_pos hmL) heig
  calc Real.exp (-δ * mL ^ 2) * Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * δ) * (gffEig mL k)⁻¹
      ≤ Real.exp (-δ * mL ^ 2) * Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * δ) * (mL ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = Real.exp (-δ * mL ^ 2) * (mL ^ 2)⁻¹ * Real.exp (-((2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) * δ) := by ring

/-- Exact Fourier-mode expansion of the heat-kernel regularized Green's function for `mL > 0, δ > 0`. -/
theorem unitGreenHeat_eq_tsum_fourierBasis2D {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 < δ) (x y : ℝ × ℝ) :
    unitGreenHeat mL δ x y =
      ∑' k : ℤ × ℤ, Real.exp (-δ * gffEig mL k) * (gffEig mL k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y := by
  let F : ℤ × ℤ → ℝ → ℝ := fun k t =>
    Real.exp (-gffEig mL k * t) * fourierBasis2D k x * fourierBasis2D k y
  have hF_int : ∀ k : ℤ × ℤ, Integrable (F k) (volume.restrict (Set.Ioi δ)) := fun k =>
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (gffEig_pos hmL k)) δ).mul_const _).mul_const _
  have hF_sum : Summable (fun k : ℤ × ℤ => ∫ t in Set.Ioi δ, ‖F k t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_exp_neg_mul_gffEig_inv hmL hδ).mul_left 2)
    have hnorm : (fun t => ‖F k t‖) = fun t => |fourierBasis2D k x * fourierBasis2D k y| * Real.exp (-gffEig mL k * t) := by
      ext t; simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
    rw [hnorm, integral_const_mul, integral_Ioi_exp_neg_mul (gffEig_pos hmL k) δ]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hfb : |fourierBasis2D k x * fourierBasis2D k y| ≤ 2 := by
      rw [abs_mul]
      calc |fourierBasis2D k x| * |fourierBasis2D k y| ≤ Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul (abs_fourierBasis2D_le k x) (abs_fourierBasis2D_le k y) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 := hsq
    rw [show -gffEig mL k * δ = -δ * gffEig mL k by ring]
    exact mul_le_mul_of_nonneg_right hfb (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hmL k).le))
  have hsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm
  have hcongr : unitGreenHeat mL δ x y = ∫ t in Set.Ioi δ, ∑' k : ℤ × ℤ, F k t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans hδ ht
    rw [mul_assoc, ← heatKernel2D_eq_tsum_fourierBasis2D ht0 x y, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [F]; unfold gffEig
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 3; ring
  rw [hcongr, hsum]
  refine tsum_congr fun k => ?_
  dsimp [F]
  rw [integral_mul_const, integral_mul_const, integral_Ioi_exp_neg_mul (gffEig_pos hmL k) δ,
    show -gffEig mL k * δ = -δ * gffEig mL k by ring]

/-- Uniform convergence of `box2D N` partial sums to `unitGreenHeat mL δ x y` for `mL > 0, δ > 0`. -/
theorem tendsto_unitGreenHeat_box2D_uniform {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 < δ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y : ℝ × ℝ,
      |(∑ k ∈ box2D N, Real.exp (-δ * gffEig mL k) * (gffEig mL k)⁻¹ *
          fourierBasis2D k x * fourierBasis2D k y) - unitGreenHeat mL δ x y| < ε := by
  intro ε hε
  let g : ℤ × ℤ → ℝ := fun k => Real.exp (-δ * gffEig mL k) * (gffEig mL k)⁻¹
  have hg_sum : Summable g := summable_exp_neg_mul_gffEig_inv hmL hδ
  have hg_nn : ∀ k, 0 ≤ g k := fun k => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (gffEig_pos hmL k).le)
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hg_sum.hasSum (ε / 2) (half_pos hε)
  let N₀ : ℕ := s.sup (fun k => max k.1.natAbs k.2.natAbs)
  refine ⟨N₀, fun N hN x y => ?_⟩
  have hs_sub : s ⊆ box2D N := fun k hk => by
    have hle : max k.1.natAbs k.2.natAbs ≤ N :=
      (Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hk).trans hN
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]
    have h1 : k.1.natAbs ≤ N := (le_max_left _ _).trans hle
    have h2 : k.2.natAbs ≤ N := (le_max_right _ _).trans hle
    omega
  let f : ℤ × ℤ → ℝ := fun k => g k * fourierBasis2D k x * fourierBasis2D k y
  have hf_le : ∀ k, |f k| ≤ 2 * g k := fun k => by
    dsimp [f]; rw [abs_mul, abs_mul, abs_of_nonneg (hg_nn k)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc g k * |fourierBasis2D k x| * |fourierBasis2D k y|
        ≤ g k * Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k x) (hg_nn k))
            (abs_fourierBasis2D_le k y) (abs_nonneg _) (mul_nonneg (hg_nn k) (Real.sqrt_nonneg _))
      _ = 2 * g k := by linear_combination g k * hsq
  have hf_sum : Summable f := Summable.of_norm_bounded (hg_sum.mul_left 2) fun k => by
    simpa [Real.norm_eq_abs] using hf_le k
  rw [unitGreenHeat_eq_tsum_fourierBasis2D hmL hδ x y,
    ← hf_sum.sum_add_tsum_compl (s := box2D N), sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
  have hcomp_f : Summable (fun k : ↑(box2D N : Set (ℤ × ℤ))ᶜ => f k.1) := hf_sum.subtype _
  have hcomp_g : Summable (fun k : ↑(box2D N : Set (ℤ × ℤ))ᶜ => g k.1) := hg_sum.subtype _
  have htail_le : |∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, f k.1| ≤ 2 * ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1 := by
    calc |∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, f k.1|
        ≤ ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, |f k.1| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hcomp_f.norm
      _ ≤ ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, 2 * g k.1 :=
          hcomp_f.norm.tsum_le_tsum (fun k => hf_le k.1) (hcomp_g.mul_left 2)
      _ = 2 * ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1 := tsum_mul_left
  have hgtail : ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1 < ε / 2 := by
    have hdist := hs (box2D N) hs_sub
    rw [Real.dist_eq] at hdist
    have heq : (∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1) = (∑' k, g k) - ∑ k ∈ box2D N, g k := by
      linarith [hg_sum.sum_add_tsum_compl (s := box2D N)]
    have hnn : 0 ≤ ∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, g k.1 := tsum_nonneg fun k => hg_nn k.1
    rw [abs_sub_comm, ← heq, abs_of_nonneg hnn] at hdist
    exact hdist
  linarith

theorem unitGreenHeat_nonneg (mL δ : ℝ) (x y : ℝ × ℝ) : 0 ≤ unitGreenHeat mL δ x y :=
  setIntegral_nonneg measurableSet_Ioi fun t _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t _)) (heatKernel1D_nonneg t _)

theorem unitGreenHeat_anti_of_integrableOn {mL δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {x y : ℝ × ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-(mL ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
      (Set.Ioi δ₁) volume) :
    unitGreenHeat mL δ₂ x y ≤ unitGreenHeat mL δ₁ x y :=
  setIntegral_mono_set hint (Eventually.of_forall fun t =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t _)) (heatKernel1D_nonneg t _))
    (Eventually.of_forall fun _ ht => lt_of_le_of_lt hδ ht)

theorem continuous_unitGreenHeat {mL δ : ℝ} (hmL : 0 < mL) (hδ : 0 < δ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL δ p.1 p.2) := by
  let S : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun N p =>
    ∑ k ∈ box2D N, Real.exp (-δ * gffEig mL k) * (gffEig mL k)⁻¹ *
      fourierBasis2D k p.1 * fourierBasis2D k p.2
  have hS_cont : ∀ N, Continuous (S N) := fun N =>
    continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k).comp continuous_snd))
  have hunif : TendstoUniformly S (fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL δ p.1 p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := tendsto_unitGreenHeat_box2D_uniform hmL hδ ε hε
    filter_upwards [eventually_ge_atTop N₀] with N hN p
    rw [Real.dist_eq, abs_sub_comm]
    exact hN₀ N hN p.1 p.2
  exact hunif.continuous (Eventually.of_forall hS_cont).frequently

/-! ### 3. Torus Distance and 1D Heat-Sum Tail Bounds -/

/-- 1D periodic distance on `ℝ / ℤ`, lying in `[0, 1/2]`. -/
def torusDist1D (u : ℝ) : ℝ := |u - (round u : ℝ)|

theorem torusDist1D_nonneg (u : ℝ) : 0 ≤ torusDist1D u := abs_nonneg _
theorem torusDist1D_le_half (u : ℝ) : torusDist1D u ≤ 1 / 2 := abs_sub_round u

theorem torusDist1D_le_abs_sub (u : ℝ) (n : ℤ) : torusDist1D u ≤ |u - (n : ℝ)| := by
  unfold torusDist1D
  by_cases h : n = round u
  · subst h; exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (round u : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
    have htri : |(n : ℝ) - (round u : ℝ)| ≤ |u - (n : ℝ)| + |u - (round u : ℝ)| := by
      have h0 := abs_add_le (-(u - (n : ℝ))) (u - (round u : ℝ))
      rw [abs_neg, show -(u - (n : ℝ)) + (u - (round u : ℝ)) = (n : ℝ) - (round u : ℝ) by ring] at h0
      exact h0
    linarith [abs_sub_round u]

theorem torusDist1D_eq_abs {u : ℝ} (hu : |u| ≤ 1 / 2) : torusDist1D u = |u| := by
  refine le_antisymm (by simpa using torusDist1D_le_abs_sub u 0) ?_
  unfold torusDist1D
  by_cases h : round u = 0
  · simp [h]
  · have hge1 : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have htri : |(round u : ℝ)| ≤ |u - (round u : ℝ)| + |u| := by
      have h0 := abs_add_le (-(u - (round u : ℝ))) u
      rw [abs_neg, show -(u - (round u : ℝ)) + u = (round u : ℝ) by ring] at h0
      exact h0
    linarith

theorem abs_sub_round_add_ge (u : ℝ) {k : ℤ} (hk : k ≠ 0) :
    |(k : ℝ)| / 2 ≤ |(((round u + k : ℤ) : ℝ) - u)| := by
  have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have htri : |(k : ℝ)| ≤ |(((round u + k : ℤ) : ℝ) - u)| + |u - (round u : ℝ)| := by
    have heq : (k : ℝ) = (((round u + k : ℤ) : ℝ) - u) + (u - (round u : ℝ)) := by push_cast; ring
    rw [heq]; exact abs_add_le _ _
  linarith [abs_sub_round u]

/-- Physical torus distance on `T²_L` between rescaled unit-square points `x, y ∈ [0, 1]²`. -/
def physTorusDist (L : ℕ) (x y : ℝ × ℝ) : ℝ :=
  (L : ℝ) * Real.sqrt ((torusDist1D (x.1 - y.1)) ^ 2 + (torusDist1D (x.2 - y.2)) ^ 2)

theorem physTorusDist_nonneg (L : ℕ) (x y : ℝ × ℝ) : 0 ≤ physTorusDist L x y := by
  unfold physTorusDist; positivity

theorem physTorusDist_sq (L : ℕ) (x y : ℝ × ℝ) :
    (physTorusDist L x y) ^ 2 =
      ((L : ℝ) * torusDist1D (x.1 - y.1)) ^ 2 + ((L : ℝ) * torusDist1D (x.2 - y.2)) ^ 2 := by
  unfold physTorusDist; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem physTorusDist_pos_iff {L : ℕ} (hL : 1 ≤ L) (x y : ℝ × ℝ) :
    0 < physTorusDist L x y ↔ 0 < physTorusDist 1 x y := by
  unfold physTorusDist; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  simp [mul_pos_iff_of_pos_left hLpos]

private def nzIntEquiv : ℕ ⊕ ℕ ≃ {k : ℤ // k ≠ 0} where
  toFun := Sum.elim (fun n => ⟨(n + 1 : ℤ), by omega⟩) (fun n => ⟨-((n + 1 : ℤ)), by omega⟩)
  invFun := fun k => if 0 < k.1 then Sum.inl (k.1 - 1).toNat else Sum.inr (-k.1 - 1).toNat
  left_inv := fun s => by rcases s with n | n <;> simp
  right_inv := fun k => by
    rcases k with ⟨k, hk⟩
    dsimp only; split_ifs with h <;> ext <;> simp <;> omega

theorem tsum_exp_neg_mul_sq_ne_zero_le {a : ℝ} (ha : 0 < a) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-a * (k : ℝ) ^ 2)) ≤ Real.sqrt (Real.pi / a) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Set.Ici 0) := fun x hx y _ hxy =>
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [show (0 : ℝ) ≤ x from hx]) hxy) ha.le])
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hnat_le : ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
    have h1 := hanti.tsum_add_one_le_integral hint (fun _ _ => (Real.exp_pos _).le)
    rw [integral_gaussian_Ioi] at h1; simpa [Nat.cast_add, Nat.cast_one] using h1
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (hanti.summable_of_integrableOn_Ioi_zero hint (fun _ _ => (Real.exp_pos _).le)).comp_injective Nat.succ_injective
  have heq_sub : (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-a * (k : ℝ) ^ 2)) =
      ∑' k : {k : ℤ // k ≠ 0}, Real.exp (-a * (k.1 : ℝ) ^ 2) := by
    rw [show (∑' k : {k : ℤ // k ≠ 0}, Real.exp (-a * (k.1 : ℝ) ^ 2)) =
        ∑' k : ℤ, ({k : ℤ | k ≠ 0}).indicator (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) k from
      tsum_subtype {k : ℤ | k ≠ 0} (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2))]
    refine tsum_congr fun k => ?_; by_cases hk : k = 0 <;> simp [hk]
  have hL_eq : ∀ n : ℕ, Real.exp (-a * ((nzIntEquiv (Sum.inl n) : ℤ) : ℝ) ^ 2) =
      Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := fun n => by simp [nzIntEquiv]
  have hR_eq : ∀ n : ℕ, Real.exp (-a * ((nzIntEquiv (Sum.inr n) : ℤ) : ℝ) ^ 2) =
      Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := fun n => by
    simp only [nzIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one]; congr 2; ring
  have hL_sum : Summable (fun n : ℕ => Real.exp (-a * ((nzIntEquiv (Sum.inl n) : ℤ) : ℝ) ^ 2)) :=
    hsum_nat.congr fun n => (hL_eq n).symm
  have hR_sum : Summable (fun n : ℕ => Real.exp (-a * ((nzIntEquiv (Sum.inr n) : ℤ) : ℝ) ^ 2)) :=
    hsum_nat.congr fun n => (hR_eq n).symm
  have hsum_eq : (∑' k : {k : ℤ // k ≠ 0}, Real.exp (-a * (k.1 : ℝ) ^ 2)) =
      (∑' n : ℕ, Real.exp (-a * ((nzIntEquiv (Sum.inl n) : ℤ) : ℝ) ^ 2)) +
      (∑' n : ℕ, Real.exp (-a * ((nzIntEquiv (Sum.inr n) : ℤ) : ℝ) ^ 2)) := by
    rw [← nzIntEquiv.tsum_eq (fun k : {k : ℤ // k ≠ 0} => Real.exp (-a * (k.1 : ℝ) ^ 2))]
    exact (hL_sum.hasSum.sum hR_sum.hasSum).tsum_eq
  rw [heq_sub, hsum_eq, tsum_congr hL_eq, tsum_congr hR_eq]
  linarith

theorem heatSum1D_le {s : ℝ} (hs : 0 < s) {L : ℕ} (hL : 1 ≤ L) (u : ℝ) :
    (∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s))) ≤
      Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (4 * s)) + Real.sqrt (16 * Real.pi * s) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLsq : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hsum_n : Summable (fun n : ℤ => Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s))) :=
    (summable_exp_neg_sub_sq (t := s / (L : ℝ) ^ 2) (by positivity) u).congr fun n => by
      congr 1; field_simp [hs.ne', (by linarith : (L : ℝ) ≠ 0)]
  let r : ℤ := round u
  have hshift : (∑' n : ℤ, Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s))) =
      ∑' k : ℤ, Real.exp (-((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 / (4 * s)) := by
    rw [← (Equiv.addLeft r).tsum_eq (fun n : ℤ => Real.exp (-((L : ℝ) * ((n : ℝ) - u)) ^ 2 / (4 * s)))]
    refine tsum_congr fun k => ?_; change Real.exp (-((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 / (4 * s)) = _; rfl
  have hsum_k : Summable (fun k : ℤ => Real.exp (-((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 / (4 * s))) :=
    hsum_n.comp_injective (Equiv.addLeft r).injective
  rw [hshift, hsum_k.tsum_eq_add_tsum_ite (0 : ℤ)]
  have h0 : Real.exp (-((L : ℝ) * (((r + 0 : ℤ) : ℝ) - u)) ^ 2 / (4 * s)) =
      Real.exp (-((L : ℝ) * torusDist1D u) ^ 2 / (4 * s)) := by
    congr 2; unfold torusDist1D r; rw [add_zero, abs_sub_comm, mul_pow, mul_pow, sq_abs]
  rw [h0]; gcongr
  have hdom0 : Summable (fun k : ℤ => Real.exp (-(16 * s)⁻¹ * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_sub_sq (t := 4 * s) (by positivity) 0).congr fun k => by congr 1; field_simp [hs.ne']; ring
  have hdom_sum : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else Real.exp (-(16 * s)⁻¹ * (k : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by by_cases hk : k = 0 <;> simp [hk]) hdom0
  have hsub_sum : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else Real.exp (-((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 / (4 * s))) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by by_cases hk : k = 0 <;> simp [hk, (Real.exp_pos _).le]) hsum_k
  calc (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 / (4 * s)))
      ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-(16 * s)⁻¹ * (k : ℝ) ^ 2) := by
        refine hsub_sum.tsum_le_tsum (fun k => ?_) hdom_sum
        split_ifs with hk
        · exact le_rfl
        · apply Real.exp_le_exp.mpr
          have hge := abs_sub_round_add_ge u hk
          have hsq1 : ((k : ℝ) ^ 2) / 4 ≤ (((r + k : ℤ) : ℝ) - u) ^ 2 := by
            have h := sq_le_sq' (by linarith [abs_nonneg (k : ℝ), abs_nonneg (((r + k : ℤ) : ℝ) - u)]) hge
            rw [div_pow, sq_abs, sq_abs] at h
            have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
            rw [h4] at h; simpa [r] using h
          have hsq2 : (k : ℝ) ^ 2 / 4 ≤ ((L : ℝ) * (((r + k : ℤ) : ℝ) - u)) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg (((r + k : ℤ) : ℝ) - u)]
          rw [show -(16 * s)⁻¹ * (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 / 4) / (4 * s) by field_simp [hs.ne']; ring]
          exact div_le_div_of_nonneg_right (neg_le_neg hsq2) (by positivity)
    _ ≤ Real.sqrt (Real.pi / (16 * s)⁻¹) := tsum_exp_neg_mul_sq_ne_zero_le (by positivity)
    _ = Real.sqrt (16 * Real.pi * s) := by congr 1; field_simp [hs.ne']

end

end EverythingIsALie.Bridge.Phi42D
