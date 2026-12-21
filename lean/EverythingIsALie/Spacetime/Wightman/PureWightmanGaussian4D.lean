/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 4D Schwartz Gaussian, Convolution, and Bochner Intertwining

Constructs the 4D Schwartz Gaussian `gaussChi0(x) = exp(-‖x‖₂²/2)` with its exact strictly positive
Minkowski Fourier transform, plus Schwartz convolution `convTestFn` and Bochner intertwining
`bochner_intertwine_conv` for continuous `ℂ`-linear translation-equivariant maps `TestFn4D →ₗ[ℂ] H`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner
open MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: 4D Schwartz Gaussian and Rescaling Seminorm Bounds -/

/-- Squared Euclidean norm `x₀² + x₁² + x₂² + x₃²` on `Momentum`. -/
def eucNormSq (x : Momentum) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
private def gauss1DFn (t : ℝ) : ℝ := Real.exp (-(t ^ 2) / 2)
private lemma contDiff_gauss1DFn : ContDiff ℝ (⊤ : ℕ∞) gauss1DFn :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma iteratedDeriv_gauss1DFn_poly (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, iteratedDeriv n gauss1DFn t = P.eval t * gauss1DFn t := by
  induction n with
  | zero => exact ⟨1, fun t => by simp⟩
  | succ n ih =>
    rcases ih with ⟨P, hP⟩
    refine ⟨P.derivative - Polynomial.X * P, fun t => ?_⟩
    have hg : HasDerivAt gauss1DFn (-t * gauss1DFn t) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t :=
        (show -((2 : ℕ) * t ^ (2 - 1)) / 2 = -t by norm_num; ring) ▸ ((hasDerivAt_pow 2 t).neg).div_const 2
      have h2 : HasDerivAt gauss1DFn (gauss1DFn t * (-t)) t := h1.exp
      simpa [mul_comm] using h2
    rw [iteratedDeriv_succ, show iteratedDeriv n gauss1DFn = (fun s => P.eval s) * gauss1DFn from funext hP, ((P.hasDerivAt t).mul hg).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma pow_mul_gauss1DFn_bdd (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ m * gauss1DFn t ≤ C := by
  refine ⟨(2 : ℝ) ^ m * (m.factorial : ℝ), by positivity, fun t => ?_⟩
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  by_cases ht : |t| ≤ 1
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact (mul_le_mul ((pow_le_pow_left₀ (abs_nonneg t) ht m).trans_eq (one_pow m))
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_pos _).le zero_le_one).trans (by nlinarith)
  · push Not at ht; have htsq : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hbd : (t ^ 2 / 2) ^ m * Real.exp (-(t ^ 2 / 2)) ≤ (m.factorial : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) m)) (Real.exp_pos (-(t ^ 2 / 2))).le
      have h4 : Real.exp (t ^ 2 / 2) * (m.factorial : ℝ) * Real.exp (-(t ^ 2 / 2)) = (m.factorial : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    calc |t| ^ m * gauss1DFn t ≤ (t ^ 2) ^ m * Real.exp (-(t ^ 2 / 2)) := by
            rw [gauss1DFn, neg_div]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) htsq m) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * ((t ^ 2 / 2) ^ m * Real.exp (-(t ^ 2 / 2))) := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbd (by positivity)

private lemma one_add_pow_le_two_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ k ≤ (2 : ℝ) ^ k * (1 + r ^ k) := by
  rcases le_total 1 r with h | h
  · have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + r ≤ 2 * r) k; rw [mul_pow] at this
    nlinarith [pow_nonneg hr k, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  · have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + r ≤ 2) k
    nlinarith [pow_nonneg hr k, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]

private lemma gauss1DFn_decay (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ k * ‖iteratedFDeriv ℝ n gauss1DFn t‖ ≤ C := by
  obtain ⟨P, hP⟩ := iteratedDeriv_gauss1DFn_poly n
  have hpow (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, (1 + |t|) ^ k * (|t| ^ d * gauss1DFn t) ≤ B := by
    obtain ⟨B0, _, hB0⟩ := pow_mul_gauss1DFn_bdd d; obtain ⟨Bk, _, hBk⟩ := pow_mul_gauss1DFn_bdd (k + d)
    refine ⟨(2 : ℝ) ^ k * (B0 + Bk), by positivity, fun t => ?_⟩
    exact (mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow k (abs_nonneg t)) (mul_nonneg (pow_nonneg (abs_nonneg t) d) (Real.exp_pos _).le)).trans
      ((show (2 : ℝ) ^ k * (1 + |t| ^ k) * (|t| ^ d * gauss1DFn t) = (2 : ℝ) ^ k * (|t| ^ d * gauss1DFn t + |t| ^ (k + d) * gauss1DFn t) by rw [pow_add]; ring).le.trans
        (mul_le_mul_of_nonneg_left (add_le_add (hB0 t) (hBk t)) (by positivity)))
  choose Bs hBs_nn hBs using hpow
  refine ⟨∑ i ∈ P.support, |P.coeff i| * Bs i, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hBs_nn i), fun t => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP t, Real.norm_eq_abs, abs_mul, show |gauss1DFn t| = gauss1DFn t from abs_of_pos (Real.exp_pos _)]
  have hpe : |P.eval t| ≤ ∑ i ∈ P.support, |P.coeff i| * |t| ^ i := by
    rw [Polynomial.eval_eq_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_pow])
  calc _ ≤ (1 + |t|) ^ k * ((∑ i ∈ P.support, |P.coeff i| * |t| ^ i) * gauss1DFn t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpe (Real.exp_pos _).le) (by positivity)
    _ = ∑ i ∈ P.support, |P.coeff i| * ((1 + |t|) ^ k * (|t| ^ i * gauss1DFn t)) := by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBs i t) (abs_nonneg _)

private def gaussCoordFn (μ : Fin 4) (x : Momentum) : ℝ := gauss1DFn (x μ)
private lemma contDiff_gaussCoordFn (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (gaussCoordFn μ) :=
  contDiff_gauss1DFn.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff

private lemma norm_iteratedFDeriv_gaussCoordFn_le (μ : Fin 4) (n : ℕ) (x : Momentum) :
    ‖iteratedFDeriv ℝ n (gaussCoordFn μ) x‖ ≤ ‖iteratedFDeriv ℝ n gauss1DFn (x μ)‖ := by
  let L : Momentum →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ
  rw [show gaussCoordFn μ = gauss1DFn ∘ L from rfl, L.iteratedFDeriv_comp_right (contDiff_gauss1DFn.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v => by simpa [one_mul, L] using norm_le_pi_norm v μ
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL) (norm_nonneg _)).trans_eq (by simp [L]))

private lemma mul_weighted_decay {f g w₁ w₂ : Momentum → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hbf : ∀ n, ∃ C, 0 ≤ C ∧ ∀ x, w₁ x * ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (hbg : ∀ n, ∃ C, 0 ≤ C ∧ ∀ x, w₂ x * ‖iteratedFDeriv ℝ n g x‖ ≤ C) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, w₁ x * w₂ x * ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ C := by
  choose Bf hBf_nn hBf using hbf; choose Bg hBg_nn hBg using hbg
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Bf i * Bg (m - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBf_nn i)) (hBg_nn _), fun x => ?_⟩
  calc _ ≤ w₁ x * w₂ x * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m - i) g x‖ :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf hg x (n := m) (WithTop.coe_le_coe.mpr le_top)) (mul_nonneg (hw₁ x) (hw₂ x))
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (w₁ x * ‖iteratedFDeriv ℝ i f x‖) * (w₂ x * ‖iteratedFDeriv ℝ (m - i) g x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (hBf i x) (Nat.cast_nonneg _))
          (hBg (m - i) x) (mul_nonneg (hw₂ x) (norm_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (hBf_nn i))

private lemma gauss4DR_eq_prod (x : Momentum) :
    Real.exp (-eucNormSq x / 2) = (gaussCoordFn 0 x * gaussCoordFn 1 x) * (gaussCoordFn 2 x * gaussCoordFn 3 x) := by
  simp only [gaussCoordFn, gauss1DFn, eucNormSq, ← Real.exp_add]; congr 1; ring

private lemma gauss4DR_decay (k n : ℕ) :
    ∃ C : ℝ, ∀ x : Momentum, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : Momentum => Real.exp (-eucNormSq y / 2)) x‖ ≤ C := by
  have hcoord (μ : Fin 4) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : Momentum, (1 + |x μ|) ^ k * ‖iteratedFDeriv ℝ m (gaussCoordFn μ) x‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := gauss1DFn_decay k m
    exact ⟨C, hC, fun x => (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_gaussCoordFn_le μ m x) (by positivity)).trans (h (x μ))⟩
  have h01 := mul_weighted_decay (contDiff_gaussCoordFn 0) (contDiff_gaussCoordFn 1) (fun _ => by positivity) (fun _ => by positivity) (hcoord 0) (hcoord 1)
  have h23 := mul_weighted_decay (contDiff_gaussCoordFn 2) (contDiff_gaussCoordFn 3) (fun _ => by positivity) (fun _ => by positivity) (hcoord 2) (hcoord 3)
  obtain ⟨C, _, hC⟩ := mul_weighted_decay ((contDiff_gaussCoordFn 0).mul (contDiff_gaussCoordFn 1)) ((contDiff_gaussCoordFn 2).mul (contDiff_gaussCoordFn 3))
    (fun _ => by positivity) (fun _ => by positivity) h01 h23 n
  refine ⟨C, fun x => ?_⟩
  rw [show (fun y : Momentum => Real.exp (-eucNormSq y / 2)) = fun y => (gaussCoordFn 0 y * gaussCoordFn 1 y) * (gaussCoordFn 2 y * gaussCoordFn 3 y) from funext gauss4DR_eq_prod]
  have hxle : ‖x‖ ≤ (1 + |x 0|) * (1 + |x 1|) * ((1 + |x 2|) * (1 + |x 3|)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_; rw [Real.norm_eq_abs]
    have hge (ν : Fin 4) : (1 : ℝ) ≤ 1 + |x ν| := by linarith [abs_nonneg (x ν)]
    have h01' := one_le_mul_of_one_le_of_one_le (hge 0) (hge 1); have h23' := one_le_mul_of_one_le_of_one_le (hge 2) (hge 3)
    fin_cases μ
    · change |x 0| ≤ _; nlinarith [hge 1, h23', abs_nonneg (x 0)]
    · change |x 1| ≤ _; nlinarith [hge 0, h23', abs_nonneg (x 1)]
    · change |x 2| ≤ _; nlinarith [h01', hge 3, abs_nonneg (x 2)]
    · change |x 3| ≤ _; nlinarith [h01', hge 2, abs_nonneg (x 3)]
  exact (mul_le_mul_of_nonneg_right (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) hxle k) (norm_nonneg _)).trans (hC x)

/-- Standard 4D Schwartz Gaussian `χ₀(x) = exp(-(x₀² + x₁² + x₂² + x₃²) / 2)`. -/
def gaussChi0 : TestFn4D :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    { toFun := fun x : Momentum => Real.exp (-eucNormSq x / 2)
      smooth' := by
        rw [show (fun x : Momentum => Real.exp (-eucNormSq x / 2)) = fun x => (gaussCoordFn 0 x * gaussCoordFn 1 x) * (gaussCoordFn 2 x * gaussCoordFn 3 x) from funext gauss4DR_eq_prod]
        exact ((contDiff_gaussCoordFn 0).mul (contDiff_gaussCoordFn 1)).mul ((contDiff_gaussCoordFn 2).mul (contDiff_gaussCoordFn 3))
      decay' := gauss4DR_decay }

lemma gaussChi0_apply (x : Momentum) : gaussChi0 x = ((Real.exp (-eucNormSq x / 2) : ℝ) : ℂ) := rfl
lemma conjTestFn_gaussChi0 : conjTestFn gaussChi0 = gaussChi0 := by ext x; rw [conjTestFn_apply, gaussChi0_apply, Complex.star_def, Complex.conj_ofReal]

private lemma integral_gauss1D_phase (c : ℝ) :
    (∫ t : ℝ, ((Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (I * ((c * t : ℝ) : ℂ))) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-(c ^ 2) / 2) : ℝ) : ℂ) := by
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (show (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re by norm_num) (-c)
  have hEq : (fun t : ℝ => ((Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (I * ((c * t : ℝ) : ℂ))) =
      fun t : ℝ => ((Real.exp (-(c ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (-((1 / 2 : ℝ) : ℂ) * ((t : ℂ) + ((-c : ℝ) : ℂ) * I) ^ 2) :=
    funext fun t => by simp only [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; linear_combination (1 / 2 : ℂ) * (c : ℂ) ^ 2 * Complex.I_sq
  rw [hEq, integral_const_mul, h1,
    show ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) from by
      rw [show (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.sqrt_eq_rpow],
    Complex.ofReal_mul]; ring

/-- Exact strictly positive Minkowski Fourier transform of `gaussChi0`. -/
theorem minkFourierPos_gaussChi0 (p : Momentum) :
    minkFourierPos gaussChi0 p = (((2 * Real.pi) ^ 2 * Real.exp (-eucNormSq p / 2) : ℝ) : ℂ) := by
  unfold minkFourierPos
  let s : Fin 4 → ℝ := ![1, -1, -1, -1]
  let φ : Fin 4 → ℝ → ℂ := fun μ t => ((Real.exp (-(t ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (I * ((s μ * p μ * t : ℝ) : ℂ))
  have hprod : (fun x : Momentum => gaussChi0 x * Complex.exp (I * (minkDot p x : ℂ))) = fun x : Momentum => ∏ μ : Fin 4, φ μ (x μ) :=
    funext fun x => by simp only [gaussChi0_apply, φ, s, Fin.prod_univ_four, eucNormSq, minkDot, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp; ring
  rw [hprod, show (volume : Measure Momentum) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl, integral_fintype_prod_eq_prod]
  simp only [Fin.prod_univ_four, φ, integral_gauss1D_phase, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_mul, neg_sq]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  calc _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
          (Real.exp (-(p 0 ^ 2) / 2) * Real.exp (-(p 1 ^ 2) / 2) * Real.exp (-(p 2 ^ 2) / 2) * Real.exp (-(p 3 ^ 2) / 2)) := by ring
    _ = (2 * Real.pi) ^ 2 * Real.exp (-eucNormSq p / 2) := by rw [hsq, ← sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; unfold eucNormSq; ring

lemma norm_minkFourierPos_gaussChi0 (p : Momentum) : ‖minkFourierPos gaussChi0 p‖ = (2 * Real.pi) ^ 2 * Real.exp (-eucNormSq p / 2) := by
  rw [minkFourierPos_gaussChi0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
lemma norm_minkFourierPos_gaussChi0_pos (p : Momentum) : 0 < ‖minkFourierPos gaussChi0 p‖ := by rw [norm_minkFourierPos_gaussChi0]; positivity

/-! ### Section 2: Schwartz Convolution -/

private lemma integrable_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (h : TestFn4D) (f : SchwartzMap Momentum F) (x : Momentum) :
    Integrable (fun a : Momentum => h a • f (x - a)) volume :=
  (h.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 f)).mono'
    (h.continuous.aestronglyMeasurable.smul (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun a => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f (x - a)) (norm_nonneg _))

private lemma integrable_smul_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (h : TestFn4D) (f : SchwartzMap Momentum F) (n : ℕ) (x : Momentum) :
    Integrable (fun a : Momentum => h a • iteratedFDeriv ℝ n f (x - a)) volume :=
  (h.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 n f)).mono'
    (h.continuous.aestronglyMeasurable.smul (((f.smooth n).continuous_iteratedFDeriv le_rfl).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun a => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n (x - a)) (norm_nonneg _))

private lemma hasFDerivAt_conv_general {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (h : TestFn4D) (f : SchwartzMap Momentum F) (x₀ : Momentum) :
    HasFDerivAt (fun x : Momentum => ∫ a : Momentum, h a • f (x - a)) (∫ a : Momentum, h a • fderiv ℝ f (x₀ - a)) x₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun x => (integrable_smul_sub h f x).aestronglyMeasurable) (integrable_smul_sub h f x₀)
    (h.continuous.aestronglyMeasurable.smul (((f.smooth 1).continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun a x _ => by rw [norm_smul, ContinuousLinearMap.comp_id, ← norm_iteratedFDeriv_one]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f 1 (x - a)) (norm_nonneg _))
    (h.integrable.norm.mul_const _)
    (ae_of_all _ fun a x _ => (((f.smooth 1).differentiable one_ne_zero (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_smul (h a))

private lemma conv_contDiff_and_iteratedFDeriv (h : TestFn4D) :
    ∀ (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : SchwartzMap Momentum F),
      ContDiff ℝ n (fun x : Momentum => ∫ a : Momentum, h a • f (x - a)) ∧
      ∀ x : Momentum, iteratedFDeriv ℝ n (fun y : Momentum => ∫ a : Momentum, h a • f (y - a)) x =
        ∫ a : Momentum, h a • iteratedFDeriv ℝ n f (x - a) := by
  intro n; induction n with
  | zero =>
    intro F _ _ _ f
    refine ⟨contDiff_zero.mpr (continuous_of_dominated (bound := fun a => ‖h a‖ * SchwartzMap.seminorm ℂ 0 0 f) (fun x => (integrable_smul_sub h f x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun a => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f (x - a)) (norm_nonneg _))
      (h.integrable.norm.mul_const _) (ae_of_all _ fun a => continuous_const.smul (f.continuous.comp (continuous_id.sub continuous_const)))), fun x => ?_⟩
    let e := (continuousMultilinearCurryFin0 ℝ Momentum F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change e (∫ a : Momentum, h a • f (x - a)) = _; rw [← e.integral_comp_comm (integrable_smul_sub h f x)]
    exact integral_congr_ae (ae_of_all _ fun a => by ext m; simp [e])
  | succ n ih =>
    intro F _ _ _ f
    let df : SchwartzMap Momentum (Momentum →L[ℝ] F) := SchwartzMap.fderivCLM ℂ Momentum F f
    have hdf_eq : fderiv ℝ (fun x : Momentum => ∫ a : Momentum, h a • f (x - a)) = fun x => ∫ a : Momentum, h a • df (x - a) :=
      funext fun x => (hasFDerivAt_conv_general h f x).fderiv
    obtain ⟨hcd_df, hid_df⟩ := ih df
    refine ⟨by rw [Nat.cast_add, Nat.cast_one]; exact contDiff_succ_iff_fderiv.mpr ⟨fun x => (hasFDerivAt_conv_general h f x).differentiableAt, fun htop => absurd htop WithTop.coe_ne_top, by rw [hdf_eq]; exact hcd_df⟩, fun x => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hdf_eq, hid_df x]
    let e := (continuousMultilinearCurryRightEquiv' ℝ n Momentum F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change e (∫ a : Momentum, h a • iteratedFDeriv ℝ n df (x - a)) = _; rw [← e.integral_comp_comm (integrable_smul_iteratedFDeriv h df n x)]
    have hdf_fn : (df : Momentum → Momentum →L[ℝ] F) = fun y => fderiv ℝ f y := rfl
    exact integral_congr_ae (ae_of_all _ fun a => by ext v; simp [e, iteratedFDeriv_succ_apply_right, hdf_fn])

private lemma pow_norm_add_le (k : ℕ) (u v : Momentum) : ‖u + v‖ ^ k ≤ (2 : ℝ) ^ k * (‖u‖ ^ k + ‖v‖ ^ k) := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (show ‖u + v‖ ≤ 2 * max ‖u‖ ‖v‖ by linarith [norm_add_le u v, le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖]) k
  rw [mul_pow] at h2; refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total ‖u‖ ‖v‖ with h | h
  · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg u) k]
  · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg v) k]

/-- Convolution `(h * f)(x) = ∫ a, h(a) f(x - a)` of two 4D Schwartz test functions. -/
def convTestFn (h f : TestFn4D) : TestFn4D where
  toFun x := ∫ a : Momentum, h a • f (x - a)
  smooth' := contDiff_infty.mpr fun n => (conv_contDiff_and_iteratedFDeriv h n f).1
  decay' k n := by
    refine ⟨(2 : ℝ) ^ k * ((∫ a : Momentum, ‖h a‖) * SchwartzMap.seminorm ℂ k n f + (∫ a : Momentum, ‖a‖ ^ k * ‖h a‖) * SchwartzMap.seminorm ℂ 0 n f), fun x => ?_⟩
    rw [(conv_contDiff_and_iteratedFDeriv h n f).2 x]
    have hmaj : Integrable (fun a : Momentum => (2 : ℝ) ^ k * (‖h a‖ * SchwartzMap.seminorm ℂ k n f + (‖a‖ ^ k * ‖h a‖) * SchwartzMap.seminorm ℂ 0 n f)) volume :=
      ((h.integrable.norm.mul_const _).add ((h.integrable_pow_mul volume k).mul_const _)).const_mul _
    calc ‖x‖ ^ k * ‖∫ a : Momentum, h a • iteratedFDeriv ℝ n f (x - a)‖
        ≤ ∫ a : Momentum, ‖x‖ ^ k * (‖h a‖ * ‖iteratedFDeriv ℝ n f (x - a)‖) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun a => by simp [norm_smul]))) (by positivity)
      _ ≤ ∫ a : Momentum, (2 : ℝ) ^ k * (‖h a‖ * SchwartzMap.seminorm ℂ k n f + (‖a‖ ^ k * ‖h a‖) * SchwartzMap.seminorm ℂ 0 n f) :=
          integral_mono (((integrable_smul_iteratedFDeriv h f n x).norm.const_mul (‖x‖ ^ k)).congr (ae_of_all _ fun a => by simp [norm_smul])) hmaj fun a => by
            have hx : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by simpa [sub_add_cancel] using pow_norm_add_le k (x - a) a
            calc _ ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * (‖h a‖ * ‖iteratedFDeriv ℝ n f (x - a)‖) := mul_le_mul_of_nonneg_right hx (by positivity)
              _ = (2 : ℝ) ^ k * (‖h a‖ * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖) + (‖a‖ ^ k * ‖h a‖) * ‖iteratedFDeriv ℝ n f (x - a)‖) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k n f (x - a)) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n (x - a)) (by positivity))) (by positivity)
      _ = _ := by rw [integral_const_mul, integral_add (h.integrable.norm.mul_const _) ((h.integrable_pow_mul volume k).mul_const _), integral_mul_const, integral_mul_const]

lemma convTestFn_apply (h f : TestFn4D) (x : Momentum) : convTestFn h f x = ∫ a : Momentum, h a * f (x - a) := rfl
lemma convTestFn_iteratedFDeriv (h f : TestFn4D) (n : ℕ) (x : Momentum) :
    iteratedFDeriv ℝ n (convTestFn h f) x = ∫ a : Momentum, h a • iteratedFDeriv ℝ n f (x - a) := (conv_contDiff_and_iteratedFDeriv h n f).2 x
theorem convTestFn_comm (h f : TestFn4D) : convTestFn h f = convTestFn f h := by
  ext x; simp only [convTestFn_apply]; rw [← integral_sub_left_eq_self (fun a => h a * f (x - a)) volume x]
  exact integral_congr_ae (ae_of_all _ fun a => by dsimp only; rw [sub_sub_cancel, mul_comm])

/-! ### Section 3: Box Riemann Sums and Bochner Intertwining -/

private def boxCube (M : ℕ) : Set Momentum := Set.pi Set.univ fun _ : Fin 4 => Set.Ico (-(M : ℝ)) (M : ℝ)
private def subCube (M N : ℕ) (j : Fin 4 → Fin N) : Set Momentum :=
  Set.pi Set.univ fun μ : Fin 4 => Set.Ico (-(M : ℝ) + (j μ : ℝ) * ((2 * (M : ℝ)) / (N : ℝ))) (-(M : ℝ) + ((j μ : ℕ) + 1 : ℝ) * ((2 * (M : ℝ)) / (N : ℝ)))
private def subCubeCorner (M N : ℕ) (j : Fin 4 → Fin N) : Momentum := fun μ : Fin 4 => -(M : ℝ) + (j μ : ℝ) * ((2 * (M : ℝ)) / (N : ℝ))
private def riemannConv (h f : TestFn4D) (M N : ℕ) : TestFn4D :=
  ∑ j : Fin 4 → Fin N, ((((((2 * (M : ℝ)) / (N : ℝ)) ^ 4 : ℝ) : ℂ) * h (subCubeCorner M N j)) • poincareTestAct (poincareTrans (subCubeCorner M N j)) f)
private lemma measurableSet_boxCube (M : ℕ) : MeasurableSet (boxCube M) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
private lemma measurableSet_subCube (M N : ℕ) (j : Fin 4 → Fin N) : MeasurableSet (subCube M N j) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma subCube_pairwise_disjoint {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : Pairwise (Disjoint on subCube M N) := fun j₁ j₂ hne => by
  have hδ : (0 : ℝ) < (2 * (M : ℝ)) / (N : ℝ) := by positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, j₁ μ ≠ j₂ μ := by by_contra h; push Not at h; exact hne (funext h)
  rw [Function.onFun, Set.disjoint_left]; intro a ha1 ha2; have h1 := ha1 μ trivial; have h2 := ha2 μ trivial; dsimp only [Set.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hμ) with hlt | hlt
  · have hle : ((j₁ μ : ℕ) + 1 : ℝ) ≤ (j₂ μ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [h1.2, h2.1]
  · have hle : ((j₂ μ : ℕ) + 1 : ℝ) ≤ (j₁ μ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [h2.2, h1.1]

private lemma biUnion_subCube_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : (⋃ j ∈ (Finset.univ : Finset (Fin 4 → Fin N)), subCube M N j) = boxCube M := by
  set δ : ℝ := (2 * (M : ℝ)) / (N : ℝ); have hδ : 0 < δ := by positivity
  have hNδ : (N : ℝ) * δ = 2 * (M : ℝ) := mul_div_cancel₀ _ (by positivity)
  ext a; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, subCube, boxCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico]
  constructor
  · rintro ⟨j, hj⟩ μ; have hμ := hj μ; have hle : ((j μ : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (j μ).isLt
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j μ : ℕ)], by nlinarith⟩
  · intro ha
    refine ⟨fun μ => ⟨⌊(a μ + (M : ℝ)) / δ⌋₊, (Nat.floor_lt (div_nonneg (by linarith [(ha μ).1]) hδ.le)).mpr ((div_lt_iff₀ hδ).mpr (by linarith [(ha μ).2]))⟩, fun μ => ?_⟩
    have hfl : (⌊(a μ + (M : ℝ)) / δ⌋₊ : ℝ) * δ ≤ a μ + (M : ℝ) := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (by linarith [(ha μ).1]) hδ.le))
    have hlt : a μ + (M : ℝ) < ((⌊(a μ + (M : ℝ)) / δ⌋₊ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((a μ + (M : ℝ)) / δ))
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩

private lemma volume_subCube {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (j : Fin 4 → Fin N) : volume (subCube M N j) = ENNReal.ofReal (((2 * (M : ℝ)) / (N : ℝ)) ^ 4) := by
  set δ : ℝ := (2 * (M : ℝ)) / (N : ℝ); have hδ : 0 < δ := by positivity
  rw [subCube, show (volume : Measure Momentum) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl, Measure.pi_pi]
  have hsub (μ : Fin 4) : volume (Set.Ico (-(M : ℝ) + (j μ : ℝ) * ((2 * (M : ℝ)) / (N : ℝ))) (-(M : ℝ) + ((j μ : ℕ) + 1 : ℝ) * ((2 * (M : ℝ)) / (N : ℝ)))) = ENNReal.ofReal δ := by
    rw [Real.volume_Ico]; congr 1; dsimp [δ]; ring
  simp_rw [hsub]; rw [Fin.prod_univ_four, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma subCube_dist_le {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (j : Fin 4 → Fin N) {a : Momentum} (ha : a ∈ subCube M N j) :
    ‖a - subCubeCorner M N j‖ ≤ (2 * (M : ℝ)) / (N : ℝ) := by
  have hδ : (0 : ℝ) < (2 * (M : ℝ)) / (N : ℝ) := by positivity
  refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun μ => ?_; have hμ := ha μ trivial
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; dsimp only [subCubeCorner, Set.mem_Ico] at hμ ⊢; exact ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.1, hμ.2]⟩

private lemma subCube_subset_closedBall {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (j : Fin 4 → Fin N) : subCube M N j ⊆ Metric.closedBall 0 (M : ℝ) := fun a ha => by
  have hmem : a ∈ boxCube M := by rw [← biUnion_subCube_eq hM hN]; exact Set.mem_biUnion (Finset.mem_univ j) ha
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)]
  intro μ; rw [Real.norm_eq_abs, abs_le]; exact ⟨(hmem μ trivial).1, (hmem μ trivial).2.le⟩

private lemma subCubeCorner_mem_closedBall {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (j : Fin 4 → Fin N) : subCubeCorner M N j ∈ Metric.closedBall 0 (M : ℝ) := by
  have hδ : (0 : ℝ) < (2 * (M : ℝ)) / (N : ℝ) := by positivity
  have hNδ : (N : ℝ) * ((2 * (M : ℝ)) / (N : ℝ)) = 2 * (M : ℝ) := mul_div_cancel₀ _ (by positivity)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)]
  intro μ; rw [Real.norm_eq_abs, abs_le]; dsimp only [subCubeCorner]
  have hj : (j μ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (j μ).isLt.le
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j μ : ℕ)], by nlinarith⟩

private lemma card_mul_subCube_vol (M : ℕ) {N : ℕ} (hN : 0 < N) : (Fintype.card (Fin 4 → Fin N) : ℝ) * ((2 * (M : ℝ)) / (N : ℝ)) ^ 4 = (2 * (M : ℝ)) ^ 4 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, div_pow]; field_simp [show (N : ℝ) ≠ 0 by positivity]

private lemma integral_sub_riemannSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Momentum → E} (hG : Integrable G volume) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    (∫ a : Momentum, G a) - ∑ j : Fin 4 → Fin N, (((((2 * (M : ℝ)) / (N : ℝ)) ^ 4 : ℝ) : ℂ) • G (subCubeCorner M N j)) =
      (∫ a in (boxCube M)ᶜ, G a) + ∑ j : Fin 4 → Fin N, ∫ a in subCube M N j, (G a - G (subCubeCorner M N j)) := by
  have hvol (j : Fin 4 → Fin N) : volume.real (subCube M N j) = ((2 * (M : ℝ)) / (N : ℝ)) ^ 4 := by rw [Measure.real, volume_subCube hM hN j, ENNReal.toReal_ofReal (by positivity)]
  rw [← integral_add_compl (measurableSet_boxCube M) hG, ← biUnion_subCube_eq hM hN,
    integral_biUnion_finset Finset.univ (fun j _ => measurableSet_subCube M N j) (fun _ _ _ _ hij => subCube_pairwise_disjoint hM hN hij) (fun _ _ => hG.integrableOn)]
  have hconst (j : Fin 4 → Fin N) : (((((2 * (M : ℝ)) / (N : ℝ)) ^ 4 : ℝ) : ℂ) • G (subCubeCorner M N j)) = ∫ _ in subCube M N j, G (subCubeCorner M N j) := by
    rw [setIntegral_const, hvol j, Complex.coe_smul]
  simp_rw [hconst]; rw [add_comm (∑ j : Fin 4 → Fin N, _), add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ => (integral_sub hG.integrableOn (integrableOn_const (by rw [volume_subCube hM hN]; exact ENNReal.ofReal_lt_top.ne))).symm

private lemma tendsto_boxCube_compl_zero {g : Momentum → ℝ} (hg_nn : ∀ a, 0 ≤ g a) (hg_int : Integrable g volume) :
    Tendsto (fun M : ℕ => ∫ a in (boxCube M)ᶜ, g a) atTop (𝓝 0) := by
  simp_rw [← integral_indicator (measurableSet_boxCube _).compl]; rw [show (0 : ℝ) = ∫ _ : Momentum, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence g (fun M => hg_int.aestronglyMeasurable.indicator (measurableSet_boxCube M).compl) hg_int
    (fun M => ae_of_all _ fun a => by by_cases ha : a ∈ (boxCube M)ᶜ <;> simp [ha, Real.norm_of_nonneg (hg_nn a), hg_nn a])
    (ae_of_all _ fun a => tendsto_atTop_of_eventually_const (i₀ := ⌊‖a‖⌋₊ + 1) fun M hM => Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show a ∈ boxCube M from fun μ _ => by
      have hlt : |a μ| < (M : ℝ) := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm a μ) ((Nat.lt_floor_add_one ‖a‖).trans_le (by exact_mod_cast hM))
      exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩)) _)

private lemma norm_mul_iteratedFDeriv_ball_le (f : TestFn4D) (k n : ℕ) {M : ℕ} {a : Momentum} (ha : ‖a‖ ≤ (M : ℝ)) (x : Momentum) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖ ≤ (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k n f + (M : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 n f) := by
  have hx : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by simpa [sub_add_cancel] using pow_norm_add_le k (x - a) a
  calc _ ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * ‖iteratedFDeriv ℝ n f (x - a)‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖ + ‖a‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.le_seminorm ℂ k n f (x - a))
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha k) (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n (x - a)) (norm_nonneg _) (by positivity))) (by positivity)

private lemma mvt_iteratedFDeriv_diff (f : TestFn4D) (k n : ℕ) {M : ℕ} {a b : Momentum} (ha : ‖a‖ ≤ (M : ℝ)) (hb : ‖b‖ ≤ (M : ℝ)) (x : Momentum) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f (x - b)‖ ≤
      (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k (n + 1) f + (M : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 (n + 1) f) * ‖a - b‖ := by
  have hcd : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) := (f.smooth (n + 1)).iteratedFDeriv_right (by norm_cast; omega)
  have hdiff (y : Momentum) : HasFDerivAt (fun z : Momentum => iteratedFDeriv ℝ n f (x - z)) (-(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y))) y := by
    have hd2 : HasFDerivAt (fun z : Momentum => x - z) (-(ContinuousLinearMap.id ℝ Momentum)) y := by simpa using (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have heq : (fderiv ℝ (iteratedFDeriv ℝ n f) (x - y)).comp (-(ContinuousLinearMap.id ℝ Momentum)) = -(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y)) := by ext v; simp
    simpa [Function.comp_def, heq] using (hcd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hd2
  set C : ℝ := (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k (n + 1) f + (M : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 (n + 1) f)
  by_cases hx0 : ‖x‖ ^ k = 0
  · rw [hx0, zero_mul]; have := apply_nonneg (SchwartzMap.seminorm ℂ k (n + 1)) f; have := apply_nonneg (SchwartzMap.seminorm ℂ 0 (n + 1)) f; positivity
  · have hxpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx0)
    have hbd : ∀ y ∈ Metric.closedBall (0 : Momentum) (M : ℝ), ‖-(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y))‖ ≤ C / ‖x‖ ^ k := fun y hy => (le_div_iff₀ hxpos).mpr (by
      rw [mul_comm]
      have hneg : ‖-(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y))‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f (x - y)‖ := by
        rw [← norm_fderiv_iteratedFDeriv]; exact ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v => by
          change ‖-(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y) v)‖ ≤ _; rw [norm_neg]; exact ContinuousLinearMap.le_opNorm _ v
      exact (mul_le_mul_of_nonneg_left hneg hxpos.le).trans (norm_mul_iteratedFDeriv_ball_le f k (n + 1) (by simpa [Metric.mem_closedBall, dist_zero_right] using hy) x))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => iteratedFDeriv ℝ n f (x - z))
      (f' := fun y => -(fderiv ℝ (iteratedFDeriv ℝ n f) (x - y))) (s := Metric.closedBall 0 (M : ℝ)) (C := C / ‖x‖ ^ k)
      (fun y _ => (hdiff y).hasFDerivWithinAt) hbd (convex_closedBall 0 (M : ℝ))
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hb) (by rw [Metric.mem_closedBall, dist_zero_right]; exact ha)
    have hmul := mul_le_mul_of_nonneg_left hmvt hxpos.le; rwa [← mul_assoc, mul_div_cancel₀ _ hxpos.ne'] at hmul

private lemma seminorm_finset_sup_le_sum (s : Finset (ℕ × ℕ)) (g : TestFn4D) :
    (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) g ≤ ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))

private lemma riemannConv_seminorm_small (h f : TestFn4D) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, SchwartzMap.seminorm ℂ k n (convTestFn h f - riemannConv h f M N) < ε := by
  let w : Momentum → ℝ := fun a => ‖h a‖ + (1 + ‖a‖) ^ k * ‖h a‖
  have hw_nn (a : Momentum) : 0 ≤ w a := by dsimp [w]; positivity
  have hw_int : Integrable w volume := h.integrable.norm.add (((h.integrable.norm.add (h.integrable_pow_mul volume k)).const_mul ((2 : ℝ) ^ k)).mono'
    (((continuous_const.add continuous_norm).pow k).mul h.continuous.norm).aestronglyMeasurable
    (ae_of_all _ fun a => by simp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]; nlinarith [one_add_pow_le_two_pow k (norm_nonneg a), norm_nonneg (h a)]))
  set A : ℝ := (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k n f + SchwartzMap.seminorm ℂ 0 n f) + 1
  have hA_pos : 0 < A := by have : 0 ≤ SchwartzMap.seminorm ℂ k n f + SchwartzMap.seminorm ℂ 0 n f := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _); dsimp [A]; positivity
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_boxCube_compl_zero hw_nn hw_int) (ε / (2 * A)) (by positivity)
  refine ⟨max M₁ 1, fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M₁ 1).trans hM)
  have htail_lt : A * (∫ a in (boxCube M)ᶜ, w a) < ε / 2 := by
    have h1 := hM₁ M ((le_max_left M₁ 1).trans hM)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxCube M).compl fun a _ => hw_nn a)] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hA_pos; rwa [show A * (ε / (2 * A)) = ε / 2 by field_simp [hA_pos.ne']] at h2
  set S_f : ℝ := SchwartzMap.seminorm ℂ k n f + SchwartzMap.seminorm ℂ 0 n f + SchwartzMap.seminorm ℂ k (n + 1) f + SchwartzMap.seminorm ℂ 0 (n + 1) f
  set B : ℝ := (2 * (M : ℝ)) ^ 4 * (2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * (SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h) * S_f + 1
  have hSf_nn : 0 ≤ S_f := by dsimp [S_f]; exact add_nonneg (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (apply_nonneg _ _)) (apply_nonneg _ _)
  have hB_pos : 0 < B := by have : 0 ≤ SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _); dsimp [B]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * (M : ℝ)) * (2 * B) / ε)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hN)
  set δ : ℝ := (2 * (M : ℝ)) / (N : ℝ); have hδ : 0 < δ := by positivity
  have hgrid_lt : δ * B < ε / 2 := by
    have h1 := (div_lt_iff₀ hε).mp (hN₁.trans_le (show (N₁ : ℝ) ≤ (N : ℝ) by exact_mod_cast (le_max_left N₁ 1).trans hN))
    have h2 : δ * (2 * B) < ε := by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hsem_le : SchwartzMap.seminorm ℂ k n (convTestFn h f - riemannConv h f M N) ≤ A * (∫ a in (boxCube M)ᶜ, w a) + δ * B := by
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (add_nonneg (mul_nonneg hA_pos.le (setIntegral_nonneg (measurableSet_boxCube M).compl fun a _ => hw_nn a)) (by positivity)) fun x => ?_
    have hgN_it : iteratedFDeriv ℝ n (riemannConv h f M N) x = ∑ j : Fin 4 → Fin N, ((δ ^ 4 : ℝ) : ℂ) • (h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j)) := by
      have hsum_fn : (riemannConv h f M N : Momentum → ℂ) = fun y => ∑ j : Fin 4 → Fin N, (((δ ^ 4 : ℝ) : ℂ) * h (subCubeCorner M N j)) • f (y - subCubeCorner M N j) := by
        ext y; simp [riemannConv, δ, poincareTestAct_apply, poincareTrans, sl2Act_one]
      have hcd (j : Fin 4 → Fin N) : ContDiff ℝ n (fun y => (((δ ^ 4 : ℝ) : ℂ) * h (subCubeCorner M N j)) • f (y - subCubeCorner M N j)) :=
        ((f.smooth n).comp (contDiff_id.sub contDiff_const)).const_smul _
      rw [hsum_fn, iteratedFDeriv_sum (fun j _ => hcd j), Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcdj : ContDiffAt ℝ n (fun y => f (y - subCubeCorner M N j)) x := ((f.smooth n).comp (contDiff_id.sub contDiff_const)).contDiffAt
      change iteratedFDeriv ℝ n ((((δ ^ 4 : ℝ) : ℂ) * h (subCubeCorner M N j)) • fun y => f (y - subCubeCorner M N j)) x = _
      rw [iteratedFDeriv_const_smul_apply (a := ((δ ^ 4 : ℝ) : ℂ) * h (subCubeCorner M N j)) hcdj, iteratedFDeriv_comp_sub, mul_smul]
    have hdiff_it : iteratedFDeriv ℝ n (convTestFn h f - riemannConv h f M N) x =
        (∫ a in (boxCube M)ᶜ, h a • iteratedFDeriv ℝ n f (x - a)) + ∑ j : Fin 4 → Fin N, ∫ a in subCube M N j,
          (h a • iteratedFDeriv ℝ n f (x - a) - h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j)) := by
      rw [show ((convTestFn h f - riemannConv h f M N : TestFn4D) : Momentum → ℂ) = (convTestFn h f : Momentum → ℂ) - (riemannConv h f M N : Momentum → ℂ) from rfl,
        iteratedFDeriv_sub_apply ((convTestFn h f).smooth n).contDiffAt ((riemannConv h f M N).smooth n).contDiffAt, convTestFn_iteratedFDeriv, hgN_it]
      exact integral_sub_riemannSum (integrable_smul_iteratedFDeriv h f n x) hM_pos hN_pos
    rw [hdiff_it]
    have hp1 : ‖x‖ ^ k * ‖∫ a in (boxCube M)ᶜ, h a • iteratedFDeriv ℝ n f (x - a)‖ ≤ A * (∫ a in (boxCube M)ᶜ, w a) := by
      calc _ ≤ ∫ a in (boxCube M)ᶜ, ‖x‖ ^ k * (‖h a‖ * ‖iteratedFDeriv ℝ n f (x - a)‖) := by
              rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun a => by simp [norm_smul]))) (by positivity)
        _ ≤ ∫ a in (boxCube M)ᶜ, A * w a := setIntegral_mono_on (((integrable_smul_iteratedFDeriv h f n x).norm.const_mul (‖x‖ ^ k)).integrableOn.congr_fun
              (fun a _ => by simp [norm_smul]) (measurableSet_boxCube M).compl) (hw_int.const_mul A).integrableOn (measurableSet_boxCube M).compl fun a _ => by
                have hx : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by simpa [sub_add_cancel] using pow_norm_add_le k (x - a) a
                have hap : ‖a‖ ^ k ≤ (1 + ‖a‖) ^ k := pow_le_pow_left₀ (norm_nonneg a) (by linarith) k
                have hstep : ‖x‖ ^ k * (‖h a‖ * ‖iteratedFDeriv ℝ n f (x - a)‖) ≤ (2 : ℝ) ^ k * (‖h a‖ * SchwartzMap.seminorm ℂ k n f + ((1 + ‖a‖) ^ k * ‖h a‖) * SchwartzMap.seminorm ℂ 0 n f) := by
                  calc _ ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * (‖h a‖ * ‖iteratedFDeriv ℝ n f (x - a)‖) := mul_le_mul_of_nonneg_right hx (by positivity)
                    _ = (2 : ℝ) ^ k * (‖h a‖ * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖) + (‖a‖ ^ k * ‖h a‖) * ‖iteratedFDeriv ℝ n f (x - a)‖) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k n f (x - a)) (norm_nonneg _))
                          (mul_le_mul (mul_le_mul_of_nonneg_right hap (norm_nonneg _)) (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n (x - a)) (norm_nonneg _) (by positivity))) (by positivity)
                have hw1 : ‖h a‖ * SchwartzMap.seminorm ℂ k n f + ((1 + ‖a‖) ^ k * ‖h a‖) * SchwartzMap.seminorm ℂ 0 n f ≤ (SchwartzMap.seminorm ℂ k n f + SchwartzMap.seminorm ℂ 0 n f) * w a := by
                  dsimp [w]; nlinarith [mul_nonneg (norm_nonneg (h a)) (apply_nonneg (SchwartzMap.seminorm ℂ 0 n) f), mul_nonneg (show 0 ≤ (1 + ‖a‖) ^ k * ‖h a‖ by positivity) (apply_nonneg (SchwartzMap.seminorm ℂ k n) f)]
                have hmul := mul_le_mul_of_nonneg_left hw1 (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity); dsimp [A]; nlinarith [hw_nn a]
        _ = _ := integral_const_mul _ _
    have hp2 : ‖x‖ ^ k * ∑ j : Fin 4 → Fin N, ‖∫ a in subCube M N j, (h a • iteratedFDeriv ℝ n f (x - a) - h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j))‖ ≤ δ * B := by
      have hcomb (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ ≤ S_f) : c₁ + (M : ℝ) ^ k * c₂ ≤ (1 + (M : ℝ) ^ k) * S_f := by
        have hMk : (0 : ℝ) ≤ (M : ℝ) ^ k := by positivity
        exact (add_le_add (le_mul_of_one_le_left hc₁ (by linarith : (1 : ℝ) ≤ 1 + (M : ℝ) ^ k)) (mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) ^ k ≤ 1 + (M : ℝ) ^ k) hc₂)).trans
          (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by linarith))
      have hpt (j : Fin 4 → Fin N) (a : Momentum) (ha : a ∈ subCube M N j) :
          ‖x‖ ^ k * ‖h a • iteratedFDeriv ℝ n f (x - a) - h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j)‖ ≤
          δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * (SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h) * S_f) := by
        set aj := subCubeCorner M N j
        have haM : ‖a‖ ≤ (M : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using subCube_subset_closedBall hM_pos hN_pos j ha
        have hajM : ‖aj‖ ≤ (M : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using subCubeCorner_mem_closedBall hM_pos hN_pos j
        have hdist : ‖a - aj‖ ≤ δ := subCube_dist_le hM_pos hN_pos j ha
        rw [show h a • iteratedFDeriv ℝ n f (x - a) - h aj • iteratedFDeriv ℝ n f (x - aj) =
          (h a - h aj) • iteratedFDeriv ℝ n f (x - a) + h aj • (iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f (x - aj)) by rw [sub_smul, smul_sub]; abel]
        have h_hdiff : ‖h a - h aj‖ ≤ SchwartzMap.seminorm ℂ 0 1 h * δ :=
          (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := (h : Momentum → ℂ)) (f' := fderiv ℝ h) (s := Set.univ) (C := SchwartzMap.seminorm ℂ 0 1 h)
            (fun y _ => ((h.smooth 1).differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
            (fun y _ => by simpa [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ h 1 y)
            convex_univ trivial trivial).trans (mul_le_mul_of_nonneg_left hdist (apply_nonneg _ _))
        have hx1 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a)‖ ≤ (2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * S_f :=
          (norm_mul_iteratedFDeriv_ball_le f k n haM x).trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcomb _ _ (apply_nonneg _ _) (apply_nonneg _ _) (by dsimp [S_f]; linarith [apply_nonneg (SchwartzMap.seminorm ℂ k (n + 1)) f, apply_nonneg (SchwartzMap.seminorm ℂ 0 (n + 1)) f])) (by positivity))
        have hx2 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f (x - aj)‖ ≤ δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * S_f) :=
          ((mvt_iteratedFDeriv_diff f k n haM hajM x).trans (mul_le_mul_of_nonneg_left hdist (by have := apply_nonneg (SchwartzMap.seminorm ℂ k (n + 1)) f; have := apply_nonneg (SchwartzMap.seminorm ℂ 0 (n + 1)) f; positivity))).trans (by
            rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcomb _ _ (apply_nonneg _ _) (apply_nonneg _ _) (by dsimp [S_f]; linarith [apply_nonneg (SchwartzMap.seminorm ℂ k n) f, apply_nonneg (SchwartzMap.seminorm ℂ 0 n) f])) (by positivity)) hδ.le)
        have ht1 : ‖x‖ ^ k * ‖(h a - h aj) • iteratedFDeriv ℝ n f (x - a)‖ ≤ δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * SchwartzMap.seminorm ℂ 0 1 h * S_f) := by
          rw [norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ k), mul_assoc]; have : 0 ≤ SchwartzMap.seminorm ℂ 0 1 h := apply_nonneg _ _
          exact (mul_le_mul h_hdiff hx1 (by positivity) (by positivity)).trans_eq (by ring)
        have ht2 : ‖x‖ ^ k * ‖h aj • (iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f (x - aj))‖ ≤ δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * SchwartzMap.seminorm ℂ 0 0 h * S_f) := by
          rw [norm_smul, ← mul_assoc, mul_comm (‖x‖ ^ k), mul_assoc]
          exact (mul_le_mul (SchwartzMap.norm_le_seminorm ℂ h aj) hx2 (by positivity) (apply_nonneg _ _)).trans_eq (by ring)
        exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq (mul_add _ _ _)).trans ((add_le_add ht1 ht2).trans_eq (by ring))
      rw [Finset.mul_sum]
      calc _ ≤ ∑ j : Fin 4 → Fin N, δ ^ 4 * (δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * (SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h) * S_f)) := Finset.sum_le_sum fun j _ => by
              have hint_sub : IntegrableOn (fun a => h a • iteratedFDeriv ℝ n f (x - a) - h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j)) (subCube M N j) volume :=
                (integrable_smul_iteratedFDeriv h f n x).integrableOn.sub (integrableOn_const (by rw [volume_subCube hM_pos hN_pos]; exact ENNReal.ofReal_lt_top.ne))
              calc _ ≤ ∫ a in subCube M N j, ‖x‖ ^ k * ‖h a • iteratedFDeriv ℝ n f (x - a) - h (subCubeCorner M N j) • iteratedFDeriv ℝ n f (x - subCubeCorner M N j)‖ := by
                    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
                _ ≤ ∫ _ in subCube M N j, _ := setIntegral_mono_on (hint_sub.norm.const_mul _) (integrableOn_const (by rw [volume_subCube hM_pos hN_pos]; exact ENNReal.ofReal_lt_top.ne)) (measurableSet_subCube M N j) fun a ha => hpt j a ha
                _ = δ ^ 4 * _ := by rw [setIntegral_const, smul_eq_mul, Measure.real, volume_subCube hM_pos hN_pos j, ENNReal.toReal_ofReal (by positivity)]
        _ = (Fintype.card (Fin 4 → Fin N) : ℝ) * (δ ^ 4 * (δ * ((2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * (SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h) * S_f))) := by simp
        _ = δ * ((2 * (M : ℝ)) ^ 4 * (2 : ℝ) ^ k * (1 + (M : ℝ) ^ k) * (SchwartzMap.seminorm ℂ 0 1 h + SchwartzMap.seminorm ℂ 0 0 h) * S_f) := by rw [← mul_assoc, card_mul_subCube_vol M hN_pos]; ring
        _ ≤ δ * B := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) hδ.le
    exact ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (by positivity)).trans_eq (mul_add _ _ _)).trans (add_le_add hp1 hp2)
  linarith

/-- **Bochner Intertwining Theorem:** Any continuous `ℂ`-linear translation-equivariant map
`T : TestFn4D →ₗ[ℂ] H` intertwines `∫ h(a) U(a) (T f) da` with `T (convTestFn h f)`. -/
theorem bochner_intertwine_conv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (T : TestFn4D →ₗ[ℂ] H) (hT_cont : Continuous T)
    (hT_trans : ∀ (a : Momentum) (f : TestFn4D), U (poincareTrans a) (T f) = T (poincareTestAct (poincareTrans a) f))
    (h f : TestFn4D) : (∫ a : Momentum, h a • U (poincareTrans a) (T f)) = T (convTestFn h f) := by
  obtain ⟨s, C_nn, -, hq_le⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Momentum ℂ) ((normSeminorm ℂ H).comp T) (continuous_norm.comp hT_cont)
  have hT_sum (g : TestFn4D) : ‖T g‖ ≤ (C_nn : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 g :=
    (hq_le g).trans (mul_le_mul_of_nonneg_left (seminorm_finset_sup_le_sum s g) C_nn.coe_nonneg)
  have hint_H : Integrable (fun a : Momentum => h a • U (poincareTrans a) (T f)) volume :=
    (h.integrable.norm.mul_const ‖T f‖).mono' (h.continuous.aestronglyMeasurable.smul (hU (T f)).aestronglyMeasurable)
      (ae_of_all _ fun a => by rw [norm_smul, (U (poincareTrans a)).norm_map])
  refine eq_of_forall_dist_le fun ε hε => ?_; rw [dist_eq_norm]
  set η : ℝ := ε / (2 * ((C_nn : ℝ) + 1) * ((s.card : ℝ) + 1)); have hη : 0 < η := by positivity
  choose Ms hMs using fun kn : ℕ × ℕ => riemannConv_seminorm_small h f kn.1 kn.2 hη
  obtain ⟨M_H, hM_H⟩ := Metric.tendsto_atTop.mp (tendsto_boxCube_compl_zero (fun _ => norm_nonneg _) h.integrable.norm) (ε / (4 * (‖T f‖ + 1))) (by positivity)
  let M : ℕ := max (max M_H 1) (s.sup Ms)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M_H 1).trans (le_max_left _ _))
  obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall 0 (M : ℝ)).uniformContinuousOn_of_continuous (h.continuous.smul (hU (T f))).continuousOn) (ε / (4 * (2 * (M : ℝ)) ^ 4)) (by positivity)
  obtain ⟨N_H, hN_H⟩ := exists_nat_gt ((2 * (M : ℝ)) / δ_H)
  have hN_s : ∀ kn ∈ s, ∃ N₀ : ℕ, ∀ N ≥ N₀, SchwartzMap.seminorm ℂ kn.1 kn.2 (convTestFn h f - riemannConv h f M N) < η :=
    fun kn hkn => hMs kn M ((Finset.le_sup (f := Ms) hkn).trans (le_max_right _ _))
  let N : ℕ := max (max N_H 1) (s.sup fun kn => if hkn : kn ∈ s then (hN_s kn hkn).choose else 0)
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N_H 1).trans (le_max_left _ _))
  set δ : ℝ := (2 * (M : ℝ)) / (N : ℝ); have hδ : 0 < δ := by positivity
  have hδ_lt_H : δ < δ_H := by
    have h1 := (div_lt_iff₀ hδ_H_pos).mp (hN_H.trans_le (show (N_H : ℝ) ≤ (N : ℝ) by exact_mod_cast (le_max_left N_H 1).trans (le_max_left _ _)))
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hH_bd : ‖(∫ a : Momentum, h a • U (poincareTrans a) (T f)) - T (riemannConv h f M N)‖ ≤ ε / 2 := by
    rw [show T (riemannConv h f M N) = ∑ j : Fin 4 → Fin N, ((δ ^ 4 : ℝ) : ℂ) • (h (subCubeCorner M N j) • U (poincareTrans (subCubeCorner M N j)) (T f)) by
      simp only [riemannConv, δ, map_sum, map_smul, hT_trans, mul_smul], integral_sub_riemannSum hint_H hM_pos hN_pos]
    have h1 : ‖∫ a in (boxCube M)ᶜ, h a • U (poincareTrans a) (T f)‖ ≤ ε / 4 := by
      have ht := hM_H M ((le_max_left M_H 1).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxCube M).compl fun _ _ => norm_nonneg _)] at ht
      calc _ ≤ ∫ a in (boxCube M)ᶜ, ‖h a • U (poincareTrans a) (T f)‖ := norm_integral_le_integral_norm _
        _ = (∫ a in (boxCube M)ᶜ, ‖h a‖) * ‖T f‖ := by rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun a => by dsimp only; rw [norm_smul, (U (poincareTrans a)).norm_map])
        _ ≤ (ε / (4 * (‖T f‖ + 1))) * (‖T f‖ + 1) := mul_le_mul ht.le (by linarith) (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [show (‖T f‖ + 1 : ℝ) ≠ 0 by positivity]
    have h2 : ‖∑ j : Fin 4 → Fin N, ∫ a in subCube M N j, (h a • U (poincareTrans a) (T f) - h (subCubeCorner M N j) • U (poincareTrans (subCubeCorner M N j)) (T f))‖ ≤ ε / 4 := by
      calc _ ≤ ∑ j : Fin 4 → Fin N, δ ^ 4 * (ε / (4 * (2 * (M : ℝ)) ^ 4)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              have hint_sub : IntegrableOn (fun a => h a • U (poincareTrans a) (T f) - h (subCubeCorner M N j) • U (poincareTrans (subCubeCorner M N j)) (T f)) (subCube M N j) volume :=
                hint_H.integrableOn.sub (integrableOn_const (by rw [volume_subCube hM_pos hN_pos]; exact ENNReal.ofReal_lt_top.ne))
              calc _ ≤ ∫ a in subCube M N j, ‖_‖ := norm_integral_le_integral_norm _
                _ ≤ ∫ _ in subCube M N j, (ε / (4 * (2 * (M : ℝ)) ^ 4)) := setIntegral_mono_on hint_sub.norm
                      (integrableOn_const (by rw [volume_subCube hM_pos hN_pos]; exact ENNReal.ofReal_lt_top.ne)) (measurableSet_subCube M N j) fun a ha => by
                        have hd := hδ_H a (subCube_subset_closedBall hM_pos hN_pos j ha) (subCubeCorner M N j) (subCubeCorner_mem_closedBall hM_pos hN_pos j)
                          (by rw [dist_eq_norm]; exact (subCube_dist_le hM_pos hN_pos j ha).trans_lt hδ_lt_H)
                        rw [dist_eq_norm] at hd; exact hd.le
                _ = _ := by rw [setIntegral_const, smul_eq_mul, Measure.real, volume_subCube hM_pos hN_pos j, ENNReal.toReal_ofReal (by positivity)])
        _ = (Fintype.card (Fin 4 → Fin N) : ℝ) * (δ ^ 4 * (ε / (4 * (2 * (M : ℝ)) ^ 4))) := by simp
        _ = ε / 4 := by rw [← mul_assoc, card_mul_subCube_vol M hN_pos]; field_simp [show (2 * (M : ℝ)) ^ 4 ≠ 0 by positivity]
    exact (norm_add_le _ _).trans (by linarith)
  have hS_bd : ‖T (riemannConv h f M N) - T (convTestFn h f)‖ ≤ ε / 2 := by
    rw [← map_sub, ← neg_sub (convTestFn h f), map_neg, norm_neg]
    have hsum : ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 (convTestFn h f - riemannConv h f M N) ≤ (s.card : ℝ) * η :=
      (Finset.sum_le_sum fun kn hkn => ((hN_s kn hkn).choose_spec N
        ((show (hN_s kn hkn).choose ≤ s.sup (fun kn => if hkn : kn ∈ s then (hN_s kn hkn).choose else 0) by
            simpa [dif_pos hkn] using Finset.le_sup (f := fun kn => if hkn : kn ∈ s then (hN_s kn hkn).choose else 0) hkn).trans (le_max_right _ _))).le).trans (by simp)
    calc ‖T (convTestFn h f - riemannConv h f M N)‖ ≤ (C_nn : ℝ) * ((s.card : ℝ) * η) := (hT_sum _).trans (mul_le_mul_of_nonneg_left hsum C_nn.coe_nonneg)
      _ ≤ ((C_nn : ℝ) + 1) * (((s.card : ℝ) + 1) * η) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hη.le) (by positivity) (by positivity)
      _ = ε / 2 := by dsimp [η]; field_simp [show ((C_nn : ℝ) + 1) ≠ 0 by positivity, show ((s.card : ℝ) + 1) ≠ 0 by positivity]
  have htri := norm_add_le ((∫ a, h a • U (poincareTrans a) (T f)) - T (riemannConv h f M N)) (T (riemannConv h f M N) - T (convTestFn h f))
  rw [sub_add_sub_cancel] at htri; linarith

end
end EverythingIsALie.Spacetime.Wightman
