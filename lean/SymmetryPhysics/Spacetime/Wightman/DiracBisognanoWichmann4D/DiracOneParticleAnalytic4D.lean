/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracSpinorRapidity4D
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Spinor Cauchy Rectangle Shift & 1-Particle Dirac Wedge Inclusion

Applies Cauchy's rectangle theorem on `[-R, R] × [-π, 0]` using the uniform `O(e^{-R})` rapidity
decay from `DiracSpinorRapidity4D` to establish the analytic inclusion of every right-wedge
1-particle Dirac state into `dom(δ₁^{1/2})`:

1. **Spinor Cauchy Shift (`cauchy_dirac_rapidity_shift_slice`):**
   Proves that shifting the rapidity contour from `Im w = 0` to `Im w = -π` multiplies by
   `e^{-2π² ν} * (-I)`, swaps `v`-spinors to `u`-spinors with `(q₁, q₂, s) ↦ (-q₁, -q₂, s + 1)`,
   and conjugates the test function.
2. **1-Particle Dirac Wedge Inclusion (`diracVMode_mem_deltaOneHalfDomain_of_rightWedge`,
   `diracUMode_mem_deltaOneHalfDomain_of_rightWedge`):**
   Proves for every `α : Fin 4` and every `f : TestFn4D` with `supp f ⊆ rightWedge` that
   `δ₁^{1/2}(vMode α f) = J₁(uMode α f̄)` and `δ₁^{1/2}(uMode α f) = J₁(vMode α f̄)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology FourierTransform Matrix Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix Interval

noncomputable section

lemma complexRapidityFourier_lower_general {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q₁ q₂ η : ℝ) :
    complexRapidityFourier m f q₁ q₂ ((η : ℂ) + (-Real.pi : ℝ) * I) =
      star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))) := by
  have htm : transMass m (-q₁) (-q₂) = transMass m q₁ q₂ := by unfold transMass; simp
  have hneg : ((-Real.pi : ℝ) : ℂ) * I = -(Real.pi * I) := by push_cast; ring
  have hch : Complex.cosh ((η : ℂ) + (-Real.pi : ℝ) * I) = -(Real.cosh η : ℂ) := by
    rw [Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hneg, Complex.cosh_neg, Complex.sinh_neg,
      Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  have hsh : Complex.sinh ((η : ℂ) + (-Real.pi : ℝ) * I) = -(Real.sinh η : ℂ) := by
    rw [Complex.sinh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hneg, Complex.cosh_neg, Complex.sinh_neg,
      Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  unfold complexRapidityFourier fourierOnShell fourier4D; rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [map_mul, conjTestFn_apply, Complex.star_def, starRingEnd_self_apply, ← Complex.exp_conj]; congr 2
  unfold minkDot; rw [onShellFourMom_zero, omegaMass_rapidityToMom hm]
  simp only [minkowskiPairRC, minkowskiBilinC, complexRapidityFourMom, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hch, hsh,
    onShellFourMom_one, onShellFourMom_two, onShellFourMom_three, rapidityToMom, htm,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- **1D Dirac Spinor Cauchy Shift Identity** on `[-R, R] × [-π, 0]` (`R → ∞`). -/
theorem cauchy_dirac_rapidity_shift_slice {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ ν : ℝ) (α : Fin 4) (s : Fin 2) :
    (Real.exp (2 * Real.pi ^ 2 * ν) : ℂ) *
        ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
          (diracVSpinorRap hm q₁ q₂ (η : ℂ) α s * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) =
      (-I) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        (diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) *
          star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂])))) := by
  let S : ℂ → ℂ := fun w => diracVSpinorRap hm q₁ q₂ w α s
  let G : ℂ → ℂ := fun w => Complex.exp (-2 * Real.pi * I * (ν : ℂ) * w) * (S w * complexRapidityFourier m f q₁ q₂ w)
  have hS_diff : Differentiable ℂ S := by
    have hmat_diff (i j : Fin 4) : Differentiable ℂ fun w : ℂ => diracBoostSpinorComplex w i j := by
      fin_cases i <;> fin_cases j <;> simp [diracBoostSpinorComplex, block4]
    unfold S diracVSpinorRap; simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun k _ => (hmat_diff α k).mul (differentiable_const _)
  have hS_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖S w‖ ≤ M * Real.exp (|w.re| / 2) := by
    have hcs (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| ∧ ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
      have h1 : ‖Complex.exp z‖ ≤ Real.exp |z.re| := by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
      have h2 : ‖Complex.exp (-z)‖ ≤ Real.exp |z.re| := by rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (neg_le_abs _)
      unfold Complex.cosh Complex.sinh
      exact ⟨by rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le (Complex.exp z) (Complex.exp (-z))],
             by rw [norm_div, Complex.norm_ofNat]; linarith [norm_sub_le (Complex.exp z) (Complex.exp (-z))]⟩
    have hmat_bd (i j : Fin 4) (w : ℂ) : ‖diracBoostSpinorComplex w i j‖ ≤ Real.exp (|w.re| / 2) := by
      have hre : |(w / 2).re| = |w.re| / 2 := by rw [Complex.div_ofNat_re, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      fin_cases i <;> fin_cases j <;> simp [diracBoostSpinorComplex, block4]
      all_goals first | exact (Real.exp_pos _).le | exact hre ▸ (hcs (w / 2)).1 | exact hre ▸ (hcs (w / 2)).2
    refine ⟨∑ k : Fin 4, ‖diracVMat hm ![0, q₁, q₂] k ⟨s.val, by omega⟩‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun w => ?_⟩
    unfold S diracVSpinorRap; rw [Matrix.mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hmat_bd α k w) (norm_nonneg _)
  obtain ⟨M, hM0, hM⟩ := hS_bd
  obtain ⟨Cf, hCf0, hCf⟩ := complexRapidityFourier_exp_bound hm hf q₁ q₂
  have hrect (R : ℝ) (_ : 0 < R) :
      (∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) - (∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) +
        I • (∫ y : ℝ in (-Real.pi)..0, G ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-Real.pi)..0, G ((-R : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa using Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G
      ((-R : ℝ) + (-Real.pi : ℝ) * I) ((R : ℝ) + (0 : ℝ) * I)
      ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hS_diff.continuous.continuousOn.mul ((continuousOn_complexRapidityFourier hm hf q₁ q₂).mono fun w hw => by
          simpa [Set.uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] using hw.2)))
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn.mul
        (hS_diff.differentiableOn.mul ((differentiableOn_complexRapidityFourier hm hf q₁ q₂).mono fun w hw => by
          simpa [min_eq_left (neg_nonpos.mpr Real.pi_pos.le), max_eq_right (neg_nonpos.mpr Real.pi_pos.le)] using hw.2)))
  have hexp_vert (y r : ℝ) (hy : y ∈ Set.Icc (-Real.pi) 0) :
      ‖Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((r : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (2 * Real.pi ^ 2 * |ν|) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre : (-2 * Real.pi * I * (ν : ℂ) * ((r : ℂ) + (y : ℂ) * I)).re = 2 * Real.pi * ν * y := by simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
    calc 2 * Real.pi * ν * y ≤ |2 * Real.pi * ν * y| := le_abs_self _
      _ = 2 * Real.pi * |ν| * |y| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ 2 * Real.pi * |ν| * Real.pi := mul_le_mul_of_nonneg_left hy_abs (by positivity)
      _ = 2 * Real.pi ^ 2 * |ν| := by ring
  have hvert (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ => I • ∫ y : ℝ in (-Real.pi)..0, G ((sgn * R : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = I • (0 : ℂ) by simp]; refine Filter.Tendsto.const_smul ?_ I
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos))).const_mul
        (Real.exp (2 * Real.pi ^ 2 * |ν|) * M * Cf * Real.pi))))
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hbd (y : ℝ) (hy : y ∈ Set.uIoc (-Real.pi) 0) :
        ‖G (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (2 * Real.pi ^ 2 * |ν|) * M * Cf * Real.exp (-(R / 2)) := by
      rw [Set.uIoc_of_le (neg_nonpos.mpr Real.pi_pos.le)] at hy
      have hyc : y ∈ Set.Icc (-Real.pi) 0 := Set.Ioc_subset_Icc_self hy
      dsimp only [G]; rw [norm_mul, norm_mul]
      have h1 := hexp_vert y (sgn * R) hyc
      have h2 := hM (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)
      have h3 := hCf (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I) (by simpa using hyc)
      have habs : |(((sgn * R : ℝ) : ℂ) + (y : ℂ) * I).re| = R := by simp [abs_mul, hsgn, abs_of_nonneg hR]
      rw [habs] at h2 h3
      calc _ ≤ Real.exp (2 * Real.pi ^ 2 * |ν|) * ((M * Real.exp (R / 2)) * (Cf * Real.exp (-R))) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
        _ = Real.exp (2 * Real.pi ^ 2 * |ν|) * M * Cf * (Real.exp (R / 2) * Real.exp (-R)) := by ring
        _ = Real.exp (2 * Real.pi ^ 2 * |ν|) * M * Cf * Real.exp (-(R / 2)) := by rw [← Real.exp_add]; congr 2; ring
    have hlen : |0 - (-Real.pi)| = Real.pi := by simp [abs_of_pos Real.pi_pos]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq (by rw [hlen]; ring)
  have htop_int : Integrable (fun η : ℝ => Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
      (S (η : ℂ) * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])))) volume := by
    refine ((by simpa using integrable_exp_neg_mul_abs (α := 1 / 2) (by norm_num) : Integrable (fun η : ℝ => Real.exp (-(1 / 2 * |η|))) volume).const_mul (M * Cf)).mono' ?_ (ae_of_all _ fun η => ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
        ((hS_diff.continuous.comp Complex.continuous_ofReal).mul
          ((continuous_fourierOnShell hm f).comp ((continuous_rapidityToMom m).comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
              (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const)))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← complexRapidityFourier_real hm f q₁ q₂ η]
      have h2 := hM (η : ℂ); have h3 := hCf (η : ℂ) (by simp [Real.pi_pos.le]); simp only [Complex.ofReal_re] at h2 h3
      calc _ ≤ (M * Real.exp (|η| / 2)) * (Cf * Real.exp (-|η|)) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = M * Cf * (Real.exp (|η| / 2) * Real.exp (-|η|)) := by ring
        _ = M * Cf * Real.exp (-(1 / 2 * |η|)) := by rw [← Real.exp_add]; congr 2; ring
  have hbot_int : Integrable (fun η : ℝ => Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
      (diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) *
        star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))))) volume := by
    refine ((by simpa using integrable_exp_neg_mul_abs (α := 1 / 2) (by norm_num) : Integrable (fun η : ℝ => Real.exp (-(1 / 2 * |η|))) volume).const_mul (M * Cf)).mono' ?_ (ae_of_all _ fun η => ?_)
    · have hUc : Continuous fun η : ℝ => diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) := by
        have heq : (fun η : ℝ => diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1)) =
            fun η : ℝ => I * S ((η : ℂ) + (-Real.pi : ℝ) * I) := funext fun η => by
          dsimp only [S]; rw [diracVSpinorRap_lower hm, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        rw [heq]; exact continuous_const.mul (hS_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const))
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
        (hUc.mul (continuous_star.comp ((continuous_fourierOnShell hm (conjTestFn f)).comp ((continuous_rapidityToMom m).comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
            (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const))))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← complexRapidityFourier_lower_general hm f q₁ q₂ η]
      have hUeq : ‖diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1)‖ = ‖S ((η : ℂ) + (-Real.pi : ℝ) * I)‖ := by
        dsimp only [S]; rw [diracVSpinorRap_lower hm, norm_mul, norm_neg, Complex.norm_I, one_mul]
      rw [hUeq]
      have h2 := hM ((η : ℂ) + (-Real.pi : ℝ) * I); have h3 := hCf ((η : ℂ) + (-Real.pi : ℝ) * I) (by simp [Real.pi_pos.le])
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero] at h2 h3
      calc _ ≤ (M * Real.exp (|η| / 2)) * (Cf * Real.exp (-|η|)) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = M * Cf * (Real.exp (|η| / 2) * Real.exp (-|η|)) := by ring
        _ = M * Cf * Real.exp (-(1 / 2 * |η|)) := by rw [← Real.exp_add]; congr 2; ring
  have htop_lim : Tendsto (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) atTop
      (𝓝 (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        (S (η : ℂ) * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))))) := by
    rw [show (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) =
        fun R => ∫ η : ℝ in (-R)..R, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
          (S (η : ℂ) * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) from funext fun R =>
      intervalIntegral.integral_congr fun η _ => by
        dsimp only [G]; rw [Complex.ofReal_zero, zero_mul, add_zero, complexRapidityFourier_real hm]; congr 2; push_cast; ring]
    exact intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hbot_lim : Tendsto (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) atTop
      (𝓝 (((Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * (-I)) *
        ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
          (diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) *
            star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂])))))) := by
    rw [show (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) =
        fun R => ((Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * (-I)) *
          ∫ η : ℝ in (-R)..R, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
            (diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) *
              star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂])))) from funext fun R => by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun η _ => ?_
      dsimp only [G, S]; rw [diracVSpinorRap_lower hm, complexRapidityFourier_lower_general hm f]
      have hexp : Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((η : ℂ) + (-Real.pi : ℝ) * I)) =
          (Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * Complex.exp (↑(-2 * Real.pi * η * ν) * I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
        linear_combination 2 * (Real.pi : ℂ) ^ 2 * (ν : ℂ) * Complex.I_sq
      rw [hexp]; ring]
    exact (intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hv1 := hvert 1 (by norm_num); simp only [one_mul] at hv1
  have hv2 : Tendsto (fun R : ℝ => I • ∫ y : ℝ in (-Real.pi)..0, G ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) :=
    (hvert (-1) (by norm_num)).congr fun R => by simp
  have hzero : ((Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * (-I)) *
      (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        (diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) *
          star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))))) -
      ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        (S (η : ℂ) * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) = 0 :=
    tendsto_nhds_unique (by simpa only [add_zero, sub_zero] using ((hbot_lim.sub htop_lim).add hv1).sub hv2)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => (hrect R (by linarith)).symm⟩))
  rw [← sub_eq_zero.mp hzero, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

private lemma norm_fourierOnShell_rapidity_sq_le {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖fourierOnShell hm f (rapidityToMom m v)‖ ≤
        C * Real.exp (-|v 0|) * ((1 + v 1 ^ 2)⁻¹) ^ 2 * ((1 + v 2 ^ 2)⁻¹) ^ 2 := by
  let L (μ : Fin 4) (h : TestFn4D) : TestFn4D := h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h)
  have hL (μ : Fin 4) (h : TestFn4D) (p : Momentum) :
      fourier4D (L μ h) p = ((1 + p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
    have hdiff (k : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => k (Function.update x μ t)) := fun t => by
      have hu : HasDerivAt (fun s : ℝ => Function.update x μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
        hasDerivAt_pi.mpr fun ν => by
          by_cases hν : ν = μ; · subst hν; simpa [Function.update] using hasDerivAt_id' t
          · simpa [Function.update, hν] using hasDerivAt_const t (x ν)
      exact ((k.hasFDerivAt _).comp_hasDerivAt t hu).differentiableAt
    have h2 : fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
      rw [← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
        fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _)
          (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)
          (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
        fourier4D_coordDeriv μ h p (hdiff h) h.integrable (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)]
      have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
      rw [← mul_assoc]; congr 1; push_cast
      linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
        (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
    have hint (k : TestFn4D) : Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * k x) volume :=
      k.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul k.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hsub : fourier4D (L μ h) p = fourier4D h p - fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p := by
      unfold fourier4D L; rw [← integral_sub (hint h) (hint _)]; exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_sub])
    rw [hsub, h2]; push_cast; ring
  obtain ⟨C, hC0, hC⟩ := norm_fourierOnShell_rapidity_le hm (L 2 (L 3 f))
  refine ⟨C, hC0, fun v => ?_⟩
  have h1 := hC v
  have heq : fourierOnShell hm (L 2 (L 3 f)) (rapidityToMom m v) =
      ((1 + v 1 ^ 2 : ℝ) : ℂ) * ((1 + v 2 ^ 2 : ℝ) : ℂ) * fourierOnShell hm f (rapidityToMom m v) := by
    unfold fourierOnShell; rw [hL, hL, onShellFourMom_two, onShellFourMom_three]; simp [rapidityToMom, mul_assoc]
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
  have hpos1 : (0 : ℝ) < 1 + v 1 ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 1 + v 2 ^ 2 := by positivity
  calc ‖fourierOnShell hm f (rapidityToMom m v)‖
      = (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ * ((1 + v 1 ^ 2) * (1 + v 2 ^ 2) * ‖fourierOnShell hm f (rapidityToMom m v)‖) := by
        field_simp [hpos1.ne', hpos2.ne']
    _ ≤ (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ * (C * Real.exp (-|v 0|) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * Real.exp (-|v 0|) * ((1 + v 1 ^ 2)⁻¹) ^ 2 * ((1 + v 2 ^ 2)⁻¹) ^ 2 := by ring

private lemma continuous_diracSpinorRap_real {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (s : Fin 2) :
    Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      if b then diracVSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s
      else diracUSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s := by
  have hboost_cont : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 := by
    have hcomp (μ : Fin 4) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 μ :=
      (continuous_apply μ).comp (continuous_onShellFourMom hm)
    have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hcomp 0).add continuous_const)))).inv₀
        fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
    have hpauli : Continuous fun q : Fin 3 → ℝ => pauliMat (massShellChart hm q).1 :=
      continuous_pi fun i => continuous_pi fun j => by
        fin_cases i <;> fin_cases j
        · exact Complex.continuous_ofReal.comp ((hcomp 0).add (hcomp 3))
        · exact (Complex.continuous_ofReal.comp (hcomp 1)).sub ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
        · exact (Complex.continuous_ofReal.comp (hcomp 1)).add ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
        · exact Complex.continuous_ofReal.comp ((hcomp 0).sub (hcomp 3))
    exact hden.smul (hpauli.add continuous_const)
  have hspinor_ent (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : Continuous fun q : Fin 3 → ℝ =>
      (((Real.sqrt m : ℝ) : ℂ) • (diracSpinorMat (massiveBoost hm (massShellChart hm q)) * A)) i j := by
    have hinv_cont : Continuous fun q : Fin 3 → ℝ => ((massiveBoost hm (massShellChart hm q))⁻¹).1ᴴ := by
      have hsl2_inv (B : SL2C) : (B⁻¹).1 = Matrix.adjugate B.1 := by
        have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
        calc (B⁻¹).1 = (B⁻¹).1 * (B.1 * Matrix.adjugate B.1) := by rw [h1, Matrix.mul_one]
          _ = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := (Matrix.mul_assoc _ _ _).symm
          _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
      have hent (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 r c :=
        (continuous_apply c).comp ((continuous_apply r).comp hboost_cont)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous fun q : Fin 3 → ℝ => star (((massiveBoost hm (massShellChart hm q))⁻¹).1 j i)
      refine Complex.continuous_conj.comp ?_
      have heq : (fun q : Fin 3 → ℝ => ((massiveBoost hm (massShellChart hm q))⁻¹).1 j i) =
          fun q => Matrix.adjugate (massiveBoost hm (massShellChart hm q)).1 j i := funext fun q => by rw [hsl2_inv]
      rw [heq]; fin_cases j <;> fin_cases i
      · exact (hent 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
      · exact (hent 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
      · exact (hent 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
      · exact (hent 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
    have hdir (r c : Fin 4) : Continuous fun q : Fin 3 → ℝ => diracSpinorMat (massiveBoost hm (massShellChart hm q)) r c := by
      fin_cases r <;> fin_cases c <;> simp [diracSpinorMat, block4]
      all_goals first | exact continuous_const |
        exact (continuous_apply _).comp ((continuous_apply _).comp hboost_cont) |
        exact (continuous_apply _).comp ((continuous_apply _).comp hinv_cont)
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ => (hdir i k).mul (continuous_const (y := A k j)))
  have htr_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) => (![0, v 1, v 2] : Fin 3 → ℝ) :=
    continuous_pi fun j => by fin_cases j; exact continuous_const; exact (EuclideanSpace.proj 1).continuous; exact (EuclideanSpace.proj 2).continuous
  have hbc_ent (i j : Fin 4) : Continuous fun v : EuclideanSpace ℝ (Fin 3) => diracBoostSpinorComplex (v 0 : ℂ) i j := by
    fin_cases i <;> fin_cases j <;> simp [diracBoostSpinorComplex, block4] <;> fun_prop
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold diracUSpinorRap diracUMat; simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun k _ =>
      (hbc_ent α k).mul ((hspinor_ent (block4 1 0 1 0) k ⟨s.val, by omega⟩).comp htr_cont)
  · simp only [↓reduceIte]
    unfold diracVSpinorRap diracVMat; simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun k _ =>
      (hbc_ent α k).mul ((hspinor_ent (block4 1 0 (-1) 0) k ⟨s.val, by omega⟩).comp htr_cont)

private lemma integrable_diracRap_slice {m : ℝ} (hm : 0 < m) (f : TestFn4D) (α : Fin 4) (s : Fin 2)
    (b : Bool) (cstar : Bool) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) =>
      (if b then diracVSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s
       else diracUSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s) *
      (if cstar then star (fourierOnShell hm f (rapidityToMom m v))
       else fourierOnShell hm f (rapidityToMom m v))) volume := by
  obtain ⟨C, hC0, hC⟩ := norm_fourierOnShell_rapidity_sq_le hm f
  have hspin_bd (v : EuclideanSpace ℝ (Fin 3)) :
      ‖if b then diracVSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s else diracUSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s‖ ≤
        2 * Real.sqrt (2 * omegaMass m (rapidityToMom m v)) := by
    have hrap : rapidityOfMom m (rapidityToMom m v) = v 0 := by unfold rapidityOfMom; rw [momToRapidity_rapidityToMom hm]
    have htr : transMom (rapidityToMom m v) = ![0, v 1, v 2] := transMom_rapidityToMom m v
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := spinor_gauge_sum hm 1 (rapidityToMom m v) α s; rw [hrap, htr] at h1
      change ‖(diracBoostSpinorComplex (v 0 : ℂ) * diracUMat hm ![0, v 1, v 2]) α ⟨s.val, by omega⟩‖ ≤ _
      rw [show (diracBoostSpinorComplex (v 0 : ℂ) * diracUMat hm ![0, v 1, v 2]) α ⟨s.val, by omega⟩ =
          ∑ s' : Fin 2, star ((rapidityGaugeRot hm (rapidityToMom m v))⁻¹.1.1 s s') * uSpinor hm (rapidityToMom m v) s' α by
        simpa [diracUMat, uSpinor] using h1.symm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Real.sqrt (2 * omegaMass m (rapidityToMom m v))) fun s' _ => ?_).trans_eq (by simp))
      rw [norm_mul, norm_star]
      have h1' : ‖(rapidityGaugeRot hm (rapidityToMom m v))⁻¹.1.1 s s'‖ ≤ 1 := by
        simpa [wignerSpinHalfMat] using norm_wignerSpinHalfMat_entry_le_one false (rapidityGaugeRot hm (rapidityToMom m v))⁻¹ s s'
      exact (mul_le_mul h1' (Real.le_sqrt_of_sq_le (norm_sq_uSpinor_le hm _ s' α)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp only [↓reduceIte]
      have h1 := spinor_gauge_sum hm (-1) (rapidityToMom m v) α s; rw [hrap, htr] at h1
      change ‖(diracBoostSpinorComplex (v 0 : ℂ) * diracVMat hm ![0, v 1, v 2]) α ⟨s.val, by omega⟩‖ ≤ _
      rw [show (diracBoostSpinorComplex (v 0 : ℂ) * diracVMat hm ![0, v 1, v 2]) α ⟨s.val, by omega⟩ =
          ∑ s' : Fin 2, star ((rapidityGaugeRot hm (rapidityToMom m v))⁻¹.1.1 s s') * vSpinor hm (rapidityToMom m v) s' α by
        simpa [diracVMat, vSpinor] using h1.symm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Real.sqrt (2 * omegaMass m (rapidityToMom m v))) fun s' _ => ?_).trans_eq (by simp))
      rw [norm_mul, norm_star]
      have h1' : ‖(rapidityGaugeRot hm (rapidityToMom m v))⁻¹.1.1 s s'‖ ≤ 1 := by
        simpa [wignerSpinHalfMat] using norm_wignerSpinHalfMat_entry_le_one false (rapidityGaugeRot hm (rapidityToMom m v))⁻¹ s s'
      exact (mul_le_mul h1' (Real.le_sqrt_of_sq_le (norm_sq_vSpinor_le hm _ s' α)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdom_pi : Integrable (fun u : Fin 3 → ℝ => (2 * (1 + 2 * (m + 2)) * C) * Real.exp (-(1 / 2 * |u 0|)) *
      (1 + u 1 ^ 2)⁻¹ * (1 + u 2 ^ 2)⁻¹) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 * |t|))) volume := by
      simpa using integrable_exp_neg_mul_abs (α := 1 / 2) (by norm_num)
    have hprod : Integrable (fun u : Fin 3 → ℝ =>
        ∏ i : Fin 3, (match i with | 0 => Real.exp (-(1 / 2 * |u 0|)) | 1 => (1 + u 1 ^ 2)⁻¹ | 2 => (1 + u 2 ^ 2)⁻¹)) volume := by
      rw [volume_pi]; refine Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun i t => match i with | 0 => Real.exp (-(1 / 2 * |t|)) | 1 => (1 + t ^ 2)⁻¹ | 2 => (1 + t ^ 2)⁻¹)
        (fun i => by fin_cases i; exact h0; exact integrable_inv_one_add_sq; exact integrable_inv_one_add_sq)
    exact (hprod.const_mul (2 * (1 + 2 * (m + 2)) * C)).congr (ae_of_all _ fun u => by simp [Fin.prod_univ_three]; ring)
  have hdom := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding |>.mpr hdom_pi
  have hf_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      if cstar then star (fourierOnShell hm f (rapidityToMom m v)) else fourierOnShell hm f (rapidityToMom m v) := by
    cases cstar
    · exact (continuous_fourierOnShell hm f).comp (continuous_rapidityToMom m)
    · exact continuous_star.comp ((continuous_fourierOnShell hm f).comp (continuous_rapidityToMom m))
  refine hdom.mono' ((continuous_diracSpinorRap_real hm b α s).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_mul]
  have hf_norm : ‖if cstar then star (fourierOnShell hm f (rapidityToMom m v)) else fourierOnShell hm f (rapidityToMom m v)‖ =
      ‖fourierOnShell hm f (rapidityToMom m v)‖ := by cases cstar <;> simp
  rw [hf_norm]
  have hω : Real.sqrt (2 * omegaMass m (rapidityToMom m v)) ≤ (1 + 2 * (m + |v 1| + |v 2|)) * Real.exp (|v 0| / 2) := by
    rw [omegaMass_rapidityToMom hm v]
    have hch : Real.cosh (v 0) ≤ Real.exp |v 0| := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (le_abs_self (v 0)), Real.exp_le_exp.mpr (neg_le_abs (v 0))]
    have htm : transMass m (v 1) (v 2) ≤ m + |v 1| + |v 2| := by
      unfold transMass; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_abs (v 1), sq_abs (v 2), abs_nonneg (v 1), abs_nonneg (v 2)]
    have h1 : Real.sqrt (2 * transMass m (v 1) (v 2)) ≤ 1 + 2 * (m + |v 1| + |v 2|) :=
      (Real.sqrt_le_sqrt (by linarith : 2 * transMass m (v 1) (v 2) ≤ 2 * (m + |v 1| + |v 2|))).trans
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)]⟩)
    have h2 : Real.sqrt (Real.cosh (v 0)) ≤ Real.exp (|v 0| / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (|v 0| / 2)).le, sq, ← Real.exp_add, add_halves]; exact Real.sqrt_le_sqrt hch
    calc Real.sqrt (2 * (transMass m (v 1) (v 2) * Real.cosh (v 0)))
        = Real.sqrt (2 * transMass m (v 1) (v 2)) * Real.sqrt (Real.cosh (v 0)) := by
          rw [← mul_assoc, Real.sqrt_mul (mul_nonneg zero_le_two (transMass_pos hm _ _).le)]
      _ ≤ (1 + 2 * (m + |v 1| + |v 2|)) * Real.exp (|v 0| / 2) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have hr (t : ℝ) : |t| * (1 + t ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have h1le (t : ℝ) : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
  have hpoly : (1 + 2 * (m + |v 1| + |v 2|)) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ ≤ 1 + 2 * (m + 2) := by
    have h1 : (1 + 2 * m) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ ≤ 1 + 2 * m := by
      calc _ ≤ (1 + 2 * m) * 1 * 1 := by gcongr; exact h1le _; exact h1le _
        _ = 1 + 2 * m := by ring
    have h2 : 2 * |v 1| * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ ≤ 2 := by
      calc _ = 2 * (|v 1| * (1 + v 1 ^ 2)⁻¹) * (1 + v 2 ^ 2)⁻¹ := by ring
        _ ≤ 2 * 1 * 1 := by gcongr; exact hr _; exact h1le _
        _ = 2 := by ring
    have h3 : 2 * |v 2| * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ ≤ 2 := by
      calc _ = 2 * (1 + v 1 ^ 2)⁻¹ * (|v 2| * (1 + v 2 ^ 2)⁻¹) := by ring
        _ ≤ 2 * 1 * 1 := by gcongr; exact h1le _; exact hr _
        _ = 2 := by ring
    linarith
  calc ‖if b then diracVSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s else diracUSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s‖ *
          ‖fourierOnShell hm f (rapidityToMom m v)‖
      ≤ (2 * ((1 + 2 * (m + |v 1| + |v 2|)) * Real.exp (|v 0| / 2))) *
          (C * Real.exp (-|v 0|) * ((1 + v 1 ^ 2)⁻¹) ^ 2 * ((1 + v 2 ^ 2)⁻¹) ^ 2) :=
        mul_le_mul ((hspin_bd v).trans (mul_le_mul_of_nonneg_left hω zero_le_two)) (hC v) (norm_nonneg _) (by positivity)
    _ = 2 * ((1 + 2 * (m + |v 1| + |v 2|)) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹) * C *
          (Real.exp (|v 0| / 2) * Real.exp (-|v 0|)) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := by ring
    _ ≤ 2 * (1 + 2 * (m + 2)) * C * (Real.exp (|v 0| / 2) * Real.exp (-|v 0|)) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 4; ring

/-- **1-Particle Dirac Wedge Inclusion (`v`-mode):**
For every `α : Fin 4` and every `f : TestFn4D` supported in `rightWedge`, `diracVMode hm α f`
lies in `diracDeltaOneHalfDomain hm` and satisfies `δ₁^{1/2}(vMode α f) = J₁(uMode α (conjTestFn f))`. -/
theorem diracVMode_mem_deltaOneHalfDomain_of_rightWedge {m : ℝ} (hm : 0 < m) (α : Fin 4) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    ∃ hmem : diracVMode hm α f ∈ diracDeltaOneHalfDomain hm,
      diracDeltaOneHalf hm ⟨diracVMode hm α f, hmem⟩ =
        diracWedgeConjOneParticle hm (diracUMode hm α (conjTestFn f)) := by
  have hcomp (b : Bool) (s : Fin 2) :
      ∃ hmem : diracSliceEquiv m (diracRapidityGauge hm (diracVMode hm α f)) (b, s) ∈ deltaOneHalfDomain hm,
        deltaOneHalf hm ⟨_, hmem⟩ =
          diracSliceEquiv m (diracRapidityGauge hm (diracWedgeConjOneParticle hm (diracUMode hm α (conjTestFn f)))) (b, s) := by
    cases b
    · rw [diracSlice_gauge_vMode_false hm α f s, diracSlice_gauge_wedgeConj hm _ false s, Bool.not_false,
        diracSlice_gauge_uMode_true hm α (conjTestFn f) (s + 1), map_zero, smul_zero]
      exact ⟨(deltaOneHalfDomain hm).zero_mem, map_zero (deltaOneHalf hm)⟩
    · rw [diracSlice_gauge_wedgeConj hm _ true s]
      set ψ := diracSliceEquiv m (diracRapidityGauge hm (diracVMode hm α f)) (true, s)
      set χ := (-I) • wedgeConjOneParticle hm (diracSliceEquiv m (diracRapidityGauge hm (diracUMode hm α (conjTestFn f))) (false, s + 1))
      let g₁ : EuclideanSpace ℝ (Fin 3) → ℂ := fun v =>
        (Real.sqrt (1 / 2) : ℂ) * (diracVSpinorRap hm (v 1) (v 2) (v 0 : ℂ) α s * fourierOnShell hm f (rapidityToMom m v))
      let g₂ : EuclideanSpace ℝ (Fin 3) → ℂ := fun v =>
        (Real.sqrt (1 / 2) : ℂ) * ((-I) * (diracUSpinorRap hm (-v 1) (-v 2) (v 0 : ℂ) α (s + 1) *
          star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (flipTransverse3 v)))))
      have hg₁_int : Integrable g₁ volume := (integrable_diracRap_slice hm f α s true false).const_mul _
      have hg₂_int : Integrable g₂ volume :=
        (((flipTransverse3.measurePreserving.integrable_comp_emb
          flipTransverse3.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
          (integrable_diracRap_slice hm (conjTestFn f) α (s + 1) false true)).const_mul (-I)).const_mul _
      have hg₁_ae : (rapidityLpEquiv hm ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] g₁ := by
        filter_upwards [rapidityLpEquiv_coeFn hm ψ,
          ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
            ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae (diracSlice_gauge_vMode_true hm α f s))] with v h1 h2
        rw [h1, h2]; dsimp only [g₁]
        have hrap : rapidityOfMom m (rapidityToMom m v) = v 0 := by unfold rapidityOfMom; rw [momToRapidity_rapidityToMom hm]
        rw [hrap]; rfl
      have hg₂_ae : (rapidityLpEquiv hm χ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] g₂ := by
        let ψ₂ := diracSliceEquiv m (diracRapidityGauge hm (diracUMode hm α (conjTestFn f))) (false, s + 1)
        dsimp only [χ]; rw [map_smul, rapidityLpEquiv_wedgeConj hm]
        filter_upwards [Lp.coeFn_smul (-I) (lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving (rapidityLpEquiv hm ψ₂))),
          lpConj_coeFn volume (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving (rapidityLpEquiv hm ψ₂)),
          Lp.coeFn_compMeasurePreserving (rapidityLpEquiv hm ψ₂) flipTransverse3.measurePreserving,
          flipTransverse3.measurePreserving.quasiMeasurePreserving.ae (rapidityLpEquiv_coeFn hm ψ₂),
          flipTransverse3.measurePreserving.quasiMeasurePreserving.ae (ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
            ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae (diracSlice_gauge_uMode_false hm α (conjTestFn f) (s + 1))))] with v hsm hc hcomp hrap hu
        have hcomp' : (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving (rapidityLpEquiv hm ψ₂)) v =
            (rapidityLpEquiv hm ψ₂) (flipTransverse3 v) := hcomp
        rw [hsm, Pi.smul_apply, smul_eq_mul, hc, hcomp', hrap, hu]
        dsimp only [g₂]
        have hrap' : rapidityOfMom m (rapidityToMom m (flipTransverse3 v)) = v 0 := by
          unfold rapidityOfMom; rw [momToRapidity_rapidityToMom hm]; rfl
        have hq1 : rapidityToMom m (flipTransverse3 v) 1 = -v 1 := by simp [rapidityToMom, flipTransverse3]
        have hq2 : rapidityToMom m (flipTransverse3 v) 2 = -v 2 := by simp [rapidityToMom, flipTransverse3]
        rw [hrap', hq1, hq2, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
      have hg₁_mem : MemLp g₁ 2 volume := (Lp.memLp (rapidityLpEquiv hm ψ)).ae_eq hg₁_ae
      have hg₂_mem : MemLp g₂ 2 volume := (Lp.memLp (rapidityLpEquiv hm χ)).ae_eq hg₂_ae
      have hF₁ : (rapidityFourier1 hm ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₁ := by
        change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquiv hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₁
        rw [show rapidityLpEquiv hm ψ = hg₁_mem.toLp g₁ from Lp.ext (hg₁_ae.trans hg₁_mem.coeFn_toLp.symm)]
        exact lp_fourier_coeFn_of_integrable hg₁_int hg₁_mem
      have hF₂ : (rapidityFourier1 hm χ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₂ := by
        change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquiv hm χ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₂
        rw [show rapidityLpEquiv hm χ = hg₂_mem.toLp g₂ from Lp.ext (hg₂_ae.trans hg₂_mem.coeFn_toLp.symm)]
        exact lp_fourier_coeFn_of_integrable hg₂_int hg₂_mem
      have hpt (ξ : EuclideanSpace ℝ (Fin 3)) : (deltaOneHalfWeight ξ : ℂ) * 𝓕 g₁ ξ = 𝓕 g₂ ξ := by
        let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
        let toE3 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toMeasurableEquiv
        have hmp : MeasurePreserving (e3.symm.trans toE3)
            ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
          (PiLp.volume_preserving_toLp (Fin 3)).comp (by
            rw [volume_pi, volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm)
        have hfub (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg : Integrable g volume) :
            𝓕 g ξ = ∫ qperp : Fin 2 → ℝ, Complex.exp (↑(-2 * Real.pi * (qperp 0 * ξ 1 + qperp 1 * ξ 2)) * I) *
                ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) * g (WithLp.toLp 2 ![η, qperp 0, qperp 1]) := by
          have hint_e : Integrable (fun v : EuclideanSpace ℝ (Fin 3) => Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) * I) • g v) volume :=
            hg.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul
              hg.aestronglyMeasurable) (ae_of_all _ fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
          rw [Real.fourier_eq', ← hmp.integral_comp (e3.symm.trans toE3).measurableEmbedding,
            integral_prod_symm (f := fun z : ℝ × (Fin 2 → ℝ) =>
              Complex.exp (↑(-2 * Real.pi * ⟪(e3.symm.trans toE3) z, ξ⟫_ℝ) * I) • g ((e3.symm.trans toE3) z))
            ((hmp.integrable_comp_emb (e3.symm.trans toE3).measurableEmbedding).mpr hint_e)]
          refine integral_congr_ae (ae_of_all _ fun qperp => ?_); dsimp only; rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun η => ?_); dsimp only
          have hv : (e3.symm.trans toE3) (η, qperp) = WithLp.toLp 2 ![η, qperp 0, qperp 1] := by ext i; fin_cases i <;> rfl
          rw [hv, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
          congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
        rw [hfub g₁ hg₁_int, hfub g₂ hg₂_int, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun qperp => ?_); dsimp only; rw [mul_left_comm]; congr 1
        have hfl (η : ℝ) : flipTransverse3 (WithLp.toLp 2 ![η, qperp 0, qperp 1]) = WithLp.toLp 2 ![η, -qperp 0, -qperp 1] := by
          ext i; fin_cases i <;> rfl
        have hL_pull : ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) * g₁ (WithLp.toLp 2 ![η, qperp 0, qperp 1]) =
            (Real.sqrt (1 / 2) : ℂ) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
              (diracVSpinorRap hm (qperp 0) (qperp 1) (η : ℂ) α s * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, qperp 0, qperp 1]))) := by
          rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp only [g₁]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
        have hR_pull : ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) * g₂ (WithLp.toLp 2 ![η, qperp 0, qperp 1]) =
            (Real.sqrt (1 / 2) : ℂ) * ((-I) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
              (diracUSpinorRap hm (-qperp 0) (-qperp 1) (η : ℂ) α (s + 1) *
                star (fourierOnShell hm (conjTestFn f) (rapidityToMom m (WithLp.toLp 2 ![η, -qperp 0, -qperp 1]))))) := by
          rw [← integral_const_mul, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun η => ?_)
          dsimp only [g₂]; rw [hfl]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
        rw [hL_pull, hR_pull, mul_left_comm]
        exact congr_arg _ (cauchy_dirac_rapidity_shift_slice hm hf (qperp 0) (qperp 1) (ξ 0) α s)
      have hae : (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ ξ) =ᵐ[volume] rapidityFourier1 hm χ := by
        filter_upwards [hF₁, hF₂] with ξ h1 h2; rw [h1, h2, hpt ξ]
      have hmem : ψ ∈ deltaOneHalfDomain hm := (Lp.memLp (rapidityFourier1 hm χ)).ae_eq hae.symm
      refine ⟨hmem, (rapidityFourier1 hm).injective (Lp.ext ?_)⟩
      filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨ψ, hmem⟩, hae] with ξ h1 h2; exact h1.trans h2
  have hmem : diracVMode hm α f ∈ diracDeltaOneHalfDomain hm := fun bs => (hcomp bs.1 bs.2).1
  refine ⟨hmem, (diracRapidityGauge hm).injective ((diracSliceEquiv m).injective ?_)⟩
  ext bs : 1; rw [diracSlice_gauge_deltaOneHalf hm]; exact (hcomp bs.1 bs.2).2

/-- **1-Particle Dirac Wedge Inclusion (`u`-mode):**
Immediate corollary of `diracVMode_mem_deltaOneHalfDomain_of_rightWedge` and `diracWedgeConj_deltaOneHalf_mem`. -/
theorem diracUMode_mem_deltaOneHalfDomain_of_rightWedge {m : ℝ} (hm : 0 < m) (α : Fin 4) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    ∃ hmem : diracUMode hm α f ∈ diracDeltaOneHalfDomain hm,
      diracDeltaOneHalf hm ⟨diracUMode hm α f, hmem⟩ =
        diracWedgeConjOneParticle hm (diracVMode hm α (conjTestFn f)) := by
  have hfc : Function.support (conjTestFn f) ⊆ rightWedge := fun x hx =>
    hf fun h0 => hx (by rw [conjTestFn_apply, h0, star_zero])
  obtain ⟨hv, hveq⟩ := diracVMode_mem_deltaOneHalfDomain_of_rightWedge hm α hfc
  obtain ⟨hu, hueq⟩ := diracWedgeConj_deltaOneHalf_mem hm ⟨diracVMode hm α (conjTestFn f), hv⟩
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have heq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨diracVMode hm α (conjTestFn f), hv⟩) = diracUMode hm α f := by
    rw [hveq, hcc, diracWedgeConjOneParticle_involutive]
  refine ⟨heq ▸ hu, ?_⟩
  have hsub : (⟨diracUMode hm α f, heq ▸ hu⟩ : diracDeltaOneHalfDomain hm) =
      ⟨diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨diracVMode hm α (conjTestFn f), hv⟩), hu⟩ :=
    Subtype.ext heq.symm
  rw [hsub, hueq]

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
