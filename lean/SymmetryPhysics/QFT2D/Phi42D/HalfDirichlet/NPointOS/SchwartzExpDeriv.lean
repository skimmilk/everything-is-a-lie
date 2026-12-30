/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionKernel

/-!
# Schwartz Fourier-Exponential Representation and Multi-Derivative Identity

1. Defines the shifted lightcone frequency `fourierLC k ξ ι = 1 - 2π i ξ_ι` with `Re = 1`.
2. Proves polynomial-weighted integrability `schwartz_integrable_one_add_norm_pow` and exact
   differentiation under the integral sign `lcMultiDeriv_schwartz_exp`.
3. Lifts any smooth compactly supported `χ : (LCIdx k → ℝ) → ℂ` to `chiToSchwartz hχ_cd hχ_cs`,
   proves the exact Fourier-exponential inversion identity `chi_eq_fourier_exp`, and derives
   the exact binomial-collapsed diagonal derivative formula `lcDiagDeriv_regMultiplier_mul_eq`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical FourierTransform SchwartzMap
open MeasureTheory Filter Complex

noncomputable section

/-- Complex lightcone frequency `w_ξ(ι) = 1 - 2π i ξ_ι` with `Re(w_ξ(ι)) = 1 > 0`. -/
def fourierLC (k : ℕ) (ξ : EuclideanSpace ℝ (LCIdx k)) (ι : LCIdx k) : ℂ :=
  (1 : ℂ) - ((2 * Real.pi * ξ ι : ℝ) : ℂ) * I

lemma fourierLC_re (k : ℕ) (ξ : EuclideanSpace ℝ (LCIdx k)) (ι : LCIdx k) :
    (fourierLC k ξ ι).re = 1 := by
  simp [fourierLC]

lemma fourierLC_mem_rightPolytube (k : ℕ) (ξ : EuclideanSpace ℝ (LCIdx k)) :
    fourierLC k ξ ∈ RightPolytube (LCIdx k) := fun ι => by
  rw [fourierLC_re]; exact zero_lt_one

lemma fourierLC_norm_le (k : ℕ) (ξ : EuclideanSpace ℝ (LCIdx k)) (ι : LCIdx k) :
    ‖fourierLC k ξ ι‖ ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by
  have hcoord : |ξ ι| ≤ ‖ξ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ ι
  calc ‖fourierLC k ξ ι‖ ≤ ‖(1 : ℂ)‖ + ‖((2 * Real.pi * ξ ι : ℝ) : ℂ) * I‖ := norm_sub_le _ _
    _ = 1 + 2 * Real.pi * |ξ ι| := by
        rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos Real.two_pi_pos]
    _ ≤ 1 + 2 * Real.pi * ‖ξ‖ := by linarith [mul_le_mul_of_nonneg_left hcoord Real.two_pi_pos.le]
    _ ≤ (1 + 2 * Real.pi) * (1 + ‖ξ‖) := by nlinarith [Real.two_pi_pos, norm_nonneg ξ]

lemma schwartz_integrable_one_add_norm_pow {k : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ)) (N : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) => (1 + ‖ξ‖) ^ N * ‖Φ ξ‖) volume := by
  have h0 : Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) => ‖Φ ξ‖) volume := by
    simpa using Φ.integrable_pow_mul volume 0
  have hN : Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) => ‖ξ‖ ^ N * ‖Φ ξ‖) volume :=
    Φ.integrable_pow_mul volume N
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) => (2 : ℝ) ^ N * (‖Φ ξ‖ + ‖ξ‖ ^ N * ‖Φ ξ‖)) volume :=
    (h0.add hN).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + ‖ξ‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖ξ‖ ^ N) := by
    rcases le_total ‖ξ‖ 1 with h | h
    · have : (1 + ‖ξ‖) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N * ‖ξ‖ ^ N by positivity]
    · have : (1 + ‖ξ‖) ^ N ≤ (2 * ‖ξ‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity]
  calc (1 + ‖ξ‖) ^ N * ‖Φ ξ‖ ≤ ((2 : ℝ) ^ N * (1 + ‖ξ‖ ^ N)) * ‖Φ ξ‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ N * (‖Φ ξ‖ + ‖ξ‖ ^ N * ‖Φ ξ‖) := by ring

private lemma integrable_schwartz_exp {k : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ))
    (α : LCIdx k → ℕ) (u : LCIdx k → ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) =>
      (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
        Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ))) volume := by
  let N : ℕ := ∑ ι : LCIdx k, α ι
  let C : ℝ := (1 + 2 * Real.pi) ^ N * Real.exp (-∑ ι : LCIdx k, u ι)
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (LCIdx k) =>
      (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
        Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ))) := by
    have hflc (ι : LCIdx k) : Continuous (fun ξ : EuclideanSpace ℝ (LCIdx k) => fourierLC k ξ ι) := by
      unfold fourierLC; fun_prop
    exact (Φ.continuous.mul (continuous_finsetProd Finset.univ fun ι _ => (hflc ι).neg.pow _)).mul
      (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ => (hflc ι).mul continuous_const).neg)
  refine ((schwartz_integrable_one_add_norm_pow Φ N).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_prod, Complex.norm_exp]
  have hre : (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)).re = -∑ ι : LCIdx k, u ι := by
    rw [Complex.neg_re, Complex.re_sum]; congr 1
    exact Finset.sum_congr rfl fun ι _ => by simp [fourierLC]
  rw [hre]
  have hprod : (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖) ≤ ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ N := by
    calc (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖)
        ≤ ∏ ι : LCIdx k, ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ (α ι) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => by
            rw [norm_pow, norm_neg]; exact pow_le_pow_left₀ (norm_nonneg _) (fourierLC_norm_le k ξ ι) _
      _ = ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ N := by rw [Finset.prod_pow_eq_pow_sum]
  rw [mul_pow] at hprod
  calc ‖Φ ξ‖ * (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖) * Real.exp (-∑ ι : LCIdx k, u ι)
      ≤ ‖Φ ξ‖ * ((1 + 2 * Real.pi) ^ N * (1 + ‖ξ‖) ^ N) * Real.exp (-∑ ι : LCIdx k, u ι) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (Real.exp_pos _).le
    _ = C * ((1 + ‖ξ‖) ^ N * ‖Φ ξ‖) := by dsimp only [C]; ring

private lemma hasFDerivAt_schwartz_exp {k : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ))
    (α : LCIdx k → ℕ) (u₀ : LCIdx k → ℝ) :
    HasFDerivAt
      (fun u : LCIdx k → ℝ =>
        ∫ ξ : EuclideanSpace ℝ (LCIdx k),
          (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)))
      (∑ κ : LCIdx k,
        coordCLM κ (∫ ξ : EuclideanSpace ℝ (LCIdx k),
          ((Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) * (-fourierLC k ξ κ)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u₀ ι : ℂ))))
      u₀ := by
  let W (ξ : EuclideanSpace ℝ (LCIdx k)) : ℂ := Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)
  let F : (LCIdx k → ℝ) → EuclideanSpace ℝ (LCIdx k) → ℂ := fun u ξ =>
    W ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ))
  let F' : (LCIdx k → ℝ) → EuclideanSpace ℝ (LCIdx k) → ((LCIdx k → ℝ) →L[ℝ] ℂ) := fun u ξ =>
    ∑ κ : LCIdx k, coordCLM κ ((W ξ * (-fourierLC k ξ κ)) *
      Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)))
  have hdiff (ξ : EuclideanSpace ℝ (LCIdx k)) (u : LCIdx k → ℝ) :
      HasFDerivAt (fun v => F v ξ) (F' u ξ) u := by
    let L : (LCIdx k → ℝ) →L[ℝ] ℂ := -∑ ι : LCIdx k, coordCLM ι (fourierLC k ξ ι)
    have hL (v : LCIdx k → ℝ) : L v = -∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ) := by
      simp only [L, FunLike.coe_neg, FunLike.coe_sum, Pi.neg_apply, Finset.sum_apply, coordCLM_apply, mul_comm]
    have hexp : HasFDerivAt (fun v => Complex.exp (L v))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L u))).restrictScalars ℝ).comp L) u :=
      ((Complex.hasDerivAt_exp (L u)).hasFDerivAt.restrictScalars ℝ).comp u L.hasFDerivAt
    have hfeq : (fun v => F v ξ) = fun v => W ξ * Complex.exp (L v) := funext fun v => by simp [F, hL]
    rw [hfeq]
    refine (hexp.const_mul (W ξ)).congr_fderiv ?_
    ext v
    change W ξ * (L v * Complex.exp (L u)) = F' u ξ v
    simp only [F', FunLike.coe_sum, Finset.sum_apply, coordCLM_apply, hL]
    rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ι _ => by ring
  let N : ℕ := ∑ ι : LCIdx k, α ι
  let C_clm : ℝ := ∑ κ : LCIdx k, ‖coordCLM κ‖
  let C_u : ℝ := C_clm * (1 + 2 * Real.pi) ^ (N + 1) * Real.exp (∑ ι : LCIdx k, (|u₀ ι| + 1))
  let bound : EuclideanSpace ℝ (LCIdx k) → ℝ := fun ξ => C_u * ((1 + ‖ξ‖) ^ (N + 1) * ‖Φ ξ‖)
  have hbd_int : Integrable bound volume := (schwartz_integrable_one_add_norm_pow Φ (N + 1)).const_mul C_u
  have hF'_bd : ∀ ξ (u : LCIdx k → ℝ), u ∈ Metric.ball u₀ 1 → ‖F' u ξ‖ ≤ bound ξ := fun ξ u hu => by
    have hre : (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)).re = -∑ ι : LCIdx k, u ι := by
      rw [Complex.neg_re, Complex.re_sum]; congr 1
      exact Finset.sum_congr rfl fun ι _ => by simp [fourierLC]
    have hu_sum : -∑ ι : LCIdx k, u ι ≤ ∑ ι : LCIdx k, (|u₀ ι| + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun ι _ => ?_
      have hd : |u ι - u₀ ι| < 1 := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff zero_lt_one).mp (Metric.mem_ball.mp hu) ι
      linarith [(abs_lt.mp hd).1, neg_le_abs (u₀ ι)]
    have hW_bd : ‖W ξ‖ ≤ (1 + 2 * Real.pi) ^ N * (1 + ‖ξ‖) ^ N * ‖Φ ξ‖ := by
      rw [norm_mul, norm_prod]
      have hp : (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖) ≤ (1 + 2 * Real.pi) ^ N * (1 + ‖ξ‖) ^ N := by
        rw [← mul_pow]
        calc (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖)
            ≤ ∏ ι : LCIdx k, ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ (α ι) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => by
                rw [norm_pow, norm_neg]; exact pow_le_pow_left₀ (norm_nonneg _) (fourierLC_norm_le k ξ ι) _
          _ = ((1 + 2 * Real.pi) * (1 + ‖ξ‖)) ^ N := by rw [Finset.prod_pow_eq_pow_sum]
      calc ‖Φ ξ‖ * (∏ ι : LCIdx k, ‖(-fourierLC k ξ ι) ^ (α ι)‖)
          ≤ ‖Φ ξ‖ * ((1 + 2 * Real.pi) ^ N * (1 + ‖ξ‖) ^ N) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ κ : LCIdx k, ‖coordCLM κ ((W ξ * (-fourierLC k ξ κ)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)))‖
        ≤ ∑ κ : LCIdx k, ‖coordCLM κ‖ *
            (((1 + 2 * Real.pi) ^ (N + 1) * (1 + ‖ξ‖) ^ (N + 1) * ‖Φ ξ‖) *
              Real.exp (∑ ι : LCIdx k, (|u₀ ι| + 1))) := by
          refine Finset.sum_le_sum fun κ _ => ((coordCLM κ).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, hre]
          have h1 := mul_le_mul hW_bd (fourierLC_norm_le k ξ κ) (norm_nonneg _) (by positivity)
          have h2 : Real.exp (-∑ ι : LCIdx k, u ι) ≤ Real.exp (∑ ι : LCIdx k, (|u₀ ι| + 1)) :=
            Real.exp_le_exp.mpr hu_sum
          calc ‖W ξ‖ * ‖fourierLC k ξ κ‖ * Real.exp (-∑ ι : LCIdx k, u ι)
              ≤ ((1 + 2 * Real.pi) ^ N * (1 + ‖ξ‖) ^ N * ‖Φ ξ‖ * ((1 + 2 * Real.pi) * (1 + ‖ξ‖))) *
                  Real.exp (∑ ι : LCIdx k, (|u₀ ι| + 1)) :=
                mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
            _ = _ := by rw [pow_succ, pow_succ]; ring
      _ = bound ξ := by rw [← Finset.sum_mul]; dsimp only [bound, C_u, C_clm]; ring
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    have hflc (ι : LCIdx k) : Continuous (fun ξ : EuclideanSpace ℝ (LCIdx k) => fourierLC k ξ ι) := by
      unfold fourierLC; fun_prop
    have hWc : Continuous W := Φ.continuous.mul (continuous_finsetProd Finset.univ fun ι _ => (hflc ι).neg.pow _)
    have hcont : Continuous (F' u₀) := continuous_finsetSum Finset.univ fun κ _ =>
      (coordCLM κ).continuous.comp ((hWc.mul (hflc κ).neg).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ => (hflc ι).mul continuous_const).neg))
    exact hcont.aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (s := Metric.ball u₀ 1) (hs := Metric.ball_mem_nhds u₀ zero_lt_one)
    (Eventually.of_forall fun u => (integrable_schwartz_exp Φ α u).aestronglyMeasurable)
    (integrable_schwartz_exp Φ α u₀) hF'_meas
    (ae_of_all _ fun ξ u hu => hF'_bd ξ u hu) hbd_int (ae_of_all _ fun ξ u _ => hdiff ξ u)
  refine hmain.congr_fderiv ?_
  ext v
  have hint_F' : Integrable (F' u₀) volume :=
    hbd_int.mono' hF'_meas (ae_of_all _ fun ξ => hF'_bd ξ u₀ (Metric.mem_ball_self zero_lt_one))
  rw [ContinuousLinearMap.integral_apply hint_F' v]
  simp only [F', FunLike.coe_sum, Finset.sum_apply, coordCLM_apply]
  have hint_κ (κ : LCIdx k) : Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) =>
      (v κ : ℂ) * ((W ξ * (-fourierLC k ξ κ)) *
        Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u₀ ι : ℂ)))) volume := by
    have hα' : ∀ ξ : EuclideanSpace ℝ (LCIdx k),
        W ξ * (-fourierLC k ξ κ) = Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + 1) ι) := by
      intro ξ; dsimp only [W]
      rw [mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ),
        ← Finset.mul_prod_erase Finset.univ (fun ι => (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + 1) ι)) (Finset.mem_univ κ),
        Function.update_self, pow_succ]
      have her : ∏ x ∈ Finset.univ.erase κ, (-fourierLC k ξ x) ^ (Function.update α κ (α κ + 1) x) =
          ∏ x ∈ Finset.univ.erase κ, (-fourierLC k ξ x) ^ (α x) :=
        Finset.prod_congr rfl fun ι hι => by rw [Function.update_of_ne (Finset.mem_erase.mp hι).1]
      rw [her]; ring
    exact ((integrable_schwartz_exp Φ (Function.update α κ (α κ + 1)) u₀).congr
      (ae_of_all _ fun ξ => by dsimp only; rw [← hα' ξ])).const_mul (v κ : ℂ)
  rw [integral_finsetSum _ fun κ _ => hint_κ κ]
  exact Finset.sum_congr rfl fun κ _ => integral_const_mul _ _

/-- Exact `lcMultiDeriv` under a Schwartz Fourier-exponential integral. -/
theorem lcMultiDeriv_schwartz_exp {k : ℕ} (Φ : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ))
    (γ : LCIdx k → ℕ) (u : LCIdx k → ℝ) :
    lcMultiDeriv γ (fun v : LCIdx k → ℝ =>
        ∫ ξ : EuclideanSpace ℝ (LCIdx k), Φ ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ))) u =
      ∫ ξ : EuclideanSpace ℝ (LCIdx k),
        (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (γ ι)) *
          Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)) := by
  have hcd (α : LCIdx k → ℕ) (κ : LCIdx k) (v : LCIdx k → ℝ) :
      osCoordDeriv κ (fun w : LCIdx k → ℝ =>
          ∫ ξ : EuclideanSpace ℝ (LCIdx k),
            (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
              Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ))) v =
        ∫ ξ : EuclideanSpace ℝ (LCIdx k),
          (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + 1) ι)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ)) := by
    unfold osCoordDeriv
    rw [(hasFDerivAt_schwartz_exp Φ α v).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, coordCLM_apply]
    rw [Finset.sum_eq_single κ]
    · simp only [Pi.single_eq_same, Complex.ofReal_one, one_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; congr 1; rw [mul_assoc]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ κ),
        ← Finset.mul_prod_erase Finset.univ (fun ι => (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + 1) ι)) (Finset.mem_univ κ),
        Function.update_self, pow_succ]
      have her : ∏ x ∈ Finset.univ.erase κ, (-fourierLC k ξ x) ^ (Function.update α κ (α κ + 1) x) =
          ∏ x ∈ Finset.univ.erase κ, (-fourierLC k ξ x) ^ (α x) :=
        Finset.prod_congr rfl fun ι hι => by rw [Function.update_of_ne (Finset.mem_erase.mp hι).1]
      rw [her]; ring
    · intro ι _ hι; simp [Pi.single_eq_of_ne hι]
    · intro h; exact absurd (Finset.mem_univ κ) h
  have hiter (κ : LCIdx k) (n : ℕ) : ∀ (α : LCIdx k → ℕ) (v : LCIdx k → ℝ),
      osCoordDerivIter κ n (fun w : LCIdx k → ℝ =>
          ∫ ξ : EuclideanSpace ℝ (LCIdx k),
            (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
              Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ))) v =
        ∫ ξ : EuclideanSpace ℝ (LCIdx k),
          (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + n) ι)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ)) := by
    induction n with
    | zero => intro α v; simp [osCoordDerivIter_zero_order]
    | succ n ih =>
      intro α v; rw [osCoordDerivIter_succ]
      have hfn : osCoordDerivIter κ n (fun w : LCIdx k → ℝ =>
            ∫ ξ : EuclideanSpace ℝ (LCIdx k),
              (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (α ι)) *
                Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ))) =
          fun w => ∫ ξ : EuclideanSpace ℝ (LCIdx k),
            (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (Function.update α κ (α κ + n) ι)) *
              Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ)) := funext (ih α)
      rw [hfn, hcd]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; congr 2; refine Finset.prod_congr rfl fun ι _ => ?_
      by_cases h : ι = κ
      · subst h; rw [Function.update_self, Function.update_self, Function.update_self, Nat.add_assoc]
      · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]
  have hlist : ∀ (L : List (LCIdx k)) (_hL : L.Nodup) (v : LCIdx k → ℝ),
      listMultiDeriv L γ (fun w : LCIdx k → ℝ =>
          ∫ ξ : EuclideanSpace ℝ (LCIdx k), Φ ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ))) v =
        ∫ ξ : EuclideanSpace ℝ (LCIdx k),
          (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (if ι ∈ L.toFinset then γ ι else 0)) *
            Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ)) := by
    intro L hL; induction L with
    | nil => intro v; simp [listMultiDeriv_nil]
    | cons κ tl ih =>
      rcases List.nodup_cons.mp hL with ⟨hκ, htl⟩; intro v
      rw [listMultiDeriv_cons]
      rw [show listMultiDeriv tl γ (fun w : LCIdx k → ℝ =>
            ∫ ξ : EuclideanSpace ℝ (LCIdx k), Φ ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ))) =
          fun w => ∫ ξ : EuclideanSpace ℝ (LCIdx k),
            (Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (if ι ∈ tl.toFinset then γ ι else 0)) *
              Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (w ι : ℂ)) from funext (ih htl)]
      rw [hiter κ (γ κ)]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; congr 2; refine Finset.prod_congr rfl fun ι _ => ?_
      by_cases h : ι = κ
      · subst h
        have hnot : ι ∉ tl.toFinset := by simpa using hκ
        have hmem : ι ∈ (ι :: tl).toFinset := by simp
        rw [Function.update_self, if_neg hnot, if_pos hmem, zero_add]
      · rw [Function.update_of_ne h]; simp [h]
  have htoFin : (lcIdxList k).toFinset = Finset.univ := by ext ι; simp [mem_lcIdxList]
  simpa only [lcMultiDeriv, htoFin, Finset.mem_univ, ↓reduceIte] using hlist (lcIdxList k) (lcIdxList_nodup k) u

/-- Exponentially weighted Schwartz lift of any `χ ∈ C_c^∞(ℝ^{2k}, ℂ)`. -/
def chiToSchwartz {k : ℕ} {χ : (LCIdx k → ℝ) → ℂ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ) :
    𝓢(EuclideanSpace ℝ (LCIdx k), ℂ) :=
  let e := (EuclideanSpace.equiv (LCIdx k) ℝ).symm
  let η : EuclideanSpace ℝ (LCIdx k) → ℂ := fun v => Complex.exp (∑ ι : LCIdx k, (e.symm v ι : ℂ)) * χ (e.symm v)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (Complex.contDiff_exp.comp (ContDiff.sum fun ι _ =>
      Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ ι).comp e.symm.contDiff))).mul
      (hχ_cd.comp e.symm.contDiff)
  have hη_cs : HasCompactSupport η :=
    (hχ_cs.comp_homeomorph e.symm.toHomeomorph).mul_left
  hη_cs.toSchwartzMap hη_cd

/-- Exact Fourier-exponential inversion identity for `χ ∈ C_c^∞(ℝ^{2k}, ℂ)`. -/
theorem chi_eq_fourier_exp {k : ℕ} {χ : (LCIdx k → ℝ) → ℂ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ) (u : LCIdx k → ℝ) :
    χ u = ∫ ξ : EuclideanSpace ℝ (LCIdx k),
      (𝓕 (chiToSchwartz hχ_cd hχ_cs)) ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)) := by
  let e := (EuclideanSpace.equiv (LCIdx k) ℝ).symm
  let ηS : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ) := chiToSchwartz hχ_cd hχ_cs
  have hinv_eq : (𝓕⁻ (𝓕 ηS) : 𝓢(EuclideanSpace ℝ (LCIdx k), ℂ)) = ηS :=
    FourierTransform.fourierInv_fourier_eq ηS
  have hinv := congr_fun (congr_arg DFunLike.coe hinv_eq) (e u)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  have hηu : ηS (e u) = Complex.exp (∑ ι : LCIdx k, (u ι : ℂ)) * χ u := by
    change Complex.exp (∑ ι : LCIdx k, (e.symm (e u) ι : ℂ)) * χ (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  rw [hηu] at hinv
  have hmul := congr_arg (fun w => Complex.exp (-∑ ι : LCIdx k, (u ι : ℂ)) * w) hinv.symm
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, ← integral_const_mul] at hmul
  rw [hmul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1; congr 1
  have hinner : inner ℝ ξ (e u) = ∑ ι : LCIdx k, ξ ι * u ι := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun ι _ => by simp [e, mul_comm]
  rw [hinner]
  have hpush : (2 * Real.pi * ∑ ι : LCIdx k, ξ ι * u ι : ℝ) = ∑ ι : LCIdx k, (2 * Real.pi * ξ ι) * u ι := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ι _ => by ring
  rw [hpush, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ι _ => by simp only [fourierLC]; push_cast; ring

/-- Exact binomial-collapsed diagonal derivative of `regMultiplier_ε₂ * χ`. -/
theorem lcDiagDeriv_regMultiplier_mul_eq {k d : ℕ} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    {χ : (LCIdx k → ℝ) → ℂ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ)
    (u : LCIdx k → ℝ) :
    lcDiagDeriv d (fun v => regMultiplier k ε₂ hε₂ v * χ v) u =
      ∫ ξ : EuclideanSpace ℝ (LCIdx k), (𝓕 (chiToSchwartz hχ_cd hχ_cs)) ξ *
        ∫ x : Fin (k + 1) → ℝ × ℝ,
          (∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)) *
            (∏ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d) *
            Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ)) := by
  let Φ := 𝓕 (chiToSchwartz hχ_cd hχ_cs)
  let Wx : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    ∏ i : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x i) : ℂ)
  have hWx_c : Continuous Wx := continuous_finsetProd Finset.univ fun i _ =>
    Complex.continuous_ofReal.comp ((gevreyScaledBump ε₂ hε₂).fn.continuous.comp (continuous_apply i))
  have hWx_s : HasCompactSupport Wx :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ => (gevreyScaledBump ε₂ hε₂).fn.hasCompactSupport)
      fun x hx i _ => subset_tsupport _ fun h0 => hx (by
        change (∏ j : Fin (k + 1), ((gevreyScaledBump ε₂ hε₂).fn.toFun (x j) : ℂ)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  have hχ_eq : χ = fun v => ∫ ξ : EuclideanSpace ℝ (LCIdx k),
      Φ ξ * Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (v ι : ℂ)) :=
    funext (chi_eq_fourier_exp hχ_cd hχ_cs)
  have hexp_split (ξ : EuclideanSpace ℝ (LCIdx k)) (x : Fin (k + 1) → ℝ × ℝ) :
      Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ)) =
        Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ)) *
          Complex.exp (-∑ ι : LCIdx k, regShiftLC ε₂ x ι * (u ι : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ι _ => by ring
  have hterm_inner (β : LCIdx k → ℕ) (ξ : EuclideanSpace ℝ (LCIdx k)) :
      ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          ∫ x : Fin (k + 1) → ℝ × ℝ, (Wx x * ∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
            Complex.exp (-∑ ι : LCIdx k, regShiftLC ε₂ x ι * (u ι : ℂ))) *
        ((Φ ξ * ∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι)) *
          Complex.exp (-∑ ι : LCIdx k, fourierLC k ξ ι * (u ι : ℂ))) =
      Φ ξ * ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x *
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
          (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) *
        Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ)) := by
    rw [mul_assoc (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)), mul_comm (∫ x, _), ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [hexp_split ξ x]; ring
  unfold lcDiagDeriv
  rw [lcMultiDeriv_mul (fun _ => d) isOpen_univ (Set.mem_univ u)
    (regMultiplier_contDiff k hε₂).contDiffOn hχ_cd.contDiffOn]
  have hterm (β : LCIdx k → ℕ) :
      (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
        lcMultiDeriv β (regMultiplier k ε₂ hε₂) u * lcMultiDeriv (fun ι => d - β ι) χ u =
      ∫ ξ : EuclideanSpace ℝ (LCIdx k), Φ ξ *
        ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x *
          ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
            (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
            (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) *
          Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ)) := by
    rw [show regMultiplier k ε₂ hε₂ = fun v => ∫ x : Fin (k + 1) → ℝ × ℝ,
          Wx x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε₂ x ι * (v ι : ℂ)) from rfl,
      lcMultiDeriv_integral_exp_compact ε₂ hWx_c hWx_s β u, hχ_eq,
      lcMultiDeriv_schwartz_exp Φ (fun ι => d - β ι) u, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ => hterm_inner β ξ)
  simp_rw [hterm]
  have hint_β (β : LCIdx k → ℕ) : Integrable (fun ξ : EuclideanSpace ℝ (LCIdx k) =>
      Φ ξ * ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x *
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
          (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) *
        Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))) volume := by
    rw [show (fun ξ : EuclideanSpace ℝ (LCIdx k) => _) = _ from funext fun ξ => (hterm_inner β ξ).symm]
    exact (integrable_schwartz_exp Φ (fun ι => d - β ι) u).const_mul _
  rw [← integral_finsetSum _ fun β _ => hint_β β]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have hint_x (β : LCIdx k → ℕ) : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      Wx x * ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
          (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) *
        Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))) volume := by
    have hrs (ι : LCIdx k) : Continuous (fun x : Fin (k + 1) → ℝ × ℝ => regShiftLC ε₂ x ι) := by
      rcases ι with ⟨j, b⟩
      cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hcont : Continuous (fun x : Fin (k + 1) → ℝ × ℝ =>
        Wx x * ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
            (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
            (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) *
          Complex.exp (-∑ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) * (u ι : ℂ))) :=
      (hWx_c.mul ((continuous_const.mul (continuous_finsetProd Finset.univ fun ι _ => (hrs ι).neg.pow _)).mul continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
          (continuous_const.add (hrs ι)).mul continuous_const).neg)
    exact hcont.integrable_of_hasCompactSupport (hWx_s.mul_right.mul_right)
  rw [← integral_finsetSum _ fun β _ => hint_x β]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1; congr 1
  have hbinom : (∑ β ∈ Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1)),
        (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          (∏ ι : LCIdx k, (-regShiftLC ε₂ x ι) ^ (β ι)) *
          (∏ ι : LCIdx k, (-fourierLC k ξ ι) ^ (d - β ι))) =
      ∏ ι : LCIdx k, (-(fourierLC k ξ ι + regShiftLC ε₂ x ι)) ^ d := by
    have h1 : ∀ ι : LCIdx k, (-(fourierLC k ξ ι + regShiftLC ε₂ x ι)) ^ d =
        ∑ m : Fin (d + 1), (d.choose m.1 : ℂ) * (-regShiftLC ε₂ x ι) ^ m.1 * (-fourierLC k ξ ι) ^ (d - m.1) := fun ι => by
      rw [show -(fourierLC k ξ ι + regShiftLC ε₂ x ι) = (-regShiftLC ε₂ x ι) + (-fourierLC k ξ ι) by ring,
        add_pow, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [h1]
    rw [Fintype.prod_sum]
    exact (Finset.sum_bij (fun (β : LCIdx k → Fin (d + 1)) _ => fun ι => (β ι).1)
      (fun β _ => Fintype.mem_piFinset.mpr fun ι => Finset.mem_range.mpr (β ι).2)
      (fun β₁ _ β₂ _ h => funext fun ι => Fin.ext (congr_fun h ι))
      (fun β hβ => ⟨fun ι => ⟨β ι, Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ ι)⟩, Finset.mem_univ _, rfl⟩)
      (fun β _ => by simp_rw [Finset.prod_mul_distrib])).symm
  rw [hbinom]
  have hsign : (∏ ι : LCIdx k, (-(fourierLC k ξ ι + regShiftLC ε₂ x ι)) ^ d) =
      ((-1 : ℂ) ^ d) ^ Fintype.card (LCIdx k) * ∏ ι : LCIdx k, (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d := by
    calc (∏ ι : LCIdx k, (-(fourierLC k ξ ι + regShiftLC ε₂ x ι)) ^ d)
        = ∏ ι : LCIdx k, ((-1 : ℂ) ^ d * (fourierLC k ξ ι + regShiftLC ε₂ x ι) ^ d) :=
          Finset.prod_congr rfl fun ι _ => by rw [neg_eq_neg_one_mul, mul_pow]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hsign, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    show d * (k * 2) = 2 * (d * k) by ring, pow_mul]
  norm_num

end

end SymmetryPhysics.QFT2D.Phi42D
