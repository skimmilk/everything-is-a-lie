/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.HalfSpaceUniqueness4D

/-!
# Regularization Convolution Multiplier `regMult4D` and Uniform Derivative Bounds

Defines the exact momentum-space convolution multiplier `regMult4D m ε p` corresponding to the
4D Gevrey-2 mollifier `gevreyBump4D ε hε` with the `+ε` per-step time shift:
```
regMult4D m ε p = ∫ u : Fin (m + 1) → Momentum,
  (∏ k, ∏ μ, gevreyScaled1D ε (u k μ)) *
  exp (-∑ j, (ε + u j.succ 0 - u j.castSucc 0) * p j 0
       - I * ∑ j, ∑ a, (u j.succ a.succ - u j.castSucc a.succ) * p j a.succ)
```
Proves:
1. `C^∞` smoothness (`contDiff_regMult4D`) and exact `n`-th Fréchet derivative integral formula.
2. Uniform derivative bounds on `{p | ∀ j, -2 ≤ p j 0}` (`norm_iteratedFDeriv_regMult4D_halfSpace_le`)
   and on balls `‖p‖ ≤ R` (`norm_iteratedFDeriv_regMult4D_ball_le`).
3. Temperate growth of `halfSpaceCutoff m * regMult4D m ε` and the CLM `regMult4DCLM m hε`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Phase Linear Functional `regMultPhase` and Integral Multiplier `regMult4D` -/

/-- Continuous `ℝ`-linear phase functional on `Fin m → Momentum` for convolution shift `u`. -/
def regMultPhase (m : ℕ) (ε : ℝ) (u : Fin (m + 1) → Momentum) : (Fin m → Momentum) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p =>
        -(∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ)) -
        I * (∑ j : Fin m, ∑ a : Fin 3,
          ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ))
      map_add' := fun p q => by
        simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r p => by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        have h1 : ∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * ((r : ℂ) * (p j 0 : ℂ)) =
            (r : ℂ) * ∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : Fin m, ∑ a : Fin 3,
              ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * ((r : ℂ) * (p j a.succ : ℂ)) =
            (r : ℂ) * ∑ j : Fin m, ∑ a : Fin 3,
              ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [h1, h2]; ring }

lemma regMultPhase_apply {m : ℕ} (ε : ℝ) (u : Fin (m + 1) → Momentum) (p : Fin m → Momentum) :
    regMultPhase m ε u p =
      -(∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ)) -
      I * (∑ j : Fin m, ∑ a : Fin 3,
        ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)) := rfl

/-- Compactly-supported probability weight `∏ k, ∏ μ, gevreyScaled1D ε (u k μ)` on `Fin (m+1) → Momentum`. -/
def regBumpWeight (m : ℕ) (ε : ℝ) (u : Fin (m + 1) → Momentum) : ℝ :=
  ∏ k : Fin (m + 1), ∏ μ : Fin 4, gevreyScaled1D ε (u k μ)

lemma regBumpWeight_nonneg {m : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin (m + 1) → Momentum) :
    0 ≤ regBumpWeight m ε u :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hε _

lemma regBumpWeight_eq_zero_of_norm_ge {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : Fin (m + 1) → Momentum} (hu : ε / 2 ≤ ‖u‖) : regBumpWeight m ε u = 0 := by
  have hex : ∃ k : Fin (m + 1), ∃ μ : Fin 4, ε / 2 ≤ |u k μ| := by
    by_contra hall; push Not at hall
    have hlt : ‖u‖ < ε / 2 := (pi_norm_lt_iff (half_pos hε)).mpr fun k =>
      (pi_norm_lt_iff (half_pos hε)).mpr fun μ => by simpa [Real.norm_eq_abs] using hall k μ
    linarith
  rcases hex with ⟨k, μ, hμ⟩
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (Finset.prod_eq_zero (Finset.mem_univ μ) (gevreyScaled1D_eq_zero_of_abs_ge hε hμ))

lemma regBumpWeight_continuous {m : ℕ} (ε : ℝ) : Continuous (regBumpWeight m ε) :=
  continuous_finsetProd _ fun k _ => continuous_finsetProd _ fun μ _ =>
    gevreyScaled1D_contDiff.continuous.comp ((continuous_apply μ).comp (continuous_apply k))

lemma regBumpWeight_hasCompactSupport {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (regBumpWeight m ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin (m + 1) → Momentum) (ε / 2))
    fun u hu => by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hu (regBumpWeight_eq_zero_of_norm_ge hε hnot.le)

lemma regBumpWeight_integrable {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (regBumpWeight m ε) volume :=
  (regBumpWeight_continuous ε).integrable_of_hasCompactSupport (regBumpWeight_hasCompactSupport hε)

lemma regBumpWeight_integral {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin (m + 1) → Momentum, regBumpWeight m ε u = 1 := by
  unfold regBumpWeight
  change ∫ u : Fin (m + 1) → Fin 4 → ℝ, (∏ k, ∏ μ, gevreyScaled1D ε (u k μ)) ∂(Measure.pi fun _ => volume) = 1
  rw [integral_fintype_prod_eq_prod fun (_ : Fin (m + 1)) (v : Fin 4 → ℝ) => ∏ μ : Fin 4, gevreyScaled1D ε (v μ)]
  refine Finset.prod_eq_one fun _ _ => ?_
  change ∫ v : Fin 4 → ℝ, (∏ μ, gevreyScaled1D ε (v μ)) ∂(Measure.pi fun _ => volume) = 1
  rw [integral_fintype_prod_eq_prod fun (_ : Fin 4) (t : ℝ) => gevreyScaled1D ε t]
  exact Finset.prod_eq_one fun _ _ => gevreyScaled1D_integral hε

/-- **Exact Gevrey-2 Regularization Multiplier** on momentum space `Fin m → Momentum`. -/
def regMult4D (m : ℕ) (ε : ℝ) (p : Fin m → Momentum) : ℂ :=
  ∫ u : Fin (m + 1) → Momentum, (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p)

/-! ### Phase Estimates on `‖u‖ ≤ ε / 2` -/

lemma opNorm_regMultPhase_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε / 2) :
    ‖regMultPhase m ε u‖ ≤ 5 * (m : ℝ) * ε := by
  have hcoord (k : Fin (m + 1)) (μ : Fin 4) : |u k μ| ≤ ε / 2 := by
    have h1 : ‖u k μ‖ ≤ ‖u‖ := (norm_le_pi_norm (u k) μ).trans (norm_le_pi_norm u k)
    simpa [Real.norm_eq_abs] using h1.trans hu
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [regMultPhase_apply]
  have h1 : ‖-(∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ))‖ ≤
      2 * (m : ℝ) * ε * ‖p‖ := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin m, ‖((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (p j 0 : ℂ)‖
        ≤ ∑ _j : Fin m, (2 * ε * ‖p‖) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have ha : |ε + u j.succ 0 - u j.castSucc 0| ≤ 2 * ε := by
            have hlt1 := abs_le.mp (hcoord j.succ 0)
            have hlt2 := abs_le.mp (hcoord j.castSucc 0)
            rw [abs_le]; constructor <;> linarith
          have hp : |p j 0| ≤ ‖p‖ := by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j)
          exact mul_le_mul ha hp (abs_nonneg _) (by positivity)
      _ = 2 * (m : ℝ) * ε * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : ‖I * ∑ j : Fin m, ∑ a : Fin 3, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)‖ ≤
      3 * (m : ℝ) * ε * ‖p‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin m, ‖∑ a : Fin 3, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)‖
        ≤ ∑ _j : Fin m, (3 * ε * ‖p‖) := Finset.sum_le_sum fun j _ => by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ a : Fin 3, ‖((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)‖
              ≤ ∑ _a : Fin 3, (ε * ‖p‖) := Finset.sum_le_sum fun a _ => by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                have ha : |u j.succ a.succ - u j.castSucc a.succ| ≤ ε := by
                  have hlt1 := abs_le.mp (hcoord j.succ a.succ)
                  have hlt2 := abs_le.mp (hcoord j.castSucc a.succ)
                  rw [abs_le]; constructor <;> linarith
                have hp : |p j a.succ| ≤ ‖p‖ := by
                  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (p j) a.succ).trans (norm_le_pi_norm p j)
                exact mul_le_mul ha hp (abs_nonneg _) hε.le
            _ = 3 * ε * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 3 * (m : ℝ) * ε * ‖p‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (norm_sub_le _ _).trans (by linarith)

lemma re_regMultPhase_eq {m : ℕ} (ε : ℝ) (u : Fin (m + 1) → Momentum) (p : Fin m → Momentum) :
    (regMultPhase m ε u p).re = -∑ j : Fin m, (ε + u j.succ 0 - u j.castSucc 0) * p j 0 := by
  rw [regMultPhase_apply, Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.I_mul_re]
  have him : (∑ j : Fin m, ∑ a : Fin 3, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (p j a.succ : ℂ)).im = 0 := by
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun a _ => ?_
    simp [Complex.mul_im]
  rw [him, neg_zero, sub_zero]
  congr 1; exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]

lemma norm_exp_regMultPhase_halfSpace_le {m : ℕ} {ε : ℝ}
    {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε / 2)
    {p : Fin m → Momentum} (hp : ∀ j : Fin m, -2 ≤ p j 0) :
    ‖Complex.exp (regMultPhase m ε u p)‖ ≤ Real.exp (4 * (m : ℝ) * ε) := by
  rw [Complex.norm_exp, re_regMultPhase_eq]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.sum_neg_distrib]
  calc ∑ j : Fin m, -((ε + u j.succ 0 - u j.castSucc 0) * p j 0)
      ≤ ∑ _j : Fin m, (4 * ε) := Finset.sum_le_sum fun j _ => by
        have h1 := abs_le.mp (show |u j.succ 0| ≤ ε / 2 by
          simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
        have h2 := abs_le.mp (show |u j.castSucc 0| ≤ ε / 2 by
          simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
        have hcoeff_nn : 0 ≤ ε + u j.succ 0 - u j.castSucc 0 := by linarith
        have hcoeff_le : ε + u j.succ 0 - u j.castSucc 0 ≤ 2 * ε := by linarith
        nlinarith [hp j]
    _ = 4 * (m : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma norm_exp_regMultPhase_ball_le {m : ℕ} {ε R : ℝ} (hε : 0 < ε)
    {u : Fin (m + 1) → Momentum} (hu : ‖u‖ ≤ ε / 2)
    {p : Fin m → Momentum} (hp : ‖p‖ ≤ R) :
    ‖Complex.exp (regMultPhase m ε u p)‖ ≤ Real.exp (2 * (m : ℝ) * ε * R) := by
  rw [Complex.norm_exp, re_regMultPhase_eq]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.sum_neg_distrib]
  calc ∑ j : Fin m, -((ε + u j.succ 0 - u j.castSucc 0) * p j 0)
      ≤ ∑ _j : Fin m, (2 * ε * R) := Finset.sum_le_sum fun j _ => by
        have h1 := abs_le.mp (show |u j.succ 0| ≤ ε / 2 by
          simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.succ) 0).trans (norm_le_pi_norm u j.succ)).trans hu)
        have h2 := abs_le.mp (show |u j.castSucc 0| ≤ ε / 2 by
          simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u j.castSucc) 0).trans (norm_le_pi_norm u j.castSucc)).trans hu)
        have hcoeff_nn : 0 ≤ ε + u j.succ 0 - u j.castSucc 0 := by linarith
        have hcoeff_le : ε + u j.succ 0 - u j.castSucc 0 ≤ 2 * ε := by linarith
        have hpj := abs_le.mp (show |p j 0| ≤ R by
          simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (p j) 0).trans (norm_le_pi_norm p j)).trans hp)
        nlinarith [hpj.1, hpj.2, hε]
    _ = 2 * (m : ℝ) * ε * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Exact `n`-th Fréchet Derivative via `ℂ`-Valued Bochner Integrals -/

private lemma complex_exp_sub_one_sub_le_ker (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h1 (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    have hftc : Complex.exp z - 1 = ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := fun t _ => by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).cexp
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ =>
        z * Complex.exp ((t : ℂ) * z)).intervalIntegrable 0 1)).symm
    rw [hftc]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
      have ha := Complex.re_le_norm ((t : ℂ) * z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at ha
      exact ha.trans (mul_le_of_le_one_left (norm_nonneg z) ht.2)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hftc : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w) - (s : ℂ) * w)
          (w * (Complex.exp ((t : ℂ) * w) - 1)) t := fun t _ => by
      have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_sub, mul_comm] using hl.cexp.fun_sub hl
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ =>
      w * (Complex.exp ((t : ℂ) * w) - 1)).intervalIntegrable 0 1)
    calc Complex.exp w - 1 - w
        = Complex.exp ((1 : ℝ) * w) - (1 : ℝ) * w - (Complex.exp ((0 : ℝ) * w) - (0 : ℝ) * w) := by simp; ring
      _ = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := hi.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    have ha := h1 ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at ha
    exact ha.trans (mul_le_mul (mul_le_of_le_one_left (norm_nonneg w) ht.2)
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg w) ht.2)) (Real.exp_pos _).le (norm_nonneg w))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma continuous_regMultPhase_fixed {m : ℕ} (ε : ℝ) (v : Fin m → Momentum) :
    Continuous (fun u : Fin (m + 1) → Momentum => regMultPhase m ε u v) := by
  have hfun : (fun u : Fin (m + 1) → Momentum => regMultPhase m ε u v) =
      fun u => -(∑ j : Fin m, ((ε + u j.succ 0 - u j.castSucc 0 : ℝ) : ℂ) * (v j 0 : ℂ)) -
        I * (∑ j : Fin m, ∑ a : Fin 3, ((u j.succ a.succ - u j.castSucc a.succ : ℝ) : ℂ) * (v j a.succ : ℂ)) := rfl
  rw [hfun]; fun_prop

private lemma integrable_regMult4D_deriv {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (p : Fin m → Momentum) (v : Fin n → Fin m → Momentum) :
    Integrable (fun u : Fin (m + 1) → Momentum =>
      (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
        ∏ i : Fin n, regMultPhase m ε u (v i)) volume := by
  have hcont : Continuous (fun u : Fin (m + 1) → Momentum =>
      (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
        ∏ i : Fin n, regMultPhase m ε u (v i)) :=
    ((Complex.continuous_ofReal.comp (regBumpWeight_continuous ε)).mul
      (Complex.continuous_exp.comp (continuous_regMultPhase_fixed ε p))).mul
      (continuous_finsetProd _ fun i _ => continuous_regMultPhase_fixed ε (v i))
  refine hcont.integrable_of_hasCompactSupport ?_
  exact (regBumpWeight_hasCompactSupport hε).mono fun u hu h0 => hu (by simp [h0])

/-- Candidate `n`-th Fréchet derivative of `regMult4D m ε` at `p`, defined directly via `ℂ`-valued integrals. -/
def regMult4DDeriv (m : ℕ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (p : Fin m → Momentum) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin m → Momentum) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
          ∏ i : Fin n, regMultPhase m ε u (v i)
      map_update_add' := fun v i x y => by
        rw [← integral_add (integrable_regMult4D_deriv hε n p _) (integrable_regMult4D_deriv hε n p _)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        have hprod (w : Fin m → Momentum) :
            (∏ j : Fin n, regMultPhase m ε u (Function.update v i w j)) =
              regMultPhase m ε u w * ∏ j ∈ Finset.univ.erase i, regMultPhase m ε u (v j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hprod (x + y), hprod x, hprod y, map_add]; ring
      map_update_smul' := fun v i r x => by
        rw [Complex.real_smul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        have hprod (w : Fin m → Momentum) :
            (∏ j : Fin n, regMultPhase m ε u (Function.update v i w j)) =
              regMultPhase m ε u w * ∏ j ∈ Finset.univ.erase i, regMultPhase m ε u (v j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hprod (r • x), hprod x, map_smul, Complex.real_smul]; ring }
    ((5 * (m : ℝ) * ε) ^ n * Real.exp (2 * (m : ℝ) * ε * ‖p‖))
    fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ u : Fin (m + 1) → Momentum,
          ‖(regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
            ∏ i : Fin n, regMultPhase m ε u (v i)‖ ≤
          ∫ u : Fin (m + 1) → Momentum,
            regBumpWeight m ε u * (((5 * (m : ℝ) * ε) ^ n * Real.exp (2 * (m : ℝ) * ε * ‖p‖)) * ∏ i : Fin n, ‖v i‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((regBumpWeight_integrable hε).mul_const _) (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : ‖u‖ ≤ ε / 2
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε u), norm_prod]
          have hprod : ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖ ≤ (5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖ := by
            calc ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
                ≤ ∏ i : Fin n, ((5 * (m : ℝ) * ε) * ‖v i‖) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                    ((regMultPhase m ε u).le_opNorm (v i)).trans
                      (mul_le_mul_of_nonneg_right (opNorm_regMultPhase_le hε hu) (norm_nonneg _))
              _ = (5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hexp := norm_exp_regMultPhase_ball_le hε hu (le_refl ‖p‖)
          have hmul := mul_le_mul hexp hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
          calc regBumpWeight m ε u * ‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
              = regBumpWeight m ε u * (‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖) := by ring
            _ ≤ regBumpWeight m ε u * (Real.exp (2 * (m : ℝ) * ε * ‖p‖) * ((5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖)) :=
                mul_le_mul_of_nonneg_left hmul (regBumpWeight_nonneg hε u)
            _ = _ := by ring
        · push Not at hu
          rw [regBumpWeight_eq_zero_of_norm_ge hε hu.le]; simp
      exact hle.trans_eq (by rw [integral_mul_const, regBumpWeight_integral hε, one_mul])

lemma regMult4DDeriv_apply {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ) (p : Fin m → Momentum)
    (v : Fin n → Fin m → Momentum) :
    regMult4DDeriv m hε n p v =
      ∫ u : Fin (m + 1) → Momentum,
        (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
          ∏ i : Fin n, regMultPhase m ε u (v i) := rfl

private lemma hasFDerivAt_regMult4DDeriv {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ) (p₀ : Fin m → Momentum) :
    HasFDerivAt (regMult4DDeriv m hε n)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Fin m → Momentum) ℂ
        (regMult4DDeriv m hε (n + 1) p₀)) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := Real.exp (2 * (m : ℝ) * ε * ‖p₀‖) *
    ((5 * (m : ℝ) * ε) ^ 2 * Real.exp (5 * (m : ℝ) * ε)) * (5 * (m : ℝ) * ε) ^ n
  have hM_nn : 0 ≤ M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin m → Momentum)
    (lt_min zero_lt_one (div_pos hc (by positivity : (0 : ℝ) < M + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / (M + 1) := hh.le.trans (min_le_right _ _)
  have hnorm_le :
      ‖regMult4DDeriv m hε n (p₀ + h) - regMult4DDeriv m hε n p₀ -
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Fin m → Momentum) ℂ
          (regMult4DDeriv m hε (n + 1) p₀)) h‖ ≤ M * ‖h‖ ^ 2 := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    change ‖regMult4DDeriv m hε n (p₀ + h) v - regMult4DDeriv m hε n p₀ v -
        regMult4DDeriv m hε (n + 1) p₀ (Fin.cons h v)‖ ≤ M * ‖h‖ ^ 2 * ∏ i : Fin n, ‖v i‖
    have hsub_int : Integrable (fun u : Fin (m + 1) → Momentum =>
        (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u (p₀ + h)) *
          (∏ i : Fin n, regMultPhase m ε u (v i)) -
        (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
          (∏ i : Fin n, regMultPhase m ε u (v i))) volume :=
      (integrable_regMult4D_deriv hε n (p₀ + h) v).sub (integrable_regMult4D_deriv hε n p₀ v)
    rw [regMult4DDeriv_apply, regMult4DDeriv_apply, regMult4DDeriv_apply,
      ← integral_sub (integrable_regMult4D_deriv hε n (p₀ + h) v) (integrable_regMult4D_deriv hε n p₀ v),
      ← integral_sub hsub_int (integrable_regMult4D_deriv hε (n + 1) p₀ (Fin.cons (α := fun _ => Fin m → Momentum) h v))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ u : Fin (m + 1) → Momentum,
        ‖(regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u (p₀ + h)) *
            (∏ i : Fin n, regMultPhase m ε u (v i)) -
          (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
            (∏ i : Fin n, regMultPhase m ε u (v i)) -
          (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
            ∏ i : Fin (n + 1), regMultPhase m ε u (Fin.cons (α := fun _ => Fin m → Momentum) h v i)‖ ≤
        ∫ u : Fin (m + 1) → Momentum, regBumpWeight m ε u * (M * ‖h‖ ^ 2 * ∏ i : Fin n, ‖v i‖) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((regBumpWeight_integrable hε).mul_const _) (ae_of_all _ fun u => ?_)
      dsimp only
      by_cases hu : ‖u‖ ≤ ε / 2
      · have hfact :
            (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u (p₀ + h)) *
                (∏ i : Fin n, regMultPhase m ε u (v i)) -
              (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
                (∏ i : Fin n, regMultPhase m ε u (v i)) -
              (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
                ∏ i : Fin (n + 1), regMultPhase m ε u (Fin.cons (α := fun _ => Fin m → Momentum) h v i) =
            (regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p₀) *
              (Complex.exp (regMultPhase m ε u h) - 1 - regMultPhase m ε u h) *
              ∏ i : Fin n, regMultPhase m ε u (v i) := by
          rw [map_add, Complex.exp_add, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
        rw [hfact, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (regBumpWeight_nonneg hε u), norm_prod]
        have hLh : ‖regMultPhase m ε u h‖ ≤ (5 * (m : ℝ) * ε) * ‖h‖ :=
          ((regMultPhase m ε u).le_opNorm h).trans (mul_le_mul_of_nonneg_right (opNorm_regMultPhase_le hε hu) (norm_nonneg h))
        have hrem : ‖Complex.exp (regMultPhase m ε u h) - 1 - regMultPhase m ε u h‖ ≤
            ((5 * (m : ℝ) * ε) ^ 2 * Real.exp (5 * (m : ℝ) * ε)) * ‖h‖ ^ 2 := by
          refine (complex_exp_sub_one_sub_le_ker _).trans ?_
          have hexp_h : Real.exp ‖regMultPhase m ε u h‖ ≤ Real.exp (5 * (m : ℝ) * ε) :=
            Real.exp_le_exp.mpr (hLh.trans (mul_le_of_le_one_right (by positivity) hh1))
          calc ‖regMultPhase m ε u h‖ ^ 2 * Real.exp ‖regMultPhase m ε u h‖
              ≤ ((5 * (m : ℝ) * ε) * ‖h‖) ^ 2 * Real.exp (5 * (m : ℝ) * ε) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hLh 2) hexp_h (Real.exp_pos _).le (by positivity)
            _ = _ := by rw [mul_pow]; ring
        have hprod : ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖ ≤ (5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖ := by
          calc ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
              ≤ ∏ i : Fin n, ((5 * (m : ℝ) * ε) * ‖v i‖) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  ((regMultPhase m ε u).le_opNorm (v i)).trans
                    (mul_le_mul_of_nonneg_right (opNorm_regMultPhase_le hε hu) (norm_nonneg _))
            _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hexp0 := norm_exp_regMultPhase_ball_le hε hu (le_refl ‖p₀‖)
        have h1 := mul_le_mul (mul_le_mul hexp0 hrem (norm_nonneg _) (Real.exp_pos _).le) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        calc regBumpWeight m ε u * ‖Complex.exp (regMultPhase m ε u p₀)‖ *
              ‖Complex.exp (regMultPhase m ε u h) - 1 - regMultPhase m ε u h‖ *
              ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
            = regBumpWeight m ε u * (‖Complex.exp (regMultPhase m ε u p₀)‖ *
              ‖Complex.exp (regMultPhase m ε u h) - 1 - regMultPhase m ε u h‖ *
              ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖) := by ring
          _ ≤ regBumpWeight m ε u * (Real.exp (2 * (m : ℝ) * ε * ‖p₀‖) *
              (((5 * (m : ℝ) * ε) ^ 2 * Real.exp (5 * (m : ℝ) * ε)) * ‖h‖ ^ 2) *
              ((5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖)) :=
              mul_le_mul_of_nonneg_left h1 (regBumpWeight_nonneg hε u)
          _ = regBumpWeight m ε u * (M * ‖h‖ ^ 2 * ∏ i : Fin n, ‖v i‖) := by dsimp only [M]; ring
      · push Not at hu
        rw [regBumpWeight_eq_zero_of_norm_ge hε hu.le]; simp
    exact hle.trans_eq (by rw [integral_mul_const, regBumpWeight_integral hε, one_mul])
  calc ‖regMult4DDeriv m hε n (p₀ + h) - regMult4DDeriv m hε n p₀ -
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Fin m → Momentum) ℂ
          (regMult4DDeriv m hε (n + 1) p₀)) h‖
      ≤ M * ‖h‖ ^ 2 := hnorm_le
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ((M + 1) * (c / (M + 1))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hhc (norm_nonneg _) (by linarith)) (norm_nonneg _)
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)]

/-- Exact `n`-th Fréchet derivative identity `iteratedFDeriv ℝ n (regMult4D m ε) = regMult4DDeriv m hε n`. -/
lemma iteratedFDeriv_regMult4D {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    iteratedFDeriv ℝ n (regMult4D m ε) = regMult4DDeriv m hε n := by
  induction n with
  | zero =>
    funext p; ext v
    rw [iteratedFDeriv_zero_apply, regMult4DDeriv_apply]
    simp [regMult4D]
  | succ n ih =>
    funext p
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (hasFDerivAt_regMult4DDeriv hε n p).fderiv, LinearIsometryEquiv.symm_apply_apply]

lemma contDiff_regMult4D {m : ℕ} {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (regMult4D m ε) := by
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨fun k _ => ?_, fun k _ => ?_⟩
  · rw [iteratedFDeriv_regMult4D hε k]
    exact continuous_iff_continuousAt.mpr fun p => (hasFDerivAt_regMult4DDeriv hε k p).continuousAt
  · rw [iteratedFDeriv_regMult4D hε k]
    exact fun p => (hasFDerivAt_regMult4DDeriv hε k p).differentiableAt

lemma norm_iteratedFDeriv_regMult4D_halfSpace_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {p : Fin m → Momentum} (hp : ∀ j : Fin m, -2 ≤ p j 0) :
    ‖iteratedFDeriv ℝ n (regMult4D m ε) p‖ ≤ (5 * (m : ℝ) * ε) ^ n * Real.exp (4 * (m : ℝ) * ε) := by
  rw [iteratedFDeriv_regMult4D hε n]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [regMult4DDeriv_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ u : Fin (m + 1) → Momentum,
      ‖(regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
        ∏ i : Fin n, regMultPhase m ε u (v i)‖ ≤
      ∫ u : Fin (m + 1) → Momentum,
        regBumpWeight m ε u * ((5 * (m : ℝ) * ε) ^ n * Real.exp (4 * (m : ℝ) * ε) * ∏ i : Fin n, ‖v i‖) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((regBumpWeight_integrable hε).mul_const _) (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : ‖u‖ ≤ ε / 2
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε u), norm_prod]
      have hprod : ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖ ≤ (5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖ := by
        calc ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
            ≤ ∏ i : Fin n, ((5 * (m : ℝ) * ε) * ‖v i‖) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                ((regMultPhase m ε u).le_opNorm (v i)).trans
                  (mul_le_mul_of_nonneg_right (opNorm_regMultPhase_le hε hu) (norm_nonneg _))
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmul := mul_le_mul (norm_exp_regMultPhase_halfSpace_le hu hp) hprod
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      calc regBumpWeight m ε u * ‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
          = regBumpWeight m ε u * (‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖) := by ring
        _ ≤ regBumpWeight m ε u * (Real.exp (4 * (m : ℝ) * ε) * ((5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖)) :=
            mul_le_mul_of_nonneg_left hmul (regBumpWeight_nonneg hε u)
        _ = _ := by ring
    · push Not at hu
      rw [regBumpWeight_eq_zero_of_norm_ge hε hu.le]; simp
  exact hle.trans_eq (by rw [integral_mul_const, regBumpWeight_integral hε, one_mul])

lemma norm_iteratedFDeriv_regMult4D_ball_le {m : ℕ} {ε R : ℝ} (hε : 0 < ε) (n : ℕ)
    {p : Fin m → Momentum} (hp : ‖p‖ ≤ R) :
    ‖iteratedFDeriv ℝ n (regMult4D m ε) p‖ ≤ (5 * (m : ℝ) * ε) ^ n * Real.exp (2 * (m : ℝ) * ε * R) := by
  rw [iteratedFDeriv_regMult4D hε n]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [regMult4DDeriv_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ u : Fin (m + 1) → Momentum,
      ‖(regBumpWeight m ε u : ℂ) * Complex.exp (regMultPhase m ε u p) *
        ∏ i : Fin n, regMultPhase m ε u (v i)‖ ≤
      ∫ u : Fin (m + 1) → Momentum,
        regBumpWeight m ε u * ((5 * (m : ℝ) * ε) ^ n * Real.exp (2 * (m : ℝ) * ε * R) * ∏ i : Fin n, ‖v i‖) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((regBumpWeight_integrable hε).mul_const _) (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : ‖u‖ ≤ ε / 2
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (regBumpWeight_nonneg hε u), norm_prod]
      have hprod : ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖ ≤ (5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖ := by
        calc ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
            ≤ ∏ i : Fin n, ((5 * (m : ℝ) * ε) * ‖v i‖) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                ((regMultPhase m ε u).le_opNorm (v i)).trans
                  (mul_le_mul_of_nonneg_right (opNorm_regMultPhase_le hε hu) (norm_nonneg _))
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmul := mul_le_mul (norm_exp_regMultPhase_ball_le hε hu hp) hprod
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      calc regBumpWeight m ε u * ‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖
          = regBumpWeight m ε u * (‖Complex.exp (regMultPhase m ε u p)‖ * ∏ i : Fin n, ‖regMultPhase m ε u (v i)‖) := by ring
        _ ≤ regBumpWeight m ε u * (Real.exp (2 * (m : ℝ) * ε * R) * ((5 * (m : ℝ) * ε) ^ n * ∏ i : Fin n, ‖v i‖)) :=
            mul_le_mul_of_nonneg_left hmul (regBumpWeight_nonneg hε u)
        _ = _ := by ring
    · push Not at hu
      rw [regBumpWeight_eq_zero_of_norm_ge hε hu.le]; simp
  exact hle.trans_eq (by rw [integral_mul_const, regBumpWeight_integral hε, one_mul])

/-- `halfSpaceCutoff m * regMult4D m ε` has temperate growth. -/
lemma hasTemperateGrowth_halfSpace_regMult4D (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.HasTemperateGrowth (fun p : Fin m → Momentum => halfSpaceCutoff m p * regMult4D m ε p) := by
  refine ⟨(hasTemperateGrowth_halfSpaceCutoff m).1.mul (contDiff_regMult4D hε), fun n => ?_⟩
  choose d_i C_i hCi using fun i : ℕ => (hasTemperateGrowth_halfSpaceCutoff m).2 i
  let d : ℕ := Finset.sup (Finset.range (n + 1)) d_i
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * max (C_i i) 0 *
    ((5 * (m : ℝ) * ε) ^ (n - i) * Real.exp (4 * (m : ℝ) * ε))
  refine ⟨d, max C 0, fun p => ?_⟩
  by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
  · have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
      (f := halfSpaceCutoff m) (g := regMult4D m ε)
      (hasTemperateGrowth_halfSpaceCutoff m).1 (contDiff_regMult4D hε) p (WithTop.coe_le_coe.mpr le_top)
    refine hleib.trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * ‖iteratedFDeriv ℝ i (halfSpaceCutoff m) p‖ *
            ‖iteratedFDeriv ℝ (n - i) (regMult4D m ε) p‖
        ≤ ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * (max (C_i i) 0 * (1 + ‖p‖) ^ d) *
            ((5 * (m : ℝ) * ε) ^ (n - i) * Real.exp (4 * (m : ℝ) * ε)) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (norm_iteratedFDeriv_regMult4D_halfSpace_le hε (n - i) hp) (norm_nonneg _) (by positivity)
          exact (hCi i p).trans (mul_le_mul (le_max_left _ _)
            (pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Finset.le_sup (f := d_i) hi))
            (by positivity) (le_max_right _ _))
      _ = C * (1 + ‖p‖) ^ d := by
          dsimp only [C]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ max C 0 * (1 + ‖p‖) ^ d := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hp
    rcases hp with ⟨j₀, hj₀⟩
    have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
      isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
    have hev : (fun q => halfSpaceCutoff m q * regMult4D m ε q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
        simp [halfSpaceCutoff_eq_zero_of_le hq.le]
    rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_right _ _) (by positivity)

/-- Multiplication CLM on `SchwartzConfig m` by `halfSpaceCutoff m * regMult4D m ε`. -/
def regMult4DCLM (m : ℕ) {ε : ℝ} (_hε : 0 < ε) : SchwartzConfig m →L[ℂ] SchwartzConfig m :=
  SchwartzMap.smulLeftCLM ℂ (fun p => halfSpaceCutoff m p * regMult4D m ε p)

lemma regMult4DCLM_apply {m : ℕ} {ε : ℝ} (hε : 0 < ε) (ψ : SchwartzConfig m) (p : Fin m → Momentum) :
    regMult4DCLM m hε ψ p = halfSpaceCutoff m p * regMult4D m ε p * ψ p := by
  unfold regMult4DCLM
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_halfSpace_regMult4D m hε), smul_eq_mul]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
