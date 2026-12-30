/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanKernel

/-!
# Multidimensional Schwartz–Paley–Wiener Holomorphy, Polynomial Growth, and Spinor Covariance

Proves Fréchet holomorphy, polynomial growth, and real `SL(2, ℂ)` spinor covariance on
`ForwardTube m` for the Fourier–Laplace transform `temperedLaplace m T` of ANY tempered
distribution `T : SchwartzConfig m →L[ℂ] ℂ` with distributional Fourier support inside `(V̄₊)^m`:

1. **Holomorphy (`differentiableOn_temperedLaplace`):** Fréchet `ℂ`-differentiability on
   `ForwardTube m` via the exact second-order exponential remainder factorization
   `e_{z₀ + h} - e_{z₀} - L(h) e_{z₀} = e_{z₀} * (exp(L_p h) - 1 - L_p h)`.
2. **Polynomial Growth (`temperedLaplace_poly_growth`):** Explicit growth bound in `(1 + ‖z‖)` and
   `(1 + (configConeMargin z)⁻¹)` on `ForwardTube m`.
3. **Real `SL(2, ℂ)` Spinor Covariance (`temperedLaplace_sl2c_covariant`):** Transfers real
   `SL(2, ℂ)` distributional spinor covariance directly to `ForwardTube m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal Classical

noncomputable section

/-- **Fourier–Laplace Transform of a Tempered Distribution `T` Supported in `(V̄₊)^m`:**
Evaluates `T ∘ ℱ⁻¹` on the cutoff Laplace Schwartz kernel `laplaceSchwartz m z hz` for
`z ∈ ForwardTube m`. -/
def temperedLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  if hz : z ∈ Spacetime.WightmanTube.ForwardTube m then
    T ((nPointMinkFourierPosCLE m).symm (laplaceSchwartz m z hz))
  else 0

private lemma complex_exp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_comm] using h1.cexp
    have hcont : Continuous fun t : ℝ => w * Complex.exp ((t : ℂ) * w) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    simpa using this.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
    have h1 := Complex.re_le_norm ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg w) ht.2)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma complex_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w) - (s : ℂ) * w)
          (w * (Complex.exp ((t : ℂ) * w) - 1)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
        simpa [mul_comm] using h1.cexp
      simpa [mul_sub] using h2.fun_sub h1
    have hcont : Continuous fun t : ℝ => w * (Complex.exp ((t : ℂ) * w) - 1) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    calc Complex.exp w - 1 - w
        = Complex.exp ((1 : ℝ) * w) - (1 : ℝ) * w - (Complex.exp ((0 : ℝ) * w) - (0 : ℝ) * w) := by
            simp; ring
      _ = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := this.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    have h1 := complex_exp_sub_one_le ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h1
    exact h1.trans (mul_le_mul (mul_le_of_le_one_left (norm_nonneg w) ht.2)
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg w) ht.2))
      (Real.exp_pos _).le (norm_nonneg w))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- **Exact Schwartz–Paley–Wiener Holomorphy Theorem on `ForwardTube m`:**
For ANY tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ`, `temperedLaplace m T` is Fréchet
holomorphic (`DifferentiableOn ℂ`) on `ForwardTube m`. -/
theorem differentiableOn_temperedLaplace {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ) :
    DifferentiableOn ℂ (temperedLaplace m T) (Spacetime.WightmanTube.ForwardTube m) := by
  intro z₀ hz₀
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  have hT_sum : ∀ ψ : SchwartzConfig m, ‖T_hat ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
    intro ψ; refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  let dKernel (h : Fin m → (Fin 4 → ℂ)) : SchwartzConfig m :=
    SchwartzMap.smulLeftCLM ℂ (fun p => phaseCLM h p) (laplaceSchwartz m z₀ hz₀)
  have hdKernel_add (h₁ h₂ : Fin m → (Fin 4 → ℂ)) : dKernel (h₁ + h₂) = dKernel h₁ + dKernel h₂ := by
    ext p
    change SchwartzMap.smulLeftCLM ℂ (fun q => phaseCLM (h₁ + h₂) q) (laplaceSchwartz m z₀ hz₀) p =
      SchwartzMap.smulLeftCLM ℂ (fun q => phaseCLM h₁ q) (laplaceSchwartz m z₀ hz₀) p +
      SchwartzMap.smulLeftCLM ℂ (fun q => phaseCLM h₂ q) (laplaceSchwartz m z₀ hz₀) p
    rw [SchwartzMap.smulLeftCLM_apply_apply (phaseCLM (h₁ + h₂)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (phaseCLM h₁).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (phaseCLM h₂).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, phaseCLM_add, add_mul]
  have hdKernel_smul (c : ℂ) (h : Fin m → (Fin 4 → ℂ)) : dKernel (c • h) = c • dKernel h := by
    ext p
    change SchwartzMap.smulLeftCLM ℂ (fun q => phaseCLM (c • h) q) (laplaceSchwartz m z₀ hz₀) p =
      c * SchwartzMap.smulLeftCLM ℂ (fun q => phaseCLM h q) (laplaceSchwartz m z₀ hz₀) p
    rw [SchwartzMap.smulLeftCLM_apply_apply (phaseCLM (c • h)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (phaseCLM h).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, phaseCLM_smul_left]; ring
  let L : (Fin m → (Fin 4 → ℂ)) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun h => T_hat (dKernel h)
      map_add' := fun h₁ h₂ => by rw [hdKernel_add, map_add]
      map_smul' := fun c h => by rw [hdKernel_smul, map_smul]; rfl }
  obtain ⟨r₀, hr₀_pos, hball_tube⟩ := Metric.isOpen_iff.mp (isOpen_forwardTube m) z₀ hz₀
  set δ := configConeMargin z₀; have hδ_pos : 0 < δ := configConeMargin_pos hz₀
  let r : ℝ := min (min r₀ 1) (δ / (16 * (m : ℝ) + 16))
  have hr_pos : 0 < r := lt_min (lt_min hr₀_pos zero_lt_one) (by positivity)
  have hrem_bd : ∀ K N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : Fin m → (Fin 4 → ℂ)) (hh : ‖h‖ < r),
      let hz : z₀ + h ∈ Spacetime.WightmanTube.ForwardTube m := hball_tube (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hh.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      SchwartzMap.seminorm ℂ K N (laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h) ≤
        B * ‖h‖ ^ 2 := by
    intro K N
    have hcut := hasTemperateGrowth_coneCutoff m
    obtain ⟨k_c, C_c, hC_c_nn, hC_c⟩ := hcut.norm_iteratedFDeriv_le_uniform N
    have hg_bd (j : ℕ) (h : Fin m → (Fin 4 → ℂ)) (hh : ‖h‖ < r) (p : Fin m → Momentum) :
        ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖ ≤
          (4 * (m : ℝ) + 4) ^ (j + 2) * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
            Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2 := by
      have hh1 : ‖h‖ ≤ 1 := hh.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hhδ : ‖h‖ ≤ δ / (16 * (m : ℝ) + 16) := hh.le.trans (min_le_right _ _)
      have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hw_le : ‖phaseCLM h p‖ ≤ (δ / 4) * ∑ k : Fin m, ‖p k‖ := by
        have h1 := norm_phaseCLM_apply_le h p
        have h2 : 4 * ‖h‖ ≤ δ / 4 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (m : ℝ) + 16)).mp hhδ
          nlinarith [hδ_pos, norm_nonneg h, Nat.cast_nonneg (α := ℝ) m]
        calc ‖phaseCLM h p‖ ≤ (4 * ‖h‖) * ∑ k : Fin m, ‖p k‖ := by linarith
          _ ≤ (δ / 4) * ∑ k : Fin m, ‖p k‖ := mul_le_mul_of_nonneg_right h2 hS_nn
      have hLh : ‖phaseCLM h‖ ≤ (4 * (m : ℝ) + 4) * ‖h‖ :=
        (opNorm_phaseCLM_le h).trans (by nlinarith [norm_nonneg h])
      have hexp_w : Real.exp ‖phaseCLM h p‖ ≤ Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) :=
        Real.exp_le_exp.mpr hw_le
      have h4 : (4 : ℝ) ≤ 4 * (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hge1 : 1 ≤ 4 * (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have h1 := (complex_exp_sub_one_sub_le (phaseCLM h p)).trans
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_apply_le h p) 2)
            hexp_w (Real.exp_pos _).le (by positivity))
        have h2 : (4 * (∑ k : Fin m, ‖p k‖) * ‖h‖) ^ 2 ≤
            (4 * (m : ℝ) + 4) ^ 2 * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 * ‖h‖ ^ 2 := by
          calc (4 * (∑ k : Fin m, ‖p k‖) * ‖h‖) ^ 2
              = 4 ^ 2 * (∑ k : Fin m, ‖p k‖) ^ 2 * ‖h‖ ^ 2 := by ring
            _ ≤ (4 * (m : ℝ) + 4) ^ 2 * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 * ‖h‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by norm_num) h4 2)
                  (pow_le_pow_left₀ hS_nn (by linarith) 2) (sq_nonneg _) (by positivity)) (sq_nonneg _)
        calc ‖Complex.exp (phaseCLM h p) - 1 - phaseCLM h p‖
            ≤ (4 * (∑ k : Fin m, ‖p k‖) * ‖h‖) ^ 2 * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) := h1
          _ ≤ ((4 * (m : ℝ) + 4) ^ 2 * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 * ‖h‖ ^ 2) *
                Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (4 * (m : ℝ) + 4) ^ (0 + 2) * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
                Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2 := by ring
      | succ j' =>
        cases j' with
        | zero =>
          rw [norm_iteratedFDeriv_one]
          have hfd : fderiv ℝ (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p =
              (Complex.exp (phaseCLM h p) - 1) • phaseCLM h := by
            have h1 : HasFDerivAt (fun q => Complex.exp (phaseCLM h q))
                (Complex.exp (phaseCLM h p) • phaseCLM h) p := by
              have hc : HasFDerivAt Complex.exp
                  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (phaseCLM h p))) (phaseCLM h p) := by
                have h0 := (Complex.hasDerivAt_exp (phaseCLM h p)).hasFDerivAt.restrictScalars ℝ
                have heq : (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (phaseCLM h p))).restrictScalars ℝ =
                    ContinuousLinearMap.mul ℝ ℂ (Complex.exp (phaseCLM h p)) := by
                  ext v; simp [mul_comm]
                rw [heq] at h0; exact h0
              have hcomp := hc.comp p (phaseCLM h).hasFDerivAt
              have heq2 : (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (phaseCLM h p))).comp (phaseCLM h) =
                  Complex.exp (phaseCLM h p) • phaseCLM h := by
                ext v; simp
              rw [heq2] at hcomp; exact hcomp
            have h2 := (h1.sub (hasFDerivAt_const (1 : ℂ) p)).sub (phaseCLM h).hasFDerivAt
            have heq3 : Complex.exp (phaseCLM h p) • phaseCLM h - 0 - phaseCLM h =
                (Complex.exp (phaseCLM h p) - 1) • phaseCLM h := by
              ext v; simp [sub_mul]
            rw [heq3] at h2
            exact h2.fderiv
          rw [hfd, norm_smul]
          have h1 := (complex_exp_sub_one_le (phaseCLM h p)).trans
            (mul_le_mul (norm_phaseCLM_apply_le h p) hexp_w (Real.exp_pos _).le (by positivity))
          calc ‖Complex.exp (phaseCLM h p) - 1‖ * ‖phaseCLM h‖
              ≤ (4 * (∑ k : Fin m, ‖p k‖) * ‖h‖ * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖)) *
                  ((4 * (m : ℝ) + 4) * ‖h‖) := mul_le_mul h1 hLh (norm_nonneg _) (by positivity)
            _ = (4 * (4 * (m : ℝ) + 4)) * (∑ k : Fin m, ‖p k‖) * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2 := by ring
            _ ≤ (4 * (m : ℝ) + 4) ^ 3 * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
                  Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ hS_nn (by positivity))
                  (Real.exp_pos _).le) (sq_nonneg _)
                · have hsq : 4 ≤ (4 * (m : ℝ) + 4) ^ 2 := by nlinarith [h4]
                  nlinarith [h4, hsq]
                · nlinarith [hS_nn]
        | succ j'' =>
          have hclm0 : iteratedFDeriv ℝ (j'' + 2) (phaseCLM h : (Fin m → Momentum) → ℂ) p = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
            have hfd_eq : fderiv ℝ (phaseCLM h : (Fin m → Momentum) → ℂ) = fun _ => phaseCLM h := by
              funext q; exact (phaseCLM h).hasFDerivAt.fderiv
            rw [hfd_eq, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j''), Pi.zero_apply,
              LinearIsometryEquiv.map_zero]
          have hlin0 : iteratedFDeriv ℝ (j'' + 2) (fun q => (1 : ℂ) + phaseCLM h q) p = 0 := by
            have hadd : (fun q => (1 : ℂ) + phaseCLM h q) = (fun _ => (1 : ℂ)) + (phaseCLM h : (Fin m → Momentum) → ℂ) := rfl
            rw [hadd, iteratedFDeriv_add_apply (contDiff_const.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              ((phaseCLM h).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), hclm0, Pi.zero_apply, add_zero]
          have hsub_eq : (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) =
              (Complex.exp ∘ ⇑(phaseCLM h)) - (fun q => (1 : ℂ) + phaseCLM h q) := by
            funext q; simp [sub_sub]
          rw [hsub_eq, iteratedFDeriv_sub_apply
            ((contDiff_cexp_real.comp (phaseCLM h).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            ((contDiff_const.add (phaseCLM h).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            hlin0, sub_zero]
          have hbd1 := norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM h) (j'' + 2) p
          have hcexp_le : ‖Complex.exp (phaseCLM h p)‖ ≤ Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) := by
            rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hw_le)
          have hpow_h : ‖h‖ ^ (j'' + 2) ≤ ‖h‖ ^ 2 :=
            pow_le_pow_of_le_one (norm_nonneg h) hh1 (by omega)
          calc ‖iteratedFDeriv ℝ (j'' + 2) (fun q => Complex.exp (phaseCLM h q)) p‖
              ≤ ‖phaseCLM h‖ ^ (j'' + 2) * ‖Complex.exp (phaseCLM h p)‖ := hbd1
            _ ≤ ((4 * (m : ℝ) + 4) * ‖h‖) ^ (j'' + 2) * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hLh _) hcexp_le (norm_nonneg _) (by positivity)
            _ = (4 * (m : ℝ) + 4) ^ (j'' + 2) * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ (j'' + 2) := by
                rw [mul_pow]; ring
            _ ≤ (4 * (m : ℝ) + 4) ^ (j'' + 2 + 2) * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
                  Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hpow_h (pow_nonneg (norm_nonneg h) _) (by positivity)
                calc (4 * (m : ℝ) + 4) ^ (j'' + 2)
                    ≤ (4 * (m : ℝ) + 4) ^ (j'' + 2 + 2) := pow_le_pow_right₀ hge1 (by omega)
                  _ ≤ (4 * (m : ℝ) + 4) ^ (j'' + 2 + 2) * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 :=
                      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    let B : ℝ := Real.exp (6 * (m : ℝ) * ‖z₀‖) *
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
        (∑ i ∈ Finset.range (N - j + 1), ((N - j).choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (N - j - i)) *
        (4 * (m : ℝ) + 4) ^ (j + 2) *
        ((Nat.factorial (K + k_c + 2) : ℝ) * Real.exp (3 * δ / 4) / (3 * δ / 4) ^ (K + k_c + 2))
    refine ⟨B, mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => by positivity), fun h hh => ?_⟩
    intro hz
    refine SchwartzMap.seminorm_le_bound ℂ K N _ (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => by positivity)) (sq_nonneg _)) fun p => ?_
    have hfn : (⇑(laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h) : (Fin m → Momentum) → ℂ) =
        fun q => laplaceSchwartz m z₀ hz₀ q * (Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) := by
      funext q
      change coneCutoff m q * Complex.exp (phaseCLM (z₀ + h) q) -
          coneCutoff m q * Complex.exp (phaseCLM z₀ q) -
          SchwartzMap.smulLeftCLM ℂ (fun p => phaseCLM h p) (laplaceSchwartz m z₀ hz₀) q = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (phaseCLM h).hasTemperateGrowth, smul_eq_mul,
        laplaceSchwartz_apply, phaseCLM_add, Complex.exp_add]; ring
    by_cases hsupp : p ∈ tsupport (coneCutoff m)
    · have hnorm_exp0 : ‖Complex.exp (phaseCLM z₀ p)‖ ≤
          Real.exp (6 * (m : ℝ) * ‖z₀‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) := by
        have hclosed : IsClosed { q : Fin m → Momentum |
            ‖Complex.exp (phaseCLM z₀ q)‖ ≤ Real.exp (6 * (m : ℝ) * ‖z₀‖) * Real.exp (-δ * ∑ k : Fin m, ‖q k‖) } :=
          isClosed_le (continuous_norm.comp (Complex.continuous_exp.comp (phaseCLM z₀).continuous)) (by fun_prop)
        exact closure_minimal (fun q hq => norm_cexp_phaseCLM_of_coneCutoff_ne_zero hz₀ hq) hclosed hsupp
      have hS_nn : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hp_le_S : ‖p‖ ≤ ∑ k : Fin m, ‖p k‖ :=
        (pi_norm_le_iff_of_nonneg hS_nn).mpr fun k =>
          Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ k)
      have hlap_d (r' : ℕ) (hr' : r' ≤ N) :
          ‖iteratedFDeriv ℝ r' (laplaceSchwartz m z₀ hz₀) p‖ ≤
            (∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (r' - i)) *
              (1 + ‖p‖) ^ k_c * Real.exp (6 * (m : ℝ) * ‖z₀‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖) := by
        have hl := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hcut.1
          (contDiff_cexp_real.comp (phaseCLM z₀).contDiff) p (n := r') (WithTop.coe_le_coe.mpr le_top)
        refine hl.trans ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hr'
        have h1 := hC_c i hi_le p
        have h2 := (norm_iteratedFDeriv_cexp_comp_CLM (phaseCLM z₀) (r' - i) p).trans
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (opNorm_phaseCLM_le z₀) (r' - i))
            hnorm_exp0 (norm_nonneg _) (by positivity))
        calc (r'.choose i : ℝ) * ‖iteratedFDeriv ℝ i (coneCutoff m) p‖ *
              ‖iteratedFDeriv ℝ (r' - i) (fun q => Complex.exp (phaseCLM z₀ q)) p‖
            ≤ (r'.choose i : ℝ) * (C_c * (1 + ‖p‖) ^ k_c) *
                ((4 * (m : ℝ) * ‖z₀‖) ^ (r' - i) * (Real.exp (6 * (m : ℝ) * ‖z₀‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hleib : ‖iteratedFDeriv ℝ N (⇑(laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h)) p‖ ≤
          ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
            ‖iteratedFDeriv ℝ (N - j) (laplaceSchwartz m z₀ hz₀) p‖ *
            ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖ := by
        rw [hfn]
        have hcd_g : ContDiff ℝ (⊤ : ℕ∞) (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) :=
          ((contDiff_cexp_real.comp (phaseCLM h).contDiff).sub contDiff_const).sub (phaseCLM h).contDiff
        have hl := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) ((laplaceSchwartz m z₀ hz₀).smooth ⊤) hcd_g p (n := N)
          (WithTop.coe_le_coe.mpr le_top)
        refine hl.trans_eq ?_
        rw [← Finset.sum_range_reflect (fun i => (N.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (laplaceSchwartz m z₀ hz₀) p‖ *
          ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖) (N + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : N + 1 - 1 - j = N - j := by omega
        have hsub2 : N - (N - j) = j := by omega
        rw [hsub, hsub2, Nat.choose_symm hj_le]
      have hpoly3 : ‖p‖ ^ K * (1 + ‖p‖) ^ k_c * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
          (Real.exp (-δ * ∑ k : Fin m, ‖p k‖) * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖)) ≤
          (Nat.factorial (K + k_c + 2) : ℝ) * Real.exp (3 * δ / 4) / (3 * δ / 4) ^ (K + k_c + 2) := by
        rw [← Real.exp_add, show -δ * ∑ k : Fin m, ‖p k‖ + δ / 4 * ∑ k : Fin m, ‖p k‖ =
          -(3 * δ / 4) * ∑ k : Fin m, ‖p k‖ by ring]
        calc _ ≤ (1 + ∑ k : Fin m, ‖p k‖) ^ (K + k_c + 2) * Real.exp (-(3 * δ / 4) * ∑ k : Fin m, ‖p k‖) := by
              rw [pow_add, pow_add]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K)
                (pow_le_pow_left₀ (by positivity) (by linarith) k_c) (by positivity) (by positivity))
                (by positivity)) (Real.exp_pos _).le
          _ ≤ _ := poly_mul_exp_neg_le (by positivity : 0 < 3 * δ / 4) hS_nn (K + k_c + 2)
      calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (⇑(laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h)) p‖
          ≤ ‖p‖ ^ K * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
              ‖iteratedFDeriv ℝ (N - j) (laplaceSchwartz m z₀ hz₀) p‖ *
              ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖ :=
            mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) K)
        _ = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
              (‖p‖ ^ K * ‖iteratedFDeriv ℝ (N - j) (laplaceSchwartz m z₀ hz₀) p‖ *
                ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ B * ‖h‖ ^ 2 := by
            dsimp only [B]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            have hl1 := hlap_d (N - j) (Nat.sub_le N j)
            have hg1 := hg_bd j h hh p
            have hstep : ‖p‖ ^ K * ‖iteratedFDeriv ℝ (N - j) (laplaceSchwartz m z₀ hz₀) p‖ *
                ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖ ≤
                Real.exp (6 * (m : ℝ) * ‖z₀‖) *
                  (∑ i ∈ Finset.range (N - j + 1), ((N - j).choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (N - j - i)) *
                  (4 * (m : ℝ) + 4) ^ (j + 2) *
                  ((Nat.factorial (K + k_c + 2) : ℝ) * Real.exp (3 * δ / 4) / (3 * δ / 4) ^ (K + k_c + 2)) * ‖h‖ ^ 2 := by
              calc _ ≤ ‖p‖ ^ K * ((∑ i ∈ Finset.range (N - j + 1), ((N - j).choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (N - j - i)) *
                      (1 + ‖p‖) ^ k_c * Real.exp (6 * (m : ℝ) * ‖z₀‖) * Real.exp (-δ * ∑ k : Fin m, ‖p k‖)) *
                    ((4 * (m : ℝ) + 4) ^ (j + 2) * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
                      Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖) * ‖h‖ ^ 2) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hl1 (pow_nonneg (norm_nonneg p) K)) hg1
                      (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg p) K)
                        (mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
                          (Real.exp_pos _).le) (Real.exp_pos _).le))
                _ = Real.exp (6 * (m : ℝ) * ‖z₀‖) *
                      (∑ i ∈ Finset.range (N - j + 1), ((N - j).choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (N - j - i)) *
                      (4 * (m : ℝ) + 4) ^ (j + 2) *
                      (‖p‖ ^ K * (1 + ‖p‖) ^ k_c * (1 + ∑ k : Fin m, ‖p k‖) ^ 2 *
                        (Real.exp (-δ * ∑ k : Fin m, ‖p k‖) * Real.exp ((δ / 4) * ∑ k : Fin m, ‖p k‖))) * ‖h‖ ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly3
                      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)))
                      (sq_nonneg _)
            calc (N.choose j : ℝ) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ (N - j) (laplaceSchwartz m z₀ hz₀) p‖ *
                    ‖iteratedFDeriv ℝ j (fun q => Complex.exp (phaseCLM h q) - 1 - phaseCLM h q) p‖)
                ≤ (N.choose j : ℝ) * (Real.exp (6 * (m : ℝ) * ‖z₀‖) *
                    (∑ i ∈ Finset.range (N - j + 1), ((N - j).choose i : ℝ) * C_c * (4 * (m : ℝ) * ‖z₀‖) ^ (N - j - i)) *
                    (4 * (m : ℝ) + 4) ^ (j + 2) *
                    ((Nat.factorial (K + k_c + 2) : ℝ) * Real.exp (3 * δ / 4) / (3 * δ / 4) ^ (K + k_c + 2)) * ‖h‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
              _ = _ := by ring
    · have hopen : IsOpen (tsupport (coneCutoff m))ᶜ := isClosed_closure.isOpen_compl
      have hev : (⇑(laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hsupp) fun q hq => by
          have h0 : coneCutoff m q = 0 := by by_contra hne; exact hq (subset_closure hne)
          change (⇑(laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h)) q = 0
          rw [hfn]; dsimp only; rw [laplaceSchwartz_apply, h0, zero_mul, zero_mul]
      rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)) (sq_nonneg _)
  choose B hB_nn hB using hrem_bd
  let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B kn.1 kn.2
  have hB_tot_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hB_nn kn.1 kn.2)
  have hfd : HasFDerivAt (temperedLaplace m T) L z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let r' : ℝ := min r (c / (B_tot + 1))
    have hr'_pos : 0 < r' := lt_min hr_pos (by positivity)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Fin m → (Fin 4 → ℂ)) hr'_pos) fun h hh => ?_
    have hh' : ‖h‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hh_r : ‖h‖ < r := hh'.trans_le (min_le_left _ _)
    have hh_c : ‖h‖ < c / (B_tot + 1) := hh'.trans_le (min_le_right _ _)
    have hz : z₀ + h ∈ Spacetime.WightmanTube.ForwardTube m := hball_tube (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh_r.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdiff_eq : temperedLaplace m T (z₀ + h) - temperedLaplace m T z₀ - L h =
        T_hat (laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h) := by
      simp only [temperedLaplace, dif_pos hz, dif_pos hz₀, L, map_sub]; rfl
    rw [hdiff_eq]
    have h1 := (hT_sum _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun kn _ => hB kn.1 kn.2 h hh_r) C_T.coe_nonneg)
    rw [← Finset.sum_mul, ← mul_assoc] at h1
    have h2 : B_tot * ‖h‖ ≤ c := by
      have := (lt_div_iff₀ (by positivity : 0 < B_tot + 1)).mp hh_c
      nlinarith [norm_nonneg h]
    calc ‖T_hat (laplaceSchwartz m (z₀ + h) hz - laplaceSchwartz m z₀ hz₀ - dKernel h)‖
        ≤ B_tot * ‖h‖ ^ 2 := h1
      _ = (B_tot * ‖h‖) * ‖h‖ := by rw [sq]; ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
  exact hfd.differentiableAt.differentiableWithinAt

/-- **Exponential-Free Polynomial Growth of `temperedLaplace m T` on `ForwardTube m`:**
For any tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ` with forward-cone Fourier support
(`HasForwardConeFourierSupport m T`), there exist `C ≥ 0` and `P, Q : ℕ` such that
`‖temperedLaplace m T z‖ ≤ C * (1 + ‖z‖)^P * (1 + (configConeMargin z)⁻¹)^Q` for ALL
`z ∈ ForwardTube m` — with zero exponential factor in either `Re z` or `Im z`. -/
theorem temperedLaplace_poly_growth {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) :
    ∃ (C : ℝ) (P Q : ℕ), 0 ≤ C ∧
      ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
        ‖temperedLaplace m T z‖ ≤
          C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q := by
  let T_hat : SchwartzConfig m →L[ℂ] ℂ := T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  choose Ckn Pkn Qkn hCkn_nn hCkn using fun kn : ℕ × ℕ => seminorm_laplaceSchwartzAdaptive_le m kn.1 kn.2
  let P : ℕ := s.sup (fun kn => Pkn kn)
  let Q : ℕ := s.sup (fun kn => Qkn kn)
  let C : ℝ := (C_T : ℝ) * ∑ kn ∈ s, Ckn kn
  refine ⟨C, P, Q, mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hCkn_nn kn), fun z hz => ?_⟩
  rw [temperedLaplace, dif_pos hz]
  -- By forward-cone support of `T`, replacing `coneCutoff m` with `coneCutoffScale m (adaptiveBuffer z)`
  -- leaves `T_hat` unchanged.
  have hswap : T_hat (laplaceSchwartz m z hz) = T_hat (laplaceSchwartzAdaptive m z hz) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hsupp (laplaceSchwartz m z hz - laplaceSchwartzAdaptive m z hz) ?_
    set d := adaptiveBuffer z; have hd : 0 < d := adaptiveBuffer_pos z
    let U : Set (Fin m → Momentum) := coneOpenNbhd m 1 ∩ coneOpenNbhd m d
    have hU_open : IsOpen U := (isOpen_coneOpenNbhd m 1).inter (isOpen_coneOpenNbhd m d)
    have hU_zero : ∀ p ∈ U, (laplaceSchwartz m z hz - laplaceSchwartzAdaptive m z hz) p = 0 := by
      intro p ⟨hp1, hp2⟩
      change laplaceSchwartz m z hz p - laplaceSchwartzAdaptive m z hz p = 0
      rw [laplaceSchwartz_apply, laplaceSchwartzAdaptive_apply]
      unfold coneCutoff
      rw [coneCutoffScale_eq_one_of_mem_nbhd hp1, coneCutoffScale_eq_one_of_mem_nbhd hp2, sub_self]
    refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
    have hpU : p ∈ U := ⟨fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp_cone k),
      fun k => closedForwardCone_subset_coneOpenNbhd1 hd (hp_cone k)⟩
    have hsub : Function.support (⇑(laplaceSchwartz m z hz - laplaceSchwartzAdaptive m z hz)) ⊆ Uᶜ :=
      fun q hq hqU => hq (hU_zero q hqU)
    exact closure_minimal hsub hU_open.isClosed_compl hp_tsupp hpU
  change ‖T_hat (laplaceSchwartz m z hz)‖ ≤ _
  rw [hswap]
  have hsum : ‖T_hat (laplaceSchwartzAdaptive m z hz)‖ ≤
      (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 (laplaceSchwartzAdaptive m z hz) := by
    refine (hT_bd _).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  have hδ : 0 < configConeMargin z := configConeMargin_pos hz
  refine hsum.trans ?_
  dsimp only [C]; rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun kn hkn => ?_
  rw [← mul_assoc]
  refine (hCkn kn z hz).trans ?_
  have h1 : (1 + ‖z‖) ^ Pkn kn ≤ (1 + ‖z‖) ^ P :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Finset.le_sup (f := fun kn => Pkn kn) hkn)
  have h2 : (1 + (configConeMargin z)⁻¹) ^ Qkn kn ≤ (1 + (configConeMargin z)⁻¹) ^ Q :=
    pow_le_pow_right₀ (by linarith [inv_pos.mpr hδ]) (Finset.le_sup (f := fun kn => Qkn kn) hkn)
  have hCnn := hCkn_nn kn
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCnn) h2 (by positivity) (by positivity)

private lemma phaseCLM_real_sl2c {m : ℕ} (A : SL2C) (p : Fin m → Momentum)
    (z : Fin m → (Fin 4 → ℂ)) :
    phaseCLM (sl2cPairActConfig (realSL2CEmbed A) z) p = phaseCLM z (sl2ActConfig A⁻¹ p) := by
  have hact : sl2cPairActConfig (realSL2CEmbed A) z =
      complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z := by
    rw [sl2cPairActConfig_real, sl2cPairToComplexLorentz_real]
  rw [hact, phaseCLM_apply, phaseCLM_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hof : ofRealVec (sl2Act A (sl2Act A⁻¹ (p k))) =
      (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ ofRealVec (sl2Act A⁻¹ (p k)) := by
    have h := congr_fun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => sl2Act A⁻¹ (p k))) 0
    simpa [complexLorentzActConfig, ofRealConfig] using h.symm
  have hcancel : sl2Act A (sl2Act A⁻¹ (p k)) = p k := by rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  rw [← hcancel, hof]
  exact complexLorentz_preserves_bilin (sl2cPairToComplexLorentz (A, sl2cConj A))
    (ofRealVec (sl2Act A⁻¹ (p k))) (z k)

private lemma sl2cPairActConfig_real_mem_forwardTube {m : ℕ} (A : SL2C)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    sl2cPairActConfig (realSL2CEmbed A) z ∈ Spacetime.WightmanTube.ForwardTube m := by
  have hact : sl2cPairActConfig (realSL2CEmbed A) z =
      complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z := by
    rw [sl2cPairActConfig_real, sl2cPairToComplexLorentz_real]
  rw [hact]; intro k
  have him : imVec (complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z k) =
      sl2Act A (imVec (z k)) := by
    have h := congr_fun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => imVec (z k))) 0
    have hre := congr_fun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => reVec (z k))) 0
    have hsplit : z k = ofRealVec (reVec (z k)) + I • ofRealVec (imVec (z k)) := by
      ext μ; apply Complex.ext <;> simp [ofRealVec, reVec, imVec]
    have hlin : (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ z k =
        ofRealVec (sl2Act A (reVec (z k))) + I • ofRealVec (sl2Act A (imVec (z k))) := by
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      have h1 : (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ ofRealVec (reVec (z k)) =
          ofRealVec (sl2Act A (reVec (z k))) := by simpa [complexLorentzActConfig, ofRealConfig] using hre
      have h2 : (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ ofRealVec (imVec (z k)) =
          ofRealVec (sl2Act A (imVec (z k))) := by simpa [complexLorentzActConfig, ofRealConfig] using h
      rw [h1, h2]
    ext μ; change (((sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ z k) μ).im = _; rw [hlin]
    simp [ofRealVec]
  rw [him]; exact forwardCone_sl2Act_invariant A (hz k)

/-- **Real `SL(2, ℂ)` Spinor Covariance on `ForwardTube m`:**
If `W : (Fin (m + 1) → Fin d) → SchwartzConfig m →L[ℂ] ℂ` has forward-cone Fourier support and
satisfies real `SL(2, ℂ)` distributional spinor covariance, then `temperedLaplace m (W ·)` is
real-`SL(2, ℂ)`-covariant on `ForwardTube m`. -/
theorem temperedLaplace_sl2c_covariant {d m : ℕ} {ρ : SpinorRep d}
    {W : (Fin (m + 1) → Fin d) → SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : ∀ α, HasForwardConeFourierSupport m (W α))
    (A : SL2C)
    (hcov : ∀ (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m),
      W α (sl2ActSchwartz m A φ) =
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * W β φ)
    (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    temperedLaplace m (W α) (sl2cPairActConfig (realSL2CEmbed A) z) =
      spinorProdAction ρ (realSL2CEmbed A) (fun β => temperedLaplace m (W β)) α z := by
  have hzA := sl2cPairActConfig_real_mem_forwardTube A hz
  rw [temperedLaplace, dif_pos hzA]
  have hdiff0 : W α ((nPointMinkFourierPosCLE m).symm
      (laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz))) = 0 := by
    refine hsupp α _ ?_
    let U : Set (Fin m → Momentum) := coneOpenNbhd m 1 ∩ (sl2ActConfig A⁻¹) ⁻¹' coneOpenNbhd m 1
    have hU_open : IsOpen U := (isOpen_coneOpenNbhd m 1).inter
      ((isOpen_coneOpenNbhd m 1).preimage (continuous_sl2ActConfig A⁻¹))
    have hU_zero : ∀ p ∈ U, (laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz)) p = 0 := by
      intro p ⟨hp1, hp2⟩
      change laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA p -
        sl2ActSchwartz m A (laplaceSchwartz m z hz) p = 0
      rw [sl2ActSchwartz_apply, laplaceSchwartz_apply, laplaceSchwartz_apply, phaseCLM_real_sl2c]
      unfold coneCutoff
      rw [coneCutoffScale_eq_one_of_mem_nbhd hp1, coneCutoffScale_eq_one_of_mem_nbhd hp2, sub_self]
    refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
    have hpU : p ∈ U := ⟨fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp_cone k),
      fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one
        ((sl2Act_mem_closedForwardCone_iff A⁻¹ (p k)).mpr (hp_cone k))⟩
    have hsub : Function.support (⇑(laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz))) ⊆ Uᶜ := fun q hq hqU => hq (hU_zero q hqU)
    exact closure_minimal hsub hU_open.isClosed_compl hp_tsupp hpU
  rw [map_sub, map_sub, sub_eq_zero] at hdiff0
  rw [hdiff0, nPointMinkFourierPosCLE_symm_sl2ActSchwartz, hcov α]
  unfold spinorProdAction
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only [temperedLaplace]; rw [dif_pos hz]

end
end SymmetryPhysics.Spacetime.Wightman
