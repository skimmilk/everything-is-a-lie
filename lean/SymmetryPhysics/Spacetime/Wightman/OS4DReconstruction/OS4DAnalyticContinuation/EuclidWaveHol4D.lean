/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidWaveSchwartz4D

/-!
# Right-Polytube Holomorphy of Tempered Distributions on `euclidWaveSchwartz`

Proves `differentiableOn_apply_euclidWaveSchwartz`: for any tempered distribution
`T : SchwartzConfig m →L[ℂ] ℂ` and any spatial Schwartz function `g`, the map
`w ↦ T (euclidWaveSchwartz m w hw g)` is Fréchet `ℂ`-differentiable on `RightPolytube (Fin m)`,
and hence vanishes on all of `RightPolytube (Fin m)` whenever it vanishes on all real
`τ ∈ (0, ∞)^m` (`apply_euclidWaveSchwartz_eq_zero_of_real`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical FourierTransform

noncomputable section

private lemma complex_exp_sub_one_le' (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_comm] using h1.cexp
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ =>
      w * Complex.exp ((t : ℂ) * w)).intervalIntegrable 0 1)).symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
    have h1 := Complex.re_le_norm ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg w) ht.2)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma complex_exp_sub_one_sub_le' (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hftc : Complex.exp w - 1 - w = ∫ t in (0 : ℝ)..1, w * (Complex.exp ((t : ℂ) * w) - 1) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w) - (s : ℂ) * w)
          (w * (Complex.exp ((t : ℂ) * w) - 1)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_sub, mul_comm] using h1.cexp.fun_sub h1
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
    have h1 := complex_exp_sub_one_le' ((t : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at h1
    exact h1.trans (mul_le_mul (mul_le_of_le_one_left (norm_nonneg w) ht.2)
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg w) ht.2)) (Real.exp_pos _).le (norm_nonneg w))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Quadratic remainder derivative bound for `q ↦ exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q`. -/
private lemma norm_iteratedFDeriv_timeExp_rem_le {m : ℕ} {r₀ : ℝ} (_hr₀ : 0 < r₀)
    {h : Fin m → ℂ} (hh1 : ‖h‖ ≤ 1) (hhr : ‖h‖ ≤ r₀ / 2) (j : ℕ) (p : Fin m → Momentum) :
    ‖iteratedFDeriv ℝ j (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) p‖ ≤
      ((m : ℝ) + 1) ^ (j + 4) * (1 + ‖p‖) ^ 2 *
        Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ 2 := by
  have hS_nn : 0 ≤ ∑ k : Fin m, |p k 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS_le : 1 + ∑ k : Fin m, |p k 0| ≤ ((m : ℝ) + 1) * (1 + ‖p‖) := by
    have hs : ∑ k : Fin m, |p k 0| ≤ (m : ℝ) * ‖p‖ :=
      (Finset.sum_le_sum fun k _ => by
        have h1 : ‖p k 0‖ ≤ ‖p‖ := (norm_le_pi_norm (p k) 0).trans (norm_le_pi_norm p k)
        simpa [Real.norm_eq_abs] using h1).trans_eq (by simp)
    nlinarith [norm_nonneg p, Nat.cast_nonneg (α := ℝ) m]
  have hS_sq : (1 + ∑ k : Fin m, |p k 0|) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (1 + ‖p‖) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hS_le 2).trans_eq (mul_pow _ _ 2)
  have hL_le : ‖timeExpPhaseCLM h‖ ≤ ((m : ℝ) + 1) * ‖h‖ :=
    (opNorm_timeExpPhaseCLM_le h).trans (by nlinarith [norm_nonneg h])
  have hexp_le : Real.exp ‖timeExpPhaseCLM h p‖ ≤ Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) :=
    Real.exp_le_exp.mpr ((norm_timeExpPhaseCLM_apply_le h p).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hhr hS_nn))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h1 := (complex_exp_sub_one_sub_le' (timeExpPhaseCLM h p)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_timeExpPhaseCLM_apply_le h p) 2)
        hexp_le (Real.exp_pos _).le (by positivity))
    have h2 : ((∑ k : Fin m, |p k 0|) * ‖h‖) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 * (1 + ‖p‖) ^ 2 * ‖h‖ ^ 2 := by
      rw [mul_pow]
      have hsq1 : (∑ k : Fin m, |p k 0|) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (1 + ‖p‖) ^ 2 :=
        (pow_le_pow_left₀ hS_nn (by linarith) 2).trans hS_sq
      have hsq2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (hsq1.trans (mul_le_mul_of_nonneg_right hsq2 (by positivity))) (sq_nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (by ring))
  | succ j' =>
    cases j' with
    | zero =>
      rw [norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) p =
          (Complex.exp (timeExpPhaseCLM h p) - 1) • timeExpPhaseCLM h := by
        have hce : HasFDerivAt (fun q => Complex.exp (timeExpPhaseCLM h q))
            (Complex.exp (timeExpPhaseCLM h p) • timeExpPhaseCLM h) p := by
          have h1 := ((Complex.hasDerivAt_exp (timeExpPhaseCLM h p)).hasFDerivAt.restrictScalars ℝ).comp p
            (timeExpPhaseCLM h).hasFDerivAt
          exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])
        have hsub := (hce.fun_sub (hasFDerivAt_const (1 : ℂ) p)).fun_sub (timeExpPhaseCLM h).hasFDerivAt
        rw [hsub.fderiv]; ext v; simp [sub_mul]
      rw [hfd, norm_smul]
      have h1 := mul_le_mul (complex_exp_sub_one_le' (timeExpPhaseCLM h p)) hL_le (norm_nonneg _) (by positivity)
      have hlin : ‖timeExpPhaseCLM h p‖ ≤ ((m : ℝ) + 1) ^ 2 * (1 + ‖p‖) ^ 2 * ‖h‖ :=
        (norm_timeExpPhaseCLM_apply_le h p).trans (mul_le_mul_of_nonneg_right
          ((by nlinarith [hS_nn] : ∑ k : Fin m, |p k 0| ≤ (1 + ∑ k : Fin m, |p k 0|) ^ 2).trans hS_sq) (norm_nonneg _))
      have hpow5 : ((m : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + 1) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
      refine h1.trans ?_
      calc ‖timeExpPhaseCLM h p‖ * Real.exp ‖timeExpPhaseCLM h p‖ * (((m : ℝ) + 1) * ‖h‖)
          ≤ (((m : ℝ) + 1) ^ 2 * (1 + ‖p‖) ^ 2 * ‖h‖) * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) *
              (((m : ℝ) + 1) * ‖h‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)) (by positivity)
        _ = ((m : ℝ) + 1) ^ 3 * ((1 + ‖p‖) ^ 2 * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ 2) := by ring
        _ ≤ ((m : ℝ) + 1) ^ 5 * ((1 + ‖p‖) ^ 2 * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow5 (by positivity)
        _ = ((m : ℝ) + 1) ^ (0 + 1 + 4) * (1 + ‖p‖) ^ 2 * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ 2 := by
            rw [show (0 + 1 + 4 : ℕ) = 5 by norm_num]; ring
    | succ k' =>
      have heq_f : iteratedFDeriv ℝ (k' + 2) (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) p =
          iteratedFDeriv ℝ (k' + 2) (fun q => Complex.exp (timeExpPhaseCLM h q)) p := by
        have hce : ContDiff ℝ (⊤ : ℕ∞) (fun q => Complex.exp (timeExpPhaseCLM h q)) :=
          contDiff_cexp_real.comp (timeExpPhaseCLM h).contDiff
        have haff : ContDiff ℝ (⊤ : ℕ∞) (fun q => (1 : ℂ) + timeExpPhaseCLM h q) :=
          contDiff_const.add (timeExpPhaseCLM h).contDiff
        have hsplit : (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) =
            (fun q => Complex.exp (timeExpPhaseCLM h q)) - fun q => (1 : ℂ) + timeExpPhaseCLM h q := by
          funext q; simp [sub_sub]
        rw [hsplit, iteratedFDeriv_sub_apply (hce.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (haff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
        have hzero : iteratedFDeriv ℝ (k' + 2) (fun q => (1 : ℂ) + timeExpPhaseCLM h q) p = 0 := by
          rw [show (fun q => (1 : ℂ) + timeExpPhaseCLM h q) = (fun _ => (1 : ℂ)) + ⇑(timeExpPhaseCLM h) from rfl,
            iteratedFDeriv_add_apply (contDiff_const.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
            ((timeExpPhaseCLM h).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
            iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
          rw [show (k' + 2 : ℕ) = (k' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
          have hfL : fderiv ℝ (⇑(timeExpPhaseCLM h)) = fun _ => timeExpPhaseCLM h := by
            funext q; exact (timeExpPhaseCLM h).fderiv
          rw [Function.comp_apply, hfL, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
            LinearIsometryEquiv.map_zero]
        rw [hzero, sub_zero]
      rw [heq_f]
      have hce := norm_iteratedFDeriv_cexp_comp_CLM (timeExpPhaseCLM h) (k' + 2) p
      have hnorm_e : ‖Complex.exp (timeExpPhaseCLM h p)‖ ≤ Real.exp ‖timeExpPhaseCLM h p‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm _)
      have hpow_h : ‖h‖ ^ (k' + 2) ≤ ‖h‖ ^ 2 := by
        rw [pow_add]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hh1)
      have hpow_m : ((m : ℝ) + 1) ^ (k' + 2) ≤ ((m : ℝ) + 1) ^ (k' + 2 + 4) :=
        pow_le_pow_right₀ hm1 (by omega)
      have h1p : (1 : ℝ) ≤ (1 + ‖p‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg p])
      calc ‖iteratedFDeriv ℝ (k' + 2) (fun q => Complex.exp (timeExpPhaseCLM h q)) p‖
          ≤ ‖timeExpPhaseCLM h‖ ^ (k' + 2) * ‖Complex.exp (timeExpPhaseCLM h p)‖ := hce
        _ ≤ (((m : ℝ) + 1) * ‖h‖) ^ (k' + 2) * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL_le _) (hnorm_e.trans hexp_le) (norm_nonneg _) (by positivity)
        _ = ((m : ℝ) + 1) ^ (k' + 2) * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ (k' + 2) := by rw [mul_pow]; ring
        _ ≤ ((m : ℝ) + 1) ^ (k' + 2 + 4) * ((1 + ‖p‖) ^ 2 * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|)) * ‖h‖ ^ 2 :=
            mul_le_mul (mul_le_mul hpow_m (le_mul_of_one_le_left (Real.exp_pos _).le h1p) (Real.exp_pos _).le (by positivity))
              hpow_h (by positivity) (by positivity)
        _ = _ := by ring

/-- Exact `ℂ`-Fréchet differentiability of `w ↦ T (euclidWaveSchwartz m w hw g)` on `RightPolytube (Fin m)`
for EVERY tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ`. -/
theorem differentiableOn_apply_euclidWaveSchwartz {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    DifferentiableOn ℂ (fun w : Fin m → ℂ =>
      if hw : w ∈ RightPolytube (Fin m) then T (euclidWaveSchwartz m w hw g) else 0)
      (RightPolytube (Fin m)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ w : Fin 0 → ℂ,
        (if hw : w ∈ RightPolytube (Fin 0) then T (euclidWaveSchwartz 0 w hw g) else 0) =
        T (euclidWaveSchwartz 0 Fin.elim0 (fun j => j.elim0) g) := fun w => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      have hmem : (Fin.elim0 : Fin 0 → ℂ) ∈ RightPolytube (Fin 0) := fun j => j.elim0
      subst hw; rw [dif_pos hmem]
    simp_rw [hconst]; exact differentiableOn_const _
  · obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
    have hT_sum (ψ : SchwartzConfig m) :
        ‖T ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
      refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
      exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun kn hkn =>
        Finset.single_le_sum (fun _ _ => apply_nonneg _ _) hkn
    intro w₀ hw₀
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0))
    let r₀ : ℝ := (Finset.univ.inf' hne fun j => (w₀ j).re) / 2
    have hr₀ : 0 < r₀ := half_pos ((Finset.lt_inf'_iff _).mpr fun j _ => hw₀ j)
    have hre_ge (j : Fin m) : 2 * r₀ ≤ (w₀ j).re := by
      have h1 : Finset.univ.inf' hne (fun i => (w₀ i).re) ≤ (w₀ j).re := Finset.inf'_le _ (Finset.mem_univ j)
      dsimp only [r₀]; linarith
    let e0 : SchwartzConfig m := euclidWaveSchwartz m w₀ hw₀ g
    let dKernel (h : Fin m → ℂ) : SchwartzConfig m :=
      SchwartzMap.smulLeftCLM ℂ (fun p => timeExpPhaseCLM h p) e0
    have hd_add (h₁ h₂ : Fin m → ℂ) : dKernel (h₁ + h₂) = dKernel h₁ + dKernel h₂ := by
      ext p; change SchwartzMap.smulLeftCLM ℂ (fun q => timeExpPhaseCLM (h₁ + h₂) q) e0 p =
        SchwartzMap.smulLeftCLM ℂ (fun q => timeExpPhaseCLM h₁ q) e0 p +
        SchwartzMap.smulLeftCLM ℂ (fun q => timeExpPhaseCLM h₂ q) e0 p
      rw [SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM (h₁ + h₂)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM h₁).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM h₂).hasTemperateGrowth,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, timeExpPhaseCLM_add, add_mul]
    have hd_smul (c : ℂ) (h : Fin m → ℂ) : dKernel (c • h) = c • dKernel h := by
      ext p; change SchwartzMap.smulLeftCLM ℂ (fun q => timeExpPhaseCLM (c • h) q) e0 p =
        c * SchwartzMap.smulLeftCLM ℂ (fun q => timeExpPhaseCLM h q) e0 p
      rw [SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM (c • h)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM h).hasTemperateGrowth,
        smul_eq_mul, smul_eq_mul, timeExpPhaseCLM_smul]; ring
    let D_lin : (Fin m → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun h => T (dKernel h)
        map_add' := fun h₁ h₂ => by rw [hd_add, map_add]
        map_smul' := fun c h => by rw [hd_smul, map_smul]; rfl }
    let ρ : ℝ := min (r₀ / 2) 1
    have hρ : 0 < ρ := lt_min (half_pos hr₀) zero_lt_one
    have hmem_ball (h : Fin m → ℂ) (hh : ‖h‖ < ρ) : w₀ + h ∈ RightPolytube (Fin m) := fun j => by
      have h1 : |(h j).re| ≤ ‖h‖ := (Complex.abs_re_le_norm (h j)).trans (norm_le_pi_norm h j)
      have h2 : ‖h‖ < r₀ / 2 := hh.trans_le (min_le_left _ _)
      simp only [Pi.add_apply, Complex.add_re]; linarith [hre_ge j, (abs_le.mp h1).1]
    have hrem_sem (K N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : Fin m → ℂ) (hh : ‖h‖ < ρ),
        SchwartzMap.seminorm ℂ K N
          (euclidWaveSchwartz m (w₀ + h) (hmem_ball h hh) g - e0 - dKernel h) ≤ B * ‖h‖ ^ 2 := by
      choose M_i hMi_nn hMi using fun i : ℕ =>
        weighted_deriv_bound_halfSpaceExp_mul_space w₀ (c_abs := r₀ / 2) (by positivity)
          (fun j => by linarith [hre_ge j, hr₀]) (spatialFT4DCLE m g) (K + 2) i
      let B : ℝ := ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * ((m : ℝ) + 1) ^ (N - i + 4) * M_i i
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hMi_nn i)
      refine ⟨B, hB_nn, fun h hh => ?_⟩
      refine SchwartzMap.seminorm_le_bound ℂ K N _ (mul_nonneg hB_nn (sq_nonneg _)) fun p => ?_
      let rem : SchwartzConfig m := euclidWaveSchwartz m (w₀ + h) (hmem_ball h hh) g - e0 - dKernel h
      have hrem_eq : (⇑rem : (Fin m → Momentum) → ℂ) = fun q =>
          e0 q * (Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) := by
        funext q
        change euclidWaveSchwartz m (w₀ + h) (hmem_ball h hh) g q - e0 q - dKernel h q = _
        simp only [dKernel, SchwartzMap.smulLeftCLM_apply_apply (timeExpPhaseCLM h).hasTemperateGrowth,
          smul_eq_mul, euclidWaveSchwartz_apply, e0]
        have hexp : Complex.exp (-∑ j : Fin m, (w₀ + h) j * (q j 0 : ℂ)) =
            Complex.exp (-∑ j : Fin m, w₀ j * (q j 0 : ℂ)) * Complex.exp (timeExpPhaseCLM h q) := by
          rw [← Complex.exp_add]; congr 1
          rw [timeExpPhaseCLM_apply, ← neg_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ => by simp [add_mul]
        rw [hexp]; ring
      change ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (⇑rem) p‖ ≤ B * ‖h‖ ^ 2
      rw [hrem_eq]
      by_cases hp : ∀ j : Fin m, -2 ≤ p j 0
      · have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) :=
          ((contDiff_cexp_real.comp (timeExpPhaseCLM h).contDiff).sub contDiff_const).sub (timeExpPhaseCLM h).contDiff
        have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
          (f := ⇑e0) (g := fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q)
          (e0.smooth ⊤) hF_cd p (WithTop.coe_le_coe.mpr le_top)
        calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q => e0 q * (Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q)) p‖
            ≤ ‖p‖ ^ K * ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * ‖iteratedFDeriv ℝ i e0 p‖ *
                ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) p‖ :=
              mul_le_mul_of_nonneg_left hleib (by positivity)
          _ = ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * (‖p‖ ^ K * ‖iteratedFDeriv ℝ i e0 p‖ *
                ‖iteratedFDeriv ℝ (N - i) (fun q => Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q) p‖) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * (((m : ℝ) + 1) ^ (N - i + 4) * M_i i * ‖h‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hF := norm_iteratedFDeriv_timeExp_rem_le hr₀ (hh.le.trans (min_le_right _ _))
                (hh.le.trans (min_le_left _ _)) (N - i) p
              have h1 := mul_le_mul_of_nonneg_left hF
                (mul_nonneg (pow_nonneg (norm_nonneg p) K) (norm_nonneg (iteratedFDeriv ℝ i e0 p)))
              have hp2 : ‖p‖ ^ K * (1 + ‖p‖) ^ 2 ≤ (1 + ‖p‖) ^ (K + 2) := by
                rw [pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg p) (by linarith) K) (by positivity)
              have hmi := hMi i p hp
              refine h1.trans ?_
              calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ i e0 p‖ *
                    (((m : ℝ) + 1) ^ (N - i + 4) * (1 + ‖p‖) ^ 2 * Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|) * ‖h‖ ^ 2)
                  = ((m : ℝ) + 1) ^ (N - i + 4) *
                      ((‖p‖ ^ K * (1 + ‖p‖) ^ 2) * ‖iteratedFDeriv ℝ i e0 p‖ *
                        Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|)) * ‖h‖ ^ 2 := by ring
                _ ≤ ((m : ℝ) + 1) ^ (N - i + 4) *
                      ((1 + ‖p‖) ^ (K + 2) * ‖iteratedFDeriv ℝ i e0 p‖ *
                        Real.exp ((r₀ / 2) * ∑ k : Fin m, |p k 0|)) * ‖h‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 (norm_nonneg _)) (Real.exp_pos _).le)
                      (by positivity)) (sq_nonneg _)
                _ ≤ ((m : ℝ) + 1) ^ (N - i + 4) * M_i i * ‖h‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmi (by positivity)) (sq_nonneg _)
          _ = B * ‖h‖ ^ 2 := by dsimp only [B]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      · push Not at hp
        rcases hp with ⟨j₀, hj₀⟩
        have hopen : IsOpen {q : Fin m → Momentum | q j₀ 0 < -2} :=
          isOpen_lt ((continuous_apply 0).comp (continuous_apply j₀)) continuous_const
        have hev : (fun q => e0 q * (Complex.exp (timeExpPhaseCLM h q) - 1 - timeExpPhaseCLM h q)) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hj₀) fun q hq => by
            simp only [e0, euclidWaveSchwartz_apply, halfSpaceCutoff_eq_zero_of_le hq.le, zero_mul]
        rw [(hev.iteratedFDeriv ℝ N).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hMi_nn i)) (sq_nonneg _)
    choose B_kn hBkn_nn hBkn using fun kn : ℕ × ℕ => hrem_sem kn.1 kn.2
    let B_tot : ℝ := (C_T : ℝ) * ∑ kn ∈ s, B_kn kn
    have hfd : HasFDerivAt (fun w : Fin m → ℂ =>
        if hw : w ∈ RightPolytube (Fin m) then T (euclidWaveSchwartz m w hw g) else 0) D_lin w₀ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hB_nn : 0 ≤ B_tot := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn)
      let δ : ℝ := min ρ (c / (B_tot + 1))
      have hδ : 0 < δ := lt_min hρ (div_pos hc (by linarith))
      filter_upwards [Metric.ball_mem_nhds (0 : Fin m → ℂ) hδ] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hhρ : ‖h‖ < ρ := hh.trans_le (min_le_left _ _)
      have hhc : ‖h‖ ≤ c / (B_tot + 1) := hh.le.trans (min_le_right _ _)
      rw [dif_pos (hmem_ball h hhρ), dif_pos hw₀]
      have hdiff : T (euclidWaveSchwartz m (w₀ + h) (hmem_ball h hhρ) g) - T e0 - D_lin h =
          T (euclidWaveSchwartz m (w₀ + h) (hmem_ball h hhρ) g - e0 - dKernel h) := by
        simp only [map_sub, D_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hdiff]
      have hT_le := (hT_sum _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun kn _ => hBkn kn h hhρ) C_T.coe_nonneg)
      rw [← Finset.sum_mul, ← mul_assoc] at hT_le
      calc ‖T (euclidWaveSchwartz m (w₀ + h) (hmem_ball h hhρ) g - e0 - dKernel h)‖
          ≤ B_tot * ‖h‖ ^ 2 := hT_le
        _ = (B_tot * ‖h‖) * ‖h‖ := by ring
        _ ≤ ((B_tot + 1) * (c / (B_tot + 1))) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hhc (norm_nonneg _) (by linarith)) (norm_nonneg _)
        _ = c * ‖h‖ := by rw [mul_div_cancel₀ _ (by linarith : B_tot + 1 ≠ 0)]
    exact hfd.differentiableAt.differentiableWithinAt

/-- If `T : SchwartzConfig m →L[ℂ] ℂ` vanishes on `euclidWaveSchwartz m τ g` for all real
`τ ∈ (0, ∞)^m`, then it vanishes on `euclidWaveSchwartz m w hw g` for ALL `w ∈ RightPolytube (Fin m)`. -/
theorem apply_euclidWaveSchwartz_eq_zero_of_real {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ)
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ)
    (hreal : ∀ (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j),
      T (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (fun j => by simpa using hτ j) g) = 0)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m)) :
    T (euclidWaveSchwartz m w hw g) = 0 := by
  let F : (Fin m → ℂ) → ℂ := fun z =>
    if hz : z ∈ RightPolytube (Fin m) then T (euclidWaveSchwartz m z hz g) else 0
  have hopen : IsOpen (RightPolytube (Fin m)) := by
    have heq : RightPolytube (Fin m) = ⋂ j : Fin m, {z : Fin m → ℂ | 0 < (z j).re} := by ext z; simp [RightPolytube]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  have hconv : Convex ℝ (RightPolytube (Fin m)) := by
    intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy j
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx j
      · nlinarith [hx j, hy j]
  have hball : {z : Fin m → ℂ | ∀ j, ‖z j - (1 : ℂ)‖ < 1 / 2} ⊆ RightPolytube (Fin m) := fun z hz j => by
    have h1 : |(z j).re - 1| ≤ ‖z j - (1 : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z j - 1)
    linarith [(abs_lt.mp (h1.trans_lt (hz j))).1]
  have hEq := multivar_eqOn_of_realBox hopen hconv
    (differentiableOn_apply_euclidWaveSchwartz T g) (differentiableOn_const (0 : ℂ))
    (x₀ := fun _ => (1 : ℝ)) (δ := 1 / 2) (by norm_num) hball fun τ hτ => by
      have hpos : ∀ j, 0 < τ j := fun j => by linarith [(abs_lt.mp (hτ j)).1]
      change (if hz : (fun j => (τ j : ℂ)) ∈ RightPolytube (Fin m) then
        T (euclidWaveSchwartz m (fun j => (τ j : ℂ)) hz g) else 0) = 0
      have hmem : (fun j => (τ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by simpa using hpos j
      rw [dif_pos hmem]
      exact hreal τ hpos
  have := hEq hw
  simpa [F, dif_pos hw] using this

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
