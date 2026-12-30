/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# 1D Gevrey-2 Unit-Integral Bump Mollifier

Constructs the explicit 1D Gevrey-2 unit-integral mollifier `gevreyBump1D` and its scaled version
`gevreyScaled1D ε`:
- even, nonnegative, `C^∞`, supported in `[-ε/2, ε/2]`, unit integral `∫ gevreyScaled1D ε = 1`;
- quantitative 1D Cauchy Gevrey-2 derivative bound:
  `|iteratedDeriv n (gevreyScaled1D ε) t| ≤ gevreyNormConst * ε⁻¹^(n + 1) * 32^n * (n!)^2`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators

noncomputable section

/-- Unnormalized 1D Gevrey-2 bump `t ↦ exp(-1 / (1/4 - t²))` on `(-1/2, 1/2)`, zero outside. -/
def gevreyRaw1D (t : ℝ) : ℝ := expNegInvGlue (1 / 4 - t ^ 2)

private def gevreyRaw1DC (z : ℂ) : ℂ := Complex.exp (-(((1 / 4 : ℂ) - z ^ 2)⁻¹))

lemma gevreyRaw1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) gevreyRaw1D :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma gevreyRaw1D_nonneg (t : ℝ) : 0 ≤ gevreyRaw1D t :=
  expNegInvGlue.nonneg _

lemma gevreyRaw1D_even (t : ℝ) : gevreyRaw1D (-t) = gevreyRaw1D t := by
  simp [gevreyRaw1D]

lemma gevreyRaw1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : gevreyRaw1D t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact ht
  nlinarith

lemma gevreyRaw1D_hasCompactSupport : HasCompactSupport gevreyRaw1D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))
    fun t ht => by
      by_contra hnot
      refine ht (gevreyRaw1D_eq_zero_of_abs_ge ?_)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans h.le (le_abs_self t)

lemma gevreyRaw1D_integrable : Integrable gevreyRaw1D volume :=
  gevreyRaw1D_contDiff.continuous.integrable_of_hasCompactSupport gevreyRaw1D_hasCompactSupport

lemma gevreyRaw1D_integral_pos : 0 < ∫ t : ℝ, gevreyRaw1D t := by
  have hle : ∫ t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), gevreyRaw1D t ≤ ∫ t : ℝ, gevreyRaw1D t :=
    MeasureTheory.setIntegral_le_integral gevreyRaw1D_integrable (ae_of_all _ gevreyRaw1D_nonneg)
  have hmin : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), Real.exp (-(16 / 3 : ℝ)) ≤ gevreyRaw1D t := by
    intro t ht
    have hpos : (3 / 16 : ℝ) ≤ 1 / 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
    unfold gevreyRaw1D expNegInvGlue
    rw [if_neg (not_le.mpr (by linarith))]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 16) hpos
    linarith [show (3 / 16 : ℝ)⁻¹ = 16 / 3 by norm_num]
  have hconst : ∫ _t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), Real.exp (-(16 / 3 : ℝ)) ≤
      ∫ t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), gevreyRaw1D t :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      gevreyRaw1D_integrable.integrableOn measurableSet_Icc hmin
  have hval : 0 < ∫ _t in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), Real.exp (-(16 / 3 : ℝ)) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    positivity
  linarith

private lemma iteratedDeriv_ofReal_eq_complex {f : ℝ → ℝ} {G : ℂ → ℂ} {x₀ r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) r))
    (heq : ∀ x : ℝ, |x - x₀| < r → G (x : ℂ) = (f x : ℂ)) (n : ℕ) :
    ∀ x : ℝ, |x - x₀| < r → ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n G (x : ℂ) := by
  induction n with
  | zero => intro x hx; simp [heq x hx]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen : IsOpen (Metric.ball (x₀ : ℂ) r) := Metric.isOpen_ball
    have hx_ball : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hGn_diff : DifferentiableAt ℂ (iteratedDeriv n G) (x : ℂ) := by
      have hcd : ContDiffOn ℂ (⊤ : ℕ∞) G (Metric.ball (x₀ : ℂ) r) := hG.contDiffOn hopen
      have hd_w := hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top n) hopen.uniqueDiffOn
      exact (hd_w.congr fun z hz => (iteratedDerivWithin_of_isOpen hopen hz).symm).differentiableAt (hopen.mem_nhds hx_ball)
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv n G (t : ℂ))
        (deriv (iteratedDeriv n G) (x : ℂ)) x := hGn_diff.hasDerivAt.comp_ofReal
    have hev : (fun t : ℝ => ((iteratedDeriv n f t : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ => iteratedDeriv n G (t : ℂ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds x (sub_pos.mpr hx)) fun t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        exact ih t (by linarith [abs_sub_le t x x₀])
    have hcomp' := hcomp.congr_of_eventuallyEq hev
    have hreal : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n G) (x : ℂ)).re x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp').congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
    have hval := hcomp'.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal)
    rw [hreal.deriv]; exact hval.symm

/-- **1D Cauchy Gevrey-2 Derivative Bound:** `|iteratedDeriv n gevreyRaw1D t| ≤ 32^n * (n!)^2`. -/
theorem abs_iteratedDeriv_gevreyRaw1D_le (n : ℕ) (t : ℝ) :
    |iteratedDeriv n gevreyRaw1D t| ≤ (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
  by_cases ht : |t| < 1 / 2
  · set δ : ℝ := 1 / 4 - t ^ 2
    have hδ_pos : 0 < δ := by
      have hsq : t ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact ht
      dsimp only [δ]; nlinarith
    have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; linarith [sq_nonneg t]
    set r : ℝ := δ / 4
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hdenom_est : ∀ z ∈ Metric.closedBall (t : ℂ) r,
        δ / 2 ≤ ((1 / 4 : ℂ) - z ^ 2).re ∧ ‖(1 / 4 : ℂ) - z ^ 2‖ ≤ 2 * δ := by
      intro z hz
      have hdist : ‖z - (t : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hzt : ‖z + (t : ℂ)‖ ≤ 2 := by
        rw [show z + (t : ℂ) = (z - (t : ℂ)) + ((2 * t : ℝ) : ℂ) by push_cast; ring]
        calc ‖(z - (t : ℂ)) + ((2 * t : ℝ) : ℂ)‖
            ≤ ‖z - (t : ℂ)‖ + ‖((2 * t : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖z - (t : ℂ)‖ + |2 * t| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ r + 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          _ ≤ 2 := by dsimp only [r]; linarith
      have hsub : ‖((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)‖ ≤ δ / 2 := by
        rw [show ((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ) = -((z - (t : ℂ)) * (z + (t : ℂ))) by dsimp [δ]; push_cast; ring,
          norm_neg, norm_mul]
        calc ‖z - (t : ℂ)‖ * ‖z + (t : ℂ)‖ ≤ r * 2 := mul_le_mul hdist hzt (norm_nonneg _) (by positivity)
          _ = δ / 2 := by dsimp only [r]; ring
      constructor
      · have hre := (Complex.abs_re_le_norm (((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ))).trans hsub
        rw [Complex.sub_re, Complex.ofReal_re] at hre; linarith [(abs_le.mp hre).1]
      · calc ‖(1 / 4 : ℂ) - z ^ 2‖ = ‖(((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)) + (δ : ℂ)‖ := by congr 1; ring
          _ ≤ ‖((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
          _ ≤ δ / 2 + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith
          _ ≤ 2 * δ := by linarith
    have hne : ∀ z ∈ Metric.closedBall (t : ℂ) r, (1 / 4 : ℂ) - z ^ 2 ≠ 0 := fun z hz h0 => by
      have hre := (hdenom_est z hz).1; rw [h0, Complex.zero_re] at hre; linarith
    have hdiff_cl : DifferentiableOn ℂ gevreyRaw1DC (Metric.closedBall (t : ℂ) r) := fun z hz => by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 / 4 : ℂ) - w ^ 2) z :=
        (differentiableAt_const _).sub (differentiableAt_id.pow 2)
      exact (Complex.differentiableAt_exp.comp z (h1.inv (hne z hz)).neg).differentiableWithinAt
    have hdiff_ball : DiffContOnCl ℂ gevreyRaw1DC (Metric.ball (t : ℂ) r) :=
      ⟨hdiff_cl.mono Metric.ball_subset_closedBall, hdiff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hnorm_sphere : ∀ z ∈ Metric.sphere (t : ℂ) r, ‖gevreyRaw1DC z‖ ≤ Real.exp (-(1 / (8 * δ))) := by
      intro z hz
      have hcl := Metric.sphere_subset_closedBall hz
      obtain ⟨hre, hnorm⟩ := hdenom_est z hcl
      unfold gevreyRaw1DC; rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      rw [Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_le_neg_iff]
      calc 1 / (8 * δ) = (δ / 2) / (2 * δ) ^ 2 := by field_simp [hδ_pos.ne']; ring
        _ ≤ ((1 / 4 : ℂ) - z ^ 2).re / ‖(1 / 4 : ℂ) - z ^ 2‖ ^ 2 :=
            div_le_div₀ (by linarith) hre (sq_pos_of_pos (norm_pos_iff.mpr (hne z hcl)))
              (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_pos hdiff_ball hnorm_sphere
    have heq_real : ∀ x : ℝ, |x - t| < r → gevreyRaw1DC (x : ℂ) = (gevreyRaw1D x : ℂ) := fun x hx => by
      have hx_cl : (x : ℂ) ∈ Metric.closedBall (t : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx.le
      have hpos_x : 0 < 1 / 4 - x ^ 2 := by
        have hre := (hdenom_est (x : ℂ) hx_cl).1
        have hcast : ((1 / 4 : ℂ) - (x : ℂ) ^ 2).re = 1 / 4 - x ^ 2 := by
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
        linarith
      unfold gevreyRaw1DC gevreyRaw1D expNegInvGlue
      rw [if_neg (not_le.mpr hpos_x), Complex.ofReal_exp]
      congr 1
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    have hmatch := iteratedDeriv_ofReal_eq_complex (hdiff_cl.mono Metric.ball_subset_closedBall) heq_real n t (by simpa using hr_pos)
    rw [show |iteratedDeriv n gevreyRaw1D t| = ‖iteratedDeriv n gevreyRaw1DC (t : ℂ)‖ by
      rw [← hmatch, Complex.norm_real, Real.norm_eq_abs]]
    have hexp_bd : (1 / (8 * δ)) ^ n * Real.exp (-(1 / (8 * δ))) ≤ (n.factorial : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (1 / (8 * δ)) (by positivity) n
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / (8 * δ)))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hmul
      linarith
    calc ‖iteratedDeriv n gevreyRaw1DC (t : ℂ)‖
        ≤ (n.factorial : ℝ) * Real.exp (-(1 / (8 * δ))) / r ^ n := hcauchy
      _ = (32 : ℝ) ^ n * (n.factorial : ℝ) * ((1 / (8 * δ)) ^ n * Real.exp (-(1 / (8 * δ)))) := by
          dsimp only [r]; rw [div_pow, div_pow, one_pow, mul_pow,
            show (32 : ℝ) ^ n = 4 ^ n * 8 ^ n by rw [← mul_pow]; norm_num]
          field_simp [hδ_pos.ne']
      _ ≤ (32 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by ring
  · push Not at ht
    have hzero_on (s : ℝ) (hs : 1 / 2 < |s|) : iteratedDeriv n gevreyRaw1D s = 0 := by
      have h0 : gevreyRaw1D =ᶠ[𝓝 s] (0 : ℝ → ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hs) fun x hx =>
          gevreyRaw1D_eq_zero_of_abs_ge (le_of_lt hx)
      rw [h0.iteratedDeriv_eq, iteratedDeriv_const_zero]
    by_cases hgt : 1 / 2 < |t|
    · rw [hzero_on t hgt, abs_zero]; positivity
    · have heq_half : |t| = 1 / 2 := le_antisymm (not_lt.mp hgt) ht
      let seq : ℕ → ℝ := fun k => if 0 ≤ t then t + 1 / ((k : ℝ) + 1) else t - 1 / ((k : ℝ) + 1)
      have hseq_gt (k : ℕ) : 1 / 2 < |seq k| := by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [seq]; split_ifs with h0
        · rw [abs_of_nonneg h0] at heq_half; rw [abs_of_pos (by linarith)]; linarith
        · push Not at h0; rw [abs_of_neg h0] at heq_half; rw [abs_of_neg (by linarith)]; linarith
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        dsimp only [seq]; split_ifs
        · simpa only [add_zero] using (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlim := ((gevreyRaw1D_contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)).abs.tendsto t).comp hseq_tend
      have hval0 : |iteratedDeriv n gevreyRaw1D t| = 0 :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => by
          change 0 = |iteratedDeriv n gevreyRaw1D (seq k)|; rw [hzero_on (seq k) (hseq_gt k), abs_zero])
      rw [hval0]; positivity

/-- Normalization constant `c₀ = (∫ gevreyRaw1D)⁻¹ > 0`. -/
def gevreyNormConst : ℝ := (∫ t : ℝ, gevreyRaw1D t)⁻¹

lemma gevreyNormConst_pos : 0 < gevreyNormConst := inv_pos.mpr gevreyRaw1D_integral_pos

/-- Unit-integral 1D Gevrey-2 bump `gevreyBump1D t = gevreyNormConst * gevreyRaw1D t`. -/
def gevreyBump1D (t : ℝ) : ℝ := gevreyNormConst * gevreyRaw1D t

lemma gevreyBump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) gevreyBump1D :=
  contDiff_const.mul gevreyRaw1D_contDiff

lemma gevreyBump1D_nonneg (t : ℝ) : 0 ≤ gevreyBump1D t :=
  mul_nonneg gevreyNormConst_pos.le (gevreyRaw1D_nonneg t)

lemma gevreyBump1D_even (t : ℝ) : gevreyBump1D (-t) = gevreyBump1D t := by
  simp [gevreyBump1D, gevreyRaw1D_even]

lemma gevreyBump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : gevreyBump1D t = 0 := by
  simp [gevreyBump1D, gevreyRaw1D_eq_zero_of_abs_ge ht]

lemma gevreyBump1D_integral : ∫ t : ℝ, gevreyBump1D t = 1 := by
  unfold gevreyBump1D gevreyNormConst
  rw [integral_const_mul, inv_mul_cancel₀ gevreyRaw1D_integral_pos.ne']

/-- Scaled 1D Gevrey-2 bump `t ↦ ε⁻¹ * gevreyBump1D (t / ε)` supported in `[-ε/2, ε/2]`. -/
def gevreyScaled1D (ε : ℝ) (t : ℝ) : ℝ := ε⁻¹ * gevreyBump1D (t / ε)

lemma gevreyScaled1D_contDiff {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (gevreyScaled1D ε) :=
  contDiff_const.mul (gevreyBump1D_contDiff.comp (contDiff_id.div_const ε))

lemma gevreyScaled1D_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ gevreyScaled1D ε t :=
  mul_nonneg (inv_nonneg.mpr hε.le) (gevreyBump1D_nonneg _)

lemma gevreyScaled1D_even (ε t : ℝ) : gevreyScaled1D ε (-t) = gevreyScaled1D ε t := by
  simp [gevreyScaled1D, neg_div, gevreyBump1D_even]

lemma gevreyScaled1D_eq_zero_of_abs_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε / 2 ≤ |t|) :
    gevreyScaled1D ε t = 0 := by
  unfold gevreyScaled1D
  rw [gevreyBump1D_eq_zero_of_abs_ge, mul_zero]
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith

lemma gevreyScaled1D_integral {ε : ℝ} (hε : 0 < ε) : ∫ t : ℝ, gevreyScaled1D ε t = 1 := by
  unfold gevreyScaled1D
  have hdiv : (fun t : ℝ => gevreyBump1D (t / ε)) = fun t => gevreyBump1D (ε⁻¹ * t) :=
    funext fun t => by rw [div_eq_inv_mul]
  rw [integral_const_mul, hdiv, Measure.integral_comp_inv_mul_left gevreyBump1D ε,
    smul_eq_mul, abs_of_pos hε, gevreyBump1D_integral, mul_one, inv_mul_cancel₀ hε.ne']

lemma iteratedDeriv_gevreyScaled1D {ε : ℝ} (n : ℕ) (t : ℝ) :
    iteratedDeriv n (gevreyScaled1D ε) t =
      gevreyNormConst * ε⁻¹ ^ (n + 1) * iteratedDeriv n gevreyRaw1D (t / ε) := by
  have hfn : gevreyScaled1D ε = fun s => (gevreyNormConst * ε⁻¹) * gevreyRaw1D (ε⁻¹ * s) :=
    funext fun s => by simp [gevreyScaled1D, gevreyBump1D, div_eq_inv_mul]; ring
  rw [hfn, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (gevreyRaw1D_contDiff.of_le (by exact_mod_cast le_top))]
  rw [pow_succ, div_eq_inv_mul]; ring

lemma abs_iteratedDeriv_gevreyScaled1D_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (gevreyScaled1D ε) t| ≤
      gevreyNormConst * ε⁻¹ ^ (n + 1) * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
  rw [iteratedDeriv_gevreyScaled1D, abs_mul, abs_mul, abs_of_pos gevreyNormConst_pos,
    abs_of_pos (pow_pos (inv_pos.mpr hε) _)]
  have hnn : 0 ≤ gevreyNormConst * ε⁻¹ ^ (n + 1) := mul_nonneg gevreyNormConst_pos.le (by positivity)
  calc gevreyNormConst * ε⁻¹ ^ (n + 1) * |iteratedDeriv n gevreyRaw1D (t / ε)|
      ≤ gevreyNormConst * ε⁻¹ ^ (n + 1) * ((32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_iteratedDeriv_gevreyRaw1D_le n _) hnn
    _ = gevreyNormConst * ε⁻¹ ^ (n + 1) * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by ring

lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv a f) := by
  induction a with
  | zero => simpa using hf
  | succ a ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) (m a : ℕ) :
    iteratedDeriv m (iteratedDeriv a f) = iteratedDeriv (m + a) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    funext x; rw [iteratedDeriv_succ, ih, show m + 1 + a = m + a + 1 by omega, iteratedDeriv_succ]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
