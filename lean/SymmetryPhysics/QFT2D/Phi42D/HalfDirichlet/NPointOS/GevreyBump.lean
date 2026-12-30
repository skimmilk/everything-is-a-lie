/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointBridge

/-!
# Gevrey-2 Product Bump Mollifier and Smooth Dyadic Partition of Unity on `Γ_+^k`

Provides the explicit smooth compactly supported test functions needed for the unconditional
Osterwalder–Schrader 1975 Theorem 4.1 reconstruction:

1. **Iterated Partial Derivatives on `TestFnR2` (`TestFnR2.partial2Iter`, `TestFnR2.partialIter`):**
   arbitrary mixed partial derivatives `∂₁^a ∂₂^b f` preserving `SupportedIn R`.
2. **Gevrey-2 Unit-Integral Mollifier (`gevreyBump1D`, `gevreyDiskBump`, `gevreyScaledBump`):**
   explicit product bump `ρ(x₁, x₂) = φ(x₁) φ(x₂)` with `φ(t) = c₀ · expNegInvGlue (1/4 - t²)`
   supported in `[-1/2, 1/2]² ⊂ euclidOpenDisk 1`, nonnegative, unit integral, with quantitative
   Gevrey-2 derivative bounds proved via 1D Cauchy estimates (`norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`):
   `|(∂₁^a ∂₂^b ρ_ε)(x)| ≤ C_G^2 · ε^(-2 - a - b) · 32^(a + b) · (a!)^2 · (b!)^2`.
3. **Smooth Telescoping Dyadic Partition of Unity (`dyadicCutoff`, `dyadicShell`):**
   explicit `C^∞` cutoff `ψ : ℝ → ℝ` (`1` on `(-∞, 1]`, `0` on `[2, ∞)`) and `k`-variable dyadic
   shells `Χ_r(p)` summing pointwise as a finite sum to `1` on `Γ_+^k` with uniform scaled
   derivative bounds.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Mixed Partial Derivatives on `TestFnR2` -/

/-- Iterated `b`-th partial derivative in the second coordinate. -/
def TestFnR2.partial2Iter : ℕ → TestFnR2 → TestFnR2
  | 0, f => f
  | b + 1, f => (f.partial2Iter b).partial2

/-- Mixed partial derivative `∂₂^b ∂₁^a f` on `TestFnR2`. -/
def TestFnR2.partialIter (a b : ℕ) (f : TestFnR2) : TestFnR2 :=
  (f.partial1Iter a).partial2Iter b

lemma TestFnR2.partial1Iter_supportedIn (a : ℕ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (f.partial1Iter a).SupportedIn R := by
  induction a with
  | zero => exact hf
  | succ a ih => exact TestFnR2.dirDeriv_supportedIn (1, 0) ih

lemma TestFnR2.partial2Iter_supportedIn (b : ℕ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (f.partial2Iter b).SupportedIn R := by
  induction b with
  | zero => exact hf
  | succ b ih => exact TestFnR2.dirDeriv_supportedIn (0, 1) ih

lemma TestFnR2.partialIter_supportedIn (a b : ℕ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (f.partialIter a b).SupportedIn R :=
  TestFnR2.partial2Iter_supportedIn b (TestFnR2.partial1Iter_supportedIn a hf)

lemma TestFnR2.partial1_toFun_eq_deriv (f : TestFnR2) (x : ℝ × ℝ) :
    f.partial1.toFun x = deriv (fun s : ℝ => f.toFun (s, x.2)) x.1 :=
  (f.hasDerivAt_fst x).deriv.symm

lemma TestFnR2.partial2_toFun_eq_deriv (f : TestFnR2) (x : ℝ × ℝ) :
    f.partial2.toFun x = deriv (fun s : ℝ => f.toFun (x.1, s)) x.2 :=
  (f.hasDerivAt_snd x).deriv.symm

lemma TestFnR2.partial1Iter_toFun_eq (a : ℕ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.partial1Iter a).toFun x = iteratedDeriv a (fun s : ℝ => f.toFun (s, x.2)) x.1 := by
  induction a generalizing x with
  | zero => simp [TestFnR2.partial1Iter]
  | succ a ih =>
    rw [TestFnR2.partial1Iter, TestFnR2.partial1_toFun_eq_deriv, iteratedDeriv_succ]
    congr 1; funext s; exact ih (s, x.2)

lemma TestFnR2.partial2Iter_toFun_eq (b : ℕ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.partial2Iter b).toFun x = iteratedDeriv b (fun s : ℝ => f.toFun (x.1, s)) x.2 := by
  induction b generalizing x with
  | zero => simp [TestFnR2.partial2Iter]
  | succ b ih =>
    rw [TestFnR2.partial2Iter, TestFnR2.partial2_toFun_eq_deriv, iteratedDeriv_succ]
    congr 1; funext s; exact ih (x.1, s)

lemma TestFnR2.partialIter_prod_toFun (f : TestFnR2) (g₁ g₂ : ℝ → ℝ)
    (hprod : ∀ x : ℝ × ℝ, f.toFun x = g₁ x.1 * g₂ x.2) (a b : ℕ) (x : ℝ × ℝ) :
    (f.partialIter a b).toFun x = iteratedDeriv a g₁ x.1 * iteratedDeriv b g₂ x.2 := by
  unfold TestFnR2.partialIter
  rw [TestFnR2.partial2Iter_toFun_eq]
  have h1 : ∀ s : ℝ, (f.partial1Iter a).toFun (x.1, s) = iteratedDeriv a g₁ x.1 * g₂ s := fun s => by
    rw [TestFnR2.partial1Iter_toFun_eq]
    have hfun : (fun u : ℝ => f.toFun (u, s)) = fun u : ℝ => g₂ s * g₁ u :=
      funext fun u => by rw [hprod (u, s), mul_comm]
    rw [hfun, iteratedDeriv_const_mul_field, mul_comm]
  simp_rw [h1]
  rw [iteratedDeriv_const_mul_field]

/-! ### 2. 1D Gevrey-2 Bump `expNegInvGlue (1/4 - t²)` and Cauchy Derivative Bounds -/

/-- Unnormalized 1D smooth bump supported in `(-1/2, 1/2)`: `exp(-1 / (1/4 - t²))` for `|t| < 1/2`. -/
def gevreyRaw1D (t : ℝ) : ℝ := expNegInvGlue (1 / 4 - t ^ 2)

lemma gevreyRaw1D_nonneg (t : ℝ) : 0 ≤ gevreyRaw1D t :=
  expNegInvGlue.nonneg _

lemma gevreyRaw1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) gevreyRaw1D :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_id.pow 2))

lemma gevreyRaw1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : gevreyRaw1D t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have hsq : (1 / 4 : ℝ) ≤ t ^ 2 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact ht
    nlinarith
  linarith

lemma gevreyRaw1D_hasCompactSupport : HasCompactSupport gevreyRaw1D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))
    fun t ht => by
      by_contra hnot
      apply ht
      apply gevreyRaw1D_eq_zero_of_abs_ge
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith

lemma gevreyRaw1D_integral_pos : 0 < ∫ t : ℝ, gevreyRaw1D t := by
  have hint : Integrable gevreyRaw1D volume :=
    gevreyRaw1D_contDiff.continuous.integrable_of_hasCompactSupport gevreyRaw1D_hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg gevreyRaw1D_nonneg hint]
  refine (gevreyRaw1D_contDiff.continuous.isOpen_support).measure_pos volume ⟨0, ?_⟩
  change expNegInvGlue (1 / 4 - 0 ^ 2) ≠ 0
  exact (expNegInvGlue.pos_of_pos (by norm_num)).ne'

/-- Complexification of `gevreyRaw1D` on `{z : ℂ | 1/4 - z² ≠ 0}`. -/
private def gevreyRaw1DC (z : ℂ) : ℂ :=
  Complex.exp (-(((1 / 4 : ℂ) - z ^ 2)⁻¹))

private lemma iteratedDeriv_ofReal_eq_complex {f : ℝ → ℝ} {G : ℂ → ℂ} {x₀ r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) r))
    (heq : ∀ x : ℝ, |x - x₀| < r → G (x : ℂ) = (f x : ℂ)) (n : ℕ) :
    ∀ x : ℝ, |x - x₀| < r → ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n G (x : ℂ) := by
  induction n with
  | zero =>
    intro x hx; simp [heq x hx]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen : IsOpen (Metric.ball (x₀ : ℂ) r) := Metric.isOpen_ball
    have hx_ball : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hGn_diff : DifferentiableAt ℂ (iteratedDeriv n G) (x : ℂ) := by
      have hcd : ContDiffOn ℂ (⊤ : ℕ∞) G (Metric.ball (x₀ : ℂ) r) := hG.contDiffOn hopen
      have hd_w : DifferentiableOn ℂ (iteratedDerivWithin n G (Metric.ball (x₀ : ℂ) r))
          (Metric.ball (x₀ : ℂ) r) :=
        hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top n) hopen.uniqueDiffOn
      have hd : DifferentiableOn ℂ (iteratedDeriv n G) (Metric.ball (x₀ : ℂ) r) :=
        hd_w.congr fun z hz => (iteratedDerivWithin_of_isOpen hopen hz).symm
      exact hd.differentiableAt (hopen.mem_nhds hx_ball)
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv n G (t : ℂ))
        (deriv (iteratedDeriv n G) (x : ℂ)) x :=
      hGn_diff.hasDerivAt.comp_ofReal
    have hU : Metric.ball x (r - |x - x₀|) ∈ 𝓝 x := Metric.ball_mem_nhds x (sub_pos.mpr hx)
    have hev : (fun t : ℝ => ((iteratedDeriv n f t : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ => iteratedDeriv n G (t : ℂ) := by
      refine Filter.eventually_of_mem hU fun t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht' : |t - x₀| < r := by
        have := abs_sub_le t x x₀; linarith
      exact ih t ht'
    have hcomp' : HasDerivAt (fun t : ℝ => ((iteratedDeriv n f t : ℝ) : ℂ))
        (deriv (iteratedDeriv n G) (x : ℂ)) x := hcomp.congr_of_eventuallyEq hev
    have hreal : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n G) (x : ℂ)).re x := by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp'
      exact hre.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
    have hrealC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal
    have hval := hcomp'.unique hrealC
    rw [hreal.deriv]
    exact hval.symm

/-- **1D Cauchy Gevrey-2 Bound for `gevreyRaw1D`:**
for every `n : ℕ` and every `t : ℝ`, `|iteratedDeriv n gevreyRaw1D t| ≤ 32^n * (n!)^2`. -/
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
        have hrew : z + (t : ℂ) = (z - (t : ℂ)) + ((2 * t : ℝ) : ℂ) := by push_cast; ring
        rw [hrew]
        calc ‖(z - (t : ℂ)) + ((2 * t : ℝ) : ℂ)‖
            ≤ ‖z - (t : ℂ)‖ + ‖((2 * t : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖z - (t : ℂ)‖ + |2 * t| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ r + 1 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
          _ ≤ 2 := by dsimp only [r]; linarith
      have hsub : ‖((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)‖ ≤ δ / 2 := by
        have heq : ((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ) = -((z - (t : ℂ)) * (z + (t : ℂ))) := by
          dsimp only [δ]; push_cast; ring
        rw [heq, norm_neg, norm_mul]
        calc ‖z - (t : ℂ)‖ * ‖z + (t : ℂ)‖ ≤ r * 2 :=
              mul_le_mul hdist hzt (norm_nonneg _) (by positivity)
          _ = δ / 2 := by dsimp only [r]; ring
      constructor
      · have hre := (Complex.abs_re_le_norm (((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ))).trans hsub
        rw [Complex.sub_re, Complex.ofReal_re] at hre
        linarith [(abs_le.mp hre).1]
      · calc ‖(1 / 4 : ℂ) - z ^ 2‖
            = ‖(((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)) + (δ : ℂ)‖ := by congr 1; ring
          _ ≤ ‖((1 / 4 : ℂ) - z ^ 2) - (δ : ℂ)‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
          _ ≤ δ / 2 + δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith
          _ ≤ 2 * δ := by linarith
    have hne : ∀ z ∈ Metric.closedBall (t : ℂ) r, (1 / 4 : ℂ) - z ^ 2 ≠ 0 := fun z hz h0 => by
      have hre := (hdenom_est z hz).1
      rw [h0, Complex.zero_re] at hre; linarith
    have hdiff_cl : DifferentiableOn ℂ gevreyRaw1DC (Metric.closedBall (t : ℂ) r) := fun z hz => by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 / 4 : ℂ) - w ^ 2) z :=
        (differentiableAt_const _).sub (differentiableAt_id.pow 2)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => -(((1 / 4 : ℂ) - w ^ 2)⁻¹)) z :=
        (h1.inv (hne z hz)).neg
      exact (Complex.differentiableAt_exp.comp z h2).differentiableWithinAt
    have hdiff_ball : DiffContOnCl ℂ gevreyRaw1DC (Metric.ball (t : ℂ) r) :=
      ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
        hdiff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hnorm_sphere : ∀ z ∈ Metric.sphere (t : ℂ) r, ‖gevreyRaw1DC z‖ ≤ Real.exp (-(1 / (8 * δ))) := by
      intro z hz
      have hcl : z ∈ Metric.closedBall (t : ℂ) r := Metric.sphere_subset_closedBall hz
      obtain ⟨hre, hnorm⟩ := hdenom_est z hcl
      unfold gevreyRaw1DC
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      rw [Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_le_neg_iff]
      have hsq_pos : 0 < ‖(1 / 4 : ℂ) - z ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hne z hcl))
      have hsq_le : ‖(1 / 4 : ℂ) - z ^ 2‖ ^ 2 ≤ (2 * δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hre_nn : 0 ≤ ((1 / 4 : ℂ) - z ^ 2).re := by linarith
      calc 1 / (8 * δ) = (δ / 2) / (2 * δ) ^ 2 := by field_simp [hδ_pos.ne']; ring
        _ ≤ ((1 / 4 : ℂ) - z ^ 2).re / ‖(1 / 4 : ℂ) - z ^ 2‖ ^ 2 :=
            div_le_div₀ hre_nn hre hsq_pos hsq_le
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_pos hdiff_ball hnorm_sphere
    have heq_real : ∀ x : ℝ, |x - t| < r → gevreyRaw1DC (x : ℂ) = (gevreyRaw1D x : ℂ) := fun x hx => by
      have hx_cl : (x : ℂ) ∈ Metric.closedBall (t : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hx.le
      have hpos_x : 0 < 1 / 4 - x ^ 2 := by
        have hre := (hdenom_est (x : ℂ) hx_cl).1
        have hcast : ((1 / 4 : ℂ) - (x : ℂ) ^ 2).re = 1 / 4 - x ^ 2 := by
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
            Complex.ofReal_re]
        linarith
      unfold gevreyRaw1DC gevreyRaw1D expNegInvGlue
      rw [if_neg (not_le.mpr hpos_x), Complex.ofReal_exp]
      congr 1
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    have hmatch := iteratedDeriv_ofReal_eq_complex (hdiff_cl.mono Metric.ball_subset_closedBall) heq_real n t
      (by simpa using hr_pos)
    have habs_eq : |iteratedDeriv n gevreyRaw1D t| = ‖iteratedDeriv n gevreyRaw1DC (t : ℂ)‖ := by
      rw [← hmatch, Complex.norm_real, Real.norm_eq_abs]
    rw [habs_eq]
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
      _ ≤ (32 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by ring
  · push Not at ht
    by_cases hgt : 1 / 2 < |t|
    · have h0 : gevreyRaw1D =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {x : ℝ | 1 / 2 < |x|} := isOpen_lt continuous_const continuous_abs
        exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun x hx =>
          gevreyRaw1D_eq_zero_of_abs_ge (show 1 / 2 ≤ |x| from le_of_lt hx)
      have hdn : iteratedDeriv n gevreyRaw1D t = 0 := by
        rw [h0.iteratedDeriv_eq]; exact iteratedDeriv_const_zero
      rw [hdn, abs_zero]; positivity
    · have hcont : Continuous (fun s : ℝ => |iteratedDeriv n gevreyRaw1D s|) :=
        (gevreyRaw1D_contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)).abs
      have heq_half : |t| = 1 / 2 := le_antisymm (not_lt.mp hgt) ht
      let seq : ℕ → ℝ := fun k => if 0 ≤ t then t + 1 / ((k : ℝ) + 1) else t - 1 / ((k : ℝ) + 1)
      have hseq_gt (k : ℕ) : 1 / 2 < |seq k| := by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [seq]; split_ifs with h0
        · rw [abs_of_nonneg h0] at heq_half
          rw [abs_of_pos (by linarith)]; linarith
        · push Not at h0
          rw [abs_of_neg h0] at heq_half
          rw [abs_of_neg (by linarith)]; linarith
      have hseq_zero (k : ℕ) : |iteratedDeriv n gevreyRaw1D (seq k)| = 0 := by
        have hopen : IsOpen {x : ℝ | 1 / 2 < |x|} := isOpen_lt continuous_const continuous_abs
        have h0 : gevreyRaw1D =ᶠ[𝓝 (seq k)] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds (hseq_gt k)) fun x hx =>
            gevreyRaw1D_eq_zero_of_abs_ge (show 1 / 2 ≤ |x| from le_of_lt hx)
        rw [h0.iteratedDeriv_eq, show iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) (seq k) = 0 from iteratedDeriv_const_zero,
          abs_zero]
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        dsimp only [seq]; split_ifs
        · simpa [one_div] using tendsto_const_nhds (x := t) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
        · simpa [one_div] using tendsto_const_nhds (x := t) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := (hcont.tendsto t).comp hseq_tend
      have h0 : |iteratedDeriv n gevreyRaw1D t| = 0 :=
        tendsto_nhds_unique (hlim.congr hseq_zero) tendsto_const_nhds
      rw [h0]; positivity

/-! ### 3. Normalized 2D Gevrey-2 Product Mollifier `gevreyDiskBump` & `gevreyScaledBump` -/

/-- Normalization constant `c₀ = (∫ gevreyRaw1D)⁻¹ > 0`. -/
def gevreyNormConst : ℝ := (∫ t : ℝ, gevreyRaw1D t)⁻¹

lemma gevreyNormConst_pos : 0 < gevreyNormConst :=
  inv_pos.mpr gevreyRaw1D_integral_pos

/-- Unit-integral 1D Gevrey-2 bump supported in `(-1/2, 1/2)`. -/
def gevreyBump1D (t : ℝ) : ℝ := gevreyNormConst * gevreyRaw1D t

lemma gevreyBump1D_nonneg (t : ℝ) : 0 ≤ gevreyBump1D t :=
  mul_nonneg gevreyNormConst_pos.le (gevreyRaw1D_nonneg t)

lemma gevreyBump1D_integral : ∫ t : ℝ, gevreyBump1D t = 1 := by
  unfold gevreyBump1D gevreyNormConst
  rw [integral_const_mul, inv_mul_cancel₀ gevreyRaw1D_integral_pos.ne']

lemma abs_iteratedDeriv_gevreyBump1D_le (n : ℕ) (t : ℝ) :
    |iteratedDeriv n gevreyBump1D t| ≤ gevreyNormConst * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
  have hfun : gevreyBump1D = fun s => gevreyNormConst * gevreyRaw1D s := rfl
  rw [hfun, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos gevreyNormConst_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_gevreyRaw1D_le n t) gevreyNormConst_pos.le

/-- Unit-integral smooth nonnegative 2D Gevrey-2 product bump supported inside `[-1/2, 1/2]² ⊂ euclidOpenDisk 1`. -/
def gevreyDiskBump : DiskTestFnR2 1 where
  fn :=
    { toFun := fun x : ℝ × ℝ => gevreyBump1D x.1 * gevreyBump1D x.2
      contDiff := ((contDiff_const.mul gevreyRaw1D_contDiff).comp contDiff_fst).mul
        ((contDiff_const.mul gevreyRaw1D_contDiff).comp contDiff_snd)
      hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).prod (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)))
        fun x hx => by
          by_contra hnot
          apply hx
          simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with (h | h) | (h | h)
          · have h0 : gevreyRaw1D x.1 = 0 := gevreyRaw1D_eq_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)
            simp [gevreyBump1D, h0]
          · have h0 : gevreyRaw1D x.1 = 0 := gevreyRaw1D_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
            simp [gevreyBump1D, h0]
          · have h0 : gevreyRaw1D x.2 = 0 := gevreyRaw1D_eq_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)
            simp [gevreyBump1D, h0]
          · have h0 : gevreyRaw1D x.2 = 0 := gevreyRaw1D_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
            simp [gevreyBump1D, h0] }
  diskSupp := fun x hx => by
    change ¬(x.1 ^ 2 + x.2 ^ 2 < 1 ^ 2) at hx
    push Not at hx
    have hor : 1 / 2 ≤ |x.1| ∨ 1 / 2 ≤ |x.2| := by
      by_contra hboth; push Not at hboth
      have h1 : x.1 ^ 2 < 1 / 4 := by
        have : x.1 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hboth.1
        nlinarith
      have h2 : x.2 ^ 2 < 1 / 4 := by
        have : x.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hboth.2
        nlinarith
      norm_num at hx; linarith
    rcases hor with h1 | h2
    · simp [gevreyBump1D, gevreyRaw1D_eq_zero_of_abs_ge h1]
    · simp [gevreyBump1D, gevreyRaw1D_eq_zero_of_abs_ge h2]

theorem gevreyDiskBump_nonneg (x : ℝ × ℝ) : 0 ≤ gevreyDiskBump.fn.toFun x :=
  mul_nonneg (gevreyBump1D_nonneg x.1) (gevreyBump1D_nonneg x.2)

theorem gevreyDiskBump_integral : ∫ x : ℝ × ℝ, gevreyDiskBump.fn.toFun x = 1 := by
  change ∫ x : ℝ × ℝ, gevreyBump1D x.1 * gevreyBump1D x.2 = 1
  rw [Measure.volume_eq_prod, integral_prod_mul, gevreyBump1D_integral, mul_one]

theorem gevreyDiskBump_supportedIn : gevreyDiskBump.fn.SupportedIn 1 := fun x hx =>
  gevreyDiskBump.diskSupp x fun hmem => by
    change x.1 ^ 2 + x.2 ^ 2 < 1 ^ 2 at hmem
    rcases hx with h | h | h | h <;> norm_num at h <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- Scaled unit-integral Gevrey-2 mollifier supported in `euclidOpenDisk ε` (`ε > 0`). -/
def gevreyScaledBump (ε : ℝ) (hε : 0 < ε) : DiskTestFnR2 ε where
  fn :=
    { toFun := fun x => (ε ^ 2)⁻¹ * gevreyDiskBump.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2)
      contDiff := contDiff_const.mul (gevreyDiskBump.fn.contDiff.comp
        ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
      hasCompactSupport := by
        let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
          { toFun := fun x => (ε⁻¹ * x.1, ε⁻¹ * x.2)
            invFun := fun x => (ε * x.1, ε * x.2)
            left_inv := fun x => by ext <;> simp [mul_inv_cancel_left₀ hε.ne']
            right_inv := fun x => by ext <;> simp [inv_mul_cancel_left₀ hε.ne']
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        exact (gevreyDiskBump.fn.hasCompactSupport.comp_homeomorph e).mul_left }
  diskSupp := fun x hx => by
    have h0 : gevreyDiskBump.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2) = 0 := by
      refine gevreyDiskBump.diskSupp _ fun hmem => hx ?_
      change (ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2 < 1 ^ 2 at hmem
      change x.1 ^ 2 + x.2 ^ 2 < ε ^ 2
      have hmul : ε ^ 2 * ((ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2) < ε ^ 2 * 1 ^ 2 :=
        mul_lt_mul_of_pos_left hmem (sq_pos_of_pos hε)
      have hrew : ε ^ 2 * ((ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2) = x.1 ^ 2 + x.2 ^ 2 := by
        field_simp [hε.ne']
      linarith
    simp [h0]

theorem gevreyScaledBump_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    0 ≤ (gevreyScaledBump ε hε).fn.toFun x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (gevreyDiskBump_nonneg _)

theorem gevreyScaledBump_supportedIn_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (gevreyScaledBump ε hε).fn.SupportedIn 1 := fun x hx =>
  (gevreyScaledBump ε hε).diskSupp x fun hmem => by
    change x.1 ^ 2 + x.2 ^ 2 < ε ^ 2 at hmem
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    rcases hx with h | h | h | h <;> norm_num at h <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem gevreyScaledBump_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ × ℝ, (gevreyScaledBump ε hε).fn.toFun x = 1 := by
  change ∫ x : ℝ × ℝ, (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * x.1) * gevreyBump1D (ε⁻¹ * x.2)) = 1
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (f := fun u : ℝ => gevreyBump1D (ε⁻¹ * u)) (g := fun v : ℝ => gevreyBump1D (ε⁻¹ * v)),
    Measure.integral_comp_mul_left gevreyBump1D ε⁻¹,
    gevreyBump1D_integral, inv_inv, abs_of_pos hε, smul_eq_mul, mul_one]
  field_simp [hε.ne']

/-- **Exact Gevrey-2 Derivative Bound for `gevreyScaledBump ε hε`:**
for every `ε > 0` and all `a, b : ℕ`,
`((gevreyScaledBump ε hε).fn.partialIter a b).supNorm ≤ gevreyNormConst^2 * ε⁻¹^(2 + a + b) * 32^(a + b) * (a!)^2 * (b!)^2`. -/
theorem gevreyScaledBump_partialIter_supNorm_le {ε : ℝ} (hε : 0 < ε) (a b : ℕ) :
    ((gevreyScaledBump ε hε).fn.partialIter a b).supNorm ≤
      gevreyNormConst ^ 2 * (ε⁻¹) ^ (2 + a + b) * (32 : ℝ) ^ (a + b) *
        ((a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2) := by
  refine TestFnR2.supNorm_le _ fun x => ?_
  let g₁ : ℝ → ℝ := fun u => ε⁻¹ * gevreyBump1D (ε⁻¹ * u)
  let g₂ : ℝ → ℝ := fun v => ε⁻¹ * gevreyBump1D (ε⁻¹ * v)
  have hprod : ∀ y : ℝ × ℝ, (gevreyScaledBump ε hε).fn.toFun y = g₁ y.1 * g₂ y.2 := fun y => by
    change (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * y.1) * gevreyBump1D (ε⁻¹ * y.2)) = _
    dsimp only [g₁, g₂]; rw [← inv_pow]; ring
  rw [TestFnR2.partialIter_prod_toFun _ g₁ g₂ hprod a b x, abs_mul]
  have hcd_b : ContDiff ℝ (⊤ : ℕ∞) gevreyBump1D := contDiff_const.mul gevreyRaw1D_contDiff
  have h1d (n : ℕ) (u : ℝ) :
      |iteratedDeriv n (fun s : ℝ => ε⁻¹ * gevreyBump1D (ε⁻¹ * s)) u| ≤
        gevreyNormConst * (ε⁻¹) ^ (n + 1) * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
    rw [iteratedDeriv_const_mul_field]
    have hcomp : iteratedDeriv n (fun s : ℝ => gevreyBump1D (ε⁻¹ * s)) u =
        (ε⁻¹) ^ n * iteratedDeriv n gevreyBump1D (ε⁻¹ * u) := by
      have h := iteratedDeriv_comp_const_mul (f := gevreyBump1D) (n := n) (hcd_b.of_le (by exact_mod_cast le_top)) ε⁻¹
      have hval := congr_fun h u
      simpa [Function.comp_def, mul_comm] using hval
    rw [hcomp, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε), abs_of_pos (pow_pos (inv_pos.mpr hε) n)]
    have hle := abs_iteratedDeriv_gevreyBump1D_le n (ε⁻¹ * u)
    calc ε⁻¹ * ((ε⁻¹) ^ n * |iteratedDeriv n gevreyBump1D (ε⁻¹ * u)|)
        ≤ ε⁻¹ * ((ε⁻¹) ^ n * (gevreyNormConst * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
      _ = gevreyNormConst * (ε⁻¹) ^ (n + 1) * (32 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by
          rw [pow_succ]; ring
  have ha := h1d a x.1
  have hb := h1d b x.2
  have hc_pos : 0 < gevreyNormConst := gevreyNormConst_pos
  calc |iteratedDeriv a g₁ x.1| * |iteratedDeriv b g₂ x.2|
      ≤ (gevreyNormConst * (ε⁻¹) ^ (a + 1) * (32 : ℝ) ^ a * ((a.factorial : ℝ) ^ 2)) *
          (gevreyNormConst * (ε⁻¹) ^ (b + 1) * (32 : ℝ) ^ b * ((b.factorial : ℝ) ^ 2)) :=
        mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = gevreyNormConst ^ 2 * (ε⁻¹) ^ (2 + a + b) * (32 : ℝ) ^ (a + b) *
          ((a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2) := by
        rw [show 2 + a + b = (a + 1) + (b + 1) by omega, pow_add, pow_add]; ring

/-! ### 4. Smooth Telescoping Dyadic Partition of Unity on `Γ_+^k` -/

/-- Smooth 1D dyadic cutoff `ψ : ℝ → ℝ`: `ψ(t) = 1` for `t ≤ 1`, `ψ(t) = 0` for `t ≥ 2`, `0 ≤ ψ ≤ 1`. -/
def dyadicCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

lemma dyadicCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicCutoff :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)

lemma dyadicCutoff_eq_one {t : ℝ} (ht : t ≤ 1) : dyadicCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma dyadicCutoff_eq_zero {t : ℝ} (ht : 2 ≤ t) : dyadicCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma dyadicCutoff_nonneg (t : ℝ) : 0 ≤ dyadicCutoff t :=
  Real.smoothTransition.nonneg _

lemma dyadicCutoff_le_one (t : ℝ) : dyadicCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Every derivative `iteratedDeriv n dyadicCutoff` is globally bounded on `ℝ`. -/
lemma dyadicCutoff_iteratedDeriv_bdd (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv n dyadicCutoff t| ≤ M := by
  cases n with
  | zero =>
    exact ⟨1, zero_le_one, fun t => by
      simp [abs_of_nonneg (dyadicCutoff_nonneg t), dyadicCutoff_le_one t]⟩
  | succ n =>
    have hcont : Continuous (fun t : ℝ => |iteratedDeriv (n + 1) dyadicCutoff t|) :=
      (dyadicCutoff_contDiff.continuous_iteratedDeriv (n + 1) (by exact_mod_cast le_top)).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases h1 : t < 1
    · have hev : dyadicCutoff =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun s hs => dyadicCutoff_eq_one (le_of_lt hs)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const, if_neg (Nat.succ_ne_zero n), abs_zero]
      exact le_max_right _ _
    · by_cases h2 : 2 < t
      · have hev : dyadicCutoff =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun s hs => dyadicCutoff_eq_zero (le_of_lt hs)
        rw [hev.iteratedDeriv_eq, iteratedDeriv_const, if_neg (Nat.succ_ne_zero n), abs_zero]
        exact le_max_right _ _
      · have hmem : t ∈ Set.Icc (1 : ℝ) 2 := ⟨not_lt.mp h1, not_lt.mp h2⟩
        have hb := hM t hmem
        rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)

/-- Cumulative dyadic cutoff `Ψ_r(p) = ∏ j, dyadicCutoff ((p j).re / 2^r)` on `Fin k → ℂ`. -/
def dyadicCumul (k r : ℕ) (p : Fin k → ℂ) : ℝ :=
  ∏ j : Fin k, dyadicCutoff ((p j).re / ((2 : ℝ) ^ r))

/-- Telescoping dyadic shell `Χ_r(p)` on `Fin k → ℂ`: `Χ_0 = Ψ_0`, `Χ_{r+1} = Ψ_{r+1} - Ψ_r`. -/
def dyadicShell (k : ℕ) : ℕ → (Fin k → ℂ) → ℝ
  | 0, p => dyadicCumul k 0 p
  | r + 1, p => dyadicCumul k (r + 1) p - dyadicCumul k r p

lemma dyadicShell_sum (k N : ℕ) (p : Fin k → ℂ) :
    ∑ r ∈ Finset.range (N + 1), dyadicShell k r p = dyadicCumul k N p := by
  induction N with
  | zero => simp [dyadicShell]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp [dyadicShell]

lemma dyadicCumul_eq_one_of_le {k r : ℕ} {p : Fin k → ℂ} (hp : ∀ j : Fin k, (p j).re ≤ (2 : ℝ) ^ r) :
    dyadicCumul k r p = 1 :=
  Finset.prod_eq_one fun j _ => dyadicCutoff_eq_one ((div_le_one (by positivity)).mpr (hp j))

lemma dyadicShell_eq_zero_of_all_le {k r : ℕ} {p : Fin k → ℂ}
    (hp : ∀ j : Fin k, (p j).re ≤ (2 : ℝ) ^ r) :
    dyadicShell k (r + 1) p = 0 := by
  change dyadicCumul k (r + 1) p - dyadicCumul k r p = 0
  rw [dyadicCumul_eq_one_of_le hp, dyadicCumul_eq_one_of_le fun j => (hp j).trans (by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r]), sub_self]

lemma dyadicShell_eq_zero_of_exists_ge {k r : ℕ} {p : Fin k → ℂ} {j : Fin k}
    (hj : 2 * (2 : ℝ) ^ r ≤ (p j).re) :
    dyadicShell k r p = 0 := by
  have hcum (s : ℕ) (hs : s ≤ r) : dyadicCumul k s p = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    refine dyadicCutoff_eq_zero ?_
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hs
    linarith
  cases r with
  | zero => exact hcum 0 le_rfl
  | succ r =>
    change dyadicCumul k (r + 1) p - dyadicCumul k r p = 0
    rw [hcum (r + 1) le_rfl, hcum r (Nat.le_succ r), sub_self]

end

end SymmetryPhysics.QFT2D.Phi42D
