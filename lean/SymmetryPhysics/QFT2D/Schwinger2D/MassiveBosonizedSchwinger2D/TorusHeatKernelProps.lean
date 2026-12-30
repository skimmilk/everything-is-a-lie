/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerSineGordonLogBound
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TorusGreenKronecker
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelWick

/-!
# Periodic Heat-Kernel Properties and Massless Torus Heat-Kernel Green's Function

Provides the Fourier and integration identities on the unit square torus `T²` for
`torusHeatKernel 1 1` and the zero-mode-removed heat-kernel Green's function
`torusMasslessGreenHeat δ`:

1. **Heat-kernel identification, unit mass, and cosine convolution
   (`torusHeatKernel_one_eq_phi4_mul`, `integral_torusHeatKernel_one`,
   `integral_cos_mul_torusHeatKernel_one`).**
2. **Heat-kernel cutoff massless Green's function (`masslessHeatCov`, `torusMasslessGreenHeat`,
   `torusMasslessGreenHeat_eq_tsum`, `tendsto_masslessHeatCov_uniform`):** defines the finite-mode
   and continuum-mode zero-mode-removed heat-kernel Green's functions on `T²` and proves uniform
   convergence as `N → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Identification, Unit Mass, and Cosine Convolution on `T²` -/

lemma heatKernel1D_one_eq_phi4 (u : ℝ) {t : ℝ} (ht : 0 < t) :
    QED2ClusteringAndTorusBosonization.heatKernel1D 1 u t = Phi42D.heatKernel1D t u := by
  rw [heatKernel1D_eq_poisson zero_lt_one u ht]
  unfold Phi42D.heatKernel1D
  rw [one_div]; congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 1; simp only [Equiv.neg_apply, Int.cast_neg, mul_one]; ring

lemma torusHeatKernel_one_eq_phi4_mul (x y : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    torusHeatKernel 1 1 (x - y) t = Phi42D.heatKernel1D t (x.1 - y.1) * Phi42D.heatKernel1D t (x.2 - y.2) := by
  rw [torusHeatKernel_eq_mul zero_lt_one zero_lt_one (x - y) ht, Prod.fst_sub, Prod.snd_sub,
    heatKernel1D_one_eq_phi4 _ ht, heatKernel1D_one_eq_phi4 _ ht]

lemma summable_exp_neg_lapEigRect_one {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ × ℤ => Real.exp (-lapEigRect 1 1 k * t)) := by
  set c : ℝ := (2 * Real.pi) ^ 2 * t
  have h1 := summable_exp_neg_quad_int (show 0 < c by dsimp [c]; positivity)
  refine (h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr fun k => ?_
  rw [← Real.exp_add]; congr 1; unfold lapEigRect; dsimp [c]; ring

lemma summable_torusHeatKernel_one_terms (d : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ × ℤ =>
      Real.exp (-lapEigRect 1 1 k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / 1 + (k.2 : ℝ) * d.2 / 1))) := by
  refine (summable_exp_neg_lapEigRect_one ht).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma continuous_torusHeatKernel_one {t : ℝ} (ht : 0 < t) :
    Continuous (fun d : ℝ × ℝ => torusHeatKernel 1 1 d t) := by
  unfold torusHeatKernel
  refine continuous_const.mul (continuous_tsum (fun k => by fun_prop) (summable_exp_neg_lapEigRect_one ht) fun k d => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integral_Icc_cos_two_pi_int (k : ℤ) (c : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * (k : ℝ) * u + c) =
      if k = 0 then Real.cos c else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hne : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℝ := fun u => Real.sin (2 * Real.pi * (k : ℝ) * u + c) / (2 * Real.pi * (k : ℝ))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (2 * Real.pi * (k : ℝ) * u + c)) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t + c) (2 * Real.pi * (k : ℝ)) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * Real.pi * (k : ℝ))).add_const c
      simpa [F, mul_div_cancel_right₀ _ hne] using ((Real.hasDerivAt_sin _).comp u h1).div_const (2 * Real.pi * (k : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp [F]
    have hsin : Real.sin (2 * Real.pi * (k : ℝ) * 1 + c) = Real.sin (2 * Real.pi * (k : ℝ) * 0 + c) := by
      rw [show 2 * Real.pi * (k : ℝ) * 1 + c = (2 * Real.pi * (k : ℝ) * 0 + c) + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    rw [hsin, sub_self]

private lemma integral_unitSquare_cos_two_pi_dot (k : ℤ × ℤ) (c : ℝ) :
    ∫ u in unitSquare, Real.cos (2 * Real.pi * ((k.1 : ℝ) * u.1 + (k.2 : ℝ) * u.2) + c) =
      if k = (0, 0) then Real.cos c else 0 := by
  have hint : Integrable (fun u : ℝ × ℝ => Real.cos (2 * Real.pi * ((k.1 : ℝ) * u.1 + (k.2 : ℝ) * u.2) + c))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change ∫ u, Real.cos (2 * Real.pi * ((k.1 : ℝ) * u.1 + (k.2 : ℝ) * u.2) + c) ∂(volume.restrict unitSquare) = _
  rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  have hinner : ∀ u₁ : ℝ,
      ∫ u₂ in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * ((k.1 : ℝ) * u₁ + (k.2 : ℝ) * u₂) + c) =
        if k.2 = 0 then Real.cos (2 * Real.pi * (k.1 : ℝ) * u₁ + c) else 0 := fun u₁ => by
    have hrew : (fun u₂ : ℝ => Real.cos (2 * Real.pi * ((k.1 : ℝ) * u₁ + (k.2 : ℝ) * u₂) + c)) =
        fun u₂ => Real.cos (2 * Real.pi * (k.2 : ℝ) * u₂ + (2 * Real.pi * (k.1 : ℝ) * u₁ + c)) :=
      funext fun u₂ => by congr 1; ring
    rw [hrew, integral_Icc_cos_two_pi_int]
  simp_rw [hinner]
  by_cases hk2 : k.2 = 0
  · simp only [hk2, ↓reduceIte]; rw [integral_Icc_cos_two_pi_int]
    by_cases hk1 : k.1 = 0
    · have hk0 : k = (0, 0) := Prod.ext hk1 hk2; simp [hk0]
    · have hk0 : k ≠ (0, 0) := fun h => hk1 (congrArg Prod.fst h); rw [if_neg hk1, if_neg hk0]
  · have hk0 : k ≠ (0, 0) := fun h => hk2 (congrArg Prod.snd h); simp [hk2, hk0]

/-- For every `t > 0` and `x ∈ ℝ²`, the periodic heat kernel has unit integral on `unitSquare`. -/
theorem integral_torusHeatKernel_one (x : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u in unitSquare, torusHeatKernel 1 1 (x - u) t = 1 := by
  let f : ℤ × ℤ → ℝ × ℝ → ℝ := fun k u =>
    Real.exp (-lapEigRect 1 1 k * t) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - u.1) + (k.2 : ℝ) * (x.2 - u.2)))
  have hrew : ∀ u : ℝ × ℝ, torusHeatKernel 1 1 (x - u) t = ∑' k : ℤ × ℤ, f k u := fun u => by
    unfold torusHeatKernel; simp only [mul_one, div_one, one_mul, Prod.fst_sub, Prod.snd_sub, f]
  simp_rw [hrew]
  have hf_lint : ∀ k : ℤ × ℤ, ∫⁻ u in unitSquare, ‖f k u‖ₑ ≤ ENNReal.ofReal (Real.exp (-lapEigRect 1 1 k * t)) := fun k => by
    calc ∫⁻ u in unitSquare, ‖f k u‖ₑ
        ≤ ∫⁻ _u in unitSquare, ENNReal.ofReal (Real.exp (-lapEigRect 1 1 k * t)) := by
          refine lintegral_mono fun u => ?_; rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_; dsimp [f]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      _ = ENNReal.ofReal (Real.exp (-lapEigRect 1 1 k * t)) := by rw [setLIntegral_const, volume_unitSquare, mul_one]
  have hne_top : (∑' k : ℤ × ℤ, ∫⁻ u in unitSquare, ‖f k u‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hf_lint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_exp_neg_lapEigRect_one ht)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun k => (by dsimp [f]; fun_prop : Continuous _).aestronglyMeasurable) hne_top]
  have hint_k : ∀ k : ℤ × ℤ, ∫ u in unitSquare, f k u = if k = (0, 0) then 1 else 0 := fun k => by
    dsimp [f]; rw [integral_const_mul]
    have hcos : (fun u : ℝ × ℝ => Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - u.1) + (k.2 : ℝ) * (x.2 - u.2)))) =
        fun u => Real.cos (2 * Real.pi * (((-k).1 : ℝ) * u.1 + ((-k).2 : ℝ) * u.2) +
          2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) := funext fun u => by
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; congr 1; ring
    rw [hcos, integral_unitSquare_cos_two_pi_dot]
    by_cases hk : k = (0, 0)
    · subst hk; simp [lapEigRect]
    · have hnk : -k ≠ (0, 0) := fun h => hk (neg_eq_zero.mp h); simp [hk, hnk]
  simp_rw [hint_k, tsum_ite_eq]

/-- Exact cosine convolution on `unitSquare` against `torusHeatKernel 1 1`. -/
lemma integral_cos_mul_torusHeatKernel_one (k : ℤ × ℤ) (x y : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u in unitSquare,
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) *
        torusHeatKernel 1 1 (x - u) t =
      Real.exp (-lapEigRect 1 1 k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
  let g : ℤ × ℤ → ℝ × ℝ → ℝ := fun l u =>
    Real.exp (-lapEigRect 1 1 l * t) *
      (Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) *
        Real.cos (2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2))))
  have hrew : ∀ u : ℝ × ℝ,
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) *
        torusHeatKernel 1 1 (x - u) t = ∑' l : ℤ × ℤ, g l u := fun u => by
    unfold torusHeatKernel; simp only [mul_one, div_one, one_mul, Prod.fst_sub, Prod.snd_sub]
    rw [← tsum_mul_left]; refine tsum_congr fun l => by dsimp [g]; ring
  simp_rw [hrew]
  have hg_lint : ∀ l : ℤ × ℤ, ∫⁻ u in unitSquare, ‖g l u‖ₑ ≤ ENNReal.ofReal (Real.exp (-lapEigRect 1 1 l * t)) := fun l => by
    calc ∫⁻ u in unitSquare, ‖g l u‖ₑ
        ≤ ∫⁻ _u in unitSquare, ENNReal.ofReal (Real.exp (-lapEigRect 1 1 l * t)) := by
          refine lintegral_mono fun u => ?_; rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_; dsimp [g]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hc1 := Real.abs_cos_le_one (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)))
          have hc2 := Real.abs_cos_le_one (2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2)))
          have h1 : |Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)))| *
              |Real.cos (2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2)))| ≤ 1 :=
            (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact mul_le_of_le_one_right (Real.exp_pos _).le h1
      _ = ENNReal.ofReal (Real.exp (-lapEigRect 1 1 l * t)) := by rw [setLIntegral_const, volume_unitSquare, mul_one]
  have hne_top : (∑' l : ℤ × ℤ, ∫⁻ u in unitSquare, ‖g l u‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hg_lint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_exp_neg_lapEigRect_one ht)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun l => (by dsimp [g]; fun_prop : Continuous _).aestronglyMeasurable) hne_top]
  have hpair_int : ∀ l : ℤ × ℤ, ∫ u in unitSquare, g l u =
      (if l = k then (1 / 2) * Real.exp (-lapEigRect 1 1 k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) else 0) +
      (if l = -k then (1 / 2) * Real.exp (-lapEigRect 1 1 k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) else 0) := fun l => by
    have hsplit : ∀ u : ℝ × ℝ, g l u = ((1 / 2) * Real.exp (-lapEigRect 1 1 l * t)) *
        (Real.cos (2 * Real.pi * (((k - l).1 : ℝ) * u.1 + ((k - l).2 : ℝ) * u.2) +
            2 * Real.pi * ((l.1 : ℝ) * x.1 + (l.2 : ℝ) * x.2 - ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2))) +
         Real.cos (2 * Real.pi * (((k + l).1 : ℝ) * u.1 + ((k + l).2 : ℝ) * u.2) +
            2 * Real.pi * (-((l.1 : ℝ) * x.1 + (l.2 : ℝ) * x.2) - ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2)))) := fun u => by
      dsimp [g]
      have htrig := Real.two_mul_cos_mul_cos
        (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)))
        (2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2)))
      have ha : 2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)) +
          2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2)) =
          2 * Real.pi * (((k - l).1 : ℝ) * u.1 + ((k - l).2 : ℝ) * u.2) +
            2 * Real.pi * ((l.1 : ℝ) * x.1 + (l.2 : ℝ) * x.2 - ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2)) := by
        simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
      have hb : 2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)) -
          2 * Real.pi * ((l.1 : ℝ) * (x.1 - u.1) + (l.2 : ℝ) * (x.2 - u.2)) =
          2 * Real.pi * (((k + l).1 : ℝ) * u.1 + ((k + l).2 : ℝ) * u.2) +
            2 * Real.pi * (-((l.1 : ℝ) * x.1 + (l.2 : ℝ) * x.2) - ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2)) := by
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
      rw [ha, hb] at htrig
      linear_combination (Real.exp (-lapEigRect 1 1 l * t) / 2) * htrig
    have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
    simp_rw [hsplit, integral_const_mul]
    rw [integral_add
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp),
      integral_unitSquare_cos_two_pi_dot, integral_unitSquare_cos_two_pi_dot, mul_add]
    have hlap_neg : lapEigRect 1 1 (-k) = lapEigRect 1 1 k := by
      unfold lapEigRect; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
    congr 1
    · by_cases hlk : l = k
      · subst hlk
        have h0 : l - l = (0, 0) := sub_self l
        rw [if_pos h0, if_pos rfl]; congr 2; ring
      · have hne : k - l ≠ (0, 0) := fun h => hlk (sub_eq_zero.mp h).symm
        rw [if_neg hne, if_neg hlk, mul_zero]
    · by_cases hlk : l = -k
      · subst hlk
        have h0 : k + -k = (0, 0) := add_neg_cancel k
        rw [if_pos h0, if_pos rfl, hlap_neg]; congr 2
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
      · have hne : k + l ≠ (0, 0) := fun h => hlk (eq_neg_of_add_eq_zero_right h)
        rw [if_neg hne, if_neg hlk, mul_zero]
  simp_rw [hpair_int]
  rw [Summable.tsum_add (hasSum_ite_eq k _).summable (hasSum_ite_eq (-k) _).summable, tsum_ite_eq, tsum_ite_eq]; ring

/-! ### 2. Heat-Kernel Cutoff Massless Torus Green's Function & Uniform Mode Limit -/

/-- Zero-mode-removed finite-mode heat-kernel covariance on `T²`. -/
def masslessHeatCov (δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ (box2D N).erase (0, 0),
    Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ * fourierBasis2D k x * fourierBasis2D k y

/-- Continuum-mode heat-kernel cutoff massless torus Green's function `∫_δ^∞ (K_t(x - y) - 1) dt`. -/
def torusMasslessGreenHeat (δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi δ, (torusHeatKernel 1 1 (x - y) t - 1)

lemma lapEigRect_one_ge {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    4 * Real.pi ^ 2 ≤ lapEigRect 1 1 k := by
  unfold lapEigRect; simp only [div_one]
  have h1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
    have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    rcases hne with h | h
    · have : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [Int.one_le_abs h, sq_abs k.1] : (1 : ℤ) ≤ k.1 ^ 2)
      nlinarith [sq_nonneg (k.2 : ℝ)]
    · have : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [Int.one_le_abs h, sq_abs k.2] : (1 : ℤ) ≤ k.2 ^ 2)
      nlinarith [sq_nonneg (k.1 : ℝ)]
  nlinarith [sq_nonneg Real.pi]

lemma lapEigRect_one_pos {k : ℤ × ℤ} (hk : k ≠ (0, 0)) : 0 < lapEigRect 1 1 k :=
  lt_of_lt_of_le (by positivity) (lapEigRect_one_ge hk)

lemma summable_masslessHeat_weight {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℝ) else
      Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) := by
  refine ((summable_exp_neg_lapEigRect_one hδ).mul_left (4 * Real.pi ^ 2)⁻¹).of_nonneg_of_le
    (fun k => by
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le))
    (fun k => ?_)
  split_ifs with hk
  · positivity
  · rw [mul_comm (4 * Real.pi ^ 2)⁻¹, show -δ * lapEigRect 1 1 k = -lapEigRect 1 1 k * δ by ring]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (lapEigRect_one_ge hk)) (Real.exp_pos _).le

lemma torusHeatKernel_one_sub_one_eq_tsum (d : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    torusHeatKernel 1 1 d t - 1 =
      ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
        Real.exp (-lapEigRect 1 1 k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 + (k.2 : ℝ) * d.2)) := by
  unfold torusHeatKernel; simp only [mul_one, div_one, one_mul]
  let g : ℤ × ℤ → ℝ := fun k => if k = (0, 0) then 0 else
    Real.exp (-lapEigRect 1 1 k * t) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 + (k.2 : ℝ) * d.2))
  have hg_sum : Summable g := (summable_exp_neg_lapEigRect_one ht).of_norm_bounded fun k => by
    dsimp [g]; by_cases hk : k = (0, 0)
    · simp [hk]; positivity
    · simp only [hk, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have heq : (fun k : ℤ × ℤ => Real.exp (-lapEigRect 1 1 k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 + (k.2 : ℝ) * d.2))) =
      fun k => g k + if k = (0, 0) then 1 else 0 := funext fun k => by
    dsimp [g]; by_cases hk : k = (0, 0)
    · subst hk; simp [lapEigRect]
    · simp [hk]
  have hts : (∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 + (k.2 : ℝ) * d.2))) = (∑' k : ℤ × ℤ, g k) + 1 := by
    rw [heq, hg_sum.tsum_add (hasSum_ite_eq (0, 0) (1 : ℝ)).summable, tsum_ite_eq]
  change _ = ∑' k : ℤ × ℤ, g k; linarith

/-- Exact Fourier series representation of `torusMasslessGreenHeat δ x y` for `δ > 0`. -/
theorem torusMasslessGreenHeat_eq_tsum {δ : ℝ} (hδ : 0 < δ) (x y : ℝ × ℝ) :
    torusMasslessGreenHeat δ x y =
      ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
        Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
  let f : ℤ × ℤ → ℝ → ℝ := fun k t =>
    if k = (0, 0) then (0 : ℝ) else
      Real.exp (-lapEigRect 1 1 k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))
  unfold torusMasslessGreenHeat
  have hcongr : Set.EqOn (fun t : ℝ => torusHeatKernel 1 1 (x - y) t - 1)
      (fun t : ℝ => ∑' k : ℤ × ℤ, f k t) (Set.Ioi δ) := fun t ht => by
    dsimp only; exact torusHeatKernel_one_sub_one_eq_tsum (x - y) (lt_trans hδ ht)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hf_meas : ∀ k : ℤ × ℤ, AEStronglyMeasurable (f k) (volume.restrict (Set.Ioi δ)) := fun k => by
    dsimp [f]; split_ifs
    · exact aestronglyMeasurable_const
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hf_lint : ∀ k : ℤ × ℤ, ∫⁻ t in Set.Ioi δ, ‖f k t‖ₑ ≤
      ENNReal.ofReal (if k = (0, 0) then 0 else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) := fun k => by
    dsimp [f]; split_ifs with hk
    · simp
    · have hpos := lapEigRect_one_pos hk
      calc ∫⁻ t in Set.Ioi δ, ‖Real.exp (-lapEigRect 1 1 k * t) *
              Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))‖ₑ
          ≤ ∫⁻ t in Set.Ioi δ, ENNReal.ofReal (Real.exp (-lapEigRect 1 1 k * t)) := by
            refine lintegral_mono fun t => ?_; rw [Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        _ = ENNReal.ofReal (∫ t in Set.Ioi δ, Real.exp (-lapEigRect 1 1 k * t)) :=
            (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hpos) δ)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
        _ = ENNReal.ofReal (Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) := by
            rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hpos) δ]; congr 1
            rw [show -lapEigRect 1 1 k * δ = -δ * lapEigRect 1 1 k by ring]; ring
  have hne_top : (∑' k : ℤ × ℤ, ∫⁻ t in Set.Ioi δ, ‖f k t‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hf_lint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
      by_cases hk : k = (0, 0)
      · simp [hk]
      · simp only [hk, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le))
      (summable_masslessHeat_weight hδ)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hf_meas hne_top]
  refine tsum_congr fun k => ?_; dsimp [f]; split_ifs with hk
  · simp
  · have hpos := lapEigRect_one_pos hk
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hpos) δ,
      show -lapEigRect 1 1 k * δ = -δ * lapEigRect 1 1 k by ring]; ring

lemma masslessHeatCov_eq_sum_cos (δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    masslessHeatCov δ N x y =
      ∑ k ∈ (box2D N).erase (0, 0),
        Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
  have hmem_neg : ∀ k ∈ (box2D N).erase (0, 0), -k ∈ (box2D N).erase (0, 0) := fun k hk => by
    rw [Finset.mem_erase] at hk ⊢; exact ⟨fun h => hk.1 (neg_eq_zero.mp h), neg_mem_box2D hk.2⟩
  have h2 : 2 * masslessHeatCov δ N x y =
      2 * ∑ k ∈ (box2D N).erase (0, 0),
        Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
    rw [two_mul]
    have hneg : masslessHeatCov δ N x y =
        ∑ k ∈ (box2D N).erase (0, 0),
          Real.exp (-δ * lapEigRect 1 1 (-k)) * (lapEigRect 1 1 (-k))⁻¹ *
            fourierBasis2D (-k) x * fourierBasis2D (-k) y :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) hmem_neg hmem_neg
        (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => by simp only [neg_neg])
    nth_rw 2 [hneg]; unfold masslessHeatCov
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlap : lapEigRect 1 1 (-k) = lapEigRect 1 1 k := by
      unfold lapEigRect; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
    have hp := fourierBasis2D_pair_mul k x y
    have hnegθ : 2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2)) =
        -(2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
    rw [hnegθ, Real.cos_neg] at hp; rw [hlap]
    linear_combination (Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) * hp
  linarith

/-- Uniform convergence `masslessHeatCov δ N x y → torusMasslessGreenHeat δ x y` as `N → ∞`. -/
theorem tendsto_masslessHeatCov_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y : ℝ × ℝ,
      |masslessHeatCov δ N x y - torusMasslessGreenHeat δ x y| < ε := by
  let w : ℤ × ℤ → ℝ := fun k => if k = (0, 0) then 0 else Real.exp (-δ * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹
  have hw_sum : Summable w := summable_masslessHeat_weight hδ
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp [w]; by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)
  intro ε hε
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hw_sum.hasSum) (ε / 2) (half_pos hε)
  let N₀ : ℕ := F.sup (fun k => max k.1.natAbs k.2.natAbs)
  refine ⟨N₀, fun N hN x y => ?_⟩
  have hF_sub : F ⊆ box2D N := fun k hk => by
    have hle : max k.1.natAbs k.2.natAbs ≤ N₀ := Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hk
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]
    have h1 : k.1.natAbs ≤ N := (le_max_left _ _).trans (hle.trans hN)
    have h2 : k.2.natAbs ≤ N := (le_max_right _ _).trans (hle.trans hN)
    omega
  let a : ℤ × ℤ → ℝ := fun k => w k * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))
  have ha_sum : Summable a := hw_sum.of_norm_bounded fun k => by
    dsimp [a]; rw [abs_mul, abs_of_nonneg (hw_nn k)]
    exact mul_le_of_le_one_right (hw_nn k) (Real.abs_cos_le_one _)
  have hcov_eq : masslessHeatCov δ N x y = ∑ k ∈ box2D N, a k := by
    rw [masslessHeatCov_eq_sum_cos, ← Finset.sum_erase_add _ _ (show (0, 0) ∈ box2D N by simp [box2D])]
    have ha0 : a (0, 0) = 0 := by simp [a, w]
    rw [ha0, add_zero]
    exact Finset.sum_congr rfl fun k hk => by simp [a, w, (Finset.mem_erase.mp hk).1]
  have hlim_eq : torusMasslessGreenHeat δ x y = ∑' k : ℤ × ℤ, a k := by
    rw [torusMasslessGreenHeat_eq_tsum hδ x y]; exact tsum_congr fun k => by dsimp [a, w]; split_ifs <;> simp
  rw [hcov_eq, hlim_eq]
  have htail : |(∑ k ∈ box2D N, a k) - ∑' k : ℤ × ℤ, a k| ≤ (∑' k : ℤ × ℤ, w k) - ∑ k ∈ box2D N, w k := by
    rw [← ha_sum.sum_add_tsum_compl (s := box2D N), sub_add_cancel_left, abs_neg,
      ← hw_sum.sum_add_tsum_compl (s := box2D N), add_sub_cancel_left]
    have hnorm := norm_tsum_le_tsum_norm (ha_sum.subtype ((box2D N)ᶜ : Set (ℤ × ℤ))).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (Summable.tsum_le_tsum (fun k => ?_) (ha_sum.subtype _).norm (hw_sum.subtype _))
    dsimp [a]; rw [abs_mul, abs_of_nonneg (hw_nn k.1)]
    exact mul_le_of_le_one_right (hw_nn k.1) (Real.abs_cos_le_one _)
  have hF_bd : (∑' k : ℤ × ℤ, w k) - ∑ k ∈ box2D N, w k < ε / 2 := by
    have hle := hF (box2D N) hF_sub
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hw_sum.sum_le_tsum (box2D N) (fun k _ => hw_nn k)))] at hle
    exact hle
  linarith

/-! ### 3. Periodic Shift Invariance on `unitSquare` -/

private lemma integral_Icc_periodic_shift {f : ℝ → ℝ} (hf : ∀ u : ℝ, f (u + 1) = f u) (a : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, f (u - a) = ∫ u in Set.Icc (0 : ℝ) 1, f u := by
  have hper : Function.Periodic f 1 := hf
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right f a, zero_sub, show (1 : ℝ) - a = (-a) + 1 by ring]
  simpa only [zero_add] using hper.intervalIntegral_add_eq (-a) 0

/-- Exact `ℝ²`-shift invariance of integrals of `ℤ²`-periodic functions over `unitSquare`. -/
theorem integral_unitSquare_periodic_shift {f : ℝ × ℝ → ℝ}
    (hf1 : ∀ p : ℝ × ℝ, f (p.1 + 1, p.2) = f p)
    (hf2 : ∀ p : ℝ × ℝ, f (p.1, p.2 + 1) = f p)
    (hint : IntegrableOn f unitSquare volume) (y : ℝ × ℝ) :
    IntegrableOn (fun x => f (x - y)) unitSquare volume ∧
    ∫ x in unitSquare, f (x - y) = ∫ x in unitSquare, f x := by
  have hshift_int : ∀ (m n : ℤ) (p : ℝ × ℝ), f (p.1 + (m : ℝ), p.2 + (n : ℝ)) = f p := fun m n p => by
    have h1 : ∀ (k : ℤ) (a b : ℝ), f (a + (k : ℝ), b) = f (a, b) := fun k a b => by
      induction k using Int.induction_on with
      | zero => simp
      | succ r ih =>
        have hstep : f (a + (((r : ℤ) + 1 : ℤ) : ℝ), b) = f ((a + ((r : ℤ) : ℝ)) + 1, b) :=
          congrArg f (Prod.ext (by push_cast; ring) rfl)
        rw [hstep, hf1 (a + ((r : ℤ) : ℝ), b), ih]
      | pred r ih =>
        have hb := hf1 (a + (((-r - 1 : ℤ) : ℝ)), b)
        rw [show a + (((-r - 1 : ℤ) : ℝ)) + 1 = a + ((-r : ℤ) : ℝ) by push_cast; ring, ih] at hb
        exact hb.symm
    have h2 : ∀ (k : ℤ) (a b : ℝ), f (a, b + (k : ℝ)) = f (a, b) := fun k a b => by
      induction k using Int.induction_on with
      | zero => simp
      | succ r ih =>
        have hstep : f (a, b + (((r : ℤ) + 1 : ℤ) : ℝ)) = f (a, (b + ((r : ℤ) : ℝ)) + 1) :=
          congrArg f (Prod.ext rfl (by push_cast; ring))
        rw [hstep, hf2 (a, b + ((r : ℤ) : ℝ)), ih]
      | pred r ih =>
        have hb := hf2 (a, b + (((-r - 1 : ℤ) : ℝ)))
        rw [show b + (((-r - 1 : ℤ) : ℝ)) + 1 = b + ((-r : ℤ) : ℝ) by push_cast; ring, ih] at hb
        exact hb.symm
    exact (h1 m p.1 (p.2 + (n : ℝ))).trans (h2 n p.1 p.2)
  have hint_cell : ∀ m n : ℤ,
      IntegrableOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) volume := fun m n => by
    let g : ℝ × ℝ → ℝ × ℝ := fun p => p + ((m : ℝ), (n : ℝ))
    have hmp : MeasurePreserving g volume volume := measurePreserving_add_right volume ((m : ℝ), (n : ℝ))
    have hpre : g ⁻¹' (Set.Icc (m : ℝ) ((m : ℝ) + 1) ×ˢ Set.Icc (n : ℝ) ((n : ℝ) + 1)) = unitSquare := by
      ext ⟨a, b⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, unitSquare, g, Prod.fst_add, Prod.snd_add]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcomp : IntegrableOn (f ∘ g) unitSquare volume :=
      hint.congr_fun (fun p _ => (hshift_int m n p).symm) measurableSet_unitSquare
    rw [← hpre] at hcomp
    exact (hmp.integrableOn_comp_preimage (Homeomorph.addRight ((m : ℝ), (n : ℝ))).measurableEmbedding).mp hcomp
  let m0 : ℤ := ⌊-y.1⌋
  let n0 : ℤ := ⌊-y.2⌋
  have hsub : (Set.Icc (-y.1) (1 - y.1) ×ˢ Set.Icc (-y.2) (1 - y.2)) ⊆
      ((Set.Icc (m0 : ℝ) ((m0 : ℝ) + 1) ×ˢ Set.Icc (n0 : ℝ) ((n0 : ℝ) + 1)) ∪
       (Set.Icc ((m0 + 1 : ℤ) : ℝ) (((m0 + 1 : ℤ) : ℝ) + 1) ×ˢ Set.Icc (n0 : ℝ) ((n0 : ℝ) + 1))) ∪
      ((Set.Icc (m0 : ℝ) ((m0 : ℝ) + 1) ×ˢ Set.Icc ((n0 + 1 : ℤ) : ℝ) (((n0 + 1 : ℤ) : ℝ) + 1)) ∪
       (Set.Icc ((m0 + 1 : ℤ) : ℝ) (((m0 + 1 : ℤ) : ℝ) + 1) ×ˢ Set.Icc ((n0 + 1 : ℤ) : ℝ) (((n0 + 1 : ℤ) : ℝ) + 1))) := by
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    have hm_le := Int.floor_le (-y.1); have hm_lt := Int.lt_floor_add_one (-y.1)
    have hn_le := Int.floor_le (-y.2); have hn_lt := Int.lt_floor_add_one (-y.2)
    by_cases ha : a ≤ (m0 : ℝ) + 1 <;> by_cases hb : b ≤ (n0 : ℝ) + 1
    · exact Or.inl (Or.inl ⟨⟨by linarith, ha⟩, ⟨by linarith, hb⟩⟩)
    · exact Or.inr (Or.inl ⟨⟨by linarith, ha⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by linarith, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
  have hint_shift_set : IntegrableOn f (Set.Icc (-y.1) (1 - y.1) ×ˢ Set.Icc (-y.2) (1 - y.2)) volume :=
    (((hint_cell m0 n0).union (hint_cell (m0 + 1) n0)).union
      ((hint_cell m0 (n0 + 1)).union (hint_cell (m0 + 1) (n0 + 1)))).mono_set hsub
  have hint_y : IntegrableOn (fun x => f (x - y)) unitSquare volume := by
    have hmp : MeasurePreserving (fun x : ℝ × ℝ => x + (-y)) volume volume := measurePreserving_add_right volume (-y)
    have hpre : (fun x : ℝ × ℝ => x + (-y)) ⁻¹' (Set.Icc (-y.1) (1 - y.1) ×ˢ Set.Icc (-y.2) (1 - y.2)) = unitSquare := by
      ext ⟨a, b⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, unitSquare, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hiff := (hmp.integrableOn_comp_preimage (Homeomorph.addRight (-y)).measurableEmbedding
      (s := Set.Icc (-y.1) (1 - y.1) ×ˢ Set.Icc (-y.2) (1 - y.2)) (f := f))
    rw [hpre] at hiff
    exact (hiff.mpr hint_shift_set).congr (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
  refine ⟨hint_y, ?_⟩
  have hprod_y : Integrable (fun x : ℝ × ℝ => f (x - y))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_y
  have hprod_0 : Integrable f
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
  change ∫ x, f (x - y) ∂(volume.restrict unitSquare) = ∫ x, f x ∂(volume.restrict unitSquare)
  rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod_y, integral_prod _ hprod_0]
  have hinner : ∀ x₁ : ℝ, ∫ x₂ in Set.Icc (0 : ℝ) 1, f ((x₁, x₂) - y) =
      ∫ x₂ in Set.Icc (0 : ℝ) 1, f (x₁ - y.1, x₂) := fun x₁ => by
    have hrew : (fun x₂ : ℝ => f ((x₁, x₂) - y)) = fun x₂ => f (x₁ - y.1, x₂ - y.2) := funext fun _ => rfl
    rw [hrew]; exact integral_Icc_periodic_shift (f := fun u => f (x₁ - y.1, u)) (fun u => hf2 (x₁ - y.1, u)) y.2
  simp_rw [hinner]
  exact integral_Icc_periodic_shift (f := fun u => ∫ x₂ in Set.Icc (0 : ℝ) 1, f (u, x₂))
    (fun u => setIntegral_congr_fun measurableSet_Icc fun x₂ _ => hf1 (u, x₂)) y.1

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
