/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaTransition
import Mathlib.Analysis.Convex.Deriv

/-!
# Supported Positive Near-Maximizers and Circle Quantile Partitions

Provides the continuum-to-quantile preparation for the large-`N` Gross–Witten–Wadia
lower bound across ALL couplings `λ > 0`:

1. **Integrability and concavity (`integrableOn_mul_logPotential`, `gwwEnergy_convex_combo`):**
   unconditional integrability of `f · logPotential g` on `(-π, π]` and concavity of
   `gwwEnergy λ` on admissible circle densities.
2. **Support compression and uniform flooring (`exists_supported_positive_near_maximizer`):**
   compresses the exact GWW variational optimizer onto `(-s π, s π]` (`0 < s < 1`) with
   explicit energy loss `≤ (2 π / λ)(1 - s) - log s` (via concavity of `sin` on `[0, π]`),
   then mixes with the uniform density on `(-s π, s π]` to obtain an admissible near-maximizer
   uniformly bounded above and strictly below away from zero on `(-s π, s π]`.
3. **Circle quantile partition (`exists_circle_quantile_partition`):**
   constructs exact equal-mass (`1 / N`) quantile intervals `a₀ < a₁ < … < a_N` inside
   `[-s π, s π]` with two-sided spacing `(l - k) / (M N) ≤ a_l - a_k ≤ (l - k) / (m N)`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Integrability and Concavity of `gwwEnergy` -/

/-- Uniform pointwise bound on `logPotential g`. -/
lemma abs_logPotential_le {g : ℝ → ℝ} (hg : BoundedOnCircle g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, |logPotential g θ| ≤ C := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  refine ⟨Mg * ∫ t in -Real.pi..Real.pi, |logSineKernel t|,
    mul_nonneg hMg0 (intervalIntegral.integral_nonneg hpi fun _ _ => abs_nonneg _), fun θ => ?_⟩
  rw [logPotential, intervalIntegral.integral_of_le hpi]
  have hdom : IntegrableOn (fun φ => Mg * |logSineKernel (θ - φ)|) (Ioc (-Real.pi) Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
      ((intervalIntegrable_logSineKernel θ (-Real.pi) Real.pi).abs.const_mul Mg)
  calc |∫ φ in Ioc (-Real.pi) Real.pi, logSineKernel (θ - φ) * g φ|
      ≤ ∫ φ in Ioc (-Real.pi) Real.pi, |logSineKernel (θ - φ) * g φ| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun φ => logSineKernel (θ - φ) * g φ) (μ := volume.restrict (Ioc (-Real.pi) Real.pi))
    _ ≤ ∫ φ in Ioc (-Real.pi) Real.pi, Mg * |logSineKernel (θ - φ)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        rw [abs_mul, mul_comm]; exact mul_le_mul (hMg φ hφ) le_rfl (abs_nonneg _) hMg0
    _ = Mg * ∫ t in -Real.pi..Real.pi, |logSineKernel t| := by
        rw [← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_const_mul, integral_abs_logSineKernel_sub]

/-- Measurability of `u ↦ logPotential g (c * u)` on `(-π, π]`. -/
lemma aestronglyMeasurable_logPotential_comp_mul {g : ℝ → ℝ} (hg : BoundedOnCircle g) (c : ℝ) :
    AEStronglyMeasurable (fun u => logPotential g (c * u)) (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hker : Measurable (fun p : ℝ × ℝ => logSineKernel (c * p.1 - p.2)) :=
    Real.measurable_log.comp (continuous_abs.measurable.comp
      (measurable_const.mul (Real.continuous_sin.measurable.comp
        (((measurable_const.mul measurable_fst).sub measurable_snd).div_const 2))))
  have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => logSineKernel (c * p.1 - p.2) * g p.2) (μ.prod μ) :=
    hker.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
  exact hprod.integral_prod_right'.congr (ae_of_all _ fun u => by
    dsimp only [μ]; rw [logPotential, intervalIntegral.integral_of_le hpi])

/-- Integrability of `f · logPotential g` on `(-π, π]` for bounded circle functions. -/
lemma integrableOn_mul_logPotential {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g) :
    IntegrableOn (fun θ => f θ * logPotential g θ) (Ioc (-Real.pi) Real.pi) volume := by
  obtain ⟨C, _, hC⟩ := abs_logPotential_le hg
  have hmeas : AEStronglyMeasurable (logPotential g) (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    (aestronglyMeasurable_logPotential_comp_mul hg 1).congr (ae_of_all _ fun θ => by simp)
  exact (hf.integrableOn.bdd_mul (c := C) hmeas
    (ae_of_all _ fun θ => by simpa [Real.norm_eq_abs] using hC θ)).congr (ae_of_all _ fun _ => mul_comm _ _)

/-- Concavity of `gwwEnergy lam` on admissible circle densities. -/
lemma gwwEnergy_convex_combo {lam γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {f g : ℝ → ℝ}
    (hf : GWWAdmissibleDensity f) (hg : GWWAdmissibleDensity g) :
    (1 - γ) * gwwEnergy lam f + γ * gwwEnergy lam g ≤
      gwwEnergy lam (fun θ => (1 - γ) * f θ + γ * g θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let h : ℝ → ℝ := fun θ => (1 - γ) * f θ + γ * g θ
  have hh_bdd : BoundedOnCircle h := by
    obtain ⟨Mf, hMf0, hMf⟩ := hf.boundedOnCircle.bounded
    obtain ⟨Mg, hMg0, hMg⟩ := hg.boundedOnCircle.bounded
    refine ⟨(aestronglyMeasurable_const.mul hf.boundedOnCircle.aestronglyMeasurable).add
      (aestronglyMeasurable_const.mul hg.boundedOnCircle.aestronglyMeasurable),
      ⟨(1 - γ) * Mf + γ * Mg, by positivity, fun θ hθ => ?_⟩⟩
    calc |(1 - γ) * f θ + γ * g θ|
        ≤ |(1 - γ) * f θ| + |γ * g θ| := abs_add_le _ _
      _ = (1 - γ) * |f θ| + γ * |g θ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hγ0]
      _ ≤ (1 - γ) * Mf + γ * Mg := add_le_add (mul_le_mul_of_nonneg_left (hMf θ hθ) (by linarith))
          (mul_le_mul_of_nonneg_left (hMg θ hθ) hγ0)
  have hlin : ∀ (w : ℝ → ℝ), (∀ θ, |w θ| ≤ 1) → Continuous w →
      (∫ θ in -Real.pi..Real.pi, w θ * h θ) =
        (1 - γ) * (∫ θ in -Real.pi..Real.pi, w θ * f θ) + γ * (∫ θ in -Real.pi..Real.pi, w θ * g θ) := by
    intro w hw hwc
    have hi : ∀ {p : ℝ → ℝ}, BoundedOnCircle p → IntervalIntegrable (fun θ => w θ * p θ) volume (-Real.pi) Real.pi :=
      fun hp => (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
        (hp.integrableOn.bdd_mul (c := 1) hwc.aestronglyMeasurable
          (ae_of_all _ fun θ => by simpa [Real.norm_eq_abs] using hw θ))
    have hrew : (fun θ => w θ * h θ) = fun θ => (1 - γ) * (w θ * f θ) + γ * (w θ * g θ) :=
      funext fun _ => by dsimp only [h]; ring
    rw [hrew, intervalIntegral.integral_add ((hi hf.boundedOnCircle).const_mul _) ((hi hg.boundedOnCircle).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcos_lin : ∀ k : ℕ, fourierCosMode h k = (1 - γ) * fourierCosMode f k + γ * fourierCosMode g k := fun k =>
    hlin (fun θ => Real.cos ((k : ℝ) * θ)) (fun _ => Real.abs_cos_le_one _) (by fun_prop)
  have hsin_lin : ∀ k : ℕ, fourierSinMode h k = (1 - γ) * fourierSinMode f k + γ * fourierSinMode g k := fun k =>
    hlin (fun θ => Real.sin ((k : ℝ) * θ)) (fun _ => Real.abs_sin_le_one _) (by fun_prop)
  have hlog_conc : (1 - γ) * logEnergy f + γ * logEnergy g ≤ logEnergy h := by
    rw [logEnergy_eq_neg_tsum hf.boundedOnCircle, logEnergy_eq_neg_tsum hg.boundedOnCircle,
      logEnergy_eq_neg_tsum hh_bdd]
    have hsf := summable_logEnergy_terms hf.boundedOnCircle
    have hsg := summable_logEnergy_terms hg.boundedOnCircle
    have hsh := summable_logEnergy_terms hh_bdd
    have htsum_le : (∑' k : ℕ, (fourierCosMode h (k + 1) ^ 2 + fourierSinMode h (k + 1) ^ 2) / (k + 1 : ℝ)) ≤
        (1 - γ) * (∑' k : ℕ, (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ)) +
        γ * (∑' k : ℕ, (fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2) / (k + 1 : ℝ)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsf.mul_left (1 - γ)).tsum_add (hsg.mul_left γ)]
      refine hsh.tsum_le_tsum (fun k => ?_) ((hsf.mul_left (1 - γ)).add (hsg.mul_left γ))
      rw [hcos_lin, hsin_lin]
      have h1 : 0 ≤ γ * (1 - γ) * ((fourierCosMode f (k + 1) - fourierCosMode g (k + 1)) ^ 2 +
          (fourierSinMode f (k + 1) - fourierSinMode g (k + 1)) ^ 2) := by positivity
      have h2 : ((1 - γ) * fourierCosMode f (k + 1) + γ * fourierCosMode g (k + 1)) ^ 2 +
          ((1 - γ) * fourierSinMode f (k + 1) + γ * fourierSinMode g (k + 1)) ^ 2 ≤
          (1 - γ) * (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) +
          γ * (fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))
      linarith [show ((1 - γ) * (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) +
            γ * (fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2)) / (k + 1 : ℝ) =
          (1 - γ) * ((fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ)) +
          γ * ((fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2) / (k + 1 : ℝ)) by ring]
    linarith
  unfold gwwEnergy; rw [hcos_lin 1]; linarith

/-! ### Section 2: Support Compression and Floored Near-Maximizer -/

/-- Compressed density supported on `(-s π, s π]` for `0 < s < 1`. -/
def compressDensity (s : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (Ioc (-(s * Real.pi)) (s * Real.pi)).indicator (fun t => (1 / s) * ρ (t / s)) θ

/-- Uniform probability density on `(-s π, s π]` for `0 < s < 1`. -/
def uniformArcDensity (s : ℝ) (θ : ℝ) : ℝ :=
  (Ioc (-(s * Real.pi)) (s * Real.pi)).indicator (fun _ => 1 / (2 * s * Real.pi)) θ

private lemma sin_mul_ge_mul_sin {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    s * Real.sin x ≤ Real.sin (s * x) := by
  have hconc : ConcaveOn ℝ (Icc 0 Real.pi) Real.sin := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi) Real.continuous_sin.continuousOn
      Real.differentiable_sin.differentiableOn ?_ ?_
    · rw [show deriv Real.sin = Real.cos from funext fun t => (Real.hasDerivAt_sin t).deriv]
      exact Real.differentiable_cos.differentiableOn
    · intro t ht; rw [interior_Icc] at ht
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [show deriv Real.sin = Real.cos from funext fun u => (Real.hasDerivAt_sin u).deriv,
        (Real.hasDerivAt_cos t).deriv]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le]
  have h := hconc.2 (show x ∈ Icc 0 Real.pi from ⟨hx0, hx1⟩)
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    hs0 (by linarith) (by ring : s + (1 - s) = 1)
  simpa [smul_eq_mul, Real.sin_zero] using h

private lemma integral_mul_compressDensity {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f ρ : ℝ → ℝ) :
    (∫ θ in -Real.pi..Real.pi, f θ * compressDensity s ρ θ) =
      ∫ u in -Real.pi..Real.pi, f (s * u) * ρ u := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hspi : -(s * Real.pi) ≤ s * Real.pi := by nlinarith [Real.pi_pos]
  have hcut : (∫ θ in -Real.pi..Real.pi, f θ * compressDensity s ρ θ) =
      ∫ θ in -(s * Real.pi)..(s * Real.pi), f θ * ((1 / s) * ρ (θ / s)) := by
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hspi]
    have hsub : Ioc (-(s * Real.pi)) (s * Real.pi) ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ =>
      ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      rw [compressDensity, indicator_of_mem hθ]
    · exact ae_of_all _ fun θ hθ => by rw [compressDensity, indicator_of_notMem hθ.2, mul_zero]
  rw [hcut]
  have hrew : (fun θ : ℝ => f θ * ((1 / s) * ρ (θ / s))) =
      fun θ => (1 / s) * (f (s * (s⁻¹ * θ)) * ρ (s⁻¹ * θ)) := funext fun θ => by
    rw [show θ / s = s⁻¹ * θ by rw [div_eq_inv_mul], mul_inv_cancel_left₀ hs0.ne', mul_left_comm]
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => f (s * u) * ρ u) (inv_ne_zero hs0.ne')]
  have h1 : s⁻¹ * -(s * Real.pi) = -Real.pi := by rw [mul_neg, inv_mul_cancel_left₀ hs0.ne']
  have h2 : s⁻¹ * (s * Real.pi) = Real.pi := inv_mul_cancel_left₀ hs0.ne' Real.pi
  rw [h1, h2, smul_eq_mul, inv_inv, ← mul_assoc, one_div_mul_cancel hs0.ne', one_mul]

lemma compressDensity_admissible {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ρ : ℝ → ℝ}
    (hρ : GWWAdmissibleDensity ρ) : GWWAdmissibleDensity (compressDensity s ρ) := by
  obtain ⟨M, hM0, hM⟩ := hρ.boundedOnCircle.bounded
  have hdiv_mem : ∀ {θ : ℝ}, θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi) → θ / s ∈ Ioc (-Real.pi) Real.pi := fun hmem =>
    ⟨(lt_div_iff₀ hs0).mpr (by linarith [hmem.1]), (div_le_iff₀ hs0).mpr (by linarith [hmem.2])⟩
  have hmeas : AEStronglyMeasurable (compressDensity s ρ) (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    have hcomp : AEStronglyMeasurable
        ((Ioc (-(s * Real.pi)) (s * Real.pi)).indicator
          (fun θ : ℝ => (1 / s) * hρ.boundedOnCircle.aestronglyMeasurable.mk ρ (θ / s)))
        (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      (aestronglyMeasurable_const.mul
        ((hρ.boundedOnCircle.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_id.div_const s)).aestronglyMeasurable)).indicator measurableSet_Ioc
    refine hcomp.congr ?_
    have hae_mk := hρ.boundedOnCircle.aestronglyMeasurable.ae_eq_mk
    let Nset : Set ℝ := toMeasurable volume {u ∈ Ioc (-Real.pi) Real.pi | ρ u ≠ hρ.boundedOnCircle.aestronglyMeasurable.mk ρ u}
    have hN0 : volume Nset = 0 := by
      rw [measure_toMeasurable]
      have h1 := ae_iff.mp hae_mk
      rw [Measure.restrict_apply' measurableSet_Ioc] at h1
      rwa [show {u | u ∈ Ioc (-Real.pi) Real.pi ∧ ρ u ≠ hρ.boundedOnCircle.aestronglyMeasurable.mk ρ u} =
        {a | ¬ ρ a = hρ.boundedOnCircle.aestronglyMeasurable.mk ρ a} ∩ Ioc (-Real.pi) Real.pi by
        ext u; simp [and_comm]]
    have hpre0 : volume ((fun θ : ℝ => θ / s) ⁻¹' Nset) = 0 := by
      rw [show (fun θ : ℝ => θ / s) = fun θ => s⁻¹ * θ from funext fun θ => by ring,
        Real.volume_preimage_mul_left (inv_ne_zero hs0.ne'), hN0, mul_zero]
    have hae_not : ∀ᵐ θ ∂volume, θ / s ∉ Nset := by rw [ae_iff]; simp only [not_not]; exact hpre0
    filter_upwards [ae_restrict_of_ae hae_not] with θ hθN
    by_cases hmem : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
    · have heq : ρ (θ / s) = hρ.boundedOnCircle.aestronglyMeasurable.mk ρ (θ / s) := by
        by_contra hcon; exact hθN (subset_toMeasurable volume _ ⟨hdiv_mem hmem, hcon⟩)
      rw [indicator_of_mem hmem, compressDensity, indicator_of_mem hmem, heq]
    · rw [indicator_of_notMem hmem, compressDensity, indicator_of_notMem hmem]
  refine ⟨⟨hmeas, ⟨(1 / s) * M, by positivity, fun θ _ => by
    unfold compressDensity; by_cases hmem : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
    · rw [indicator_of_mem hmem, abs_mul, abs_of_pos (by positivity : 0 < 1 / s)]
      exact mul_le_mul_of_nonneg_left (hM (θ / s) (hdiv_mem hmem)) (by positivity)
    · rw [indicator_of_notMem hmem, abs_zero]; positivity⟩⟩, fun θ _ => by
    unfold compressDensity; by_cases hmem : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
    · rw [indicator_of_mem hmem]; exact mul_nonneg (by positivity) (hρ.nonneg (θ / s) (hdiv_mem hmem))
    · rw [indicator_of_notMem hmem],
    by simpa [one_mul, hρ.integral_eq_one] using integral_mul_compressDensity hs0 hs1 (fun _ => 1) ρ⟩

lemma uniformArcDensity_admissible {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    GWWAdmissibleDensity (uniformArcDensity s) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hspi : -(s * Real.pi) ≤ s * Real.pi := by nlinarith [Real.pi_pos]
  have hmeas : AEStronglyMeasurable (uniformArcDensity s) (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioc
  refine ⟨⟨hmeas, ⟨1 / (2 * s * Real.pi), by positivity, fun θ _ => by
    unfold uniformArcDensity; by_cases h : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
    · rw [indicator_of_mem h, abs_of_pos (by positivity)]
    · rw [indicator_of_notMem h, abs_zero]; positivity⟩⟩, fun θ _ => by
    unfold uniformArcDensity; by_cases h : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
    · rw [indicator_of_mem h]; positivity
    · rw [indicator_of_notMem h], ?_⟩
  rw [intervalIntegral.integral_of_le hpi]
  have hsub : Ioc (-(s * Real.pi)) (s * Real.pi) ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ =>
    ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
  rw [show uniformArcDensity s = (Ioc (-(s * Real.pi)) (s * Real.pi)).indicator (fun _ => 1 / (2 * s * Real.pi)) from rfl,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hspi]
  rw [show s * Real.pi - -(s * Real.pi) = 2 * s * Real.pi by ring,
    mul_comm, one_div_mul_cancel (by positivity)]

/-- Energy lower bound under support compression `θ ↦ (1/s) ρ(θ/s)` onto `(-s π, s π]`. -/
lemma gwwEnergy_compressDensity_ge {lam s : ℝ} (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s < 1)
    {ρ : ℝ → ℝ} (hρ : GWWAdmissibleDensity ρ) :
    gwwEnergy lam ρ - (2 * Real.pi / lam) * (1 - s) + Real.log s ≤
      gwwEnergy lam (compressDensity s ρ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcs := compressDensity_admissible hs0 hs1 hρ
  have hcos_ge : fourierCosMode ρ 1 - Real.pi * (1 - s) ≤ fourierCosMode (compressDensity s ρ) 1 := by
    have heq : fourierCosMode (compressDensity s ρ) 1 = ∫ u in -Real.pi..Real.pi, Real.cos (s * u) * ρ u := by
      simpa [fourierCosMode] using integral_mul_compressDensity hs0 hs1 (fun θ => Real.cos θ) ρ
    rw [heq, fourierCosMode]; simp only [Nat.cast_one, one_mul]
    have hcos_int : IntegrableOn (fun u => Real.cos u * ρ u) (Ioc (-Real.pi) Real.pi) volume :=
      (hρ.boundedOnCircle.cos_mul_integrableOn 1).congr (ae_of_all _ fun u => by simp)
    have hdiff : (∫ u in -Real.pi..Real.pi, (Real.cos u - Real.pi * (1 - s)) * ρ u) ≤
        ∫ u in -Real.pi..Real.pi, Real.cos (s * u) * ρ u := by
      rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
      have hsub_int : IntegrableOn (fun u => (Real.cos u - Real.pi * (1 - s)) * ρ u) (Ioc (-Real.pi) Real.pi) volume :=
        (hcos_int.sub (hρ.boundedOnCircle.integrableOn.const_mul (Real.pi * (1 - s)))).congr
          (ae_of_all _ fun u => by simp only [Pi.sub_apply]; ring)
      refine integral_mono_ae hsub_int (hρ.boundedOnCircle.cos_mul_integrableOn s) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      refine mul_le_mul_of_nonneg_right ?_ (hρ.nonneg u hu)
      have hlip := Real.abs_cos_sub_cos_le (s * u) u
      have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hmul : |s * u - u| ≤ Real.pi * (1 - s) := by
        rw [show s * u - u = -(1 - s) * u by ring, abs_mul, abs_neg, abs_of_pos (by linarith)]
        nlinarith
      linarith [(abs_le.mp (hlip.trans hmul)).1]
    have hsub_eq : (∫ u in -Real.pi..Real.pi, (Real.cos u - Real.pi * (1 - s)) * ρ u) =
        (∫ u in -Real.pi..Real.pi, Real.cos u * ρ u) - Real.pi * (1 - s) := by
      have hrew : (fun u => (Real.cos u - Real.pi * (1 - s)) * ρ u) =
          fun u => Real.cos u * ρ u - (Real.pi * (1 - s)) * ρ u := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr hcos_int)
        (hρ.boundedOnCircle.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, hρ.integral_eq_one, mul_one]
    linarith
  have hlog_ge : logEnergy ρ + Real.log s ≤ logEnergy (compressDensity s ρ) := by
    have hpot_ge : ∀ u ∈ Ioc (-Real.pi) Real.pi, logPotential ρ u + Real.log s ≤ logPotential (compressDensity s ρ) (s * u) := by
      intro u hu
      have hrew : logPotential (compressDensity s ρ) (s * u) =
          ∫ v in -Real.pi..Real.pi, logSineKernel (s * (u - v)) * ρ v := by
        have h := integral_mul_compressDensity hs0 hs1 (fun φ => logSineKernel (s * u - φ)) ρ
        simpa [logPotential, mul_sub] using h
      rw [hrew, logPotential]
      obtain ⟨M, _, hM⟩ := hρ.boundedOnCircle.bounded
      have hint_s : IntegrableOn (fun v => logSineKernel (s * (u - v)) * ρ v) (Ioc (-Real.pi) Real.pi) volume := by
        have hker_int : IntervalIntegrable (fun v => logSineKernel (s * (u - v))) volume (-Real.pi) Real.pi := by
          have h1 := (intervalIntegrable_logSineKernel (s * u) (s * -Real.pi) (s * Real.pi)).comp_mul_left (c := s)
          have h2 : s * -Real.pi / s = -Real.pi := mul_div_cancel_left₀ (-Real.pi) hs0.ne'
          have h3 : s * Real.pi / s = Real.pi := mul_div_cancel_left₀ Real.pi hs0.ne'
          rw [h2, h3] at h1
          exact h1.congr_ae (ae_of_all _ fun v => by simp [mul_sub])
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hker_int).bdd_mul (c := M)
          hρ.boundedOnCircle.aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            simpa [Real.norm_eq_abs] using hM v hv)).congr (ae_of_all _ fun _ => mul_comm _ _)
      have hlog_u_int : IntegrableOn (fun v => logSineKernel (u - v) * ρ v) (Ioc (-Real.pi) Real.pi) volume :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
          (intervalIntegrable_logSineKernel u (-Real.pi) Real.pi)).bdd_mul (c := M)
          hρ.boundedOnCircle.aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            simpa [Real.norm_eq_abs] using hM v hv)).congr (ae_of_all _ fun _ => mul_comm _ _)
      have hint_1 : IntegrableOn (fun v => (logSineKernel (u - v) + Real.log s) * ρ v) (Ioc (-Real.pi) Real.pi) volume :=
        (hlog_u_int.add (hρ.boundedOnCircle.integrableOn.const_mul (Real.log s))).congr
          (ae_of_all _ fun v => by simp only [Pi.add_apply]; ring)
      have hadd_eq : (∫ v in -Real.pi..Real.pi, (logSineKernel (u - v) + Real.log s) * ρ v) =
          (∫ v in -Real.pi..Real.pi, logSineKernel (u - v) * ρ v) + Real.log s := by
        have hr : (fun v => (logSineKernel (u - v) + Real.log s) * ρ v) =
            fun v => logSineKernel (u - v) * ρ v + Real.log s * ρ v := funext fun _ => by ring
        rw [hr, intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr hlog_u_int)
          (hρ.boundedOnCircle.intervalIntegrable.const_mul _),
          intervalIntegral.integral_const_mul, hρ.integral_eq_one, mul_one]
      rw [← hadd_eq, intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
      refine integral_mono_ae hint_1 hint_s ?_
      have hne : ∀ᵐ v ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), v ≠ u :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with v hv hvu
      refine mul_le_mul_of_nonneg_right ?_ (hρ.nonneg v hv)
      have hdiff_pos : 0 < |u - v| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hvu.symm)) two_pos
      have hdiff_lt : |u - v| / 2 < Real.pi := by
        have : |u - v| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
        linarith
      have hsin_pos : 0 < Real.sin (|u - v| / 2) := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
      have hconc := sin_mul_ge_mul_sin hs0.le hs1.le hdiff_pos.le hdiff_lt.le
      have habs1 : |2 * Real.sin ((u - v) / 2)| = 2 * Real.sin (|u - v| / 2) := by
        rw [abs_mul, abs_of_pos two_pos]
        rcases le_total 0 (u - v) with h | h
        · rw [abs_of_nonneg h, abs_of_pos (by rwa [abs_of_nonneg h] at hsin_pos)]
        · rw [abs_of_nonpos h, show (u - v) / 2 = -(-(u - v) / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_pos (by rwa [abs_of_nonpos h] at hsin_pos)]
      have habs2 : |2 * Real.sin (s * (u - v) / 2)| = 2 * Real.sin (s * (|u - v| / 2)) := by
        have hsp : 0 < Real.sin (s * (|u - v| / 2)) := lt_of_lt_of_le (mul_pos hs0 hsin_pos) hconc
        rw [abs_mul, abs_of_pos two_pos]
        rcases le_total 0 (u - v) with h | h
        · rw [abs_of_nonneg h, show s * (u - v) / 2 = s * ((u - v) / 2) by ring,
            abs_of_pos (by rwa [abs_of_nonneg h] at hsp)]
        · rw [abs_of_nonpos h, show s * (u - v) / 2 = -(s * (-(u - v) / 2)) by ring,
            Real.sin_neg, abs_neg, abs_of_pos (by rwa [abs_of_nonpos h] at hsp)]
      have hlog := Real.log_le_log (by positivity : 0 < s * (2 * Real.sin (|u - v| / 2)))
        (show s * (2 * Real.sin (|u - v| / 2)) ≤ 2 * Real.sin (s * (|u - v| / 2)) by linarith)
      rw [Real.log_mul hs0.ne' (by positivity)] at hlog
      rw [logSineKernel, logSineKernel, habs1, habs2]; linarith
    have houter : logEnergy (compressDensity s ρ) =
        ∫ u in -Real.pi..Real.pi, logPotential (compressDensity s ρ) (s * u) * ρ u := by
      have h := integral_mul_compressDensity hs0 hs1 (logPotential (compressDensity s ρ)) ρ
      rw [logEnergy, crossLogEnergy, show (fun θ => compressDensity s ρ θ * logPotential (compressDensity s ρ) θ) =
        fun θ => logPotential (compressDensity s ρ) θ * compressDensity s ρ θ from funext fun _ => mul_comm _ _, h]
    have hint_cs : IntegrableOn (fun u => logPotential (compressDensity s ρ) (s * u) * ρ u) (Ioc (-Real.pi) Real.pi) volume := by
      obtain ⟨Ccs, _, hCcs⟩ := abs_logPotential_le hcs.boundedOnCircle
      exact hρ.boundedOnCircle.integrableOn.bdd_mul (c := Ccs)
        (aestronglyMeasurable_logPotential_comp_mul hcs.boundedOnCircle s)
        (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hCcs (s * u))
    have hmul_rho : IntegrableOn (fun u => logPotential ρ u * ρ u) (Ioc (-Real.pi) Real.pi) volume :=
      (integrableOn_mul_logPotential hρ.boundedOnCircle hρ.boundedOnCircle).congr (ae_of_all _ fun _ => mul_comm _ _)
    have hadd_out : (∫ u in -Real.pi..Real.pi, (logPotential ρ u + Real.log s) * ρ u) =
        logEnergy ρ + Real.log s := by
      have hr : (fun u => (logPotential ρ u + Real.log s) * ρ u) =
          fun u => logPotential ρ u * ρ u + Real.log s * ρ u := funext fun _ => by ring
      rw [hr, intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr hmul_rho)
        (hρ.boundedOnCircle.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, hρ.integral_eq_one, mul_one, logEnergy, crossLogEnergy]
      congr 1; exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [houter, ← hadd_out, intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    refine integral_mono_ae
      ((hmul_rho.add (hρ.boundedOnCircle.integrableOn.const_mul (Real.log s))).congr
        (ae_of_all _ fun u => by simp only [Pi.add_apply]; ring))
      hint_cs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul_of_nonneg_right (hpot_ge u hu) (hρ.nonneg u hu)
  have hmul_cos := mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ 2 / lam)
  unfold gwwEnergy
  have halg : (2 / lam) * (Real.pi * (1 - s)) = (2 * Real.pi / lam) * (1 - s) := by ring
  linarith

/-- For every `λ > 0` and `ε > 0`, there exists an admissible circle density `ρ` supported on
    `(-s π, s π]` (`0 < s < 1`), uniformly bounded below by `m > 0` and above by `M ≥ m` on
    `(-s π, s π]`, whose energy is within `ε / 2` of `gwwFreeEnergy lam`. -/
theorem exists_supported_positive_near_maximizer {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ (s m M : ℝ) (ρ : ℝ → ℝ),
      0 < s ∧ s < 1 ∧ 0 < m ∧ m ≤ M ∧
      GWWAdmissibleDensity ρ ∧
      (∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0) ∧
      (∀ θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi), m ≤ ρ θ ∧ ρ θ ≤ M) ∧
      gwwFreeEnergy lam - ε / 2 < gwwEnergy lam ρ := by
  obtain ⟨ρ₀, hρ₀, hE₀, _, _⟩ := gww_variational_free_energy_eq hlam
  obtain ⟨M₀, hM₀0, hM₀⟩ := hρ₀.boundedOnCircle.bounded
  have hcont_s : Tendsto (fun t : ℝ => (2 * Real.pi / lam) * (1 - t) - Real.log t) (𝓝 1) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ => (2 * Real.pi / lam) * (1 - t) - Real.log t) 1 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sub (Real.continuousAt_log one_ne_zero)
    simpa [Real.log_one] using h1.tendsto
  obtain ⟨δs, hδs_pos, hδs⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.eventually (Iio_mem_nhds (show 0 < ε / 4 by linarith)))
  let s : ℝ := 1 - min (1 / 4) (δs / 2)
  have hs0 : 0 < s := by dsimp only [s]; linarith [min_le_left (1 / 4 : ℝ) (δs / 2)]
  have hs1 : s < 1 := by dsimp only [s]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 0 < δs / 2)]
  have hs_gap : (2 * Real.pi / lam) * (1 - s) - Real.log s < ε / 4 := by
    have hdist : dist s 1 < δs := by
      rw [Real.dist_eq, show s - 1 = -min (1 / 4) (δs / 2) by dsimp only [s]; ring,
        abs_neg, abs_of_pos (lt_min (by norm_num) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact mem_Iio.mp (hδs hdist)
  let ρ₁ := compressDensity s ρ₀
  have hρ₁ := compressDensity_admissible hs0 hs1 hρ₀
  have hE₁ : gwwFreeEnergy lam - ε / 4 < gwwEnergy lam ρ₁ := by
    linarith [gwwEnergy_compressDensity_ge hlam hs0 hs1 hρ₀, hE₀]
  let u := uniformArcDensity s
  have hu := uniformArcDensity_admissible hs0 hs1
  let gap : ℝ := |gwwEnergy lam ρ₁ - gwwEnergy lam u| + 1
  have hgap_pos : 0 < gap := by positivity
  let γ : ℝ := min (1 / 2) (ε / (8 * gap))
  have hγ0 : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ρ : ℝ → ℝ := fun θ => (1 - γ) * ρ₁ θ + γ * u θ
  let m : ℝ := γ / (2 * s * Real.pi)
  let M : ℝ := (1 - γ) * ((1 / s) * M₀) + γ / (2 * s * Real.pi)
  have hρ_supp : ∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0 := fun θ hθ => by
    simp [ρ, ρ₁, u, compressDensity, uniformArcDensity, indicator_of_notMem hθ]
  have hρ_bounds : ∀ θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi), m ≤ ρ θ ∧ ρ θ ≤ M := fun θ hθ => by
    dsimp only [ρ, ρ₁, u, compressDensity, uniformArcDensity, m, M]
    rw [indicator_of_mem hθ, indicator_of_mem hθ]
    have hIoc : θ / s ∈ Ioc (-Real.pi) Real.pi :=
      ⟨(lt_div_iff₀ hs0).mpr (by linarith [hθ.1]), (div_le_iff₀ hs0).mpr (by linarith [hθ.2])⟩
    have hnn := hρ₀.nonneg (θ / s) hIoc
    have hle := (le_abs_self (ρ₀ (θ / s))).trans (hM₀ (θ / s) hIoc)
    have h1 : 0 ≤ (1 - γ) * (1 / s * ρ₀ (θ / s)) := mul_nonneg (by linarith) (mul_nonneg (by positivity) hnn)
    have h2 : (1 - γ) * (1 / s * ρ₀ (θ / s)) ≤ (1 - γ) * (1 / s * M₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by linarith)
    have h3 : γ * (1 / (2 * s * Real.pi)) = γ / (2 * s * Real.pi) := by ring
    exact ⟨by linarith, by linarith⟩
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hmM : m ≤ M := by dsimp only [m, M]; linarith [show 0 ≤ (1 - γ) * ((1 / s) * M₀) by positivity]
  have hρ_adm : GWWAdmissibleDensity ρ := by
    refine ⟨⟨(aestronglyMeasurable_const.mul hρ₁.boundedOnCircle.aestronglyMeasurable).add
      (aestronglyMeasurable_const.mul hu.boundedOnCircle.aestronglyMeasurable),
      ⟨M, by linarith, fun θ _ => ?_⟩⟩, fun θ hθ =>
      add_nonneg (mul_nonneg (by linarith) (hρ₁.nonneg θ hθ)) (mul_nonneg hγ0.le (hu.nonneg θ hθ)), ?_⟩
    · by_cases hmem : θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi)
      · have ⟨hlo, hhi⟩ := hρ_bounds θ hmem; rw [abs_of_nonneg (by linarith)]; exact hhi
      · rw [hρ_supp θ hmem, abs_zero]; linarith
    · dsimp only [ρ]
      rw [intervalIntegral.integral_add (hρ₁.boundedOnCircle.intervalIntegrable.const_mul _)
        (hu.boundedOnCircle.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hρ₁.integral_eq_one, hu.integral_eq_one]; ring
  refine ⟨s, m, M, ρ, hs0, hs1, hm_pos, hmM, hρ_adm, hρ_supp, hρ_bounds, ?_⟩
  have hconv := gwwEnergy_convex_combo (lam := lam) hγ0.le hγ1.le hρ₁ hu
  have hγ_le : γ ≤ ε / (8 * gap) := min_le_right _ _
  have hloss : γ * (gwwEnergy lam ρ₁ - gwwEnergy lam u) < ε / 4 := by
    calc γ * (gwwEnergy lam ρ₁ - gwwEnergy lam u)
        ≤ γ * |gwwEnergy lam ρ₁ - gwwEnergy lam u| := mul_le_mul_of_nonneg_left (le_abs_self _) hγ0.le
      _ < γ * gap := mul_lt_mul_of_pos_left (by dsimp only [gap]; linarith) hγ0
      _ ≤ (ε / (8 * gap)) * gap := mul_le_mul_of_nonneg_right hγ_le hgap_pos.le
      _ = ε / 8 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hgap_pos.ne']
      _ < ε / 4 := by linarith
  have heq : (1 - γ) * gwwEnergy lam ρ₁ + γ * gwwEnergy lam u =
      gwwEnergy lam ρ₁ - γ * (gwwEnergy lam ρ₁ - gwwEnergy lam u) := by ring
  linarith

/-! ### Section 3: Exact Equal-Mass Circle Quantile Partition -/

/-- Exact equal-mass (`1 / N`) quantile partition of a supported density with uniform bounds
    `0 < m ≤ ρ ≤ M` on `(-s π, s π]`, yielding two-sided quantile spacing
    `((l - k) / (M N)) ≤ a l - a k ≤ ((l - k) / (m N))`. -/
theorem exists_circle_quantile_partition {s m M : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hm : 0 < m) (hmM : m ≤ M) {ρ : ℝ → ℝ} (hρ : GWWAdmissibleDensity ρ)
    (hsupp : ∀ θ, θ ∉ Ioc (-(s * Real.pi)) (s * Real.pi) → ρ θ = 0)
    (hbounds : ∀ θ ∈ Ioc (-(s * Real.pi)) (s * Real.pi), m ≤ ρ θ ∧ ρ θ ≤ M)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ a : ℕ → ℝ,
      a 0 = -(s * Real.pi) ∧ a N = s * Real.pi ∧
      (∀ k ≤ N, -(s * Real.pi) ≤ a k ∧ a k ≤ s * Real.pi) ∧
      (∀ k l, k ≤ l → l ≤ N → a k ≤ a l) ∧
      (∀ k < N, ∫ t in (a k)..(a (k + 1)), ρ t = 1 / (N : ℝ)) ∧
      (∀ k l, k ≤ l → l ≤ N →
        ((l - k : ℕ) : ℝ) / (M * (N : ℝ)) ≤ a l - a k ∧
        a l - a k ≤ ((l - k : ℕ) : ℝ) / (m * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hspi : -(s * Real.pi) ≤ s * Real.pi := by nlinarith [Real.pi_pos]
  have hρ_int_all : Integrable ρ volume := by
    have hrew : ρ = (Ioc (-Real.pi) Real.pi).indicator ρ := funext fun θ => by
      by_cases h : θ ∈ Ioc (-Real.pi) Real.pi
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hsupp θ fun hs => h ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩]
    rw [hrew, integrable_indicator_iff measurableSet_Ioc]
    exact hρ.boundedOnCircle.integrableOn
  let cdf : ℝ → ℝ := fun x => ∫ t in -(s * Real.pi)..x, ρ t
  have hcdf_cont : Continuous cdf :=
    intervalIntegral.continuous_primitive (fun _ _ => hρ_int_all.intervalIntegrable) (-(s * Real.pi))
  have hcdf_lo : cdf (-(s * Real.pi)) = 0 := intervalIntegral.integral_same
  have hcdf_hi : cdf (s * Real.pi) = 1 := by
    dsimp only [cdf]
    rw [intervalIntegral.integral_of_le hspi]
    have hsub : Ioc (-(s * Real.pi)) (s * Real.pi) ⊆ Ioc (-Real.pi) Real.pi := fun θ hθ =>
      ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
    rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub
      (ae_of_all _ fun θ hθ => hsupp θ hθ.2), ← intervalIntegral.integral_of_le hpi, hρ.integral_eq_one]
  have hcdf_sub : ∀ x y : ℝ, cdf y - cdf x = ∫ t in x..y, ρ t := fun x y => by
    dsimp only [cdf]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hρ_int_all.intervalIntegrable (a := -(s * Real.pi)) (b := x))
      (hρ_int_all.intervalIntegrable (a := x) (b := y))]
  let S : ℕ → Set ℝ := fun k => {x ∈ Icc (-(s * Real.pi)) (s * Real.pi) | (k : ℝ) / (N : ℝ) ≤ cdf x}
  have hS_closed : ∀ k, IsClosed (S k) := fun _ => isClosed_Icc.inter (isClosed_le continuous_const hcdf_cont)
  have hS_ne : ∀ k ≤ N, (S k).Nonempty := fun k hk =>
    ⟨s * Real.pi, ⟨hspi, le_rfl⟩, by rw [hcdf_hi]; exact (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩
  have hS_bdd : ∀ k, BddBelow (S k) := fun _ => ⟨-(s * Real.pi), fun _ hx => hx.1.1⟩
  let a : ℕ → ℝ := fun k => if k = N then s * Real.pi else sInf (S k)
  have ha0 : a 0 = -(s * Real.pi) := by
    simp only [a, show (0 : ℕ) ≠ N by omega, ↓reduceIte]
    exact le_antisymm (csInf_le (hS_bdd 0) ⟨⟨le_rfl, hspi⟩, by simp [hcdf_lo]⟩)
      ((hS_closed 0).csInf_mem (hS_ne 0 (Nat.zero_le N)) (hS_bdd 0)).1.1
  have haN : a N = s * Real.pi := by simp [a]
  have ha_mem : ∀ k ≤ N, -(s * Real.pi) ≤ a k ∧ a k ≤ s * Real.pi := fun k hk => by
    by_cases hkN : k = N
    · subst hkN; rw [haN]; exact ⟨hspi, le_rfl⟩
    · simp only [a, hkN, ↓reduceIte]; exact ((hS_closed k).csInf_mem (hS_ne k hk) (hS_bdd k)).1
  have ha_cdf : ∀ k ≤ N, cdf (a k) = (k : ℝ) / (N : ℝ) := fun k hk => by
    by_cases hkN : k = N
    · subst hkN; rw [haN, hcdf_hi, div_self hNpos.ne']
    · by_cases hk0 : k = 0
      · subst hk0; rw [ha0, hcdf_lo]; simp
      · have hmem := (hS_closed k).csInf_mem (hS_ne k hk) (hS_bdd k)
        simp only [a, hkN, ↓reduceIte]
        refine le_antisymm ?_ hmem.2
        by_contra hgt; push Not at hgt
        have hgt_lo : -(s * Real.pi) < sInf (S k) := lt_of_le_of_ne hmem.1.1 fun heq => by
          have : (k : ℝ) / (N : ℝ) < cdf (-(s * Real.pi)) := heq ▸ hgt
          rw [hcdf_lo] at this
          linarith [div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (0 : ℝ) < (k : ℝ)) hNpos]
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          (hcdf_cont.continuousAt.eventually (Ioi_mem_nhds hgt))
        let x' : ℝ := max (-(s * Real.pi)) (sInf (S k) - δ / 2)
        have hx'_lt : x' < sInf (S k) := max_lt hgt_lo (by linarith)
        have hx'_dist : dist x' (sInf (S k)) < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx'_lt)]; linarith [le_max_right (-(s * Real.pi)) (sInf (S k) - δ / 2)]
        linarith [csInf_le (hS_bdd k) ⟨⟨le_max_left _ _, hx'_lt.le.trans hmem.1.2⟩, (hball hx'_dist).le⟩]
  have ha_mono : ∀ k l, k ≤ l → l ≤ N → a k ≤ a l := fun k l hkl hlN => by
    by_cases hl : l = N
    · subst hl; rw [haN]; exact (ha_mem k (hkl.trans hlN)).2
    · simp only [a, show k ≠ N by omega, hl, ↓reduceIte]
      exact csInf_le_csInf (hS_bdd k) (hS_ne l hlN) fun x hx =>
        ⟨hx.1, (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) hNpos.le).trans hx.2⟩
  refine ⟨a, ha0, haN, ha_mem, ha_mono, fun k hk => ?_, fun k l hkl hlN => ?_⟩
  · rw [← hcdf_sub, ha_cdf (k + 1) hk, ha_cdf k hk.le]; push_cast; ring
  · have hdiff : ((l - k : ℕ) : ℝ) / (N : ℝ) = ∫ t in (a k)..(a l), ρ t := by
      rw [← hcdf_sub, ha_cdf l hlN, ha_cdf k (hkl.trans hlN), ← sub_div, Nat.cast_sub hkl]
    have hsub_Ioc : Ioc (a k) (a l) ⊆ Ioc (-(s * Real.pi)) (s * Real.pi) := fun t ht =>
      ⟨lt_of_le_of_lt (ha_mem k (hkl.trans hlN)).1 ht.1, ht.2.trans (ha_mem l hlN).2⟩
    have hle_M : ∫ t in (a k)..(a l), ρ t ≤ M * (a l - a k) := by
      rw [intervalIntegral.integral_of_le (ha_mono k l hkl hlN)]
      calc ∫ t in Ioc (a k) (a l), ρ t
          ≤ ∫ _ in Ioc (a k) (a l), M := by
            refine integral_mono_ae hρ_int_all.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact (hbounds t (hsub_Ioc ht)).2
        _ = M * (a l - a k) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (ha_mono k l hkl hlN)]; ring
    have hge_m : m * (a l - a k) ≤ ∫ t in (a k)..(a l), ρ t := by
      rw [intervalIntegral.integral_of_le (ha_mono k l hkl hlN)]
      calc m * (a l - a k)
          = ∫ _ in Ioc (a k) (a l), m := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (ha_mono k l hkl hlN)]; ring
        _ ≤ ∫ t in Ioc (a k) (a l), ρ t := by
            refine integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hρ_int_all.integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact (hbounds t (hsub_Ioc ht)).1
    constructor
    · rw [div_le_iff₀ (mul_pos hMpos hNpos)]
      have hmul := mul_le_mul_of_nonneg_right (hdiff ▸ hle_M) hNpos.le
      rw [div_mul_cancel₀ _ hNpos.ne'] at hmul; linarith
    · rw [le_div_iff₀ (mul_pos hm hNpos)]
      have hmul := mul_le_mul_of_nonneg_right (hdiff ▸ hge_m) hNpos.le
      rw [div_mul_cancel₀ _ hNpos.ne'] at hmul; linarith

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
