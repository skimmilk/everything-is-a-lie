/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaAbelKernel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact Fourier Quadratic Form of the Circular Logarithmic Energy

This module proves that for any two bounded measurable real functions `f, g` on
`(-π, π]`, the circular logarithmic interaction energy satisfies

`crossLogEnergy f g = - ∑' k : ℕ, (a_{k+1}(f) a_{k+1}(g) + b_{k+1}(f) b_{k+1}(g)) / (k + 1)`.

As immediate consequences:
- `logEnergy_eq_neg_tsum`: exact negative-definite Fourier quadratic form.
- `logEnergy_nonpos`: `logEnergy f ≤ 0`.
- `logEnergy_eq_zero_iff`: for mean-zero bounded measurable `f`, `logEnergy f = 0`
  iff `f = 0` a.e. on `(-π, π]`.
- `logEnergy_sub_expansion`: exact quadratic expansion around a base density `g`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open MeasureTheory Set Filter Topology Real
open scoped Real

private lemma abelCrossEnergy_eq_neg_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g) :
    (∫ θ in -Real.pi..Real.pi, f θ * ∫ φ in -Real.pi..Real.pi, abelLogKernel r (θ - φ) * g φ) =
      -∑' k : ℕ, (r ^ (k + 1) / (k + 1 : ℝ)) *
        (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bounded
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  have hgeom : Summable (fun k : ℕ => r ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hinner : ∀ θ : ℝ,
      (∫ φ in -Real.pi..Real.pi, abelLogKernel r (θ - φ) * g φ) =
        ∑' k : ℕ, -(r ^ (k + 1) / (k + 1 : ℝ)) *
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * fourierCosMode g (k + 1) +
           Real.sin (((k + 1 : ℕ) : ℝ) * θ) * fourierSinMode g (k + 1)) := by
    intro θ
    rw [intervalIntegral.integral_of_le hpi]
    let F : ℕ → ℝ → ℝ := fun k φ =>
      -(r ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (θ - φ)) * g φ
    have hsum_pt : ∀ φ, abelLogKernel r (θ - φ) * g φ = ∑' k : ℕ, F k φ := fun φ => by
      rw [← (hasSum_abelLogKernel hr0 hr1 (θ - φ)).tsum_eq, ← tsum_mul_right]
    simp_rw [hsum_pt]
    have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (-Real.pi) Real.pi)) := fun k =>
      hg.integrableOn.bdd_mul (c := r ^ (k + 1) / (k + 1 : ℝ))
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun φ => by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    have hF_norm : Summable (fun k : ℕ => ∫ φ in Ioc (-Real.pi) Real.pi, ‖F k φ‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) (hgeom.mul_right (Mg * (2 * Real.pi)))
      calc
        ∫ φ in Ioc (-Real.pi) Real.pi, ‖F k φ‖
            ≤ ∫ _ in Ioc (-Real.pi) Real.pi, r ^ (k + 1) * Mg := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
              rw [Real.norm_eq_abs]; dsimp only [F]
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
              have hdiv : r ^ (k + 1) / ((k : ℝ) + 1) ≤ r ^ (k + 1) :=
                div_le_self (pow_nonneg hr0 _) (by linarith)
              calc
                r ^ (k + 1) / (k + 1 : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * (θ - φ))| * |g φ|
                    ≤ r ^ (k + 1) * 1 * Mg := by gcongr; exact Real.abs_cos_le_one _; exact hMg φ hφ
                _ = r ^ (k + 1) * Mg := by ring
        _ = r ^ (k + 1) * (Mg * (2 * Real.pi)) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
    rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_norm).tsum_eq]
    congr 1; funext k
    rw [← intervalIntegral.integral_of_le hpi]
    have hcos_sub : ∀ φ, F k φ =
        -(r ^ (k + 1) / (k + 1 : ℝ)) *
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * (Real.cos (((k + 1 : ℕ) : ℝ) * φ) * g φ) +
           Real.sin (((k + 1 : ℕ) : ℝ) * θ) * (Real.sin (((k + 1 : ℕ) : ℝ) * φ) * g φ)) := fun φ => by
      dsimp only [F]; rw [mul_sub, Real.cos_sub]; ring
    simp_rw [hcos_sub]
    have hc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
      (hg.cos_mul_integrableOn ((k + 1 : ℕ) : ℝ))
    have hs := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
      (hg.sin_mul_integrableOn ((k + 1 : ℕ) : ℝ))
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le hpi]
  let G : ℕ → ℝ → ℝ := fun k θ =>
    -(r ^ (k + 1) / (k + 1 : ℝ)) *
      (fourierCosMode g (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * f θ) +
       fourierSinMode g (k + 1) * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) * f θ))
  have hG_eq : ∀ θ, f θ * (∑' k : ℕ, -(r ^ (k + 1) / (k + 1 : ℝ)) *
      (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * fourierCosMode g (k + 1) +
       Real.sin (((k + 1 : ℕ) : ℝ) * θ) * fourierSinMode g (k + 1))) = ∑' k : ℕ, G k θ := fun θ => by
    rw [← tsum_mul_left]; congr 1; funext k; dsimp only [G]; ring
  simp_rw [hG_eq]
  have hmode_le : ∀ (φ_trig : ℝ → ℝ), (∀ x, |φ_trig x| ≤ 1) →
      |∫ φ in -Real.pi..Real.pi, φ_trig φ * g φ| ≤ Mg * (2 * Real.pi) := by
    intro φ_trig htr
    rw [intervalIntegral.integral_of_le hpi]
    calc
      |∫ φ in Ioc (-Real.pi) Real.pi, φ_trig φ * g φ|
          ≤ ∫ φ in Ioc (-Real.pi) Real.pi, |φ_trig φ * g φ| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun φ => φ_trig φ * g φ) (μ := volume.restrict (Ioc (-Real.pi) Real.pi))
      _ ≤ ∫ _ in Ioc (-Real.pi) Real.pi, Mg := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
            rw [abs_mul]
            exact (mul_le_mul (htr φ) (hMg φ hφ) (abs_nonneg _) zero_le_one).trans (by linarith)
      _ = Mg * (2 * Real.pi) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Ioc (-Real.pi) Real.pi)) := fun k =>
    (((hf.cos_mul_integrableOn ((k + 1 : ℕ) : ℝ)).const_mul _).add
      ((hf.sin_mul_integrableOn ((k + 1 : ℕ) : ℝ)).const_mul _)).const_mul _
  have hG_norm : Summable (fun k : ℕ => ∫ θ in Ioc (-Real.pi) Real.pi, ‖G k θ‖) := by
    let C : ℝ := 2 * (Mg * (2 * Real.pi)) * Mf * (2 * Real.pi)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (hgeom.mul_right C)
    have hbc : |fourierCosMode g (k + 1)| ≤ Mg * (2 * Real.pi) :=
      hmode_le _ fun φ => Real.abs_cos_le_one _
    have hbs : |fourierSinMode g (k + 1)| ≤ Mg * (2 * Real.pi) :=
      hmode_le _ fun φ => Real.abs_sin_le_one _
    calc
      ∫ θ in Ioc (-Real.pi) Real.pi, ‖G k θ‖
          ≤ ∫ _ in Ioc (-Real.pi) Real.pi, r ^ (k + 1) * (2 * (Mg * (2 * Real.pi)) * Mf) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
            rw [Real.norm_eq_abs]; dsimp only [G]
            rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
            have hdiv : r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ (k + 1) :=
              div_le_self (pow_nonneg hr0 _) (by linarith)
            have hc1 : |fourierCosMode g (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * f θ)| ≤
                Mg * (2 * Real.pi) * Mf := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul hbc
                ((mul_le_mul (Real.abs_cos_le_one _) (hMf θ hθ) (abs_nonneg _) zero_le_one).trans
                  (by linarith))
                (by positivity) (by positivity)
            have hs1 : |fourierSinMode g (k + 1) * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) * f θ)| ≤
                Mg * (2 * Real.pi) * Mf := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul hbs
                ((mul_le_mul (Real.abs_sin_le_one _) (hMf θ hθ) (abs_nonneg _) zero_le_one).trans
                  (by linarith))
                (by positivity) (by positivity)
            exact mul_le_mul hdiv ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
              (pow_nonneg hr0 _)
      _ = r ^ (k + 1) * C := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; dsimp only [C]; ring
  rw [← (hasSum_integral_of_summable_integral_norm hG_int hG_norm).tsum_eq, ← tsum_neg]
  congr 1; funext k
  rw [← intervalIntegral.integral_of_le hpi]
  have hc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
    (hf.cos_mul_integrableOn ((k + 1 : ℕ) : ℝ))
  have hs := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
    (hf.sin_mul_integrableOn ((k + 1 : ℕ) : ℝ))
  dsimp only [G]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change -(r ^ (k + 1) / (k + 1 : ℝ)) *
      (fourierCosMode g (k + 1) * fourierCosMode f (k + 1) +
       fourierSinMode g (k + 1) * fourierSinMode f (k + 1)) = _
  ring

private lemma continuous_abelPotential {r : ℝ} (hrhalf : (1 / 2 : ℝ) ≤ r) (hr1 : r < 1)
    {g : ℝ → ℝ} (hg : BoundedOnCircle g) :
    Continuous (fun θ => ∫ φ in Ioc (-Real.pi) Real.pi, abelLogKernel r (θ - φ) * g φ) := by
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  have hr0 : 0 ≤ r := by linarith
  have h1m : 0 < 1 - r := by linarith
  refine continuous_iff_continuousAt.mpr fun θ₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => (Real.log 5 + |Real.log (1 - r)|) * Mg) ?_ ?_ ?_ ?_
  · filter_upwards with θ
    exact ((continuous_abelLogKernel hr0 hr1).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards with θ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    rw [Real.norm_eq_abs, abs_mul]
    have hlo : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (θ - φ) + r ^ 2 := by
      rw [one_sub_two_mul_cos_add_sq]
      linarith [show 0 ≤ 4 * r * (Real.sin ((θ - φ) / 2)) ^ 2 by positivity]
    have hhi : 1 - 2 * r * Real.cos (θ - φ) + r ^ 2 ≤ 5 := by
      rw [one_sub_two_mul_cos_add_sq]
      nlinarith [Real.sin_sq_le_one ((θ - φ) / 2)]
    have hk_le : |abelLogKernel r (θ - φ)| ≤ Real.log 5 + |Real.log (1 - r)| := by
      have hlog_lo := Real.log_le_log (sq_pos_of_pos h1m) hlo
      rw [Real.log_pow] at hlog_lo
      push_cast at hlog_lo
      have hlog_hi := Real.log_le_log (one_sub_two_mul_cos_add_sq_pos hr0 hr1 (θ - φ)) hhi
      have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have habs := neg_abs_le (Real.log (1 - r))
      have habs0 : 0 ≤ |Real.log (1 - r)| := abs_nonneg _
      rw [abelLogKernel, abs_le]
      constructor <;> linarith
    exact mul_le_mul hk_le (hMg φ hφ) (abs_nonneg _)
      (add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _))
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards with φ
    exact (((continuous_abelLogKernel hr0 hr1).comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt

/-- Exact Fourier bilinear expansion of the circular logarithmic interaction energy. -/
theorem crossLogEnergy_eq_neg_tsum {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g) :
    crossLogEnergy f g =
      -∑' k : ℕ, (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
        fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) / (k + 1 : ℝ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bounded
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_half : ∀ n, (1 / 2 : ℝ) ≤ rn n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [rn]; linarith
  have hrn_lt : ∀ n, rn n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rn]; linarith
  let B : ℝ := Mg * ((∫ t in -Real.pi..Real.pi, |logSineKernel t|) + Real.log 5 * (2 * Real.pi))
  have hinner_tendsto : ∀ θ : ℝ,
      Tendsto (fun n => ∫ φ in Ioc (-Real.pi) Real.pi, abelLogKernel (rn n) (θ - φ) * g φ)
        atTop (𝓝 (logPotential g θ)) := by
    intro θ
    rw [logPotential, intervalIntegral.integral_of_le hpi]
    refine tendsto_integral_of_dominated_convergence
      (fun φ => Mg * (|logSineKernel (θ - φ)| + Real.log 5)) ?_ ?_ ?_ ?_
    · intro n
      exact ((continuous_abelLogKernel (by linarith [hrn_half n]) (hrn_lt n)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · change IntegrableOn (fun φ => Mg * (|logSineKernel (θ - φ)| + Real.log 5))
        (Ioc (-Real.pi) Real.pi) volume
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
      exact ((intervalIntegrable_logSineKernel θ (-Real.pi) Real.pi).abs.add
        intervalIntegrable_const).const_mul Mg
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_sin_sub_div_two_ne_zero θ)] with φ hφ hsin
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul (hMg φ hφ) (abs_abelLogKernel_le (hrn_half n) (hrn_lt n) hsin)
        (abs_nonneg _) hMg0
    · filter_upwards [ae_restrict_of_ae (ae_sin_sub_div_two_ne_zero θ)] with φ hsin
      exact (tendsto_abelLogKernel hsin).mul tendsto_const_nhds
  have hinner_bound : ∀ n θ,
      |∫ φ in Ioc (-Real.pi) Real.pi, abelLogKernel (rn n) (θ - φ) * g φ| ≤ B := by
    intro n θ
    have hdom : IntegrableOn (fun φ => Mg * (|logSineKernel (θ - φ)| + Real.log 5))
        (Ioc (-Real.pi) Real.pi) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
      exact ((intervalIntegrable_logSineKernel θ (-Real.pi) Real.pi).abs.add
        intervalIntegrable_const).const_mul Mg
    calc
      |∫ φ in Ioc (-Real.pi) Real.pi, abelLogKernel (rn n) (θ - φ) * g φ|
          ≤ ∫ φ in Ioc (-Real.pi) Real.pi, |abelLogKernel (rn n) (θ - φ) * g φ| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun φ => abelLogKernel (rn n) (θ - φ) * g φ)
              (μ := volume.restrict (Ioc (-Real.pi) Real.pi))
      _ ≤ ∫ φ in Ioc (-Real.pi) Real.pi, Mg * (|logSineKernel (θ - φ)| + Real.log 5) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (ae_sin_sub_div_two_ne_zero θ)] with φ hφ hsin
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hMg φ hφ) (abs_abelLogKernel_le (hrn_half n) (hrn_lt n) hsin)
              (abs_nonneg _) hMg0
      _ = B := by
            rw [← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add
                (intervalIntegrable_logSineKernel θ (-Real.pi) Real.pi).abs intervalIntegrable_const,
              integral_abs_logSineKernel_sub, intervalIntegral.integral_const, smul_eq_mul]
            dsimp only [B]; ring
  have hlhs : Tendsto (fun n =>
      ∫ θ in -Real.pi..Real.pi, f θ * ∫ φ in -Real.pi..Real.pi, abelLogKernel (rn n) (θ - φ) * g φ)
      atTop (𝓝 (crossLogEnergy f g)) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    rw [crossLogEnergy, intervalIntegral.integral_of_le hpi]
    refine tendsto_integral_of_dominated_convergence (fun _ => Mf * B) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact hf.aestronglyMeasurable.mul
        (continuous_abelPotential (hrn_half n) (hrn_lt n) hg).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMf θ hθ) (hinner_bound n θ) (abs_nonneg _) hMf0
    · exact ae_of_all _ fun θ => tendsto_const_nhds.mul (hinner_tendsto θ)
  have hsum_bound : Summable (fun k : ℕ =>
      |(fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
        fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) / (k + 1 : ℝ)|) := by
    have hsf := (summable_fourierMode_sq hf).comp_injective Nat.succ_injective
    have hsg := (summable_fourierMode_sq hg).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((hsf.add hsg).mul_left (1 / 2 : ℝ))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
    have h1 : |fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
        fourierSinMode f (k + 1) * fourierSinMode g (k + 1)| ≤
        (1 / 2 : ℝ) * ((fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) +
          (fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2)) := by
      have ha := abs_add_le (fourierCosMode f (k + 1) * fourierCosMode g (k + 1))
        (fourierSinMode f (k + 1) * fourierSinMode g (k + 1))
      rw [abs_mul, abs_mul] at ha
      have hsq1 : 0 ≤ (|fourierCosMode f (k + 1)| - |fourierCosMode g (k + 1)|) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (|fourierSinMode f (k + 1)| - |fourierSinMode g (k + 1)|) ^ 2 := sq_nonneg _
      simp only [sub_sq, sq_abs] at hsq1 hsq2
      linarith
    exact (div_le_self (abs_nonneg _) (by linarith)).trans h1
  have hrhs : Tendsto (fun n =>
      -∑' k : ℕ, (rn n ^ (k + 1) / (k + 1 : ℝ)) *
        (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode f (k + 1) * fourierSinMode g (k + 1)))
      atTop (𝓝 (-∑' k : ℕ, (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
        fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) / (k + 1 : ℝ))) := by
    refine Tendsto.neg (tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_)
    · intro k
      have hpow : Tendsto (fun n => rn n ^ (k + 1)) atTop (𝓝 ((1 : ℝ) ^ (k + 1))) :=
        tendsto_one_sub_inv_add_two.pow (k + 1)
      have h1 := (hpow.div_const (k + 1 : ℝ)).mul_const
        (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode f (k + 1) * fourierSinMode g (k + 1))
      simpa only [one_pow, one_div, inv_mul_eq_div] using h1
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, abs_div, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
      have hpow : |rn n ^ (k + 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (by linarith [hrn_half n]) _)]
        exact pow_le_one₀ (by linarith [hrn_half n]) (hrn_lt n).le
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) hpow) (by positivity)
  have heq : ∀ n, (∫ θ in -Real.pi..Real.pi,
      f θ * ∫ φ in -Real.pi..Real.pi, abelLogKernel (rn n) (θ - φ) * g φ) =
      -∑' k : ℕ, (rn n ^ (k + 1) / (k + 1 : ℝ)) *
        (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) := fun n =>
    abelCrossEnergy_eq_neg_tsum (by linarith [hrn_half n]) (hrn_lt n) hf hg
  simp_rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

lemma crossLogEnergy_symm {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g) :
    crossLogEnergy f g = crossLogEnergy g f := by
  rw [crossLogEnergy_eq_neg_tsum hf hg, crossLogEnergy_eq_neg_tsum hg hf]
  congr 1; congr 1; funext k; ring

/-- Exact negative-definite Fourier quadratic form of `logEnergy`. -/
theorem logEnergy_eq_neg_tsum {f : ℝ → ℝ} (hf : BoundedOnCircle f) :
    logEnergy f =
      -∑' k : ℕ, (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ) := by
  rw [logEnergy, crossLogEnergy_eq_neg_tsum hf hf]
  congr 1; congr 1; funext k; ring

lemma summable_logEnergy_terms {f : ℝ → ℝ} (hf : BoundedOnCircle f) :
    Summable (fun k : ℕ =>
      (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ)) := by
  have hs := (summable_fourierMode_sq hf).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs
  exact div_le_self (by positivity) (by linarith)

lemma logEnergy_nonpos {f : ℝ → ℝ} (hf : BoundedOnCircle f) : logEnergy f ≤ 0 := by
  rw [logEnergy_eq_neg_tsum hf]
  have h0 : 0 ≤ ∑' k : ℕ,
      (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ) :=
    tsum_nonneg fun k => by positivity
  linarith

/-- Strict negative definiteness: for a bounded measurable function with zero mean on
    `(-π, π]`, `logEnergy f = 0` iff `f = 0` a.e. on `(-π, π]`. -/
theorem logEnergy_eq_zero_iff {f : ℝ → ℝ} (hf : BoundedOnCircle f)
    (h0 : ∫ θ in -Real.pi..Real.pi, f θ = 0) :
    logEnergy f = 0 ↔ ∀ᵐ θ ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), f θ = 0 := by
  constructor
  · intro hE
    rw [logEnergy_eq_neg_tsum hf, neg_eq_zero] at hE
    have hterm : ∀ k : ℕ,
        (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ) = 0 := fun k =>
      le_antisymm
        (by linarith [(summable_logEnergy_terms hf).le_tsum k (fun j _ => by positivity)])
        (by positivity)
    refine ae_eq_zero_of_fourierModes_eq_zero hf h0 fun k => ?_
    have hk := hterm k
    rw [div_eq_zero_iff] at hk
    have hsum0 : fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2 = 0 :=
      hk.resolve_right (by positivity)
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (fourierSinMode f (k + 1))]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (fourierCosMode f (k + 1))])⟩
  · intro hae
    rw [logEnergy_eq_neg_tsum hf, neg_eq_zero]
    have hmode0 : ∀ k : ℕ, fourierCosMode f (k + 1) = 0 ∧ fourierSinMode f (k + 1) = 0 := by
      intro k
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      exact ⟨by
        rw [fourierCosMode, intervalIntegral.integral_of_le hpi]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with θ hθ; simp [hθ],
      by
        rw [fourierSinMode, intervalIntegral.integral_of_le hpi]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with θ hθ; simp [hθ]⟩
    simp [hmode0]

/-- Quadratic expansion of `logEnergy` around a base density `g`. -/
theorem logEnergy_sub_expansion {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g) :
    logEnergy f - logEnergy g =
      2 * crossLogEnergy (fun θ => f θ - g θ) g + logEnergy (fun θ => f θ - g θ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hfg : BoundedOnCircle (fun θ => f θ - g θ) := hf.sub hg
  have hcos : ∀ k : ℕ, fourierCosMode (fun θ => f θ - g θ) k =
      fourierCosMode f k - fourierCosMode g k := fun k => by
    simp only [fourierCosMode, mul_sub]
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.cos_mul_integrableOn (k : ℝ)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.cos_mul_integrableOn (k : ℝ)))
  have hsin : ∀ k : ℕ, fourierSinMode (fun θ => f θ - g θ) k =
      fourierSinMode f k - fourierSinMode g k := fun k => by
    simp only [fourierSinMode, mul_sub]
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.sin_mul_integrableOn (k : ℝ)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.sin_mul_integrableOn (k : ℝ)))
  rw [logEnergy_eq_neg_tsum hf, logEnergy_eq_neg_tsum hg,
    crossLogEnergy_eq_neg_tsum hfg hg, logEnergy_eq_neg_tsum hfg]
  have h1 := summable_logEnergy_terms hf
  have h2 := summable_logEnergy_terms hg
  have h3 := summable_logEnergy_terms hfg
  have hcross : Summable (fun k : ℕ =>
      (fourierCosMode (fun θ => f θ - g θ) (k + 1) * fourierCosMode g (k + 1) +
       fourierSinMode (fun θ => f θ - g θ) (k + 1) * fourierSinMode g (k + 1)) / (k + 1 : ℝ)) := by
    have hrew : (fun k : ℕ =>
        (fourierCosMode (fun θ => f θ - g θ) (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode (fun θ => f θ - g θ) (k + 1) * fourierSinMode g (k + 1)) / (k + 1 : ℝ)) =
        fun k => (1 / 2 : ℝ) *
          ((fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) / (k + 1 : ℝ) -
           (fourierCosMode g (k + 1) ^ 2 + fourierSinMode g (k + 1) ^ 2) / (k + 1 : ℝ) -
           (fourierCosMode (fun θ => f θ - g θ) (k + 1) ^ 2 +
            fourierSinMode (fun θ => f θ - g θ) (k + 1) ^ 2) / (k + 1 : ℝ)) := by
      funext k; rw [hcos, hsin]; ring
    rw [hrew]
    exact ((h1.sub h2).sub h3).mul_left _
  rw [mul_neg, ← tsum_mul_left, ← neg_add, ← (hcross.mul_left 2).tsum_add h3,
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, ← h1.tsum_sub h2]
  congr 1; congr 1; funext k
  rw [hcos, hsin]; ring

end EverythingIsALie.YangMills2D.GrossWittenWadia
