/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanGaussian4D
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Complex Fourier Uniqueness and SNAG Matrix Spectral Density

Supporting measure-theoretic layer for the SNAG derivation of the 4D Källén–Lehmann 2-point
spectral representation:
1. `complex_measure_eq_of_minkFourier_eq`: Fourier uniqueness for complex-weighted Borel measures
   on `ℝ^{1,3}`.
2. `exists_polar_density`, `snagRefMeasure`, `snagTemperedMeasure`, `snagDensity`: finite and
   tempered SNAG spectral measures supported on `ClosedForwardCone`, plus the pointwise Hermitian,
   positive-semidefinite, unit-bounded Radon–Nikodym matrix density `M(p)`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner
open Matrix MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-! ### Section 1: Complex-Density Minkowski Fourier Uniqueness -/

private lemma real_measure_eq_of_minkFourier_eq {μ₁ μ₂ : Measure Momentum}
    {r₁ r₂ : Momentum → ℝ} (hr₁ : Integrable r₁ μ₁) (hr₂ : Integrable r₂ μ₂)
    (hfour : ∀ a : Momentum,
      (∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * (r₁ p : ℂ) ∂μ₁) =
        ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * (r₂ p : ℂ) ∂μ₂)
    {g : Momentum → ℂ} (hg : Measurable g)
    (hg₁ : Integrable (fun p => g p * (r₁ p : ℂ)) μ₁) (hg₂ : Integrable (fun p => g p * (r₂ p : ℂ)) μ₂) :
    (∫ p : Momentum, g p * (r₁ p : ℂ) ∂μ₁) = ∫ p : Momentum, g p * (r₂ p : ℂ) ∂μ₂ := by
  let s₁ := hr₁.aestronglyMeasurable.mk r₁; let s₂ := hr₂.aestronglyMeasurable.mk r₂
  have hs₁_m : Measurable s₁ := hr₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hs₂_m : Measurable s₂ := hr₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hs₁_ae : r₁ =ᵐ[μ₁] s₁ := hr₁.aestronglyMeasurable.ae_eq_mk
  have hs₂_ae : r₂ =ᵐ[μ₂] s₂ := hr₂.aestronglyMeasurable.ae_eq_mk
  have hs₁_int : Integrable s₁ μ₁ := hr₁.congr hs₁_ae; have hs₂_int : Integrable s₂ μ₂ := hr₂.congr hs₂_ae
  let p₁ : Momentum → ℝ := fun p => max 0 (s₁ p); let n₁ : Momentum → ℝ := fun p => max 0 (-s₁ p)
  let p₂ : Momentum → ℝ := fun p => max 0 (s₂ p); let n₂ : Momentum → ℝ := fun p => max 0 (-s₂ p)
  have hpart {s : Momentum → ℝ} (p : Momentum) : s p = max 0 (s p) - max 0 (-s p) := by
    rcases le_total 0 (s p) with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have habs_p {s : Momentum → ℝ} (p : Momentum) : |max 0 (s p)| ≤ |s p| := by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (le_abs_self _)
  have habs_n {s : Momentum → ℝ} (p : Momentum) : |max 0 (-s p)| ≤ |s p| := by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (neg_le_abs _)
  have hfin {μ : Measure Momentum} {h : Momentum → ℝ} (hm : Measurable h) (hnn : ∀ p, 0 ≤ h p) (hi : Integrable h μ) :
      IsFiniteMeasure (μ.withDensity fun p => ENNReal.ofReal (h p)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn)]
    exact ENNReal.ofReal_lt_top⟩
  have hp₁_m : Measurable p₁ := measurable_const.max hs₁_m
  have hn₁_m : Measurable n₁ := measurable_const.max hs₁_m.neg
  have hp₂_m : Measurable p₂ := measurable_const.max hs₂_m
  have hn₂_m : Measurable n₂ := measurable_const.max hs₂_m.neg
  have hp₁_int : Integrable p₁ μ₁ := hs₁_int.norm.mono' hp₁_m.aestronglyMeasurable (ae_of_all _ fun p => habs_p p)
  have hn₁_int : Integrable n₁ μ₁ := hs₁_int.norm.mono' hn₁_m.aestronglyMeasurable (ae_of_all _ fun p => habs_n p)
  have hp₂_int : Integrable p₂ μ₂ := hs₂_int.norm.mono' hp₂_m.aestronglyMeasurable (ae_of_all _ fun p => habs_p p)
  have hn₂_int : Integrable n₂ μ₂ := hs₂_int.norm.mono' hn₂_m.aestronglyMeasurable (ae_of_all _ fun p => habs_n p)
  let ν₁p := μ₁.withDensity fun p => ENNReal.ofReal (p₁ p); let ν₁n := μ₁.withDensity fun p => ENNReal.ofReal (n₁ p)
  let ν₂p := μ₂.withDensity fun p => ENNReal.ofReal (p₂ p); let ν₂n := μ₂.withDensity fun p => ENNReal.ofReal (n₂ p)
  have : IsFiniteMeasure ν₁p := hfin hp₁_m (fun _ => le_max_left _ _) hp₁_int
  have : IsFiniteMeasure ν₁n := hfin hn₁_m (fun _ => le_max_left _ _) hn₁_int
  have : IsFiniteMeasure ν₂p := hfin hp₂_m (fun _ => le_max_left _ _) hp₂_int
  have : IsFiniteMeasure ν₂n := hfin hn₂_m (fun _ => le_max_left _ _) hn₂_int
  have hwd_int {μ : Measure Momentum} {h : Momentum → ℝ} (hm : Measurable h) (hnn : ∀ p, 0 ≤ h p) (φ : Momentum → ℂ) :
      ∫ p, φ p ∂(μ.withDensity fun p => ENNReal.ofReal (h p)) = ∫ p, φ p * (h p : ℂ) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [ENNReal.toReal_ofReal (hnn p), Complex.real_smul, mul_comm])
  have hint_cexp {μ : Measure Momentum} {h : Momentum → ℝ} (hi : Integrable h μ) (a : Momentum) :
      Integrable (fun p => Complex.exp (I * (minkDot a p : ℂ)) * (h p : ℂ)) μ :=
    hi.norm.mono' ((continuous_cexp_minkDot a).aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable))
      (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hmeas_eq : ν₁p + ν₂n = ν₂p + ν₁n := by
    refine measure_eq_of_minkFourier_eq fun a => ?_
    rw [integral_add_measure (integrable_cexp_minkDot a _) (integrable_cexp_minkDot a _),
      integral_add_measure (integrable_cexp_minkDot a _) (integrable_cexp_minkDot a _),
      hwd_int hp₁_m (fun _ => le_max_left _ _), hwd_int hn₂_m (fun _ => le_max_left _ _),
      hwd_int hp₂_m (fun _ => le_max_left _ _), hwd_int hn₁_m (fun _ => le_max_left _ _)]
    have h1 : (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (r₁ p : ℂ) ∂μ₁) =
        (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (p₁ p : ℂ) ∂μ₁) - ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (n₁ p : ℂ) ∂μ₁ := by
      rw [← integral_sub (hint_cexp hp₁_int a) (hint_cexp hn₁_int a)]
      refine integral_congr_ae ?_; filter_upwards [hs₁_ae] with p hp; rw [hp, hpart (s := s₁) p, Complex.ofReal_sub, mul_sub]
    have h2 : (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (r₂ p : ℂ) ∂μ₂) =
        (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (p₂ p : ℂ) ∂μ₂) - ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * (n₂ p : ℂ) ∂μ₂ := by
      rw [← integral_sub (hint_cexp hp₂_int a) (hint_cexp hn₂_int a)]
      refine integral_congr_ae ?_; filter_upwards [hs₂_ae] with p hp; rw [hp, hpart (s := s₂) p, Complex.ofReal_sub, mul_sub]
    have ha := hfour a; rw [h1, h2] at ha; linear_combination ha
  have hg_s₁ : Integrable (fun p => g p * (s₁ p : ℂ)) μ₁ := hg₁.congr (hs₁_ae.mono fun _ h => by dsimp only; rw [h])
  have hg_s₂ : Integrable (fun p => g p * (s₂ p : ℂ)) μ₂ := hg₂.congr (hs₂_ae.mono fun _ h => by dsimp only; rw [h])
  have hg_wd {μ : Measure Momentum} {s h : Momentum → ℝ} (hm : Measurable h) (hnn : ∀ p, 0 ≤ h p)
      (hle : ∀ p, |h p| ≤ |s p|) (hgs : Integrable (fun p => g p * (s p : ℂ)) μ) :
      Integrable g (μ.withDensity fun p => ENNReal.ofReal (h p)) ∧ Integrable (fun p => g p * (h p : ℂ)) μ := by
    have hgi : Integrable (fun p => g p * (h p : ℂ)) μ :=
      hgs.norm.mono' (hg.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable)
        (ae_of_all _ fun p => by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hle p) (norm_nonneg _))
    refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr ?_, hgi⟩
    exact hgi.congr (ae_of_all _ fun p => by simp only [ENNReal.toReal_ofReal (hnn p), Complex.real_smul, mul_comm])
  have ⟨hgp₁, hgp₁'⟩ := hg_wd hp₁_m (fun _ => le_max_left _ _) (fun p => habs_p (s := s₁) p) hg_s₁
  have ⟨hgn₁, hgn₁'⟩ := hg_wd hn₁_m (fun _ => le_max_left _ _) (fun p => habs_n (s := s₁) p) hg_s₁
  have ⟨hgp₂, hgp₂'⟩ := hg_wd hp₂_m (fun _ => le_max_left _ _) (fun p => habs_p (s := s₂) p) hg_s₂
  have ⟨hgn₂, hgn₂'⟩ := hg_wd hn₂_m (fun _ => le_max_left _ _) (fun p => habs_n (s := s₂) p) hg_s₂
  have heq := congr_arg (fun ν : Measure Momentum => ∫ p, g p ∂ν) hmeas_eq
  rw [integral_add_measure hgp₁ hgn₂, integral_add_measure hgp₂ hgn₁,
    hwd_int hp₁_m (fun _ => le_max_left _ _), hwd_int hn₂_m (fun _ => le_max_left _ _),
    hwd_int hp₂_m (fun _ => le_max_left _ _), hwd_int hn₁_m (fun _ => le_max_left _ _)] at heq
  have hl : (∫ p, g p * (r₁ p : ℂ) ∂μ₁) = (∫ p, g p * (p₁ p : ℂ) ∂μ₁) - ∫ p, g p * (n₁ p : ℂ) ∂μ₁ := by
    rw [← integral_sub hgp₁' hgn₁']; refine integral_congr_ae ?_; filter_upwards [hs₁_ae] with p hp; rw [hp, hpart (s := s₁) p, Complex.ofReal_sub, mul_sub]
  have hr : (∫ p, g p * (r₂ p : ℂ) ∂μ₂) = (∫ p, g p * (p₂ p : ℂ) ∂μ₂) - ∫ p, g p * (n₂ p : ℂ) ∂μ₂ := by
    rw [← integral_sub hgp₂' hgn₂']; refine integral_congr_ae ?_; filter_upwards [hs₂_ae] with p hp; rw [hp, hpart (s := s₂) p, Complex.ofReal_sub, mul_sub]
  rw [hl, hr]; linear_combination heq

/-- Complex-density Fourier uniqueness on `ℝ^{1,3}`: two complex-weighted measures with identical
Minkowski Fourier transforms integrate every jointly integrable measurable test function identically. -/
theorem complex_measure_eq_of_minkFourier_eq {μ₁ μ₂ : Measure Momentum}
    {f₁ f₂ : Momentum → ℂ} (hf₁ : Integrable f₁ μ₁) (hf₂ : Integrable f₂ μ₂)
    (hfour : ∀ a : Momentum,
      (∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * f₁ p ∂μ₁) =
        ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * f₂ p ∂μ₂)
    {g : Momentum → ℂ} (hg : Measurable g)
    (hg₁ : Integrable (fun p => g p * f₁ p) μ₁) (hg₂ : Integrable (fun p => g p * f₂ p) μ₂) :
    (∫ p : Momentum, g p * f₁ p ∂μ₁) = ∫ p : Momentum, g p * f₂ p ∂μ₂ := by
  have hint_e {μ : Measure Momentum} {f : Momentum → ℂ} (hf : Integrable f μ) (a : Momentum) :
      Integrable (fun p => Complex.exp (I * (minkDot a p : ℂ)) * f p) μ :=
    hf.norm.mono' ((continuous_cexp_minkDot a).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hstar_int {μ : Measure Momentum} {f : Momentum → ℂ} (hf : Integrable f μ) : Integrable (fun p => star (f p)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hconj (a : Momentum) :
      (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (f₁ p) ∂μ₁) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (f₂ p) ∂μ₂ := by
    have h := congr_arg star (hfour (-a))
    have hst {μ : Measure Momentum} (f : Momentum → ℂ) :
        star (∫ p, Complex.exp (I * (minkDot (-a) p : ℂ)) * f p ∂μ) =
          ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (f p) ∂μ := by
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
      have hneg : minkDot (-a) p = -minkDot a p := by unfold minkDot; simp; ring
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, hneg]; simp
    rwa [hst f₁, hst f₂] at h
  have hre_f (a : Momentum) :
      (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f₁ p).re : ℂ) ∂μ₁) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f₂ p).re : ℂ) ∂μ₂ := by
    have hsp {μ : Measure Momentum} {f : Momentum → ℂ} (hf : Integrable f μ) :
        (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f p).re : ℂ) ∂μ) =
          (1 / 2 : ℂ) * ((∫ p, Complex.exp (I * (minkDot a p : ℂ)) * f p ∂μ) +
            ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (f p) ∂μ) := by
      rw [← integral_add (hint_e hf a) (hint_e (hstar_int hf) a), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [Complex.star_def, ← mul_add, Complex.add_conj]; push_cast; ring)
    rw [hsp hf₁, hsp hf₂, hfour a, hconj a]
  have him_f (a : Momentum) :
      (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f₁ p).im : ℂ) ∂μ₁) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f₂ p).im : ℂ) ∂μ₂ := by
    have hsp {μ : Measure Momentum} {f : Momentum → ℂ} (hf : Integrable f μ) :
        (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((f p).im : ℂ) ∂μ) =
          (-I / 2 : ℂ) * ((∫ p, Complex.exp (I * (minkDot a p : ℂ)) * f p ∂μ) -
            ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (f p) ∂μ) := by
      rw [← integral_sub (hint_e hf a) (hint_e (hstar_int hf) a), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by
        dsimp only; rw [Complex.star_def, ← mul_sub, Complex.sub_conj]; push_cast
        linear_combination (Complex.exp (I * (minkDot a p : ℂ)) * ((f p).im : ℂ)) * Complex.I_sq)
    rw [hsp hf₁, hsp hf₂, hfour a, hconj a]
  have hpart_int {μ : Measure Momentum} {f : Momentum → ℂ} (hf : Integrable f μ) (hgf : Integrable (fun p => g p * f p) μ) :
      Integrable (fun p => g p * ((f p).re : ℂ)) μ ∧ Integrable (fun p => g p * ((f p).im : ℂ)) μ :=
    ⟨hgf.norm.mono' (hg.aestronglyMeasurable.mul ((Complex.continuous_ofReal.comp Complex.continuous_re).comp_aestronglyMeasurable hf.aestronglyMeasurable))
      (ae_of_all _ fun p => by rw [norm_mul, norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)),
     hgf.norm.mono' (hg.aestronglyMeasurable.mul ((Complex.continuous_ofReal.comp Complex.continuous_im).comp_aestronglyMeasurable hf.aestronglyMeasurable))
      (ae_of_all _ fun p => by rw [norm_mul, norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _))⟩
  have ⟨hre₁, him₁⟩ := hpart_int hf₁ hg₁; have ⟨hre₂, him₂⟩ := hpart_int hf₂ hg₂
  have h1 := real_measure_eq_of_minkFourier_eq (show Integrable (fun p => (f₁ p).re) μ₁ from Complex.reCLM.integrable_comp hf₁)
    (show Integrable (fun p => (f₂ p).re) μ₂ from Complex.reCLM.integrable_comp hf₂) hre_f hg hre₁ hre₂
  have h2 := real_measure_eq_of_minkFourier_eq (show Integrable (fun p => (f₁ p).im) μ₁ from Complex.imCLM.integrable_comp hf₁)
    (show Integrable (fun p => (f₂ p).im) μ₂ from Complex.imCLM.integrable_comp hf₂) him_f hg him₁ him₂
  have hcomb {μ : Measure Momentum} {f : Momentum → ℂ} (hr : Integrable (fun p => g p * ((f p).re : ℂ)) μ)
      (hi : Integrable (fun p => g p * ((f p).im : ℂ)) μ) :
      (∫ p, g p * f p ∂μ) = (∫ p, g p * ((f p).re : ℂ) ∂μ) + I * ∫ p, g p * ((f p).im : ℂ) ∂μ := by
    rw [← integral_const_mul, ← integral_add hr (hi.const_mul I)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; (conv_lhs => rw [← Complex.re_add_im (f p)]); ring)
  rw [hcomb hre₁ him₁, hcomb hre₂ him₂, h1, h2]

/-! ### Section 2: Polarized SNAG Measures and Matrix Spectral Density -/

section SNAGDensity
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
variable (hU : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
include hU

lemma exists_polar_density (u v : H) :
    ∃ (σ : Measure Momentum) (_ : IsFiniteMeasure σ) (K : Momentum → ℂ),
      Integrable K σ ∧ ∀ b : Momentum, ⟪u, U (poincareTrans b) v⟫_ℂ = ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) * K p ∂σ := by
  let P := snagCovariantMomentumPVM U hU
  let μ₁ := P.toMomentumPVM.spectralMeasure (u + v); let μ₂ := P.toMomentumPVM.spectralMeasure (u - v)
  let μ₃ := P.toMomentumPVM.spectralMeasure (u + I • v); let μ₄ := P.toMomentumPVM.spectralMeasure (u - I • v)
  let σ := μ₁ + μ₂ + μ₃ + μ₄
  have : IsFiniteMeasure σ := inferInstance
  have hle₁ : μ₁ ≤ σ := (Measure.le_add_right le_rfl).trans ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have hle₂ : μ₂ ≤ σ := (Measure.le_add_left le_rfl).trans ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have hle₃ : μ₃ ≤ σ := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hle₄ : μ₄ ≤ σ := Measure.le_add_left le_rfl
  let r (μ : Measure Momentum) (p : Momentum) : ℝ := (μ.rnDeriv σ p).toReal
  let K : Momentum → ℂ := fun p => (1 / 4 : ℂ) * (((r μ₁ p : ℝ) : ℂ) - ((r μ₂ p : ℝ) : ℂ) - I * (((r μ₃ p : ℝ) : ℂ) - ((r μ₄ p : ℝ) : ℂ)))
  have hr_int {μ : Measure Momentum} [IsFiniteMeasure μ] : Integrable (r μ) σ := Measure.integrable_toReal_rnDeriv
  have hfour_r {μ : Measure Momentum} [IsFiniteMeasure μ] (hle : μ ≤ σ) (b : Momentum) :
      ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) * (r μ p : ℂ) ∂σ =
        ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) ∂μ := by
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ σ (Measure.absolutelyContinuous_of_le hle)]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ σ) (Measure.rnDeriv_lt_top μ σ)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only [r]; rw [Complex.real_smul, mul_comm])
  have hint_c {μ : Measure Momentum} [IsFiniteMeasure μ] (b : Momentum) :
      Integrable (fun p : Momentum => Complex.exp (I * (minkDot b p : ℂ)) * (r μ p : ℂ)) σ :=
    (hr_int (μ := μ)).norm.mono' ((continuous_cexp_minkDot b).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hr_int (μ := μ)).aestronglyMeasurable))
      (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hK_int : Integrable K σ := by
    have h1 := Complex.ofRealCLM.integrable_comp (hr_int (μ := μ₁)); have h2 := Complex.ofRealCLM.integrable_comp (hr_int (μ := μ₂))
    have h3 := Complex.ofRealCLM.integrable_comp (hr_int (μ := μ₃)); have h4 := Complex.ofRealCLM.integrable_comp (hr_int (μ := μ₄))
    exact ((h1.sub h2).sub ((h3.sub h4).const_mul I)).const_mul (1 / 4 : ℂ)
  refine ⟨σ, inferInstance, K, hK_int, fun b => ?_⟩
  have hpol : ⟪u, U (poincareTrans b) v⟫_ℂ = (1 / 4 : ℂ) * (⟪u + v, U (poincareTrans b) (u + v)⟫_ℂ -
      ⟪u - v, U (poincareTrans b) (u - v)⟫_ℂ - I * (⟪u + I • v, U (poincareTrans b) (u + I • v)⟫_ℂ -
      ⟪u - I • v, U (poincareTrans b) (u - I • v)⟫_ℂ)) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination (1 / 2 : ℂ) * (⟪u, U (poincareTrans b) v⟫_ℂ - ⟪v, U (poincareTrans b) u⟫_ℂ) * Complex.I_sq
  have h12 : Integrable (fun p => Complex.exp (I * (minkDot b p : ℂ)) * (r μ₁ p : ℂ) - Complex.exp (I * (minkDot b p : ℂ)) * (r μ₂ p : ℂ)) σ :=
    (hint_c (μ := μ₁) b).sub (hint_c (μ := μ₂) b)
  have h34 : Integrable (fun p => I * (Complex.exp (I * (minkDot b p : ℂ)) * (r μ₃ p : ℂ) - Complex.exp (I * (minkDot b p : ℂ)) * (r μ₄ p : ℂ))) σ :=
    ((hint_c (μ := μ₃) b).sub (hint_c (μ := μ₄) b)).const_mul I
  rw [hpol, P.trans_spectral b (u + v), P.trans_spectral b (u - v), P.trans_spectral b (u + I • v), P.trans_spectral b (u - I • v),
    ← hfour_r hle₁ b, ← hfour_r hle₂ b, ← hfour_r hle₃ b, ← hfour_r hle₄ b,
    ← integral_sub (hint_c (μ := μ₁) b) (hint_c (μ := μ₂) b), ← integral_sub (hint_c (μ := μ₃) b) (hint_c (μ := μ₄) b),
    ← integral_const_mul I, ← integral_sub h12 h34, ← integral_const_mul (1 / 4 : ℂ)]
  exact integral_congr_ae (ae_of_all _ fun p => by dsimp only [K]; ring)

/-! ### Section 3: Finite & Tempered SNAG Measures and Hermitian PSD Matrix Density -/

/-- Finite SNAG reference measure `μ_tot = ∑ α, spectralMeasure (ψ α)`. -/
def snagRefMeasure (ψ : Fin d → H) : Measure Momentum :=
  ∑ α : Fin d, (snagCovariantMomentumPVM U hU).toMomentumPVM.spectralMeasure (ψ α)

instance snagRefMeasure_isFinite (ψ : Fin d → H) : IsFiniteMeasure (snagRefMeasure U hU ψ) := by
  unfold snagRefMeasure; infer_instance

/-- Tempered SNAG spectral measure `ν_tot = μ_tot.withDensity (‖minkFourierPos gaussChi0‖⁻²)`. -/
def snagTemperedMeasure (ψ : Fin d → H) : Measure Momentum :=
  (snagRefMeasure U hU ψ).withDensity fun p => ENNReal.ofReal ((‖minkFourierPos gaussChi0 p‖ ^ 2)⁻¹)

lemma snagRefMeasure_support (hspec : (snagCovariantMomentumPVM U hU).E ClosedForwardCone = 1) (ψ : Fin d → H) :
    snagRefMeasure U hU ψ ClosedForwardConeᶜ = 0 := by
  unfold snagRefMeasure; simp only [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [(snagCovariantMomentumPVM U hU).toMomentumPVM.spectralMeasure_apply (ψ α) closedForwardCone_measurable.compl,
    pvm_compl _ closedForwardCone_measurable, hspec, sub_self]; simp

lemma snagTemperedMeasure_support (hspec : (snagCovariantMomentumPVM U hU).E ClosedForwardCone = 1) (ψ : Fin d → H) :
    snagTemperedMeasure U hU ψ ClosedForwardConeᶜ = 0 := by
  rw [snagTemperedMeasure, withDensity_apply _ closedForwardCone_measurable.compl,
    Measure.restrict_eq_zero.mpr (snagRefMeasure_support U hU hspec ψ)]; simp

lemma snagTemperedMeasure_sigmaFinite (ψ : Fin d → H) : SigmaFinite (snagTemperedMeasure U hU ψ) := by
  refine ⟨⟨{
    set := fun n => Metric.closedBall 0 (n : ℝ)
    set_mem := fun _ => trivial
    spanning := Set.iUnion_eq_univ_iff.mpr fun p => ⟨⌈‖p‖⌉₊, by rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖p‖⟩
    finite := fun n => by
      rw [snagTemperedMeasure, withDensity_apply _ measurableSet_closedBall]
      set c : ℝ := (((2 * Real.pi) ^ 2 * Real.exp (-(2 * (n : ℝ) ^ 2))) ^ 2)⁻¹
      have hle : ∀ p ∈ Metric.closedBall (0 : Momentum) (n : ℝ),
          ENNReal.ofReal ((‖minkFourierPos gaussChi0 p‖ ^ 2)⁻¹) ≤ ENNReal.ofReal c := fun p hp => by
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2))
        rw [norm_minkFourierPos_gaussChi0]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hn : ‖p‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
        have hμ (μ : Fin 4) : p μ ^ 2 ≤ (n : ℝ) ^ 2 := by
          have h : |p μ| ≤ (n : ℝ) := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p μ) hn
          rw [← sq_abs]; nlinarith [abs_nonneg (p μ)]
        unfold eucNormSq; linarith [hμ 0, hμ 1, hμ 2, hμ 3]
      calc ∫⁻ a in Metric.closedBall 0 (n : ℝ), ENNReal.ofReal ((‖minkFourierPos gaussChi0 a‖ ^ 2)⁻¹) ∂snagRefMeasure U hU ψ
          ≤ ∫⁻ _ in Metric.closedBall 0 (n : ℝ), ENNReal.ofReal c ∂snagRefMeasure U hU ψ := setLIntegral_mono measurable_const hle
        _ = ENNReal.ofReal c * snagRefMeasure U hU ψ (Metric.closedBall 0 (n : ℝ)) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _) }⟩⟩

private def snagDensityRaw (ψ : Fin d → H) (p : Momentum) : Matrix (Fin d) (Fin d) ℂ := fun α β =>
  let P := snagCovariantMomentumPVM U hU
  let μ := snagRefMeasure U hU ψ
  let r (v : H) : ℝ := ((P.toMomentumPVM.spectralMeasure v).rnDeriv μ p).toReal
  (1 / 4 : ℂ) * (((r (ψ α + ψ β) : ℝ) : ℂ) - ((r (ψ α - ψ β) : ℝ) : ℂ) -
    I * (((r (ψ α + I • ψ β) : ℝ) : ℂ) - ((r (ψ α - I • ψ β) : ℝ) : ℂ)))

private lemma snagDensityRaw_measurable (ψ : Fin d → H) (α β : Fin d) :
    Measurable fun p : Momentum => snagDensityRaw U hU ψ p α β := by
  unfold snagDensityRaw
  have hm (v : H) : Measurable fun p => (((snagCovariantMomentumPVM U hU).toMomentumPVM.spectralMeasure v).rnDeriv (snagRefMeasure U hU ψ) p).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  exact (((Complex.continuous_ofReal.measurable.comp (hm _)).sub (Complex.continuous_ofReal.measurable.comp (hm _))).sub
    (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hm _)).sub (Complex.continuous_ofReal.measurable.comp (hm _))))).const_mul _

private lemma spectralMeasure_ac_snagRefMeasure (ψ : Fin d → H) (α β : Fin d) (c : ℂ) :
    (snagCovariantMomentumPVM U hU).toMomentumPVM.spectralMeasure (ψ α + c • ψ β) ≪ snagRefMeasure U hU ψ := by
  let P := snagCovariantMomentumPVM U hU
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hα : P.toMomentumPVM.spectralMeasure (ψ α) s = 0 :=
    nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := fun γ => P.toMomentumPVM.spectralMeasure (ψ γ) s) (fun _ _ => bot_le) (Finset.mem_univ α)).trans_eq (by simpa [snagRefMeasure] using h0))
  have hβ : P.toMomentumPVM.spectralMeasure (ψ β) s = 0 :=
    nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := fun γ => P.toMomentumPVM.spectralMeasure (ψ γ) s) (fun _ _ => bot_le) (Finset.mem_univ β)).trans_eq (by simpa [snagRefMeasure] using h0))
  rw [P.toMomentumPVM.spectralMeasure_apply _ hs] at hα hβ ⊢
  have hEα : P.E s (ψ α) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hα) (sq_nonneg _)))
  have hEβ : P.E s (ψ β) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hβ) (sq_nonneg _)))
  rw [map_add, map_smul, hEα, hEβ, smul_zero, add_zero, norm_zero]; simp

private lemma snagDensityRaw_integrable (ψ : Fin d → H) (α β : Fin d) :
    Integrable (fun p => snagDensityRaw U hU ψ p α β) (snagRefMeasure U hU ψ) := by
  unfold snagDensityRaw
  have hi (v : H) : Integrable (fun p => ((((snagCovariantMomentumPVM U hU).toMomentumPVM.spectralMeasure v).rnDeriv (snagRefMeasure U hU ψ) p).toReal : ℂ)) (snagRefMeasure U hU ψ) :=
    Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  exact (((hi _).sub (hi _)).sub (((hi _).sub (hi _)).const_mul I)).const_mul _

private lemma snagDensityRaw_setIntegral (ψ : Fin d → H) (α β : Fin d) {s : Set Momentum} (hs : MeasurableSet s) :
    (∫ p in s, snagDensityRaw U hU ψ p α β ∂(snagRefMeasure U hU ψ)) =
      ⟪(snagCovariantMomentumPVM U hU).E s (ψ α), (snagCovariantMomentumPVM U hU).E s (ψ β)⟫_ℂ := by
  let P := snagCovariantMomentumPVM U hU; let μ := snagRefMeasure U hU ψ
  let f (v : H) (p : Momentum) : ℂ := (((P.toMomentumPVM.spectralMeasure v).rnDeriv μ p).toReal : ℂ)
  have hpart (c : ℂ) : (∫ p in s, f (ψ α + c • ψ β) p ∂μ) = ((‖P.E s (ψ α + c • ψ β)‖ ^ 2 : ℝ) : ℂ) := by
    have hac := spectralMeasure_ac_snagRefMeasure U hU ψ α β c
    have hR : ∫ p in s, ((P.toMomentumPVM.spectralMeasure (ψ α + c • ψ β)).rnDeriv μ p).toReal ∂μ = ‖P.E s (ψ α + c • ψ β)‖ ^ 2 := by
      have h1 := Measure.setIntegral_toReal_rnDeriv_eq_withDensity (μ := P.toMomentumPVM.spectralMeasure (ψ α + c • ψ β)) (ν := μ) s
      rw [Measure.withDensity_rnDeriv_eq _ _ hac, Measure.real, P.toMomentumPVM.spectralMeasure_apply _ hs, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
      exact h1
    rw [← hR]; exact Complex.ofRealCLM.integral_comp_comm Measure.integrable_toReal_rnDeriv.integrableOn
  have hi (v : H) : IntegrableOn (f v) s μ := (Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv).integrableOn
  have h12 : IntegrableOn (fun p => f (ψ α + ψ β) p - f (ψ α - ψ β) p) s μ := (hi _).sub (hi _)
  have h34 : IntegrableOn (fun p => I * (f (ψ α + I • ψ β) p - f (ψ α - I • ψ β) p)) s μ := ((hi _).sub (hi _)).const_mul I
  change (∫ p in s, (1 / 4 : ℂ) * ((f (ψ α + ψ β) p - f (ψ α - ψ β) p) - I * (f (ψ α + I • ψ β) p - f (ψ α - I • ψ β) p)) ∂μ) = _
  rw [integral_const_mul, integral_sub h12 h34, integral_sub (hi _) (hi _), integral_const_mul, integral_sub (hi _) (hi _)]
  have h1 := hpart 1; have h2 := hpart (-1); have h3 := hpart I; have h4 := hpart (-I)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  have hns (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [hns, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination -(1 / 2 : ℂ) * (⟪P.E s (ψ α), P.E s (ψ β)⟫_ℂ - ⟪P.E s (ψ β), P.E s (ψ α)⟫_ℂ) * Complex.I_sq

private lemma snagDensityRaw_fourier (ψ : Fin d → H) (α β : Fin d) (a : Momentum) :
    (∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * snagDensityRaw U hU ψ p α β ∂(snagRefMeasure U hU ψ)) =
      ⟪ψ α, U (poincareTrans a) (ψ β)⟫_ℂ := by
  let P := snagCovariantMomentumPVM U hU; let μ := snagRefMeasure U hU ψ
  let f (v : H) (p : Momentum) : ℂ := Complex.exp (I * (minkDot a p : ℂ)) * (((P.toMomentumPVM.spectralMeasure v).rnDeriv μ p).toReal : ℂ)
  have hpart (c : ℂ) : (∫ p, f (ψ α + c • ψ β) p ∂μ) = ⟪ψ α + c • ψ β, U (poincareTrans a) (ψ α + c • ψ β)⟫_ℂ := by
    rw [P.trans_spectral a (ψ α + c • ψ β)]
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ μ (spectralMeasure_ac_snagRefMeasure U hU ψ α β c)]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only [f]; rw [Complex.real_smul, mul_comm])
  have hi (v : H) : Integrable (f v) μ :=
    Measure.integrable_toReal_rnDeriv.norm.mono' ((continuous_cexp_minkDot a).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable Measure.integrable_toReal_rnDeriv.aestronglyMeasurable))
      (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have h12 : Integrable (fun p => f (ψ α + ψ β) p - f (ψ α - ψ β) p) μ := (hi _).sub (hi _)
  have h34 : Integrable (fun p => I * (f (ψ α + I • ψ β) p - f (ψ α - I • ψ β) p)) μ := ((hi _).sub (hi _)).const_mul I
  have hmul : (fun p => Complex.exp (I * (minkDot a p : ℂ)) * snagDensityRaw U hU ψ p α β) = fun p =>
      (1 / 4 : ℂ) * ((f (ψ α + ψ β) p - f (ψ α - ψ β) p) - I * (f (ψ α + I • ψ β) p - f (ψ α - I • ψ β) p)) := funext fun p => by
    dsimp only [f, snagDensityRaw]; ring
  rw [hmul, integral_const_mul, integral_sub h12 h34, integral_sub (hi _) (hi _), integral_const_mul, integral_sub (hi _) (hi _)]
  have h1 := hpart 1; have h2 := hpart (-1); have h3 := hpart I; have h4 := hpart (-I)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination -(1 / 2 : ℂ) * (⟪ψ α, U (poincareTrans a) (ψ β)⟫_ℂ - ⟪ψ β, U (poincareTrans a) (ψ α)⟫_ℂ) * Complex.I_sq

private def ratComplex (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * I

private def snagGoodSet (ψ : Fin d → H) : Set Momentum :=
  { p | (∀ α β, snagDensityRaw U hU ψ p β α = star (snagDensityRaw U hU ψ p α β)) ∧
        (∀ α β, ‖snagDensityRaw U hU ψ p α β‖ ≤ 1) ∧
        (∀ v : Fin d → ℚ × ℚ, 0 ≤ (star (fun i => ratComplex (v i)) ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ (fun i => ratComplex (v i)))).re) }

private lemma snagGoodSet_measurable (ψ : Fin d → H) : MeasurableSet (snagGoodSet U hU ψ) := by
  have hm := snagDensityRaw_measurable U hU ψ
  have h1 : MeasurableSet { p | ∀ α β, snagDensityRaw U hU ψ p β α = star (snagDensityRaw U hU ψ p α β) } := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun α => ?_; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_eq_fun (hm β α) (Complex.continuous_conj.measurable.comp (hm α β))
  have h2 : MeasurableSet { p | ∀ α β, ‖snagDensityRaw U hU ψ p α β‖ ≤ 1 } := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun α => ?_; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le (hm α β).norm measurable_const
  have h3 : MeasurableSet { p | ∀ v : Fin d → ℚ × ℚ, 0 ≤ (star (fun i => ratComplex (v i)) ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ (fun i => ratComplex (v i)))).re } := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun v => measurableSet_le measurable_const ?_
    have heq : (fun p => (star (fun i => ratComplex (v i)) ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ (fun i => ratComplex (v i)))).re) =
        fun p => (∑ α : Fin d, ∑ β : Fin d, star (ratComplex (v α)) * snagDensityRaw U hU ψ p α β * ratComplex (v β)).re := funext fun p => by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]; exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ => (measurable_const.mul (hm α β)).mul measurable_const)
  exact h1.inter (h2.inter h3)

private lemma snagGoodSet_ae (ψ : Fin d → H) : ∀ᵐ p ∂(snagRefMeasure U hU ψ), p ∈ snagGoodSet U hU ψ := by
  let μ := snagRefMeasure U hU ψ; let P := snagCovariantMomentumPVM U hU
  have h1 : ∀ᵐ p ∂μ, ∀ α β, snagDensityRaw U hU ψ p β α = star (snagDensityRaw U hU ψ p α β) := by
    rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro β
    let D : Momentum → ℂ := fun p => snagDensityRaw U hU ψ p β α - star (snagDensityRaw U hU ψ p α β)
    have hst_int : Integrable (fun p => star (snagDensityRaw U hU ψ p α β)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (snagDensityRaw_integrable U hU ψ α β)
    have hD_int : Integrable D μ := (snagDensityRaw_integrable U hU ψ β α).sub hst_int
    have hD_zero {s : Set Momentum} (hs : MeasurableSet s) : ∫ p in s, D p ∂μ = 0 := by
      dsimp only [D]
      rw [integral_sub (snagDensityRaw_integrable U hU ψ β α).integrableOn hst_int.integrableOn,
        show (∫ p in s, star (snagDensityRaw U hU ψ p α β) ∂μ) = star (∫ p in s, snagDensityRaw U hU ψ p α β ∂μ) by simp only [Complex.star_def]; exact integral_conj,
        snagDensityRaw_setIntegral U hU ψ β α hs, snagDensityRaw_setIntegral U hU ψ α β hs, Complex.star_def, inner_conj_symm, sub_self]
    have hre_nn : ∀ᵐ p ∂μ, 0 ≤ (D p).re := ae_nonneg_of_forall_setIntegral_nonneg (Complex.reCLM.integrable_comp hD_int)
      fun s hs _ => by change 0 ≤ ∫ p in s, Complex.reCLM (D p) ∂μ; rw [Complex.reCLM.integral_comp_comm hD_int.integrableOn, hD_zero hs, map_zero]
    have hre_np : ∀ᵐ p ∂μ, 0 ≤ -(D p).re := ae_nonneg_of_forall_setIntegral_nonneg (Complex.reCLM.integrable_comp hD_int).neg
      fun s hs _ => by rw [integral_neg]; change 0 ≤ -(∫ p in s, Complex.reCLM (D p) ∂μ); rw [Complex.reCLM.integral_comp_comm hD_int.integrableOn, hD_zero hs, map_zero, neg_zero]
    have him_nn : ∀ᵐ p ∂μ, 0 ≤ (D p).im := ae_nonneg_of_forall_setIntegral_nonneg (Complex.imCLM.integrable_comp hD_int)
      fun s hs _ => by change 0 ≤ ∫ p in s, Complex.imCLM (D p) ∂μ; rw [Complex.imCLM.integral_comp_comm hD_int.integrableOn, hD_zero hs, map_zero]
    have him_np : ∀ᵐ p ∂μ, 0 ≤ -(D p).im := ae_nonneg_of_forall_setIntegral_nonneg (Complex.imCLM.integrable_comp hD_int).neg
      fun s hs _ => by rw [integral_neg]; change 0 ≤ -(∫ p in s, Complex.imCLM (D p) ∂μ); rw [Complex.imCLM.integral_comp_comm hD_int.integrableOn, hD_zero hs, map_zero, neg_zero]
    filter_upwards [hre_nn, hre_np, him_nn, him_np] with p h1' h2' h3' h4'
    have hD0 : D p = 0 := Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
    exact sub_eq_zero.mp hD0
  have h2 : ∀ᵐ p ∂μ, ∀ α β, ‖snagDensityRaw U hU ψ p α β‖ ≤ 1 := by
    rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro β
    have hq : ∀ᵐ p ∂μ, ∀ q : { q : ℚ × ℚ // ‖ratComplex q‖ ≤ 1 }, (ratComplex q.1 * snagDensityRaw U hU ψ p α β).re ≤ 1 := by
      rw [ae_all_iff]; rintro ⟨q, hq1⟩
      refine ae_le_of_forall_setIntegral_le (Complex.reCLM.integrable_comp ((snagDensityRaw_integrable U hU ψ α β).const_mul (ratComplex q)))
        (integrable_const (1 : ℝ)) fun s hs _ => ?_
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change (∫ x in s, Complex.reCLM (ratComplex q * snagDensityRaw U hU ψ x α β) ∂μ) ≤ μ.real s
      rw [Complex.reCLM.integral_comp_comm ((snagDensityRaw_integrable U hU ψ α β).const_mul _).integrableOn,
        integral_const_mul, snagDensityRaw_setIntegral U hU ψ α β hs]
      have hbd : ‖⟪P.E s (ψ α), P.E s (ψ β)⟫_ℂ‖ ≤ μ.real s := by
        have hle (γ : Fin d) : ‖P.E s (ψ γ)‖ ^ 2 ≤ μ.real s := by
          have := Finset.single_le_sum (f := fun γ => P.toMomentumPVM.spectralMeasure (ψ γ) s) (fun _ _ => bot_le) (Finset.mem_univ γ)
          have hreal := ENNReal.toReal_mono (measure_ne_top μ s) (by simpa [μ, snagRefMeasure, Measure.finsetSum_apply] using this)
          rwa [P.toMomentumPVM.spectralMeasure_apply _ hs, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
        exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖P.E s (ψ α)‖ - ‖P.E s (ψ β)‖), hle α, hle β])
      change (ratComplex q * ⟪P.E s (ψ α), P.E s (ψ β)⟫_ℂ).re ≤ μ.real s
      exact (Complex.re_le_norm _).trans (by rw [norm_mul]; exact (mul_le_mul hq1 hbd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    filter_upwards [hq] with p hp
    by_contra hgt; push Not at hgt
    set z := snagDensityRaw U hU ψ p α β; have hz : 0 < ‖z‖ := by linarith
    set ε : ℝ := (‖z‖ - 1) / (4 * ‖z‖); have hε : 0 < ε := by positivity
    have hε1 : ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
    let w : ℂ := ((1 - ε : ℝ) : ℂ) * (star z / (‖z‖ : ℂ))
    have hw_norm : ‖w‖ = 1 - ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, Complex.star_def, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne', mul_one]
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show w.re - ε / 2 < w.re + ε / 2 by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show w.im - ε / 2 < w.im + ε / 2 by linarith)
    have hqw : ‖ratComplex (q₁, q₂) - w‖ ≤ ε :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp only [ratComplex, Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ratCast_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, zero_add]
        have h1' : |(q₁ : ℝ) - w.re| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2' : |(q₂ : ℝ) - w.im| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith)
    have hq_le1 : ‖ratComplex (q₁, q₂)‖ ≤ 1 := by
      have := norm_add_le (ratComplex (q₁, q₂) - w) w; rw [sub_add_cancel, hw_norm] at this; linarith
    have hwz : (w * z).re = (1 - ε) * ‖z‖ := by
      have hmul : w * z = ((1 - ε : ℝ) : ℂ) * ((‖z‖ : ℂ)) := by
        dsimp [w]; rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdiff : |(ratComplex (q₁, q₂) * z).re - (w * z).re| ≤ ε * ‖z‖ := by
      rw [← Complex.sub_re, ← sub_mul]; exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hqw (norm_nonneg _))
    have h1 := hp ⟨(q₁, q₂), hq_le1⟩
    have h2' : (1 - 2 * ε) * ‖z‖ ≤ (ratComplex (q₁, q₂) * z).re := by linarith [(abs_le.mp hdiff).1, hwz]
    have h3' : (1 - 2 * ε) * ‖z‖ = (‖z‖ + 1) / 2 := by dsimp [ε]; field_simp [hz.ne']; ring
    linarith
  have h3 : ∀ᵐ p ∂μ, ∀ v : Fin d → ℚ × ℚ, 0 ≤ (star (fun i => ratComplex (v i)) ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ (fun i => ratComplex (v i)))).re := by
    rw [ae_all_iff]; intro v; let vc : Fin d → ℂ := fun i => ratComplex (v i)
    have hq_int : Integrable (fun p => star vc ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ vc)) μ :=
      (integrable_finsetSum Finset.univ fun α _ => integrable_finsetSum Finset.univ fun β _ =>
        ((snagDensityRaw_integrable U hU ψ α β).const_mul (star (vc α))).mul_const (vc β)).congr
        (ae_of_all _ fun p => by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc])
    refine ae_nonneg_of_forall_setIntegral_nonneg (Complex.reCLM.integrable_comp hq_int) fun s hs _ => ?_
    have hsum_int : (∫ p in s, (star vc ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ vc)) ∂μ) = ((‖∑ α : Fin d, vc α • P.E s (ψ α)‖ ^ 2 : ℝ) : ℂ) := by
      have heq : (fun p => star vc ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ vc)) =
          fun p => ∑ α : Fin d, ∑ β : Fin d, (star (vc α) * vc β) * snagDensityRaw U hU ψ p α β := funext fun p => by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, integral_finsetSum Finset.univ fun α _ => (integrable_finsetSum Finset.univ fun β _ => (snagDensityRaw_integrable U hU ψ α β).const_mul _).integrableOn]
      have hinner : (∑ α : Fin d, ∫ p in s, ∑ β : Fin d, (star (vc α) * vc β) * snagDensityRaw U hU ψ p α β ∂μ) =
          ⟪∑ α : Fin d, vc α • P.E s (ψ α), ∑ β : Fin d, vc β • P.E s (ψ β)⟫_ℂ := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_finsetSum Finset.univ fun β _ => ((snagDensityRaw_integrable U hU ψ α β).const_mul _).integrableOn, inner_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [integral_const_mul, snagDensityRaw_setIntegral U hU ψ α β hs, inner_smul_left, inner_smul_right, Complex.star_def, mul_assoc]
      rw [hinner, inner_self_eq_norm_sq_to_K]; norm_cast
    have hre := congr_arg Complex.re hsum_int; rw [Complex.ofReal_re] at hre
    exact (sq_nonneg _).trans_eq ((Complex.reCLM.integral_comp_comm hq_int.integrableOn).trans hre).symm
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3; exact ⟨hp1, hp2, hp3⟩

/-- Pointwise Hermitian, positive-semidefinite, unit-bounded SNAG spectral matrix density `M(p)`. -/
def snagDensity (ψ : Fin d → H) (p : Momentum) : Matrix (Fin d) (Fin d) ℂ :=
  by classical exact if p ∈ snagGoodSet U hU ψ then snagDensityRaw U hU ψ p else 0

lemma snagDensity_measurable (ψ : Fin d → H) (α β : Fin d) :
    Measurable fun p : Momentum => snagDensity U hU ψ p α β := by
  classical
  have heq : (fun p : Momentum => snagDensity U hU ψ p α β) =
      (snagGoodSet U hU ψ).indicator (fun p => snagDensityRaw U hU ψ p α β) := funext fun p => by
    by_cases hp : p ∈ snagGoodSet U hU ψ <;> simp [snagDensity, hp]
  rw [heq]; exact (snagDensityRaw_measurable U hU ψ α β).indicator (snagGoodSet_measurable U hU ψ)

lemma snagDensity_integrable (ψ : Fin d → H) (α β : Fin d) :
    Integrable (fun p => snagDensity U hU ψ p α β) (snagRefMeasure U hU ψ) :=
  (snagDensityRaw_integrable U hU ψ α β).congr (by
    filter_upwards [snagGoodSet_ae U hU ψ] with p hp; classical simp [snagDensity, hp])

lemma snagDensity_fourier (ψ : Fin d → H) (α β : Fin d) (a : Momentum) :
    (∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) * snagDensity U hU ψ p α β ∂(snagRefMeasure U hU ψ)) =
      ⟪ψ α, U (poincareTrans a) (ψ β)⟫_ℂ := by
  rw [← snagDensityRaw_fourier U hU ψ α β a]
  exact integral_congr_ae (by filter_upwards [snagGoodSet_ae U hU ψ] with p hp; classical simp [snagDensity, hp])

lemma snagDensity_props (ψ : Fin d → H) (p : Momentum) :
    (snagDensity U hU ψ p).IsHermitian ∧ (∀ α β, ‖snagDensity U hU ψ p α β‖ ≤ 1) ∧
      ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (snagDensity U hU ψ p *ᵥ v)).re := by
  classical
  by_cases hp : p ∈ snagGoodSet U hU ψ
  · rw [snagDensity, if_pos hp]; refine ⟨Matrix.ext fun α β => (hp.1 β α).symm, hp.2.1, fun v => ?_⟩
    have hcont : Continuous fun w : Fin d → ℂ => (star w ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ w)).re := by
      have heq : (fun w : Fin d → ℂ => (star w ⬝ᵥ (snagDensityRaw U hU ψ p *ᵥ w)).re) =
          fun w => (∑ α : Fin d, ∑ β : Fin d, star (w α) * snagDensityRaw U hU ψ p α β * w β).re := funext fun w => by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]; fun_prop
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := v)) ε hε
    have hex (i : Fin d) : ∃ q : ℚ × ℚ, ‖ratComplex q - v i‖ < δ := by
      obtain ⟨q₁, h1a, h1b⟩ := exists_rat_btwn (show (v i).re - δ / 2 < (v i).re + δ / 2 by linarith)
      obtain ⟨q₂, h2a, h2b⟩ := exists_rat_btwn (show (v i).im - δ / 2 < (v i).im + δ / 2 by linarith)
      refine ⟨(q₁, q₂), (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
      simp only [ratComplex, Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.ratCast_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, zero_add]
      have ha : |(q₁ : ℝ) - (v i).re| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hb : |(q₂ : ℝ) - (v i).im| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    choose qv hqv using hex
    have hdist : dist (fun i => ratComplex (qv i)) v < δ := by
      rw [dist_pi_lt_iff hδ]; intro i; rw [dist_eq_norm]; exact hqv i
    have hcl := hclose hdist; rw [Real.dist_eq, abs_lt] at hcl; linarith [hp.2.2 qv]
  · rw [snagDensity, if_neg hp]; exact ⟨Matrix.isHermitian_zero, fun _ _ => by simp, fun _ => by simp⟩

end SNAGDensity

end
end EverythingIsALie.Spacetime.Wightman
