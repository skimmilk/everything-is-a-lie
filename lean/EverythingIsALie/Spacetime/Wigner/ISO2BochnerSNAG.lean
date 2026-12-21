/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.ISO2BochnerPolarization

/-!
# SNAG Existence, Uniqueness, and Single-Radius Concentration for `ISO(2)`

1. **Signed-Density Spectral Identity & Multiplicativity (`inner_trans_iso2SnagProj_self`,
   `iso2SnagProj_inter`):** Applies 2D Fourier uniqueness on `ℂ` to positive/negative parts of
   `cos` and `sin` to establish the set-integral spectral formula, idempotence, multiplicativity,
   and strong countable additivity of `iso2SnagProj`.
2. **SNAG Existence & Uniqueness (`iso2TransPVM`, `iso2TransPVM_unique`):** Exports the unique
   `Circle`-covariant Borel translation PVM on `ℂ` for any unitary `ISO(2)` representation with
   strongly continuous translations.
3. **`0-1` Ergodicity & Single-Radius Concentration (`iso2TransPVM_zero_or_one_of_invariant`,
   `iso2TransPVM_unique_radius`):** Proves via dyadic bisection on `‖z‖` that every topologically
   irreducible unitary `ISO(2)` representation concentrates on a unique circle `{z : ℂ | ‖z‖ = ρ}`
   (`0 ≤ ρ`).
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology Function MackeyMassless
open scoped InnerProductSpace ENNReal MackeyMassless

noncomputable section

/-! ### Section 1: Signed-Density Fourier Uniqueness Helper -/

private lemma measureReal_sub_eq_four_mul_setIntegral_complex
    {μ ν₁ ν₂ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f : ℂ → ℝ} (hfc : Continuous f) (hfbd : ∀ z, |f z| ≤ 1)
    (hfour : ∀ b : ℂ,
      (∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂ν₁) -
      (∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂ν₂) =
      4 * ∫ z, ((f z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ν₁.real s - ν₂.real s = 4 * ∫ z in s, f z ∂μ := by
  let fp : ℂ → ℝ := fun z => max 0 (f z); let fn : ℂ → ℝ := fun z => max 0 (-f z)
  have hfp_c : Continuous fp := continuous_const.max hfc
  have hfn_c : Continuous fn := continuous_const.max hfc.neg
  have hfp_nn (z : ℂ) : 0 ≤ fp z := le_max_left _ _
  have hfn_nn (z : ℂ) : 0 ≤ fn z := le_max_left _ _
  have hfp_le (z : ℂ) : fp z ≤ 1 := max_le zero_le_one (abs_le.mp (hfbd z)).2
  have hfn_le (z : ℂ) : fn z ≤ 1 := max_le zero_le_one (by linarith [(abs_le.mp (hfbd z)).1])
  have hsplit (z : ℂ) : f z = fp z - fn z := by
    dsimp only [fp, fn]; rcases le_total 0 (f z) with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have hfin_wd {g : ℂ → ℝ} (hgc : Continuous g) (hgbd : ∀ z, g z ≤ 1) :
      IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (g z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z => ENNReal.ofReal_le_one.mpr (hgbd z)).trans_lt (by simp [measure_lt_top])⟩
  have : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (fp z)) := hfin_wd hfp_c hfp_le
  have : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (fn z)) := hfin_wd hfn_c hfn_le
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fp z))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fn z))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hwd_four {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (b : ℂ) :
      ∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂(μ.withDensity fun z => ENNReal.ofReal (g z)) =
      ∫ z, ((g z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [ENNReal.toReal_ofReal (hgnn z), Complex.real_smul])
  have hint_g {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hgc.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hgnn z)]; exact hgbd z)
  have hint_mul {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) (b : ℂ) :
      Integrable (fun z : ℂ => ((g z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by have := continuous_cexp_complex b; fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hgnn z)]
    exact hgbd z
  have hmeas_eq : ν₁ + (4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fn z)) =
      ν₂ + (4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fp z)) := by
    refine measure_eq_of_complexFourier_eq fun b => ?_
    rw [integral_add_measure (integrable_cexp_complex b _) ((integrable_cexp_complex b _).smul_measure (by simp)),
      integral_add_measure (integrable_cexp_complex b _) ((integrable_cexp_complex b _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [hwd_four hfn_c hfn_nn b, hwd_four hfp_c hfp_nn b]
    have hsp : ∫ z, ((f z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ =
        (∫ z, ((fp z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ) -
        (∫ z, ((fn z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ) := by
      rw [← integral_sub (hint_mul hfp_c hfp_nn hfp_le b) (hint_mul hfn_c hfn_nn hfn_le b)]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [hsplit z, Complex.ofReal_sub]; ring)
    have hf' := hfour b; rw [hsp] at hf'; push_cast; linear_combination hf'
  have hwd_eval {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) :
      (μ.withDensity fun z => ENNReal.ofReal (g z)).real s = ∫ z in s, g z ∂μ := by
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal (hint_g hgc hgnn hgbd).integrableOn (ae_of_all _ fun z => hgnn z),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ => hgnn z)]
  have hm := congr_arg (fun ν : Measure ℂ => ν.real s) hmeas_eq
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
  have h1 := hwd_eval hfp_c hfp_nn hfp_le; have h2 := hwd_eval hfn_c hfn_nn hfn_le
  have hsub : ∫ z in s, f z ∂μ = (∫ z in s, fp z ∂μ) - (∫ z in s, fn z ∂μ) := by
    rw [← integral_sub (hint_g hfp_c hfp_nn hfp_le).integrableOn (hint_g hfn_c hfn_nn hfn_le).integrableOn]
    exact setIntegral_congr_fun hs fun z _ => hsplit z
  simp only [Measure.real] at h1 h2 ⊢; linarith

/-! ### Section 2: SNAG Existence & Uniqueness for `ISO(2)` -/

section ISO2SNAG
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
variable (hcont : ∀ ψ : K, Continuous fun w : ℂ => σ₀ (iso2Trans w) ψ)
include hcont

private lemma inner_trans_iso2SnagProj_self (w : ℂ) {s : Set ℂ} (hs : MeasurableSet s) (ψ : K) :
    ⟪ψ, σ₀ (iso2Trans w) (iso2SnagProj σ₀ hcont s ψ)⟫_ℂ =
      ∫ z in s, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(iso2DiagMeasure σ₀ hcont ψ) := by
  let μ := iso2DiagMeasure σ₀ hcont ψ; let ψw := σ₀ (iso2Trans (-w)) ψ
  have hL : ⟪ψ, σ₀ (iso2Trans w) (iso2SnagProj σ₀ hcont s ψ)⟫_ℂ = iso2PolarForm σ₀ hcont s ψw ψ := by
    rw [iso2_inner_inv_left, iso2Trans_inv, inner_iso2SnagProj]
  rw [hL]
  have hshift (b : ℂ) : ⟪ψw, σ₀ (iso2Trans b) ψ⟫_ℂ = ⟪ψ, σ₀ (iso2Trans (w + b)) ψ⟫_ℂ ∧
      ⟪ψ, σ₀ (iso2Trans b) ψw⟫_ℂ = ⟪ψ, σ₀ (iso2Trans (b - w)) ψ⟫_ℂ :=
    ⟨by dsimp [ψw]; rw [iso2_inner_inv_mul, iso2Trans_inv, neg_neg, ← iso2Trans_add],
     by dsimp [ψw]; rw [iso2_mul_apply, ← iso2Trans_add, ← sub_eq_add_neg]⟩
  have hRe_s : (iso2DiagMeasure σ₀ hcont (ψw + ψ)).real s - (iso2DiagMeasure σ₀ hcont (ψw - ψ)).real s =
      4 * ∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral_complex (by fun_prop) (fun z => Real.abs_cos_le_one _) (fun b => ?_) hs
    rw [← iso2DiagMeasure_fourier σ₀ hcont (ψw + ψ) b, ← iso2DiagMeasure_fourier σ₀ hcont (ψw - ψ) b]
    have h1 : ⟪ψw + ψ, σ₀ (iso2Trans b) (ψw + ψ)⟫_ℂ - ⟪ψw - ψ, σ₀ (iso2Trans b) (ψw - ψ)⟫_ℂ =
        2 * ⟪ψ, σ₀ (iso2Trans (w + b)) ψ⟫_ℂ + 2 * ⟪ψ, σ₀ (iso2Trans (b - w)) ψ⟫_ℂ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, iso2DiagMeasure_fourier σ₀ hcont ψ (w + b), iso2DiagMeasure_fourier σ₀ hcont ψ (b - w),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_complex (w + b) μ).const_mul 2) ((integrable_cexp_complex (b - w) μ).const_mul 2),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    have hab : (starRingEnd ℂ (w + b) * z).re = (starRingEnd ℂ w * z).re + (starRingEnd ℂ b * z).re := by
      rw [map_add, add_mul, Complex.add_re]
    have hba : (starRingEnd ℂ (b - w) * z).re = (starRingEnd ℂ b * z).re - (starRingEnd ℂ w * z).re := by
      rw [map_sub, sub_mul, Complex.sub_re]
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
      Complex.ofReal_cos, Complex.cos, mul_comm ((starRingEnd ℂ w * z).re : ℂ) I,
      mul_comm (-((starRingEnd ℂ w * z).re : ℂ)) I, mul_neg, Complex.exp_neg]
    have hne := Complex.exp_ne_zero (I * ((starRingEnd ℂ w * z).re : ℂ)); field_simp [hne]; ring
  have hIm_s : (iso2DiagMeasure σ₀ hcont (ψw - I • ψ)).real s - (iso2DiagMeasure σ₀ hcont (ψw + I • ψ)).real s =
      4 * ∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral_complex (by fun_prop) (fun z => Real.abs_sin_le_one _) (fun b => ?_) hs
    rw [← iso2DiagMeasure_fourier σ₀ hcont (ψw - I • ψ) b, ← iso2DiagMeasure_fourier σ₀ hcont (ψw + I • ψ) b]
    have h1 : ⟪ψw - I • ψ, σ₀ (iso2Trans b) (ψw - I • ψ)⟫_ℂ - ⟪ψw + I • ψ, σ₀ (iso2Trans b) (ψw + I • ψ)⟫_ℂ =
        (-2 * I) * ⟪ψ, σ₀ (iso2Trans (w + b)) ψ⟫_ℂ + (2 * I) * ⟪ψ, σ₀ (iso2Trans (b - w)) ψ⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, iso2DiagMeasure_fourier σ₀ hcont ψ (w + b), iso2DiagMeasure_fourier σ₀ hcont ψ (b - w),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_complex (w + b) μ).const_mul (-2 * I)) ((integrable_cexp_complex (b - w) μ).const_mul (2 * I)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    have hab : (starRingEnd ℂ (w + b) * z).re = (starRingEnd ℂ w * z).re + (starRingEnd ℂ b * z).re := by
      rw [map_add, add_mul, Complex.add_re]
    have hba : (starRingEnd ℂ (b - w) * z).re = (starRingEnd ℂ b * z).re - (starRingEnd ℂ w * z).re := by
      rw [map_sub, sub_mul, Complex.sub_re]
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
      Complex.ofReal_sin, Complex.sin, mul_comm ((starRingEnd ℂ w * z).re : ℂ) I,
      mul_comm (-((starRingEnd ℂ w * z).re : ℂ)) I, mul_neg, Complex.exp_neg]
    have hne := Complex.exp_ne_zero (I * ((starRingEnd ℂ w * z).re : ℂ)); field_simp [hne, Complex.I_ne_zero]; ring
  have hexp_s : ∫ z in s, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ =
      ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) +
        I * ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by
    have hint_c : IntegrableOn (fun z : ℂ => Real.cos (starRingEnd ℂ w * z).re) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).integrableOn
    have hint_s : IntegrableOn (fun z : ℂ => Real.sin (starRingEnd ℂ w * z).re) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrableOn
    have hc_eq : ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) =
        ∫ z in s, ((Real.cos (starRingEnd ℂ w * z).re : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hint_c).symm
    have hs_eq : ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) =
        ∫ z in s, ((Real.sin (starRingEnd ℂ w * z).re : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hint_s).symm
    have hint_cC : Integrable (fun z : ℂ => ((Real.cos (starRingEnd ℂ w * z).re : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hint_c
    have hint_sC : Integrable (fun z : ℂ => ((Real.sin (starRingEnd ℂ w * z).re : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hint_s
    rw [hc_eq, hs_eq, ← integral_const_mul, ← integral_add hint_cC (hint_sC.const_mul I)]
    exact setIntegral_congr_fun hs fun z _ => by rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [hexp_s]; dsimp only [iso2PolarForm]
  have hRe_c : (((iso2DiagMeasure σ₀ hcont (ψw + ψ)).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψw - ψ)).real s : ℝ) : ℂ) = 4 * ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by exact_mod_cast hRe_s
  have hIm_c : (((iso2DiagMeasure σ₀ hcont (ψw - I • ψ)).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψw + I • ψ)).real s : ℝ) : ℂ) = 4 * ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by exact_mod_cast hIm_s
  linear_combination (1 / 4 : ℂ) * hRe_c + (I / 4 : ℂ) * hIm_c

private lemma iso2SnagProj_inter {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    iso2SnagProj σ₀ hcont (s ∩ t) = iso2SnagProj σ₀ hcont s ∘L iso2SnagProj σ₀ hcont t := by
  refine clm_eq_of_inner_self fun ψ => ?_; let φ := iso2SnagProj σ₀ hcont t ψ
  have hcomm_inner (w : ℂ) : ⟪φ, σ₀ (iso2Trans w) ψ⟫_ℂ = ⟪ψ, σ₀ (iso2Trans w) φ⟫_ℂ := by
    dsimp [φ]; rw [← ContinuousLinearMap.adjoint_inner_right, iso2SnagProj_selfAdj]
    exact congr_arg (fun v : K => ⟪ψ, v⟫_ℂ) (congr_arg (fun L : K →L[ℂ] K => L ψ) (iso2SnagProj_comm_trans σ₀ hcont t w))
  have hI_eq : iso2DiagMeasure σ₀ hcont (ψ + I • φ) = iso2DiagMeasure σ₀ hcont (ψ - I • φ) :=
    measure_eq_of_complexFourier_eq fun w => by
      rw [← iso2DiagMeasure_fourier σ₀ hcont _ w, ← iso2DiagMeasure_fourier σ₀ hcont _ w]
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, hcomm_inner w]; ring
  have hR_eq : iso2DiagMeasure σ₀ hcont (ψ + φ) =
      iso2DiagMeasure σ₀ hcont (ψ - φ) + (4 : ℝ≥0∞) • (iso2DiagMeasure σ₀ hcont ψ).restrict t := by
    have : IsFiniteMeasure ((4 : ℝ≥0∞) • (iso2DiagMeasure σ₀ hcont ψ).restrict t) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    refine measure_eq_of_complexFourier_eq fun w => ?_
    rw [integral_add_measure (integrable_cexp_complex w _) ((integrable_cexp_complex w _).smul_measure (by simp)),
      integral_smul_measure]; simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [← iso2DiagMeasure_fourier σ₀ hcont (ψ + φ) w, ← iso2DiagMeasure_fourier σ₀ hcont (ψ - φ) w,
      ← inner_trans_iso2SnagProj_self σ₀ hcont w ht ψ]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hcomm_inner w]
    change _ = _ + 4 * ⟪ψ, σ₀ (iso2Trans w) φ⟫_ℂ; ring
  change ⟪ψ, iso2SnagProj σ₀ hcont (s ∩ t) ψ⟫_ℂ = ⟪ψ, iso2SnagProj σ₀ hcont s φ⟫_ℂ
  rw [inner_iso2SnagProj_self, inner_iso2SnagProj]; dsimp only [iso2PolarForm]
  rw [hI_eq, sub_self, mul_zero, sub_zero, hR_eq]
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas : (iso2DiagMeasure σ₀ hcont (ψ - φ) + (4 : ℝ≥0∞) • (iso2DiagMeasure σ₀ hcont ψ).restrict t).real s =
      (iso2DiagMeasure σ₀ hcont (ψ - φ)).real s + 4 * (iso2DiagMeasure σ₀ hcont ψ).real (s ∩ t) := by
    simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
      Measure.restrict_apply hs, ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [hmeas]; push_cast; ring

/-- **SNAG Existence for `ISO(2)`:** The unique `Circle`-covariant Borel translation PVM on `ℂ`
attached to any unitary `ISO(2)` representation with strongly continuous translations. -/
def iso2TransPVM : CovariantISO2PVM σ₀ :=
  let base : ComplexPVM K :=
    { E := iso2SnagProj σ₀ hcont
      idem := fun {s} hs => by rw [← iso2SnagProj_inter σ₀ hcont hs hs, Set.inter_self]
      selfAdj := fun {s} _ => iso2SnagProj_selfAdj σ₀ hcont s
      univ := clm_eq_of_inner_self fun ψ => by
        rw [inner_iso2SnagProj_self, iso2DiagMeasure_univ_real]; change _ = ⟪ψ, ψ⟫_ℂ
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      empty := clm_eq_of_inner_self fun ψ => by rw [inner_iso2SnagProj_self]; simp
      inter := fun hs ht => iso2SnagProj_inter σ₀ hcont hs ht
      sUnion_hasSum := fun f hm hd ψ => by
        let μ := iso2DiagMeasure σ₀ hcont ψ
        have hnorm {s : Set ℂ} (hs : MeasurableSet s) : ‖iso2SnagProj σ₀ hcont s ψ‖ ^ 2 = μ.real s := by
          have hidem : iso2SnagProj σ₀ hcont s ∘L iso2SnagProj σ₀ hcont s = iso2SnagProj σ₀ hcont s := by
            rw [← iso2SnagProj_inter σ₀ hcont hs hs, Set.inter_self]
          have hid : iso2SnagProj σ₀ hcont s ψ = iso2SnagProj σ₀ hcont s (iso2SnagProj σ₀ hcont s ψ) :=
            (congr_arg (fun L : K →L[ℂ] K => L ψ) hidem).symm
          have h1 : ⟪ψ, iso2SnagProj σ₀ hcont s ψ⟫_ℂ = ((‖iso2SnagProj σ₀ hcont s ψ‖ ^ 2 : ℝ) : ℂ) := by
            conv_lhs => rw [hid]
            rw [← ContinuousLinearMap.adjoint_inner_left, iso2SnagProj_selfAdj, inner_self_eq_norm_sq_to_K]; norm_cast
          exact_mod_cast h1.symm.trans (inner_iso2SnagProj_self σ₀ hcont s ψ)
        have horth (i j : ℕ) (hij : i ≠ j) : ⟪iso2SnagProj σ₀ hcont (f i) ψ, iso2SnagProj σ₀ hcont (f j) ψ⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, iso2SnagProj_selfAdj, ← ContinuousLinearMap.comp_apply,
            ← iso2SnagProj_inter σ₀ hcont (hm i) (hm j), (hd hij).inter_eq]
          have h0 : iso2SnagProj σ₀ hcont ∅ = 0 := clm_eq_of_inner_self fun x => by rw [inner_iso2SnagProj_self]; simp
          rw [h0]; simp
        have hsub_u (n : ℕ) : ⟪iso2SnagProj σ₀ hcont (f n) ψ, iso2SnagProj σ₀ hcont (⋃ k, f k) ψ⟫_ℂ =
            ((μ.real (f n) : ℝ) : ℂ) := by
          rw [← ContinuousLinearMap.adjoint_inner_right, iso2SnagProj_selfAdj, ← ContinuousLinearMap.comp_apply,
            ← iso2SnagProj_inter σ₀ hcont (hm n) (MeasurableSet.iUnion hm),
            Set.inter_eq_left.mpr (Set.subset_iUnion f n), inner_iso2SnagProj_self]
        have hhas_real : HasSum (fun n => μ.real (f n)) (μ.real (⋃ n, f n)) := by
          have htsum : μ (⋃ n, f n) = ∑' n, μ (f n) := measure_iUnion hd hm
          have hsum_nn : Summable fun n => μ.real (f n) := by
            refine ENNReal.summable_toReal ?_; rw [← htsum]; exact measure_ne_top μ _
          have hEq : ∑' n, μ.real (f n) = μ.real (⋃ n, f n) := by
            rw [Measure.real, htsum, ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ (f n))]; rfl
          exact hEq ▸ hsum_nn.hasSum
        change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, μ.real (f n)) atTop (𝓝 (μ.real (⋃ n, f n))) at hhas_real
        change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ) atTop (𝓝 (iso2SnagProj σ₀ hcont (⋃ n, f n) ψ))
        rw [Metric.tendsto_atTop] at hhas_real ⊢; intro ε hε
        obtain ⟨s₀, hs₀⟩ := hhas_real (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨s₀, fun s hs => ?_⟩; rw [dist_eq_norm]
        have hsq : ‖(∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ) - iso2SnagProj σ₀ hcont (⋃ n, f n) ψ‖ ^ 2 =
            μ.real (⋃ n, f n) - ∑ n ∈ s, μ.real (f n) := by
          have h1 : ⟪∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ, ∑ m ∈ s, iso2SnagProj σ₀ hcont (f m) ψ⟫_ℂ =
              ((∑ n ∈ s, μ.real (f n) : ℝ) : ℂ) := by
            rw [sum_inner, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n hn => ?_
            rw [inner_sum, Finset.sum_eq_single n (fun m _ hmn => horth n m hmn.symm) (fun h => absurd hn h),
              inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hnorm (hm n)]
          have h2 : ⟪∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ, iso2SnagProj σ₀ hcont (⋃ k, f k) ψ⟫_ℂ =
              ((∑ n ∈ s, μ.real (f n) : ℝ) : ℂ) := by
            rw [sum_inner, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun n _ => hsub_u n
          have h3 : ⟪iso2SnagProj σ₀ hcont (⋃ k, f k) ψ, ∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ⟫_ℂ =
              ((∑ n ∈ s, μ.real (f n) : ℝ) : ℂ) := by rw [← inner_conj_symm, h2, Complex.conj_ofReal]
          have h4 : ⟪iso2SnagProj σ₀ hcont (⋃ k, f k) ψ, iso2SnagProj σ₀ hcont (⋃ k, f k) ψ⟫_ℂ =
              ((μ.real (⋃ n, f n) : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hnorm (MeasurableSet.iUnion hm)]
          have hall : ⟪(∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ) - iso2SnagProj σ₀ hcont (⋃ k, f k) ψ,
              (∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ) - iso2SnagProj σ₀ hcont (⋃ k, f k) ψ⟫_ℂ =
              ((μ.real (⋃ n, f n) - ∑ n ∈ s, μ.real (f n) : ℝ) : ℂ) := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4, Complex.ofReal_sub]; ring
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hall
          exact Complex.ofReal_injective hall
        have hlt : |μ.real (⋃ n, f n) - ∑ n ∈ s, μ.real (f n)| < ε ^ 2 := by
          simpa only [Real.dist_eq, abs_sub_comm] using hs₀ s hs
        have hle : μ.real (⋃ n, f n) - ∑ n ∈ s, μ.real (f n) < ε ^ 2 := (le_abs_self _).trans_lt hlt
        nlinarith [norm_nonneg ((∑ n ∈ s, iso2SnagProj σ₀ hcont (f n) ψ) - iso2SnagProj σ₀ hcont (⋃ n, f n) ψ)] }
  have hspec (ψ : K) : base.spectralMeasure ψ = iso2DiagMeasure σ₀ hcont ψ := Measure.ext fun s hs => by
    rw [base.spectralMeasure_apply ψ hs]
    have hid : iso2SnagProj σ₀ hcont s ψ = iso2SnagProj σ₀ hcont s (iso2SnagProj σ₀ hcont s ψ) :=
      (congr_arg (fun L : K →L[ℂ] K => L ψ) (base.idem hs)).symm
    have hnorm : ‖iso2SnagProj σ₀ hcont s ψ‖ ^ 2 = (iso2DiagMeasure σ₀ hcont ψ).real s := by
      have h1 : ⟪ψ, iso2SnagProj σ₀ hcont s ψ⟫_ℂ = ((‖iso2SnagProj σ₀ hcont s ψ‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hid]
        rw [← ContinuousLinearMap.adjoint_inner_left, iso2SnagProj_selfAdj, inner_self_eq_norm_sq_to_K]; norm_cast
      exact_mod_cast h1.symm.trans (inner_iso2SnagProj_self σ₀ hcont s ψ)
    rw [show base.E s ψ = iso2SnagProj σ₀ hcont s ψ from rfl, hnorm, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  { toComplexPVM := base
    comm_trans := fun {_} _ w => iso2SnagProj_comm_trans σ₀ hcont _ w
    covariant := fun u {_} hs => iso2SnagProj_covariant σ₀ hcont u hs
    trans_spectral := fun w ψ => by rw [hspec ψ]; exact iso2DiagMeasure_fourier σ₀ hcont ψ w }

lemma iso2TransPVM_spectralMeasure_eq (ψ : K) :
    (iso2TransPVM σ₀ hcont).spectralMeasure ψ = iso2DiagMeasure σ₀ hcont ψ :=
  measure_eq_of_complexFourier_eq fun w =>
    ((iso2TransPVM σ₀ hcont).trans_spectral w ψ).symm.trans (iso2DiagMeasure_fourier σ₀ hcont ψ w)

/-- Spectral set-integral identity for `iso2TransPVM`. -/
theorem inner_trans_iso2TransPVM_self (w : ℂ) {s : Set ℂ} (hs : MeasurableSet s) (ψ : K) :
    ⟪ψ, σ₀ (iso2Trans w) ((iso2TransPVM σ₀ hcont).E s ψ)⟫_ℂ =
      ∫ z in s, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂((iso2TransPVM σ₀ hcont).spectralMeasure ψ) := by
  rw [iso2TransPVM_spectralMeasure_eq]; exact inner_trans_iso2SnagProj_self σ₀ hcont w hs ψ

end ISO2SNAG

/-- **SNAG Uniqueness for `ISO(2)`:** Any two covariant `ISO(2)` translation PVMs for `σ₀` agree on
every Borel subset of `ℂ`. -/
theorem iso2TransPVM_unique {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K)} (Q₁ Q₂ : CovariantISO2PVM σ₀) {s : Set ℂ} (hs : MeasurableSet s) :
    Q₁.E s = Q₂.E s := by
  refine clm_eq_of_inner_self fun ψ => ?_
  have hmeas : Q₁.spectralMeasure ψ = Q₂.spectralMeasure ψ :=
    measure_eq_of_complexFourier_eq fun w => (Q₁.trans_spectral w ψ).symm.trans (Q₂.trans_spectral w ψ)
  have h1 := Q₁.spectralMeasure_apply ψ hs; have h2 := Q₂.spectralMeasure_apply ψ hs
  rw [hmeas] at h1
  have hsq : ‖Q₁.E s ψ‖ ^ 2 = ‖Q₂.E s ψ‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp (h1.symm.trans h2)
  rw [Q₁.inner_apply_self hs ψ, Q₂.inner_apply_self hs ψ, hsq]

/-! ### Section 3: `0-1` Ergodicity & Single-Radius Concentration -/

/-- If a covariant `ISO(2)` translation PVM concentrates at `{0}`, then all translations act trivially. -/
theorem iso2_trans_trivial_of_concentrated_at_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K)}
    (Q : CovariantISO2PVM σ₀) (h0 : Q.E {0} = 1) (w : ℂ) (ψ : K) : σ₀ (iso2Trans w) ψ = ψ := by
  have hae : ∀ᵐ z ∂(Q.spectralMeasure ψ), z = 0 := by
    rw [ae_iff, show {z : ℂ | ¬ z = 0} = ({0} : Set ℂ)ᶜ from rfl,
      Q.spectralMeasure_apply ψ (measurableSet_singleton 0).compl,
      pvmC_compl Q.toComplexPVM (measurableSet_singleton 0), h0, sub_self]; simp
  have hinner : ⟪ψ, σ₀ (iso2Trans w) ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Q.trans_spectral w ψ, integral_congr_ae (g := fun _ => (1 : ℂ)) (hae.mono fun z hz => by simp [hz]),
      integral_const, Complex.real_smul, mul_one, Measure.real, Q.spectralMeasure_univ ψ,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hzero : ⟪σ₀ (iso2Trans w) ψ - ψ, σ₀ (iso2Trans w) ψ - ψ⟫_ℂ = 0 := by
    have hconj : ⟪σ₀ (iso2Trans w) ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hinner, Complex.conj_ofReal]
    have hnorm : ⟪σ₀ (iso2Trans w) ψ, σ₀ (iso2Trans w) ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [(σ₀ (iso2Trans w)).inner_map_map, inner_self_eq_norm_sq_to_K]; norm_cast
    have hself : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm, hconj, hinner, hself]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- A subset of `ℂ` is rotation-invariant under the double-cover `U(1)` action `z ↦ u² z`. -/
def IsCircleSqInvariant (s : Set ℂ) : Prop := ∀ u : Circle, (fun z : ℂ => (u : ℂ) ^ 2 * z) '' s = s

lemma isCircleSqInvariant_norm_preimage (I : Set ℝ) : IsCircleSqInvariant ((fun z : ℂ => ‖z‖) ⁻¹' I) := fun u => by
  rw [rotZ_image_eq_preimage]; ext z; simp [Circle.norm_coe]

/-- **`0-1` Ergodicity for `ISO(2)`:** For an irreducible unitary `ISO(2)` representation, every
measurable rotation-invariant Borel set has spectral projection `0` or `1`. -/
theorem iso2TransPVM_zero_or_one_of_invariant {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hcont : ∀ ψ : K, Continuous fun w : ℂ => σ₀ (iso2Trans w) ψ) (hirr : IsUnitaryIrreducible σ₀)
    {s : Set ℂ} (hs : MeasurableSet s) (hinv : IsCircleSqInvariant s) :
    (iso2TransPVM σ₀ hcont).E s = 0 ∨ (iso2TransPVM σ₀ hcont).E s = 1 := by
  let Q := iso2TransPVM σ₀ hcont
  have hcomm (g : ISO2) : Q.E s ∘L (σ₀ g).toContinuousLinearMap = (σ₀ g).toContinuousLinearMap ∘L Q.E s := by
    have hrot (u : Circle) : (σ₀ (iso2Rot u)).toContinuousLinearMap ∘L Q.E s =
        Q.E s ∘L (σ₀ (iso2Rot u)).toContinuousLinearMap := by
      have hcov := Q.covariant u hs; rw [hinv u] at hcov
      refine ContinuousLinearMap.ext fun ψ => ?_
      have hid : σ₀ (iso2Rot u⁻¹) (σ₀ (iso2Rot u) ψ) = ψ := by
        rw [iso2_mul_apply, ← iso2Rot_mul, inv_mul_cancel]; exact congr_arg (fun L : K →ₗᵢ[ℂ] K => L ψ) (map_one σ₀)
      simpa [hid] using congr_arg (fun T : K →L[ℂ] K => T (σ₀ (iso2Rot u) ψ)) hcov
    rw [iso2_decomp g, map_mul]
    change Q.E s ∘L ((σ₀ (iso2Trans g.trans)).toContinuousLinearMap ∘L (σ₀ (iso2Rot g.angle)).toContinuousLinearMap) =
      ((σ₀ (iso2Trans g.trans)).toContinuousLinearMap ∘L (σ₀ (iso2Rot g.angle)).toContinuousLinearMap) ∘L Q.E s
    rw [← ContinuousLinearMap.comp_assoc, Q.comm_trans hs g.trans, ContinuousLinearMap.comp_assoc, ← hrot g.angle, ← ContinuousLinearMap.comp_assoc]
  have hmem (ψ : K) : ψ ∈ LinearMap.range (Q.E s).toLinearMap ↔ Q.E s ψ = ψ :=
    ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact congr_arg (fun T : K →L[ℂ] K => T x) (Q.idem hs), fun h => ⟨ψ, h⟩⟩
  have hcl : IsClosed (LinearMap.range (Q.E s).toLinearMap : Set K) := by
    rw [show (LinearMap.range (Q.E s).toLinearMap : Set K) = {ψ | Q.E s ψ = ψ} from Set.ext hmem]
    exact isClosed_eq (Q.E s).continuous continuous_id
  have hsub : ∀ g : ISO2, ∀ ψ ∈ LinearMap.range (Q.E s).toLinearMap, σ₀ g ψ ∈ LinearMap.range (Q.E s).toLinearMap :=
    fun g ψ hψ => (hmem _).mpr (by simpa [(hmem ψ).mp hψ] using congr_arg (fun T : K →L[ℂ] K => T ψ) (hcomm g))
  rcases hirr.2 (LinearMap.range (Q.E s).toLinearMap) hcl hsub with hbot | htop
  · left; exact ContinuousLinearMap.ext fun ψ => by simpa using (hbot ▸ ⟨ψ, rfl⟩ : Q.E s ψ ∈ (⊥ : Submodule ℂ K))
  · right; exact ContinuousLinearMap.ext fun ψ => by
      obtain ⟨x, rfl⟩ : ψ ∈ LinearMap.range (Q.E s).toLinearMap := htop ▸ trivial
      exact congr_arg (fun T : K →L[ℂ] K => T x) (Q.idem hs)

/-- **Single-Radius Concentration for Irreducible `ISO(2)` Representations:** For any topologically
irreducible unitary `ISO(2)` representation with strongly continuous translations, the translation
PVM concentrates on a unique circle `{z : ℂ | ‖z‖ = ρ}` (`0 ≤ ρ`). -/
theorem iso2TransPVM_unique_radius {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hcont : ∀ ψ : K, Continuous fun w : ℂ => σ₀ (iso2Trans w) ψ) (hirr : IsUnitaryIrreducible σ₀) :
    ∃! ρ : ℝ, 0 ≤ ρ ∧ (iso2TransPVM σ₀ hcont).E {z : ℂ | ‖z‖ = ρ} = 1 := by
  classical
  have : Nontrivial K := hirr.1
  let Q := iso2TransPVM σ₀ hcont
  have hone_ne : (1 : K →L[ℂ] K) ≠ 0 := fun h =>
    let ⟨x, hx⟩ := exists_ne (0 : K); hx (by simpa using congr_arg (fun T : K →L[ℂ] K => T x) h)
  have hpre_m (I : Set ℝ) (hI : MeasurableSet I) : MeasurableSet ((fun z : ℂ => ‖z‖) ⁻¹' I) :=
    continuous_norm.measurable hI
  have h01 (I : Set ℝ) (hI : MeasurableSet I) :=
    iso2TransPVM_zero_or_one_of_invariant σ₀ hcont hirr (hpre_m I hI) (isCircleSqInvariant_norm_preimage I)
  let B : ℕ → Set ℂ := fun k => (fun z : ℂ => ‖z‖) ⁻¹' Set.Ico (k : ℝ) (k + 1 : ℝ)
  have hBd : Pairwise (Disjoint on B) := fun i j hij => Set.disjoint_left.mpr fun z hi hj => by
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hi.2, hj.1, (show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt h)]
    · linarith [hj.2, hi.1, (show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt h)]
  have hBU : (⋃ k, B k) = Set.univ := Set.eq_univ_of_forall fun z =>
    Set.mem_iUnion.mpr ⟨⌊‖z‖⌋₊, Nat.floor_le (norm_nonneg z), Nat.lt_floor_add_one ‖z‖⟩
  have hk₀_ex : ∃ k : ℕ, Q.E (B k) ≠ 0 := by
    by_contra h; push Not at h
    exact hone_ne (Q.univ.symm.trans (hBU ▸ pvmC_iUnion_eq_zero Q.toComplexPVM (fun k => hpre_m _ measurableSet_Ico) hBd h))
  obtain ⟨k₀, hk₀_ne⟩ := hk₀_ex
  have hk₀_icc : Q.E ((fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (k₀ : ℝ) (k₀ + 1 : ℝ)) = 1 :=
    pvmC_mono_one Q.toComplexPVM (hpre_m _ measurableSet_Ico) (hpre_m _ measurableSet_Icc)
      (Set.preimage_mono Set.Ico_subset_Icc_self) ((h01 _ measurableSet_Ico).resolve_left hk₀_ne)
  let step : ℝ × ℝ → ℝ × ℝ := fun ab =>
    if Q.E ((fun z : ℂ => ‖z‖) ⁻¹' Set.Icc ab.1 ((ab.1 + ab.2) / 2)) = 1
    then (ab.1, (ab.1 + ab.2) / 2) else ((ab.1 + ab.2) / 2, ab.2)
  let a : ℕ → ℝ := fun n => (step^[n] ((k₀ : ℝ), (k₀ : ℝ) + 1)).1
  let b : ℕ → ℝ := fun n => (step^[n] ((k₀ : ℝ), (k₀ : ℝ) + 1)).2
  have hrec (n : ℕ) : a (n + 1) = (step (a n, b n)).1 ∧ b (n + 1) = (step (a n, b n)).2 := by
    simp [a, b, Function.iterate_succ_apply']
  have hinv_ab : ∀ n, a n ≤ b n ∧ b n - a n = 1 / 2 ^ n ∧ Q.E ((fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (a n) (b n)) = 1 := fun n => by
    induction n with
    | zero => exact ⟨by dsimp [a, b]; linarith, by dsimp [a, b]; ring, hk₀_icc⟩
    | succ n ih =>
      obtain ⟨hle, hlen, hE1⟩ := ih; set mid := (a n + b n) / 2
      by_cases hL : Q.E ((fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (a n) mid) = 1
      · rw [show a (n + 1) = a n by rw [(hrec n).1]; dsimp [step]; rw [if_pos hL],
            show b (n + 1) = mid by rw [(hrec n).2]; dsimp [step]; rw [if_pos hL]]
        exact ⟨by dsimp [mid]; linarith, by rw [show mid - a n = (b n - a n) / 2 by dsimp [mid]; ring, hlen]; ring, hL⟩
      · have hsplit : (fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (a n) (b n) =
            ((fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (a n) mid) ∪ ((fun z : ℂ => ‖z‖) ⁻¹' Set.Ioc mid (b n)) := Set.ext fun z => by
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ => if hm : ‖z‖ ≤ mid then Or.inl ⟨h1, hm⟩ else Or.inr ⟨lt_of_not_ge hm, h2⟩,
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.trans (by dsimp [mid]; linarith)⟩)
              (fun ⟨h1, h2⟩ => ⟨(by dsimp [mid]; linarith : a n ≤ mid).trans h1.le, h2⟩)⟩
        have hadd := pvmC_union_disjoint Q.toComplexPVM (hpre_m (Set.Icc (a n) mid) measurableSet_Icc)
          (hpre_m (Set.Ioc mid (b n)) measurableSet_Ioc) (Set.disjoint_left.mpr fun z h1 h2 => not_lt_of_ge h1.2 h2.1)
        rw [← hsplit, hE1, (h01 _ measurableSet_Icc).resolve_right hL, zero_add] at hadd
        have hR1 := pvmC_mono_one Q.toComplexPVM (hpre_m _ measurableSet_Ioc) (hpre_m _ measurableSet_Icc)
          (Set.preimage_mono Set.Ioc_subset_Icc_self) hadd.symm
        rw [show a (n + 1) = mid by rw [(hrec n).1]; dsimp [step]; rw [if_neg hL],
            show b (n + 1) = b n by rw [(hrec n).2]; dsimp [step]; rw [if_neg hL]]
        exact ⟨by dsimp [mid]; linarith, by rw [show b n - mid = (b n - a n) / 2 by dsimp [mid]; ring, hlen]; ring, hR1⟩
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n => by
    have := (hinv_ab n).1; rw [(hrec n).1]; dsimp [step]; split_ifs <;> linarith
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n => by
    have := (hinv_ab n).1; rw [(hrec n).2]; dsimp [step]; split_ifs <;> linarith
  let ρ : ℝ := ⨆ n, a n
  have hρ_mem (n : ℕ) : a n ≤ ρ ∧ ρ ≤ b n :=
    ⟨le_ciSup ⟨b 0, by rintro _ ⟨k, rfl⟩; exact (hinv_ab k).1.trans (hb_anti (Nat.zero_le k))⟩ n,
     ciSup_le fun m => (ha_mono (le_max_left m n)).trans ((hinv_ab (max m n)).1.trans (hb_anti (le_max_right m n)))⟩
  have hI_eq : (⋂ n, (fun z : ℂ => ‖z‖) ⁻¹' Set.Icc (a n) (b n)) = {z : ℂ | ‖z‖ = ρ} := Set.ext fun z =>
    ⟨fun hz => by
      by_contra hne; have hpos : 0 < |‖z‖ - ρ| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |‖z‖ - ρ|)
      have h2N : 1 / |‖z‖ - ρ| < (2 : ℝ) ^ N := hN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))
      have hsmall : 1 / (2 : ℝ) ^ N < |‖z‖ - ρ| := by rw [div_lt_iff₀ (by positivity)] at h2N ⊢; linarith
      have hzN := Set.mem_iInter.mp hz N
      have hdist : |‖z‖ - ρ| ≤ b N - a N := abs_le.mpr ⟨by linarith [hzN.1, (hρ_mem N).2], by linarith [hzN.2, (hρ_mem N).1]⟩
      linarith [(hinv_ab N).2.1],
     fun hz => Set.mem_iInter.mpr fun n => by show a n ≤ ‖z‖ ∧ ‖z‖ ≤ b n; rw [hz]; exact hρ_mem n⟩
  have hρ_E1 : Q.E {z : ℂ | ‖z‖ = ρ} = 1 :=
    hI_eq ▸ pvmC_iInter_antitone Q.toComplexPVM (fun n => hpre_m _ measurableSet_Icc)
      (fun m n hmn => Set.preimage_mono (Set.Icc_subset_Icc (ha_mono hmn) (hb_anti hmn))) (fun n => (hinv_ab n).2.2)
  refine ⟨ρ, ⟨(Nat.cast_nonneg k₀).trans (hρ_mem 0).1, hρ_E1⟩, fun ρ' ⟨_, hρ'1⟩ => ?_⟩
  by_contra hne
  exact hone_ne (hρ'1.symm.trans (pvmC_disjoint_zero Q.toComplexPVM (hpre_m {ρ} (measurableSet_singleton ρ))
    (hpre_m {ρ'} (measurableSet_singleton ρ')) (Set.disjoint_left.mpr fun z h1 h2 => hne (h2.symm.trans h1)) hρ_E1))

/-! ### Section 4: `U(1)` Fourier Weight Eigenvector Existence -/

private local instance fact_two_pi_pos_snag : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma continuous_iso2Rot : Continuous iso2Rot :=
  iso2Homeo.continuous.comp (continuous_id.prodMk continuous_const)

lemma continuous_iso2Trans_map : Continuous iso2Trans :=
  iso2Homeo.continuous.comp (continuous_const.prodMk continuous_id)

/-- **Fourier Eigenvector Existence:** Every strongly continuous unitary `ISO(2)` representation on
a nontrivial complex Hilbert space `K` admits a unit `U(1)` weight eigenvector `v₀` with
`σ₀ (iso2Rot u) v₀ = u^m • v₀` for some `m : ℤ`. -/
theorem exists_iso2Rot_eigenvector {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K]
    (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K)) (hrot : ∀ v : K, Continuous fun u : Circle => σ₀ (iso2Rot u) v) :
    ∃ (m : ℤ) (v₀ : K), ‖v₀‖ = 1 ∧ ∀ u : Circle, σ₀ (iso2Rot u) v₀ = ((u : ℂ) ^ m) • v₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  let f : AddCircle (2 * Real.pi) → ℂ := fun θ => ⟪v, σ₀ (iso2Rot (AddCircle.toCircle θ)) v⟫_ℂ
  have hf_cont : Continuous f := continuous_const.inner ((hrot v).comp AddCircle.continuous_toCircle)
  have hf_mem : MemLp f 2 CircleHaar :=
    MemLp.of_bound hf_cont.aestronglyMeasurable (‖v‖ ^ 2) (ae_of_all _ fun θ => by
      have hle : ‖⟪v, σ₀ (iso2Rot (AddCircle.toCircle θ)) v⟫_ℂ‖ ≤ ‖v‖ * ‖σ₀ (iso2Rot (AddCircle.toCircle θ)) v‖ :=
        norm_inner_le_norm _ _
      simpa [f, (σ₀ _).norm_map, sq] using hle)
  let fLp : ContinuousSpinFiber := hf_mem.toLp f
  have hfLp_ne : fLp ≠ 0 := by
    intro h0
    have hae : f =ᵐ[CircleHaar] fun _ => (0 : ℂ) := by
      filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 CircleHaar] with θ h1 h2
      have hf0 : fLp θ = (0 : ContinuousSpinFiber) θ :=
        congr_fun (congr_arg (fun x : ContinuousSpinFiber => (x : AddCircle (2 * Real.pi) → ℂ)) h0) θ
      exact h1.symm.trans (hf0.trans h2)
    have hval := congr_fun ((hf_cont.ae_eq_iff_eq CircleHaar continuous_const).mp hae) 0
    have hf0 : f 0 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [f]; rw [AddCircle.toCircle_zero, show iso2Rot 1 = 1 from rfl, map_one]
      change ⟪v, v⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hf0] at hval
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hval)))
  let B := @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩
  obtain ⟨m, hm_ne⟩ : ∃ m : ℤ, B.repr fLp m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hfLp_ne ((HilbertBasis.hasSum_repr B fLp).unique
      (by simp [hall, hasSum_zero] : HasSum (fun n : ℤ => B.repr fLp n • B n) 0))
  have hpow_c (k : ℤ) : Continuous fun u : Circle => (u : ℂ) ^ k :=
    continuous_subtype_val.zpow₀ k fun u => Or.inl (Circle.coe_ne_zero u)
  let g : Circle → K := fun u => ((u : ℂ) ^ (-m)) • σ₀ (iso2Rot u) v
  have hg_int : Integrable g circleHaar :=
    ((hpow_c (-m)).smul (hrot v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let w₀ : K := ∫ u : Circle, g u ∂circleHaar
  have hw₀_inner : ⟪v, w₀⟫_ℂ = B.repr fLp m := by
    have hcomm := (innerSL ℂ v).integral_comp_comm hg_int
    change ∫ u : Circle, ⟪v, g u⟫_ℂ ∂circleHaar = ⟪v, w₀⟫_ℂ at hcomm
    rw [← hcomm, circleHaar, integral_map AddCircle.continuous_toCircle.measurable.aemeasurable
      ((continuous_const.inner ((hpow_c (-m)).smul (hrot v))).aestronglyMeasurable),
      HilbertBasis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 m, hf_mem.coeFn_toLp] with θ h1 h2
    change ⟪v, ((AddCircle.toCircle θ : ℂ) ^ (-m)) • σ₀ (iso2Rot (AddCircle.toCircle θ)) v⟫_ℂ = ⟪B m θ, fLp θ⟫_ℂ
    rw [show B m = fourierLp (T := 2 * Real.pi) 2 m from by simp [B], h1, h2, inner_smul_right,
      RCLike.inner_apply, mul_comm (f θ), fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
      map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hm_ne (by rw [← hw₀_inner, h0, inner_zero_right])
  have hw₀_rot (u₀ : Circle) : σ₀ (iso2Rot u₀) w₀ = ((u₀ : ℂ) ^ m) • w₀ := by
    have hcomm := (σ₀ (iso2Rot u₀)).toContinuousLinearMap.integral_comp_comm hg_int
    change ∫ u : Circle, σ₀ (iso2Rot u₀) (g u) ∂circleHaar = σ₀ (iso2Rot u₀) w₀ at hcomm
    rw [← hcomm, ← integral_smul]
    have hshift := integral_mul_left_eq_self (μ := circleHaar)
      (fun u : Circle => ((u₀⁻¹ * u : Circle) : ℂ) ^ (-m) • σ₀ (iso2Rot u) v) u₀
    have hL : (∫ u : Circle, σ₀ (iso2Rot u₀) (g u) ∂circleHaar) =
        ∫ u : Circle, ((u₀⁻¹ * (u₀ * u) : Circle) : ℂ) ^ (-m) • σ₀ (iso2Rot (u₀ * u)) v ∂circleHaar :=
      integral_congr_ae (ae_of_all _ fun u => by
        dsimp only [g]; rw [map_smul, inv_mul_cancel_left, iso2_mul_apply, ← iso2Rot_mul])
    rw [hL, hshift]
    refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only [g]
    rw [Circle.coe_mul, mul_zpow, Circle.coe_inv, inv_zpow, zpow_neg, inv_inv, mul_smul]
  have hn_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  refine ⟨m, ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀, ?_, fun u => by rw [map_smul, hw₀_rot u, smul_comm]⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']

end
end EverythingIsALie.Spacetime.Wigner