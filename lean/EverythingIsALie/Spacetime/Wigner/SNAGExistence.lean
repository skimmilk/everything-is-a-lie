/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.SNAGPolarization
import EverythingIsALie.Spacetime.Wigner.L2StrongContinuity

/-!
# SNAG Existence and Uniqueness of Covariant Momentum PVMs on `ℝ^{1,3}`

Completing the Stone–Naimark–Ambrose–Godement (SNAG) theorem for strongly continuous unitary
representations `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` on any complex Hilbert space `H`:

1. **Signed-density spectral identity (`inner_trans_snagProj_self`):** Using Fourier uniqueness
   on the positive/negative parts of `cos (minkDot a p)` and `sin (minkDot a p)`, we prove
   `⟪ψ, U (poincareTrans a) (snagProj U hcont s ψ)⟫_ℂ = ∫ p in s, exp (I * minkDot a p) ∂μ_ψ`.
2. **Multiplicativity, idempotence & countable additivity:** Polarization of the spectral
   identity yields `snagProj (s ∩ t) = snagProj s ∘L snagProj t`, idempotence, and strong
   countable additivity (`sUnion_hasSum`) from countable additivity of `μ_ψ`.
3. **Existence, uniqueness & concrete recovery:** We export `snagCovariantMomentumPVM`,
   `exists_covariantMomentumPVM`, `covariantMomentumPVM_unique`,
   `exists_unique_covariantMomentumPVM`, and verify that `snagCovariantMomentumPVM` recovers
   `wignerMassiveL2PVM` and `wignerMasslessL2PVM` on every Borel set.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology Function
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Signed-Density Fourier Uniqueness Helper -/

/-- If two finite Borel measures `ν₁, ν₂` on `Momentum` have difference of Minkowski Fourier
transforms equal to `4 ∫ f(p) exp(I * minkDot b p) ∂μ` for a continuous bounded `f : Momentum → ℝ`,
then `ν₁.real s - ν₂.real s = 4 ∫ p in s, f p ∂μ` on every measurable set `s`. -/
private lemma measureReal_sub_eq_four_mul_setIntegral
    {μ ν₁ ν₂ : Measure Momentum} [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f : Momentum → ℝ} (hfc : Continuous f) (hfbd : ∀ p, |f p| ≤ 1)
    (hfour : ∀ b : Momentum,
      (∫ p, Complex.exp (I * (minkDot b p : ℂ)) ∂ν₁) -
      (∫ p, Complex.exp (I * (minkDot b p : ℂ)) ∂ν₂) =
      4 * ∫ p, ((f p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ)) ∂μ)
    {s : Set Momentum} (hs : MeasurableSet s) :
    ν₁.real s - ν₂.real s = 4 * ∫ p in s, f p ∂μ := by
  let fp : Momentum → ℝ := fun p => max 0 (f p)
  let fn : Momentum → ℝ := fun p => max 0 (-f p)
  have hfp_c : Continuous fp := continuous_const.max hfc
  have hfn_c : Continuous fn := continuous_const.max hfc.neg
  have hfp_nn (p : Momentum) : 0 ≤ fp p := le_max_left _ _
  have hfn_nn (p : Momentum) : 0 ≤ fn p := le_max_left _ _
  have hfp_le (p : Momentum) : fp p ≤ 1 := max_le zero_le_one (abs_le.mp (hfbd p)).2
  have hfn_le (p : Momentum) : fn p ≤ 1 := max_le zero_le_one (by linarith [(abs_le.mp (hfbd p)).1])
  have hsplit (p : Momentum) : f p = fp p - fn p := by
    dsimp only [fp, fn]
    rcases le_total 0 (f p) with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have hfin_wd {g : Momentum → ℝ} (hgc : Continuous g) (hgbd : ∀ p, g p ≤ 1) :
      IsFiniteMeasure (μ.withDensity fun p => ENNReal.ofReal (g p)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (hgbd p)).trans_lt ?_
    simp [measure_lt_top]⟩
  have : IsFiniteMeasure (μ.withDensity fun p => ENNReal.ofReal (fp p)) := hfin_wd hfp_c hfp_le
  have : IsFiniteMeasure (μ.withDensity fun p => ENNReal.ofReal (fn p)) := hfin_wd hfn_c hfn_le
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun p => ENNReal.ofReal (fp p))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun p => ENNReal.ofReal (fn p))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hwd_four {g : Momentum → ℝ} (hgc : Continuous g) (hgnn : ∀ p, 0 ≤ g p) (b : Momentum) :
      ∫ p, Complex.exp (I * (minkDot b p : ℂ)) ∂(μ.withDensity fun p => ENNReal.ofReal (g p)) =
      ∫ p, ((g p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ)) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hgnn p), Complex.real_smul]
  have hint_g {g : Momentum → ℝ} (hgc : Continuous g) (hgnn : ∀ p, 0 ≤ g p) (hgbd : ∀ p, g p ≤ 1) :
      Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hgc.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hgnn p)]; exact hgbd p)
  have hint_mul {g : Momentum → ℝ} (hgc : Continuous g) (hgnn : ∀ p, 0 ≤ g p)
      (hgbd : ∀ p, g p ≤ 1) (b : Momentum) :
      Integrable (fun p : Momentum => ((g p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (by have := continuous_cexp_minkDot b; fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hgnn p)]
    exact hgbd p
  have hmeas_eq :
      ν₁ + (4 : ℝ≥0∞) • (μ.withDensity fun p => ENNReal.ofReal (fn p)) =
      ν₂ + (4 : ℝ≥0∞) • (μ.withDensity fun p => ENNReal.ofReal (fp p)) := by
    refine measure_eq_of_minkFourier_eq fun b => ?_
    rw [integral_add_measure (integrable_cexp_minkDot b _)
        ((integrable_cexp_minkDot b _).smul_measure (by simp)),
      integral_add_measure (integrable_cexp_minkDot b _)
        ((integrable_cexp_minkDot b _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [hwd_four hfn_c hfn_nn b, hwd_four hfp_c hfp_nn b]
    have hsp : ∫ p, ((f p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ)) ∂μ =
        (∫ p, ((fp p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ)) ∂μ) -
        (∫ p, ((fn p : ℝ) : ℂ) * Complex.exp (I * (minkDot b p : ℂ)) ∂μ) := by
      rw [← integral_sub (hint_mul hfp_c hfp_nn hfp_le b) (hint_mul hfn_c hfn_nn hfn_le b)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only; rw [hsplit p, Complex.ofReal_sub]; ring
    have hf' := hfour b
    rw [hsp] at hf'
    push_cast
    linear_combination hf'
  have hwd_eval {g : Momentum → ℝ} (hgc : Continuous g) (hgnn : ∀ p, 0 ≤ g p) (hgbd : ∀ p, g p ≤ 1) :
      (μ.withDensity fun p => ENNReal.ofReal (g p)).real s = ∫ p in s, g p ∂μ := by
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal (hint_g hgc hgnn hgbd).integrableOn
        (ae_of_all _ fun p => hgnn p),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun p _ => hgnn p)]
  have hm := congr_arg (fun ν : Measure Momentum => ν.real s) hmeas_eq
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
  have h1 := hwd_eval hfp_c hfp_nn hfp_le
  have h2 := hwd_eval hfn_c hfn_nn hfn_le
  have hsub : ∫ p in s, f p ∂μ = (∫ p in s, fp p ∂μ) - (∫ p in s, fn p ∂μ) := by
    rw [← integral_sub (hint_g hfp_c hfp_nn hfp_le).integrableOn
      (hint_g hfn_c hfn_nn hfn_le).integrableOn]
    exact setIntegral_congr_fun hs fun p _ => hsplit p
  simp only [Measure.real] at h1 h2 ⊢
  linarith

section SNAGExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
variable (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
include hcont

/-! ### Section 2: Spectral Integral Identity, Multiplicativity & Countable Additivity -/

private lemma inner_trans_snagProj_self (a : Momentum) {s : Set Momentum} (hs : MeasurableSet s)
    (ψ : H) :
    ⟪ψ, U (poincareTrans a) (snagProj U hcont s ψ)⟫_ℂ =
      ∫ p in s, Complex.exp (I * (minkDot a p : ℂ)) ∂(snagDiagMeasure U hcont ψ) := by
  let μ := snagDiagMeasure U hcont ψ
  let ψa := U (poincareTrans (-a)) ψ
  have hL : ⟪ψ, U (poincareTrans a) (snagProj U hcont s ψ)⟫_ℂ = snagPolarForm U hcont s ψa ψ := by
    rw [unitary_inner_inv_left, poincareTrans_inv, inner_snagProj]
  rw [hL]
  have hmd_c : Continuous fun p : Momentum => minkDot a p := by unfold minkDot; fun_prop
  have hshift (b : Momentum) :
      ⟪ψa, U (poincareTrans b) ψ⟫_ℂ = ⟪ψ, U (poincareTrans (a + b)) ψ⟫_ℂ ∧
      ⟪ψ, U (poincareTrans b) ψa⟫_ℂ = ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ := by
    constructor
    · dsimp only [ψa]; rw [unitary_inner_inv_mul, poincareTrans_inv, neg_neg, poincareTrans_add]
    · dsimp only [ψa]
      have hm : U (poincareTrans b) (U (poincareTrans (-a)) ψ) = U (poincareTrans (b - a)) ψ := by
        have h1 : U (poincareTrans b) * U (poincareTrans (-a)) = U (poincareTrans (b - a)) := by
          rw [← map_mul, poincareTrans_add, sub_eq_add_neg]
        exact congr_arg (fun L : H →ₗᵢ[ℂ] H => L ψ) h1
      rw [hm]
  have hRe_s : (snagDiagMeasure U hcont (ψa + ψ)).real s -
      (snagDiagMeasure U hcont (ψa - ψ)).real s =
      4 * ∫ p in s, Real.cos (minkDot a p) ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral (by fun_prop)
      (fun p => Real.abs_cos_le_one _) (fun b => ?_) hs
    rw [← snagDiagMeasure_fourier U hcont (ψa + ψ) b, ← snagDiagMeasure_fourier U hcont (ψa - ψ) b]
    have h1 : ⟪ψa + ψ, U (poincareTrans b) (ψa + ψ)⟫_ℂ -
        ⟪ψa - ψ, U (poincareTrans b) (ψa - ψ)⟫_ℂ =
        2 * ⟪ψ, U (poincareTrans (a + b)) ψ⟫_ℂ + 2 * ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, snagDiagMeasure_fourier U hcont ψ (a + b), snagDiagMeasure_fourier U hcont ψ (b - a),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_minkDot (a + b) μ).const_mul 2)
        ((integrable_cexp_minkDot (b - a) μ).const_mul 2),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hab : minkDot (a + b) p = minkDot a p + minkDot b p := by unfold minkDot; simp; ring
    have hba : minkDot (b - a) p = minkDot b p - minkDot a p := by unfold minkDot; simp; ring
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub,
      Complex.exp_add, Complex.exp_sub, Complex.ofReal_cos, Complex.cos]
    have hne : Complex.exp (I * (minkDot a p : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_comm (minkDot a p : ℂ) I, mul_comm (-(minkDot a p : ℂ)) I, mul_neg, Complex.exp_neg]
    field_simp [hne]; ring
  have hIm_s : (snagDiagMeasure U hcont (ψa - I • ψ)).real s -
      (snagDiagMeasure U hcont (ψa + I • ψ)).real s =
      4 * ∫ p in s, Real.sin (minkDot a p) ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral (by fun_prop)
      (fun p => Real.abs_sin_le_one _) (fun b => ?_) hs
    rw [← snagDiagMeasure_fourier U hcont (ψa - I • ψ) b,
      ← snagDiagMeasure_fourier U hcont (ψa + I • ψ) b]
    have h1 : ⟪ψa - I • ψ, U (poincareTrans b) (ψa - I • ψ)⟫_ℂ -
        ⟪ψa + I • ψ, U (poincareTrans b) (ψa + I • ψ)⟫_ℂ =
        (-2 * I) * ⟪ψ, U (poincareTrans (a + b)) ψ⟫_ℂ +
          (2 * I) * ⟪ψ, U (poincareTrans (b - a)) ψ⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, snagDiagMeasure_fourier U hcont ψ (a + b), snagDiagMeasure_fourier U hcont ψ (b - a),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_minkDot (a + b) μ).const_mul (-2 * I))
        ((integrable_cexp_minkDot (b - a) μ).const_mul (2 * I)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hab : minkDot (a + b) p = minkDot a p + minkDot b p := by unfold minkDot; simp; ring
    have hba : minkDot (b - a) p = minkDot b p - minkDot a p := by unfold minkDot; simp; ring
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub,
      Complex.exp_add, Complex.exp_sub, Complex.ofReal_sin, Complex.sin]
    have hne : Complex.exp (I * (minkDot a p : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_comm (minkDot a p : ℂ) I, mul_comm (-(minkDot a p : ℂ)) I, mul_neg, Complex.exp_neg]
    field_simp [hne, Complex.I_ne_zero]; ring
  have hexp_s : ∫ p in s, Complex.exp (I * (minkDot a p : ℂ)) ∂μ =
      ((∫ p in s, Real.cos (minkDot a p) ∂μ : ℝ) : ℂ) +
        I * ((∫ p in s, Real.sin (minkDot a p) ∂μ : ℝ) : ℂ) := by
    have hint_c : IntegrableOn (fun p : Momentum => Real.cos (minkDot a p)) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).integrableOn
    have hint_s : IntegrableOn (fun p : Momentum => Real.sin (minkDot a p)) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrableOn
    have hc_eq : ((∫ p in s, Real.cos (minkDot a p) ∂μ : ℝ) : ℂ) =
        ∫ p in s, ((Real.cos (minkDot a p) : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hint_c).symm
    have hs_eq : ((∫ p in s, Real.sin (minkDot a p) ∂μ : ℝ) : ℂ) =
        ∫ p in s, ((Real.sin (minkDot a p) : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hint_s).symm
    have hint_cC : Integrable (fun p : Momentum => ((Real.cos (minkDot a p) : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hint_c
    have hint_sC : Integrable (fun p : Momentum => ((Real.sin (minkDot a p) : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hint_s
    rw [hc_eq, hs_eq, ← integral_const_mul, ← integral_add hint_cC (hint_sC.const_mul I)]
    refine setIntegral_congr_fun hs fun p _ => ?_
    rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [hexp_s]
  dsimp only [snagPolarForm]
  have hRe_c : (((snagDiagMeasure U hcont (ψa + ψ)).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψa - ψ)).real s : ℝ) : ℂ) =
      4 * ((∫ p in s, Real.cos (minkDot a p) ∂μ : ℝ) : ℂ) := by exact_mod_cast hRe_s
  have hIm_c : (((snagDiagMeasure U hcont (ψa - I • ψ)).real s : ℝ) : ℂ) -
      (((snagDiagMeasure U hcont (ψa + I • ψ)).real s : ℝ) : ℂ) =
      4 * ((∫ p in s, Real.sin (minkDot a p) ∂μ : ℝ) : ℂ) := by exact_mod_cast hIm_s
  linear_combination (1 / 4 : ℂ) * hRe_c + (I / 4 : ℂ) * hIm_c

private lemma snagProj_inter {s t : Set Momentum} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    snagProj U hcont (s ∩ t) = snagProj U hcont s ∘L snagProj U hcont t := by
  refine clm_eq_of_inner_self fun ψ => ?_
  let φ := snagProj U hcont t ψ
  have hcomm_inner (a : Momentum) :
      ⟪φ, U (poincareTrans a) ψ⟫_ℂ = ⟪ψ, U (poincareTrans a) φ⟫_ℂ := by
    dsimp only [φ]
    rw [← ContinuousLinearMap.adjoint_inner_right, snagProj_selfAdj]
    exact congr_arg (fun v : H => ⟪ψ, v⟫_ℂ)
      (congr_arg (fun L : H →L[ℂ] H => L ψ) (snagProj_comm_trans U hcont t a))
  have hI_eq : snagDiagMeasure U hcont (ψ + I • φ) = snagDiagMeasure U hcont (ψ - I • φ) := by
    refine measure_eq_of_minkFourier_eq fun a => ?_
    rw [← snagDiagMeasure_fourier U hcont _ a, ← snagDiagMeasure_fourier U hcont _ a]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, hcomm_inner a]
    ring
  have hR_eq : snagDiagMeasure U hcont (ψ + φ) =
      snagDiagMeasure U hcont (ψ - φ) + (4 : ℝ≥0∞) • (snagDiagMeasure U hcont ψ).restrict t := by
    have : IsFiniteMeasure ((4 : ℝ≥0∞) • (snagDiagMeasure U hcont ψ).restrict t) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    refine measure_eq_of_minkFourier_eq fun a => ?_
    rw [integral_add_measure (integrable_cexp_minkDot a _)
        ((integrable_cexp_minkDot a _).smul_measure (by simp)),
      integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [← snagDiagMeasure_fourier U hcont (ψ + φ) a, ← snagDiagMeasure_fourier U hcont (ψ - φ) a,
      ← inner_trans_snagProj_self U hcont a ht ψ]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hcomm_inner a]
    change _ = _ + 4 * ⟪ψ, U (poincareTrans a) φ⟫_ℂ
    ring
  change ⟪ψ, snagProj U hcont (s ∩ t) ψ⟫_ℂ = ⟪ψ, snagProj U hcont s φ⟫_ℂ
  rw [inner_snagProj_self, inner_snagProj]
  dsimp only [snagPolarForm]
  rw [hI_eq, sub_self, mul_zero, sub_zero, hR_eq]
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas : (snagDiagMeasure U hcont (ψ - φ) +
      (4 : ℝ≥0∞) • (snagDiagMeasure U hcont ψ).restrict t).real s =
      (snagDiagMeasure U hcont (ψ - φ)).real s + 4 * (snagDiagMeasure U hcont ψ).real (s ∩ t) := by
    simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
      Measure.restrict_apply hs,
      ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [hmeas]; push_cast; ring

private lemma snagProj_idem {s : Set Momentum} (hs : MeasurableSet s) :
    snagProj U hcont s ∘L snagProj U hcont s = snagProj U hcont s := by
  rw [← snagProj_inter U hcont hs hs, Set.inter_self]

private lemma snagProj_norm_sq (s : Set Momentum) (hs : MeasurableSet s) (ψ : H) :
    ‖snagProj U hcont s ψ‖ ^ 2 = (snagDiagMeasure U hcont ψ).real s := by
  have h1 : ⟪ψ, snagProj U hcont s ψ⟫_ℂ = ((‖snagProj U hcont s ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hid : snagProj U hcont s ψ = snagProj U hcont s (snagProj U hcont s ψ) :=
      (congr_arg (fun L : H →L[ℂ] H => L ψ) (snagProj_idem U hcont hs)).symm
    conv_lhs => rw [hid]
    rw [← ContinuousLinearMap.adjoint_inner_left, snagProj_selfAdj, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 := inner_snagProj_self U hcont s ψ
  exact_mod_cast h1.symm.trans h2

private lemma snagProj_union_disjoint {s t : Set Momentum} (_hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) :
    snagProj U hcont (s ∪ t) = snagProj U hcont s + snagProj U hcont t :=
  clm_eq_of_inner_self fun ψ => by
    change ⟪ψ, snagProj U hcont (s ∪ t) ψ⟫_ℂ = ⟪ψ, snagProj U hcont s ψ + snagProj U hcont t ψ⟫_ℂ
    rw [inner_add_right, inner_snagProj_self, inner_snagProj_self,
      inner_snagProj_self, Measure.real, Measure.real, Measure.real, measure_union hd ht,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Complex.ofReal_add]

private lemma snagProj_sUnion_hasSum (f : ℕ → Set Momentum) (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Disjoint on f)) (ψ : H) :
    HasSum (fun n => snagProj U hcont (f n) ψ) (snagProj U hcont (⋃ n, f n) ψ) := by
  classical
  have hfin_sum (s : Finset ℕ) :
      ∑ n ∈ s, snagProj U hcont (f n) = snagProj U hcont (⋃ n ∈ s, f n) := by
    induction s using Finset.induction_on with
    | empty => simp [snagProj_empty]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert]
      exact (snagProj_union_disjoint U hcont (hm a)
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => hm n)
        (Set.disjoint_iUnion₂_right.mpr fun n hn => hd (fun heq => ha (heq ▸ hn)))).symm
  have hdiff (s : Finset ℕ) :
      snagProj U hcont (⋃ n, f n) - ∑ n ∈ s, snagProj U hcont (f n) =
      snagProj U hcont ((⋃ n, f n) \ ⋃ n ∈ s, f n) := by
    rw [hfin_sum s]
    have hsub : (⋃ n ∈ s, f n) ⊆ ⋃ n, f n := Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n
    have hms : MeasurableSet (⋃ n ∈ s, f n) :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => hm n
    have hU := snagProj_union_disjoint U hcont hms ((MeasurableSet.iUnion hm).diff hms)
      disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel hsub] at hU
    exact sub_eq_of_eq_add' hU
  have hsum_meas : HasSum (fun n => (snagDiagMeasure U hcont ψ).real (f n))
      ((snagDiagMeasure U hcont ψ).real (⋃ n, f n)) := by
    have hts : ∑' n, (snagDiagMeasure U hcont ψ) (f n) =
        (snagDiagMeasure U hcont ψ) (⋃ n, f n) := (measure_iUnion hd hm).symm
    have hs_enn : HasSum (fun n => (snagDiagMeasure U hcont ψ) (f n))
        ((snagDiagMeasure U hcont ψ) (⋃ n, f n)) := hts ▸ ENNReal.summable.hasSum
    exact ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hs_enn).congr fun s => by
      simp [Measure.real, ENNReal.toReal_sum fun n _ => measure_ne_top _ _]
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, (snagDiagMeasure U hcont ψ).real (f n))
    atTop (𝓝 ((snagDiagMeasure U hcont ψ).real (⋃ n, f n))) at hsum_meas
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, snagProj U hcont (f n) ψ)
    atTop (𝓝 (snagProj U hcont (⋃ n, f n) ψ))
  rw [Metric.tendsto_atTop] at hsum_meas ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := hsum_meas (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun s hs => ?_⟩
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hnorm_sq : ‖snagProj U hcont (⋃ n, f n) ψ - ∑ n ∈ s, snagProj U hcont (f n) ψ‖ ^ 2 =
      (snagDiagMeasure U hcont ψ).real (⋃ n, f n) -
        ∑ n ∈ s, (snagDiagMeasure U hcont ψ).real (f n) := by
    have h1 : snagProj U hcont (⋃ n, f n) ψ - ∑ n ∈ s, snagProj U hcont (f n) ψ =
        snagProj U hcont ((⋃ n, f n) \ ⋃ n ∈ s, f n) ψ := by
      have := congr_arg (fun L : H →L[ℂ] H => L ψ) (hdiff s)
      simpa using this
    have hsub : (⋃ n ∈ s, f n) ⊆ ⋃ n, f n := Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n
    have hms : MeasurableSet (⋃ n ∈ s, f n) :=
      MeasurableSet.biUnion (Finset.countable_toSet s) fun n _ => hm n
    rw [h1, snagProj_norm_sq U hcont ((⋃ n, f n) \ ⋃ n ∈ s, f n) ((MeasurableSet.iUnion hm).diff hms),
      measureReal_sdiff hsub hms, measureReal_biUnion_finset
        (fun i _ j _ hij => hd hij) (fun n _ => hm n)]
  have hlt := hs₀ s hs
  rw [Real.dist_eq, abs_lt] at hlt
  nlinarith [norm_nonneg (snagProj U hcont (⋃ n, f n) ψ - ∑ n ∈ s, snagProj U hcont (f n) ψ)]

/-! ### Section 3: SNAG Existence, Uniqueness & Concrete Wigner `L²` Verification -/

/-- **Explicit SNAG Covariant Momentum PVM:** Constructed from first principles for any unitary
Poincaré representation with strongly continuous spacetime translations. -/
def snagCovariantMomentumPVM : CovariantMomentumPVM U where
  E := snagProj U hcont
  idem := fun hs => snagProj_idem U hcont hs
  selfAdj := fun _ => snagProj_selfAdj U hcont _
  univ := snagProj_univ U hcont
  empty := snagProj_empty U hcont
  inter := fun hs ht => snagProj_inter U hcont hs ht
  sUnion_hasSum := fun f hm hd ψ => snagProj_sUnion_hasSum U hcont f hm hd ψ
  comm_trans := fun _ a => snagProj_comm_trans U hcont _ a
  covariant := fun A {_} hs => snagProj_covariant U hcont A hs
  trans_spectral := fun a ψ => by
    have hmeas_eq : (MomentumPVM.spectralMeasure
        { E := snagProj U hcont
          idem := fun hs => snagProj_idem U hcont hs
          selfAdj := fun _ => snagProj_selfAdj U hcont _
          univ := snagProj_univ U hcont
          empty := snagProj_empty U hcont
          inter := fun hs ht => snagProj_inter U hcont hs ht
          sUnion_hasSum := fun f hm hd ψ => snagProj_sUnion_hasSum U hcont f hm hd ψ } ψ) =
        snagDiagMeasure U hcont ψ := Measure.ext fun s hs => by
      rw [MomentumPVM.spectralMeasure_apply _ ψ hs, snagProj_norm_sq U hcont s hs ψ,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hmeas_eq]
    exact snagDiagMeasure_fourier U hcont ψ a

/-- **SNAG Existence Theorem:** Every unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`
whose translation subgroup is strongly continuous admits a covariant momentum PVM. -/
theorem exists_covariantMomentumPVM : Nonempty (CovariantMomentumPVM U) :=
  ⟨snagCovariantMomentumPVM U hcont⟩

end SNAGExistence

/-- **SNAG Uniqueness Theorem:** Any two covariant momentum PVMs for the same unitary Poincaré
representation `U` agree on every Borel subset of `Momentum`. -/
theorem covariantMomentumPVM_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : PoincareCover →* (H →ₗᵢ[ℂ] H)}
    (P₁ P₂ : CovariantMomentumPVM U) {s : Set Momentum} (hs : MeasurableSet s) :
    P₁.E s = P₂.E s :=
  clm_eq_of_inner_self fun ψ => by
    have hmeas : P₁.toMomentumPVM.spectralMeasure ψ = P₂.toMomentumPVM.spectralMeasure ψ :=
      measure_eq_of_minkFourier_eq fun a =>
        (P₁.trans_spectral a ψ).symm.trans (P₂.trans_spectral a ψ)
    rw [P₁.toMomentumPVM.inner_apply_self hs ψ, P₂.toMomentumPVM.inner_apply_self hs ψ]
    have hs_eq := congr_arg (fun μ : Measure Momentum => (μ s).toReal) hmeas
    rw [P₁.toMomentumPVM.spectralMeasure_apply ψ hs, P₂.toMomentumPVM.spectralMeasure_apply ψ hs,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hs_eq
    exact_mod_cast hs_eq

/-- **SNAG Existence and Uniqueness on `ℝ^{1,3}`:** Every unitary Poincaré representation with
strongly continuous translations admits a covariant momentum PVM, uniquely determined on all Borel
sets. -/
theorem exists_unique_covariantMomentumPVM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) :
    ∃ P : CovariantMomentumPVM U,
      ∀ P' : CovariantMomentumPVM U, ∀ {s : Set Momentum}, MeasurableSet s → P'.E s = P.E s :=
  ⟨snagCovariantMomentumPVM U hcont, fun P' {_} hs =>
    covariantMomentumPVM_unique P' (snagCovariantMomentumPVM U hcont) hs⟩

/-! ### Section 4: Concrete Recovery of Massive and Massless Wigner `L²` PVMs -/

/-- Sanity check: `snagCovariantMomentumPVM` applied to `wignerMassiveL2Rep hm n` agrees with
the explicit `L²` multiplication PVM `wignerMassiveL2PVM hm n` on every Borel set. -/
theorem snagCovariantMomentumPVM_massive_eq {m : ℝ} (hm : 0 < m) (n : ℕ)
    {s : Set Momentum} (hs : MeasurableSet s) :
    (snagCovariantMomentumPVM (wignerMassiveL2Rep hm n)
      (fun ψ => (wignerMassiveL2Rep_continuous hm n ψ).comp continuous_poincareTrans)).E s =
    (wignerMassiveL2PVM hm n).E s :=
  covariantMomentumPVM_unique _ (wignerMassiveL2PVM hm n) hs

/-- Sanity check: `snagCovariantMomentumPVM` applied to `wignerMasslessL2Rep k` agrees with
the explicit `L²` multiplication PVM `wignerMasslessL2PVM k` on every Borel set. -/
theorem snagCovariantMomentumPVM_massless_eq (k : ℤ)
    {s : Set Momentum} (hs : MeasurableSet s) :
    (snagCovariantMomentumPVM (wignerMasslessL2Rep k)
      (fun ψ => (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareTrans)).E s =
    (wignerMasslessL2PVM k).E s :=
  covariantMomentumPVM_unique _ (wignerMasslessL2PVM k) hs

end
end EverythingIsALie.Spacetime.Wigner