/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2Representations
import EverythingIsALie.Spacetime.Wigner.MasslessL2Representations
import EverythingIsALie.Spacetime.Wigner.L2StrongContinuity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Pairwise Unitary Inequivalence of Massive and Massless Wigner `L²` Representations

1. **Unitary Equivalence:** `MassiveEquiv`, `MasslessEquiv`, and `MassiveMasslessEquiv` intertwining `PoincareCover`.
2. **Gaussian Spectral Filter:** Mass uniqueness (`massive_l2_equiv_imp_mass_eq`) and massive–massless disjointness (`not_massive_massless_l2_equiv`).
3. **Fourier Intertwining & Spin Uniqueness:** Schwartz Fourier inversion and pointwise orthonormal frames (`massive_l2_equiv_imp_spin_eq`).
4. **Helicity Uniqueness:** Scalar multiplier extraction and right-Haar Fubini averaging on `SL(2, ℂ)` (`massless_l2_equiv_imp_helicity_eq`).
5. **Master Classification Uniqueness Theorem:** Combined uniqueness and positive non-vacuity checks.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-! ### Section 1: Unitary Equivalence of `PoincareCover` Representations -/

/-- Unitary equivalence of massive spin Wigner `L²` representations of `PoincareCover`. -/
structure MassiveEquiv (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (n₁ n₂ : ℕ) where
  toEquiv : WignerMassiveL2 m₁ n₁ ≃ₗᵢ[ℂ] WignerMassiveL2 m₂ n₂
  intertwine : ∀ g ψ, toEquiv (wignerMassiveL2Rep hm₁ n₁ g ψ) = wignerMassiveL2Rep hm₂ n₂ g (toEquiv ψ)

/-- Unitary equivalence of massless helicity Wigner `L²` representations of `PoincareCover`. -/
structure MasslessEquiv (k₁ k₂ : ℤ) where
  toEquiv : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2
  intertwine : ∀ g ψ, toEquiv (wignerMasslessL2Rep k₁ g ψ) = wignerMasslessL2Rep k₂ g (toEquiv ψ)

/-- Unitary equivalence between a massive spin and a massless helicity Wigner `L²` representation. -/
structure MassiveMasslessEquiv (m : ℝ) (hm : 0 < m) (n : ℕ) (k : ℤ) where
  toEquiv : WignerMassiveL2 m n ≃ₗᵢ[ℂ] WignerMasslessL2
  intertwine : ∀ g ψ, toEquiv (wignerMassiveL2Rep hm n g ψ) = wignerMasslessL2Rep k g (toEquiv ψ)

def MassiveEquiv.refl {m : ℝ} (hm : 0 < m) (n : ℕ) : MassiveEquiv m m hm hm n n := ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
def MassiveEquiv.symm {m₁ m₂ : ℝ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} {n₁ n₂ : ℕ} (e : MassiveEquiv m₁ m₂ hm₁ hm₂ n₁ n₂) : MassiveEquiv m₂ m₁ hm₂ hm₁ n₂ n₁ :=
  ⟨e.toEquiv.symm, fun g ψ => e.toEquiv.injective (by rw [e.toEquiv.apply_symm_apply, e.intertwine, e.toEquiv.apply_symm_apply])⟩
def MasslessEquiv.refl (k : ℤ) : MasslessEquiv k k := ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
def MasslessEquiv.symm {k₁ k₂ : ℤ} (e : MasslessEquiv k₁ k₂) : MasslessEquiv k₂ k₁ :=
  ⟨e.toEquiv.symm, fun g ψ => e.toEquiv.injective (by rw [e.toEquiv.apply_symm_apply, e.intertwine, e.toEquiv.apply_symm_apply])⟩
theorem massiveEquiv_nonempty {m : ℝ} (hm : 0 < m) (n : ℕ) : Nonempty (MassiveEquiv m m hm hm n n) := ⟨MassiveEquiv.refl hm n⟩
theorem masslessEquiv_nonempty (k : ℤ) : Nonempty (MasslessEquiv k k) := ⟨MasslessEquiv.refl k⟩

/-! ### Section 2: Gaussian Time-Translation Spectral Filter, Mass Uniqueness & Disjointness -/

private def timeTrans (t : ℝ) : Momentum := ![t, 0, 0, 0]
private lemma minkDot_timeTrans (t : ℝ) (p : Momentum) : minkDot (timeTrans t) p = t * p 0 := by simp [minkDot, timeTrans]
private lemma continuous_timeTrans : Continuous timeTrans :=
  continuous_pi fun μ => by fin_cases μ <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]
private lemma l2_norm_sq_eq_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} (ψ : Lp E 2 μ) : ‖ψ‖ ^ 2 = ∫ q, ‖ψ q‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ψ ψ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
private lemma l2_integrable_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} (ψ : Lp E 2 μ) : Integrable (fun q => ‖ψ q‖ ^ 2) μ := by
  simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
private lemma memLp_bounded_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (ψ : Lp E 2 μ) : MemLp (fun q => f q • ψ q) 2 μ := by
  refine ((Lp.memLp ψ).norm.const_mul C).mono' (hf_meas.smul (Lp.aestronglyMeasurable ψ)) ?_
  filter_upwards with q; rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC q) (norm_nonneg _)
private def gaussWeight (ω : (Fin 3 → ℝ) → ℝ) (ω₀ : ℝ) (q : Fin 3 → ℝ) : ℂ :=
  ((Real.sqrt Real.pi * Real.exp (-((ω q - ω₀) ^ 2 / 4)) : ℝ) : ℂ)
private lemma memLp_gaussWeight_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} {ω : (Fin 3 → ℝ) → ℝ} (hω : Continuous ω) (ω₀ : ℝ) (ψ : Lp E 2 μ) :
    MemLp (fun q => gaussWeight ω ω₀ q • ψ q) 2 μ := by
  have hcont : Continuous (gaussWeight ω ω₀) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp ((((hω.sub continuous_const).pow 2).div_const 4).neg)))
  exact memLp_bounded_smul hcont.aestronglyMeasurable (C := Real.sqrt Real.pi) (fun q => by
    simp only [gaussWeight, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) ψ

private lemma gaussFilter_eq_mulLp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {μ : Measure (Fin 3 → ℝ)} [SFinite μ]
    (T : ℝ → (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)) (ω : (Fin 3 → ℝ) → ℝ) (hω_cont : Continuous ω)
    (hT_cont : ∀ ψ, Continuous fun t => T t ψ)
    (hT_ae : ∀ t ψ, T t ψ =ᵐ[μ] fun q => Complex.exp (I * ((t * ω q : ℝ) : ℂ)) • ψ q) (ω₀ : ℝ) (ψ : Lp E 2 μ) :
    Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume ∧
    (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ ∂volume) =
      (memLp_gaussWeight_smul hω_cont ω₀ ψ).toLp _ := by
  have hc_cont : Continuous fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg).sub (continuous_const.mul Complex.continuous_ofReal))
  have hc_norm (t : ℝ) : ‖Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ))‖ = Real.exp (-t ^ 2) := by
    rw [Complex.norm_exp]; congr 1; simp [sq]
  have hint_fn : Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const ‖ψ‖).mono'
      (hc_cont.aestronglyMeasurable.smul (hT_cont ψ).aestronglyMeasurable) (ae_of_all _ fun t => by rw [norm_smul, hc_norm, (T t).norm_map]; simp)
  refine ⟨hint_fn, ext_inner_left ℂ fun φ => ?_⟩
  rw [← innerSL_apply_apply (𝕜 := ℂ) φ, ← (innerSL ℂ φ).integral_comp_comm hint_fn]; simp only [innerSL_apply_apply, inner_smul_right]
  have hinner_t (t : ℝ) : ⟪φ, T t ψ⟫_ℂ = ∫ q, Complex.exp (I * ((t * ω q : ℝ) : ℂ)) * ⟪φ q, ψ q⟫_ℂ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [hT_ae t ψ] with q hq; rw [hq, inner_smul_right]
  simp_rw [hinner_t, ← integral_const_mul]
  let G : ℝ → (Fin 3 → ℝ) → ℂ := fun t q => Complex.exp (I * (((ω q - ω₀ : ℝ) : ℂ)) * (t : ℂ)) * Complex.exp (-1 * (t : ℂ) ^ 2) * ⟪φ q, ψ q⟫_ℂ
  simp_rw [show ∀ (t : ℝ) q, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) *
      (Complex.exp (I * ((t * ω q : ℝ) : ℂ)) * ⟪φ q, ψ q⟫_ℂ) = G t q from fun t q => by
    dsimp only [G]; rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring]
  have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
    have h1 : Continuous fun p : ℝ × (Fin 3 → ℝ) => Complex.exp (I * (((ω p.2 - ω₀ : ℝ) : ℂ)) * (p.1 : ℂ)) * Complex.exp (-1 * (p.1 : ℂ) ^ 2) :=
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((hω_cont.comp continuous_snd).sub continuous_const))).mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2)))
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_prod (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm).mono'
      (h1.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) φ ψ).aestronglyMeasurable.comp_snd) (ae_of_all _ fun ⟨t, q⟩ => ?_)
    dsimp only [Function.uncurry, G]; rw [norm_mul, norm_mul,
      show ‖Complex.exp (I * (((ω q - ω₀ : ℝ) : ℂ)) * (t : ℂ))‖ = 1 by
        rw [show I * (((ω q - ω₀ : ℝ) : ℂ)) * (t : ℂ) = (((ω q - ω₀) * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I],
      one_mul, show ‖Complex.exp (-1 * (t : ℂ) ^ 2)‖ = Real.exp (-1 * t ^ 2) by rw [Complex.norm_exp]; congr 1; simp [sq]]
  rw [integral_integral_swap hG_int]; dsimp only [G]; simp_rw [integral_mul_const]; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [(memLp_gaussWeight_smul hω_cont ω₀ ψ).coeFn_toLp] with q hq
  rw [hq, inner_smul_right]; congr 1; rw [fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (((ω q - ω₀ : ℝ) : ℂ))]
  simp only [gaussWeight, div_one, mul_one]
  rw [show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
    show Complex.exp (-(((ω q - ω₀ : ℝ) : ℂ) ^ 2) / 4) = (Real.exp (-((ω q - ω₀) ^ 2 / 4)) : ℂ) by rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
  push_cast; rfl

private lemma not_intertwine_of_energy_gap
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {μ₁ μ₂ : Measure (Fin 3 → ℝ)} [SFinite μ₁] [SFinite μ₂]
    (T₁ : ℝ → (Lp E₁ 2 μ₁ →ₗᵢ[ℂ] Lp E₁ 2 μ₁)) (T₂ : ℝ → (Lp E₂ 2 μ₂ →ₗᵢ[ℂ] Lp E₂ 2 μ₂))
    (ω₁ ω₂ : (Fin 3 → ℝ) → ℝ) (hω₁ : Continuous ω₁) (hω₂ : Continuous ω₂)
    (hT₁_cont : ∀ ψ, Continuous fun t => T₁ t ψ) (hT₂_cont : ∀ ψ, Continuous fun t => T₂ t ψ)
    (hT₁_ae : ∀ t ψ, T₁ t ψ =ᵐ[μ₁] fun q => Complex.exp (I * ((t * ω₁ q : ℝ) : ℂ)) • ψ q)
    (hT₂_ae : ∀ t ψ, T₂ t ψ =ᵐ[μ₂] fun q => Complex.exp (I * ((t * ω₂ q : ℝ) : ℂ)) • ψ q)
    (U : Lp E₁ 2 μ₁ ≃ₗᵢ[ℂ] Lp E₂ 2 μ₂) (hU : ∀ t ψ, U (T₁ t ψ) = T₂ t (U ψ))
    (ω₀ a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (ψ : Lp E₁ 2 μ₁) (hψ_ne : ψ ≠ 0)
    (hsupp : ∀ᵐ q ∂μ₁, ψ q ≠ 0 → |ω₁ q - ω₀| ≤ a) (hgap : ∀ᵐ q ∂μ₂, b ≤ |ω₂ q - ω₀|) : False := by
  have hf₁ := gaussFilter_eq_mulLp T₁ ω₁ hω₁ hT₁_cont hT₁_ae ω₀ ψ
  have hf₂ := gaussFilter_eq_mulLp T₂ ω₂ hω₂ hT₂_cont hT₂_ae ω₀ (U ψ)
  have hU_filt : U (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T₁ t ψ ∂volume) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T₂ t (U ψ) ∂volume := by
    have hcomm := U.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hf₁.1
    change ∫ t : ℝ, U _ ∂volume = U (∫ t : ℝ, _ ∂volume) at hcomm
    rw [← hcomm]; exact integral_congr_ae (ae_of_all _ fun t => by simp [map_smul, hU t ψ])
  have hnorm_eq : ‖(memLp_gaussWeight_smul hω₁ ω₀ ψ).toLp _‖ ^ 2 = ‖(memLp_gaussWeight_smul hω₂ ω₀ (U ψ)).toLp _‖ ^ 2 := by
    rw [← hf₁.2, ← hf₂.2, ← hU_filt, U.norm_map]
  rw [l2_norm_sq_eq_int, l2_norm_sq_eq_int] at hnorm_eq
  have hgn (ω : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ‖gaussWeight ω ω₀ q‖ = Real.sqrt Real.pi * Real.exp (-((ω q - ω₀) ^ 2 / 4)) := by
    rw [gaussWeight, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  have hlow : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤ ∫ q, ‖((memLp_gaussWeight_smul hω₁ ω₀ ψ).toLp _) q‖ ^ 2 ∂μ₁ := by
    rw [l2_norm_sq_eq_int, ← integral_const_mul]
    refine integral_mono_ae ((l2_integrable_norm_sq ψ).const_mul _) (l2_integrable_norm_sq _) ?_
    filter_upwards [hsupp, (memLp_gaussWeight_smul hω₁ ω₀ ψ).coeFn_toLp] with q hq hto
    rw [hto, norm_smul, mul_pow (‖gaussWeight ω₁ ω₀ q‖)]; by_cases h0 : ψ q = 0
    · simp [h0]
    · have hle : (ω₁ q - ω₀) ^ 2 ≤ a ^ 2 := by rw [← sq_abs (ω₁ q - ω₀)]; exact pow_le_pow_left₀ (abs_nonneg _) (hq h0) 2
      rw [hgn]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hhigh : ∫ q, ‖((memLp_gaussWeight_smul hω₂ ω₀ (U ψ)).toLp _) q‖ ^ 2 ∂μ₂ ≤ (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖U ψ‖ ^ 2 := by
    rw [l2_norm_sq_eq_int, ← integral_const_mul]
    refine integral_mono_ae (l2_integrable_norm_sq _) ((l2_integrable_norm_sq (U ψ)).const_mul _) ?_
    filter_upwards [hgap, (memLp_gaussWeight_smul hω₂ ω₀ (U ψ)).coeFn_toLp] with q hq hto
    rw [hto, norm_smul, mul_pow (‖gaussWeight ω₂ ω₀ q‖), hgn]
    have hge : b ^ 2 ≤ (ω₂ q - ω₀) ^ 2 := by rw [← sq_abs (ω₂ q - ω₀)]; exact pow_le_pow_left₀ (by linarith) hq 2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hcmp : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤ (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 := by
    have := hlow.trans (hnorm_eq.le.trans hhigh); rwa [U.norm_map] at this
  have hsq_le := le_of_mul_le_mul_right hcmp (sq_pos_of_pos (norm_pos_iff.mpr hψ_ne))
  have hpos1 := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(a ^ 2 / 4)))
  have hpos2 := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(b ^ 2 / 4)))
  have hle1 : Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4)) ≤ Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4)) := by nlinarith
  have hba : b ^ 2 ≤ a ^ 2 := by linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_left hle1 (Real.sqrt_pos.mpr Real.pi_pos))]
  nlinarith

private lemma massive_timeTrans_ae {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ) (ψ : WignerMassiveL2 m n) :
    wignerMassiveL2Rep hm n (poincareTrans (timeTrans t)) ψ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * ((t * massShellEnergy m q : ℝ) : ℂ)) • ψ q := by
  filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans (timeTrans t)) ψ] with q hq
  change (wignerMassiveL2Op hm n (poincareTrans (timeTrans t)) ψ) q = _
  rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one, minkDot_timeTrans, massShellChart_zero]
private lemma massless_timeTrans_ae (k : ℤ) (t : ℝ) (ψ : WignerMasslessL2) :
    wignerMasslessL2Rep k (poincareTrans (timeTrans t)) ψ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * ((t * lightConeEnergy q : ℝ) : ℂ)) • ψ q := by
  filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans (timeTrans t)) ψ,
    show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
  change (wignerMasslessL2Op k (poincareTrans (timeTrans t)) ψ) q = _
  rw [hq]; simp [wignerMasslessMultiplier, poincareTrans, hq0, wignerPhaseCircle_one, minkDot_timeTrans, lightConeChart_zero]
private lemma indicator_memLp_of_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} [IsLocallyFiniteMeasure μ] (r : ℝ) (v : E) :
    MemLp ((Metric.ball (0 : Fin 3 → ℝ) r).indicator fun _ => v) 2 μ :=
  memLp_indicator_const 2 measurableSet_ball v
    (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) r).measure_lt_top).ne)
private lemma lorentzInvMeasure_ball_pos {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    0 < lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) r) := by
  rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
  have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
    Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  rw [hsupp, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 hr
private lemma lorentzNullMeasure_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < lorentzNullMeasure (Metric.ball (0 : Fin 3 → ℝ) r) := by
  rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr ?_
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Fin 3 → ℝ) r \ {0}) := by
    rw [measure_sdiff_null volume_singleton_zero]; exact Metric.measure_ball_pos volume 0 hr
  exact hpos.trans_le (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos hq.2)).ne', hq.1⟩)
private lemma indicator_toLp_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} {s : Set (Fin 3 → ℝ)} (hs : 0 < μ s) {v : E} (hv : v ≠ 0)
    (hmem : MemLp (s.indicator fun _ => v) 2 μ) : hmem.toLp _ ≠ 0 := fun h0 => by
  have hae : (s.indicator fun _ => v) =ᵐ[μ] 0 := by
    have h1 := hmem.coeFn_toLp; rw [h0] at h1; exact h1.symm.trans (Lp.coeFn_zero E 2 μ)
  exact hs.ne' (measure_mono_null (fun q hq => by simp [hq, hv]) hae)

private lemma ball_sum_sq_le {r : ℝ} (hr : 0 < r) {q : Fin 3 → ℝ} (hq : q ∈ Metric.ball 0 r) :
    ∑ i : Fin 3, q i ^ 2 ≤ 3 * r ^ 2 := by
  have hc (i : Fin 3) : q i ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using ((dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hq) i).le) 2
  rw [Fin.sum_univ_three]; linarith [hc 0, hc 1, hc 2]

/-- **Mass Uniqueness:** Unitarily equivalent massive Wigner `L²` representations have equal mass. -/
theorem massive_l2_equiv_imp_mass_eq {m₁ m₂ : ℝ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} {n₁ n₂ : ℕ}
    (e : MassiveEquiv m₁ m₂ hm₁ hm₂ n₁ n₂) : m₁ = m₂ := by
  have hnot_lt : ∀ {a b : ℝ} {ha : 0 < a} {hb : 0 < b} {k₁ k₂ : ℕ}, MassiveEquiv a b ha hb k₁ k₂ → a < b → False := by
    intro a b ha hb k₁ k₂ e' hab
    have : IsLocallyFiniteMeasure (lorentzInvMeasure a) := lorentzInvMeasure_isLocallyFinite ha
    set r : ℝ := Real.sqrt ((((a + b) / 2) ^ 2 - a ^ 2) / 3)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : 3 * r ^ 2 = ((a + b) / 2) ^ 2 - a ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; ring
    let v : SpinHilb k₁ := EuclideanSpace.single (0 : Fin (k₁ + 1)) (1 : ℂ)
    have hv : v ≠ 0 := fun h => by have := congr_fun (congr_arg WithLp.ofLp h) 0; simp [v] at this
    have hmem := indicator_memLp_of_ball (μ := lorentzInvMeasure a) r v
    refine not_intertwine_of_energy_gap
      (fun t => wignerMassiveL2Rep ha k₁ (poincareTrans (timeTrans t))) (fun t => wignerMassiveL2Rep hb k₂ (poincareTrans (timeTrans t)))
      (massShellEnergy a) (massShellEnergy b) (continuous_massShellEnergy a) (continuous_massShellEnergy b)
      (fun ψ => (wignerMassiveL2Rep_trans_continuous ha k₁ ψ).comp continuous_timeTrans)
      (fun ψ => (wignerMassiveL2Rep_trans_continuous hb k₂ ψ).comp continuous_timeTrans)
      (massive_timeTrans_ae ha k₁) (massive_timeTrans_ae hb k₂) e'.toEquiv (fun t ψ => e'.intertwine (poincareTrans (timeTrans t)) ψ)
      a ((b - a) / 2) (b - a) (by linarith) (by linarith) (hmem.toLp _) (indicator_toLp_ne_zero (lorentzInvMeasure_ball_pos ha hr_pos) hv hmem) ?_
      (ae_of_all _ fun q => by rw [abs_of_nonneg (by linarith [massShellEnergy_ge hb q])]; linarith [massShellEnergy_ge hb q])
    filter_upwards [hmem.coeFn_toLp] with q hq hne
    have hqB : q ∈ Metric.ball (0 : Fin 3 → ℝ) r := by by_contra hnot; rw [hq, Set.indicator_of_notMem hnot] at hne; exact hne rfl
    have hE_le : massShellEnergy a q ≤ (a + b) / 2 := by
      rw [massShellEnergy, ← Real.sqrt_sq (by linarith : 0 ≤ (a + b) / 2)]; exact Real.sqrt_le_sqrt (by linarith [ball_sum_sq_le hr_pos hqB])
    rw [abs_of_nonneg (sub_nonneg.mpr (massShellEnergy_ge ha q))]; linarith
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact (hnot_lt e hlt).elim
  · exact heq
  · exact (hnot_lt e.symm hgt).elim

/-- **Massive–Massless Disjointness:** No massive Wigner `L²` representation is unitarily equivalent to a massless one. -/
theorem not_massive_massless_l2_equiv {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    IsEmpty (MassiveMasslessEquiv m hm n k) := ⟨fun e => by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  have hr : 0 < m / 4 := by linarith
  have hmem := indicator_memLp_of_ball (μ := lorentzNullMeasure) (m / 4) (1 : ℂ)
  refine not_intertwine_of_energy_gap
    (fun t => wignerMasslessL2Rep k (poincareTrans (timeTrans t))) (fun t => wignerMassiveL2Rep hm n (poincareTrans (timeTrans t)))
    lightConeEnergy (massShellEnergy m) continuous_lightConeEnergy (continuous_massShellEnergy m)
    (fun ψ => (wignerMasslessL2Rep_trans_continuous k ψ).comp continuous_timeTrans)
    (fun ψ => (wignerMassiveL2Rep_trans_continuous hm n ψ).comp continuous_timeTrans)
    (massless_timeTrans_ae k) (massive_timeTrans_ae hm n)
    e.toEquiv.symm (fun t ψ => e.toEquiv.injective (by rw [e.toEquiv.apply_symm_apply, e.intertwine, e.toEquiv.apply_symm_apply]))
    0 (m / 2) m (by linarith) (by linarith) (hmem.toLp _) (indicator_toLp_ne_zero (lorentzNullMeasure_ball_pos hr) one_ne_zero hmem) ?_
    (ae_of_all _ fun q => by rw [sub_zero, abs_of_nonneg (massShellEnergy_pos hm q).le]; exact massShellEnergy_ge hm q)
  filter_upwards [hmem.coeFn_toLp] with q hq hne
  have hqB : q ∈ Metric.ball (0 : Fin 3 → ℝ) (m / 4) := by by_contra hnot; rw [hq, Set.indicator_of_notMem hnot] at hne; exact hne rfl
  rw [sub_zero, abs_of_nonneg (lightConeEnergy_nonneg q), lightConeEnergy, ← Real.sqrt_sq (by linarith : 0 ≤ m / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [ball_sum_sq_le hr hqB])⟩

/-! ### Section 3: Spatial-Translation Fourier Intertwining & Pointwise Inner-Product Preservation -/

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private def spatialTrans (x : Vec3) : Momentum := ![0, -(2 * Real.pi * x.ofLp 0), -(2 * Real.pi * x.ofLp 1), -(2 * Real.pi * x.ofLp 2)]
private lemma continuous_spatialTrans : Continuous spatialTrans := by
  have hc (i : Fin 3) : Continuous fun x : Vec3 => x.ofLp i := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ)
  exact continuous_pi fun μ => by
    fin_cases μ <;> [exact continuous_const; exact (continuous_const.mul (hc 0)).neg;
      exact (continuous_const.mul (hc 1)).neg; exact (continuous_const.mul (hc 2)).neg]
private lemma minkDot_spatialTrans (x : Vec3) (p : Momentum) :
    minkDot (spatialTrans x) p = 2 * Real.pi * ⟪x, WithLp.toLp 2 (fun i : Fin 3 => p i.succ)⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [minkDot, spatialTrans, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]; ring
private lemma massive_spatialTrans_ae {m : ℝ} (hm : 0 < m) (n : ℕ) (x : Vec3) (ψ : WignerMassiveL2 m n) :
    wignerMassiveL2Rep hm n (poincareTrans (spatialTrans x)) ψ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q := by
  filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans (spatialTrans x)) ψ] with q hq
  change (wignerMassiveL2Op hm n (poincareTrans (spatialTrans x)) ψ) q = _
  rw [hq]; simp only [wignerFiberUnitary, poincareTrans, inv_one, boostSpatial_one, id_eq, wignerRotSU2_one, map_one,
    LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap, LinearMap.smul_apply, minkDot_spatialTrans]
  rw [show (fun i : Fin 3 => (massShellChart hm q).1 i.succ) = q from funext (massShellChart_succ hm q), mul_comm I]; rfl
private lemma massless_spatialTrans_ae (k : ℤ) (x : Vec3) (ψ : WignerMasslessL2) :
    wignerMasslessL2Rep k (poincareTrans (spatialTrans x)) ψ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q := by
  filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans (spatialTrans x)) ψ,
    show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
  change (wignerMasslessL2Op k (poincareTrans (spatialTrans x)) ψ) q = _
  rw [hq]; simp only [wignerMasslessMultiplier, poincareTrans, hq0, ↓reduceDIte, inv_one, boostSpatialNull_one,
    id_eq, wignerPhaseCircle_one, _root_.one_zpow, Circle.coe_one, mul_one, smul_eq_mul, minkDot_spatialTrans]
  rw [show (fun i : Fin 3 => (lightConeChart q hq0).1 i.succ) = q from funext (lightConeChart_succ hq0), mul_comm I]
private def contDiffToSchwartz {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    SchwartzMap Vec3 ℂ :=
  let eL : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  ((hg_supp.comp_homeomorph eL.toHomeomorph).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hg_diff.comp eL.contDiff))
private lemma contDiffToSchwartz_apply {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g)
    (q : Fin 3 → ℝ) : contDiffToSchwartz hg_diff hg_supp (WithLp.toLp 2 q) = (g q : ℂ) := rfl

private lemma contDiff_mul_eq_bochner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {μ : Measure (Fin 3 → ℝ)} [SFinite μ]
    (T : Vec3 → (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)) (hT_cont : ∀ ψ, Continuous fun x => T x ψ)
    (hT_ae : ∀ x ψ, T x ψ =ᵐ[μ] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q)
    {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) (ψ : Lp E 2 μ) :
    let F : SchwartzMap Vec3 ℂ := 𝓕 (contDiffToSchwartz hg_diff hg_supp)
    ∃ (hmem : MemLp (fun q => (g q : ℂ) • ψ q) 2 μ),
      Integrable (fun x : Vec3 => F x • T x ψ) volume ∧ (∫ x : Vec3, F x • T x ψ ∂volume) = hmem.toLp _ := by
  intro F; obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_diff.continuous
  have hmem : MemLp (fun q => (g q : ℂ) • ψ q) 2 μ :=
    memLp_bounded_smul (Complex.continuous_ofReal.comp hg_diff.continuous).aestronglyMeasurable
      (C := M) (fun q => by simpa [Complex.norm_real] using hM q) ψ
  have hint : Integrable (fun x : Vec3 => F x • T x ψ) volume :=
    (F.integrable.norm.mul_const ‖ψ‖).mono' (F.continuous.aestronglyMeasurable.smul (hT_cont ψ).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul, (T x).norm_map])
  refine ⟨hmem, hint, ext_inner_left ℂ fun φ => ?_⟩
  rw [← innerSL_apply_apply (𝕜 := ℂ) φ, ← (innerSL ℂ φ).integral_comp_comm hint]; simp only [innerSL_apply_apply, inner_smul_right]
  have hinner_x (x : Vec3) : ⟪φ, T x ψ⟫_ℂ = ∫ q, Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * ⟪φ q, ψ q⟫_ℂ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [hT_ae x ψ] with q hq; rw [hq, inner_smul_right]
  simp_rw [hinner_x, ← integral_const_mul]
  let G : Vec3 → (Fin 3 → ℝ) → ℂ := fun x q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * F x * ⟪φ q, ψ q⟫_ℂ
  simp_rw [show ∀ x q, F x * (Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * ⟪φ q, ψ q⟫_ℂ) = G x q from fun _ _ => by dsimp [G]; ring]
  have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
    have h1 : Continuous fun p : Vec3 × (Fin 3 → ℝ) => Complex.exp (((2 * Real.pi * ⟪p.1, WithLp.toLp 2 p.2⟫_ℝ : ℝ) : ℂ) * I) * F p.1 :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_fst.inner ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp continuous_snd)))).mul
          continuous_const)).mul (F.continuous.comp continuous_fst)
    refine (F.integrable.norm.mul_prod (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm).mono'
      (h1.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) φ ψ).aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun ⟨x, q⟩ => by dsimp [Function.uncurry, G]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [integral_integral_swap hG_int]; dsimp only [G]; simp_rw [integral_mul_const]; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with q hq; rw [hq, inner_smul_right]; congr 1
  have hinv := congr_fun (congr_arg DFunLike.coe
    (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Vec3 ℂ) (contDiffToSchwartz hg_diff hg_supp))) (WithLp.toLp 2 q)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', contDiffToSchwartz_apply] at hinv
  simpa only [F, smul_eq_mul] using hinv

private lemma inner_ae_eq_of_intertwine_spatial
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ] [IsLocallyFiniteMeasure μ]
    (T₁ : Vec3 → (Lp E₁ 2 μ →ₗᵢ[ℂ] Lp E₁ 2 μ)) (T₂ : Vec3 → (Lp E₂ 2 μ →ₗᵢ[ℂ] Lp E₂ 2 μ))
    (hT₁_cont : ∀ ψ, Continuous fun x => T₁ x ψ) (hT₂_cont : ∀ ψ, Continuous fun x => T₂ x ψ)
    (hT₁_ae : ∀ x ψ, T₁ x ψ =ᵐ[μ] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q)
    (hT₂_ae : ∀ x ψ, T₂ x ψ =ᵐ[μ] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q)
    (U : Lp E₁ 2 μ ≃ₗᵢ[ℂ] Lp E₂ 2 μ) (hU : ∀ x ψ, U (T₁ x ψ) = T₂ x (U ψ)) (ψ₁ ψ₂ : Lp E₁ 2 μ) :
    ∀ᵐ q ∂μ, ⟪(U ψ₁) q, (U ψ₂) q⟫_ℂ = ⟪ψ₁ q, ψ₂ q⟫_ℂ := by
  refine ae_eq_of_integral_contDiff_smul_eq (L2.integrable_inner (𝕜 := ℂ) (U ψ₁) (U ψ₂)).locallyIntegrable
    (L2.integrable_inner (𝕜 := ℂ) ψ₁ ψ₂).locallyIntegrable fun g hg_diff hg_supp => ?_
  obtain ⟨hmem₁, hint₁, heq₁⟩ := contDiff_mul_eq_bochner T₁ hT₁_cont hT₁_ae hg_diff hg_supp ψ₁
  obtain ⟨hmem₂, _, heq₂⟩ := contDiff_mul_eq_bochner T₂ hT₂_cont hT₂_ae hg_diff hg_supp (U ψ₁)
  have hU_mul : U (hmem₁.toLp _) = hmem₂.toLp _ := by
    rw [← heq₁, ← heq₂]
    have hcomm := U.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint₁
    change ∫ x : Vec3, U _ ∂volume = U (∫ x : Vec3, _ ∂volume) at hcomm
    rw [← hcomm]; exact integral_congr_ae (ae_of_all _ fun x => by simp [map_smul, hU x ψ₁])
  have hinner : ⟪hmem₂.toLp _, U ψ₂⟫_ℂ = ⟪hmem₁.toLp _, ψ₂⟫_ℂ := by rw [← hU_mul, U.inner_map_map]
  rw [L2.inner_def, L2.inner_def] at hinner
  rw [show ∫ q, g q • ⟪(U ψ₁) q, (U ψ₂) q⟫_ℂ ∂μ = ∫ q, ⟪(hmem₂.toLp _) q, (U ψ₂) q⟫_ℂ ∂μ from
      integral_congr_ae (by filter_upwards [hmem₂.coeFn_toLp] with q hq; rw [hq, inner_smul_left]; simp [Complex.real_smul]),
    show ∫ q, g q • ⟪ψ₁ q, ψ₂ q⟫_ℂ ∂μ = ∫ q, ⟪(hmem₁.toLp _) q, ψ₂ q⟫_ℂ ∂μ from
      integral_congr_ae (by filter_upwards [hmem₁.coeFn_toLp] with q hq; rw [hq, inner_smul_left]; simp [Complex.real_smul]), hinner]

/-! ### Section 4: Spin Uniqueness for Massive Representations -/

/-- **Spin Uniqueness:** Unitarily equivalent massive Wigner `L²` representations of equal mass have equal spin. -/
theorem massive_l2_equiv_imp_spin_eq {m : ℝ} {hm : 0 < m} {n₁ n₂ : ℕ}
    (e : MassiveEquiv m m hm hm n₁ n₂) : n₁ = n₂ := by
  have hle : ∀ {k₁ k₂ : ℕ}, MassiveEquiv m m hm hm k₁ k₂ → k₁ ≤ k₂ := by
    intro k₁ k₂ e'
    have : IsLocallyFiniteMeasure (lorentzInvMeasure m) := lorentzInvMeasure_isLocallyFinite hm
    let B : Set (Fin 3 → ℝ) := Metric.ball 0 1; let eb : Fin (k₁ + 1) → SpinHilb k₁ := fun i => EuclideanSpace.single i (1 : ℂ)
    have hmem (i : Fin (k₁ + 1)) := indicator_memLp_of_ball (μ := lorentzInvMeasure m) 1 (eb i)
    let ψ : Fin (k₁ + 1) → WignerMassiveL2 m k₁ := fun i => (hmem i).toLp _
    have hae_pair (i j : Fin (k₁ + 1)) := inner_ae_eq_of_intertwine_spatial
      (fun x => wignerMassiveL2Rep hm k₁ (poincareTrans (spatialTrans x))) (fun x => wignerMassiveL2Rep hm k₂ (poincareTrans (spatialTrans x)))
      (fun φ => (wignerMassiveL2Rep_trans_continuous hm k₁ φ).comp continuous_spatialTrans)
      (fun φ => (wignerMassiveL2Rep_trans_continuous hm k₂ φ).comp continuous_spatialTrans)
      (massive_spatialTrans_ae hm k₁) (massive_spatialTrans_ae hm k₂)
      e'.toEquiv (fun x φ => e'.intertwine (poincareTrans (spatialTrans x)) φ) (ψ i) (ψ j)
    have hae_all := (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hae_pair i j).and (ae_all_iff.mpr fun i => (hmem i).coeFn_toLp)
    obtain ⟨q, hqB, hinner_q, hψ_q⟩ : ∃ q ∈ B,
        (∀ i j : Fin (k₁ + 1), ⟪(e'.toEquiv (ψ i)) q, (e'.toEquiv (ψ j)) q⟫_ℂ = ⟪(ψ i) q, (ψ j) q⟫_ℂ) ∧
        (∀ i : Fin (k₁ + 1), (ψ i) q = B.indicator (fun _ => eb i) q) := by
      by_contra hnone; exact (lorentzInvMeasure_ball_pos hm zero_lt_one).ne' (measure_mono_null (fun q hq h => hnone ⟨q, hq, h⟩) hae_all)
    have horth : Orthonormal ℂ (fun i : Fin (k₁ + 1) => (e'.toEquiv (ψ i)) q) := by
      rw [orthonormal_iff_ite]; intro i j
      rw [hinner_q i j, hψ_q i, hψ_q j, Set.indicator_of_mem hqB, Set.indicator_of_mem hqB]; simp [eb, EuclideanSpace.inner_single_left]
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; omega
  exact le_antisymm (hle e) (hle e.symm)

/-- Combined mass and spin uniqueness for massive Wigner `L²` representations. -/
theorem massive_l2_equiv_imp_eq {m₁ m₂ : ℝ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} {n₁ n₂ : ℕ}
    (e : MassiveEquiv m₁ m₂ hm₁ hm₂ n₁ n₂) : m₁ = m₂ ∧ n₁ = n₂ := by
  have hm : m₁ = m₂ := massive_l2_equiv_imp_mass_eq e; subst hm; exact ⟨rfl, massive_l2_equiv_imp_spin_eq e⟩

/-! ### Section 5: Helicity Uniqueness for Massless Representations -/

private def nullCocycle (p : SL2C × (Fin 3 → ℝ)) : ℂ := by
  classical exact if h : p ∈ nullWignerOpen then wignerPhase p.1 (lightConeChart p.2 (ne_zero_of_mem_nullRegOpen h.1)) else 1
private lemma nullCocycle_of_mem {A : SL2C} {q : Fin 3 → ℝ} (h : (A, q) ∈ nullWignerOpen) :
    nullCocycle (A, q) = wignerPhase A (lightConeChart q (ne_zero_of_mem_nullRegOpen h.1)) := by
  classical simp [nullCocycle, h]
private lemma measurable_nullCocycle [MeasurableSpace SL2C] [BorelSpace SL2C] : Measurable nullCocycle := by
  intro s hs
  let f : nullWignerOpen → ℂ := fun p => (wignerPhaseCircle p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1)) : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp continuous_wignerPhaseCircle_on_nullWignerOpen
  have himg : MeasurableSet (Subtype.val '' (f ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe isOpen_nullWignerOpen.measurableSet).measurableSet_image.mpr (hf.measurable hs)
  by_cases h1 : (1 : ℂ) ∈ s
  · rw [show nullCocycle ⁻¹' s = (Subtype.val '' (f ⁻¹' s)) ∪ nullWignerOpenᶜ by
      ext p; by_cases hp : p ∈ nullWignerOpen
      · simp only [Set.mem_preimage, nullCocycle, hp, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff, not_true_eq_false, or_false, Set.mem_image, Subtype.exists]
        exact ⟨fun h => ⟨p, hp, h, rfl⟩, fun ⟨_, _, h, heq⟩ => heq ▸ h⟩
      · simp [nullCocycle, hp, h1]]
    exact himg.union isOpen_nullWignerOpen.measurableSet.compl
  · rw [show nullCocycle ⁻¹' s = Subtype.val '' (f ⁻¹' s) by
      ext p; by_cases hp : p ∈ nullWignerOpen
      · simp only [Set.mem_preimage, nullCocycle, hp, ↓reduceDIte, Set.mem_image, Subtype.exists]
        exact ⟨fun h => ⟨p, hp, h, rfl⟩, fun ⟨_, _, h, heq⟩ => heq ▸ h⟩
      · simp only [Set.mem_preimage, nullCocycle, hp, ↓reduceDIte, Set.mem_image, Subtype.exists]
        exact ⟨fun h => absurd h h1, fun ⟨_, ha, _, heq⟩ => absurd (heq ▸ ha) hp⟩]
    exact himg
private lemma sl2Act_rotZ_masslessRep (θ : ℝ) : sl2Act (rotZ θ) masslessRep = masslessRep := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hrep : pauliMat masslessRep = !![(2 : ℂ), 0; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, masslessRep]; norm_num
  rw [hrep]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
  rw [mul_right_comm, ← Complex.exp_add]; simp

private lemma helicity_diff_eq_zero_of_cocycle {η : (Fin 3 → ℝ) → ℂ} {d : ℤ} (hη_meas : Measurable η)
    (hη_ne : ∀ᵐ q ∂lorentzNullMeasure, η q ≠ 0)
    (hcocycle_ae : ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure, η (boostSpatialNull A q) * (nullCocycle (A, q)) ^ d = η q) : d = 0 := by
  let : MeasurableSpace SL2C := borel SL2C; have : BorelSpace SL2C := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology SL2C := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hclosed : IsClosed (Set.range (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ)) := by
    have he (r c : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c := (continuous_apply c).comp (continuous_apply r)
    rw [show Set.range (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ) = {M | M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1} by ext M; simp [Matrix.det_fin_two]]
    exact isClosed_eq (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))) continuous_const
  have : LocallyCompactSpace SL2C := Topology.IsClosedEmbedding.locallyCompactSpace ⟨Topology.IsEmbedding.subtypeVal, hclosed⟩
  let K₀ : TopologicalSpace.PositiveCompacts SL2C := Classical.arbitrary _
  let μL : Measure SL2C := Measure.haarMeasure K₀; let μR : Measure SL2C := μL.inv
  have hmeas_zpow : Measurable fun z : ℂ => z ^ d := by
    cases d with | ofNat n => exact measurable_id.pow_const n | negSucc n => simp only [zpow_negSucc]; exact (measurable_id.pow_const (n + 1)).inv
  have hmeas_set : MeasurableSet {p : SL2C × (Fin 3 → ℝ) | η (boostSpatialNull p.1 p.2) * (nullCocycle p) ^ d = η p.2} :=
    measurableSet_eq_fun ((hη_meas.comp continuous_boostSpatialNull_joint.measurable).mul (hmeas_zpow.comp measurable_nullCocycle)) (hη_meas.comp measurable_snd)
  have hfub := (Measure.ae_ae_comm (μ := μR) (ν := lorentzNullMeasure) hmeas_set).mp (ae_of_all _ hcocycle_ae)
  have hae_reg : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ∈ nullRegOpen := by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen
  obtain ⟨q₀, hq₀_reg, hηq₀, hA_ae⟩ :
      ∃ q₀ : Fin 3 → ℝ, q₀ ∈ nullRegOpen ∧ η q₀ ≠ 0 ∧ ∀ᵐ A ∂μR, η (boostSpatialNull A q₀) * (nullCocycle (A, q₀)) ^ d = η q₀ := by
    by_contra hnone
    have hzero : lorentzNullMeasure Set.univ = 0 :=
      measure_mono_null (fun q _ h => hnone ⟨q, h⟩) (by filter_upwards [hae_reg, hη_ne, hfub] with q h1 h2 h3; exact ⟨h1, h2, h3⟩)
    exact (lorentzNullMeasure_ball_pos zero_lt_one).ne' (le_antisymm (hzero ▸ measure_mono (Set.subset_univ _)) bot_le)
  have hq₀ : q₀ ≠ 0 := ne_zero_of_mem_nullRegOpen hq₀_reg; let p₀ : LightConePos := lightConeChart q₀ hq₀
  let V : Set SL2C := {A : SL2C | boostSpatialNull A q₀ ∈ nullRegOpen}
  have hV_open : IsOpen V := isOpen_nullRegOpen.preimage (continuous_boostSpatialNull_joint.comp (continuous_id.prodMk continuous_const))
  have hV_pos : 0 < μR V := by
    rw [show μR V = μL (Inv.inv ⁻¹' V) by simp [μR, Measure.inv_apply]]
    exact (continuous_inv.isOpen_preimage V hV_open).measure_pos μL ⟨1, by simp [V, hq₀_reg]⟩
  have hphase_one (θ : ℝ) : (Complex.exp (I * ((θ / 2 : ℝ) : ℂ))) ^ d = 1 := by
    let R : SL2C := masslessBoost p₀ * rotZ θ * (masslessBoost p₀)⁻¹
    have hR_fix : sl2ActLightCone R p₀ = p₀ := by
      apply Subtype.ext; change sl2Act R p₀.1 = p₀.1; rw [← sl2Act_masslessBoost p₀]
      simp only [R, sl2Act_mul, ← sl2Act_mul (masslessBoost p₀)⁻¹ (masslessBoost p₀), inv_mul_cancel, sl2Act_one, sl2Act_rotZ_masslessRep]
    have hR_boost : boostSpatialNull R q₀ = q₀ := calc
      boostSpatialNull R q₀ = spatialOfLightCone (lightConeChart (boostSpatialNull R q₀) (boostSpatialNull_ne_zero R hq₀)) := (spatialOfLightCone_lightConeChart _).symm
      _ = spatialOfLightCone (sl2ActLightCone R p₀) := by rw [lightConeChart_boostSpatialNull R hq₀]
      _ = spatialOfLightCone p₀ := by rw [hR_fix]
      _ = q₀ := spatialOfLightCone_lightConeChart hq₀
    have hR_phase : wignerPhase R p₀ = Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) := by
      simp [wignerPhase, show masslessWigner R p₀ = rotZ θ by simp only [masslessWigner, hR_fix, R]; group, rotZ]
    obtain ⟨A, hAV, hA1, hA2⟩ : ∃ A ∈ V, η (boostSpatialNull A q₀) * (nullCocycle (A, q₀)) ^ d = η q₀ ∧
        η (boostSpatialNull (A * R) q₀) * (nullCocycle (A * R, q₀)) ^ d = η q₀ := by
      by_contra hnone; exact hV_pos.ne' (measure_mono_null (fun A hAV h => hnone ⟨A, hAV, h⟩) (hA_ae.and ((MeasureTheory.eventually_mul_right_iff μR R).mpr hA_ae)))
    have hpt : boostSpatialNull (A * R) q₀ = boostSpatialNull A q₀ := by rw [boostSpatialNull_mul, Function.comp_apply, hR_boost]
    have hcoc1 : nullCocycle (A, q₀) = wignerPhase A p₀ := nullCocycle_of_mem ⟨hq₀_reg, hAV⟩
    have hcoc2 : nullCocycle (A * R, q₀) = wignerPhase A p₀ * wignerPhase R p₀ := by
      rw [nullCocycle_of_mem ⟨hq₀_reg, by change boostSpatialNull (A * R) q₀ ∈ nullRegOpen; rw [hpt]; exact hAV⟩, wignerPhase_mul, hR_fix]
    rw [hpt, hcoc2, ← hcoc1, mul_zpow, ← mul_assoc, hA1] at hA2
    rw [← hR_phase]; exact mul_left_cancel₀ hηq₀ (by rw [hA2, mul_one])
  by_contra hd_ne
  set θ : ℝ := 1 / (|(d : ℝ)| + 1); have hθ_pos : 0 < θ := by positivity
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (((d : ℝ) * (θ / 2) : ℝ) * I) = 1 by
    have h1 := hphase_one θ; rw [← Complex.exp_int_mul] at h1; convert h1 using 2; push_cast; ring)
  have hreal : (d : ℝ) * (θ / 2) = (n : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using congr_arg Complex.im hn
  have hlt : |(d : ℝ) * (θ / 2)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (half_pos hθ_pos)]
    have : |(d : ℝ)| * θ < 1 := by simp only [θ, mul_one_div]; rw [div_lt_one (by positivity)]; linarith
    linarith
  have hn0 : n = 0 := by
    by_contra hn_ne
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn_ne
    have hge : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.two_le_pi]
    rw [← hreal] at hge; linarith [Real.two_le_pi]
  rw [hn0, Int.cast_zero, zero_mul] at hreal
  exact hd_ne (Int.cast_eq_zero.mp ((mul_eq_zero.mp hreal).resolve_right (half_pos hθ_pos).ne'))

/-- **Helicity Uniqueness:** Unitarily equivalent massless Wigner `L²` representations have equal helicity. -/
theorem massless_l2_equiv_imp_helicity_eq {k₁ k₂ : ℤ} (e : MasslessEquiv k₁ k₂) : k₁ = k₂ := by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  let φ₀ : WignerMasslessL2 := nullWavepacket
  have hφ_ae : φ₀ =ᵐ[lorentzNullMeasure] nullWaveFn := nullWaveFn_memLp.coeFn_toLp
  let f₀ := (Lp.aestronglyMeasurable (e.toEquiv φ₀)).mk (e.toEquiv φ₀)
  have hf₀_ae : e.toEquiv φ₀ =ᵐ[lorentzNullMeasure] f₀ := (Lp.aestronglyMeasurable (e.toEquiv φ₀)).ae_eq_mk
  let η : (Fin 3 → ℝ) → ℂ := fun q => if q = 0 then 1 else f₀ q / nullWaveFn q
  have hη_meas : Measurable η :=
    Measurable.ite (measurableSet_singleton 0) measurable_const ((Lp.aestronglyMeasurable (e.toEquiv φ₀)).measurable_mk.div continuous_nullWaveFn.measurable)
  have hae_reg : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ∈ nullRegOpen := by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen
  have hae_ne0 : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 := by rw [ae_iff]; simp
  have hnull_ne (q : Fin 3 → ℝ) (hq : q ≠ 0) : nullWaveFn q ≠ 0 := fun h0 => by
    have hn := nullWaveFn_norm q; rw [h0, norm_zero] at hn; exact (mul_pos (lightConeEnergy_pos hq) (Real.exp_pos _)).ne' hn.symm
  have hinner_pt (ψ₁ ψ₂ : WignerMasslessL2) := inner_ae_eq_of_intertwine_spatial
    (fun x => wignerMasslessL2Rep k₁ (poincareTrans (spatialTrans x))) (fun x => wignerMasslessL2Rep k₂ (poincareTrans (spatialTrans x)))
    (fun φ => (wignerMasslessL2Rep_trans_continuous k₁ φ).comp continuous_spatialTrans)
    (fun φ => (wignerMasslessL2Rep_trans_continuous k₂ φ).comp continuous_spatialTrans)
    (massless_spatialTrans_ae k₁) (massless_spatialTrans_ae k₂)
    e.toEquiv (fun x φ => e.intertwine (poincareTrans (spatialTrans x)) φ) ψ₁ ψ₂
  have hη_norm : ∀ᵐ q ∂lorentzNullMeasure, ‖η q‖ = 1 := by
    filter_upwards [hinner_pt φ₀ φ₀, hf₀_ae, hφ_ae, hae_ne0] with q hi hf hφ hq0
    have hsq : ‖f₀ q‖ ^ 2 = ‖nullWaveFn q‖ ^ 2 := by
      have := congr_arg (RCLike.re (K := ℂ)) hi; rw [hf, hφ] at this; simpa only [inner_self_eq_norm_sq] using this
    have hnorm : ‖f₀ q‖ = ‖nullWaveFn q‖ := by nlinarith [norm_nonneg (f₀ q), norm_nonneg (nullWaveFn q)]
    simp only [η, hq0, ↓reduceIte, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (hnull_ne q hq0))]
  have he_mul (ψ : WignerMasslessL2) : e.toEquiv ψ =ᵐ[lorentzNullMeasure] fun q => η q * ψ q := by
    filter_upwards [hinner_pt φ₀ ψ, hf₀_ae, hφ_ae, hae_ne0, hη_norm] with q hi hf hφ hq0 hη1
    rw [hf, hφ, RCLike.inner_apply, RCLike.inner_apply] at hi
    rw [show f₀ q = η q * nullWaveFn q by simp only [η, hq0, ↓reduceIte, div_mul_cancel₀ _ (hnull_ne q hq0)], map_mul] at hi
    have hstep : (e.toEquiv ψ) q * starRingEnd ℂ (η q) = ψ q :=
      mul_right_cancel₀ (by simp [hnull_ne q hq0] : starRingEnd ℂ (nullWaveFn q) ≠ 0) (by linear_combination hi)
    have hη_unit : starRingEnd ℂ (η q) * η q = 1 := by rw [Complex.conj_mul', hη1]; norm_num
    calc (e.toEquiv ψ) q = ((e.toEquiv ψ) q * starRingEnd ℂ (η q)) * η q := by rw [mul_assoc, hη_unit, mul_one]
      _ = η q * ψ q := by rw [hstep, mul_comm]
  have hcocycle_ae (A : SL2C) : ∀ᵐ q ∂lorentzNullMeasure, η (boostSpatialNull A q) * (nullCocycle (A, q)) ^ (k₁ - k₂) = η q := by
    have hpre : ∀ᵐ q ∂lorentzNullMeasure,
        (A, boostSpatialNull A⁻¹ q) ∈ nullWignerOpen → η q * (nullCocycle (A, boostSpatialNull A⁻¹ q)) ^ (k₁ - k₂) = η (boostSpatialNull A⁻¹ q) := by
      filter_upwards [he_mul (wignerMasslessL2Rep k₁ (poincareRot A) φ₀), wignerMasslessL2Op_coeFn k₁ (poincareRot A) φ₀,
        wignerMasslessL2Op_coeFn k₂ (poincareRot A) (e.toEquiv φ₀),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (he_mul φ₀),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp hφ_ae, hae_ne0] with q hl hr1 hr2 hce hcp hq0 hmem
      have hq'0 : boostSpatialNull A⁻¹ q ≠ 0 := boostSpatialNull_ne_zero A⁻¹ hq0
      have heq_q := congr_fun (congr_arg (fun f : WignerMasslessL2 => (f : (Fin 3 → ℝ) → ℂ)) (e.intertwine (poincareRot A) φ₀)) q
      rw [hl] at heq_q
      change η q * (wignerMasslessL2Op k₁ (poincareRot A) φ₀) q = (wignerMasslessL2Op k₂ (poincareRot A) (e.toEquiv φ₀)) q at heq_q
      rw [hr1, hr2] at heq_q; simp only [poincareRot] at heq_q; simp only [Function.comp_apply] at hce hcp; rw [hce, hcp] at heq_q
      simp only [wignerMasslessMultiplier, hq0, ↓reduceDIte, minkDot_zero_left, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_mul, Circle.coe_zpow] at heq_q
      set w : ℂ := wignerPhase A (lightConeChart (boostSpatialNull A⁻¹ q) hq'0)
      have hw_ne : w ≠ 0 := by rw [← norm_ne_zero_iff, wignerPhase_norm]; exact one_ne_zero
      change η q * (w ^ k₁ * nullWaveFn (boostSpatialNull A⁻¹ q)) = w ^ k₂ * (η (boostSpatialNull A⁻¹ q) * nullWaveFn (boostSpatialNull A⁻¹ q)) at heq_q
      have hcancel : η q * w ^ k₁ = w ^ k₂ * η (boostSpatialNull A⁻¹ q) := mul_right_cancel₀ (hnull_ne _ hq'0) (by linear_combination heq_q)
      rw [nullCocycle_of_mem hmem, zpow_sub₀ hw_ne, ← mul_div_assoc, hcancel, mul_div_cancel_left₀ _ (zpow_ne_zero k₂ hw_ne)]
    filter_upwards [(measurePreserving_boostSpatialNull A).quasiMeasurePreserving.ae hpre,
      hae_reg, (measurePreserving_boostSpatialNull A).quasiMeasurePreserving.ae hae_reg] with q hq hqreg hAqreg
    rw [show boostSpatialNull A⁻¹ (boostSpatialNull A q) = q by
      rw [← Function.comp_apply (f := boostSpatialNull A⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one]; rfl] at hq
    exact hq ⟨hqreg, hAqreg⟩
  exact sub_eq_zero.mp (helicity_diff_eq_zero_of_cocycle hη_meas
    (by filter_upwards [hη_norm] with q h1; exact norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)) hcocycle_ae)

/-! ### Section 6: Master Classification Uniqueness Theorem & Non-Vacuity Checks -/

/-- **Master Classification Uniqueness Theorem for Wigner's `L²` Unitary Poincaré Representations:**
mass, spin, and helicity are complete unitary invariants, massive and massless sectors are disjoint,
and every representation is unitarily equivalent to itself. -/
theorem wigner_l2_classification_uniqueness_master :
    (∀ {m₁ m₂ : ℝ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂} {n₁ n₂ : ℕ}, MassiveEquiv m₁ m₂ hm₁ hm₂ n₁ n₂ → m₁ = m₂ ∧ n₁ = n₂) ∧
    (∀ {k₁ k₂ : ℤ}, MasslessEquiv k₁ k₂ → k₁ = k₂) ∧
    (∀ {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ), IsEmpty (MassiveMasslessEquiv m hm n k)) ∧
    (∀ {m : ℝ} (hm : 0 < m) (n : ℕ), Nonempty (MassiveEquiv m m hm hm n n)) ∧
    (∀ k : ℤ, Nonempty (MasslessEquiv k k)) :=
  ⟨massive_l2_equiv_imp_eq, massless_l2_equiv_imp_helicity_eq, not_massive_massless_l2_equiv, massiveEquiv_nonempty, masslessEquiv_nonempty⟩

/-- Positive non-vacuity and concrete separation sanity checks. -/
example : Nonempty (MassiveEquiv 1 1 zero_lt_one zero_lt_one 1 1) ∧ Nonempty (MasslessEquiv 2 2) ∧
    IsEmpty (MassiveEquiv 1 2 zero_lt_one zero_lt_two 0 0) ∧ IsEmpty (MassiveEquiv 1 1 zero_lt_one zero_lt_one 0 1) ∧
    IsEmpty (MasslessEquiv 2 (-2)) ∧ IsEmpty (MassiveMasslessEquiv 1 zero_lt_one 1 1) :=
  ⟨massiveEquiv_nonempty zero_lt_one 1, masslessEquiv_nonempty 2,
   ⟨fun e => by linarith [massive_l2_equiv_imp_mass_eq e]⟩, ⟨fun e => by have := massive_l2_equiv_imp_spin_eq e; omega⟩,
   ⟨fun e => by have := massless_l2_equiv_imp_helicity_eq e; omega⟩, not_massive_massless_l2_equiv zero_lt_one 1 1⟩

end
end EverythingIsALie.Spacetime.Wigner