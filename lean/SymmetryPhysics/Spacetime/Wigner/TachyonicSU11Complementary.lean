/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11ComplementaryKernel
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Analytic Complementary Series Hilbert Space `C_σ` (`0 < σ < 1/2`) of `SU(1, 1)`

Constructs the Fourier-weighted complementary-series Hilbert space `SU11ComplementaryHilb = ℓ²(ℤ)`
for `0 < σ < 1/2` and establishes:
1. Bounded, injective Fourier embedding `su11CompEmbed σ hσ0 hσ1 : L²(S¹) →L[ℂ] ℓ²(ℤ)`
   sending `e_n ↦ √(a_n(σ)) · δ_n`.
2. Exact positive-definite kernel inner product on continuous functions `C(S¹)`:
   `⟪su11CompEmbed f, su11CompEmbed g⟫ = ∬ |z - w|^{-1 + 2σ} f̄(z) g(w) dμ(z) dμ(w)`.
3. Exact `SU(1, 1)` change-of-variables formula `integral_su11CircleMap` on `S¹ = AddCircle (2π)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-- Hilbert space `ℓ²(ℤ)` carrying the `SU(1, 1)` complementary series (`0 < σ < 1/2`). -/
abbrev SU11ComplementaryHilb := lp (fun _ : ℤ => ℂ) 2

/-- Standard orthonormal basis vector `δ_n` in `SU11ComplementaryHilb`. -/
def su11CompBasis (n : ℤ) : SU11ComplementaryHilb := lp.single 2 n (1 : ℂ)

private lemma integral_haarAddCircle_eq_interval (f : SU11Circle → ℂ) :
    ∫ x : SU11Circle, f x ∂AddCircle.haarAddCircle =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : SU11Circle) := by
  have h1 := AddCircle.integral_preimage (T := 2 * Real.pi) (t := (0 : ℝ)) f
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul] at h1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have h2 : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ : SU11Circle) ∂volume =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ x : SU11Circle, f x ∂AddCircle.haarAddCircle := by
    simpa only [zero_add] using h1
  rw [h2, ← mul_assoc, show ((2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')), one_mul]

private lemma integral_haarAddCircle_eq_interval_real (f : SU11Circle → ℝ) :
    ∫ x : SU11Circle, f x ∂AddCircle.haarAddCircle =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : SU11Circle) := by
  have h1 := AddCircle.integral_preimage (T := 2 * Real.pi) (t := (0 : ℝ)) f
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at h1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have h2 : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ : SU11Circle) ∂volume =
      (2 * Real.pi) * ∫ x : SU11Circle, f x ∂AddCircle.haarAddCircle := by
    simpa only [zero_add] using h1
  rw [h2, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Exact Bochner-integral change of variables on `SU11Circle = AddCircle (2π)` under `su11CircleMap A`. -/
lemma integral_su11CircleMap (A : SU11) (g : SU11Circle → ℂ) :
    ∫ x : SU11Circle, (((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹ : ℝ) : ℂ) * g (su11CircleMap A x)
      ∂AddCircle.haarAddCircle = ∫ y : SU11Circle, g y ∂AddCircle.haarAddCircle := by
  have hsm : StrictMono (su11AngleLift A) := strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_su11AngleLift A t).deriv]
    exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le)))
  have himg : su11AngleLift A '' Set.Ioc 0 (0 + 2 * Real.pi) =
      Set.Ioc (su11AngleLift A 0) (su11AngleLift A 0 + 2 * Real.pi) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioc, zero_add]
    constructor
    · rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩
      exact ⟨hsm ht0, (hsm.monotone ht2).trans_eq (by simpa using su11AngleLift_add_two_pi A 0)⟩
    · rintro ⟨hy0, hy2⟩
      have hmem : y ∈ Set.Icc (su11AngleLift A 0) (su11AngleLift A (2 * Real.pi)) :=
        ⟨hy0.le, hy2.trans_eq (by simpa using (su11AngleLift_add_two_pi A 0).symm)⟩
      obtain ⟨t, ⟨ht0, ht2⟩, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le (continuous_su11AngleLift A).continuousOn hmem
      exact ⟨t, ⟨lt_of_le_of_ne ht0 (fun h0 => by subst h0; exact hy0.ne rfl), ht2⟩, rfl⟩
  have h1 := AddCircle.integral_preimage (T := 2 * Real.pi) (t := (0 : ℝ))
    (fun x : SU11Circle => (((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹ : ℝ) : ℂ) * g (su11CircleMap A x))
  have h2 := AddCircle.integral_preimage (T := 2 * Real.pi) (t := su11AngleLift A 0) g
  have hchg : ∫ t in Set.Ioc 0 (0 + 2 * Real.pi),
        (((‖su11Denom A (circleToℂ (t : SU11Circle))‖ ^ 2)⁻¹ : ℝ) : ℂ) * g (su11CircleMap A (t : SU11Circle)) ∂volume =
      ∫ y in Set.Ioc (su11AngleLift A 0) (su11AngleLift A 0 + 2 * Real.pi), g (y : SU11Circle) ∂volume := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun t _ => (hasDerivAt_su11AngleLift A t).hasDerivWithinAt) hsm.injective.injOn (fun y => g (y : SU11Circle))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le)))),
      Complex.real_smul, circleToℂ_coe]; rfl
  have hvol : ∫ x : SU11Circle, (((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹ : ℝ) : ℂ) * g (su11CircleMap A x) ∂volume =
      ∫ y : SU11Circle, g y ∂volume := h1.symm.trans (hchg.trans h2)
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul, Complex.real_smul] at hvol
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne') hvol

/-- Bounded, injective, dense-range Fourier embedding `L²(S¹) →L[ℂ] ℓ²(ℤ)` with complementary-series weights `√(a_n(σ))`. -/
def su11CompEmbed (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    SU11CircleL2 →L[ℂ] SU11ComplementaryHilb :=
  let C : ℝ := Real.sqrt (su11CompWeight σ 0)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hbd (n : ℤ) : ‖((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ)‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (su11CompWeight_pos_and_le hσ0 hσ1 n).2
  have hsq_repr (φ : SU11CircleL2) :
      Summable (fun n : ℤ => ‖(fourierBasis (T := 2 * Real.pi)).repr φ n‖ ^ 2) := by
    have h := (lp.memℓp ((fourierBasis (T := 2 * Real.pi)).repr φ)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa using h
  have hsq_sum (φ : SU11CircleL2) :
      Summable (fun n : ℤ => ‖((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) *
        (fourierBasis (T := 2 * Real.pi)).repr φ n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((hsq_repr φ).mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd n) 2) (sq_nonneg _)
  have hmem (φ : SU11CircleL2) :
      Memℓp (fun n : ℤ => ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) *
        (fourierBasis (T := 2 * Real.pi)).repr φ n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hsq_sum φ
  let toLin : SU11CircleL2 →ₗ[ℂ] SU11ComplementaryHilb :=
    { toFun := fun φ => ⟨fun n => ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) *
        (fourierBasis (T := 2 * Real.pi)).repr φ n, hmem φ⟩
      map_add' := fun φ₁ φ₂ => by ext n; simp [map_add, mul_add]; rfl
      map_smul' := fun c φ => by ext n; simp [map_smul]; ring }
  toLin.mkContinuous C fun φ => by
    have hnorm_sq (v : SU11ComplementaryHilb) : ‖v‖ ^ 2 = ∑' n : ℤ, ‖(v : ℤ → ℂ) n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
      simpa using h
    have hnorm : ‖toLin φ‖ ≤ C * ‖(fourierBasis (T := 2 * Real.pi)).repr φ‖ := by
      have hsq : ‖toLin φ‖ ^ 2 ≤ (C * ‖(fourierBasis (T := 2 * Real.pi)).repr φ‖) ^ 2 := by
        rw [hnorm_sq, mul_pow, hnorm_sq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n => ?_) (hsq_sum φ) ((hsq_repr φ).mul_left (C ^ 2))
        change ‖((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr φ n‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd n) 2) (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_nn (norm_nonneg _)) hsq
    simpa only [LinearIsometryEquiv.norm_map] using hnorm

lemma su11CompEmbed_apply (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (φ : SU11CircleL2) (n : ℤ) :
    (su11CompEmbed σ hσ0 hσ1 φ : ℤ → ℂ) n =
      ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr φ n := rfl

lemma su11CompEmbed_norm_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (φ : SU11CircleL2) :
    ‖su11CompEmbed σ hσ0 hσ1 φ‖ ≤ Real.sqrt (su11CompWeight σ 0) * ‖φ‖ := by
  have hnorm_sq (v : SU11ComplementaryHilb) : ‖v‖ ^ 2 = ∑' n : ℤ, ‖(v : ℤ → ℂ) n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  have hsq_repr : Summable (fun n : ℤ => ‖(fourierBasis (T := 2 * Real.pi)).repr φ n‖ ^ 2) := by
    simpa using (lp.memℓp ((fourierBasis (T := 2 * Real.pi)).repr φ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsq_emb : Summable (fun n : ℤ => ‖(su11CompEmbed σ hσ0 hσ1 φ : ℤ → ℂ) n‖ ^ 2) := by
    simpa using (lp.memℓp (su11CompEmbed σ hσ0 hσ1 φ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsq : ‖su11CompEmbed σ hσ0 hσ1 φ‖ ^ 2 ≤ (Real.sqrt (su11CompWeight σ 0) * ‖(fourierBasis (T := 2 * Real.pi)).repr φ‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hnorm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hsq_emb (hsq_repr.mul_left _)
    rw [su11CompEmbed_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (su11CompWeight_pos_and_le hσ0 hσ1 n).1.le, Real.sq_sqrt (su11CompWeight_pos_and_le hσ0 hσ1 0).1.le]
    exact mul_le_mul_of_nonneg_right (su11CompWeight_pos_and_le hσ0 hσ1 n).2 (sq_nonneg _)
  have hle := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
  simpa only [LinearIsometryEquiv.norm_map] using hle

lemma su11CompEmbed_fourier (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (n : ℤ) :
    su11CompEmbed σ hσ0 hσ1 (su11FourierVec n) =
      ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) • su11CompBasis n := by
  ext m
  rw [su11CompEmbed_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, su11CompBasis, lp.single_apply]
  have hrepr : (fourierBasis (T := 2 * Real.pi)).repr (su11FourierVec n) m = if m = n then 1 else 0 := by
    have hEq : su11FourierVec n = fourierBasis (T := 2 * Real.pi) n := by
      simp [su11FourierVec, fourierBasis]
    rw [hEq, HilbertBasis.repr_self, lp.single_apply]
    by_cases h : m = n <;> simp [h]
  rw [hrepr]; split_ifs with h <;> simp [h]

lemma su11CompEmbed_injective {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Function.Injective (su11CompEmbed σ hσ0 hσ1) := fun φ₁ φ₂ h => by
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext n
  have h1 := congr_fun (congr_arg Subtype.val h) n
  dsimp only [su11CompEmbed] at h1
  have hne : ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 n).1).ne'
  exact mul_left_cancel₀ hne h1

lemma su11CompEmbed_inner_fourier {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (m k : ℤ) :
    ⟪su11CompEmbed σ hσ0 hσ1 (su11FourierVec m), su11CompEmbed σ hσ0 hσ1 (su11FourierVec k)⟫_ℂ =
      ∫ x : SU11Circle, ∫ y : SU11Circle,
        ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k y
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
  have hlhs : ⟪su11CompEmbed σ hσ0 hσ1 (su11FourierVec m), su11CompEmbed σ hσ0 hσ1 (su11FourierVec k)⟫_ℂ =
      if m = k then ((su11CompWeight σ k : ℝ) : ℂ) else 0 := by
    rw [su11CompEmbed_fourier, su11CompEmbed_fourier, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have horth : ⟪su11CompBasis m, su11CompBasis k⟫_ℂ = if m = k then 1 else 0 := by
      rw [su11CompBasis, su11CompBasis, lp.inner_single_left]
      by_cases h : m = k <;> simp [h, lp.single_apply]
    rw [horth]
    split_ifs with h
    · subst h; rw [mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (su11CompWeight_pos_and_le hσ0 hσ1 m).1.le]
    · simp
  rw [hlhs]
  -- Translate inner integral `y ↦ x + u` using Haar translation invariance on `AddCircle (2π)`
  have hinner (x : SU11Circle) :
      ∫ y : SU11Circle, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k y ∂AddCircle.haarAddCircle =
        (star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k x) *
          ((su11CompWeight σ k : ℝ) : ℂ) := by
    rw [← integral_add_left_eq_self _ x]
    have hpt (u : SU11Circle) :
        ((‖circleToℂ x - circleToℂ (x + u)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
            star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k (x + u) =
          (star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k x) *
            (((‖(1 : ℂ) - circleToℂ u‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * fourier (T := 2 * Real.pi) k u) := by
      have hmul : circleToℂ (x + u) = circleToℂ x * circleToℂ u := by
        induction x using QuotientAddGroup.induction_on with | H a =>
        induction u using QuotientAddGroup.induction_on with | H b =>
        change circleParam (a + b) = circleParam a * circleParam b
        simp [circleParam, add_mul, Complex.exp_add]
      have hnorm : ‖circleToℂ x - circleToℂ (x + u)‖ = ‖(1 : ℂ) - circleToℂ u‖ := by
        rw [hmul, show circleToℂ x - circleToℂ x * circleToℂ u = circleToℂ x * (1 - circleToℂ u) by ring,
          norm_mul, circleToℂ_norm, one_mul]
      have hfmul : fourier (T := 2 * Real.pi) k (x + u) =
          fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) k u := by
        rw [fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow, hmul, mul_zpow]
      rw [hnorm, hfmul]; ring
    simp_rw [hpt, integral_const_mul]; congr 1
    rw [integral_haarAddCircle_eq_interval]
    have hreal_part : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖(1 : ℂ) - circleToℂ (θ : SU11Circle)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          fourier (T := 2 * Real.pi) k (θ : SU11Circle) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
      have hrew : Set.EqOn
          (fun θ : ℝ => ((‖(1 : ℂ) - circleToℂ (θ : SU11Circle)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
            fourier (T := 2 * Real.pi) k (θ : SU11Circle))
          (fun θ : ℝ => (((2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
            (((2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) * I)
          (Set.uIcc 0 (2 * Real.pi)) := fun θ hθ => by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
        dsimp only
        rw [circleToℂ_coe, norm_one_sub_circleParam θ hθ.1 hθ.2, fourier_eq_circleToℂ_zpow, circleToℂ_coe,
          circleParam, ← Complex.exp_int_mul, show (k : ℂ) * ((θ : ℂ) * I) = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      have h_int_cos := intervalIntegrable_su11CompKernel_cos hσ0 hσ1 k
      have h_int_sin : IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ))
          volume 0 (2 * Real.pi) :=
        (intervalIntegrable_su11CompKernel hσ0 hσ1).mul_continuousOn
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      have h_int_cos_c : IntervalIntegrable
          (fun θ : ℝ => (((2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ))
          volume 0 (2 * Real.pi) :=
        ⟨Complex.ofRealCLM.integrable_comp h_int_cos.1, Complex.ofRealCLM.integrable_comp h_int_cos.2⟩
      have h_int_sin_c : IntervalIntegrable
          (fun θ : ℝ => (((2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ))
          volume 0 (2 * Real.pi) :=
        ⟨Complex.ofRealCLM.integrable_comp h_int_sin.1, Complex.ofRealCLM.integrable_comp h_int_sin.2⟩
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_add h_int_cos_c (h_int_sin_c.mul_const I),
        intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      -- Odd sine integral vanishes under `θ ↦ 2π - θ`
      have hsin0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ) = 0 := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
        simp only [sub_self, sub_zero] at hcomp
        have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (2 * Real.sin ((2 * Real.pi - θ) / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * (2 * Real.pi - θ)) =
            -(∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.sin ((k : ℝ) * θ)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.sin_pi_sub,
            show (k : ℝ) * (2 * Real.pi - θ) = -((k : ℝ) * θ) + (k : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
        linarith
      rw [hsin0, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hreal_part, su11CompWeight]; push_cast; rfl
  simp_rw [hinner, integral_mul_const]
  have horth_int : ∫ x : SU11Circle, star (fourier (T := 2 * Real.pi) m x) * fourier (T := 2 * Real.pi) k x
      ∂AddCircle.haarAddCircle = if m = k then 1 else 0 := by
    have h1 := L2.inner_def (𝕜 := ℂ) (su11FourierVec m) (su11FourierVec k)
    have h2 : ⟪su11FourierVec m, su11FourierVec k⟫_ℂ = if m = k then 1 else 0 := by
      by_cases h : m = k
      · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := 2 * Real.pi)).1 m]; simp
      · rw [if_neg h]; exact (orthonormal_fourier (T := 2 * Real.pi)).2 h
    rw [← h2, h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := m),
      coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := k)] with x hm hk
    rw [hm, hk, RCLike.inner_apply, mul_comm]; rfl
  rw [horth_int]; split_ifs <;> simp

/-- Continuous-function embedding `C(S¹) → L²(S¹) → ℓ²(ℤ)` with exact `K_σ` kernel inner product. -/
def su11ContToL2 (f : C(SU11Circle, ℂ)) : SU11CircleL2 :=
  (MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)).toLp f

lemma su11ContToL2_coeFn (f : C(SU11Circle, ℂ)) :
    (su11ContToL2 f : SU11Circle → ℂ) =ᵐ[AddCircle.haarAddCircle] f :=
  (MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)).coeFn_toLp

lemma su11ContToL2_norm_le (f : C(SU11Circle, ℂ)) : ‖su11ContToL2 f‖ ≤ ‖f‖ := by
  have hsq : ‖su11ContToL2 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (su11ContToL2 f) (su11ContToL2 f))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
    simp only [inner_self_eq_norm_sq] at hi; rw [hi]
    have hint : Integrable (fun x => ‖(su11ContToL2 f : SU11Circle → ℂ) x‖ ^ 2) AddCircle.haarAddCircle := by
      simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) (su11ContToL2 f) (su11ContToL2 f)).re
    have hle := integral_mono_ae hint (integrable_const (‖f‖ ^ 2))
      ((su11ContToL2_coeFn f).mono fun x hx => by
        dsimp only; rw [hx]; exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2)
    simpa [integral_const] using hle
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) hsq

lemma su11ContToL2_zero : su11ContToL2 0 = 0 := Lp.ext <| by
  filter_upwards [su11ContToL2_coeFn 0, Lp.coeFn_zero SU11Circle 2 AddCircle.haarAddCircle] with x h1 _
  simp [h1]

lemma su11ContToL2_add (f₁ f₂ : C(SU11Circle, ℂ)) :
    su11ContToL2 (f₁ + f₂) = su11ContToL2 f₁ + su11ContToL2 f₂ := Lp.ext <| by
  filter_upwards [su11ContToL2_coeFn (f₁ + f₂), Lp.coeFn_add (su11ContToL2 f₁) (su11ContToL2 f₂),
    su11ContToL2_coeFn f₁, su11ContToL2_coeFn f₂] with x h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2]; rfl

lemma su11ContToL2_smul (c : ℂ) (f : C(SU11Circle, ℂ)) :
    su11ContToL2 (c • f) = c • su11ContToL2 f := Lp.ext <| by
  filter_upwards [su11ContToL2_coeFn (c • f), Lp.coeFn_smul c (su11ContToL2 f),
    su11ContToL2_coeFn f] with x h1 hs h2
  rw [h1, hs, Pi.smul_apply, h2]; rfl

/-- **Exact Positive-Definite Kernel Inner Product on `C(S¹)`:**
for ALL continuous `f, g : C(SU11Circle, ℂ)`,
`⟪su11CompEmbed f, su11CompEmbed g⟫ = ∬ |z - w|^{-1+2σ} f̄(z) g(w) dμ(z) dμ(w)`. -/
theorem su11CompEmbed_inner_continuous {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (f g : C(SU11Circle, ℂ)) :
    ⟪su11CompEmbed σ hσ0 hσ1 (su11ContToL2 f), su11CompEmbed σ hσ0 hσ1 (su11ContToL2 g)⟫_ℂ =
      ∫ x : SU11Circle, ∫ y : SU11Circle,
        ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (f x) * g y
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
  have hint_kern_x (x : SU11Circle) :
      Integrable (fun y : SU11Circle => ‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ)) AddCircle.haarAddCircle := by
    have h1 : Integrable (fun u : SU11Circle => ‖(1 : ℂ) - circleToℂ u‖ ^ (-1 + 2 * σ)) AddCircle.haarAddCircle := by
      have hmeas : AEStronglyMeasurable (fun u : SU11Circle => ‖(1 : ℂ) - circleToℂ u‖ ^ (-1 + 2 * σ))
          AddCircle.haarAddCircle :=
        ((continuous_const.sub continuous_circleToℂ).norm.measurable.pow_const (-1 + 2 * σ)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hpre := AddCircle.lintegral_preimage (T := 2 * Real.pi) (t := (0 : ℝ))
        (fun u : SU11Circle => ENNReal.ofReal ‖‖(1 : ℂ) - circleToℂ u‖ ^ (-1 + 2 * σ)‖)
      rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure] at hpre
      have hfin_Ioc : ∫⁻ θ in Set.Ioc (0 : ℝ) (0 + 2 * Real.pi),
            ENNReal.ofReal ‖‖(1 : ℂ) - circleToℂ (θ : SU11Circle)‖ ^ (-1 + 2 * σ)‖ ∂volume < ⊤ := by
        have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp (intervalIntegrable_su11CompKernel hσ0 hσ1)
        have h3 : IntegrableOn (fun θ : ℝ => ‖(1 : ℂ) - circleToℂ (θ : SU11Circle)‖ ^ (-1 + 2 * σ))
            (Set.Ioc 0 (2 * Real.pi)) volume :=
          h2.congr_fun (fun θ hθ => by rw [circleToℂ_coe, norm_one_sub_circleParam θ hθ.1.le hθ.2]) measurableSet_Ioc
        simpa only [zero_add, ← hasFiniteIntegral_iff_norm] using h3.2
      rw [hpre] at hfin_Ioc
      exact lt_top_iff_ne_top.mpr fun htop => by
        rw [htop, smul_eq_mul, ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at hfin_Ioc
        exact lt_irrefl _ hfin_Ioc
    have hshift := h1.comp_sub_left x
    refine hshift.congr (ae_of_all _ fun y => ?_)
    dsimp only
    have hmul : circleToℂ y = circleToℂ x * circleToℂ (y - x) := by
      induction x using QuotientAddGroup.induction_on with | H a =>
      induction y using QuotientAddGroup.induction_on with | H b =>
      change circleParam b = circleParam a * circleParam (b - a)
      simp [circleParam, ← Complex.exp_add, sub_eq_add_neg]; congr 2; ring
    have hnorm : ‖circleToℂ x - circleToℂ y‖ = ‖(1 : ℂ) - circleToℂ (y - x)‖ := by
      rw [hmul, show circleToℂ x - circleToℂ x * circleToℂ (y - x) = circleToℂ x * (1 - circleToℂ (y - x)) by ring,
        norm_mul, circleToℂ_norm, one_mul]
    have hneg : ‖(1 : ℂ) - circleToℂ (x - y)‖ = ‖(1 : ℂ) - circleToℂ (y - x)‖ := by
      have hinv : circleToℂ (x - y) = star (circleToℂ (y - x)) := by
        induction x using QuotientAddGroup.induction_on with | H a =>
        induction y using QuotientAddGroup.induction_on with | H b =>
        change Complex.exp _ = star (Complex.exp _)
        rw [Complex.star_def, ← Complex.exp_conj]; simp; congr 1; ring
      rw [hinv, ← Complex.norm_conj]; simp [sub_eq_add_neg]
    rw [hneg, ← hnorm]
  have hint_kern_val (x : SU11Circle) :
      ∫ y : SU11Circle, ‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) ∂AddCircle.haarAddCircle = su11CompWeight σ 0 := by
    rw [← integral_add_left_eq_self _ x]
    have hpt (u : SU11Circle) : ‖circleToℂ x - circleToℂ (x + u)‖ ^ (-1 + 2 * σ) =
        ‖(1 : ℂ) - circleToℂ u‖ ^ (-1 + 2 * σ) := by
      have hmul : circleToℂ (x + u) = circleToℂ x * circleToℂ u := by
        induction x using QuotientAddGroup.induction_on with | H a =>
        induction u using QuotientAddGroup.induction_on with | H b =>
        change circleParam (a + b) = circleParam a * circleParam b
        simp [circleParam, add_mul, Complex.exp_add]
      rw [hmul, show circleToℂ x - circleToℂ x * circleToℂ u = circleToℂ x * (1 - circleToℂ u) by ring,
        norm_mul, circleToℂ_norm, one_mul]
    simp_rw [hpt, integral_haarAddCircle_eq_interval_real, su11CompWeight]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [circleToℂ_coe, norm_one_sub_circleParam θ hθ.1 hθ.2]
  -- Define the kernel bilinear form `B : C(S¹) → C(S¹) → ℂ` and bound `‖B u v‖ ≤ a_0 ‖u‖ ‖v‖`
  let B (u v : C(SU11Circle, ℂ)) : ℂ :=
    ∫ x : SU11Circle, ∫ y : SU11Circle,
      ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y
      ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle
  have hB_bd (u v : C(SU11Circle, ℂ)) : ‖B u v‖ ≤ su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by
    have hinner_bd (x : SU11Circle) :
        ‖∫ y : SU11Circle, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y
          ∂AddCircle.haarAddCircle‖ ≤ su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by
      calc ‖∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y ∂AddCircle.haarAddCircle‖
          ≤ ∫ y, ‖((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, ‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) * (‖u‖ * ‖v‖) ∂AddCircle.haarAddCircle := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hint_kern_x x).mul_const _) (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              norm_star, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm y)
              (norm_nonneg _) (norm_nonneg u)) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by rw [integral_mul_const, hint_kern_val x]; ring
    calc ‖B u v‖ ≤ ∫ x, ‖∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y
            ∂AddCircle.haarAddCircle‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : SU11Circle, (su11CompWeight σ 0 * ‖u‖ * ‖v‖) ∂AddCircle.haarAddCircle :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _) (ae_of_all _ hinner_bd)
      _ = su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by simp [integral_const]
  -- Left and right sesquilinearity of `B`
  have hint_y (u v : C(SU11Circle, ℂ)) (x : SU11Circle) :
      Integrable (fun y => ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y) AddCircle.haarAddCircle :=
    ((hint_kern_x x).mul_const (‖u‖ * ‖v‖)).mono'
      ((((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.sub continuous_circleToℂ).norm.measurable.pow_const (-1 + 2 * σ))).mul
        measurable_const).mul v.continuous.measurable).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        change ‖((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg u))
          (Real.rpow_nonneg (norm_nonneg _) _))
  have hint_x (u v : C(SU11Circle, ℂ)) :
      Integrable (fun x => ∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y ∂AddCircle.haarAddCircle)
        AddCircle.haarAddCircle := by
    refine Integrable.of_bound ?_ (su11CompWeight σ 0 * ‖u‖ * ‖v‖) (ae_of_all _ fun x => ?_)
    · exact (AEStronglyMeasurable.integral_prod_right' (f := fun p : SU11Circle × SU11Circle =>
        ((‖circleToℂ p.1 - circleToℂ p.2‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u p.1) * v p.2)
        ((((Complex.continuous_ofReal.measurable.comp (((continuous_circleToℂ.comp continuous_fst).sub
          (continuous_circleToℂ.comp continuous_snd)).norm.measurable.pow_const (-1 + 2 * σ))).mul
          (u.continuous.star.comp continuous_fst).measurable).mul (v.continuous.comp continuous_snd).measurable).aestronglyMeasurable))
    · calc ‖∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y ∂AddCircle.haarAddCircle‖
          ≤ ∫ y, ‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) * (‖u‖ * ‖v‖) ∂AddCircle.haarAddCircle :=
            (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hint_kern_x x).mul_const _) (ae_of_all _ fun y => by
                change ‖((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y‖ ≤ _
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_star, mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg u))
                  (Real.rpow_nonneg (norm_nonneg _) _)))
        _ = su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by rw [integral_mul_const, hint_kern_val x]; ring
  have hB_add_right (u v₁ v₂ : C(SU11Circle, ℂ)) : B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    dsimp only [B]
    have hinner (x : SU11Circle) :
        ∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * (v₁ + v₂) y ∂AddCircle.haarAddCircle =
          (∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v₁ y ∂AddCircle.haarAddCircle) +
          (∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v₂ y ∂AddCircle.haarAddCircle) := by
      simp_rw [ContinuousMap.add_apply, mul_add]
      exact integral_add (hint_y u v₁ x) (hint_y u v₂ x)
    simp_rw [hinner]; exact integral_add (hint_x u v₁) (hint_x u v₂)
  have hB_smul_right (u v : C(SU11Circle, ℂ)) (c : ℂ) : B u (c • v) = c * B u v := by
    dsimp only [B]; simp_rw [ContinuousMap.smul_apply, smul_eq_mul,
      show ∀ x y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * (c * v y) =
        c * (((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y) by intros; ring,
      integral_const_mul]
  have hB_add_left (u₁ u₂ v : C(SU11Circle, ℂ)) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    dsimp only [B]
    have hinner (x : SU11Circle) :
        ∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star ((u₁ + u₂) x) * v y ∂AddCircle.haarAddCircle =
          (∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u₁ x) * v y ∂AddCircle.haarAddCircle) +
          (∫ y, ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u₂ x) * v y ∂AddCircle.haarAddCircle) := by
      simp_rw [ContinuousMap.add_apply, star_add, mul_add, add_mul]
      exact integral_add (hint_y u₁ v x) (hint_y u₂ v x)
    simp_rw [hinner]; exact integral_add (hint_x u₁ v) (hint_x u₂ v)
  have hB_smul_left (u v : C(SU11Circle, ℂ)) (c : ℂ) : B (c • u) v = star c * B u v := by
    dsimp only [B]
    have hpt (x y : SU11Circle) :
        ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star ((c • u) x) * v y =
          star c * (((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) * star (u x) * v y) := by
      rw [ContinuousMap.smul_apply, smul_eq_mul, star_mul']; ring
    simp_rw [hpt, integral_const_mul]
  -- Sesquilinearity & continuity of LHS `L u v := ⟪su11CompEmbed (su11ContToL2 u), su11CompEmbed (su11ContToL2 v)⟫`
  let L (u v : C(SU11Circle, ℂ)) : ℂ :=
    ⟪su11CompEmbed σ hσ0 hσ1 (su11ContToL2 u), su11CompEmbed σ hσ0 hσ1 (su11ContToL2 v)⟫_ℂ
  have hL_add_right (u v₁ v₂ : C(SU11Circle, ℂ)) : L u (v₁ + v₂) = L u v₁ + L u v₂ := by
    simp [L, su11ContToL2_add, map_add, inner_add_right]
  have hL_smul_right (u v : C(SU11Circle, ℂ)) (c : ℂ) : L u (c • v) = c * L u v := by
    simp [L, su11ContToL2_smul, map_smul, inner_smul_right]
  have hL_add_left (u₁ u₂ v : C(SU11Circle, ℂ)) : L (u₁ + u₂) v = L u₁ v + L u₂ v := by
    simp [L, su11ContToL2_add, map_add, inner_add_left]
  have hL_smul_left (u v : C(SU11Circle, ℂ)) (c : ℂ) : L (c • u) v = star c * L u v := by
    simp [L, su11ContToL2_smul, map_smul, inner_smul_left]
  have hL_bd (u v : C(SU11Circle, ℂ)) : ‖L u v‖ ≤ su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by
    have hb (w : C(SU11Circle, ℂ)) : ‖su11CompEmbed σ hσ0 hσ1 (su11ContToL2 w)‖ ≤ Real.sqrt (su11CompWeight σ 0) * ‖w‖ :=
      (su11CompEmbed_norm_le hσ0 hσ1 _).trans (mul_le_mul_of_nonneg_left (su11ContToL2_norm_le w) (Real.sqrt_nonneg _))
    calc ‖L u v‖ ≤ ‖su11CompEmbed σ hσ0 hσ1 (su11ContToL2 u)‖ * ‖su11CompEmbed σ hσ0 hσ1 (su11ContToL2 v)‖ :=
          norm_inner_le_norm _ _
      _ ≤ (Real.sqrt (su11CompWeight σ 0) * ‖u‖) * (Real.sqrt (su11CompWeight σ 0) * ‖v‖) :=
          mul_le_mul (hb u) (hb v) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      _ = su11CompWeight σ 0 * ‖u‖ * ‖v‖ := by
          rw [show Real.sqrt (su11CompWeight σ 0) * ‖u‖ * (Real.sqrt (su11CompWeight σ 0) * ‖v‖) =
            (Real.sqrt (su11CompWeight σ 0) * Real.sqrt (su11CompWeight σ 0)) * ‖u‖ * ‖v‖ by ring,
            Real.mul_self_sqrt (su11CompWeight_pos_and_le hσ0 hσ1 0).1.le]
  -- Agreement on Fourier basis `fourier m`, `fourier k`, extended to all `C(S¹)` via `span_fourier_closure_eq_top`
  have hfourier_eq (m k : ℤ) : L (fourier (T := 2 * Real.pi) m) (fourier (T := 2 * Real.pi) k) =
      B (fourier (T := 2 * Real.pi) m) (fourier (T := 2 * Real.pi) k) := by
    have hto (n : ℤ) : su11ContToL2 (fourier (T := 2 * Real.pi) n) = su11FourierVec n := Lp.ext <| by
      filter_upwards [su11ContToL2_coeFn (fourier (T := 2 * Real.pi) n),
        coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n)] with x h1 h2; rw [h1, h2]
    dsimp only [L, B]; rw [hto m, hto k]; exact su11CompEmbed_inner_fourier hσ0 hσ1 m k
  have hspan_eq (u v : C(SU11Circle, ℂ))
      (hu : u ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))))
      (hv : v ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) : L u v = B u v := by
    refine Submodule.span_induction (p := fun u _ => L u v = B u v) ?_
      (by
        have hL0 := hL_smul_left 0 v 0; simp only [zero_smul, star_zero, zero_mul] at hL0
        have hB0 := hB_smul_left 0 v 0; simp only [zero_smul, star_zero, zero_mul] at hB0
        rw [hL0, hB0])
      (fun u₁ u₂ _ _ h1 h2 => by rw [hL_add_left, hB_add_left, h1, h2])
      (fun c u₁ _ h1 => by rw [hL_smul_left, hB_smul_left, h1]) hu
    rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction (p := fun v _ => L (fourier m) v = B (fourier m) v)
      (by rintro _ ⟨k, rfl⟩; exact hfourier_eq m k)
      (by
        have hL0 := hL_smul_right (fourier m) 0 0; simp only [zero_smul, zero_mul] at hL0
        have hB0 := hB_smul_right (fourier m) 0 0; simp only [zero_smul, zero_mul] at hB0
        rw [hL0, hB0])
      (fun v₁ v₂ _ _ h1 h2 => by rw [hL_add_right, hB_add_right, h1, h2])
      (fun c v₁ _ h1 => by rw [hL_smul_right, hB_smul_right, h1]) hv
  -- Density of trig polynomials in `C(SU11Circle, ℂ)` (`span_fourier_closure_eq_top`)
  have hdense (w : C(SU11Circle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
      ∃ p ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))), ‖w - p‖ < ε := by
    have htop := span_fourier_closure_eq_top (T := 2 * Real.pi)
    have hmem : w ∈ closure (Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))) : Set C(SU11Circle, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, htop]; trivial
    obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
    exact ⟨p, hp, by simpa only [dist_eq_norm] using hdist⟩
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  let M : ℝ := su11CompWeight σ 0 * (‖f‖ + ‖g‖ + 1) + 1
  have hM_pos : 0 < M := by have := (su11CompWeight_pos_and_le hσ0 hσ1 0).1; positivity
  let δ : ℝ := min 1 (ε / (4 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨p, hp, hfp⟩ := hdense f hδ_pos
  obtain ⟨q, hq, hgq⟩ := hdense g hδ_pos
  have hdiff_L : L f g - L p q = L (f - p) g + L p (g - q) := by
    have h1 := hL_add_left (f - p) p g; rw [sub_add_cancel] at h1
    have h2 := hL_add_right p (g - q) q; rw [sub_add_cancel] at h2
    rw [h1, h2]; ring
  have hdiff_B : B f g - B p q = B (f - p) g + B p (g - q) := by
    have h1 := hB_add_left (f - p) p g; rw [sub_add_cancel] at h1
    have h2 := hB_add_right p (g - q) q; rw [sub_add_cancel] at h2
    rw [h1, h2]; ring
  have hp_bd : ‖p‖ ≤ ‖f‖ + 1 := by
    have h1 : ‖p‖ - ‖f‖ ≤ ‖f - p‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le p f
    linarith [min_le_left 1 (ε / (4 * M))]
  have hstep : L f g - B f g = (L (f - p) g + L p (g - q)) - (B (f - p) g + B p (g - q)) := by
    rw [← hdiff_L, ← hdiff_B, hspan_eq p q hp hq]; ring
  change ‖L f g - B f g‖ ≤ 0 + ε
  rw [hstep, zero_add]
  have hδM : δ * M ≤ ε / 4 := by
    calc δ * M ≤ (ε / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have ha0 : 0 ≤ su11CompWeight σ 0 := (su11CompWeight_pos_and_le hσ0 hσ1 0).1.le
  have hle1 : su11CompWeight σ 0 * ‖g‖ ≤ M := by dsimp only [M]; nlinarith [norm_nonneg f]
  have hle2 : su11CompWeight σ 0 * ‖p‖ ≤ M := by dsimp only [M]; nlinarith [norm_nonneg g]
  have hbd1 : su11CompWeight σ 0 * ‖f - p‖ * ‖g‖ ≤ δ * M := by
    calc su11CompWeight σ 0 * ‖f - p‖ * ‖g‖ = ‖f - p‖ * (su11CompWeight σ 0 * ‖g‖) := by ring
      _ ≤ δ * M := mul_le_mul hfp.le hle1 (mul_nonneg ha0 (norm_nonneg g)) hδ_pos.le
  have hbd2 : su11CompWeight σ 0 * ‖p‖ * ‖g - q‖ ≤ δ * M := by
    calc su11CompWeight σ 0 * ‖p‖ * ‖g - q‖ = ‖g - q‖ * (su11CompWeight σ 0 * ‖p‖) := by ring
      _ ≤ δ * M := mul_le_mul hgq.le hle2 (mul_nonneg ha0 (norm_nonneg p)) hδ_pos.le
  have h1 : ‖L (f - p) g‖ ≤ δ * M := (hL_bd (f - p) g).trans hbd1
  have h2 : ‖L p (g - q)‖ ≤ δ * M := (hL_bd p (g - q)).trans hbd2
  have h3 : ‖B (f - p) g‖ ≤ δ * M := (hB_bd (f - p) g).trans hbd1
  have h4 : ‖B p (g - q)‖ ≤ δ * M := (hB_bd p (g - q)).trans hbd2
  calc ‖(L (f - p) g + L p (g - q)) - (B (f - p) g + B p (g - q))‖
      ≤ ‖L (f - p) g + L p (g - q)‖ + ‖B (f - p) g + B p (g - q)‖ := norm_sub_le _ _
    _ ≤ (‖L (f - p) g‖ + ‖L p (g - q)‖) + (‖B (f - p) g‖ + ‖B p (g - q)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ ε := by linarith

end
end SymmetryPhysics.Spacetime.Wigner
