/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaAbelKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact Wigner Semicircle Logarithmic Potential

This module evaluates the classical Wigner semicircle logarithmic potential

`wignerLogPotential x = (2 / π) ∫_{-1}^{1} log |x - u| √(1 - u^2) du`

in exact closed form everywhere on `ℝ`:
- for `|x| ≤ 1`: `wignerLogPotential x = x^2 - 1/2 - log 2`;
- for `|x| ≥ 1`: `wignerLogPotential x = x^2 - 1/2 - log 2 - wignerExcess |x|`,
  where `wignerExcess y = y √(y^2 - 1) - log (y + √(y^2 - 1)) > 0` for all `y > 1`.

We also record the elementary semicircle moments `∫_{-1}^1 √(1 - u^2) du = π/2` and
`∫_{-1}^1 u^2 √(1 - u^2) du = π/8`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open MeasureTheory Set Filter Topology Real
open scoped Real

/-- Logarithmic potential of the Wigner semicircle law on `[-1, 1]`. -/
noncomputable def wignerLogPotential (x : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ u in (-1 : ℝ)..1, Real.log |x - u| * Real.sqrt (1 - u ^ 2)

/-- Positive excess potential outside the semicircle support `[-1, 1]`. -/
noncomputable def wignerExcess (y : ℝ) : ℝ :=
  y * Real.sqrt (y ^ 2 - 1) - Real.log (y + Real.sqrt (y ^ 2 - 1))

/-! ### Section 1: Elementary Trigonometric and Abel-Kernel Moments -/

lemma integral_cos_int_mul_add {m : ℤ} (hm : m ≠ 0) (c : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos ((m : ℝ) * α + c) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hderiv : ∀ α ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => Real.sin ((m : ℝ) * t + c) / (m : ℝ))
        (Real.cos ((m : ℝ) * α + c)) α := by
    intro α _
    have h1 : HasDerivAt (fun t => (m : ℝ) * t + c) (m : ℝ) α := by
      simpa using ((hasDerivAt_id α).const_mul (m : ℝ)).add_const c
    have h2 := (Real.hasDerivAt_sin _).comp α h1
    have h3 : HasDerivAt (fun t => Real.sin ((m : ℝ) * t + c) / (m : ℝ))
        (Real.cos ((m : ℝ) * α + c) * (m : ℝ) / (m : ℝ)) α := h2.div_const (m : ℝ)
    exact h3.congr_deriv (mul_div_cancel_right₀ _ hmR)
  have hint : IntervalIntegrable (fun α => Real.cos ((m : ℝ) * α + c)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : (m : ℝ) * Real.pi + c = ((m : ℝ) * (-Real.pi) + c) + (m : ℝ) * (2 * Real.pi) := by ring
  rw [hper, Real.sin_add_int_mul_two_pi, sub_self]

lemma integral_cos_mul_sub_mul_one_sub_cos_two (n : ℕ) (hn : 1 ≤ n) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, Real.cos ((n : ℝ) * (α - β)) * (1 - Real.cos (2 * α)) =
      if n = 2 then -(Real.pi * Real.cos (2 * β)) else 0 := by
  have hrew : ∀ α : ℝ,
      Real.cos ((n : ℝ) * (α - β)) * (1 - Real.cos (2 * α)) =
        Real.cos (((n : ℤ) : ℝ) * α + (-(n : ℝ) * β)) -
        (1 / 2 : ℝ) * Real.cos ((((n : ℤ) + 2 : ℤ) : ℝ) * α + (-(n : ℝ) * β)) -
        (1 / 2 : ℝ) * Real.cos ((((n : ℤ) - 2 : ℤ) : ℝ) * α + (-(n : ℝ) * β)) := by
    intro α
    have h1 : Real.cos (((n : ℤ) + 2 : ℤ) * α + (-(n : ℝ) * β)) =
        Real.cos ((n : ℝ) * (α - β) + 2 * α) := by congr 1; push_cast; ring
    have h2 : Real.cos (((n : ℤ) - 2 : ℤ) * α + (-(n : ℝ) * β)) =
        Real.cos ((n : ℝ) * (α - β) - 2 * α) := by congr 1; push_cast; ring
    have h3 : Real.cos (((n : ℤ) : ℝ) * α + (-(n : ℝ) * β)) = Real.cos ((n : ℝ) * (α - β)) := by
      congr 1; push_cast; ring
    rw [h1, h2, h3, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hrew]
  have hi1 : IntervalIntegrable (fun α => Real.cos (((n : ℤ) : ℝ) * α + (-(n : ℝ) * β)))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun α => Real.cos ((((n : ℤ) + 2 : ℤ) : ℝ) * α + (-(n : ℝ) * β)))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun α => Real.cos ((((n : ℤ) - 2 : ℤ) : ℝ) * α + (-(n : ℝ) * β)))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.sub (hi2.const_mul _)) (hi3.const_mul _),
    intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 := integral_cos_int_mul_add (m := (n : ℤ)) (by omega) (-(n : ℝ) * β)
  have h2 := integral_cos_int_mul_add (m := (n : ℤ) + 2) (by omega) (-(n : ℝ) * β)
  rw [h1, h2]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [↓reduceIte, Nat.cast_ofNat, sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul]
    rw [show -(2 : ℝ) * β = -(2 * β) by ring, Real.cos_neg]
    ring
  · simp only [hn2, ↓reduceIte]
    have h3 := integral_cos_int_mul_add (m := (n : ℤ) - 2) (by omega) (-(n : ℝ) * β)
    rw [h3]; ring

lemma integral_abelLogKernel_one_sub_cos_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, abelLogKernel r (α - β) * (1 - Real.cos (2 * α)) =
      (Real.pi / 2) * r ^ 2 * Real.cos (2 * β) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  let F : ℕ → ℝ → ℝ := fun k α =>
    -(r ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (α - β)) * (1 - Real.cos (2 * α))
  have hpt : ∀ α, abelLogKernel r (α - β) * (1 - Real.cos (2 * α)) = ∑' k : ℕ, F k α := fun α => by
    rw [← (hasSum_abelLogKernel hr0 hr1 (α - β)).tsum_eq, ← tsum_mul_right]
  simp_rw [hpt]
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (-Real.pi) Real.pi)) := fun k => by
    change IntegrableOn (F k) (Ioc (-Real.pi) Real.pi) volume
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    exact ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hgeom : Summable (fun k : ℕ => r ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hF_norm : Summable (fun k : ℕ => ∫ α in Ioc (-Real.pi) Real.pi, ‖F k α‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (hgeom.mul_right (4 * Real.pi))
    calc
      ∫ α in Ioc (-Real.pi) Real.pi, ‖F k α‖
          ≤ ∫ _ in Ioc (-Real.pi) Real.pi, 2 * r ^ (k + 1) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_of_all _ fun α => ?_)
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
            have hdiv : r ^ (k + 1) / (k + 1 : ℝ) ≤ r ^ (k + 1) :=
              div_le_self (pow_nonneg hr0 _) (by linarith)
            have h1c : |1 - Real.cos (2 * α)| ≤ 2 := by
              have := Real.abs_cos_le_one (2 * α); rw [abs_le] at this ⊢; constructor <;> linarith
            calc
              r ^ (k + 1) / (k + 1 : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * (α - β))| *
                  |1 - Real.cos (2 * α)|
                  ≤ r ^ (k + 1) * 1 * 2 := by gcongr; exact Real.abs_cos_le_one _
              _ = 2 * r ^ (k + 1) := by ring
      _ = r ^ (k + 1) * (4 * Real.pi) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_norm).tsum_eq]
  have hterm : ∀ k : ℕ, (∫ α in Ioc (-Real.pi) Real.pi, F k α) =
      if k = 1 then (Real.pi / 2) * r ^ 2 * Real.cos (2 * β) else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le hpi]
    have hpull : (∫ α in -Real.pi..Real.pi, F k α) =
        -(r ^ (k + 1) / (k + 1 : ℝ)) *
          ∫ α in -Real.pi..Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * (α - β)) * (1 - Real.cos (2 * α)) := by
      dsimp only [F]
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hpull, integral_cos_mul_sub_mul_one_sub_cos_two (k + 1) (by omega) β]
    by_cases hk : k = 1
    · subst hk; simp; ring
    · have hk2 : k + 1 ≠ 2 := by omega
      simp [hk, hk2]
  simp_rw [hterm]
  rw [tsum_ite_eq]

lemma integral_logSineKernel_one_sub_cos_two (β : ℝ) :
    ∫ α in -Real.pi..Real.pi, logSineKernel (α - β) * (1 - Real.cos (2 * α)) =
      (Real.pi / 2) * Real.cos (2 * β) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_half : ∀ n, (1 / 2 : ℝ) ≤ rn n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [rn]; linarith
  have hrn_lt : ∀ n, rn n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [rn]; linarith
  have hsin_ae : ∀ᵐ α ∂volume, Real.sin ((α - β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero β] with α hα
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hα
  have hlhs : Tendsto (fun n => ∫ α in -Real.pi..Real.pi,
      abelLogKernel (rn n) (α - β) * (1 - Real.cos (2 * α)))
      atTop (𝓝 (∫ α in -Real.pi..Real.pi, logSineKernel (α - β) * (1 - Real.cos (2 * α)))) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    refine tendsto_integral_of_dominated_convergence
      (fun α => 2 * (|logSineKernel (β - α)| + Real.log 5)) ?_ ?_ ?_ ?_
    · intro n
      exact (((continuous_abelLogKernel (by linarith [hrn_half n]) (hrn_lt n)).comp
        (continuous_id.sub continuous_const)).mul
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · change IntegrableOn (fun α => 2 * (|logSineKernel (β - α)| + Real.log 5))
        (Ioc (-Real.pi) Real.pi) volume
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
      exact ((intervalIntegrable_logSineKernel β (-Real.pi) Real.pi).abs.add
        intervalIntegrable_const).const_mul 2
    · intro n
      filter_upwards [ae_restrict_of_ae hsin_ae] with α hsin
      rw [Real.norm_eq_abs, abs_mul]
      have h1c : |1 - Real.cos (2 * α)| ≤ 2 := by
        have := Real.abs_cos_le_one (2 * α); rw [abs_le] at this ⊢; constructor <;> linarith
      have hsym : logSineKernel (α - β) = logSineKernel (β - α) := by
        simp only [logSineKernel]
        rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
      have habs := abs_abelLogKernel_le (hrn_half n) (hrn_lt n) hsin
      rw [hsym] at habs
      calc
        |abelLogKernel (rn n) (α - β)| * |1 - Real.cos (2 * α)|
            ≤ (|logSineKernel (β - α)| + Real.log 5) * 2 :=
              mul_le_mul habs h1c (abs_nonneg _)
                (add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))
        _ = 2 * (|logSineKernel (β - α)| + Real.log 5) := by ring
    · filter_upwards [ae_restrict_of_ae hsin_ae] with α hsin
      exact (tendsto_abelLogKernel hsin).mul tendsto_const_nhds
  have heq : ∀ n, (∫ α in -Real.pi..Real.pi,
      abelLogKernel (rn n) (α - β) * (1 - Real.cos (2 * α))) =
      (Real.pi / 2) * (rn n) ^ 2 * Real.cos (2 * β) := fun n =>
    integral_abelLogKernel_one_sub_cos_two (by linarith [hrn_half n]) (hrn_lt n) β
  simp_rw [heq] at hlhs
  have hrhs : Tendsto (fun n => (Real.pi / 2) * (rn n) ^ 2 * Real.cos (2 * β))
      atTop (𝓝 ((Real.pi / 2) * Real.cos (2 * β))) := by
    simpa only [rn, one_pow, mul_one] using
      ((tendsto_const_nhds (x := Real.pi / 2)).mul (tendsto_one_sub_inv_add_two.pow 2)).mul_const
        (Real.cos (2 * β))
  exact tendsto_nhds_unique hlhs hrhs

/-! ### Section 2: Semicircle Change of Variables `u = cos α` -/

private lemma image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext u
  constructor
  · rintro ⟨α, ⟨h0, hpi⟩, rfl⟩
    exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi, Real.cos_pi],
      by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0, Real.cos_zero]⟩
  · rintro ⟨hm1, h1⟩
    refine ⟨Real.arccos u, ⟨?_, ?_⟩, Real.cos_arccos hm1.le h1.le⟩
    · exact Real.arccos_pos.mpr h1
    · exact Real.arccos_lt_pi.mpr hm1

/-- Change of variables `u = cos α` for any function weighted by the semicircle density. -/
lemma integral_semicircle_eq_cos (g : ℝ → ℝ) :
    (∫ u in (-1 : ℝ)..1, g u * Real.sqrt (1 - u ^ 2)) =
      ∫ α in (0 : ℝ)..Real.pi, g (Real.cos α) * ((1 - Real.cos (2 * α)) / 2) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← image_cos_Ioo]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α _ => (Real.hasDerivAt_cos α).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsq : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have h2 : Real.sin α ^ 2 = (1 - Real.cos (2 * α)) / 2 := by
    have := Real.cos_two_mul' α
    linarith [Real.sin_sq_add_cos_sq α]
  rw [smul_eq_mul, abs_neg, abs_of_pos hsin, hsq, Real.sqrt_sq hsin.le]
  calc
    Real.sin α * (g (Real.cos α) * Real.sin α) = g (Real.cos α) * Real.sin α ^ 2 := by ring
    _ = g (Real.cos α) * ((1 - Real.cos (2 * α)) / 2) := by rw [h2]

lemma integral_sqrt_one_sub_sq :
    ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) = Real.pi / 2 := by
  have h := integral_semicircle_eq_cos (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  have hc2 : IntervalIntegrable (fun α : ℝ => Real.cos (2 * α)) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun α : ℝ => Real.cos (2 * α))).intervalIntegrable _ _
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hc2,
    intervalIntegral.integral_const, smul_eq_mul]
  have hcos : ∫ α in (0 : ℝ)..Real.pi, Real.cos (2 * α) = 0 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin (2 * t) / 2) (Real.cos (2 * α)) α := fun α _ => by
      have h1 : HasDerivAt (fun t => Real.sin (2 * t) / 2)
          (Real.cos (2 * α) * 2 / 2) α :=
        ((Real.hasDerivAt_sin (2 * α)).comp α
          (by simpa using (hasDerivAt_id α).const_mul (2 : ℝ))).div_const (2 : ℝ)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2]
    simp [Real.sin_two_mul]
  rw [hcos]; ring

lemma integral_sq_mul_sqrt_one_sub_sq :
    ∫ u in (-1 : ℝ)..1, u ^ 2 * Real.sqrt (1 - u ^ 2) = Real.pi / 8 := by
  rw [integral_semicircle_eq_cos (fun u => u ^ 2)]
  have hrew : ∀ α : ℝ, Real.cos α ^ 2 * ((1 - Real.cos (2 * α)) / 2) =
      (1 - Real.cos (4 * α)) / 8 := fun α => by
    have h2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
    have h4 : Real.cos (4 * α) = 2 * Real.cos (2 * α) ^ 2 - 1 := by
      simpa [show 2 * (2 * α) = 4 * α by ring] using Real.cos_two_mul (2 * α)
    nlinarith
  simp_rw [hrew]
  have hc4 : IntervalIntegrable (fun α : ℝ => Real.cos (4 * α)) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun α : ℝ => Real.cos (4 * α))).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hc4,
    intervalIntegral.integral_const, smul_eq_mul]
  have hcos : ∫ α in (0 : ℝ)..Real.pi, Real.cos (4 * α) = 0 := by
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin (4 * t) / 4) (Real.cos (4 * α)) α := fun α _ => by
      have h1 : HasDerivAt (fun t => Real.sin (4 * t) / 4)
          (Real.cos (4 * α) * 4 / 4) α :=
        ((Real.hasDerivAt_sin (4 * α)).comp α
          (by simpa using (hasDerivAt_id α).const_mul (4 : ℝ))).div_const (4 : ℝ)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc4]
    have : (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) := by ring
    simp [this, Real.sin_two_mul]
  rw [hcos]; ring

private lemma integral_one_sub_cos_two :
    ∫ α in -Real.pi..Real.pi, (1 - Real.cos (2 * α)) = 2 * Real.pi := by
  have hc2 : IntervalIntegrable (fun α : ℝ => Real.cos (2 * α)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (fun α : ℝ => Real.cos (2 * α))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hc2,
    intervalIntegral.integral_const, smul_eq_mul]
  have h0 := integral_cos_int_mul_add (m := 2) (by decide) 0
  simp only [Int.cast_ofNat, add_zero] at h0
  rw [h0]; ring

/-! ### Section 3: Exact Closed Form of `wignerLogPotential` -/

private lemma wignerLogPotential_eq_circle {x : ℝ}
    (hint : IntervalIntegrable (fun α => Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)))
      volume 0 Real.pi) :
    wignerLogPotential x =
      (1 / (2 * Real.pi)) * ∫ α in -Real.pi..Real.pi,
        Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)) := by
  have heven : ∀ α, Real.log |x - Real.cos (-α)| * (1 - Real.cos (2 * (-α))) =
      Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)) := fun α => by
    rw [Real.cos_neg, mul_neg, Real.cos_neg]
  have hneg : IntervalIntegrable (fun α => Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)))
      volume (-Real.pi) 0 := by
    have h1 := hint.comp_mul_left (c := (-1 : ℝ))
    have h2 : IntervalIntegrable (fun α => Real.log |x - Real.cos (-α)| * (1 - Real.cos (2 * (-α))))
        volume 0 (-Real.pi) := by
      simpa only [neg_one_mul, zero_div, div_neg, div_one, neg_zero] using h1
    simpa only [heven] using h2.symm
  have hsplit : (∫ α in -Real.pi..Real.pi, Real.log |x - Real.cos α| * (1 - Real.cos (2 * α))) =
      2 * ∫ α in (0 : ℝ)..Real.pi, Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg hint]
    have hleft : (∫ α in -Real.pi..0, Real.log |x - Real.cos α| * (1 - Real.cos (2 * α))) =
        ∫ α in (0 : ℝ)..Real.pi, Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)) := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun α => Real.log |x - Real.cos α| * (1 - Real.cos (2 * α))) (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero, heven] at hsub
      exact hsub.symm
    linarith
  rw [wignerLogPotential, integral_semicircle_eq_cos (fun u => Real.log |x - u|), hsplit]
  have hmul : (fun α : ℝ => Real.log |x - Real.cos α| * ((1 - Real.cos (2 * α)) / 2)) =
      fun α => (Real.log |x - Real.cos α| * (1 - Real.cos (2 * α))) / 2 := funext fun _ => by ring
  rw [hmul, intervalIntegral.integral_div]
  ring

/-- Exact Wigner semicircle logarithmic potential on the support `[-1, 1]`. -/
theorem wignerLogPotential_eq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    wignerLogPotential x = x ^ 2 - 1 / 2 - Real.log 2 := by
  let β : ℝ := Real.arccos x
  have hβ : Real.cos β = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have htrig : ∀ α : ℝ, |x - Real.cos α| =
      (1 / 2 : ℝ) * |2 * Real.sin ((α - β) / 2)| * |2 * Real.sin ((α + β) / 2)| := by
    intro α
    rw [← hβ, Real.cos_sub_cos]
    have h1 : (β - α) / 2 = -((α - β) / 2) := by ring
    have h2 : (β + α) / 2 = (α + β) / 2 := by ring
    rw [h1, h2, Real.sin_neg]
    have halg : -2 * Real.sin ((α + β) / 2) * -Real.sin ((α - β) / 2) =
        (1 / 2 : ℝ) * (2 * Real.sin ((α - β) / 2)) * (2 * Real.sin ((α + β) / 2)) := by ring
    rw [halg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hae_sub : ∀ᵐ α ∂volume, Real.sin ((α - β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero β] with α hα
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hα
  have hae_add : ∀ᵐ α ∂volume, Real.sin ((α + β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero (-β)] with α hα
    rw [show (α + β) / 2 = -((-β - α) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hα
  have hlog_ae : ∀ᵐ α ∂volume,
      Real.log |x - Real.cos α| =
        -Real.log 2 + logSineKernel (α - β) + logSineKernel (α + β) := by
    filter_upwards [hae_sub, hae_add] with α hs ha
    rw [htrig α, Real.log_mul (by positivity) (abs_ne_zero.mpr (mul_ne_zero two_ne_zero ha)),
      Real.log_mul (by norm_num) (abs_ne_zero.mpr (mul_ne_zero two_ne_zero hs)),
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    rfl
  have hint_fn : ∀ a b : ℝ, IntervalIntegrable
      (fun α => (-Real.log 2 + logSineKernel (α - β) + logSineKernel (α + β)) *
        (1 - Real.cos (2 * α))) volume a b := by
    intro a b
    have hcont : Continuous (fun α : ℝ => 1 - Real.cos (2 * α)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have h1 : IntervalIntegrable (fun α => logSineKernel (α - β)) volume a b := by
      refine (intervalIntegrable_logSineKernel β a b).congr_ae (ae_of_all _ fun α => ?_)
      simp only [logSineKernel]
      rw [show (β - α) / 2 = -((α - β) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    have h2 : IntervalIntegrable (fun α => logSineKernel (α + β)) volume a b := by
      refine (intervalIntegrable_logSineKernel (-β) a b).congr_ae (ae_of_all _ fun α => ?_)
      simp only [logSineKernel]
      rw [show (-β - α) / 2 = -((α + β) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    exact ((intervalIntegrable_const.add h1).add h2).mul_continuousOn hcont.continuousOn
  have hint0 : IntervalIntegrable (fun α => Real.log |x - Real.cos α| * (1 - Real.cos (2 * α)))
      volume 0 Real.pi := by
    refine (hint_fn 0 Real.pi).congr_ae ?_
    filter_upwards [ae_restrict_of_ae hlog_ae] with α hα; rw [hα]
  rw [wignerLogPotential_eq_circle hint0]
  have hcongr : (∫ α in -Real.pi..Real.pi, Real.log |x - Real.cos α| * (1 - Real.cos (2 * α))) =
      ∫ α in -Real.pi..Real.pi,
        (-Real.log 2 * (1 - Real.cos (2 * α)) +
         logSineKernel (α - β) * (1 - Real.cos (2 * α)) +
         logSineKernel (α + β) * (1 - Real.cos (2 * α))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hlog_ae] with α hα _; rw [hα]; ring
  rw [hcongr]
  have hcont : Continuous (fun α : ℝ => 1 - Real.cos (2 * α)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hi0 : IntervalIntegrable (fun α => -Real.log 2 * (1 - Real.cos (2 * α)))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun α => logSineKernel (α - β) * (1 - Real.cos (2 * α)))
      volume (-Real.pi) Real.pi := by
    have h1 : IntervalIntegrable (fun α => logSineKernel (α - β)) volume (-Real.pi) Real.pi := by
      refine (intervalIntegrable_logSineKernel β (-Real.pi) Real.pi).congr_ae (ae_of_all _ fun α => ?_)
      simp only [logSineKernel]
      rw [show (β - α) / 2 = -((α - β) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    exact h1.mul_continuousOn hcont.continuousOn
  have hi2 : IntervalIntegrable (fun α => logSineKernel (α + β) * (1 - Real.cos (2 * α)))
      volume (-Real.pi) Real.pi := by
    have h2 : IntervalIntegrable (fun α => logSineKernel (α + β)) volume (-Real.pi) Real.pi := by
      refine (intervalIntegrable_logSineKernel (-β) (-Real.pi) Real.pi).congr_ae (ae_of_all _ fun α => ?_)
      simp only [logSineKernel]
      rw [show (-β - α) / 2 = -((α + β) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    exact h2.mul_continuousOn hcont.continuousOn
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul]
  have hI0 := integral_one_sub_cos_two
  have hI1 := integral_logSineKernel_one_sub_cos_two β
  have hI2 : ∫ α in -Real.pi..Real.pi, logSineKernel (α + β) * (1 - Real.cos (2 * α)) =
      (Real.pi / 2) * Real.cos (2 * β) := by
    simpa [sub_neg_eq_add, mul_neg, Real.cos_neg] using integral_logSineKernel_one_sub_cos_two (-β)
  rw [hI0, hI1, hI2]
  have hcos2 : Real.cos (2 * β) = 2 * x ^ 2 - 1 := by
    rw [Real.cos_two_mul, hβ]
  rw [hcos2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

lemma wignerLogPotential_neg (x : ℝ) : wignerLogPotential (-x) = wignerLogPotential x := by
  unfold wignerLogPotential
  congr 1
  have h := intervalIntegral.integral_comp_neg
    (fun u => Real.log |-x - u| * Real.sqrt (1 - u ^ 2)) (a := (-1 : ℝ)) (b := 1)
  have heq : (fun u : ℝ => Real.log |-x - -u| * Real.sqrt (1 - (-u) ^ 2)) =
      fun u => Real.log |x - u| * Real.sqrt (1 - u ^ 2) := by
    funext u
    rw [show -x - -u = -(x - u) by ring, abs_neg, neg_sq]
  rw [heq, neg_neg] at h
  exact h.symm

/-- Exact Wigner semicircle logarithmic potential outside the support (`|x| ≥ 1`). -/
theorem wignerLogPotential_eq_of_abs_ge_one {x : ℝ} (hx : 1 ≤ |x|) :
    wignerLogPotential x = x ^ 2 - 1 / 2 - Real.log 2 - wignerExcess |x| := by
  suffices hpos : ∀ y : ℝ, 1 ≤ y →
      wignerLogPotential y = y ^ 2 - 1 / 2 - Real.log 2 - wignerExcess y by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx ⊢
      exact hpos x hx
    · rw [abs_of_nonpos h0] at hx ⊢
      rw [← wignerLogPotential_neg x]
      simpa [neg_sq] using hpos (-x) hx
  intro y hy
  rcases eq_or_lt_of_le hy with rfl | hy1
  · rw [wignerLogPotential_eq_of_abs_le_one (by norm_num), wignerExcess]
    simp
  let s : ℝ := Real.sqrt (y ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let R : ℝ := y + s
  let q : ℝ := y - s
  have hR_pos : 0 < R := by linarith
  have hRq : R * q = 1 := by dsimp only [R, q]; nlinarith [hs_sq]
  have hq_pos : 0 < q := by nlinarith [hR_pos, hRq]
  have hq_lt : q < 1 := by
    have hR_gt : 1 < R := by linarith
    nlinarith [hRq, hq_pos]
  have hfactor : ∀ α : ℝ, y - Real.cos α = (R / 2) * (1 - 2 * q * Real.cos α + q ^ 2) := by
    intro α
    have hRq2 : R * q ^ 2 = q := by rw [pow_two, ← mul_assoc, hRq, one_mul]
    have hsum : R + q = 2 * y := by dsimp only [R, q]; ring
    calc
      y - Real.cos α = (R + q) / 2 - 1 * Real.cos α := by linarith
      _ = (R + R * q ^ 2) / 2 - (R * q) * Real.cos α := by rw [hRq, hRq2]
      _ = (R / 2) * (1 - 2 * q * Real.cos α + q ^ 2) := by ring
  have hlog_eq : ∀ α : ℝ,
      Real.log |y - Real.cos α| = Real.log R - Real.log 2 + 2 * abelLogKernel q (α - 0) := by
    intro α
    have hpos_val : 0 < y - Real.cos α := by linarith [Real.cos_le_one α]
    rw [abs_of_pos hpos_val, hfactor α,
      Real.log_mul (by positivity) (one_sub_two_mul_cos_add_sq_pos hq_pos.le hq_lt α).ne',
      Real.log_div hR_pos.ne' two_ne_zero, abelLogKernel, sub_zero]
    ring
  have hcont_log : Continuous (fun α => Real.log |y - Real.cos α|) := by
    simp_rw [hlog_eq]
    exact continuous_const.add (continuous_const.mul
      ((continuous_abelLogKernel hq_pos.le hq_lt).comp (continuous_id.sub continuous_const)))
  have hcont_w : Continuous (fun α : ℝ => 1 - Real.cos (2 * α)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [wignerLogPotential_eq_circle ((hcont_log.mul hcont_w).intervalIntegrable _ _)]
  simp_rw [hlog_eq, add_mul, mul_assoc]
  have hi1 : IntervalIntegrable (fun α => (Real.log R - Real.log 2) * (1 - Real.cos (2 * α)))
      volume (-Real.pi) Real.pi := (continuous_const.mul hcont_w).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun α => 2 * (abelLogKernel q (α - 0) * (1 - Real.cos (2 * α))))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (((continuous_abelLogKernel hq_pos.le hq_lt).comp
      (continuous_id.sub continuous_const)).mul hcont_w)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI0 := integral_one_sub_cos_two
  have hI1 := integral_abelLogKernel_one_sub_cos_two hq_pos.le hq_lt 0
  simp only [mul_zero, Real.cos_zero, mul_one] at hI1
  rw [hI0, hI1]
  have hq2 : q ^ 2 = 2 * y ^ 2 - 1 - 2 * y * s := by
    dsimp only [q]; nlinarith [hs_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [wignerExcess]
  change (1 / (2 * Real.pi)) * ((Real.log R - Real.log 2) * (2 * Real.pi) + 2 * (Real.pi / 2 * q ^ 2)) =
    y ^ 2 - 1 / 2 - Real.log 2 - (y * s - Real.log R)
  field_simp [hpi]
  linarith [hq2]

/-- Strict positivity of `wignerExcess` outside `[-1, 1]`. -/
theorem wignerExcess_pos {y : ℝ} (hy : 1 < y) : 0 < wignerExcess y := by
  have h0 : wignerExcess 1 = 0 := by simp [wignerExcess]
  have hcont : ContinuousOn wignerExcess (Icc 1 y) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_id.mul
        (Real.continuous_sqrt.comp_continuousOn ((continuousOn_id.pow 2).sub continuousOn_const))
    · refine ContinuousOn.log
        (continuousOn_id.add (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_id.pow 2).sub continuousOn_const))) ?_
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have hs : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
  have hderiv : ∀ t ∈ Ioo 1 y, HasDerivAt wignerExcess (2 * Real.sqrt (t ^ 2 - 1)) t := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have hpos : 0 < t ^ 2 - 1 := by nlinarith
    have hs_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hpos
    have hs_sq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt hpos.le
    have hinner : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1))
        (t / Real.sqrt (t ^ 2 - 1)) t :=
      (hinner.sqrt hpos.ne').congr_deriv (by ring)
    have hprod : HasDerivAt (fun x : ℝ => x * Real.sqrt (x ^ 2 - 1))
        (1 * Real.sqrt (t ^ 2 - 1) + t * (t / Real.sqrt (t ^ 2 - 1))) t :=
      (hasDerivAt_id t).mul hsqrt
    have hsum_pos : 0 < t + Real.sqrt (t ^ 2 - 1) := by linarith
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (x ^ 2 - 1)))
        ((1 + t / Real.sqrt (t ^ 2 - 1)) / (t + Real.sqrt (t ^ 2 - 1))) t :=
      ((hasDerivAt_id t).add hsqrt).log hsum_pos.ne'
    refine (hprod.sub hlog).congr_deriv ?_
    field_simp [hs_pos.ne', hsum_pos.ne']
    nlinarith [hs_sq]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope wignerExcess
    (fun t => 2 * Real.sqrt (t ^ 2 - 1)) hy hcont hderiv
  rw [h0, sub_zero] at hslope
  have hcs : 0 < 2 * Real.sqrt (c ^ 2 - 1) := by
    have : 0 < c ^ 2 - 1 := by nlinarith [hc.1]
    positivity
  have hy1 : 0 < y - 1 := by linarith
  have hw : wignerExcess y = 2 * Real.sqrt (c ^ 2 - 1) * (y - 1) := by
    field_simp [hy1.ne'] at hslope
    linarith
  rw [hw]
  positivity

end EverythingIsALie.YangMills2D.GrossWittenWadia
