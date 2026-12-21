/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovStrongPotential
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Inner Euler–Lagrange Inequality for the Strong-Coupling Douglas–Kazakov Saddle

This module establishes the exact closed-form representation and strict positivity
of the inner excess `dkLogPotential (dkStrongDensity m) x - ((dkArea m / 4) x² + C_m)`
on the saturated plateau `|x| < dkB m` for every modulus `m ∈ (0, 1)`.

## Main results

- `dkStrongInnerElem`, `dkStrongInnerIntegrand`, `dkStrongInnerExcess`: explicit
  parametric decomposition of the inner potential excess on `[0, dkB m ^ 2]`.
- `dkLogPotential_dkStrongDensity_eq_inner`: closed-form inner potential identity
  for `|x| < dkB m`.
- `dkLogPotential_dkStrongDensity_gt_inner`: strict inner Euler–Lagrange inequality
  `(dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m < dkLogPotential (dkStrongDensity m) x`
  for every `|x| < dkB m`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open scoped Real

/-- Elementary box-potential part of the inner excess on `[0, dkB m ^ 2]`. -/
noncomputable def dkStrongInnerElem (m s : ℝ) : ℝ :=
  (dkB m - Real.sqrt s) * Real.log (dkB m - Real.sqrt s) +
    (dkB m + Real.sqrt s) * Real.log (dkB m + Real.sqrt s) - 2 * dkB m

/-- Smooth parametric integrand of the inner excess on `[0, dkB m ^ 2] × [0, π/2]`. -/
noncomputable def dkStrongInnerIntegrand (m s φ : ℝ) : ℝ :=
  (Real.sqrt (dkA m ^ 2 - s) * Real.sqrt (dkB m ^ 2 - s) -
      (dkC m - (dkB m * Real.sin φ) ^ 2) *
        Real.log ((Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
          (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)))) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
    dkB m * Real.cos φ *
      Real.log (2 * dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s)) ^ 2)

/-- Closed-form inner excess `V(√s) - (A / 4) s - C_m` for `s ∈ [0, dkB m ^ 2]`. -/
noncomputable def dkStrongInnerExcess (m s : ℝ) : ℝ :=
  dkStrongInnerElem m s + ∫ φ in (0 : ℝ)..(Real.pi / 2), dkStrongInnerIntegrand m s φ

private lemma inner_ratio_identity {Aw Bw As Bs r : ℝ}
    (hAw : 0 < Aw) (hBw : 0 < Bw) (hAs : 0 < As) (hBs : 0 < Bs) (hr : 0 < r)
    (h1 : Aw ^ 2 - Bw ^ 2 = 2 * r) (h2 : As ^ 2 - Bs ^ 2 = 2 * r) :
    let p := (As - Bs) / (As + Bs); let q := (Aw - Bw) / (Aw + Bw)
    2 * p * q / (r * (1 - p * q) ^ 2) = 2 * r / (Aw * Bs + Bw * As) ^ 2 := by
  intro p q
  have h1pq : 1 - p * q = 2 * (Aw * Bs + Bw * As) / ((As + Bs) * (Aw + Bw)) := by
    dsimp only [p, q]; field_simp [(by linarith : As + Bs ≠ 0), (by linarith : Aw + Bw ≠ 0)]; ring
  rw [h1pq]; dsimp only [p, q]
  field_simp [hr.ne', (by linarith : As + Bs ≠ 0), (by linarith : Aw + Bw ≠ 0), (by positivity : Aw * Bs + Bw * As ≠ 0)]
  nlinarith [h1, h2]

private lemma inner_deriv_alg {Aw Bw As Bs : ℝ}
    (hAw : 0 < Aw) (hBw : 0 ≤ Bw) (hAs : 0 < As) (hBs : 0 < Bs)
    (heq : Aw ^ 2 - Bw ^ 2 = As ^ 2 - Bs ^ 2) :
    -(As ^ 2 + Bw ^ 2) / (Aw * As * Bs) + Bw * (Aw * As + Bw * Bs) / (As * Bs * (Aw * Bs + Bw * As)) =
      -(1 / (Bw + Bs) + Bs / (Aw * (Aw + As))) := by
  field_simp [hAw.ne', hAs.ne', hBs.ne', (by nlinarith : Aw * Bs + Bw * As ≠ 0),
    (by linarith : Bw + Bs ≠ 0), (by linarith : Aw + As ≠ 0)]
  have hid : -((As ^ 2 + Bw ^ 2) * (Aw * Bs + Bw * As)) + Aw * Bw * (Aw * As + Bw * Bs) =
      -(As * Bs * (Aw * As + Bw * Bs)) := by linear_combination Bw * As * heq
  have hcross : (Aw * As + Bw * Bs) * (Bw + Bs) * (Aw + As) =
      (Aw * (Aw + As) + Bs * (Bw + Bs)) * (Aw * Bs + Bw * As) := by linear_combination -(Aw * Bs) * heq
  calc (-((As ^ 2 + Bw ^ 2) * (Aw * Bs + As * Bw)) + Bw * Aw * (As * Aw + Bw * Bs)) * (Bw + Bs) * (Aw + As)
      = (-((As ^ 2 + Bw ^ 2) * (Aw * Bs + Bw * As)) + Aw * Bw * (Aw * As + Bw * Bs)) * (Bw + Bs) * (Aw + As) := by ring
    _ = -(As * Bs * (Aw * As + Bw * Bs)) * (Bw + Bs) * (Aw + As) := by rw [hid]
    _ = -(As * Bs) * ((Aw * As + Bw * Bs) * (Bw + Bs) * (Aw + As)) := by ring
    _ = -(As * Bs) * ((Aw * (Aw + As) + Bs * (Bw + Bs)) * (Aw * Bs + Bw * As)) := by rw [hcross]
    _ = -(As * Bs * (Aw * Bs + As * Bw) * (Aw * (Aw + As) + Bs * (Bw + Bs))) := by ring

private lemma continuousOn_dkStrongInnerIntegrand {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hsb : s < dkB m ^ 2) :
    ContinuousOn (dkStrongInnerIntegrand m s) (Icc 0 (Real.pi / 2)) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1; have hr := dkR_pos hm0 hm1
  have hAs : 0 < Real.sqrt (dkA m ^ 2 - s) := Real.sqrt_pos.mpr (by nlinarith)
  have hBs : 0 < Real.sqrt (dkB m ^ 2 - s) := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hden_pos : ∀ φ ∈ Icc (0 : ℝ) (Real.pi / 2),
      0 < dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s) := fun φ hφ => by
    have h1 : 0 < dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) :=
      mul_pos (mul_pos hA (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ))) hBs
    have h2 : 0 ≤ dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s) :=
      mul_nonneg (mul_nonneg hB.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)) hAs.le
    linarith
  unfold dkStrongInnerIntegrand
  exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun φ _ =>
    mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').add
    ((by fun_prop : Continuous fun φ => dkB m * Real.cos φ).continuousOn.mul
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun φ hφ => (sq_pos_of_pos (hden_pos φ hφ)).ne').log
        fun φ hφ => (div_pos (by positivity) (sq_pos_of_pos (hden_pos φ hφ))).ne'))

/-- Closed-form inner potential formula for `|x| < dkB m`. -/
lemma dkLogPotential_dkStrongDensity_eq_inner {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hlt : |x| < dkB m) :
    dkLogPotential (dkStrongDensity m) x =
      (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m + dkStrongInnerExcess m (x ^ 2) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have hr := dkR_pos hm0 hm1
  have hBA2 : dkB m ^ 2 < dkA m ^ 2 := pow_lt_pow_left₀ hBA hB.le two_ne_zero
  have hs : x ^ 2 < dkB m ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hlt (abs_nonneg x) two_ne_zero
  have hη : 1 < (dkC m - x ^ 2) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
  have hAs : 0 < Real.sqrt (dkA m ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hBs : 0 < Real.sqrt (dkB m ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hp_eq : joukowskyQ ((dkC m - x ^ 2) / dkR m) =
      (Real.sqrt (dkA m ^ 2 - x ^ 2) - Real.sqrt (dkB m ^ 2 - x ^ 2)) /
        (Real.sqrt (dkA m ^ 2 - x ^ 2) + Real.sqrt (dkB m ^ 2 - x ^ 2)) := by
    unfold dkC dkR; exact joukowskyQ_eq_sqrt_ratio hB hBA hs.le
  obtain ⟨hlo_trig, hi_trig⟩ := integral_log_abs_sub_sq_trig hB x
  have hlo_eq : dkStrongInnerElem m (x ^ 2) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), dkB m * Real.cos φ * Real.log |x ^ 2 - (dkB m * Real.sin φ) ^ 2| := by
    unfold dkStrongInnerElem
    have h1 := integral_log_abs_sub_sq (dkB m) (Real.sqrt (x ^ 2))
    rw [Real.sq_sqrt (sq_nonneg x)] at h1; rw [← h1, hlo_trig]
  have hi_smooth : IntervalIntegrable (dkStrongInnerIntegrand m (x ^ 2)) volume 0 (Real.pi / 2) :=
    (continuousOn_dkStrongInnerIntegrand hm0 hm1 hs).intervalIntegrable_of_Icc (by positivity)
  have hi_main : IntervalIntegrable (fun φ => x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
      (((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
        dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m))))
      volume 0 (Real.pi / 2) :=
    ((continuous_const.div (by fun_prop) fun φ =>
      mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').intervalIntegrable _ _).add
      ((continuousOn_dkStrongPotentialConst_integrand hm0 hm1).intervalIntegrable_of_Icc (by positivity))
  rw [dkLogPotential_dkStrongDensity_eq_integral hm0 hm1 x, ← integral_quad_plus_const hm0 hm1 x,
    dkStrongInnerExcess, hlo_eq, ← add_assoc, ← intervalIntegral.integral_add hi_main hi_trig,
    ← intervalIntegral.integral_add (hi_main.add hi_trig) hi_smooth,
    intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hae_ne : ∀ᵐ φ ∂volume, φ ∈ Ioo (0 : ℝ) (Real.pi / 2) → x ^ 2 ≠ (dkB m * Real.sin φ) ^ 2 := by
    have hsub : {φ : ℝ | φ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ x ^ 2 = (dkB m * Real.sin φ) ^ 2}.Subsingleton := by
      intro φ₁ h₁ φ₂ h₂
      have hs1 : 0 < dkB m * Real.sin φ₁ := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi h₁.1.1 (by linarith [Real.pi_pos, h₁.1.2]))
      have hs2 : 0 < dkB m * Real.sin φ₂ := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi h₂.1.1 (by linarith [Real.pi_pos, h₂.1.2]))
      have hsq_eq : (dkB m * Real.sin φ₁) ^ 2 = (dkB m * Real.sin φ₂) ^ 2 := h₁.2.symm.trans h₂.2
      have heq_sin : dkB m * Real.sin φ₁ = dkB m * Real.sin φ₂ := by
        rw [← Real.sqrt_sq hs1.le, ← Real.sqrt_sq hs2.le, hsq_eq]
      exact Real.injOn_sin ⟨by linarith [h₁.1.1, Real.pi_pos], h₁.1.2.le⟩
        ⟨by linarith [h₂.1.1, Real.pi_pos], h₂.1.2.le⟩ (mul_left_cancel₀ hB.ne' heq_sin)
    rw [ae_iff]; simpa only [Classical.not_imp, not_not] using hsub.countable.measure_zero volume
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae_ne] with φ hne_sw hφ
  have hsw : x ^ 2 ≠ (dkB m * Real.sin φ) ^ 2 := hne_sw hφ
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  let w := (dkB m * Real.sin φ) ^ 2
  have hw_sub : dkB m ^ 2 - w = (dkB m * Real.cos φ) ^ 2 := by
    dsimp only [w]; linear_combination -(dkB m ^ 2) * Real.sin_sq_add_cos_sq φ
  have hw : w < dkB m ^ 2 := by linarith [sq_pos_of_pos (mul_pos hB hcos)]
  let z := (dkC m - w) / dkR m; let η := (dkC m - x ^ 2) / dkR m
  have hz : 1 < z := by dsimp only [z]; rw [one_lt_div hr]; unfold dkC dkR; linarith
  have hξ_eq : (x ^ 2 - dkC m) / dkR m = -η := by dsimp only [η]; ring
  rw [hξ_eq, semicircleCauchyLog_eq_of_lt_neg_one hz hη]
  have hlin := phi_linear_reduction hm0 hm1 hφ x; rw [hξ_eq] at hlin
  have hrz : dkR m * z = dkC m - w := mul_div_cancel₀ _ hr.ne'
  have hrη : dkR m * Real.sqrt (η ^ 2 - 1) = Real.sqrt (dkA m ^ 2 - x ^ 2) * Real.sqrt (dkB m ^ 2 - x ^ 2) := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by linarith : 0 ≤ dkA m ^ 2 - x ^ 2)]
    congr 1; rw [show dkR m ^ 2 * (η ^ 2 - 1) = (dkR m * η) ^ 2 - dkR m ^ 2 by ring,
      show dkR m * η = dkC m - x ^ 2 from mul_div_cancel₀ _ hr.ne']; unfold dkC dkR; ring
  have hrt := dkR_mul_sqrt_z_sq_sub_one hm0 hm1 hφ
  have hAw : dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) = Real.sqrt (dkA m ^ 2 - w) :=
    (sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ).symm
  have hBw : dkB m * Real.cos φ = Real.sqrt (dkB m ^ 2 - w) := by
    rw [hw_sub, Real.sqrt_sq (mul_nonneg hB.le hcos.le)]
  have hq_eq : joukowskyQ z = (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) - dkB m * Real.cos φ) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + dkB m * Real.cos φ) := by
    rw [hAw, hBw]; dsimp only [z]; unfold dkC dkR; exact joukowskyQ_eq_sqrt_ratio hB hBA hw.le
  have hrat_eq : 2 * joukowskyQ η * joukowskyQ z / (dkR m * (1 - joukowskyQ η * joukowskyQ z) ^ 2) =
      2 * dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - x ^ 2) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - x ^ 2)) ^ 2 := by
    rw [hp_eq, hq_eq]
    exact inner_ratio_identity (mul_pos hA (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)))
      (mul_pos hB hcos) hAs hBs hr
      (by rw [hAw, hBw, Real.sq_sqrt (by linarith : 0 ≤ dkA m ^ 2 - w), Real.sq_sqrt (by linarith : 0 ≤ dkB m ^ 2 - w)]; unfold dkR; ring)
      (by rw [Real.sq_sqrt (by linarith : 0 ≤ dkA m ^ 2 - x ^ 2), Real.sq_sqrt (sub_pos.mpr hs).le]; unfold dkR; ring)
  have hlog_comb : Real.log |z - η| + Real.log (2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2) =
      Real.log |x ^ 2 - w| + Real.log (2 * dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - x ^ 2) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - x ^ 2)) ^ 2) := by
    have h1 : Real.log |z - η| = Real.log |x ^ 2 - w| - Real.log (dkR m) := by
      rw [show |z - η| = |x ^ 2 - w| / dkR m by rw [show z - η = (x ^ 2 - w) / dkR m by dsimp only [z, η]; ring, abs_div, abs_of_pos hr],
        Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hsw)) hr.ne']
    have hpos_l : 0 < 2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2 := by
      have hp0 := joukowskyQ_pos hη; have hp1 := joukowskyQ_lt_one hη
      have hq0 := joukowskyQ_pos hz; have hq1 := joukowskyQ_lt_one hz
      have h1pq : 0 < 1 - joukowskyQ η * joukowskyQ z := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left hp0.le hp1 hq1.le)
      positivity
    have h2 : Real.log (2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2) - Real.log (dkR m) =
        Real.log (2 * joukowskyQ η * joukowskyQ z / (dkR m * (1 - joukowskyQ η * joukowskyQ z) ^ 2)) := by
      rw [← Real.log_div hpos_l.ne' hr.ne', div_div, mul_comm _ (dkR m)]
    rw [h1, ← hrat_eq, ← h2]; ring
  have hden_ne : dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) ≠ 0 :=
    mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne'
  have hb_eq : dkB m * Real.cos φ = dkR m * Real.sqrt (z ^ 2 - 1) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) := by
    rw [hrt, mul_div_cancel_left₀ _ hden_ne]
  unfold dkStrongInnerIntegrand
  rw [← hp_eq]
  have hmul := congrArg (dkB m * Real.cos φ * ·) hlog_comb
  have hsplit : 1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
      ((dkC m - w) * Real.log (dkR m) + dkR m * ((-η - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z)) +
        Real.sqrt (z ^ 2 - 1) * Real.log |z - η| +
        (Real.sqrt (η ^ 2 - 1) - z * Real.log (joukowskyQ η) +
          Real.sqrt (z ^ 2 - 1) * Real.log (2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2)))) =
      1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
        ((dkC m - w) * Real.log (dkR m) + dkR m * (-η - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z))) +
      dkB m * Real.cos φ * (Real.log |z - η| + Real.log (2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2)) +
      (dkR m * Real.sqrt (η ^ 2 - 1) - (dkR m * z) * Real.log (joukowskyQ η)) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) := by
    rw [hb_eq]; field_simp [hden_ne]; ring
  dsimp only [w, z, η] at hsplit hlin hmul hrη hrz ⊢
  rw [hsplit, hlin, hmul, hrη, hrz]; ring

private lemma dkStrongInnerExcess_b_sq {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    dkStrongInnerExcess m (dkB m ^ 2) = 0 := by
  have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1; have hr := dkR_pos hm0 hm1
  unfold dkStrongInnerExcess dkStrongInnerElem dkStrongInnerIntegrand
  have hrt0 : Real.sqrt (dkB m ^ 2 - dkB m ^ 2) = 0 := by rw [sub_self, Real.sqrt_zero]
  simp_rw [hrt0]
  rw [Real.sqrt_sq hB.le, sub_self, zero_mul, zero_add]
  have hcongr : (∫ φ in (0 : ℝ)..(Real.pi / 2),
      ((Real.sqrt (dkA m ^ 2 - dkB m ^ 2) * 0 -
          (dkC m - (dkB m * Real.sin φ) ^ 2) *
            Real.log ((Real.sqrt (dkA m ^ 2 - dkB m ^ 2) - 0) / (Real.sqrt (dkA m ^ 2 - dkB m ^ 2) + 0))) /
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
        dkB m * Real.cos φ *
          Real.log (2 * dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * 0 +
            dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - dkB m ^ 2)) ^ 2))) =
      -(∫ φ in (0 : ℝ)..(Real.pi / 2), dkB m * Real.cos φ * Real.log |dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2|) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have h2r : 2 * dkR m = dkA m ^ 2 - dkB m ^ 2 := by unfold dkR; ring
    have hsq : Real.sqrt (dkA m ^ 2 - dkB m ^ 2) ^ 2 = dkA m ^ 2 - dkB m ^ 2 := Real.sq_sqrt (by nlinarith)
    have hrat : 2 * dkR m / (dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - dkB m ^ 2)) ^ 2 =
        1 / (dkB m * Real.cos φ) ^ 2 := by
      rw [mul_pow, hsq, h2r]; field_simp [(by nlinarith : dkA m ^ 2 - dkB m ^ 2 ≠ 0), (mul_pos hB hcos).ne']
    have habs : |dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2| = (dkB m * Real.cos φ) ^ 2 := by
      rw [show dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2 = (dkB m * Real.cos φ) ^ 2 by
        linear_combination -(dkB m ^ 2) * Real.sin_sq_add_cos_sq φ,
        abs_of_pos (sq_pos_of_pos (mul_pos hB hcos))]
    simp only [mul_zero, sub_zero, add_zero, zero_add,
      div_self (Real.sqrt_pos.mpr (by nlinarith : 0 < dkA m ^ 2 - dkB m ^ 2)).ne',
      Real.log_one, zero_div]
    rw [hrat, habs, one_div, Real.log_inv]; ring
  rw [hcongr, ← (integral_log_abs_sub_sq_trig hB (dkB m)).1, integral_log_abs_sub_sq]; ring

private lemma continuousOn_dkStrongInnerExcess {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ContinuousOn (dkStrongInnerExcess m) (Icc 0 (dkB m ^ 2)) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1; have hr := dkR_pos hm0 hm1
  unfold dkStrongInnerExcess
  have h1 : ContinuousOn (dkStrongInnerElem m) (Icc 0 (dkB m ^ 2)) := by
    unfold dkStrongInnerElem
    exact (((Real.continuous_mul_log.comp (continuous_const.sub Real.continuous_sqrt)).add
      (Real.continuous_mul_log.comp (continuous_const.add Real.continuous_sqrt))).sub continuous_const).continuousOn
  refine h1.add fun s₀ hs₀ => ?_
  let K0 : ℝ := Real.sqrt (dkA m ^ 2 - dkB m ^ 2)
  have hK0 : 0 < K0 := Real.sqrt_pos.mpr (by nlinarith)
  let pmin : ℝ := (dkA m - dkB m) / (dkA m + dkB m)
  have hpmin : 0 < pmin := div_pos (sub_pos.mpr hBA) (by linarith)
  have hM1 : 0 < dkA m * Real.sqrt (1 - m) := mul_pos hA (Real.sqrt_pos.mpr (sub_pos.mpr hm1))
  let B1 : ℝ := (dkA m * dkB m + dkC m * |Real.log pmin|) / (dkA m * Real.sqrt (1 - m))
  let B2 : ℝ → ℝ := fun φ => dkB m * Real.cos φ *
    (|Real.log (2 * dkR m)| + 2 * (|Real.log (dkB m * Real.cos φ * K0)| + |Real.log (2 * dkA m * dkB m)|))
  have hB_int : IntegrableOn (fun φ => B1 + B2 φ) (Ioc 0 (Real.pi / 2)) volume := by
    have hml : ContinuousOn (fun φ => dkB m * Real.cos φ * |Real.log (dkB m * Real.cos φ * K0)|) (Icc 0 (Real.pi / 2)) := by
      have h2 : ContinuousOn (fun φ => |(dkB m * Real.cos φ * K0) * Real.log (dkB m * Real.cos φ * K0)| / K0)
          (Icc 0 (Real.pi / 2)) :=
        (((Real.continuous_mul_log.comp (by fun_prop : Continuous fun φ => dkB m * Real.cos φ * K0)).abs).div_const K0).continuousOn
      refine h2.congr fun φ hφ => ?_
      have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      dsimp only
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hB.le hcos) hK0.le),
        show dkB m * Real.cos φ * K0 * |Real.log (dkB m * Real.cos φ * K0)| / K0 =
          dkB m * Real.cos φ * |Real.log (dkB m * Real.cos φ * K0)| * (K0 / K0) by ring,
        div_self hK0.ne', mul_one]
    have hcont : ContinuousOn (fun φ => B1 + B2 φ) (Icc 0 (Real.pi / 2)) := by
      have hrew : (fun φ => B1 + B2 φ) = fun φ => B1 + (dkB m * Real.cos φ * (|Real.log (2 * dkR m)| + 2 * |Real.log (2 * dkA m * dkB m)|) +
          2 * (dkB m * Real.cos φ * |Real.log (dkB m * Real.cos φ * K0)|)) := funext fun φ => by dsimp only [B2]; ring
      rw [hrew]; exact continuousOn_const.add ((by fun_prop : Continuous fun φ => _).continuousOn.add (continuousOn_const.mul hml))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hcont.intervalIntegrable_of_Icc (by positivity))
  have heq : (fun s => ∫ φ in (0 : ℝ)..(Real.pi / 2), dkStrongInnerIntegrand m s φ) =
      fun s => ∫ φ in Ioc (0 : ℝ) (Real.pi / 2), dkStrongInnerIntegrand m s φ :=
    funext fun _ => intervalIntegral.integral_of_le (by positivity)
  rw [heq]
  have hae_set : Ioo (0 : ℝ) (Real.pi / 2) =ᵐ[volume] Ioc (0 : ℝ) (Real.pi / 2) := Ioo_ae_eq_Ioc
  have hae_lt : ∀ᵐ φ ∂(volume.restrict (Ioc (0 : ℝ) (Real.pi / 2))), φ ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
    rw [← Measure.restrict_congr_set hae_set]; exact ae_restrict_mem measurableSet_Ioo
  refine continuousWithinAt_of_dominated (bound := fun φ => B1 + B2 φ) ?_ ?_ hB_int ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hAs : 0 < Real.sqrt (dkA m ^ 2 - s) := Real.sqrt_pos.mpr (by nlinarith [hs.2])
    have hD_open : ∀ φ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        0 < dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) +
          dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s) := fun φ hφ => by
      have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      have h1 : 0 ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) := by positivity
      linarith [mul_pos (mul_pos hB hcos) hAs]
    have hcont_open : ContinuousOn (dkStrongInnerIntegrand m s) (Ioo 0 (Real.pi / 2)) := by
      unfold dkStrongInnerIntegrand
      exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun φ _ =>
        mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').add
        ((by fun_prop : Continuous fun φ => dkB m * Real.cos φ).continuousOn.mul
          ((ContinuousOn.div continuousOn_const (by fun_prop) fun φ hφ =>
            (sq_pos_of_pos (hD_open φ hφ)).ne').log fun φ hφ =>
              (div_pos (by positivity) (sq_pos_of_pos (hD_open φ hφ))).ne'))
    rw [← Measure.restrict_congr_set hae_set]
    exact hcont_open.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hAs_lo : K0 ≤ Real.sqrt (dkA m ^ 2 - s) := Real.sqrt_le_sqrt (by linarith [hs.2])
    have hAs_hi : Real.sqrt (dkA m ^ 2 - s) ≤ dkA m := Real.sqrt_le_iff.mpr ⟨hA.le, by linarith [hs.1]⟩
    have hBs_hi : Real.sqrt (dkB m ^ 2 - s) ≤ dkB m := Real.sqrt_le_iff.mpr ⟨hB.le, by linarith [hs.1]⟩
    have hAs_pos : 0 < Real.sqrt (dkA m ^ 2 - s) := lt_of_lt_of_le hK0 hAs_lo
    have hp_ge : pmin ≤ (Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
        (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)) := by
      have hA2 : Real.sqrt (dkA m ^ 2 - s) ^ 2 = dkA m ^ 2 - s := Real.sq_sqrt (by nlinarith [hs.2])
      have hB2 : Real.sqrt (dkB m ^ 2 - s) ^ 2 = dkB m ^ 2 - s := Real.sq_sqrt (by linarith [hs.2])
      have hsum : 0 < Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s) := by linarith [Real.sqrt_nonneg (dkB m ^ 2 - s)]
      dsimp only [pmin]; rw [div_le_div_iff₀ (by linarith) hsum]
      have hdiff : (Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) *
          (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)) = dkA m ^ 2 - dkB m ^ 2 := by nlinarith [hA2, hB2]
      have hsq_le : (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)) ^ 2 ≤ (dkA m + dkB m) ^ 2 :=
        pow_le_pow_left₀ hsum.le (by linarith) 2
      nlinarith [sub_pos.mpr hBA, hdiff, hsum]
    have hlogp_le : |Real.log ((Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
        (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)))| ≤ |Real.log pmin| := by
      have hp_le : (Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
          (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)) ≤ 1 :=
        (div_le_one (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - s)])).mpr (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - s)])
      have hl1 := Real.log_le_log hpmin hp_ge
      have hl2 : Real.log ((Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
          (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s))) ≤ 0 :=
        Real.log_nonpos (lt_of_lt_of_le hpmin hp_ge).le hp_le
      rw [abs_of_nonpos hl2, abs_of_nonpos (le_trans hl1 hl2)]; linarith
    filter_upwards [hae_lt] with φ hφ
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    rw [Real.norm_eq_abs]; unfold dkStrongInnerIntegrand
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hAw_ge : dkA m * Real.sqrt (1 - m) ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one φ])) hA.le
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hM1 hAw_ge)]
      have hcw_le : |dkC m - (dkB m * Real.sin φ) ^ 2| ≤ dkC m := by
        have hw : (dkB m * Real.sin φ) ^ 2 ≤ dkB m ^ 2 := by rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
        rw [abs_of_nonneg (by unfold dkC; nlinarith)]; linarith [sq_nonneg (dkB m * Real.sin φ)]
      have hnum : |Real.sqrt (dkA m ^ 2 - s) * Real.sqrt (dkB m ^ 2 - s) -
          (dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log ((Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
            (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s)))| ≤ dkA m * dkB m + dkC m * |Real.log pmin| := by
        rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by positivity), abs_mul]
        linarith [mul_le_mul hAs_hi hBs_hi (Real.sqrt_nonneg _) hA.le,
          mul_le_mul hcw_le hlogp_le (abs_nonneg _) (by unfold dkC; positivity)]
      exact (div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hM1 hAw_ge).le).trans
        (div_le_div_of_nonneg_left (by unfold dkC; positivity) hM1 hAw_ge)
    · rw [abs_mul, abs_of_pos (mul_pos hB hcos)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos hB hcos).le
      set D := dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s)
      have hD_lo : dkB m * Real.cos φ * K0 ≤ D := by
        have h1 : 0 ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) := by positivity
        linarith [mul_le_mul_of_nonneg_left hAs_lo (mul_pos hB hcos).le]
      have hD_hi : D ≤ 2 * dkA m * dkB m := by
        have h1 : dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) ≤ dkA m * 1 * dkB m := by
          gcongr; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (Real.sin φ)])
        have h2 : dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s) ≤ dkB m * 1 * dkA m := by
          gcongr; exact Real.cos_le_one φ
        linarith
      have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
      rw [Real.log_div (by positivity) (sq_pos_of_pos hD_pos).ne', Real.log_pow]; push_cast
      have hlD : |Real.log D| ≤ |Real.log (dkB m * Real.cos φ * K0)| + |Real.log (2 * dkA m * dkB m)| := by
        have hlo := Real.log_le_log (by positivity : 0 < dkB m * Real.cos φ * K0) hD_lo
        have hhi := Real.log_le_log hD_pos hD_hi
        rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log (dkB m * Real.cos φ * K0)),
          le_abs_self (Real.log (2 * dkA m * dkB m)), abs_nonneg (Real.log (dkB m * Real.cos φ * K0)),
          abs_nonneg (Real.log (2 * dkA m * dkB m))]
      rw [sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; linarith
  · filter_upwards [hae_lt] with φ hφ
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hAs0 : 0 < Real.sqrt (dkA m ^ 2 - s₀) := Real.sqrt_pos.mpr (by nlinarith [hs₀.2])
    have hp0 : 0 < (Real.sqrt (dkA m ^ 2 - s₀) - Real.sqrt (dkB m ^ 2 - s₀)) /
        (Real.sqrt (dkA m ^ 2 - s₀) + Real.sqrt (dkB m ^ 2 - s₀)) :=
      div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith [hs₀.2]) (by nlinarith)))
        (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - s₀)])
    have hD0 : 0 < dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s₀) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s₀) := by
      have h1 : 0 ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s₀) := by positivity
      linarith [mul_pos (mul_pos hB hcos) hAs0]
    have hc_p : ContinuousAt (fun s => (Real.sqrt (dkA m ^ 2 - s) - Real.sqrt (dkB m ^ 2 - s)) /
        (Real.sqrt (dkA m ^ 2 - s) + Real.sqrt (dkB m ^ 2 - s))) s₀ :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - s₀)])
    have hc_D2 : ContinuousAt (fun s => (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * Real.sqrt (dkB m ^ 2 - s) +
        dkB m * Real.cos φ * Real.sqrt (dkA m ^ 2 - s)) ^ 2) s₀ := by fun_prop
    exact (((((by fun_prop : Continuous fun s => Real.sqrt (dkA m ^ 2 - s) * Real.sqrt (dkB m ^ 2 - s)).continuousAt.sub
      (continuousAt_const.mul (hc_p.log hp0.ne'))).div_const _).add
      (continuousAt_const.mul ((continuousAt_const.div hc_D2 (sq_pos_of_pos hD0).ne').log
        (div_pos (by positivity) (sq_pos_of_pos hD0)).ne')))).continuousWithinAt

private lemma hasDerivAt_dkStrongInnerExcess {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs0 : 0 < s) (hsb : s < dkB m ^ 2) :
    HasDerivAt (dkStrongInnerExcess m)
      (-∫ φ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (dkB m ^ 2 - s) /
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) *
            (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - s)))) s := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1; have hr := dkR_pos hm0 hm1
  have hBA2 : dkB m ^ 2 < dkA m ^ 2 := pow_lt_pow_left₀ hBA hB.le two_ne_zero
  have hxs : Real.sqrt s < dkB m := by rw [← Real.sqrt_sq hB.le]; exact Real.sqrt_lt_sqrt hs0.le hsb
  have hd_elem : HasDerivAt (dkStrongInnerElem m)
      (Real.log ((dkB m + Real.sqrt s) / (dkB m - Real.sqrt s)) / (2 * Real.sqrt s)) s := by
    unfold dkStrongInnerElem
    have hsrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs0.ne'
    have h1 : HasDerivAt (fun t => dkB m - Real.sqrt t) (-(1 / (2 * Real.sqrt s))) s :=
      ((hasDerivAt_const s (dkB m)).fun_sub hsrt).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => dkB m + Real.sqrt t) (1 / (2 * Real.sqrt s)) s :=
      ((hasDerivAt_const s (dkB m)).fun_add hsrt).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t => (dkB m - Real.sqrt t) * Real.log (dkB m - Real.sqrt t))
        ((-(1 / (2 * Real.sqrt s))) * (Real.log (dkB m - Real.sqrt s) + 1)) s := by
      refine (h1.mul (h1.log (by linarith))).congr_deriv ?_
      field_simp [(by linarith : dkB m - Real.sqrt s ≠ 0)]; ring
    have hd2 : HasDerivAt (fun t => (dkB m + Real.sqrt t) * Real.log (dkB m + Real.sqrt t))
        ((1 / (2 * Real.sqrt s)) * (Real.log (dkB m + Real.sqrt s) + 1)) s := by
      refine (h2.mul (h2.log (by positivity))).congr_deriv ?_
      field_simp [(by positivity : dkB m + Real.sqrt s ≠ 0)]
    refine ((hd1.add hd2).sub_const (2 * dkB m)).congr_deriv ?_
    rw [Real.log_div (by positivity) (by linarith)]; ring
  let δ : ℝ := min (s / 2) ((dkB m ^ 2 - s) / 2); have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let U : Set ℝ := Ioo (s - δ) (s + δ); have hU : U ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hU_sub : ∀ t ∈ U, 0 < t ∧ t < dkB m ^ 2 := fun t ht =>
    ⟨by linarith [ht.1, min_le_left (s / 2) ((dkB m ^ 2 - s) / 2)],
     by linarith [ht.2, min_le_right (s / 2) ((dkB m ^ 2 - s) / 2)]⟩
  let Bmin : ℝ := Real.sqrt (dkB m ^ 2 - (s + δ))
  have hBmin : 0 < Bmin := Real.sqrt_pos.mpr (by linarith [min_le_right (s / 2) ((dkB m ^ 2 - s) / 2)])
  have hM1 : 0 < dkA m * Real.sqrt (1 - m) := mul_pos hA (Real.sqrt_pos.mpr (sub_pos.mpr hm1))
  let F' : ℝ → ℝ → ℝ := fun t φ =>
    -(1 / (dkB m * Real.cos φ + Real.sqrt (dkB m ^ 2 - t)) +
      Real.sqrt (dkB m ^ 2 - t) /
        (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) *
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - t))))
  have hF_meas : ∀ᶠ t in 𝓝 s,
      AEStronglyMeasurable (dkStrongInnerIntegrand m t) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    filter_upwards [hU] with t ht
    rw [uIoc_of_le (by positivity)]
    exact ((continuousOn_dkStrongInnerIntegrand hm0 hm1 (hU_sub t ht).2).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hF_int : IntervalIntegrable (dkStrongInnerIntegrand m s) volume 0 (Real.pi / 2) :=
    (continuousOn_dkStrongInnerIntegrand hm0 hm1 hsb).intervalIntegrable_of_Icc (by positivity)
  have hF'_cont : ContinuousOn (F' s) (Icc 0 (Real.pi / 2)) := by
    have hBs : 0 < Real.sqrt (dkB m ^ 2 - s) := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
    have hAs : 0 < Real.sqrt (dkA m ^ 2 - s) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [F']
    exact ((ContinuousOn.div continuousOn_const (by fun_prop) fun φ hφ => by
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
        linarith [mul_nonneg hB.le hcos]).add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun φ _ =>
        mul_ne_zero (mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne') (by positivity))).neg
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    rw [uIoc_of_le (by positivity)]; exact (hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ φ ∂volume, φ ∈ uIoc (0 : ℝ) (Real.pi / 2) → ∀ t ∈ U,
      ‖F' t φ‖ ≤ 1 / Bmin + dkB m / (dkA m * Real.sqrt (1 - m)) ^ 2 := ae_of_all _ fun φ hφ t ht => by
    rw [uIoc_of_le (by positivity)] at hφ
    have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hBs_ge : Bmin ≤ Real.sqrt (dkB m ^ 2 - t) := Real.sqrt_le_sqrt (by linarith [ht.2])
    have hBs_le : Real.sqrt (dkB m ^ 2 - t) ≤ dkB m := Real.sqrt_le_iff.mpr ⟨hB.le, by linarith [(hU_sub t ht).1]⟩
    have hAw_ge : dkA m * Real.sqrt (1 - m) ≤ dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one φ])) hA.le
    have hAs_nn : 0 ≤ Real.sqrt (dkA m ^ 2 - t) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_neg, abs_of_nonneg (by positivity)]
    refine add_le_add (one_div_le_one_div_of_le hBmin (by linarith [mul_nonneg hB.le hcos])) ?_
    calc Real.sqrt (dkB m ^ 2 - t) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) *
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - t)))
        ≤ dkB m / (dkA m * Real.sqrt (1 - m) * (dkA m * Real.sqrt (1 - m))) :=
          div_le_div₀ hB.le hBs_le (mul_pos hM1 hM1) (mul_le_mul hAw_ge (by linarith) hM1.le (by linarith))
      _ = dkB m / (dkA m * Real.sqrt (1 - m)) ^ 2 := by ring
  have h_diff : ∀ᵐ φ ∂volume, φ ∈ uIoc (0 : ℝ) (Real.pi / 2) → ∀ t ∈ U,
      HasDerivAt (fun x => dkStrongInnerIntegrand m x φ) (F' t φ) t := ae_of_all _ fun φ hφ t ht => by
    rw [uIoc_of_le (by positivity)] at hφ
    have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have ht_lt : t < dkB m ^ 2 := (hU_sub t ht).2
    set Aw := dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2); set Bw := dkB m * Real.cos φ
    set As := Real.sqrt (dkA m ^ 2 - t) with hAs_def; set Bs := Real.sqrt (dkB m ^ 2 - t) with hBs_def
    have hAs : 0 < As := Real.sqrt_pos.mpr (by linarith); have hBs : 0 < Bs := Real.sqrt_pos.mpr (sub_pos.mpr ht_lt)
    have hAw : 0 < Aw := mul_pos hA (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ))
    have hdAs : HasDerivAt (fun x => Real.sqrt (dkA m ^ 2 - x)) (-(1 / (2 * As))) t :=
      (((hasDerivAt_const t (dkA m ^ 2)).fun_sub (hasDerivAt_id' t)).sqrt (by linarith)).congr_deriv (by rw [← hAs_def]; ring)
    have hdBs : HasDerivAt (fun x => Real.sqrt (dkB m ^ 2 - x)) (-(1 / (2 * Bs))) t :=
      (((hasDerivAt_const t (dkB m ^ 2)).fun_sub (hasDerivAt_id' t)).sqrt (sub_pos.mpr ht_lt).ne').congr_deriv (by rw [← hBs_def]; ring)
    have hAs2 : As ^ 2 = dkA m ^ 2 - t := Real.sq_sqrt (by linarith)
    have hBs2 : Bs ^ 2 = dkB m ^ 2 - t := Real.sq_sqrt (sub_pos.mpr ht_lt).le
    have hAw2 : Aw ^ 2 = dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2 := by
      dsimp only [Aw]
      rw [← sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ, Real.sq_sqrt (by
        rw [dkA_sq_sub_dkB_sin_sq hm0]; exact mul_nonneg (sq_nonneg _) (one_sub_mul_sin_sq_pos hm1 φ).le)]
    have hBw2 : Bw ^ 2 = dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2 := by
      dsimp only [Bw]; linear_combination dkB m ^ 2 * Real.sin_sq_add_cos_sq φ
    have hd_prod : HasDerivAt (fun x => Real.sqrt (dkA m ^ 2 - x) * Real.sqrt (dkB m ^ 2 - x))
        (-(As ^ 2 + Bs ^ 2) / (2 * As * Bs)) t := by
      refine (hdAs.mul hdBs).congr_deriv ?_; rw [← hAs_def, ← hBs_def]; field_simp [hAs.ne', hBs.ne']; ring
    have hlt_BA : Bs < As := Real.sqrt_lt_sqrt (sub_pos.mpr ht_lt).le (by linarith)
    have hd_p : HasDerivAt (fun x => (Real.sqrt (dkA m ^ 2 - x) - Real.sqrt (dkB m ^ 2 - x)) /
        (Real.sqrt (dkA m ^ 2 - x) + Real.sqrt (dkB m ^ 2 - x)))
        ((As - Bs) / (As + Bs) / (As * Bs)) t := by
      refine ((hdAs.fun_sub hdBs).fun_div (hdAs.fun_add hdBs) (by linarith)).congr_deriv ?_
      rw [← hAs_def, ← hBs_def]; field_simp [hAs.ne', hBs.ne', (by linarith : As + Bs ≠ 0)]; ring
    have hd_logp : HasDerivAt (fun x => Real.log ((Real.sqrt (dkA m ^ 2 - x) - Real.sqrt (dkB m ^ 2 - x)) /
        (Real.sqrt (dkA m ^ 2 - x) + Real.sqrt (dkB m ^ 2 - x)))) (1 / (As * Bs)) t := by
      refine (hd_p.log (div_pos (by linarith) (by linarith)).ne').congr_deriv ?_
      rw [← hAs_def, ← hBs_def]
      field_simp [hAs.ne', hBs.ne', (by linarith : As - Bs ≠ 0), (by linarith : As + Bs ≠ 0)]
    have hD_pos : 0 < Aw * Bs + Bw * As :=
      add_pos_of_pos_of_nonneg (mul_pos hAw hBs) (mul_nonneg (mul_nonneg hB.le hcos) hAs.le)
    have hd_D : HasDerivAt (fun x => Aw * Real.sqrt (dkB m ^ 2 - x) + Bw * Real.sqrt (dkA m ^ 2 - x))
        (-(Aw * As + Bw * Bs) / (2 * As * Bs)) t := by
      refine ((hdBs.const_mul Aw).fun_add (hdAs.const_mul Bw)).congr_deriv ?_; field_simp [hAs.ne', hBs.ne']; ring
    have hd_log2 : HasDerivAt (fun x => Real.log (2 * dkR m / (Aw * Real.sqrt (dkB m ^ 2 - x) + Bw * Real.sqrt (dkA m ^ 2 - x)) ^ 2))
        ((Aw * As + Bw * Bs) / (As * Bs * (Aw * Bs + Bw * As))) t := by
      have hlogD : HasDerivAt (fun x => Real.log (2 * dkR m) -
          2 * Real.log (Aw * Real.sqrt (dkB m ^ 2 - x) + Bw * Real.sqrt (dkA m ^ 2 - x)))
          ((Aw * As + Bw * Bs) / (As * Bs * (Aw * Bs + Bw * As))) t := by
        refine ((hasDerivAt_const t (Real.log (2 * dkR m))).fun_sub ((hd_D.log hD_pos.ne').const_mul 2)).congr_deriv ?_
        rw [← hAs_def, ← hBs_def]; field_simp [hAs.ne', hBs.ne', hD_pos.ne']; ring
      refine hlogD.congr_of_eventuallyEq ?_
      filter_upwards [(by fun_prop : ContinuousAt (fun x => Aw * Real.sqrt (dkB m ^ 2 - x) + Bw * Real.sqrt (dkA m ^ 2 - x)) t).eventually
        (lt_mem_nhds hD_pos)] with x hx
      rw [Real.log_div (by positivity) (sq_pos_of_pos hx).ne', Real.log_pow]; push_cast; ring
    have hfull := (((hd_prod.fun_sub (hd_logp.const_mul (dkC m - (dkB m * Real.sin φ) ^ 2))).div_const Aw).fun_add
      (hd_log2.const_mul Bw))
    refine hfull.congr_deriv ?_
    have hcw : (As ^ 2 + Bs ^ 2) / 2 + (dkC m - (dkB m * Real.sin φ) ^ 2) = As ^ 2 + Bw ^ 2 := by
      unfold dkC; linarith [hAs2, hBs2, hBw2]
    have h1 : (-(As ^ 2 + Bs ^ 2) / (2 * As * Bs) - (dkC m - (dkB m * Real.sin φ) ^ 2) * (1 / (As * Bs))) / Aw =
        -(As ^ 2 + Bw ^ 2) / (Aw * As * Bs) := by
      field_simp [hAw.ne', hAs.ne', hBs.ne']; linarith [hcw]
    rw [h1, mul_div_assoc']
    exact inner_deriv_alg hAw (mul_nonneg hB.le hcos) hAs hBs (by linarith [hAw2, hBw2, hAs2, hBs2])
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int hF'_meas
    h_bound intervalIntegrable_const h_diff).2
  have hBs : 0 < Real.sqrt (dkB m ^ 2 - s) := Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hAs : 0 < Real.sqrt (dkA m ^ 2 - s) := Real.sqrt_pos.mpr (by linarith)
  have hi1 : IntervalIntegrable (fun φ => 1 / (dkB m * Real.cos φ + Real.sqrt (dkB m ^ 2 - s))) volume 0 (Real.pi / 2) :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun φ hφ => by
      have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      linarith [mul_nonneg hB.le hcos]).intervalIntegrable_of_Icc (by positivity)
  have hi2 : IntervalIntegrable (fun φ => Real.sqrt (dkB m ^ 2 - s) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - s))))
      volume 0 (Real.pi / 2) :=
    (Continuous.div continuous_const (by fun_prop) fun φ =>
      mul_ne_zero (mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne') (by positivity)).intervalIntegrable _ _
  refine (hd_elem.add hd_int).congr_deriv ?_; dsimp only [F']
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hi1 hi2, integral_one_div_cos_add_sqrt hB hs0 hsb]; ring

/-- Strict inner Euler–Lagrange inequality for `|x| < dkB m`. -/
theorem dkLogPotential_dkStrongDensity_gt_inner {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hlt : |x| < dkB m) :
    (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m < dkLogPotential (dkStrongDensity m) x := by
  rw [dkLogPotential_dkStrongDensity_eq_inner hm0 hm1 hlt]
  suffices hpos : 0 < dkStrongInnerExcess m (x ^ 2) by linarith
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1
  have hs_lt : x ^ 2 < dkB m ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hlt (abs_nonneg x) two_ne_zero
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (dkStrongInnerExcess m)
    (fun s => -∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sqrt (dkB m ^ 2 - s) /
        (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) *
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - s))))
    hs_lt ((continuousOn_dkStrongInnerExcess hm0 hm1).mono (Icc_subset_Icc (sq_nonneg x) le_rfl))
    (fun t ht => hasDerivAt_dkStrongInnerExcess hm0 hm1 (lt_of_le_of_lt (sq_nonneg x) ht.1) ht.2)
  rw [dkStrongInnerExcess_b_sq hm0 hm1, zero_sub] at hslope
  have hBs : 0 < Real.sqrt (dkB m ^ 2 - c) := Real.sqrt_pos.mpr (sub_pos.mpr hc.2)
  have hAs : 0 < Real.sqrt (dkA m ^ 2 - c) := Real.sqrt_pos.mpr (by nlinarith [dkB_lt_dkA hm0 hm1, hc.2])
  have hint_pos : 0 < ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sqrt (dkB m ^ 2 - c) /
        (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) *
          (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) + Real.sqrt (dkA m ^ 2 - c))) := by
    refine intervalIntegral.integral_pos (by positivity)
      ((Continuous.div continuous_const (by fun_prop) fun φ =>
        mul_ne_zero (mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne')
          (by positivity)).continuousOn) (fun φ _ => by positivity)
      ⟨0, left_mem_Icc.mpr (by positivity), ?_⟩
    have h1 : 0 < dkA m * Real.sqrt (1 - m * Real.sin 0 ^ 2) := by
      simp only [Real.sin_zero, zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one, mul_one]; exact hA
    exact div_pos hBs (mul_pos h1 (by linarith))
  have hdiff : 0 < dkB m ^ 2 - x ^ 2 := sub_pos.mpr hs_lt
  have hval := congrArg (· * (dkB m ^ 2 - x ^ 2)) hslope
  rw [div_mul_cancel₀ _ hdiff.ne'] at hval
  nlinarith [mul_pos hint_pos hdiff]

end EverythingIsALie.Bridge.YangMills2D
