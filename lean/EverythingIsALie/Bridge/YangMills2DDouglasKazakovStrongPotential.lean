/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovStrongDensity

/-!
# Exact Euler–Lagrange Logarithmic Potential on the Band and Outer Region

This module establishes the master Fubini formula for
`dkLogPotential (dkStrongDensity m) x` via `semicircleCauchyLog`, and proves:

- `dkLogPotential_dkStrongDensity_eq_band`: exact constancy
  `dkLogPotential (dkStrongDensity m) x = (dkArea m / 4) * x² + dkStrongPotentialConst m`
  on the unsaturated band `dkB m ≤ |x| ≤ dkA m`.
- `dkLogPotential_dkStrongDensity_eq_outer`, `dkLogPotential_dkStrongDensity_lt_outer`:
  exact closed-form formula and strict inequality
  `dkLogPotential (dkStrongDensity m) x < (dkArea m / 4) * x² + dkStrongPotentialConst m`
  outside the support (`|x| > dkA m`).
- `continuousOn_dkStrongOuterExcess`: continuity of the outer excess on `[dkA m ^ 2, ∞)`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.GrossWittenWadia
open scoped Real

/-- Midpoint `(a² + b²) / 2` of the squared band `[dkB m ^ 2, dkA m ^ 2]`. -/
noncomputable def dkC (m : ℝ) : ℝ :=
  (dkA m ^ 2 + dkB m ^ 2) / 2

/-- Half-width `(a² - b²) / 2` of the squared band `[dkB m ^ 2, dkA m ^ 2]`. -/
noncomputable def dkR (m : ℝ) : ℝ :=
  (dkA m ^ 2 - dkB m ^ 2) / 2

/-- Constant value of `dkLogPotential (dkStrongDensity m) x - (dkArea m / 4) x²` on `b ≤ |x| ≤ a`. -/
noncomputable def dkStrongPotentialConst (m : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2),
    (((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
        (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
      dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)))

/-- Closed-form outer excess `V(√s) - (A / 4) s - C_m` for `s ≥ a²`. -/
noncomputable def dkStrongOuterExcess (m s : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2),
    (dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
      semicircleCauchyLogOuterExcess ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ((s - dkC m) / dkR m)

/-! ### Section 1: Shared Helpers and Master Fubini Potential Formula -/

lemma dkR_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < dkR m := by
  unfold dkR; nlinarith [dkB_pos hm0 hm1, dkB_lt_dkA hm0 hm1]

lemma joukowskyQ_eq_sqrt_ratio {a b u : ℝ} (hb : 0 < b) (hba : b < a) (hu : u ≤ b ^ 2) :
    joukowskyQ (((a ^ 2 + b ^ 2) / 2 - u) / ((a ^ 2 - b ^ 2) / 2)) =
      (Real.sqrt (a ^ 2 - u) - Real.sqrt (b ^ 2 - u)) /
        (Real.sqrt (a ^ 2 - u) + Real.sqrt (b ^ 2 - u)) := by
  have hr : 0 < (a ^ 2 - b ^ 2) / 2 := by nlinarith
  have hne : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have hau : 0 < a ^ 2 - u := by nlinarith
  have hbu : 0 ≤ b ^ 2 - u := by linarith
  let A := Real.sqrt (a ^ 2 - u); let B := Real.sqrt (b ^ 2 - u)
  have hA : 0 < A := Real.sqrt_pos.mpr hau
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = a ^ 2 - u := Real.sq_sqrt hau.le
  have hBsq : B ^ 2 = b ^ 2 - u := Real.sq_sqrt hbu
  have hrt : Real.sqrt ((((a ^ 2 + b ^ 2) / 2 - u) / ((a ^ 2 - b ^ 2) / 2)) ^ 2 - 1) =
      A * B / ((a ^ 2 - b ^ 2) / 2) := by
    rw [show A * B = Real.sqrt ((a ^ 2 - u) * (b ^ 2 - u)) from (Real.sqrt_mul hau.le _).symm,
      show (((a ^ 2 + b ^ 2) / 2 - u) / ((a ^ 2 - b ^ 2) / 2)) ^ 2 - 1 =
        ((a ^ 2 - u) * (b ^ 2 - u)) / ((a ^ 2 - b ^ 2) / 2) ^ 2 by field_simp [hne]; ring,
      Real.sqrt_div (mul_nonneg hau.le hbu), Real.sqrt_sq hr.le]
  unfold joukowskyQ; rw [hrt]
  have hsum : 0 < A + B := by linarith
  field_simp [hne, hsum.ne']; nlinarith [hAsq, hBsq]

lemma dkR_mul_sqrt_z_sq_sub_one {m φ : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hφ : φ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    dkR m * Real.sqrt (((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ^ 2 - 1) =
      dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) * (dkB m * Real.cos φ) := by
  have hB := dkB_pos hm0 hm1; have hr := dkR_pos hm0 hm1
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hrz : dkR m * ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) = dkC m - (dkB m * Real.sin φ) ^ 2 :=
    mul_div_cancel₀ _ hr.ne'
  conv_lhs => arg 1; rw [← Real.sqrt_sq hr.le]
  rw [← Real.sqrt_mul (sq_nonneg _),
    show dkR m ^ 2 * (((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ^ 2 - 1) =
      (dkR m * ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)) ^ 2 - dkR m ^ 2 by ring,
    hrz, show (dkC m - (dkB m * Real.sin φ) ^ 2) ^ 2 - dkR m ^ 2 =
      (dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2) * (dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2) by unfold dkC dkR; ring,
    Real.sqrt_mul (by rw [dkA_sq_sub_dkB_sin_sq hm0]; exact mul_nonneg (sq_nonneg _) (one_sub_mul_sin_sq_pos hm1 φ).le),
    sqrt_dkA_sq_sub_dkB_sin_sq hm0 hm1 φ]
  congr 1; rw [show dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2 = (dkB m * Real.cos φ) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ],
    Real.sqrt_sq (mul_nonneg hB.le hcos.le)]

lemma log_abs_sub_intervalIntegrable (s p q : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.log |s - u|) volume p q := by
  have h0 : IntervalIntegrable (fun u : ℝ => Real.log (s - u)) volume p q := by
    have h1 := ((intervalIntegral.intervalIntegrable_log' (a := s - q) (b := s - p)).comp_sub_left s).symm
    rw [sub_sub_cancel, sub_sub_cancel] at h1; exact h1
  simpa [Real.log_abs] using h0

lemma integral_log_abs_sub_sq_trig {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ y in (0 : ℝ)..b, Real.log |x ^ 2 - y ^ 2| =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), b * Real.cos φ * Real.log |x ^ 2 - (b * Real.sin φ) ^ 2|) ∧
    IntervalIntegrable (fun φ => b * Real.cos φ * Real.log |x ^ 2 - (b * Real.sin φ) ^ 2|) volume 0 (Real.pi / 2) := by
  have hlog_int_lo : IntervalIntegrable (fun y : ℝ => Real.log |x ^ 2 - y ^ 2|) volume 0 b := by
    have h2 : IntervalIntegrable (fun y : ℝ => Real.log |x + y|) volume 0 b :=
      (log_abs_sub_intervalIntegrable (-x) 0 b).congr_ae (ae_of_all _ fun y => by
        dsimp only; rw [show -x - y = -(x + y) by ring, abs_neg])
    refine ((log_abs_sub_intervalIntegrable x 0 b).add h2).congr_ae ?_
    have hae1 : ∀ᵐ y ∂volume, y ≠ x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    have hae2 : ∀ᵐ y ∂volume, y ≠ -x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton (-x)
    filter_upwards [ae_restrict_of_ae (hae1.and hae2)] with y ⟨hy1, hy2⟩
    rw [show |x ^ 2 - y ^ 2| = |x - y| * |x + y| by rw [← abs_mul]; congr 1; ring,
      Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hy1.symm)) (abs_ne_zero.mpr fun h => hy2 (by linarith))]
  have himg : (fun φ : ℝ => b * Real.sin φ) '' Ioo 0 (Real.pi / 2) = Ioo 0 b := by
    ext y; constructor
    · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨mul_pos hb (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])), by
        have hlt : Real.sin φ < 1 := by
          linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hpi, Real.sin_pi_div_two]
        nlinarith⟩
    · rintro ⟨h0, hyb⟩
      exact ⟨Real.arcsin (y / b), ⟨Real.arcsin_pos.mpr (div_pos h0 hb), Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hb).mpr hyb)⟩,
        by dsimp only; rw [Real.sin_arcsin (by linarith [div_pos h0 hb]) ((div_lt_one hb).mpr hyb).le, mul_div_cancel₀ _ hb.ne']⟩
  have hderiv : ∀ φ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun t => b * Real.sin t) (b * Real.cos φ) (Ioo 0 (Real.pi / 2)) φ := fun φ _ =>
    ((Real.hasDerivAt_sin φ).const_mul b).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => b * Real.sin t) (Ioo 0 (Real.pi / 2)) := fun s hs t ht hst =>
    Real.injOn_sin ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩ ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
      (mul_left_cancel₀ hb.ne' hst)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ => by
      rw [smul_eq_mul, abs_of_pos (mul_pos hb (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩))]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun y => Real.log |x ^ 2 - y ^ 2|)).mp
      (himg.symm ▸ (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hlog_int_lo)
    exact hcomp.congr_fun (fun φ hφ => by
      dsimp only
      rw [smul_eq_mul, abs_of_pos (mul_pos hb (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩))])
      measurableSet_Ioo

lemma continuousOn_dkStrongPotentialConst_integrand {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ContinuousOn (fun φ => ((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
      dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m))) (Icc 0 (Real.pi / 2)) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have h1 : ContinuousOn (fun φ => ((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) (Icc 0 (Real.pi / 2)) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun φ =>
      mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').continuousOn
  have hq_cont : ContinuousOn (fun φ => joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)) (Icc 0 (Real.pi / 2)) := by
    unfold joukowskyQ; fun_prop
  have hq_pos : ∀ φ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) := fun φ _ => by
    have hw : (dkB m * Real.sin φ) ^ 2 ≤ dkB m ^ 2 := by rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
    unfold dkC dkR; rw [joukowskyQ_eq_sqrt_ratio hB hBA hw]
    have hlt := Real.sqrt_lt_sqrt (by linarith : 0 ≤ dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2)
      (by nlinarith : dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2 < dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2)
    exact div_pos (by linarith) (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2)])
  exact h1.sub ((by fun_prop : Continuous fun φ => dkB m * Real.cos φ).continuousOn.mul
    (hq_cont.log fun φ hφ => (hq_pos φ hφ).ne'))

/-- Master Fubini formula for `dkLogPotential (dkStrongDensity m) x` via `semicircleCauchyLog`. -/
theorem dkLogPotential_dkStrongDensity_eq_integral {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : ℝ) :
    dkLogPotential (dkStrongDensity m) x =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
          ((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m) +
            dkR m * semicircleCauchyLog ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ((x ^ 2 - dkC m) / dkR m)) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have hr := dkR_pos hm0 hm1; have hBA2 : dkB m ^ 2 ≤ dkA m ^ 2 := by nlinarith
  have hlog_int_hi : IntegrableOn (fun u : ℝ => Real.log |x ^ 2 - u|) (Ioo (dkB m ^ 2) (dkA m ^ 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hBA2).mp (log_abs_sub_intervalIntegrable (x ^ 2) (dkB m ^ 2) (dkA m ^ 2))
  have hpot_fold : dkLogPotential (dkStrongDensity m) x =
      (∫ y in (0 : ℝ)..(dkB m), Real.log |x ^ 2 - y ^ 2|) +
        ∫ y in Ioo (dkB m) (dkA m), Real.log |x ^ 2 - y ^ 2| * dkStrongTail m y := by
    have hsupp : ∀ y : ℝ, dkA m < |y| → Real.log |x - y| * dkStrongDensity m y = 0 := fun y hy => by
      rw [dkStrongDensity_eq_zero_of_ge hm0 hm1 hy.le, mul_zero]
    rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support hsupp, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -dkA m ≤ dkA m)]
    have hi_full : IntervalIntegrable (fun y => Real.log |x - y| * dkStrongDensity m y) volume (-dkA m) (dkA m) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -dkA m ≤ dkA m)]
      have hl := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -dkA m ≤ dkA m)).mp
        (log_abs_sub_intervalIntegrable x (-dkA m) (dkA m))
      exact (hl.bdd_mul (c := 1) (dkStrongDensity_csb hm0 hm1).aestronglyMeasurable.restrict
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (dkStrongDensity_nonneg hm0 hm1 y)]
          exact dkStrongDensity_le_one hm0 hm1 y)).congr (ae_of_all _ fun _ => mul_comm _ _)
    have hi_neg := hi_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hA.le⟩))
    have hi_pos := hi_full.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hA.le⟩) right_mem_uIcc)
    have hneg_eq : (∫ y in (-dkA m)..0, Real.log |x - y| * dkStrongDensity m y) =
        ∫ y in (0 : ℝ)..(dkA m), Real.log |x + y| * dkStrongDensity m y := by
      have h := intervalIntegral.integral_comp_neg (fun y => Real.log |x - y| * dkStrongDensity m y) (a := (0 : ℝ)) (b := dkA m)
      simp only [neg_zero, sub_neg_eq_add, dkStrongDensity_even] at h; exact h.symm
    have hi_add : IntervalIntegrable (fun y => Real.log |x + y| * dkStrongDensity m y) volume 0 (dkA m) := by
      have h' : IntervalIntegrable (fun y => Real.log |x - -y| * dkStrongDensity m (-y)) volume (dkA m) 0 := by
        simpa only [neg_one_mul, zero_div, div_neg, div_one, neg_zero, neg_neg] using hi_neg.comp_mul_left (c := (-1 : ℝ))
      exact h'.symm.congr_ae (ae_of_all _ fun y => by dsimp only; rw [sub_neg_eq_add, dkStrongDensity_even])
    have hae_xy : ∀ᵐ y ∂volume, y ≠ x ∧ y ≠ -x :=
      (show ∀ᵐ y ∂volume, y ≠ x by rw [ae_iff]; simp only [not_not]; exact measure_singleton x).and
        (show ∀ᵐ y ∂volume, y ≠ -x by rw [ae_iff]; simp only [not_not]; exact measure_singleton (-x))
    have hmerge_pt : ∀ᵐ y ∂volume,
        Real.log |x + y| * dkStrongDensity m y + Real.log |x - y| * dkStrongDensity m y =
          Real.log |x ^ 2 - y ^ 2| * dkStrongDensity m y := by
      filter_upwards [hae_xy] with y ⟨hy1, hy2⟩
      rw [show |x ^ 2 - y ^ 2| = |x + y| * |x - y| by rw [← abs_mul]; congr 1; ring,
        Real.log_mul (abs_ne_zero.mpr fun h => hy2 (by linarith)) (abs_ne_zero.mpr (sub_ne_zero.mpr hy1.symm))]; ring
    have hi_sq := (hi_add.add hi_pos).congr_ae (ae_restrict_of_ae hmerge_pt)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos, hneg_eq,
      ← intervalIntegral.integral_add hi_add hi_pos,
      intervalIntegral.integral_congr_ae (hmerge_pt.mono fun _ hy _ => hy),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi_sq.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hA.le]; exact ⟨hB.le, hBA.le⟩)))
        (hi_sq.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hA.le]; exact ⟨hB.le, hBA.le⟩) right_mem_uIcc))]
    congr 1
    · rw [intervalIntegral.integral_of_le hB.le, intervalIntegral.integral_of_le hB.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        rw [dkStrongDensity, if_pos (by rw [abs_of_pos hy.1]; exact hy.2.le), mul_one]
    · rw [intervalIntegral.integral_of_le hBA.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        rw [dkStrongDensity, if_neg (by rw [abs_of_pos (lt_trans hB hy.1)]; linarith [hy.1]),
          if_pos (by rw [abs_of_pos (lt_trans hB hy.1)]; exact hy.2)]
  obtain ⟨hlo_trig, hi_trig⟩ := integral_log_abs_sub_sq_trig hB x
  obtain ⟨hfub_eq, hi_tail_phi⟩ := integral_comp_sq_mul_dkStrongTail_and_int hm0 hm1 hlog_int_hi
  rw [hpot_fold, hlo_trig, hfub_eq, ← intervalIntegral.integral_add hi_trig hi_tail_phi,
    intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hae_ne : ∀ᵐ φ ∂volume, φ ∈ Ioo (0 : ℝ) (Real.pi / 2) → x ^ 2 ≠ (dkB m * Real.sin φ) ^ 2 := by
    have hsub : {φ : ℝ | φ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ x ^ 2 = (dkB m * Real.sin φ) ^ 2}.Subsingleton := by
      intro φ₁ h₁ φ₂ h₂
      have hs1 : 0 < dkB m * Real.sin φ₁ := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi h₁.1.1 (by linarith [Real.pi_pos, h₁.1.2]))
      have hs2 : 0 < dkB m * Real.sin φ₂ := mul_pos hB (Real.sin_pos_of_pos_of_lt_pi h₂.1.1 (by linarith [Real.pi_pos, h₂.1.2]))
      exact Real.injOn_sin ⟨by linarith [h₁.1.1, Real.pi_pos], h₁.1.2.le⟩
        ⟨by linarith [h₂.1.1, Real.pi_pos], h₂.1.2.le⟩ (mul_left_cancel₀ hB.ne' (by nlinarith [h₁.2, h₂.2]))
    rw [ae_iff]; simpa only [Classical.not_imp, not_not] using hsub.countable.measure_zero volume
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hae_ne] with φ hne_xw hφ
  have hxw : x ^ 2 ≠ (dkB m * Real.sin φ) ^ 2 := hne_xw hφ
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  let w := (dkB m * Real.sin φ) ^ 2
  have hw : w < dkB m ^ 2 := by
    have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    dsimp only [w]; rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
  let z := (dkC m - w) / dkR m; let ξ := (x ^ 2 - dkC m) / dkR m
  have hz : 1 < z := by dsimp only [z]; rw [one_lt_div hr]; unfold dkC dkR; linarith
  have hrz : dkR m * z = dkC m - w := mul_div_cancel₀ _ hr.ne'
  have hrt := dkR_mul_sqrt_z_sq_sub_one hm0 hm1 hφ
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (fun u => Real.log |x ^ 2 - u| * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2)) / (u - w)) hr.ne' (dkC m)
  rw [show dkR m * (-1) + dkC m = dkB m ^ 2 by unfold dkC dkR; ring,
    show dkR m * 1 + dkC m = dkA m ^ 2 by unfold dkC dkR; ring, smul_eq_mul] at hsub
  have h1 := congrArg (dkR m * ·) hsub; simp only [mul_inv_cancel_left₀ hr.ne'] at h1
  have hu_eq : (1 / Real.pi) * ∫ u in (dkB m ^ 2)..(dkA m ^ 2),
        Real.log |x ^ 2 - u| * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2)) / (u - w) =
      dkR m * (Real.log (dkR m) * (z - Real.sqrt (z ^ 2 - 1)) +
        (1 / Real.pi) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v|) := by
    rw [← h1, show (∫ v in (-1 : ℝ)..1, Real.log |x ^ 2 - (dkR m * v + dkC m)| *
          Real.sqrt ((dkA m ^ 2 - (dkR m * v + dkC m)) * ((dkR m * v + dkC m) - dkB m ^ 2)) / ((dkR m * v + dkC m) - w)) =
        ∫ v in (-1 : ℝ)..1, (Real.log (dkR m) * (Real.sqrt (1 - v ^ 2) / (z + v)) +
          Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v|) by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ v ∂volume, v ≠ ξ := by rw [ae_iff]; simp only [not_not]; exact measure_singleton ξ
      filter_upwards [hae] with v hv _
      have hrad : (dkA m ^ 2 - (dkR m * v + dkC m)) * ((dkR m * v + dkC m) - dkB m ^ 2) = dkR m ^ 2 * (1 - v ^ 2) := by
        unfold dkC dkR; ring
      have hden : (dkR m * v + dkC m) - w = dkR m * (z + v) := by dsimp only [z]; field_simp [hr.ne']; ring
      have hxv : |x ^ 2 - (dkR m * v + dkC m)| = dkR m * |ξ - v| := by
        rw [show x ^ 2 - (dkR m * v + dkC m) = dkR m * (ξ - v) by dsimp only [ξ]; field_simp [hr.ne']; ring,
          abs_mul, abs_of_pos hr]
      rw [hrad, hden, hxv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
        Real.log_mul hr.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hv.symm))]
      field_simp [hr.ne']]
    have hsc_cont : ContinuousOn (fun v => Real.sqrt (1 - v ^ 2) / (z + v)) (uIcc (-1) 1) := by
      rw [uIcc_of_le (by norm_num)]
      exact (by fun_prop : Continuous fun v => Real.sqrt (1 - v ^ 2)).continuousOn.div
        (continuousOn_const.add continuousOn_id) fun v hv => by linarith [hv.1]
    rw [intervalIntegral.integral_add (hsc_cont.const_mul _).intervalIntegrable
        ((log_abs_sub_intervalIntegrable ξ (-1) 1).continuousOn_mul hsc_cont),
      intervalIntegral.integral_const_mul, mul_add, mul_add,
      show 1 / Real.pi * (dkR m * (Real.log (dkR m) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v))) =
        dkR m * (Real.log (dkR m) * ((1 / Real.pi) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v))) by ring,
      semicircle_cauchy_integral hz]; ring
  have hxw_log : Real.log |x ^ 2 - w| = Real.log (dkR m) + Real.log |z + ξ| := by
    have hfac : |x ^ 2 - w| = dkR m * |z + ξ| := by
      rw [show x ^ 2 - w = dkR m * (z + ξ) by dsimp only [z, ξ]; field_simp [hr.ne']; ring, abs_mul, abs_of_pos hr]
    have hne : |z + ξ| ≠ 0 := abs_ne_zero.mpr fun h => hxw (by
      have : x ^ 2 - w = dkR m * (z + ξ) := by dsimp only [z, ξ]; field_simp [hr.ne']; ring
      rw [h, mul_zero] at this; linarith)
    rw [hfac, Real.log_mul hr.ne' hne]
  have hden_ne : dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) ≠ 0 :=
    mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne'
  have hb_eq : dkB m * Real.cos φ = dkR m * Real.sqrt (z ^ 2 - 1) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) := by
    rw [hrt, mul_div_cancel_left₀ _ hden_ne]
  change dkB m * Real.cos φ * Real.log |x ^ 2 - w| +
      1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
        (1 / Real.pi * ∫ u in dkB m ^ 2..dkA m ^ 2,
          Real.log |x ^ 2 - u| * Real.sqrt ((dkA m ^ 2 - u) * (u - dkB m ^ 2)) / (u - w)) =
      1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) * ((dkC m - w) * Real.log (dkR m) + dkR m * semicircleCauchyLog z ξ)
  rw [hu_eq, semicircleCauchyLog, hxw_log, hb_eq, ← hrz]; ring

/-! ### Section 2: Band Equality and Outer Variational Inequality -/

lemma integral_quad_plus_const {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : ℝ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      (x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
        (((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
            (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
          dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)))) =
      (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m := by
  have hA := dkA_pos hm0 hm1
  have hi1 : IntervalIntegrable (fun φ => x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) volume 0 (Real.pi / 2) :=
    (continuous_const.div (by fun_prop) fun φ =>
      mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ => ((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
      (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
      dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m))) volume 0 (Real.pi / 2) :=
    (continuousOn_dkStrongPotentialConst_integrand hm0 hm1).intervalIntegrable_of_Icc (by positivity)
  rw [intervalIntegral.integral_add hi1 hi2]
  congr 1
  have hpull : (∫ φ in (0 : ℝ)..(Real.pi / 2), x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) =
      (x ^ 2 / dkA m) * ellipK m := by
    unfold ellipK; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
  rw [hpull, show x ^ 2 / dkA m = dkDenom m * x ^ 2 by
    unfold dkA; field_simp [(dkDenom_pos (by linarith) hm1).ne'], dkArea]; ring

lemma phi_linear_reduction {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) (Real.pi / 2)) (x : ℝ) :
    let w := (dkB m * Real.sin φ) ^ 2; let z := (dkC m - w) / dkR m; let ξ := (x ^ 2 - dkC m) / dkR m
    1 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) *
        ((dkC m - w) * Real.log (dkR m) + dkR m * (ξ - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z))) =
      x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
        (((dkC m - w) * Real.log (dkR m / 2) - dkC m) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
          dkB m * Real.cos φ * Real.log (joukowskyQ z)) := by
  intro w z ξ
  have hA := dkA_pos hm0 hm1; have hr := dkR_pos hm0 hm1
  have hrz : dkR m * z = dkC m - w := mul_div_cancel₀ _ hr.ne'
  have hrxi : dkR m * ξ = x ^ 2 - dkC m := mul_div_cancel₀ _ hr.ne'
  have hden_ne : dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2) ≠ 0 :=
    mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne'
  have hb_eq : dkB m * Real.cos φ = dkR m * Real.sqrt (z ^ 2 - 1) / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) := by
    rw [dkR_mul_sqrt_z_sq_sub_one hm0 hm1 hφ, mul_div_cancel_left₀ _ hden_ne]
  rw [hb_eq, Real.log_div hr.ne' two_ne_zero, ← hrz]
  field_simp [hden_ne]
  rw [show dkR m * (z * Real.log (dkR m) + (ξ - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z))) =
      dkR m * z * Real.log (dkR m) + dkR m * ξ - dkR m * z * Real.log 2 -
        dkR m * Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z) by ring, hrxi]; ring

/-- Exact Euler–Lagrange constancy on the unsaturated band `dkB m ≤ |x| ≤ dkA m`. -/
theorem dkLogPotential_dkStrongDensity_eq_band {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hlo : dkB m ≤ |x|) (hhi : |x| ≤ dkA m) :
    dkLogPotential (dkStrongDensity m) x = (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m := by
  have hB := dkB_pos hm0 hm1; have hr := dkR_pos hm0 hm1
  have hx2_lo : dkB m ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hB.le hlo 2
  have hx2_hi : x ^ 2 ≤ dkA m ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hhi 2
  have hξ : |(x ^ 2 - dkC m) / dkR m| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]; unfold dkC dkR; constructor <;> linarith
  rw [dkLogPotential_dkStrongDensity_eq_integral hm0 hm1 x, ← integral_quad_plus_const hm0 hm1 x,
    intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hw : (dkB m * Real.sin φ) ^ 2 < dkB m ^ 2 := by
    have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
  have hz : 1 < (dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
  rw [semicircleCauchyLog_eq_of_abs_le_one hz hξ]
  exact phi_linear_reduction hm0 hm1 hφ x

lemma continuousOn_dkStrongOuterExcess_integrand {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : dkA m ^ 2 ≤ s) :
    ContinuousOn (fun φ => (dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
      semicircleCauchyLogOuterExcess ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ((s - dkC m) / dkR m))
      (Icc 0 (Real.pi / 2)) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have hr := dkR_pos hm0 hm1
  have hξ_ge : 1 ≤ (s - dkC m) / dkR m := by rw [one_le_div hr]; unfold dkC dkR; linarith
  have hp0 : 0 < joukowskyQ ((s - dkC m) / dkR m) := by
    rcases eq_or_lt_of_le hξ_ge with heq | hgt
    · rw [← heq]; simp [joukowskyQ]
    · exact joukowskyQ_pos hgt
  have hq_cont : ContinuousOn (fun φ => joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)) (Icc 0 (Real.pi / 2)) := by
    unfold joukowskyQ; fun_prop
  have hq_pos : ∀ φ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) := fun φ _ => by
    have hw : (dkB m * Real.sin φ) ^ 2 ≤ dkB m ^ 2 := by rw [mul_pow]; nlinarith [Real.sin_sq_le_one φ, sq_nonneg (dkB m)]
    unfold dkC dkR; rw [joukowskyQ_eq_sqrt_ratio hB hBA hw]
    have hlt := Real.sqrt_lt_sqrt (by linarith : 0 ≤ dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2)
      (by nlinarith : dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2 < dkA m ^ 2 - (dkB m * Real.sin φ) ^ 2)
    exact div_pos (by linarith) (by linarith [Real.sqrt_nonneg (dkB m ^ 2 - (dkB m * Real.sin φ) ^ 2)])
  have he_cont : ContinuousOn (fun φ => semicircleCauchyLogOuterExcess ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m)
      ((s - dkC m) / dkR m)) (Icc 0 (Real.pi / 2)) := by
    unfold semicircleCauchyLogOuterExcess
    refine (continuousOn_const.sub (by fun_prop)).add
      ((by fun_prop : Continuous fun φ => Real.sqrt (((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ^ 2 - 1)).continuousOn.mul
        ((ContinuousOn.div (continuousOn_const.add hq_cont)
          (continuousOn_const.add (continuousOn_const.mul hq_cont)) fun φ hφ =>
            (by linarith [mul_pos hp0 (hq_pos φ hφ)] : 1 + joukowskyQ ((s - dkC m) / dkR m) *
              joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ≠ 0)).log fun φ hφ =>
            (div_pos (show 0 < joukowskyQ ((s - dkC m) / dkR m) + joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) by linarith [hq_pos φ hφ])
              (show 0 < 1 + joukowskyQ ((s - dkC m) / dkR m) * joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) by linarith [mul_pos hp0 (hq_pos φ hφ)])).ne'))
  exact ((Continuous.div continuous_const (by fun_prop) fun φ =>
    mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').continuousOn.mul he_cont)

/-- Closed-form outer potential formula for `|x| ≥ dkA m`. -/
theorem dkLogPotential_dkStrongDensity_eq_outer {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hge : dkA m ≤ |x|) :
    dkLogPotential (dkStrongDensity m) x =
      (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m + dkStrongOuterExcess m (x ^ 2) := by
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hBA := dkB_lt_dkA hm0 hm1
  have hr := dkR_pos hm0 hm1
  rcases eq_or_lt_of_le hge with heq | hgt
  · have hzero : dkStrongOuterExcess m (x ^ 2) = 0 := by
      unfold dkStrongOuterExcess
      have hx2 : x ^ 2 = dkA m ^ 2 := by rw [← sq_abs x, ← heq]
      have hξ1 : (x ^ 2 - dkC m) / dkR m = 1 := by
        rw [hx2]; unfold dkC dkR; field_simp [(by nlinarith : dkA m ^ 2 - dkB m ^ 2 ≠ 0)]; ring
      simp [hξ1, semicircleCauchyLogOuterExcess, joukowskyQ]
    rw [hzero, add_zero]
    exact dkLogPotential_dkStrongDensity_eq_band hm0 hm1 (heq ▸ hBA.le) heq.symm.le
  · have hx2 : dkA m ^ 2 < x ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hgt hA.le two_ne_zero
    have hξ : 1 < (x ^ 2 - dkC m) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
    have hi_out : IntervalIntegrable (fun φ => (dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
        semicircleCauchyLogOuterExcess ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ((x ^ 2 - dkC m) / dkR m))
        volume 0 (Real.pi / 2) :=
      (continuousOn_dkStrongOuterExcess_integrand hm0 hm1 hx2.le).intervalIntegrable_of_Icc (by positivity)
    have hi_main : IntervalIntegrable (fun φ => x ^ 2 / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) +
        (((dkC m - (dkB m * Real.sin φ) ^ 2) * Real.log (dkR m / 2) - dkC m) /
            (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) -
          dkB m * Real.cos φ * Real.log (joukowskyQ ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m))))
        volume 0 (Real.pi / 2) :=
      ((continuous_const.div (by fun_prop) fun φ =>
        mul_ne_zero hA.ne' (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)).ne').intervalIntegrable _ _).add
        ((continuousOn_dkStrongPotentialConst_integrand hm0 hm1).intervalIntegrable_of_Icc (by positivity))
    rw [dkLogPotential_dkStrongDensity_eq_integral hm0 hm1 x, ← integral_quad_plus_const hm0 hm1 x]
    unfold dkStrongOuterExcess
    rw [← intervalIntegral.integral_add hi_main hi_out,
      intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hw : (dkB m * Real.sin φ) ^ 2 < dkB m ^ 2 := by
      have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
    have hz : 1 < (dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
    rw [semicircleCauchyLog_eq_of_one_lt hz hξ]
    have hlin := phi_linear_reduction hm0 hm1 hφ x
    dsimp only at hlin ⊢; rw [← hlin]; ring

/-- Strict outer Euler–Lagrange inequality for `|x| > dkA m`. -/
theorem dkLogPotential_dkStrongDensity_lt_outer {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hgt : dkA m < |x|) :
    dkLogPotential (dkStrongDensity m) x < (dkArea m / 4) * x ^ 2 + dkStrongPotentialConst m := by
  rw [dkLogPotential_dkStrongDensity_eq_outer hm0 hm1 hgt.le]
  suffices hneg : dkStrongOuterExcess m (x ^ 2) < 0 by linarith
  have hA := dkA_pos hm0 hm1; have hB := dkB_pos hm0 hm1; have hr := dkR_pos hm0 hm1
  have hx2 : dkA m ^ 2 < x ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hgt hA.le two_ne_zero
  have hξ : 1 < (x ^ 2 - dkC m) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
  let f : ℝ → ℝ := fun φ => -((dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2))) *
    semicircleCauchyLogOuterExcess ((dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m) ((x ^ 2 - dkC m) / dkR m))
  have hf_cont : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
    (continuousOn_dkStrongOuterExcess_integrand hm0 hm1 hx2.le).neg
  have hpos_open : ∀ φ ∈ Ico (0 : ℝ) (Real.pi / 2), 0 < f φ := fun φ hφ => by
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hw : (dkB m * Real.sin φ) ^ 2 < dkB m ^ 2 := by
      have hsin1 : Real.sin φ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      rw [mul_pow]; nlinarith [sq_pos_of_pos hB]
    have hz : 1 < (dkC m - (dkB m * Real.sin φ) ^ 2) / dkR m := by rw [one_lt_div hr]; unfold dkC dkR; linarith
    have he := semicircleCauchyLog_outerExcess_neg hz hξ
    have hcoef : 0 < dkR m / (dkA m * Real.sqrt (1 - m * Real.sin φ ^ 2)) :=
      div_pos hr (mul_pos hA (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm1 φ)))
    dsimp only [f]; nlinarith
  have hf_pos : 0 < ∫ φ in (0 : ℝ)..(Real.pi / 2), f φ := by
    refine intervalIntegral.integral_pos (by positivity) hf_cont (fun φ hφ => ?_)
      ⟨0, left_mem_Icc.mpr (by positivity), hpos_open 0 ⟨le_rfl, by positivity⟩⟩
    rcases eq_or_lt_of_le hφ.2 with rfl | hlt
    · have hlim : Tendsto f (nhdsWithin (Real.pi / 2) (Ico 0 (Real.pi / 2))) (𝓝 (f (Real.pi / 2))) :=
        (hf_cont (Real.pi / 2) (right_mem_Icc.mpr (by positivity))).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
      have hne : (nhdsWithin (Real.pi / 2) (Ico (0 : ℝ) (Real.pi / 2))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ico (ne_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))]; exact right_mem_Icc.mpr (by positivity))
      exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hpos_open t ht).le)
    · exact (hpos_open φ ⟨hφ.1.le, hlt⟩).le
  have hneg : dkStrongOuterExcess m (x ^ 2) = -(∫ φ in (0 : ℝ)..(Real.pi / 2), f φ) := by
    unfold dkStrongOuterExcess; rw [← intervalIntegral.integral_neg]; congr 1; funext φ; dsimp only [f]; ring
  linarith

end EverythingIsALie.Bridge.YangMills2D
