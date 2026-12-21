/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovPoisson

/-!
# Single-Interval Semicircle Cauchy and Logarithmic Kernel Identities

This module evaluates the single-interval semicircle Cauchy moments on `[-1, 1]`
and `[b², a²]` and the closed-form Cauchy-logarithmic kernel `semicircleCauchyLog`
across all three regimes `|ξ| ≤ 1`, `ξ > 1`, and `ξ < -1`.

## Main results

- `joukowskyQ_pos`, `joukowskyQ_lt_one`, `joukowskyQ_add_inv`, `joukowskyQ_one_sub_sq`:
  algebraic properties of `joukowskyQ z = z - √(z² - 1)` for `z > 1`.
- `semicircle_cauchy_integral`, `interval_cauchy_moment_zero`, `interval_cauchy_moment_one`:
  exact semicircle Cauchy integrals on `[-1, 1]` and `[b², a²]`.
- `semicircleCauchyLog_eq_of_abs_le_one`, `semicircleCauchyLog_eq_of_one_lt`,
  `semicircleCauchyLog_outerExcess_neg`, `semicircleCauchyLog_eq_of_lt_neg_one`:
  exact closed-form evaluation and outer strict negativity of `semicircleCauchyLog`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.GrossWittenWadia
open scoped Real

/-- Joukowsky inverse `q(z) = z - √(z² - 1) ∈ (0, 1)` for `z > 1`. -/
noncomputable def joukowskyQ (z : ℝ) : ℝ :=
  z - Real.sqrt (z ^ 2 - 1)

/-- Single-interval semicircle Cauchy-logarithmic kernel `Φ(z, ξ)`. -/
noncomputable def semicircleCauchyLog (z ξ : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 - 1) * Real.log |z + ξ| +
    (1 / Real.pi) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v|

/-- Outer excess of `semicircleCauchyLog z ξ` over its linear continuation for `z > 1`, `ξ > 1`. -/
noncomputable def semicircleCauchyLogOuterExcess (z ξ : ℝ) : ℝ :=
  -Real.sqrt (ξ ^ 2 - 1) - z * Real.log (joukowskyQ ξ) +
    Real.sqrt (z ^ 2 - 1) *
      Real.log ((joukowskyQ ξ + joukowskyQ z) / (1 + joukowskyQ ξ * joukowskyQ z))

/-! ### Section 3: Semicircle Cauchy Moments and Closed-Form Log Kernel `Φ(z, ξ)` -/

lemma joukowskyQ_pos {z : ℝ} (hz : 1 < z) : 0 < joukowskyQ z := by
  have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h1 : (z + Real.sqrt (z ^ 2 - 1)) * joukowskyQ z = 1 := by unfold joukowskyQ; nlinarith [hsq]
  nlinarith [Real.sqrt_nonneg (z ^ 2 - 1)]

lemma joukowskyQ_lt_one {z : ℝ} (hz : 1 < z) : joukowskyQ z < 1 := by
  have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h1 : (z + Real.sqrt (z ^ 2 - 1)) * joukowskyQ z = 1 := by unfold joukowskyQ; nlinarith [hsq]
  have hgt : 1 < z + Real.sqrt (z ^ 2 - 1) := by linarith [Real.sqrt_pos.mpr (by nlinarith : 0 < z ^ 2 - 1)]
  nlinarith [joukowskyQ_pos hz]

lemma joukowskyQ_add_inv {z : ℝ} (hz : 1 < z) : 1 + joukowskyQ z ^ 2 = 2 * z * joukowskyQ z := by
  have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  unfold joukowskyQ; nlinarith [hsq]

lemma joukowskyQ_one_sub_sq {z : ℝ} (hz : 1 < z) :
    1 - joukowskyQ z ^ 2 = 2 * Real.sqrt (z ^ 2 - 1) * joukowskyQ z := by
  have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  unfold joukowskyQ; nlinarith [hsq]

private noncomputable def cauchyWeight (z α : ℝ) : ℝ :=
  z - Real.cos α - Real.sqrt (z ^ 2 - 1) * poissonKernelNeg (joukowskyQ z) α

private lemma sin_sq_div_add_cos_eq_cauchyWeight {z : ℝ} (hz : 1 < z) (α : ℝ) :
    Real.sin α ^ 2 / (z + Real.cos α) = cauchyWeight z α := by
  have hzc : 0 < z + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hq := joukowskyQ_pos hz
  have hden : 1 + 2 * joukowskyQ z * Real.cos α + joukowskyQ z ^ 2 =
      2 * joukowskyQ z * (z + Real.cos α) := by linarith [joukowskyQ_add_inv hz]
  have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  unfold cauchyWeight poissonKernelNeg
  rw [hden, joukowskyQ_one_sub_sq hz]; field_simp [hzc.ne', hq.ne']; nlinarith [hsq, Real.sin_sq_add_cos_sq α]

private lemma continuous_cauchyWeight {z : ℝ} (hz : 1 < z) : Continuous (cauchyWeight z) :=
  (continuous_const.sub Real.continuous_cos).sub
    (continuous_const.mul (continuous_poissonKernelNeg (joukowskyQ_pos hz).le (joukowskyQ_lt_one hz)))

private lemma integral_cauchyWeight {z : ℝ} (hz : 1 < z) :
    ∫ α in -Real.pi..Real.pi, cauchyWeight z α = 2 * Real.pi * (z - Real.sqrt (z ^ 2 - 1)) := by
  have hq0 := (joukowskyQ_pos hz).le; have hq1 := joukowskyQ_lt_one hz
  have hic : IntervalIntegrable Real.cos volume (-Real.pi) Real.pi := Real.continuous_cos.intervalIntegrable _ _
  have hiP : IntervalIntegrable (fun α => Real.sqrt (z ^ 2 - 1) * poissonKernelNeg (joukowskyQ z) α)
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_poissonKernelNeg hq0 hq1)).intervalIntegrable _ _
  unfold cauchyWeight
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hic) hiP,
    intervalIntegral.integral_sub intervalIntegrable_const hic,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_poissonKernelNeg hq0 hq1,
    show ∫ α in -Real.pi..Real.pi, Real.cos α = 0 from by
      have h0 := integral_cos_int_mul_add (m := 1) one_ne_zero 0
      simp only [Int.cast_one, one_mul, add_zero] at h0; exact h0,
    smul_eq_mul]; ring

private lemma semicircle_cauchy_eq_circle {z : ℝ} (hz : 1 < z) {g : ℝ → ℝ}
    (hint : IntervalIntegrable (fun α => g (Real.cos α) * cauchyWeight z α) volume 0 Real.pi) :
    (1 / Real.pi) * ∫ v in (-1 : ℝ)..1, g v * Real.sqrt (1 - v ^ 2) / (z + v) =
      (1 / (2 * Real.pi)) * ∫ α in -Real.pi..Real.pi, g (Real.cos α) * cauchyWeight z α := by
  have h1 := integral_semicircle_eq_cos (fun v => g v / (z + v))
  have hrew1 : (fun v : ℝ => g v * Real.sqrt (1 - v ^ 2) / (z + v)) =
      fun v => (g v / (z + v)) * Real.sqrt (1 - v ^ 2) := funext fun _ => by ring
  have hrew2 : (fun α : ℝ => g (Real.cos α) / (z + Real.cos α) * ((1 - Real.cos (2 * α)) / 2)) =
      fun α => g (Real.cos α) * cauchyWeight z α := funext fun α => by
    have h2 : (1 - Real.cos (2 * α)) / 2 = Real.sin α ^ 2 := by
      have := Real.cos_two_mul' α; linarith [Real.sin_sq_add_cos_sq α]
    rw [h2, ← sin_sq_div_add_cos_eq_cauchyWeight hz α]; ring
  rw [hrew1, h1, hrew2]
  have heven : ∀ α, g (Real.cos (-α)) * cauchyWeight z (-α) = g (Real.cos α) * cauchyWeight z α := fun α => by
    rw [← sin_sq_div_add_cos_eq_cauchyWeight hz, ← sin_sq_div_add_cos_eq_cauchyWeight hz,
      Real.cos_neg, Real.sin_neg, neg_sq]
  have hneg : IntervalIntegrable (fun α => g (Real.cos α) * cauchyWeight z α) volume (-Real.pi) 0 := by
    have h := hint.comp_mul_left (c := (-1 : ℝ))
    have h' : IntervalIntegrable (fun α => g (Real.cos (-α)) * cauchyWeight z (-α)) volume 0 (-Real.pi) := by
      simpa only [neg_one_mul, zero_div, div_neg, div_one, neg_zero] using h
    simpa only [heven] using h'.symm
  have hsplit : (∫ α in -Real.pi..Real.pi, g (Real.cos α) * cauchyWeight z α) =
      2 * ∫ α in (0 : ℝ)..Real.pi, g (Real.cos α) * cauchyWeight z α := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg hint]
    have hleft := intervalIntegral.integral_comp_neg
      (fun α => g (Real.cos α) * cauchyWeight z α) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero, heven] at hleft; linarith
  rw [hsplit]; ring

/-- Exact semicircle Cauchy integral `(1/π) ∫_{-1}^1 √(1 - v²) / (z + v) dv = z - √(z² - 1)`. -/
theorem semicircle_cauchy_integral {z : ℝ} (hz : 1 < z) :
    (1 / Real.pi) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) =
      z - Real.sqrt (z ^ 2 - 1) := by
  have h := semicircle_cauchy_eq_circle hz (g := fun _ => (1 : ℝ))
    ((continuous_const.mul (continuous_cauchyWeight hz)).intervalIntegrable _ _)
  simp only [one_mul] at h; rw [h, integral_cauchyWeight hz]; field_simp [Real.pi_ne_zero]

/-- Exact zeroth Cauchy moment on `[b², a²]` for `w < b²`. -/
theorem interval_cauchy_moment_zero {a b w : ℝ} (hb : 0 < b) (hba : b < a) (hw : w < b ^ 2) :
    (1 / Real.pi) * ∫ u in (b ^ 2)..(a ^ 2), Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w) =
      (a ^ 2 + b ^ 2) / 2 - w - Real.sqrt ((a ^ 2 - w) * (b ^ 2 - w)) := by
  let c : ℝ := (a ^ 2 + b ^ 2) / 2; let r : ℝ := (a ^ 2 - b ^ 2) / 2
  have hr : 0 < r := by dsimp only [r]; nlinarith
  let z : ℝ := (c - w) / r
  have hz : 1 < z := by dsimp only [z]; rw [one_lt_div hr]; dsimp only [c, r]; linarith
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (fun u => Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w)) hr.ne' c
  rw [show r * (-1) + c = b ^ 2 by dsimp only [c, r]; ring,
    show r * 1 + c = a ^ 2 by dsimp only [c, r]; ring, smul_eq_mul] at hsub
  have h1 := congrArg (r * ·) hsub; simp only [mul_inv_cancel_left₀ hr.ne'] at h1
  have hscaled : (∫ u in (b ^ 2)..(a ^ 2), Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w)) =
      r * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) := by
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext v
    have hrad : (a ^ 2 - (r * v + c)) * ((r * v + c) - b ^ 2) = r ^ 2 * (1 - v ^ 2) := by dsimp only [c, r]; ring
    have hden : (r * v + c) - w = r * (z + v) := by dsimp only [z]; field_simp [hr.ne']; ring
    rw [hrad, hden, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]; field_simp [hr.ne']
  rw [hscaled, ← mul_assoc, mul_comm (1 / Real.pi) r, mul_assoc, semicircle_cauchy_integral hz]
  have hrt : r * Real.sqrt (z ^ 2 - 1) = Real.sqrt ((a ^ 2 - w) * (b ^ 2 - w)) := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r)]
    congr 1; rw [show r ^ 2 * (z ^ 2 - 1) = (r * z) ^ 2 - r ^ 2 by ring, mul_div_cancel₀ _ hr.ne']
    dsimp only [c, r]; ring
  rw [mul_sub, mul_div_cancel₀ _ hr.ne', hrt]

/-- Exact first Cauchy moment on `[b², a²]` for `w < b²`. -/
theorem interval_cauchy_moment_one {a b w : ℝ} (hb : 0 < b) (hba : b < a) (hw : w < b ^ 2) :
    (1 / Real.pi) * ∫ u in (b ^ 2)..(a ^ 2), u * Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w) =
      (a ^ 2 - b ^ 2) ^ 2 / 8 + (a ^ 2 + b ^ 2) / 2 * w - w ^ 2 -
        w * Real.sqrt ((a ^ 2 - w) * (b ^ 2 - w)) := by
  have hba2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hrew : ∀ u ∈ uIcc (b ^ 2) (a ^ 2),
      u * Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w) =
        Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) +
          w * (Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w)) := fun u hu => by
    rw [uIcc_of_le hba2] at hu; field_simp [(by linarith [hu.1] : u - w ≠ 0)]; ring
  have hi1 : IntervalIntegrable (fun u => Real.sqrt ((a ^ 2 - u) * (u - b ^ 2))) volume (b ^ 2) (a ^ 2) :=
    (by fun_prop : Continuous fun u => Real.sqrt ((a ^ 2 - u) * (u - b ^ 2))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => w * (Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) / (u - w)))
      volume (b ^ 2) (a ^ 2) :=
    (ContinuousOn.mul continuousOn_const
      ((by fun_prop : Continuous fun u => Real.sqrt ((a ^ 2 - u) * (u - b ^ 2))).continuousOn.div
        (continuousOn_id.sub continuousOn_const) fun u hu => sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hw hu.1)))).intervalIntegrable_of_Icc hba2
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, mul_add]
  have harea : ∫ u in (b ^ 2)..(a ^ 2), Real.sqrt ((a ^ 2 - u) * (u - b ^ 2)) =
      (Real.pi / 8) * (a ^ 2 - b ^ 2) ^ 2 := by
    let c : ℝ := (a ^ 2 + b ^ 2) / 2; let r : ℝ := (a ^ 2 - b ^ 2) / 2
    have hr : 0 < r := by dsimp only [r]; nlinarith
    have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun u => Real.sqrt ((a ^ 2 - u) * (u - b ^ 2))) hr.ne' c
    rw [show r * (-1) + c = b ^ 2 by dsimp only [c, r]; ring,
      show r * 1 + c = a ^ 2 by dsimp only [c, r]; ring, smul_eq_mul] at hsub
    have h1 := congrArg (r * ·) hsub; simp only [mul_inv_cancel_left₀ hr.ne'] at h1
    rw [← h1, show (∫ v in (-1 : ℝ)..1, Real.sqrt ((a ^ 2 - (r * v + c)) * ((r * v + c) - b ^ 2))) =
        r * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext v
      have hrad : (a ^ 2 - (r * v + c)) * ((r * v + c) - b ^ 2) = r ^ 2 * (1 - v ^ 2) := by dsimp only [c, r]; ring
      rw [hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le],
      GrossWittenWadia.integral_sqrt_one_sub_sq]; dsimp only [r]; ring
  rw [harea, show 1 / Real.pi * (w * ∫ x in b ^ 2..a ^ 2, Real.sqrt ((a ^ 2 - x) * (x - b ^ 2)) / (x - w)) =
      w * ((1 / Real.pi) * ∫ x in b ^ 2..a ^ 2, Real.sqrt ((a ^ 2 - x) * (x - b ^ 2)) / (x - w)) by ring,
    interval_cauchy_moment_zero hb hba hw]; field_simp [Real.pi_ne_zero]; ring

/-- Closed-form evaluation of `semicircleCauchyLog z ξ` inside the band `|ξ| ≤ 1`. -/
theorem semicircleCauchyLog_eq_of_abs_le_one {z ξ : ℝ} (hz : 1 < z) (hξ : |ξ| ≤ 1) :
    semicircleCauchyLog z ξ =
      ξ - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z) := by
  let β : ℝ := Real.arccos ξ
  have hβ : Real.cos β = ξ := Real.cos_arccos (abs_le.mp hξ).1 (abs_le.mp hξ).2
  have hq0 := (joukowskyQ_pos hz).le; have hq1 := joukowskyQ_lt_one hz
  have htrig : ∀ α : ℝ, |ξ - Real.cos α| =
      (1 / 2 : ℝ) * |2 * Real.sin ((α - β) / 2)| * |2 * Real.sin ((α + β) / 2)| := fun α => by
    rw [← hβ, Real.cos_sub_cos, show (β - α) / 2 = -((α - β) / 2) by ring,
      show (β + α) / 2 = (α + β) / 2 by ring, Real.sin_neg,
      show -2 * Real.sin ((α + β) / 2) * -Real.sin ((α - β) / 2) =
        (1 / 2 : ℝ) * (2 * Real.sin ((α - β) / 2)) * (2 * Real.sin ((α + β) / 2)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hae_sub : ∀ᵐ α ∂volume, Real.sin ((α - β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero β] with α hα
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]; exact neg_ne_zero.mpr hα
  have hae_add : ∀ᵐ α ∂volume, Real.sin ((α + β) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero (-β)] with α hα
    rw [show (α + β) / 2 = -((-β - α) / 2) by ring, Real.sin_neg]; exact neg_ne_zero.mpr hα
  have hlog_ae : ∀ᵐ α ∂volume,
      Real.log |ξ - Real.cos α| = -Real.log 2 + logSineKernel (α - β) + logSineKernel (α + β) := by
    filter_upwards [hae_sub, hae_add] with α hs ha
    rw [htrig α, Real.log_mul (by positivity) (abs_ne_zero.mpr (mul_ne_zero two_ne_zero ha)),
      Real.log_mul (by norm_num) (abs_ne_zero.mpr (mul_ne_zero two_ne_zero hs)),
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; rfl
  have hi_ls : ∀ γ a b : ℝ, IntervalIntegrable (fun α => logSineKernel (α - γ)) volume a b := fun γ a b =>
    (intervalIntegrable_logSineKernel γ a b).congr_ae (ae_of_all _ fun α => by
      simp only [logSineKernel]; rw [show (γ - α) / 2 = -((α - γ) / 2) by ring, Real.sin_neg, mul_neg, abs_neg])
  have hi_ls_add : ∀ a b : ℝ, IntervalIntegrable (fun α => logSineKernel (α + β)) volume a b := fun a b =>
    (hi_ls (-β) a b).congr_ae (ae_of_all _ fun α => by dsimp only; rw [sub_neg_eq_add])
  have hint0 : IntervalIntegrable (fun α => Real.log |ξ - Real.cos α| * cauchyWeight z α) volume 0 Real.pi := by
    have h1 : IntervalIntegrable (fun α => (-Real.log 2 + logSineKernel (α - β) + logSineKernel (α + β)) *
        cauchyWeight z α) volume 0 Real.pi :=
      ((intervalIntegrable_const.add (hi_ls β 0 Real.pi)).add (hi_ls_add 0 Real.pi)).mul_continuousOn
        (continuous_cauchyWeight hz).continuousOn
    exact h1.congr_ae (by filter_upwards [ae_restrict_of_ae hlog_ae] with α hα; rw [hα])
  have hrew : (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v|) =
      ∫ v in (-1 : ℝ)..1, Real.log |ξ - v| * Real.sqrt (1 - v ^ 2) / (z + v) := by congr 1; funext v; ring
  rw [semicircleCauchyLog, hrew, semicircle_cauchy_eq_circle hz hint0]
  have hcongr : (∫ α in -Real.pi..Real.pi, Real.log |ξ - Real.cos α| * cauchyWeight z α) =
      ∫ α in -Real.pi..Real.pi, ((-Real.log 2) * cauchyWeight z α +
        logSineKernel (α - β) * cauchyWeight z α + logSineKernel (α + β) * cauchyWeight z α) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hlog_ae] with α hα _; rw [hα]; ring
  have hI_ls : ∀ γ : ℝ, ∫ α in -Real.pi..Real.pi, logSineKernel (α - γ) * cauchyWeight z α =
      Real.pi * Real.cos γ - 2 * Real.pi * Real.sqrt (z ^ 2 - 1) * abelLogKernel (joukowskyQ z) (γ - Real.pi) := fun γ => by
    have hsplit : (fun α => logSineKernel (α - γ) * cauchyWeight z α) = fun α =>
        z * logSineKernel (α - γ) - Real.cos α * logSineKernel (α - γ) -
          Real.sqrt (z ^ 2 - 1) * (poissonKernelNeg (joukowskyQ z) α * logSineKernel (α - γ)) :=
      funext fun α => by unfold cauchyWeight; ring
    have ha := (hi_ls γ (-Real.pi) Real.pi).const_mul z
    have hb := (hi_ls γ (-Real.pi) Real.pi).continuousOn_mul Real.continuous_cos.continuousOn
    have hc := ((hi_ls γ (-Real.pi) Real.pi).continuousOn_mul (continuous_poissonKernelNeg hq0 hq1).continuousOn).const_mul
      (Real.sqrt (z ^ 2 - 1))
    rw [hsplit, intervalIntegral.integral_sub (ha.sub hb) hc, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_logSineKernel_zero γ, integral_cos_mul_logSineKernel γ,
      integral_poissonKernelNeg_mul_logSineKernel hq0 hq1 γ]; ring
  have hi_w0 : IntervalIntegrable (fun α => (-Real.log 2) * cauchyWeight z α) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_cauchyWeight hz)).intervalIntegrable _ _
  have hi_w1 : IntervalIntegrable (fun α => logSineKernel (α - β) * cauchyWeight z α) volume (-Real.pi) Real.pi :=
    (hi_ls β (-Real.pi) Real.pi).mul_continuousOn (continuous_cauchyWeight hz).continuousOn
  have hi_w2 : IntervalIntegrable (fun α => logSineKernel (α + β) * cauchyWeight z α) volume (-Real.pi) Real.pi :=
    (hi_ls_add (-Real.pi) Real.pi).mul_continuousOn (continuous_cauchyWeight hz).continuousOn
  rw [hcongr, intervalIntegral.integral_add (hi_w0.add hi_w1) hi_w2, intervalIntegral.integral_add hi_w0 hi_w1,
    intervalIntegral.integral_const_mul, integral_cauchyWeight hz, hI_ls β,
    show (fun α => logSineKernel (α + β) * cauchyWeight z α) = fun α => logSineKernel (α - (-β)) * cauchyWeight z α by
      funext α; rw [sub_neg_eq_add], hI_ls (-β)]
  have hab : abelLogKernel (joukowskyQ z) (-β - Real.pi) = abelLogKernel (joukowskyQ z) (β - Real.pi) := by
    simp only [abelLogKernel, Real.cos_sub_pi, Real.cos_neg]
  have hzx : 0 < z + ξ := by linarith [(abs_le.mp hξ).1]
  have hlog_ab : 2 * abelLogKernel (joukowskyQ z) (β - Real.pi) =
      Real.log 2 + Real.log (joukowskyQ z) + Real.log (z + ξ) := by
    rw [abelLogKernel, Real.cos_sub_pi, hβ,
      show 1 - 2 * joukowskyQ z * -ξ + joukowskyQ z ^ 2 = 2 * joukowskyQ z * (z + ξ) by linarith [joukowskyQ_add_inv hz],
      Real.log_mul (mul_ne_zero two_ne_zero (joukowskyQ_pos hz).ne') hzx.ne',
      Real.log_mul two_ne_zero (joukowskyQ_pos hz).ne']; ring
  rw [hab, Real.cos_neg, hβ, abs_of_pos hzx]
  have hmul := congrArg (Real.sqrt (z ^ 2 - 1) * ·) hlog_ab
  field_simp [Real.pi_ne_zero]; linarith

private lemma semicircle_cauchy_log_of_abel {z p : ℝ} (hz : 1 < z) (hp0 : 0 < p) (hp1 : p < 1)
    (ξ γ : ℝ) (hlog : ∀ α, Real.log |ξ - Real.cos α| = -Real.log (2 * p) + 2 * abelLogKernel p (α - γ)) :
    (1 / Real.pi) * ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v| =
      -Real.log (2 * p) * (z - Real.sqrt (z ^ 2 - 1)) +
        p * Real.cos γ - 2 * Real.sqrt (z ^ 2 - 1) * abelLogKernel (p * joukowskyQ z) (γ - Real.pi) := by
  have hq0 := (joukowskyQ_pos hz).le; have hq1 := joukowskyQ_lt_one hz
  have hA : Continuous (fun α => abelLogKernel p (α - γ)) :=
    (continuous_abelLogKernel hp0.le hp1).comp (continuous_id.sub continuous_const)
  have hlog_cont : Continuous (fun α => Real.log |ξ - Real.cos α|) := by
    simp_rw [hlog]; exact continuous_const.add (continuous_const.mul hA)
  have hrew : (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) / (z + v) * Real.log |ξ - v|) =
      ∫ v in (-1 : ℝ)..1, Real.log |ξ - v| * Real.sqrt (1 - v ^ 2) / (z + v) := by congr 1; funext v; ring
  rw [hrew, semicircle_cauchy_eq_circle hz ((hlog_cont.mul (continuous_cauchyWeight hz)).intervalIntegrable _ _)]
  have hi1 : IntervalIntegrable (fun α => (-Real.log (2 * p)) * cauchyWeight z α) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (continuous_cauchyWeight hz)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun α => 2 * (abelLogKernel p (α - γ) * cauchyWeight z α)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hA.mul (continuous_cauchyWeight hz))).intervalIntegrable _ _
  have hIab : ∫ α in -Real.pi..Real.pi, abelLogKernel p (α - γ) * cauchyWeight z α =
      Real.pi * p * Real.cos γ - 2 * Real.pi * Real.sqrt (z ^ 2 - 1) * abelLogKernel (p * joukowskyQ z) (γ - Real.pi) := by
    have hsplit : (fun α => abelLogKernel p (α - γ) * cauchyWeight z α) = fun α =>
        z * abelLogKernel p (α - γ) - Real.cos α * abelLogKernel p (α - γ) -
          Real.sqrt (z ^ 2 - 1) * (poissonKernelNeg (joukowskyQ z) α * abelLogKernel p (α - γ)) :=
      funext fun α => by unfold cauchyWeight; ring
    have ha : IntervalIntegrable (fun α => z * abelLogKernel p (α - γ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hA).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun α => Real.cos α * abelLogKernel p (α - γ)) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.mul hA).intervalIntegrable _ _
    have hc : IntervalIntegrable (fun α => Real.sqrt (z ^ 2 - 1) * (poissonKernelNeg (joukowskyQ z) α * abelLogKernel p (α - γ)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((continuous_poissonKernelNeg hq0 hq1).mul hA)).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub (ha.sub hb) hc, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_abelLogKernel_zero hp0.le hp1 γ, integral_cos_mul_abelLogKernel hp0.le hp1 γ,
      integral_poissonKernelNeg_mul_abelLogKernel hq0 hq1 hp0.le hp1 γ]; ring
  rw [show (fun α => Real.log |ξ - Real.cos α| * cauchyWeight z α) =
      fun α => (-Real.log (2 * p)) * cauchyWeight z α + 2 * (abelLogKernel p (α - γ) * cauchyWeight z α) from
    funext fun α => by rw [hlog α]; ring,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cauchyWeight hz, hIab]
  field_simp [Real.pi_ne_zero]; ring

/-- Closed-form evaluation of `semicircleCauchyLog z ξ` in the outer region `1 < ξ`. -/
theorem semicircleCauchyLog_eq_of_one_lt {z ξ : ℝ} (hz : 1 < z) (hξ : 1 < ξ) :
    semicircleCauchyLog z ξ =
      (ξ - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z)) +
        semicircleCauchyLogOuterExcess z ξ := by
  let q := joukowskyQ z; let p := joukowskyQ ξ
  have hq0 := joukowskyQ_pos hz; have hp0 := joukowskyQ_pos hξ; have hp1 := joukowskyQ_lt_one hξ
  have hI := semicircle_cauchy_log_of_abel hz hp0 hp1 ξ 0 fun α => by
    have hpos : 0 < ξ - Real.cos α := by linarith [Real.cos_le_one α]
    have hmul := Real.log_mul (mul_ne_zero two_ne_zero hp0.ne') hpos.ne'
    rw [show 2 * p * (ξ - Real.cos α) = 1 - 2 * p * Real.cos α + p ^ 2 by linarith [joukowskyQ_add_inv hξ]] at hmul
    rw [abs_of_pos hpos, abelLogKernel, sub_zero]; linarith
  have hab_val : abelLogKernel (p * q) (0 - Real.pi) = Real.log (1 + p * q) := by
    rw [abelLogKernel, zero_sub, Real.cos_neg, Real.cos_pi,
      show 1 - 2 * (p * q) * -1 + (p * q) ^ 2 = (1 + p * q) ^ 2 by ring, Real.log_pow]; push_cast; ring
  have hfac : 2 * p * q * (z + ξ) = (1 + p * q) * (p + q) := by
    have h1 := joukowskyQ_add_inv hz; have h2 := joukowskyQ_add_inv hξ; dsimp only [p, q] at *; nlinarith
  have hlog_zxi : Real.log (z + ξ) = Real.log (1 + p * q) + Real.log (p + q) - Real.log (2 * p) - Real.log q := by
    have hmul1 := Real.log_mul (mul_ne_zero (mul_ne_zero two_ne_zero hp0.ne') hq0.ne') (by linarith : z + ξ ≠ 0)
    rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (mul_ne_zero two_ne_zero hp0.ne') hq0.ne'] at hmul1; linarith
  have hlog_2p : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul two_ne_zero hp0.ne'
  have hlog_rat : Real.log ((p + q) / (1 + p * q)) = Real.log (p + q) - Real.log (1 + p * q) :=
    Real.log_div (by positivity) (by positivity)
  have hp_def : p = ξ - Real.sqrt (ξ ^ 2 - 1) := rfl
  rw [semicircleCauchyLog, hI, Real.cos_zero, mul_one, hab_val, abs_of_pos (by linarith : 0 < z + ξ)]
  unfold semicircleCauchyLogOuterExcess
  change Real.sqrt (z ^ 2 - 1) * Real.log (z + ξ) +
      (-Real.log (2 * p) * (z - Real.sqrt (z ^ 2 - 1)) + p - 2 * Real.sqrt (z ^ 2 - 1) * Real.log (1 + p * q)) =
      (ξ - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log q) +
        (-Real.sqrt (ξ ^ 2 - 1) - z * Real.log p + Real.sqrt (z ^ 2 - 1) * Real.log ((p + q) / (1 + p * q)))
  rw [hlog_zxi, hlog_2p, hlog_rat]; nlinarith [hp_def]

/-- Strict negativity of `semicircleCauchyLogOuterExcess z ξ` for all `z > 1` and `ξ > 1`. -/
theorem semicircleCauchyLog_outerExcess_neg {z ξ : ℝ} (hz : 1 < z) (hξ : 1 < ξ) :
    semicircleCauchyLogOuterExcess z ξ < 0 := by
  let q := joukowskyQ z; have hq0 := joukowskyQ_pos hz
  have hcont : ContinuousOn (semicircleCauchyLogOuterExcess z) (Icc 1 ξ) := by
    have hq_cont : ContinuousOn joukowskyQ (Icc 1 ξ) :=
      continuousOn_id.sub (Real.continuous_sqrt.comp_continuousOn ((continuousOn_id.pow 2).sub continuousOn_const))
    have hq_pos : ∀ t ∈ Icc 1 ξ, 0 < joukowskyQ t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [joukowskyQ]
      · exact joukowskyQ_pos hgt
    refine (ContinuousOn.sub (ContinuousOn.neg (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_id.pow 2).sub continuousOn_const)))
        (continuousOn_const.mul (hq_cont.log fun t ht => (hq_pos t ht).ne'))).add
      (continuousOn_const.mul ((ContinuousOn.div (hq_cont.add continuousOn_const)
        (continuousOn_const.add (hq_cont.mul continuousOn_const))
        fun t ht => (by linarith [mul_pos (hq_pos t ht) hq0] : 1 + joukowskyQ t * q ≠ 0)).log fun t ht =>
          (div_pos (show 0 < joukowskyQ t + q by linarith [hq_pos t ht])
            (show 0 < 1 + joukowskyQ t * q by linarith [mul_pos (hq_pos t ht) hq0])).ne'))
  have hderiv : ∀ t ∈ Ioo 1 ξ,
      HasDerivAt (semicircleCauchyLogOuterExcess z) (-Real.sqrt (t ^ 2 - 1) / (z + t)) t := fun t ht => by
    have ht1 : 1 < t := ht.1
    have hs : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hp0 := joukowskyQ_pos ht1
    have hrad : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1)) (t / Real.sqrt (t ^ 2 - 1)) t :=
      (((hasDerivAt_pow 2 t).sub_const 1).sqrt (by nlinarith : t ^ 2 - 1 ≠ 0)).congr_deriv (by ring)
    have hdp : HasDerivAt joukowskyQ (-joukowskyQ t / Real.sqrt (t ^ 2 - 1)) t := by
      refine ((hasDerivAt_id t).sub hrad).congr_deriv ?_; unfold joukowskyQ; field_simp [hs.ne']; ring
    have hd_logp : HasDerivAt (fun x => Real.log (joukowskyQ x)) (-1 / Real.sqrt (t ^ 2 - 1)) t :=
      (hdp.log hp0.ne').congr_deriv (by field_simp [hp0.ne', hs.ne'])
    have hnum_pos : 0 < joukowskyQ t + q := by positivity
    have hden_pos : 0 < 1 + joukowskyQ t * q := by positivity
    have hd_rat : HasDerivAt (fun x => (joukowskyQ x + q) / (1 + joukowskyQ x * q))
        ((-joukowskyQ t / Real.sqrt (t ^ 2 - 1)) * (1 - q ^ 2) / (1 + joukowskyQ t * q) ^ 2) t :=
      ((hdp.add_const q).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add (hdp.mul_const q))
        hden_pos.ne').congr_deriv (by field_simp [hden_pos.ne', hs.ne']; ring)
    have hd_logr : HasDerivAt (fun x => Real.log ((joukowskyQ x + q) / (1 + joukowskyQ x * q)))
        (-Real.sqrt (z ^ 2 - 1) / ((z + t) * Real.sqrt (t ^ 2 - 1))) t := by
      refine (hd_rat.log (div_pos hnum_pos hden_pos).ne').congr_deriv ?_
      have hfac : 2 * joukowskyQ t * q * (z + t) = (1 + joukowskyQ t * q) * (joukowskyQ t + q) := by
        have h1 := joukowskyQ_add_inv hz; have h2 := joukowskyQ_add_inv ht1; dsimp only [q] at *; nlinarith
      rw [joukowskyQ_one_sub_sq hz]
      field_simp [hnum_pos.ne', hden_pos.ne', hs.ne', (by linarith : z + t ≠ 0)]
      dsimp only [q] at hfac ⊢
      have hm := congrArg (Real.sqrt (z ^ 2 - 1) * ·) hfac
      linarith
    refine ((hrad.neg.sub (hd_logp.const_mul z)).add (hd_logr.const_mul (Real.sqrt (z ^ 2 - 1)))).congr_deriv ?_
    have hsqz : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    field_simp [hs.ne', (by linarith : z + t ≠ 0)]; nlinarith [hsq, hsqz]
  have h1 : semicircleCauchyLogOuterExcess z 1 = 0 := by unfold semicircleCauchyLogOuterExcess joukowskyQ; simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (semicircleCauchyLogOuterExcess z)
    (fun t => -Real.sqrt (t ^ 2 - 1) / (z + t)) hξ hcont hderiv
  rw [h1, sub_zero] at hslope
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  have hval : semicircleCauchyLogOuterExcess z ξ = (-Real.sqrt (c ^ 2 - 1) / (z + c)) * (ξ - 1) := by
    have := congrArg (· * (ξ - 1)) hslope; rw [div_mul_cancel₀ _ hξ1.ne'] at this; exact this.symm
  rw [hval]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [hc.1]))) (by linarith [hc.1])) hξ1

/-- Closed-form evaluation of `semicircleCauchyLog z (-η)` in the inner region `1 < η`. -/
theorem semicircleCauchyLog_eq_of_lt_neg_one {z η : ℝ} (hz : 1 < z) (hη : 1 < η) :
    semicircleCauchyLog z (-η) =
      (-η - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log (joukowskyQ z)) +
        Real.sqrt (z ^ 2 - 1) * Real.log |z - η| +
        (Real.sqrt (η ^ 2 - 1) - z * Real.log (joukowskyQ η) +
          Real.sqrt (z ^ 2 - 1) *
            Real.log (2 * joukowskyQ η * joukowskyQ z / (1 - joukowskyQ η * joukowskyQ z) ^ 2)) := by
  let q := joukowskyQ z; let p := joukowskyQ η
  have hq0 := joukowskyQ_pos hz; have hq1 := joukowskyQ_lt_one hz
  have hp0 := joukowskyQ_pos hη; have hp1 := joukowskyQ_lt_one hη
  have hI := semicircle_cauchy_log_of_abel hz hp0 hp1 (-η) Real.pi fun α => by
    have hpos : 0 < η + Real.cos α := by linarith [Real.neg_one_le_cos α]
    have hmul := Real.log_mul (mul_ne_zero two_ne_zero hp0.ne') hpos.ne'
    rw [show 2 * p * (η + Real.cos α) = 1 + 2 * p * Real.cos α + p ^ 2 by linarith [joukowskyQ_add_inv hη]] at hmul
    rw [show -η - Real.cos α = -(η + Real.cos α) by ring, abs_neg, abs_of_pos hpos,
      abelLogKernel, Real.cos_sub_pi, mul_neg, sub_neg_eq_add]; linarith
  have h1pq : 0 < 1 - p * q := by nlinarith
  have hab_val : abelLogKernel (p * q) (Real.pi - Real.pi) = Real.log (1 - p * q) := by
    rw [abelLogKernel, sub_self, Real.cos_zero,
      show 1 - 2 * (p * q) * 1 + (p * q) ^ 2 = (1 - p * q) ^ 2 by ring, Real.log_pow]; push_cast; ring
  have hlog_2p : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul two_ne_zero hp0.ne'
  have hlog_rat : Real.log (2 * p * q / (1 - p * q) ^ 2) =
      Real.log 2 + Real.log p + Real.log q - 2 * Real.log (1 - p * q) := by
    rw [Real.log_div (by positivity) (sq_pos_of_pos h1pq).ne',
      Real.log_mul (mul_ne_zero two_ne_zero hp0.ne') hq0.ne',
      Real.log_mul two_ne_zero hp0.ne', Real.log_pow]; push_cast; ring
  have hp_def : p = η - Real.sqrt (η ^ 2 - 1) := rfl
  rw [semicircleCauchyLog, hI, Real.cos_pi, hab_val, show z + -η = z - η by ring]
  change Real.sqrt (z ^ 2 - 1) * Real.log |z - η| +
      (-Real.log (2 * p) * (z - Real.sqrt (z ^ 2 - 1)) + p * -1 - 2 * Real.sqrt (z ^ 2 - 1) * Real.log (1 - p * q)) =
      (-η - z * Real.log 2 - Real.sqrt (z ^ 2 - 1) * Real.log q) +
        Real.sqrt (z ^ 2 - 1) * Real.log |z - η| +
        (Real.sqrt (η ^ 2 - 1) - z * Real.log p + Real.sqrt (z ^ 2 - 1) * Real.log (2 * p * q / (1 - p * q) ^ 2))
  rw [hlog_2p, hlog_rat]; nlinarith [hp_def]

end EverythingIsALie.Bridge.YangMills2D
