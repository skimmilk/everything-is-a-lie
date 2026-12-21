/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complete Elliptic Integrals `K(m)` and `E(m)`

This module develops the analytic theory of the complete elliptic integrals of the
first and second kind as functions of the parameter `m = k² < 1`:

- `ellipK m = ∫ t in 0..(π / 2), 1 / √(1 - m sin² t)`
- `ellipE m = ∫ t in 0..(π / 2), √(1 - m sin² t)`

## Main results

- `ellipK_zero`, `ellipE_zero`, `ellipK_pos`, `ellipE_pos`, `deriv_ellipK_pos`:
  exact values at `m = 0` (`π / 2`) and strict positivity on `(-∞, 1)`.
- `hasDerivAt_ellipK_moment`, `hasDerivAt_ellipE_moment`: differentiation under the
  integral sign for all `m < 1` via the unified moment family `ellipMoment k r m`.
- `two_mul_m_mul_deriv_ellipE`, `two_mul_m_mul_one_sub_mul_deriv_ellipK`,
  `hasDerivAt_ellipK_legendre`, `hasDerivAt_ellipE_legendre`: exact Legendre
  differential relations `K'(m) = (E(m) - (1 - m) K(m)) / (2 m (1 - m))` and
  `E'(m) = (E(m) - K(m)) / (2 m)`.
- `ellipK_taylor_jet_zero`, `ellipE_taylor_jet_zero`: exact derivatives at `m = 0`
  through third order (`K`: `π/2, π/8, 9π/64, 75π/256`; `E`: `π/2, -π/8, -3π/64, -15π/256`).
- `tendsto_ellipE_one`, `tendsto_one_sub_mul_ellipK_one`, `tendsto_ellipK_one_atTop`:
  exact `m → 1⁻` asymptotics (`E(m) → 1`, `(1 - m) K(m) → 0`, `K(m) → +∞`).
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open scoped Real

/-- Complete elliptic integral of the first kind `K(m)` as a function of `m = k²`. -/
noncomputable def ellipK (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * (Real.sin t) ^ 2)

/-- Complete elliptic integral of the second kind `E(m)` as a function of `m = k²`. -/
noncomputable def ellipE (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - m * (Real.sin t) ^ 2)

/-- Parametric trigonometric moment integral `∫_0^{π/2} sin^{2k}(t) (1 - m sin² t)^r dt`. -/
noncomputable def ellipMoment (k : ℕ) (r m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t) ^ (2 * k) * (1 - m * (Real.sin t) ^ 2) ^ r

lemma one_sub_mul_sin_sq_pos {m : ℝ} (hm : m < 1) (t : ℝ) :
    0 < 1 - m * (Real.sin t) ^ 2 := by
  have hs0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
  have hs1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
  by_cases h0 : 0 ≤ m <;> nlinarith

lemma ellipK_eq_moment {m : ℝ} (hm : m < 1) :
    ellipK m = ellipMoment 0 (-(1 / 2 : ℝ)) m := by
  unfold ellipK ellipMoment
  congr 1; funext t
  have hpos := (one_sub_mul_sin_sq_pos hm t).le
  rw [mul_zero, pow_zero, one_mul, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, one_div]

lemma ellipE_eq_moment (m : ℝ) :
    ellipE m = ellipMoment 0 (1 / 2 : ℝ) m := by
  unfold ellipE ellipMoment
  congr 1; funext t
  rw [mul_zero, pow_zero, one_mul, Real.sqrt_eq_rpow]

lemma continuous_ellipK_integrand {m : ℝ} (hm : m < 1) :
    Continuous (fun t : ℝ => 1 / Real.sqrt (1 - m * (Real.sin t) ^ 2)) :=
  continuous_const.div (by fun_prop) fun t => (Real.sqrt_pos.mpr (one_sub_mul_sin_sq_pos hm t)).ne'

lemma continuous_ellipIntegrand {m : ℝ} (hm : m < 1) (k : ℕ) (r : ℝ) :
    Continuous (fun t : ℝ => (Real.sin t) ^ (2 * k) * (1 - m * (Real.sin t) ^ 2) ^ r) := by
  refine (Real.continuous_sin.pow (2 * k)).mul ?_
  exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (one_sub_mul_sin_sq_pos hm t).ne'

/-- Differentiation under the integral sign for `ellipMoment k r` at any `m < 1`. -/
theorem hasDerivAt_ellipMoment (k : ℕ) (r : ℝ) {m : ℝ} (hm : m < 1) :
    HasDerivAt (ellipMoment k r) (-r * ellipMoment (k + 1) (r - 1) m) m := by
  let δ : ℝ := (1 - m) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let s : Set ℝ := Ioo (m - δ) (m + δ)
  have hs : s ∈ 𝓝 m := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : ∀ x ∈ s, x < 1 := fun x hx => by dsimp only [s, δ] at hx; linarith [hx.2]
  let c_lo : ℝ := min 1 (1 - (m + δ))
  have hc_lo : 0 < c_lo := lt_min one_pos (by dsimp only [δ]; linarith)
  let c_hi : ℝ := 1 + |m| + δ
  let B : ℝ := |r| * max (c_lo ^ (r - 1)) (c_hi ^ (r - 1))
  let F : ℝ → ℝ → ℝ := fun x t => (Real.sin t) ^ (2 * k) * (1 - x * (Real.sin t) ^ 2) ^ r
  let F' : ℝ → ℝ → ℝ := fun x t =>
    -r * ((Real.sin t) ^ (2 * (k + 1)) * (1 - x * (Real.sin t) ^ 2) ^ (r - 1))
  have hF_meas : ∀ᶠ x in 𝓝 m,
      AEStronglyMeasurable (F x) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    filter_upwards [hs] with x hx
    exact (continuous_ellipIntegrand (hsub x hx) k r).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F m) volume 0 (Real.pi / 2) :=
    (continuous_ellipIntegrand hm k r).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' m) (volume.restrict (uIoc 0 (Real.pi / 2))) :=
    (continuous_const.mul (continuous_ellipIntegrand hm (k + 1) (r - 1))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (Real.pi / 2) → ∀ x ∈ s, ‖F' x t‖ ≤ B :=
    ae_of_all _ fun t _ x hx => by
      have hs0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
      have hs1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
      have hu_lo : c_lo ≤ 1 - x * (Real.sin t) ^ 2 := by
        dsimp only [c_lo]
        by_cases hx0 : 0 ≤ x
        · exact (min_le_right _ _).trans (by nlinarith [hx.2])
        · exact (min_le_left _ _).trans (by nlinarith)
      have hu_hi : 1 - x * (Real.sin t) ^ 2 ≤ c_hi := by
        have hxabs : |x| ≤ |m| + δ := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le m, le_abs_self m]
        have hmul : -x * (Real.sin t) ^ 2 ≤ |x| := by
          calc -x * (Real.sin t) ^ 2 ≤ |x| * (Real.sin t) ^ 2 :=
                mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le x)) hs0
            _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hs1 (abs_nonneg x)
            _ = |x| := mul_one _
        dsimp only [c_hi]; linarith
      have hu_pos : 0 < 1 - x * (Real.sin t) ^ 2 := lt_of_lt_of_le hc_lo hu_lo
      have hrpow_le : (1 - x * (Real.sin t) ^ 2) ^ (r - 1) ≤
          max (c_lo ^ (r - 1)) (c_hi ^ (r - 1)) := by
        rcases le_total 0 (r - 1) with hr | hr
        · exact (Real.rpow_le_rpow hu_pos.le hu_hi hr).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hc_lo hu_lo hr).trans (le_max_left _ _)
      have hsin_le : |(Real.sin t) ^ (2 * (k + 1))| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      rw [Real.norm_eq_abs]
      dsimp only [F', B]
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      calc |r| * (|(Real.sin t) ^ (2 * (k + 1))| * (1 - x * (Real.sin t) ^ 2) ^ (r - 1))
          ≤ |r| * (1 * max (c_lo ^ (r - 1)) (c_hi ^ (r - 1))) := by gcongr
        _ = |r| * max (c_lo ^ (r - 1)) (c_hi ^ (r - 1)) := by rw [one_mul]
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (Real.pi / 2) →
      ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x :=
    ae_of_all _ fun t _ x hx => by
      have hpos := one_sub_mul_sin_sq_pos (hsub x hx) t
      have hin : HasDerivAt (fun y : ℝ => 1 - y * (Real.sin t) ^ 2) (-(Real.sin t) ^ 2) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).mul_const ((Real.sin t) ^ 2))).congr_deriv
          (by ring)
      have hout : HasDerivAt (fun u : ℝ => u ^ r) (r * (1 - x * (Real.sin t) ^ 2) ^ (r - 1))
          (1 - x * (Real.sin t) ^ 2) := Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      refine ((hout.comp x hin).const_mul ((Real.sin t) ^ (2 * k))).congr_deriv ?_
      dsimp only [F']
      have hpow : (Real.sin t) ^ (2 * (k + 1)) = (Real.sin t) ^ (2 * k) * (Real.sin t) ^ 2 := by
        rw [mul_add, mul_one, pow_add]
      rw [hpow]; ring
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have heq : (∫ t in (0 : ℝ)..(Real.pi / 2), F' m t) = -r * ellipMoment (k + 1) (r - 1) m := by
    dsimp only [F', ellipMoment]; rw [intervalIntegral.integral_const_mul]
  rwa [heq] at hres

lemma ellipMoment_pos (k : ℕ) (r : ℝ) {m : ℝ} (hm : m < 1) :
    0 < ellipMoment k r m := by
  refine intervalIntegral.integral_pos (by positivity)
    (continuous_ellipIntegrand hm k r).continuousOn
    (fun t _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (one_sub_mul_sin_sq_pos hm t).le _))
    ⟨Real.pi / 2, right_mem_Icc.mpr (by positivity), ?_⟩
  simp only [Real.sin_pi_div_two, one_pow, one_mul, mul_one]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hm) r

lemma ellipK_pos {m : ℝ} (hm : m < 1) : 0 < ellipK m := by
  rw [ellipK_eq_moment hm]; exact ellipMoment_pos 0 (-(1 / 2 : ℝ)) hm

lemma ellipE_pos {m : ℝ} (hm : m < 1) : 0 < ellipE m := by
  rw [ellipE_eq_moment]; exact ellipMoment_pos 0 (1 / 2 : ℝ) hm

theorem hasDerivAt_ellipK_moment {m : ℝ} (hm : m < 1) :
    HasDerivAt ellipK ((1 / 2 : ℝ) * ellipMoment 1 (-(3 / 2 : ℝ)) m) m := by
  have hev : ellipK =ᶠ[𝓝 m] ellipMoment 0 (-(1 / 2 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hm] with x hx; exact ellipK_eq_moment hx
  have h := (hasDerivAt_ellipMoment 0 (-(1 / 2 : ℝ)) hm).congr_of_eventuallyEq hev
  exact h.congr_deriv (by norm_num)

theorem hasDerivAt_ellipE_moment {m : ℝ} (hm : m < 1) :
    HasDerivAt ellipE (-(1 / 2 : ℝ) * ellipMoment 1 (-(1 / 2 : ℝ)) m) m := by
  have hev : ellipE =ᶠ[𝓝 m] ellipMoment 0 (1 / 2 : ℝ) :=
    Filter.Eventually.of_forall ellipE_eq_moment
  have h := (hasDerivAt_ellipMoment 0 (1 / 2 : ℝ) hm).congr_of_eventuallyEq hev
  exact h.congr_deriv (by norm_num)

lemma deriv_ellipK_pos {m : ℝ} (hm : m < 1) : 0 < deriv ellipK m := by
  rw [(hasDerivAt_ellipK_moment hm).deriv]
  exact mul_pos (by norm_num) (ellipMoment_pos 1 (-(3 / 2 : ℝ)) hm)

/-- All elliptic moment integrals `ellipMoment k r` are `C^n` on `(-∞, 1)` for every `n : ℕ`. -/
theorem contDiffOn_ellipMoment (n : ℕ) (k : ℕ) (r : ℝ) :
    ContDiffOn ℝ n (ellipMoment k r) (Iio 1) := by
  induction n generalizing k r with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hm => (hasDerivAt_ellipMoment k r hm).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun _ hm => (hasDerivAt_ellipMoment k r hm).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (contDiffOn_const.mul (ih (k + 1) (r - 1))).congr fun _ hm => (hasDerivAt_ellipMoment k r hm).deriv

theorem contDiffOn_ellipK (n : ℕ) : ContDiffOn ℝ n ellipK (Iio 1) :=
  (contDiffOn_ellipMoment n 0 (-(1 / 2 : ℝ))).congr fun _ hm => ellipK_eq_moment hm

theorem contDiffOn_ellipE (n : ℕ) : ContDiffOn ℝ n ellipE (Iio 1) :=
  (contDiffOn_ellipMoment n 0 (1 / 2 : ℝ)).congr fun m _ => ellipE_eq_moment m

theorem contDiffOn_deriv_ellipK (n : ℕ) : ContDiffOn ℝ n (deriv ellipK) (Iio 1) :=
  (contDiffOn_const.mul (contDiffOn_ellipMoment n 1 (-(3 / 2 : ℝ)))).congr fun _ hm =>
    (hasDerivAt_ellipK_moment hm).deriv

/-- Exact Legendre identity `2 m E'(m) = E(m) - K(m)` for all `m < 1`. -/
theorem two_mul_m_mul_deriv_ellipE {m : ℝ} (hm : m < 1) :
    2 * m * deriv ellipE m = ellipE m - ellipK m := by
  rw [(hasDerivAt_ellipE_moment hm).deriv, ellipE_eq_moment, ellipK_eq_moment hm]
  unfold ellipMoment
  have hmul : 2 * m * (-(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.sin t ^ (2 * 1) * (1 - m * Real.sin t ^ 2) ^ (-(1 / 2 : ℝ))) =
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      (-m * Real.sin t ^ 2) * (1 - m * Real.sin t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  rw [hmul, ← intervalIntegral.integral_sub
    ((continuous_ellipIntegrand hm 0 (1 / 2 : ℝ)).intervalIntegrable _ _)
    ((continuous_ellipIntegrand hm 0 (-(1 / 2 : ℝ))).intervalIntegrable _ _)]
  congr 1; funext t
  have hpos := one_sub_mul_sin_sq_pos hm t
  have hrpow : (1 - m * Real.sin t ^ 2) ^ (1 / 2 : ℝ) =
      (1 - m * Real.sin t ^ 2) * (1 - m * Real.sin t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num,
      Real.rpow_add hpos, Real.rpow_one]
  rw [mul_zero, pow_zero, one_mul, hrpow]; ring

/-- Exact Legendre identity `2 m (1 - m) K'(m) = E(m) - (1 - m) K(m)` for all `m < 1`. -/
theorem two_mul_m_mul_one_sub_mul_deriv_ellipK {m : ℝ} (hm : m < 1) :
    2 * m * (1 - m) * deriv ellipK m = ellipE m - (1 - m) * ellipK m := by
  let g : ℝ → ℝ := fun t => Real.sin t * Real.cos t / Real.sqrt (1 - m * Real.sin t ^ 2)
  let g' : ℝ → ℝ := fun t =>
    (1 - 2 * Real.sin t ^ 2 + m * Real.sin t ^ 4) * (1 - m * Real.sin t ^ 2) ^ (-(3 / 2 : ℝ))
  have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' t) t := fun t _ => by
    have hpos := one_sub_mul_sin_sq_pos hm t
    have hnum : HasDerivAt (fun u : ℝ => Real.sin u * Real.cos u)
        (Real.cos t ^ 2 - Real.sin t ^ 2) t :=
      ((Real.hasDerivAt_sin t).fun_mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hrad : HasDerivAt (fun u : ℝ => 1 - m * Real.sin u ^ 2)
        (-2 * m * Real.sin t * Real.cos t) t := by
      have hsq : HasDerivAt (fun u : ℝ => Real.sin u ^ 2) (2 * Real.sin t * Real.cos t) t :=
        ((Real.hasDerivAt_sin t).fun_pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_sub (hsq.const_mul m)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => Real.sqrt (1 - m * Real.sin u ^ 2))
        ((-m * Real.sin t * Real.cos t) / Real.sqrt (1 - m * Real.sin t ^ 2)) t := by
      refine (hrad.sqrt hpos.ne').congr_deriv ?_
      have hspos := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hspos]
    refine (hnum.fun_div hden (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
    dsimp only [g']
    have hspos : 0 < Real.sqrt (1 - m * Real.sin t ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_rt : Real.sqrt (1 - m * Real.sin t ^ 2) ^ 2 = 1 - m * Real.sin t ^ 2 :=
      Real.sq_sqrt hpos.le
    have hr32 : (1 - m * Real.sin t ^ 2) ^ (-(3 / 2 : ℝ)) =
        1 / ((1 - m * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2)) := by
      rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := Real.cos_sq' t
    rw [hr32, hsq_rt]
    have hmul_eq :
        ((Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2) -
            Real.sin t * Real.cos t *
              (-m * Real.sin t * Real.cos t / Real.sqrt (1 - m * Real.sin t ^ 2))) *
          Real.sqrt (1 - m * Real.sin t ^ 2) =
        1 - 2 * Real.sin t ^ 2 + m * Real.sin t ^ 4 := by
      have hsne : Real.sqrt (1 - m * Real.sin t ^ 2) ≠ 0 := hspos.ne'
      calc ((Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2) -
              Real.sin t * Real.cos t *
                (-m * Real.sin t * Real.cos t / Real.sqrt (1 - m * Real.sin t ^ 2))) *
            Real.sqrt (1 - m * Real.sin t ^ 2)
          = (Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2) ^ 2 +
              m * Real.sin t ^ 2 * Real.cos t ^ 2 *
                (Real.sqrt (1 - m * Real.sin t ^ 2) / Real.sqrt (1 - m * Real.sin t ^ 2)) := by ring
        _ = (Real.cos t ^ 2 - Real.sin t ^ 2) * (1 - m * Real.sin t ^ 2) +
              m * Real.sin t ^ 2 * Real.cos t ^ 2 * 1 := by rw [hsq_rt, div_self hsne]
        _ = 1 - 2 * Real.sin t ^ 2 + m * Real.sin t ^ 4 := by rw [hcos2]; ring
    calc ((Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2) -
            Real.sin t * Real.cos t *
              (-m * Real.sin t * Real.cos t / Real.sqrt (1 - m * Real.sin t ^ 2))) /
          (1 - m * Real.sin t ^ 2)
        = (((Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2) -
            Real.sin t * Real.cos t *
              (-m * Real.sin t * Real.cos t / Real.sqrt (1 - m * Real.sin t ^ 2))) *
          Real.sqrt (1 - m * Real.sin t ^ 2)) /
          ((1 - m * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2)) := by
            field_simp [hspos.ne', hpos.ne']
      _ = (1 - 2 * Real.sin t ^ 2 + m * Real.sin t ^ 4) *
          (1 / ((1 - m * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2))) := by
            rw [hmul_eq]; ring
  have hg'_int : IntervalIntegrable g' volume 0 (Real.pi / 2) := by
    have hcont : Continuous g' := (by fun_prop : Continuous fun t =>
      1 - 2 * Real.sin t ^ 2 + m * Real.sin t ^ 4).mul
      (Continuous.rpow_const (by fun_prop) fun t => Or.inl (one_sub_mul_sin_sq_pos hm t).ne')
    exact hcont.intervalIntegrable _ _
  have hftc : ∫ t in (0 : ℝ)..(Real.pi / 2), g' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int]; simp [g]
  rw [(hasDerivAt_ellipK_moment hm).deriv, ellipE_eq_moment, ellipK_eq_moment hm]
  have hzero : m * ∫ t in (0 : ℝ)..(Real.pi / 2), g' t = 0 := by rw [hftc, mul_zero]
  have hcomb : ellipMoment 0 (1 / 2 : ℝ) m - (1 - m) * ellipMoment 0 (-(1 / 2 : ℝ)) m -
      2 * m * (1 - m) * ((1 / 2 : ℝ) * ellipMoment 1 (-(3 / 2 : ℝ)) m) =
      m * ∫ t in (0 : ℝ)..(Real.pi / 2), g' t := by
    unfold ellipMoment
    have hi0 : IntervalIntegrable (fun t : ℝ => Real.sin t ^ (2 * 0) * (1 - m * Real.sin t ^ 2) ^ (1 / 2 : ℝ))
        volume 0 (Real.pi / 2) := (continuous_ellipIntegrand hm 0 (1 / 2 : ℝ)).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 - m) * (Real.sin t ^ (2 * 0) * (1 - m * Real.sin t ^ 2) ^ (-(1 / 2 : ℝ))))
        volume 0 (Real.pi / 2) := ((continuous_ellipIntegrand hm 0 (-(1 / 2 : ℝ))).intervalIntegrable _ _).const_mul (1 - m)
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * m * (1 - m) * ((1 / 2 : ℝ) * (Real.sin t ^ (2 * 1) * (1 - m * Real.sin t ^ 2) ^ (-(3 / 2 : ℝ)))))
        volume 0 (Real.pi / 2) := (((continuous_ellipIntegrand hm 1 (-(3 / 2 : ℝ))).intervalIntegrable _ _).const_mul
          (1 / 2 : ℝ)).const_mul (2 * m * (1 - m))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi0 hi1, ← intervalIntegral.integral_sub (hi0.sub hi1) hi2]
    congr 1; funext t
    have hpos := one_sub_mul_sin_sq_pos hm t
    have hr1 : (1 - m * Real.sin t ^ 2) ^ (1 / 2 : ℝ) =
        (1 - m * Real.sin t ^ 2) ^ 2 * (1 - m * Real.sin t ^ 2) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show (1 / 2 : ℝ) = (2 : ℝ) + -(3 / 2 : ℝ) by norm_num,
        Real.rpow_add hpos, Real.rpow_two]
    have hr2 : (1 - m * Real.sin t ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 - m * Real.sin t ^ 2) * (1 - m * Real.sin t ^ 2) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show -(1 / 2 : ℝ) = (1 : ℝ) + -(3 / 2 : ℝ) by norm_num,
        Real.rpow_add hpos, Real.rpow_one]
    dsimp only [g']
    rw [mul_zero, pow_zero, one_mul, mul_one, hr1, hr2]; ring
  linarith

/-- Exact Legendre derivative of `ellipK` for `m ≠ 0`, `m < 1`. -/
theorem hasDerivAt_ellipK_legendre {m : ℝ} (hm0 : m ≠ 0) (hm1 : m < 1) :
    HasDerivAt ellipK ((ellipE m - (1 - m) * ellipK m) / (2 * m * (1 - m))) m := by
  have hd := hasDerivAt_ellipK_moment hm1
  have hleg := two_mul_m_mul_one_sub_mul_deriv_ellipK hm1
  rw [hd.deriv] at hleg
  refine hd.congr_deriv ?_
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm1.ne'
  rw [← hleg]; field_simp [hm0, h1m]

/-- Exact Legendre derivative of `ellipE` for `m ≠ 0`, `m < 1`. -/
theorem hasDerivAt_ellipE_legendre {m : ℝ} (hm0 : m ≠ 0) (hm1 : m < 1) :
    HasDerivAt ellipE ((ellipE m - ellipK m) / (2 * m)) m := by
  have hd := hasDerivAt_ellipE_moment hm1
  have hleg := two_mul_m_mul_deriv_ellipE hm1
  rw [hd.deriv] at hleg
  refine hd.congr_deriv ?_
  rw [← hleg]; field_simp [hm0]

private lemma integral_sin_pow_half_pi_step (n : ℕ) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ (n + 2)) =
      ((n + 1 : ℝ) / (n + 2 : ℝ)) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ n := by
  rw [integral_sin_pow]; simp

private lemma ellipMoment_zero_vals (r : ℝ) :
    ellipMoment 0 r 0 = Real.pi / 2 ∧
    ellipMoment 1 r 0 = Real.pi / 4 ∧
    ellipMoment 2 r 0 = 3 * Real.pi / 16 ∧
    ellipMoment 3 r 0 = 5 * Real.pi / 32 := by
  have h0 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 0 = Real.pi / 2 := by simp
  have h2 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 = Real.pi / 4 := by
    rw [integral_sin_pow_half_pi_step 0, h0]; ring
  have h4 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 4 = 3 * Real.pi / 16 := by
    rw [integral_sin_pow_half_pi_step 2, h2]; ring
  have h6 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 6 = 5 * Real.pi / 32 := by
    rw [integral_sin_pow_half_pi_step 4, h4]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ellipMoment, h2, h4, h6]

/-- Exact value `ellipK 0 = π / 2`. -/
theorem ellipK_zero : ellipK 0 = Real.pi / 2 := by
  rw [ellipK_eq_moment zero_lt_one]; exact (ellipMoment_zero_vals _).1

/-- Exact value `ellipE 0 = π / 2`. -/
theorem ellipE_zero : ellipE 0 = Real.pi / 2 := by
  rw [ellipE_eq_moment]; exact (ellipMoment_zero_vals _).1

/-- Exact Taylor jet of `ellipK` at `m = 0` through third order. -/
theorem ellipK_taylor_jet_zero :
    ellipK 0 = Real.pi / 2 ∧
    deriv ellipK 0 = Real.pi / 8 ∧
    deriv^[2] ellipK 0 = 9 * Real.pi / 64 ∧
    deriv^[3] ellipK 0 = 75 * Real.pi / 256 := by
  have hd1 : ∀ m < (1 : ℝ), deriv ellipK m = (1 / 2 : ℝ) * ellipMoment 1 (-(3 / 2 : ℝ)) m :=
    fun _ hm => (hasDerivAt_ellipK_moment hm).deriv
  have hd2 : ∀ m < (1 : ℝ), deriv (deriv ellipK) m = (3 / 4 : ℝ) * ellipMoment 2 (-(5 / 2 : ℝ)) m := by
    intro m hm
    have hev : deriv ellipK =ᶠ[𝓝 m] fun x => (1 / 2 : ℝ) * ellipMoment 1 (-(3 / 2 : ℝ)) x := by
      filter_upwards [Iio_mem_nhds hm] with x hx; exact hd1 x hx
    have h : HasDerivAt (fun x => (1 / 2 : ℝ) * ellipMoment 1 (-(3 / 2 : ℝ)) x)
        ((3 / 4 : ℝ) * ellipMoment 2 (-(5 / 2 : ℝ)) m) m :=
      ((hasDerivAt_ellipMoment 1 (-(3 / 2 : ℝ)) hm).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
    rw [hev.deriv_eq, h.deriv]
  have hd3 : deriv (deriv (deriv ellipK)) 0 = (15 / 8 : ℝ) * ellipMoment 3 (-(7 / 2 : ℝ)) 0 := by
    have hev : deriv (deriv ellipK) =ᶠ[𝓝 (0 : ℝ)] fun x => (3 / 4 : ℝ) * ellipMoment 2 (-(5 / 2 : ℝ)) x := by
      filter_upwards [Iio_mem_nhds zero_lt_one] with x hx; exact hd2 x hx
    have h : HasDerivAt (fun x => (3 / 4 : ℝ) * ellipMoment 2 (-(5 / 2 : ℝ)) x)
        ((15 / 8 : ℝ) * ellipMoment 3 (-(7 / 2 : ℝ)) 0) 0 :=
      ((hasDerivAt_ellipMoment 2 (-(5 / 2 : ℝ)) zero_lt_one).const_mul (3 / 4 : ℝ)).congr_deriv (by norm_num; ring)
    rw [hev.deriv_eq, h.deriv]
  refine ⟨ellipK_zero, ?_, ?_, ?_⟩
  · rw [hd1 0 zero_lt_one, (ellipMoment_zero_vals _).2.1]; ring
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd2 0 zero_lt_one, (ellipMoment_zero_vals _).2.2.1]; ring
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd3, (ellipMoment_zero_vals _).2.2.2]; ring

/-- Exact Taylor jet of `ellipE` at `m = 0` through third order. -/
theorem ellipE_taylor_jet_zero :
    ellipE 0 = Real.pi / 2 ∧
    deriv ellipE 0 = -(Real.pi / 8) ∧
    deriv^[2] ellipE 0 = -(3 * Real.pi / 64) ∧
    deriv^[3] ellipE 0 = -(15 * Real.pi / 256) := by
  have hd1 : ∀ m < (1 : ℝ), deriv ellipE m = -(1 / 2 : ℝ) * ellipMoment 1 (-(1 / 2 : ℝ)) m :=
    fun _ hm => (hasDerivAt_ellipE_moment hm).deriv
  have hd2 : ∀ m < (1 : ℝ), deriv (deriv ellipE) m = -(1 / 4 : ℝ) * ellipMoment 2 (-(3 / 2 : ℝ)) m := by
    intro m hm
    have hev : deriv ellipE =ᶠ[𝓝 m] fun x => -(1 / 2 : ℝ) * ellipMoment 1 (-(1 / 2 : ℝ)) x := by
      filter_upwards [Iio_mem_nhds hm] with x hx; exact hd1 x hx
    have h : HasDerivAt (fun x => -(1 / 2 : ℝ) * ellipMoment 1 (-(1 / 2 : ℝ)) x)
        (-(1 / 4 : ℝ) * ellipMoment 2 (-(3 / 2 : ℝ)) m) m :=
      ((hasDerivAt_ellipMoment 1 (-(1 / 2 : ℝ)) hm).const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
    rw [hev.deriv_eq, h.deriv]
  have hd3 : deriv (deriv (deriv ellipE)) 0 = -(3 / 8 : ℝ) * ellipMoment 3 (-(5 / 2 : ℝ)) 0 := by
    have hev : deriv (deriv ellipE) =ᶠ[𝓝 (0 : ℝ)] fun x => -(1 / 4 : ℝ) * ellipMoment 2 (-(3 / 2 : ℝ)) x := by
      filter_upwards [Iio_mem_nhds zero_lt_one] with x hx; exact hd2 x hx
    have h : HasDerivAt (fun x => -(1 / 4 : ℝ) * ellipMoment 2 (-(3 / 2 : ℝ)) x)
        (-(3 / 8 : ℝ) * ellipMoment 3 (-(5 / 2 : ℝ)) 0) 0 :=
      ((hasDerivAt_ellipMoment 2 (-(3 / 2 : ℝ)) zero_lt_one).const_mul (-(1 / 4 : ℝ))).congr_deriv (by norm_num; ring)
    rw [hev.deriv_eq, h.deriv]
  refine ⟨ellipE_zero, ?_, ?_, ?_⟩
  · rw [hd1 0 zero_lt_one, (ellipMoment_zero_vals _).2.1]; ring
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd2 0 zero_lt_one, (ellipMoment_zero_vals _).2.2.1]; ring
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hd3, (ellipMoment_zero_vals _).2.2.2]; ring

/-- Exact `m → 1⁻` limit `ellipE m → 1`. -/
theorem tendsto_ellipE_one : Tendsto ellipE (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  have hcos : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t = 1 := by simp
  suffices Tendsto ellipE (nhdsWithin 1 (Iio 1)) (nhds (∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t)) by
    rwa [hcos] at this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with m _
    exact (by fun_prop : Continuous fun t => Real.sqrt (1 - m * Real.sin t ^ 2)).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with m hm
    refine ae_of_all _ fun t _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (Real.sin t), mem_Ioi.mp hm])
  · refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    have hcont : Continuous (fun m : ℝ => Real.sqrt (1 - m * Real.sin t ^ 2)) := by fun_prop
    have hval : Real.sqrt (1 - 1 * Real.sin t ^ 2) = Real.cos t := by
      rw [one_mul, ← Real.cos_sq',
        Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)]
    have htend : Tendsto (fun m : ℝ => Real.sqrt (1 - m * Real.sin t ^ 2))
        (nhdsWithin 1 (Iio 1)) (nhds (Real.sqrt (1 - 1 * Real.sin t ^ 2))) :=
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at htend

/-- Exact `m → 1⁻` limit `(1 - m) * ellipK m → 0`. -/
theorem tendsto_one_sub_mul_ellipK_one :
    Tendsto (fun m => (1 - m) * ellipK m) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  have htop : Tendsto (fun m : ℝ => (Real.pi / 2) * Real.sqrt (1 - m)) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have hc : Continuous (fun m : ℝ => (Real.pi / 2) * Real.sqrt (1 - m)) := by fun_prop
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact mul_nonneg (sub_nonneg.mpr (mem_Iio.mp hm).le) (ellipK_pos hm).le
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with m ⟨hm1, hm0⟩
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have hle : ellipK m ≤ (Real.pi / 2) / Real.sqrt (1 - m) := by
      calc ellipK m ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 / Real.sqrt (1 - m)) := by
            refine intervalIntegral.integral_mono_on (by positivity)
              ((continuous_ellipK_integrand hm1).intervalIntegrable _ _) intervalIntegrable_const fun t _ => ?_
            have hge : 1 - m ≤ 1 - m * Real.sin t ^ 2 := by nlinarith [Real.sin_sq_le_one t, mem_Ioi.mp hm0]
            exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1m) (Real.sqrt_le_sqrt hge)
        _ = (Real.pi / 2) / Real.sqrt (1 - m) := by simp [div_eq_mul_inv]
    calc (1 - m) * ellipK m ≤ (1 - m) * ((Real.pi / 2) / Real.sqrt (1 - m)) :=
          mul_le_mul_of_nonneg_left hle h1m.le
      _ = (Real.pi / 2) * Real.sqrt (1 - m) := by
          have hs := (Real.sqrt_pos.mpr h1m).ne'
          field_simp [hs]; rw [Real.sq_sqrt h1m.le]

/-- Exact `m → 1⁻` logarithmic divergence `ellipK m → +∞`. -/
theorem tendsto_ellipK_one_atTop : Tendsto ellipK (nhdsWithin 1 (Iio 1)) atTop := by
  have hlog : Tendsto (fun m : ℝ => -Real.log (Real.sqrt (1 - m))) (nhdsWithin 1 (Iio 1)) atTop := by
    have hsqrt : Tendsto (fun m : ℝ => Real.sqrt (1 - m)) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun m : ℝ => Real.sqrt (1 - m)) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with m hm
        exact Real.sqrt_pos.mpr (sub_pos.mpr hm)
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsqrt)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with m ⟨hm1, hm0⟩
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hs : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr h1m
  have h1le : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos_eq : ellipK m = ∫ u in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * Real.cos u ^ 2) := by
    unfold ellipK
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => 1 / Real.sqrt (1 - m * Real.sin t ^ 2)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    simp only [sub_zero, sub_self, Real.sin_pi_div_two_sub] at hsub
    exact hsub.symm
  have hcont_cos : Continuous (fun u : ℝ => 1 / Real.sqrt (1 - m * Real.cos u ^ 2)) := by
    refine continuous_const.div (by fun_prop) fun u => (Real.sqrt_pos.mpr ?_).ne'
    nlinarith [Real.cos_sq_le_one u, mem_Ioi.mp hm0]
  have hsplit : (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - m * Real.cos u ^ 2)) ≤ ellipK m := by
    rw [hcos_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_cos.intervalIntegrable 0 1) (hcont_cos.intervalIntegrable 1 (Real.pi / 2))]
    have htail : 0 ≤ ∫ u in (1 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * Real.cos u ^ 2) :=
      intervalIntegral.integral_nonneg h1le fun _ _ => by positivity
    linarith
  have hint_log : IntervalIntegrable (fun u : ℝ => 1 / (Real.sqrt (1 - m) + u)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop : Continuous fun u => Real.sqrt (1 - m) + u).continuousOn
      fun u hu => by linarith [hu.1, hs]).intervalIntegrable_of_Icc zero_le_one
  have hcmp : (∫ u in (0 : ℝ)..1, 1 / (Real.sqrt (1 - m) + u)) ≤
      ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - m * Real.cos u ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_log (hcont_cos.intervalIntegrable 0 1) fun u hu => ?_
    have hsin0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.two_le_pi])
    have hsin_le : Real.sin u ≤ u := Real.sin_le hu.1
    have hsin_sq : Real.sin u ^ 2 ≤ u ^ 2 := by nlinarith
    have hrad_pos : 0 < 1 - m * Real.cos u ^ 2 := by nlinarith [Real.cos_sq_le_one u, mem_Ioi.mp hm0]
    have hrad_le : 1 - m * Real.cos u ^ 2 ≤ (Real.sqrt (1 - m) + u) ^ 2 := by
      have hsq : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
      have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := Real.cos_sq' u
      nlinarith [mem_Ioi.mp hm0, hu.1, hs]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos)
      ((Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (by linarith [hu.1])))
  have hlog_int : ∫ u in (0 : ℝ)..1, 1 / (Real.sqrt (1 - m) + u) =
      Real.log (Real.sqrt (1 - m) + 1) - Real.log (Real.sqrt (1 - m)) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.log (Real.sqrt (1 - m) + x)) (1 / (Real.sqrt (1 - m) + u)) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hlin : HasDerivAt (fun x : ℝ => Real.sqrt (1 - m) + x) 1 u := by
        simpa using (hasDerivAt_const u (Real.sqrt (1 - m))).fun_add (hasDerivAt_id u)
      exact (hlin.log (by linarith [hu.1, hs])).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_log, add_zero]
  have hlog_ge : 0 ≤ Real.log (Real.sqrt (1 - m) + 1) := Real.log_nonneg (by linarith)
  linarith

end EverythingIsALie.Bridge.YangMills2D
