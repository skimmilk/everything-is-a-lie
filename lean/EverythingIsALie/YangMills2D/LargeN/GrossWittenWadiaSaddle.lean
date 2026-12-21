/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaStrongSaddle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Weak-Coupling Gross–Witten–Wadia Gapped Saddle and Variational Maximizer

This module completes the first-principles variational derivation of the
Gross–Witten–Wadia (1980) large-`N` single-plaquette saddle point in the
weak-coupling gapped phase (`0 < λ ≤ 2`).

## Main results

- `gwwWeakDensity_admissible`: the gapped Wigner-arc density `gwwWeakDensity λ`
  is an admissible probability density on `(-π, π]`.
- `gwwWeakDensity_plaquette`: exact average plaquette `1 - λ / 4`.
- `logPotential_gwwWeakDensity`: exact circular logarithmic potential in terms
  of `wignerLogPotential`.
- `gwwWeakPotential_eq_const_of_le` & `gwwWeakPotential_lt_const_of_gt`: the
  equilibrium potential equals `2/λ - 1 - log (2/λ)` on `sin^2(θ/2) ≤ λ/2`
  and is strictly smaller outside.
- `gwwEnergy_weakDensity` & `gww_weak_coupling_maximizer`: for every `0 < λ ≤ 2`,
  `gwwEnergy λ ρ ≤ 2/λ - 3/4 - (1/2) log (2/λ)` with equality iff
  `ρ = gwwWeakDensity λ` a.e. on `(-π, π]`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open MeasureTheory Set Filter Topology Real
open scoped Real

lemma gwwWeakDensity_eq_zero_of_ge {lam θ : ℝ} (h : lam / 2 ≤ Real.sin (θ / 2) ^ 2) :
    gwwWeakDensity lam θ = 0 := by
  rw [gwwWeakDensity, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]

lemma gwwWeakDensity_even (lam θ : ℝ) : gwwWeakDensity lam (-θ) = gwwWeakDensity lam θ := by
  simp only [gwwWeakDensity, neg_div, Real.cos_neg, Real.sin_neg, neg_sq]

/-- Exact change of variables `u = sin (φ / 2) / √(λ / 2)` against `gwwWeakDensity lam`. -/
lemma integral_mul_gwwWeakDensity {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (h : ℝ → ℝ) :
    (∫ φ in -Real.pi..Real.pi,
        h (Real.sin (φ / 2) / Real.sqrt (lam / 2)) * gwwWeakDensity lam φ) =
      (2 / Real.pi) * ∫ u in (-1 : ℝ)..1, h u * Real.sqrt (1 - u ^ 2) := by
  let c : ℝ := Real.sqrt (lam / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
  have hc_le : c ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  let θ₀ : ℝ := 2 * Real.arcsin c
  have hθ₀_pos : 0 < θ₀ := by
    have : 0 < Real.arcsin c := Real.arcsin_pos.mpr hc_pos
    linarith
  have hθ₀_le : θ₀ ≤ Real.pi := by
    have : Real.arcsin c ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two c
    linarith
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → ℝ := fun φ => Real.sin (φ / 2) / c
  have himg : f '' Ioo (-θ₀) θ₀ = Ioo (-1) 1 := by
    ext u
    constructor
    · rintro ⟨φ, ⟨hlo, hhi⟩, rfl⟩
      have h1 : -(Real.pi / 2) ≤ -Real.arcsin c := by linarith [Real.arcsin_le_pi_div_two c]
      have h2 : Real.arcsin c ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two c
      have hlo' : -Real.arcsin c < φ / 2 := by linarith
      have hhi' : φ / 2 < Real.arcsin c := by linarith
      have hsin_lo : -c < Real.sin (φ / 2) := by
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two h1 (by linarith) hlo'
        rwa [Real.sin_neg, Real.sin_arcsin (by linarith) hc_le] at this
      have hsin_hi : Real.sin (φ / 2) < c := by
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h2 hhi'
        rwa [Real.sin_arcsin (by linarith) hc_le] at this
      exact ⟨by rw [lt_div_iff₀ hc_pos]; linarith, by rw [div_lt_iff₀ hc_pos]; linarith⟩
    · rintro ⟨hm1, h1⟩
      have huc_lo : -1 ≤ u * c := by nlinarith
      have huc_hi : u * c ≤ 1 := by nlinarith
      refine ⟨2 * Real.arcsin (u * c), ⟨?_, ?_⟩, ?_⟩
      · have hlt : -c < u * c := by nlinarith
        have := Real.arcsin_lt_arcsin (by linarith) hlt huc_hi
        rw [Real.arcsin_neg] at this
        linarith
      · have hlt : u * c < c := by nlinarith
        have := Real.arcsin_lt_arcsin huc_lo hlt hc_le
        linarith
      · dsimp only [f]
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin huc_lo huc_hi,
          mul_div_cancel_right₀ _ hc_pos.ne']
  have hderiv : ∀ φ ∈ Ioo (-θ₀) θ₀, HasDerivWithinAt f (Real.cos (φ / 2) / (2 * c)) (Ioo (-θ₀) θ₀) φ := by
    intro φ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) φ := by
      simpa using (hasDerivAt_id φ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (t / 2) / c) (Real.cos (φ / 2) * (1 / 2) / c) φ :=
      (h1.sin).div_const c
    exact (h2.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn f (Ioo (-θ₀) θ₀) := by
    intro a ha b hb hab
    have hsin : Real.sin (a / 2) = Real.sin (b / 2) := by
      dsimp only [f] at hab; exact (div_left_inj' hc_pos.ne').mp hab
    have ha' : a / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hhalf := Real.injOn_sin ha' hb' hsin
    linarith
  have hsupp : (∫ φ in -Real.pi..Real.pi, h (f φ) * gwwWeakDensity lam φ) =
      ∫ φ in Ioo (-θ₀) θ₀, h (f φ) * gwwWeakDensity lam φ := by
    rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) ?_
    refine ae_of_all _ fun φ hφ => ?_
    have hout : ¬ (φ ∈ Ioo (-θ₀) θ₀) := hφ.2
    have hsin_ge : c ≤ |Real.sin (φ / 2)| := by
      have hrange : φ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hφ.1.1], by linarith [hφ.1.2]⟩
      rcases le_or_gt θ₀ φ with hge | hlt
      · have h1 : Real.arcsin c ≤ φ / 2 := by linarith
        have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.arcsin_le_pi_div_two c]) hrange.2.le h1
        rw [Real.sin_arcsin (by linarith) hc_le] at h2
        exact h2.trans (le_abs_self _)
      · have hle : φ ≤ -θ₀ := by
          by_contra hcon; exact hout ⟨by linarith, hlt⟩
        have h1 : φ / 2 ≤ -Real.arcsin c := by linarith
        have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
          hrange.1.le (by linarith [Real.arcsin_le_pi_div_two c]) h1
        rw [Real.sin_neg, Real.sin_arcsin (by linarith) hc_le] at h2
        exact (by linarith : c ≤ -Real.sin (φ / 2)).trans (neg_le_abs _)
    have hsq_ge : lam / 2 ≤ Real.sin (φ / 2) ^ 2 := by
      rw [← hc_sq, ← sq_abs (Real.sin (φ / 2))]
      exact pow_le_pow_left₀ hc_pos.le hsin_ge 2
    rw [gwwWeakDensity_eq_zero_of_ge hsq_ge, mul_zero]
  rw [hsupp, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hsqrt : Real.sqrt (lam / 2 - Real.sin (φ / 2) ^ 2) = c * Real.sqrt (1 - f φ ^ 2) := by
    have hfac : lam / 2 - Real.sin (φ / 2) ^ 2 = c ^ 2 * (1 - f φ ^ 2) := by
      dsimp only [f]; field_simp [hc_pos.ne']; linarith [hc_sq]
    rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < Real.cos (φ / 2) / (2 * c)),
    gwwWeakDensity, hsqrt]
  have hlam_eq : lam = 2 * c ^ 2 := by linarith [hc_sq]
  rw [hlam_eq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne, hc_pos.ne']

lemma gwwWeakDensity_admissible {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    GWWAdmissibleDensity (gwwWeakDensity lam) := by
  refine ⟨BoundedOnCircle.of_continuousOn (continuous_gwwWeakDensity lam).continuousOn,
    fun θ hθ => ?_, ?_⟩
  · rw [gwwWeakDensity]
    have hcos : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcoef : 0 ≤ 2 / (Real.pi * lam) := by positivity
    exact mul_nonneg (mul_nonneg hcoef hcos) (Real.sqrt_nonneg _)
  · have h := integral_mul_gwwWeakDensity hlam0 hlam2 (fun _ => (1 : ℝ))
    simp only [one_mul] at h
    rw [h, integral_sqrt_one_sub_sq]
    field_simp [Real.pi_ne_zero]

/-- Exact weak-coupling average plaquette `1 - λ / 4`. -/
theorem gwwWeakDensity_plaquette {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    fourierCosMode (gwwWeakDensity lam) 1 = 1 - lam / 4 := by
  have hc_sq : Real.sqrt (lam / 2) ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
  have hcos : ∀ φ : ℝ, Real.cos ((1 : ℕ) * φ) = 1 - lam * (Real.sin (φ / 2) / Real.sqrt (lam / 2)) ^ 2 := by
    intro φ
    have h1 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (φ / 2)]
    rw [Nat.cast_one, one_mul, h1, div_pow, hc_sq]
    field_simp [hlam0.ne']
  unfold fourierCosMode
  simp_rw [hcos]
  rw [integral_mul_gwwWeakDensity hlam0 hlam2 (fun u => 1 - lam * u ^ 2)]
  have hsub : (fun u : ℝ => (1 - lam * u ^ 2) * Real.sqrt (1 - u ^ 2)) =
      fun u => Real.sqrt (1 - u ^ 2) - lam * (u ^ 2 * Real.sqrt (1 - u ^ 2)) :=
    funext fun u => by ring
  rw [hsub, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun u : ℝ => Real.sqrt (1 - u ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => lam * (u ^ 2 * Real.sqrt (1 - u ^ 2))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, integral_sq_mul_sqrt_one_sub_sq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact logarithmic potential of the weak-coupling Wigner-arc density in terms of
    `wignerLogPotential`. -/
theorem logPotential_gwwWeakDensity {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (θ : ℝ) :
    logPotential (gwwWeakDensity lam) θ =
      (1 / 2 : ℝ) * Real.log (2 * lam) +
        wignerLogPotential (Real.sin (θ / 2) / Real.sqrt (lam / 2)) := by
  let c : ℝ := Real.sqrt (lam / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
  let x : ℝ := Real.sin (θ / 2) / c
  have hcont_w : Continuous (gwwWeakDensity lam) := continuous_gwwWeakDensity lam
  have hi_sub : IntervalIntegrable (fun φ => logSineKernel (θ - φ) * gwwWeakDensity lam φ)
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_logSineKernel θ (-Real.pi) Real.pi).mul_continuousOn hcont_w.continuousOn
  have hi_add : IntervalIntegrable (fun φ => logSineKernel (θ + φ) * gwwWeakDensity lam φ)
      volume (-Real.pi) Real.pi := by
    have h1 : IntervalIntegrable (fun φ => logSineKernel (θ + φ)) volume (-Real.pi) Real.pi := by
      refine (intervalIntegrable_logSineKernel (-θ) (-Real.pi) Real.pi).congr_ae (ae_of_all _ fun φ => ?_)
      simp only [logSineKernel]
      rw [show (-θ - φ) / 2 = -((θ + φ) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
    exact h1.mul_continuousOn hcont_w.continuousOn
  have hpair : logPotential (gwwWeakDensity lam) θ =
      (1 / 2 : ℝ) * ∫ φ in -Real.pi..Real.pi,
        (logSineKernel (θ - φ) + logSineKernel (θ + φ)) * gwwWeakDensity lam φ := by
    have hneg : (∫ φ in -Real.pi..Real.pi, logSineKernel (θ + φ) * gwwWeakDensity lam φ) =
        logPotential (gwwWeakDensity lam) θ := by
      have h := intervalIntegral.integral_comp_neg
        (fun φ => logSineKernel (θ + φ) * gwwWeakDensity lam φ) (a := -Real.pi) (b := Real.pi)
      have heq : (fun φ => logSineKernel (θ + -φ) * gwwWeakDensity lam (-φ)) =
          fun φ => logSineKernel (θ - φ) * gwwWeakDensity lam φ := by
        funext φ; rw [← sub_eq_add_neg, gwwWeakDensity_even]
      rw [heq, neg_neg] at h
      exact h.symm
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add hi_sub hi_add, hneg]
    change logPotential (gwwWeakDensity lam) θ =
      (1 / 2 : ℝ) * (logPotential (gwwWeakDensity lam) θ + logPotential (gwwWeakDensity lam) θ)
    ring
  have hprod_id : ∀ φ : ℝ,
      |2 * Real.sin ((θ - φ) / 2)| * |2 * Real.sin ((θ + φ) / 2)| =
        2 * lam * |x - Real.sin (φ / 2) / c| * |x + Real.sin (φ / 2) / c| := by
    intro φ
    have htrig : Real.sin ((θ - φ) / 2) * Real.sin ((θ + φ) / 2) =
        Real.sin (θ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
      have h1 : (θ - φ) / 2 = θ / 2 - φ / 2 := by ring
      have h2 : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
      rw [h1, h2, Real.sin_sub, Real.sin_add]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), Real.sin_sq_add_cos_sq (φ / 2)]
    have hsq : Real.sin (θ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 =
        (lam / 2) * (x - Real.sin (φ / 2) / c) * (x + Real.sin (φ / 2) / c) := by
      dsimp only [x]
      have : (Real.sin (θ / 2) / c - Real.sin (φ / 2) / c) *
          (Real.sin (θ / 2) / c + Real.sin (φ / 2) / c) =
          (Real.sin (θ / 2) ^ 2 - Real.sin (φ / 2) ^ 2) / c ^ 2 := by ring
      rw [mul_assoc, this, hc_sq]
      field_simp [hlam0.ne']
    rw [← abs_mul]
    have hlhs : (2 * Real.sin ((θ - φ) / 2)) * (2 * Real.sin ((θ + φ) / 2)) =
        2 * lam * (x - Real.sin (φ / 2) / c) * (x + Real.sin (φ / 2) / c) := by
      calc
        (2 * Real.sin ((θ - φ) / 2)) * (2 * Real.sin ((θ + φ) / 2))
            = 4 * (Real.sin ((θ - φ) / 2) * Real.sin ((θ + φ) / 2)) := by ring
        _ = 4 * ((lam / 2) * (x - Real.sin (φ / 2) / c) * (x + Real.sin (φ / 2) / c)) := by
              rw [htrig, hsq]
        _ = 2 * lam * (x - Real.sin (φ / 2) / c) * (x + Real.sin (φ / 2) / c) := by ring
    rw [hlhs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * lam)]
  have hae_add : ∀ᵐ φ ∂volume, Real.sin ((θ + φ) / 2) ≠ 0 := by
    filter_upwards [ae_sin_sub_div_two_ne_zero (-θ)] with φ hφ
    rw [show (θ + φ) / 2 = -((-θ - φ) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hφ
  have hcongr : (∫ φ in -Real.pi..Real.pi,
        (logSineKernel (θ - φ) + logSineKernel (θ + φ)) * gwwWeakDensity lam φ) =
      ∫ φ in -Real.pi..Real.pi,
        (Real.log (2 * lam) + Real.log |x - Real.sin (φ / 2) / c| +
          Real.log |x + Real.sin (φ / 2) / c|) * gwwWeakDensity lam φ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_sin_sub_div_two_ne_zero θ, hae_add] with φ hs ha _
    have h1 : |2 * Real.sin ((θ - φ) / 2)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero two_ne_zero hs)
    have h2 : |2 * Real.sin ((θ + φ) / 2)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero two_ne_zero ha)
    have hprod_ne : 2 * lam * |x - Real.sin (φ / 2) / c| * |x + Real.sin (φ / 2) / c| ≠ 0 := by
      rw [← hprod_id φ]; exact mul_ne_zero h1 h2
    have h3 : |x - Real.sin (φ / 2) / c| ≠ 0 := fun h0 => hprod_ne (by simp [h0])
    have h4 : |x + Real.sin (φ / 2) / c| ≠ 0 := fun h0 => hprod_ne (by simp [h0])
    have hlog_eq : logSineKernel (θ - φ) + logSineKernel (θ + φ) =
        Real.log (2 * lam) + Real.log |x - Real.sin (φ / 2) / c| +
          Real.log |x + Real.sin (φ / 2) / c| := by
      rw [logSineKernel, logSineKernel, ← Real.log_mul h1 h2, hprod_id φ,
        Real.log_mul (mul_ne_zero (by linarith) h3) h4, Real.log_mul (by linarith) h3]
    rw [hlog_eq]
  rw [hpair, hcongr,
    integral_mul_gwwWeakDensity hlam0 hlam2
      (fun u => Real.log (2 * lam) + Real.log |x - u| + Real.log |x + u|)]
  have hsqrt_cont : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ 2)) := by fun_prop
  have hi_c : IntervalIntegrable (fun u : ℝ => Real.log (2 * lam) * Real.sqrt (1 - u ^ 2))
      volume (-1) 1 := (continuous_const.mul hsqrt_cont).intervalIntegrable _ _
  have hi_x : IntervalIntegrable (fun u : ℝ => Real.log |x - u| * Real.sqrt (1 - u ^ 2))
      volume (-1) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ => Real.log |x - u|) volume (-1) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ => Real.log (x - u)) volume (-1) 1 := by
        have h1 := (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x - (-1))).comp_sub_left x
        simpa [sub_sub_cancel] using h1.symm
      simpa [Real.log_abs] using h0
    exact hlog.mul_continuousOn hsqrt_cont.continuousOn
  have hi_nx : IntervalIntegrable (fun u : ℝ => Real.log |x + u| * Real.sqrt (1 - u ^ 2))
      volume (-1) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ => Real.log |x + u|) volume (-1) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ => Real.log (-x - u)) volume (-1) 1 := by
        have h1 := (intervalIntegral.intervalIntegrable_log' (a := -x - 1) (b := -x - (-1))).comp_sub_left (-x)
        simpa [sub_sub_cancel] using h1.symm
      have heq : (fun u : ℝ => Real.log |x + u|) = fun u => Real.log (-x - u) := by
        funext u; rw [show -x - u = -(x + u) by ring, Real.log_neg_eq_log, Real.log_abs]
      rwa [heq]
    exact hlog.mul_continuousOn hsqrt_cont.continuousOn
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (hi_c.add hi_x) hi_nx, intervalIntegral.integral_add hi_c hi_x,
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  have hplus_eq : (∫ u in (-1 : ℝ)..1, Real.log |x + u| * Real.sqrt (1 - u ^ 2)) =
      ∫ u in (-1 : ℝ)..1, Real.log |-x - u| * Real.sqrt (1 - u ^ 2) := by
    congr 1; funext u; rw [show -x - u = -(x + u) by ring, abs_neg]
  rw [hplus_eq]
  have hw1 : (2 / Real.pi) * (∫ u in (-1 : ℝ)..1, Real.log |x - u| * Real.sqrt (1 - u ^ 2)) =
      wignerLogPotential x := rfl
  have hw2 : (2 / Real.pi) * (∫ u in (-1 : ℝ)..1, Real.log |-x - u| * Real.sqrt (1 - u ^ 2)) =
      wignerLogPotential x := by
    rw [← wignerLogPotential_neg x]; rfl
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (1 / 2 : ℝ) * ((2 / Real.pi) * (Real.log (2 * lam) * (Real.pi / 2) +
        (∫ u in (-1 : ℝ)..1, Real.log |x - u| * Real.sqrt (1 - u ^ 2)) +
        (∫ u in (-1 : ℝ)..1, Real.log |-x - u| * Real.sqrt (1 - u ^ 2))))
        = (1 / 2 : ℝ) * (Real.log (2 * lam) +
            (2 / Real.pi) * (∫ u in (-1 : ℝ)..1, Real.log |x - u| * Real.sqrt (1 - u ^ 2)) +
            (2 / Real.pi) * (∫ u in (-1 : ℝ)..1, Real.log |-x - u| * Real.sqrt (1 - u ^ 2))) := by
          field_simp [hpi]
    _ = (1 / 2 : ℝ) * Real.log (2 * lam) + wignerLogPotential x := by
          rw [hw1, hw2]; ring

/-- Equilibrium potential equals `gwwWeakConst λ` on the support `sin^2(θ/2) ≤ λ/2`. -/
theorem gwwWeakPotential_eq_const_of_le {lam θ : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2)
    (hθ : Real.sin (θ / 2) ^ 2 ≤ lam / 2) :
    gwwWeakPotential lam θ = gwwWeakConst lam := by
  let c : ℝ := Real.sqrt (lam / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
  let x : ℝ := Real.sin (θ / 2) / c
  have hx : |x| ≤ 1 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
    have hsq : Real.sin (θ / 2) ^ 2 ≤ c ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos hc_pos] at habs
  rw [gwwWeakPotential, logPotential_gwwWeakDensity hlam0 hlam2 θ,
    wignerLogPotential_eq_of_abs_le_one hx, gwwWeakConst]
  have hcos : Real.cos θ = 1 - lam * x ^ 2 := by
    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    dsimp only [x]; rw [h1, div_pow, hc_sq]; field_simp [hlam0.ne']
  rw [hcos, Real.log_mul two_ne_zero hlam0.ne', Real.log_div two_ne_zero hlam0.ne']
  field_simp [hlam0.ne']; ring

/-- Equilibrium potential is strictly below `gwwWeakConst λ` outside the support. -/
theorem gwwWeakPotential_lt_const_of_gt {lam θ : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2)
    (hθ : lam / 2 < Real.sin (θ / 2) ^ 2) :
    gwwWeakPotential lam θ < gwwWeakConst lam := by
  let c : ℝ := Real.sqrt (lam / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
  let x : ℝ := Real.sin (θ / 2) / c
  have hx_gt : 1 < |x| := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hc_pos, one_lt_div hc_pos]
    have hsq : c ^ 2 < Real.sin (θ / 2) ^ 2 := by linarith
    have := sq_lt_sq.mp hsq
    rwa [abs_of_pos hc_pos] at this
  rw [gwwWeakPotential, logPotential_gwwWeakDensity hlam0 hlam2 θ,
    wignerLogPotential_eq_of_abs_ge_one hx_gt.le, gwwWeakConst]
  have hcos : Real.cos θ = 1 - lam * x ^ 2 := by
    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    dsimp only [x]; rw [h1, div_pow, hc_sq]; field_simp [hlam0.ne']
  rw [hcos, Real.log_mul two_ne_zero hlam0.ne', Real.log_div two_ne_zero hlam0.ne']
  have hex : 0 < wignerExcess |x| := wignerExcess_pos hx_gt
  have hsimp : (2 / lam) * (1 - lam * x ^ 2) +
      2 * ((1 / 2 : ℝ) * (Real.log 2 + Real.log lam) +
        (x ^ 2 - 1 / 2 - Real.log 2 - wignerExcess |x|)) =
      2 / lam - 1 - (Real.log 2 - Real.log lam) - 2 * wignerExcess |x| := by
    field_simp [hlam0.ne']; ring
  rw [hsimp]
  linarith

lemma gwwWeakPotential_le_const {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) (θ : ℝ) :
    gwwWeakPotential lam θ ≤ gwwWeakConst lam := by
  rcases le_or_gt (Real.sin (θ / 2) ^ 2) (lam / 2) with h | h
  · exact (gwwWeakPotential_eq_const_of_le hlam0 hlam2 h).le
  · exact (gwwWeakPotential_lt_const_of_gt hlam0 hlam2 h).le

/-- Exact Gross–Witten–Wadia weak-coupling energy `2/λ - 3/4 - (1/2) log (2/λ)`. -/
theorem gwwEnergy_weakDensity {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) :
    gwwEnergy lam (gwwWeakDensity lam) = 2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam) := by
  have hadm := gwwWeakDensity_admissible hlam0 hlam2
  have hplaq := gwwWeakDensity_plaquette hlam0 hlam2
  have hpt : ∀ θ : ℝ, gwwWeakDensity lam θ * logPotential (gwwWeakDensity lam) θ =
      (1 / 2 : ℝ) * (gwwWeakConst lam * gwwWeakDensity lam θ -
        (2 / lam) * (Real.cos θ * gwwWeakDensity lam θ)) := by
    intro θ
    rcases le_or_gt (Real.sin (θ / 2) ^ 2) (lam / 2) with h | h
    · have hU := gwwWeakPotential_eq_const_of_le hlam0 hlam2 h
      rw [gwwWeakPotential] at hU
      linarith [show gwwWeakDensity lam θ * (gwwWeakConst lam - (2 / lam) * Real.cos θ) =
        gwwWeakDensity lam θ * (2 * logPotential (gwwWeakDensity lam) θ) by rw [← hU]; ring]
    · rw [gwwWeakDensity_eq_zero_of_ge h.le]; ring
  have hlogE : logEnergy (gwwWeakDensity lam) = -(1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 / lam) := by
    rw [logEnergy, crossLogEnergy]
    simp_rw [hpt]
    have hc : IntervalIntegrable (fun θ => Real.cos θ * gwwWeakDensity lam θ) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.mul (continuous_gwwWeakDensity lam)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hadm.boundedOnCircle.intervalIntegrable.const_mul _) (hc.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hadm.integral_eq_one]
    have hc1 : (∫ θ in -Real.pi..Real.pi, Real.cos θ * gwwWeakDensity lam θ) = 1 - lam / 4 := by
      simpa [fourierCosMode] using hplaq
    rw [hc1, gwwWeakConst]
    field_simp [hlam0.ne']; ring
  rw [gwwEnergy, hplaq, hlogE]
  field_simp [hlam0.ne']; ring

/-- Weak-coupling (`0 < λ ≤ 2`) variational maximizer theorem:
    for every admissible density `ρ`, `gwwEnergy λ ρ ≤ 2/λ - 3/4 - (1/2) log (2/λ)`,
    with equality if and only if `ρ = gwwWeakDensity λ` a.e. on `(-π, π]`. -/
theorem gww_weak_coupling_maximizer {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2) {ρ : ℝ → ℝ}
    (hρ : GWWAdmissibleDensity ρ) :
    gwwEnergy lam ρ ≤ 2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam) ∧
      (gwwEnergy lam ρ = 2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam) ↔
        ∀ᵐ θ ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), ρ θ = gwwWeakDensity lam θ) := by
  let ρ₀ := gwwWeakDensity lam
  have hρ₀ := gwwWeakDensity_admissible hlam0 hlam2
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hdiff_bdd : BoundedOnCircle (fun θ => ρ θ - ρ₀ θ) :=
    hρ.boundedOnCircle.sub hρ₀.boundedOnCircle
  have hU_cont : Continuous (gwwWeakPotential lam) := by
    have heq : gwwWeakPotential lam = fun θ =>
        gwwWeakConst lam - 2 * wignerExcess (max 1 |Real.sin (θ / 2) / Real.sqrt (lam / 2)|) := by
      funext θ
      have hc_pos : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.mpr (by linarith)
      have hc_sq : Real.sqrt (lam / 2) ^ 2 = lam / 2 := Real.sq_sqrt (by linarith)
      rcases le_or_gt (Real.sin (θ / 2) ^ 2) (lam / 2) with h | h
      · have habs : |Real.sin (θ / 2) / Real.sqrt (lam / 2)| ≤ 1 := by
          rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
          have := sq_le_sq.mp (by linarith : Real.sin (θ / 2) ^ 2 ≤ Real.sqrt (lam / 2) ^ 2)
          rwa [abs_of_pos hc_pos] at this
        rw [gwwWeakPotential_eq_const_of_le hlam0 hlam2 h, max_eq_left habs, wignerExcess]
        simp
      · have habs : 1 ≤ |Real.sin (θ / 2) / Real.sqrt (lam / 2)| := by
          rw [abs_div, abs_of_pos hc_pos, one_le_div hc_pos]
          have := sq_le_sq.mp (by linarith : Real.sqrt (lam / 2) ^ 2 ≤ Real.sin (θ / 2) ^ 2)
          rwa [abs_of_pos hc_pos] at this
        rw [max_eq_right habs, gwwWeakPotential, logPotential_gwwWeakDensity hlam0 hlam2 θ,
          wignerLogPotential_eq_of_abs_ge_one habs, gwwWeakConst]
        have hcos : Real.cos θ = 1 - lam * (Real.sin (θ / 2) / Real.sqrt (lam / 2)) ^ 2 := by
          have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
            have h2 := Real.cos_two_mul' (θ / 2)
            rw [show 2 * (θ / 2) = θ by ring] at h2
            linarith [Real.sin_sq_add_cos_sq (θ / 2)]
          rw [h1, div_pow, hc_sq]; field_simp [hlam0.ne']
        rw [hcos, Real.log_mul two_ne_zero hlam0.ne', Real.log_div two_ne_zero hlam0.ne']
        field_simp [hlam0.ne']; ring
    rw [heq]
    refine continuous_const.sub (continuous_const.mul ?_)
    let y : ℝ → ℝ := fun θ => max 1 |Real.sin (θ / 2) / Real.sqrt (lam / 2)|
    have hy_cont : Continuous y := by fun_prop
    have h1 : Continuous (fun θ => y θ * Real.sqrt (y θ ^ 2 - 1)) := by fun_prop
    have h2 : Continuous (fun θ => Real.log (y θ + Real.sqrt (y θ ^ 2 - 1))) :=
      Continuous.log (by fun_prop) fun θ => by
        have hy1 : 1 ≤ y θ := le_max_left _ _
        have hs : 0 ≤ Real.sqrt (y θ ^ 2 - 1) := Real.sqrt_nonneg _
        linarith
    exact h1.sub h2
  have hlog_pot_cont : Continuous (logPotential ρ₀) := by
    have heq : logPotential ρ₀ = fun θ => (1 / 2 : ℝ) * (gwwWeakPotential lam θ - (2 / lam) * Real.cos θ) := by
      funext θ; rw [gwwWeakPotential]; ring
    rw [heq]; fun_prop
  have hexpand : gwwEnergy lam ρ - gwwEnergy lam ρ₀ =
      (∫ θ in -Real.pi..Real.pi, ρ θ * (gwwWeakPotential lam θ - gwwWeakConst lam)) +
        logEnergy (fun θ => ρ θ - ρ₀ θ) := by
    have hdiff_cos : fourierCosMode ρ 1 - fourierCosMode ρ₀ 1 =
        ∫ θ in -Real.pi..Real.pi, (ρ θ - ρ₀ θ) * Real.cos θ := by
      have hi_ρ : IntervalIntegrable (fun θ => ρ θ * Real.cos θ) volume (-Real.pi) Real.pi := by
        have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
          (hρ.boundedOnCircle.cos_mul_integrableOn 1)
        simpa [one_mul, mul_comm] using h1
      have hi_ρ0 : IntervalIntegrable (fun θ => ρ₀ θ * Real.cos θ) volume (-Real.pi) Real.pi := by
        have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
          (hρ₀.boundedOnCircle.cos_mul_integrableOn 1)
        simpa [one_mul, mul_comm] using h1
      simp only [fourierCosMode, Nat.cast_one, one_mul, sub_mul]
      rw [intervalIntegral.integral_sub hi_ρ hi_ρ0]
      congr 1
      · congr 1; funext θ; ring
      · congr 1; funext θ; ring
    have hlin : (2 / lam) * (∫ θ in -Real.pi..Real.pi, (ρ θ - ρ₀ θ) * Real.cos θ) +
        2 * crossLogEnergy (fun θ => ρ θ - ρ₀ θ) ρ₀ =
        ∫ θ in -Real.pi..Real.pi, ρ θ * (gwwWeakPotential lam θ - gwwWeakConst lam) := by
      rw [crossLogEnergy, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hi1 : IntervalIntegrable (fun θ => (2 / lam) * ((ρ θ - ρ₀ θ) * Real.cos θ))
          volume (-Real.pi) Real.pi := by
        have h1 : IntervalIntegrable (fun θ => Real.cos (1 * θ) * (ρ θ - ρ₀ θ)) volume (-Real.pi) Real.pi :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hdiff_bdd.cos_mul_integrableOn 1)
        have h2 : (fun θ => (2 / lam) * ((ρ θ - ρ₀ θ) * Real.cos θ)) =
            fun θ => (2 / lam) * (Real.cos (1 * θ) * (ρ θ - ρ₀ θ)) := funext fun θ => by
          rw [one_mul]; ring
        rw [h2]; exact h1.const_mul _
      have hi2 : IntervalIntegrable (fun θ => 2 * ((ρ θ - ρ₀ θ) * logPotential ρ₀ θ))
          volume (-Real.pi) Real.pi :=
        ((hdiff_bdd.intervalIntegrable).mul_continuousOn hlog_pot_cont.continuousOn).const_mul 2
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hsubC : (∫ θ in -Real.pi..Real.pi, (ρ θ - ρ₀ θ) * gwwWeakConst lam) = 0 := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub hρ.boundedOnCircle.intervalIntegrable
            hρ₀.boundedOnCircle.intervalIntegrable,
          hρ.integral_eq_one, hρ₀.integral_eq_one, sub_self, zero_mul]
      have hiU : IntervalIntegrable (fun θ => (ρ θ - ρ₀ θ) * gwwWeakPotential lam θ)
          volume (-Real.pi) Real.pi :=
        hdiff_bdd.intervalIntegrable.mul_continuousOn hU_cont.continuousOn
      have hiC : IntervalIntegrable (fun θ => (ρ θ - ρ₀ θ) * gwwWeakConst lam)
          volume (-Real.pi) Real.pi :=
        hdiff_bdd.intervalIntegrable.mul_const _
      have hmerge : (fun θ => (2 / lam) * ((ρ θ - ρ₀ θ) * Real.cos θ) +
          2 * ((ρ θ - ρ₀ θ) * logPotential ρ₀ θ)) =
          fun θ => (ρ θ - ρ₀ θ) * gwwWeakPotential lam θ := funext fun θ => by
        rw [gwwWeakPotential]; ring
      rw [hmerge, ← sub_zero (∫ θ in -Real.pi..Real.pi, (ρ θ - ρ₀ θ) * gwwWeakPotential lam θ),
        ← hsubC, ← intervalIntegral.integral_sub hiU hiC]
      congr 1; funext θ
      rcases le_or_gt (Real.sin (θ / 2) ^ 2) (lam / 2) with h | h
      · rw [gwwWeakPotential_eq_const_of_le hlam0 hlam2 h]; ring
      · have h0 : ρ₀ θ = 0 := gwwWeakDensity_eq_zero_of_ge h.le
        rw [h0]; ring
    have hE_diff : gwwEnergy lam ρ - gwwEnergy lam ρ₀ =
        (2 / lam) * (fourierCosMode ρ 1 - fourierCosMode ρ₀ 1) + (logEnergy ρ - logEnergy ρ₀) := by
      rw [gwwEnergy, gwwEnergy]; ring
    rw [hE_diff, hdiff_cos, logEnergy_sub_expansion hρ.boundedOnCircle hρ₀.boundedOnCircle,
      ← add_assoc, hlin]
  have hfirst_nonpos : (∫ θ in -Real.pi..Real.pi, ρ θ * (gwwWeakPotential lam θ - gwwWeakConst lam)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hpi]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonpos_of_nonneg_of_nonpos (hρ.nonneg θ hθ)
      (sub_nonpos.mpr (gwwWeakPotential_le_const hlam0 hlam2 θ))
  have hsec_nonpos : logEnergy (fun θ => ρ θ - ρ₀ θ) ≤ 0 := logEnergy_nonpos hdiff_bdd
  have hE0 := gwwEnergy_weakDensity hlam0 hlam2
  have hle : gwwEnergy lam ρ ≤ 2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam) := by
    linarith [hexpand, hfirst_nonpos, hsec_nonpos, hE0]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hlog0 : logEnergy (fun θ => ρ θ - ρ₀ θ) = 0 := by
      linarith [hexpand, hfirst_nonpos, hsec_nonpos, hE0, heq]
    have hmean0 : ∫ θ in -Real.pi..Real.pi, (ρ θ - ρ₀ θ) = 0 := by
      rw [intervalIntegral.integral_sub hρ.boundedOnCircle.intervalIntegrable
        hρ₀.boundedOnCircle.intervalIntegrable,
        hρ.integral_eq_one, hρ₀.integral_eq_one, sub_self]
    have hae := (logEnergy_eq_zero_iff hdiff_bdd hmean0).mp hlog0
    filter_upwards [hae] with θ hθ
    exact sub_eq_zero.mp hθ
  · intro hae
    have hmode_eq : ∀ k : ℕ, fourierCosMode ρ k = fourierCosMode ρ₀ k ∧
        fourierSinMode ρ k = fourierSinMode ρ₀ k := fun k => by
      constructor
      · rw [fourierCosMode, fourierCosMode, intervalIntegral.integral_of_le hpi,
          intervalIntegral.integral_of_le hpi]
        refine integral_congr_ae ?_; filter_upwards [hae] with θ hθ; rw [hθ]
      · rw [fourierSinMode, fourierSinMode, intervalIntegral.integral_of_le hpi,
          intervalIntegral.integral_of_le hpi]
        refine integral_congr_ae ?_; filter_upwards [hae] with θ hθ; rw [hθ]
    rw [gwwEnergy, logEnergy_eq_neg_tsum hρ.boundedOnCircle]
    simp_rw [fun k => (hmode_eq k).1, fun k => (hmode_eq k).2]
    rw [← logEnergy_eq_neg_tsum hρ₀.boundedOnCircle, ← gwwEnergy, hE0]

end EverythingIsALie.YangMills2D.GrossWittenWadia
