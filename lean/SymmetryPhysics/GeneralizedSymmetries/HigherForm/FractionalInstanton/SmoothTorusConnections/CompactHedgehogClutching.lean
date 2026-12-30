/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.CompactHedgehogCore

/-!
# Proved Integer Winding `deg(g_k) = k` for Smooth Periodic `T³ → SU(2)` Clutching Maps

This module proves unconditionally (as a theorem, never a hypothesis) that the smooth (`C³`),
strictly `ℤ³`-periodic `SU(2)` clutching maps `periodicHedgehog k : T³ → SU(2)` have exact
3D Maurer–Cartan winding number `k ∈ ℤ`:

1. **Exact Pointwise Winding Density (`wzDensity_compactHedgehog`):** Evaluates
   `wzDensity (compactHedgehog k) y` on `ℝ³ \ ({0} ∪ S²(1/3))` via the radial trigonometric
   representation and `sum_eps3_trace_su2Lie_triple`.
2. **Exact Winding Number (`windingNumber_compactHedgehog`):** Uses 3D spherical integration
   (`integral_radial_fin3`) and the 1D Fundamental Theorem of Calculus on `[0, 1/3]` to prove
   `windingNumber (compactHedgehog k) = (k : ℝ)` for every `k : ℤ`.
3. **Smooth Periodic `T³ → SU(2)` Map (`periodicHedgehog k`):** Proves `ContDiff ℝ 3`, `IsSU2`,
   exact `ℤ³`-periodicity, and `∫ y in [0,1]³, wzDensity (periodicHedgehog k) y = (k : ℝ)`
   (matching `windingNumber (hedgehogMap k) = (k : ℝ)` from `ChernSimonsLevelQuantization`).
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology
open Matrix MeasureTheory Real Set Filter
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization

noncomputable section

/-! ### 1. Exact Pointwise Winding Density and Winding Number `W = k` -/

private lemma partialDeriv_congr_nhds {f g : (Fin 3 → ℝ) → Mat2C} {y : Fin 3 → ℝ}
    (h : f =ᶠ[𝓝 y] g) (i : Fin 3) : partialDeriv f i y = partialDeriv g i y := by
  unfold partialDeriv
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Mat2C => L (Pi.single i 1))
    (Filter.EventuallyEq.fderiv_eq h)

/-- Radial winding density profile of `compactHedgehog k`: supported on `(0, 1/3)`. -/
def compactRadialDensity (k : ℤ) (r : ℝ) : ℝ :=
  if r < 1 / 3 then
    (1 / (2 * Real.pi ^ 2)) * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 / r ^ 2 *
      ((k : ℝ) * compactAngleDeriv r)
  else 0

theorem wzDensity_compactHedgehog (k : ℤ) {y : Fin 3 → ℝ} (hy0 : y ≠ 0)
    (hy_ne : eucNorm y ≠ 1 / 3) :
    wzDensity (compactHedgehog k) y = compactRadialDensity k (eucNorm y) := by
  rcases lt_or_gt_of_ne hy_ne with hlt | hgt
  · rw [compactRadialDensity, if_pos hlt]
    have hr : 0 < eucNorm y := eucNorm_pos_of_ne_zero hy0
    have hrne : eucNorm y ≠ 0 := hr.ne'
    let r := eucNorm y
    let α := (k : ℝ) * compactAngle r
    let c := Real.cos α
    let s := Real.sin α
    let fp := (k : ℝ) * compactAngleDeriv r
    let U : Mat2C := ((-1 : ℝ) ^ k) • (1 : Mat2C)
    have hU : Uᴴ * U = 1 := by
      have hsq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]; simp
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, ← mul_assoc, hsq]
    let g0 : (Fin 3 → ℝ) → Mat2C := fun z =>
      Real.cos ((k : ℝ) * compactAngle (eucNorm z)) • (1 : Mat2C) +
        (Real.sin ((k : ℝ) * compactAngle (eucNorm z)) / eucNorm z) • su2Lie z
    have hopen : IsOpen {z : Fin 3 → ℝ | z ≠ 0 ∧ eucNorm z < 1 / 3} :=
      isOpen_ne.inter (isOpen_lt (Real.continuous_sqrt.comp contDiff_r2.continuous) continuous_const)
    have hEv : compactHedgehog k =ᶠ[𝓝 y] fun z => U * g0 z := by
      filter_upwards [hopen.mem_nhds ⟨hy0, hlt⟩] with z ⟨hz0, hz1⟩
      rw [compactHedgehog_eq_trig k hz0 hz1]
      simp [U, g0]
    have hθ1 : HasDerivAt (fun t : ℝ => (k : ℝ) * compactAngle t) fp r :=
      (hasDerivAt_compactAngle hr hlt).const_mul (k : ℝ)
    have ha1 : HasDerivAt (fun t : ℝ => Real.cos ((k : ℝ) * compactAngle t)) (-s * fp) r := by
      change HasDerivAt (Real.cos ∘ fun t : ℝ => (k : ℝ) * compactAngle t) _ r
      exact ((Real.hasDerivAt_cos α).comp r hθ1).congr_deriv (by simp [s, α])
    have hb1 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * compactAngle t) / t)
        (c * fp / r - s / r ^ 2) r := by
      have hsin1 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * compactAngle t)) (c * fp) r := by
        change HasDerivAt (Real.sin ∘ fun t : ℝ => (k : ℝ) * compactAngle t) _ r
        exact ((Real.hasDerivAt_sin α).comp r hθ1).congr_deriv (by simp [c, α])
      exact (hsin1.div (hasDerivAt_id r) hrne).congr_deriv
        (by dsimp only [id, s, α]; field_simp [hrne])
    have ha := ha1.comp_hasFDerivAt y (hasFDerivAt_eucNorm hy0)
    have hb := hb1.comp_hasFDerivAt y (hasFDerivAt_eucNorm hy0)
    have hg0_fd : HasFDerivAt g0 _ y :=
      (ha.smul (hasFDerivAt_const (1 : Mat2C) y)).add (hb.smul su2LieCLM.hasFDerivAt)
    have hwz_eq : wzDensity (compactHedgehog k) y = wzDensity g0 y := by
      have hmc_eq : ∀ i : Fin 3, mcForm (compactHedgehog k) i y = mcForm (fun z => U * g0 z) i y := by
        intro i; unfold mcForm
        rw [hEv.self_of_nhds, partialDeriv_congr_nhds hEv i]
      have htr_eq : wzTraceSum (compactHedgehog k) y = wzTraceSum (fun z => U * g0 z) y := by
        unfold wzTraceSum; simp_rw [hmc_eq]
      rw [wzDensity, htr_eq, ← wzDensity, wzDensity_left_mul hU hg0_fd.differentiableAt]
    rw [hwz_eq]
    have hdg : ∀ j : Fin 3,
        partialDeriv g0 j y =
          (-s * fp * (y j / r)) • (1 : Mat2C) +
            ((c * fp / r - s / r ^ 2) * (y j / r)) • su2Lie y +
            (s / r) • su2Lie (Pi.single j 1) := by
      intro j
      rw [partialDeriv_of_hasFDerivAt hg0_fd j]
      have hpe : ((1 / (2 * r)) • ∑ l : Fin 3, (2 * y l) • proj3 l) (Pi.single j 1) = y j / r := by
        rw [← (hasFDerivAt_eucNorm hy0).fderiv]; exact partialDeriv_eucNorm hy0 j
      change (c • (0 : Mat2C) + (-s * fp * ((1 / (2 * r)) • ∑ l : Fin 3, (2 * y l) • proj3 l)
          (Pi.single j 1)) • (1 : Mat2C)) +
        ((s / r) • su2Lie (Pi.single j 1) +
          ((c * fp / r - s / r ^ 2) * ((1 / (2 * r)) • ∑ l : Fin 3, (2 * y l) • proj3 l)
            (Pi.single j 1)) • su2Lie y) = _
      rw [hpe, smul_zero, zero_add]; abel
    let p := (fp - c * s / r) / r ^ 2
    let q := c * s / r
    let t := s ^ 2 / r ^ 2
    let v : Fin 3 → Fin 3 → ℝ := fun j a =>
      p * y j * y a + q * (if j = a then 1 else 0) + t * cross3 y (Pi.single j 1) a
    have hr2y : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = r ^ 2 := by
      rw [show r = eucNorm y from rfl, eucNorm_sq]; simp [r2, Fin.sum_univ_three]
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hmc : ∀ j : Fin 3, mcForm g0 j y = su2Lie (v j) := by
      intro j
      have hgx : (g0 y)ᴴ = c • (1 : Mat2C) - (s / r) • su2Lie y := by
        simp only [g0, Matrix.conjTranspose_add, c, s, r, α]
        have h1 : (Real.cos α • (1 : Mat2C))ᴴ = Real.cos α • (1 : Mat2C) := by
          ext a b
          simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
            Complex.real_smul, Complex.star_def, eq_comm]
          split_ifs <;> simp only [mul_one, mul_zero, Complex.conj_ofReal, map_zero]
        have h2 : ((Real.sin α / eucNorm y) • su2Lie y)ᴴ =
            -((Real.sin α / eucNorm y) • su2Lie y) := by
          have := matAdjCLM.map_smul (Real.sin α / eucNorm y) (su2Lie y)
          change ((Real.sin α / eucNorm y) • su2Lie y)ᴴ =
            (Real.sin α / eucNorm y) • (su2Lie y)ᴴ at this
          rw [this, su2Lie_conjTranspose, smul_neg]
        rw [h1, h2, sub_eq_add_neg]
      rw [mcForm, hgx, hdg j]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, su2Lie_mul_self, su2Lie_mul_su2Lie, smul_neg, smul_sub,
        smul_smul]
      have hdot : y 0 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0 +
          y 1 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1 +
          y 2 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2 = y j := by fin_cases j <;> simp
      rw [hdot, hr2y]
      have hcoeff1 : c * (-s * fp * (y j / r)) +
          (s / r) * ((c * fp / r - s / r ^ 2) * (y j / r) * r ^ 2) +
          (s / r) * ((s / r) * y j) = 0 := by field_simp [hrne]; ring
      have hcoeffX : c * ((c * fp / r - s / r ^ 2) * (y j / r)) +
          (s / r) * (s * fp * (y j / r)) = p * y j := by
        simp only [p]
        calc c * ((c * fp / r - s / r ^ 2) * (y j / r)) + (s / r) * (s * fp * (y j / r))
            = ((c ^ 2 + s ^ 2) * (fp * r) - c * s) * y j / r ^ 3 := by field_simp [hrne]; ring
          _ = (fp * r - c * s) * y j / r ^ 3 := by rw [hcs, one_mul]
          _ = ((fp * r - c * s) / r) / r ^ 2 * y j := by
                rw [div_div, show r * r ^ 2 = r ^ 3 by ring]; ring
          _ = (fp - c * s / r) / r ^ 2 * y j := by rw [sub_div, mul_div_cancel_right₀ _ hrne]
      have hlin : su2Lie (v j) = (p * y j) • su2Lie y + q • su2Lie (Pi.single j 1) +
          t • su2Lie (cross3 y (Pi.single j 1)) := by
        have hv : v j = (p * y j) • y + q • (Pi.single j 1) + t • cross3 y (Pi.single j 1) := by
          funext a; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm]
        change su2LieCLM (v j) = _
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul]; rfl
      have hcast : ((r ^ 2 : ℝ) : ℂ) • (1 : Mat2C) = (r ^ 2) • (1 : Mat2C) := by
        ext a b; simp [Complex.real_smul]
      rw [hcast, hlin, ← zero_add ((p * y j) • su2Lie y + _), ← zero_smul ℝ (1 : Mat2C),
        ← hcoeff1, ← hcoeffX]
      simp only [q, t, smul_smul]; module
    have htr : wzTraceSum g0 y = ((12 * det3 (v 0) (v 1) (v 2) : ℝ) : ℂ) := by
      unfold wzTraceSum; simp_rw [hmc]; exact sum_eps3_trace_su2Lie_triple v
    have hdet : det3 (v 0) (v 1) (v 2) = fp * s ^ 2 / r ^ 2 := by
      rw [det3_hedgehog_poly y p q t, hr2y]
      have h1 : q + p * r ^ 2 = fp := by
        simp only [p, q]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hrne)]; ring
      have h2 : q ^ 2 + t ^ 2 * r ^ 2 = s ^ 2 / r ^ 2 := by
        simp only [q, t]
        calc (c * s / r) ^ 2 + (s ^ 2 / r ^ 2) ^ 2 * r ^ 2
            = (s ^ 2 / r ^ 2) * (c ^ 2 + s ^ 2) := by field_simp [hrne]
          _ = s ^ 2 / r ^ 2 := by rw [hcs, mul_one]
      rw [h1, h2]; ring
    rw [wzDensity, htr, Complex.ofReal_re, hdet]
    simp only [r, s, fp, α]; field_simp [Real.pi_ne_zero, hrne]; ring
  · rw [compactRadialDensity, if_neg (not_lt.mpr hgt.le)]
    have hEv : compactHedgehog k =ᶠ[𝓝 y] fun _ => (1 : Mat2C) := by
      have hopen : IsOpen {z : Fin 3 → ℝ | 1 / 3 < eucNorm z} :=
        isOpen_lt continuous_const (Real.continuous_sqrt.comp contDiff_r2.continuous)
      filter_upwards [hopen.mem_nhds hgt] with z (hz : 1 / 3 < eucNorm z)
      apply compactHedgehog_eq_one k; rw [← eucNorm_sq]; nlinarith
    have hmc0 : ∀ i : Fin 3, mcForm (compactHedgehog k) i y = 0 := fun i => by
      unfold mcForm
      rw [partialDeriv_congr_nhds hEv i]
      unfold partialDeriv; rw [fderiv_const_apply]; simp
    simp [wzDensity, wzTraceSum, hmc0]

/-- **Exact Integer Winding Number of `compactHedgehog k` on `ℝ³`:**
`windingNumber (compactHedgehog k) = (k : ℝ)` (proved unconditionally for every `k : ℤ`). -/
theorem windingNumber_compactHedgehog (k : ℤ) :
    windingNumber (compactHedgehog k) = (k : ℝ) := by
  have hae : wzDensity (compactHedgehog k) =ᵐ[volume]
      fun y : Fin 3 → ℝ => compactRadialDensity k (eucNorm y) := by
    have h0 : volume ({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) = 0 := measure_singleton 0
    have hsph : volume ({y : Fin 3 → ℝ | eucNorm y = 1 / 3} : Set (Fin 3 → ℝ)) = 0 := by
      have heq : {y : Fin 3 → ℝ | eucNorm y = 1 / 3} =
          (WithLp.toLp 2) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 / 3) := by
        ext y; simp [eucNorm_eq_norm_toLp]
      rw [heq, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
        (Metric.isClosed_sphere.measurableSet.nullMeasurableSet)]
      exact Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 3)) (1 / 3)
    have hunion : volume (({(0 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) ∪
        {y : Fin 3 → ℝ | eucNorm y = 1 / 3}) = 0 := by
      rw [measure_union_null h0 hsph]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hunion
    by_contra hnot
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at hnot
    exact hy (wzDensity_compactHedgehog k hnot.1 hnot.2)
  rw [windingNumber, integral_congr_ae hae, integral_radial_fin3]
  have hsplit : ∫ r in Ioi (0 : ℝ), r ^ 2 * compactRadialDensity k r =
      ∫ r in Ioc (0 : ℝ) (1 / 3),
        (1 / (2 * Real.pi ^ 2)) * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 *
          ((k : ℝ) * compactAngleDeriv r) := by
    have heq_on : Set.EqOn (fun r => r ^ 2 * compactRadialDensity k r)
        (Set.indicator (Ioc (0 : ℝ) (1 / 3)) (fun r =>
          (1 / (2 * Real.pi ^ 2)) * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 *
            ((k : ℝ) * compactAngleDeriv r))) (Ioi (0 : ℝ)) := by
      intro r (hr : 0 < r)
      by_cases hlt : r < 1 / 3
      · simp only [Set.indicator, Set.mem_Ioc, hr, hlt.le, and_self, ↓reduceIte,
          compactRadialDensity, if_pos hlt]
        field_simp [hr.ne']
      · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
        · rw [Set.indicator_of_notMem (fun h => not_le.mpr hgt h.2)]
          simp only [compactRadialDensity, if_neg (not_lt.mpr hgt.le), mul_zero]
        · simp only [Set.indicator, Set.mem_Ioc, hr, le_rfl, and_self, ↓reduceIte,
            compactRadialDensity, if_neg (lt_irrefl _), mul_zero, compactAngleDeriv]
          norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi heq_on,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (fun r hr => hr.1)]
  rw [hsplit, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  let F : ℝ → ℝ := fun r =>
    (1 / (4 * Real.pi ^ 2)) *
      ((k : ℝ) * compactAngle r - (1 / 2 : ℝ) * Real.sin (2 * (k : ℝ) * compactAngle r))
  have hα_cont : ContinuousOn compactAngle (Icc (0 : ℝ) (1 / 3)) :=
    Real.continuous_arccos.continuousOn.comp
      ((continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.pow 2))).pow 8)).sub continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hcont_F : ContinuousOn F (Icc (0 : ℝ) (1 / 3)) :=
    continuousOn_const.mul ((continuousOn_const.mul hα_cont).sub
      (continuousOn_const.mul (Real.continuous_sin.continuousOn.comp
        (continuousOn_const.mul hα_cont) fun _ _ => Set.mem_univ _)))
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) (1 / 3),
      HasDerivAt F ((1 / (2 * Real.pi ^ 2)) * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 *
        ((k : ℝ) * compactAngleDeriv r)) r := by
    intro r ⟨hr0, hr1⟩
    have hα := hasDerivAt_compactAngle hr0 hr1
    have h1 := hα.const_mul (k : ℝ)
    have h2 := hα.const_mul (2 * (k : ℝ))
    have h3 := ((Real.hasDerivAt_sin (2 * (k : ℝ) * compactAngle r)).comp r h2).const_mul (1 / 2 : ℝ)
    refine ((h1.sub h3).const_mul (1 / (4 * Real.pi ^ 2))).congr_deriv ?_
    have hcos : Real.cos (2 * (k : ℝ) * compactAngle r) =
        1 - 2 * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 := by
      rw [show 2 * (k : ℝ) * compactAngle r = 2 * ((k : ℝ) * compactAngle r) by ring,
        Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * compactAngle r)]
    rw [hcos]; ring
  have hint : IntervalIntegrable (fun r =>
      (1 / (2 * Real.pi ^ 2)) * (Real.sin ((k : ℝ) * compactAngle r)) ^ 2 *
        ((k : ℝ) * compactAngleDeriv r)) volume 0 (1 / 3) := by
    have hα' : ContinuousOn compactAngleDeriv (Icc (0 : ℝ) (1 / 3)) := by
      unfold compactAngleDeriv
      refine (continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.pow 2))).pow 3)).div
        (Real.continuous_sqrt.continuousOn.comp
          (by unfold hedgehogPolyP; fun_prop : Continuous (fun r => hedgehogPolyP (9 * r ^ 2))).continuousOn
          fun _ _ => Set.mem_univ _)
        fun r hr => (Real.sqrt_pos.mpr (hedgehogPolyP_pos (by nlinarith [hr.1, hr.2]))).ne'
    exact ((continuousOn_const.mul ((Real.continuous_sin.continuousOn.comp
      (continuousOn_const.mul hα_cont) fun _ _ => Set.mem_univ _).pow 2)).mul
      (continuousOn_const.mul hα')).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hcont_F hderiv hint]
  have hα0 : compactAngle 0 = 0 := by unfold compactAngle; norm_num
  have hα1 : compactAngle (1 / 3) = Real.pi := by unfold compactAngle; norm_num
  have hsin0 : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * k)
  simp only [F, hα0, hα1, mul_zero, Real.sin_zero, hsin0, sub_zero]
  field_simp [Real.pi_ne_zero]

/-! ### 2. Smooth `ℤ³`-Periodic `T³ → SU(2)` Clutching Map with Exact Winding `k` -/

/-- Coordinate wrap `u ↦ u - ⌊u⌋ - 1/2 ∈ [-1/2, 1/2)`. -/
def centerWrap (u : ℝ) : ℝ :=
  u - (⌊u⌋ : ℝ) - 1 / 2

lemma centerWrap_add_one (u : ℝ) : centerWrap (u + 1) = centerWrap u := by
  unfold centerWrap; rw [Int.floor_add_one]; push_cast; ring

/-- Globally `C³`, strictly `ℤ³`-periodic `SU(2)` clutching map on `T³ = ℝ³ / ℤ³` of degree `k : ℤ`,
equal to `1 ∈ SU(2)` in a neighborhood of `∂[0, 1]³`. -/
def periodicHedgehog (k : ℤ) (y : Fin 3 → ℝ) : Mat2C :=
  compactHedgehog k (fun i => centerWrap (y i))

theorem isSU2_periodicHedgehog (k : ℤ) (y : Fin 3 → ℝ) : IsSU2 (periodicHedgehog k y) :=
  isSU2_compactHedgehog k _

theorem periodicHedgehog_periodic (k : ℤ) (i : Fin 3) (y : Fin 3 → ℝ) :
    periodicHedgehog k (Function.update y i (y i + 1)) = periodicHedgehog k y := by
  unfold periodicHedgehog
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp [centerWrap_add_one]
  · simp [Function.update_of_ne h]

theorem periodicHedgehog_eq_one_of_near_int (k : ℤ) {y : Fin 3 → ℝ} {i : Fin 3} {m : ℤ}
    (hy : |y i - (m : ℝ)| < 1 / 12) :
    periodicHedgehog k y = 1 := by
  apply compactHedgehog_eq_one k
  have habs : 5 / 12 < |centerWrap (y i)| := by
    have hlt := abs_lt.mp hy
    by_cases hge : (m : ℝ) ≤ y i
    · have hfl : ⌊y i⌋ = m := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
      have hc : centerWrap (y i) = y i - (m : ℝ) - 1 / 2 := by simp [centerWrap, hfl]
      rw [hc, abs_of_neg (by linarith)]; linarith
    · have hfl : ⌊y i⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hc : centerWrap (y i) = y i - ((m : ℝ) - 1) - 1 / 2 := by simp [centerWrap, hfl]
      rw [hc, abs_of_pos (by linarith)]; linarith
  have hsq_i : (5 / 12 : ℝ) ^ 2 ≤ (centerWrap (y i)) ^ 2 := by nlinarith [sq_abs (centerWrap (y i))]
  have hle : (centerWrap (y i)) ^ 2 ≤ r2 (fun j => centerWrap (y j)) :=
    Finset.single_le_sum (f := fun j : Fin 3 => (centerWrap (y j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem contDiff_periodicHedgehog (k : ℤ) : ContDiff ℝ 3 (periodicHedgehog k) := by
  rw [contDiff_iff_contDiffAt]; intro y
  by_cases hint : ∃ i : Fin 3, ∃ m : ℤ, y i = (m : ℝ)
  · rcases hint with ⟨i, m, hi⟩
    have hEv : periodicHedgehog k =ᶠ[𝓝 y] fun _ => (1 : Mat2C) := by
      have hopen : IsOpen {z : Fin 3 → ℝ | |z i - (m : ℝ)| < 1 / 12} :=
        isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hi])] with z hz
      exact periodicHedgehog_eq_one_of_near_int k hz
    exact contDiffAt_const.congr_of_eventuallyEq hEv
  · push Not at hint
    have hgt : ∀ i : Fin 3, (⌊y i⌋ : ℝ) < y i := fun i =>
      lt_of_le_of_ne (Int.floor_le (y i)) (fun h => hint i ⌊y i⌋ h.symm)
    have hlt : ∀ i : Fin 3, y i < (⌊y i⌋ : ℝ) + 1 := fun i => Int.lt_floor_add_one (y i)
    let U : Set (Fin 3 → ℝ) := Set.univ.pi fun i => Ioo (⌊y i⌋ : ℝ) ((⌊y i⌋ : ℝ) + 1)
    have hUopen : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
    have hyU : y ∈ U := fun i _ => ⟨hgt i, hlt i⟩
    have hEv : periodicHedgehog k =ᶠ[𝓝 y]
        fun z => compactHedgehog k (fun i => z i - (⌊y i⌋ : ℝ) - 1 / 2) := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      unfold periodicHedgehog; congr 1; funext i
      have hfl : ⌊z i⌋ = ⌊y i⌋ := Int.floor_eq_iff.mpr ⟨(hz i trivial).1.le, (hz i trivial).2⟩
      simp [centerWrap, hfl]
    have hcd : ContDiff ℝ 3 (fun z : Fin 3 → ℝ =>
        compactHedgehog k (fun i => z i - (⌊y i⌋ : ℝ) - 1 / 2)) :=
      (contDiff_compactHedgehog k).comp
        (contDiff_pi.mpr fun i => ((contDiff_apply ℝ ℝ i).sub contDiff_const).sub contDiff_const)
    exact hcd.contDiffAt.congr_of_eventuallyEq hEv

/-- **Proved Integer Winding Theorem on `T³ = [0, 1]³`:**
For EVERY integer `k : ℤ`, the 3D Maurer–Cartan winding integral of the smooth periodic map
`periodicHedgehog k : T³ → SU(2)` over `[0, 1]³` equals `(k : ℝ)` (matching `windingNumber (hedgehogMap k)`). -/
theorem integral_unitCube3_wzDensity_periodicHedgehog (k : ℤ) :
    ∫ y in (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1),
      wzDensity (periodicHedgehog k) y = (k : ℝ) := by
  let c : Fin 3 → ℝ := fun _ => 1 / 2
  have hOpen_eq : ∀ y ∈ Set.univ.pi (fun _ : Fin 3 => Ioo (0 : ℝ) 1),
      wzDensity (periodicHedgehog k) y = wzDensity (fun z => compactHedgehog k (z - c)) y := by
    intro y hy
    have hUopen : IsOpen (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hEv : periodicHedgehog k =ᶠ[𝓝 y] fun z => compactHedgehog k (z - c) := by
      filter_upwards [hUopen.mem_nhds hy] with z hz
      unfold periodicHedgehog; congr 1; funext i
      have hfl : ⌊z i⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simpa using (hz i trivial).1.le, by simpa using (hz i trivial).2⟩
      simp [centerWrap, hfl, c]
    have hmc : ∀ i : Fin 3, mcForm (periodicHedgehog k) i y =
        mcForm (fun z => compactHedgehog k (z - c)) i y := fun i => by
      unfold mcForm
      rw [hEv.self_of_nhds, partialDeriv_congr_nhds hEv i]
    simp [wzDensity, wzTraceSum, hmc]
  have hIcc_Ioo : (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    have hsub : (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
      Set.pi_mono fun _ _ => Ioo_subset_Icc_self
    have hdiff : volume ((Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) \
        (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1)) = 0 := by
      have hvol1 : volume (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = 1 := by
        rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc]
      have hvol2 : volume (Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) = 1 := by
        rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ioo]
      rw [measure_sdiff hsub (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet
        (by rw [hvol2]; exact ENNReal.one_ne_top), hvol1, hvol2, tsub_self]
    exact MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff⟩
  rw [← MeasureTheory.setIntegral_congr_set hIcc_Ioo,
    MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) hOpen_eq]
  have hshift_wz : ∀ y : Fin 3 → ℝ,
      wzDensity (fun z => compactHedgehog k (z - c)) y = wzDensity (compactHedgehog k) (y - c) := by
    intro y
    have hmc : ∀ i : Fin 3, mcForm (fun z => compactHedgehog k (z - c)) i y =
        mcForm (compactHedgehog k) i (y - c) := fun i => by
      unfold mcForm partialDeriv; rw [fderiv_comp_sub]
    simp [wzDensity, wzTraceSum, hmc]
  simp_rw [hshift_wz]
  have hpre : (fun y : Fin 3 → ℝ => y - c) ⁻¹' (Set.univ.pi fun _ : Fin 3 => Ioo (-(1 / 2 : ℝ)) (1 / 2)) =
      Set.univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, Pi.sub_apply, c]
    constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]
  rw [← hpre, (measurePreserving_sub_right volume c).setIntegral_preimage_emb
    (MeasurableEquiv.subRight c).measurableEmbedding (wzDensity (compactHedgehog k))
    (Set.univ.pi fun _ : Fin 3 => Ioo (-(1 / 2 : ℝ)) (1 / 2))]
  have hsupp : ∫ y in (Set.univ.pi fun _ : Fin 3 => Ioo (-(1 / 2 : ℝ)) (1 / 2)),
      wzDensity (compactHedgehog k) y = windingNumber (compactHedgehog k) := by
    unfold windingNumber
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hout : 1 / 3 < eucNorm y := by
      have hnot : ¬ (∀ i : Fin 3, -(1 / 2 : ℝ) < y i ∧ y i < 1 / 2) := by
        simpa [Set.mem_univ_pi, Set.mem_Ioo] using hy
      push Not at hnot; rcases hnot with ⟨i, hi⟩
      have habs : 1 / 2 ≤ |y i| := by
        by_cases h1 : -(1 / 2 : ℝ) < y i
        · have h2 := hi h1; rw [abs_of_pos (by linarith)]; exact h2
        · rw [abs_of_neg (by linarith)]; linarith
      have hle : (y i) ^ 2 ≤ r2 y :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      have hsq : (1 / 3 : ℝ) ^ 2 < r2 y := by nlinarith [sq_abs (y i)]
      rw [← eucNorm_sq] at hsq; nlinarith [show 0 ≤ eucNorm y from Real.sqrt_nonneg (r2 y)]
    have hEv : compactHedgehog k =ᶠ[𝓝 y] fun _ => (1 : Mat2C) := by
      have hopen : IsOpen {z : Fin 3 → ℝ | 1 / 3 < eucNorm z} :=
        isOpen_lt continuous_const (Real.continuous_sqrt.comp contDiff_r2.continuous)
      filter_upwards [hopen.mem_nhds hout] with z (hz : 1 / 3 < eucNorm z)
      apply compactHedgehog_eq_one k; rw [← eucNorm_sq]; nlinarith
    have hmc0 : ∀ i : Fin 3, mcForm (compactHedgehog k) i y = 0 := fun i => by
      unfold mcForm
      rw [partialDeriv_congr_nhds hEv i]
      unfold partialDeriv; rw [fderiv_const_apply]; simp
    simp [wzDensity, wzTraceSum, hmc0]
  rw [hsupp, windingNumber_compactHedgehog k]

/-- Concrete degree-1 witness: `periodicHedgehog 1 : T³ → SU(2)` has exact Maurer–Cartan degree `1`
(matching `windingNumber (hedgehogMap 1) = 1`). -/
theorem integral_unitCube3_wzDensity_periodicHedgehog_one :
    ∫ y in (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1),
      wzDensity (periodicHedgehog 1) y = 1 ∧
    ∫ y in (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1),
      wzDensity (periodicHedgehog 1) y = windingNumber (hedgehogMap 1) := by
  rw [integral_unitCube3_wzDensity_periodicHedgehog 1, windingNumber_hedgehogMap 1]
  simp

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
