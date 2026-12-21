/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.TwoLoopRGForwardMap
import EverythingIsALie.Foundations.RGAndLikelihood.MeasurementUncertainty

/-!
# Exact Covariance `χ²`-Ellipsoid Scale-Window Projections for 2-Loop Floating-Threshold RG

Routes the 2-loop floating-threshold RG future scale-window extractor through the exact
covariance `χ² ≤ χ²_crit(dof, α)` ellipsoid `MeasurementUncertainty.chi2Ellipsoid`:

1. **Exact Linear-System Ellipsoid Projection & Sharpness (`chi2Ellipsoid_linear_coord_bounds`,
   `chi2Ellipsoid_linear_coord_sharp`, `chi2Ellipsoid_shifted_linear_bounds`,
   `chi2Ellipsoid_inv_mulVec_bounds`, `chi2Ellipsoid_rat_radius_le`):**
   Proves the exact Cauchy–Schwarz bound `|∑ i, c i * (y i - D.mean i)| ≤ τ * √(∑ i, (c i * σ_i)²)`
   on `chi2Ellipsoid D τ`, boundary sharpness (`chi2 D y = τ²` attainment whenever `c ≠ 0`),
   extension to enclosed 2-loop shift intervals `[δ_lo, δ_hi]`, and square-root-free rational
   certification.
2. **Dof-Aware `χ²` Thresholds (`α = 0.05`) & Falsification (`floating_chi2_future_window_sound`,
   `twoLoop_chi2_falsified_of_upper_lt_floor`, `twoLoop_chi2_disjoint_of_upper_lt_floor`):**
   Connects floating-threshold 2-loop RG maps (`testedParamsOn = 3`, `testedPredictionsOn = 0`,
   `futurePredictionsOn = 2`) to both 1D marginal (`Δχ² ≤ 3.84`) and 3D joint (`χ² ≤ 7.81`)
   `95% CL` ellipsoids on 3 measured gauge couplings, with `Set.Disjoint` falsification.
3. **Certified PDG 2024 Instantiations (`mssm_twoLoop_chi2_future_window`,
   `splitSusy_twoLoop_chi2_window_and_exclusion`):**
   Combines PDG 2024 inverse gauge couplings `(59.02 ± 0.017, 29.59 ± 0.014, 8.47 ± 0.043)` in
   quadrature with residual theory error `sigmaResidualTh` (omitted 2-loop top-Yukawa and 1-loop
   mass-splitting thresholds), certifying exact MSSM and Minimal Split-SUSY windows, tight-budget
   Split-SUSY `χ²`-ellipsoid falsification, and explicit physical non-vacuity witnesses.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters

/-! ### 1. Exact Linear-System Ellipsoid Projection & Sharpness -/

section EllipsoidProjection

variable {n : ℕ}

/-- **Exact Ellipsoid Projection Interval Theorem:** for any `D : Measurement n`, linear functional
`c : Fin n → ℝ`, and `y ∈ chi2Ellipsoid D τ` (`0 ≤ τ`),
`|∑ i, c i * (y i - D.mean i)| ≤ τ * √(∑ i, (c i * D.sigma i)²)`. -/
theorem chi2Ellipsoid_linear_coord_bounds (D : Measurement n) (c : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : Obs n} (hy : y ∈ chi2Ellipsoid D τ) :
    |∑ i : Fin n, c i * (y i - D.mean i)| ≤ τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2) := by
  have hrewrite : ∑ i : Fin n, c i * (y i - D.mean i) =
      ∑ i : Fin n, (c i * D.sigma i) * ((y i - D.mean i) / D.sigma i) :=
    Finset.sum_congr rfl fun i _ => by field_simp [(D.sigma_pos i).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => c i * D.sigma i) (fun i => (y i - D.mean i) / D.sigma i)
  rw [← hrewrite] at hcs
  have hSnn : 0 ≤ ∑ i : Fin n, (c i * D.sigma i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ i : Fin n, c i * (y i - D.mean i)) ^ 2 ≤
      (τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2)) ^ 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_left hy hSnn).trans_eq (by rw [mul_pow, Real.sq_sqrt hSnn, mul_comm]))
  nlinarith [sq_abs (∑ i : Fin n, c i * (y i - D.mean i)),
    abs_nonneg (∑ i : Fin n, c i * (y i - D.mean i)), mul_nonneg hτ (Real.sqrt_nonneg (∑ i : Fin n, (c i * D.sigma i) ^ 2))]

/-- **Sharpness / Boundary Attainment:** whenever `c ≠ 0`, both endpoints
`± τ * √(∑ i, (c i * D.sigma i)²)` of `chi2Ellipsoid_linear_coord_bounds` are attained on the
boundary `chi2 D y = τ²` of `chi2Ellipsoid D τ`. -/
theorem chi2Ellipsoid_linear_coord_sharp (D : Measurement n) (c : Fin n → ℝ)
    (hc : c ≠ 0) (τ : ℝ) :
    let R := τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2)
    (∃ y ∈ chi2Ellipsoid D τ, chi2 D y = τ ^ 2 ∧ ∑ i : Fin n, c i * (y i - D.mean i) = R) ∧
    (∃ y ∈ chi2Ellipsoid D τ, chi2 D y = τ ^ 2 ∧ ∑ i : Fin n, c i * (y i - D.mean i) = -R) := by
  set S : ℝ := ∑ i : Fin n, (c i * D.sigma i) ^ 2
  have hSpos : 0 < S := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := by by_contra hall; push Not at hall; exact hc (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero hi₀ (D.sigma_pos i₀).ne'))
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j * D.sigma j)) (Finset.mem_univ i₀))
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  have hsqrt_sq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hSpos.le
  let step : Fin n → ℝ := fun i => τ * (c i * D.sigma i ^ 2) / Real.sqrt S
  let yP : Obs n := fun i => D.mean i + step i
  let yM : Obs n := fun i => D.mean i - step i
  have hchi_step : ∑ i : Fin n, (step i / D.sigma i) ^ 2 = τ ^ 2 := by
    have hterm : ∀ i : Fin n, (step i / D.sigma i) ^ 2 = (τ ^ 2 / S) * (c i * D.sigma i) ^ 2 :=
      fun i => by dsimp only [step]; field_simp [(D.sigma_pos i).ne', hsqrt_pos.ne', hSpos.ne']; rw [hsqrt_sq]
    simp_rw [hterm, ← Finset.mul_sum]; change (τ ^ 2 / S) * S = τ ^ 2; field_simp [hSpos.ne']
  have hlin_step : ∑ i : Fin n, c i * step i = τ * Real.sqrt S := by
    have hterm : ∀ i : Fin n, c i * step i = (τ / Real.sqrt S) * (c i * D.sigma i) ^ 2 :=
      fun i => by dsimp only [step]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc (τ / Real.sqrt S) * S = (τ / Real.sqrt S) * (Real.sqrt S) ^ 2 := by rw [hsqrt_sq]
      _ = τ * Real.sqrt S := by field_simp [hsqrt_pos.ne']
  have hchiP : chi2 D yP = τ ^ 2 := by simpa [chi2, yP, add_sub_cancel_left] using hchi_step
  have hchiM : chi2 D yM = τ ^ 2 := by
    have heq : ∀ i : Fin n, ((yM i - D.mean i) / D.sigma i) ^ 2 = (step i / D.sigma i) ^ 2 :=
      fun i => by simp [yM, neg_div]
    simpa [chi2, heq] using hchi_step
  refine ⟨⟨yP, le_of_eq hchiP, hchiP, by simpa [yP, add_sub_cancel_left] using hlin_step⟩,
    ⟨yM, le_of_eq hchiM, hchiM, ?_⟩⟩
  have heq : ∑ i : Fin n, c i * (yM i - D.mean i) = -(∑ i : Fin n, c i * step i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [yM]
  rw [heq, hlin_step]

/-- Matrix coordinate corollary: for any `C : Matrix (Fin n) (Fin n) ℝ`, coordinate `k : Fin n`,
and `y ∈ chi2Ellipsoid D τ` (`0 ≤ τ`),
`|(C *ᵥ (y - D.mean)) k| ≤ τ * √(∑ i, (C k i * D.sigma i)²)`. -/
theorem chi2Ellipsoid_inv_mulVec_bounds (D : Measurement n) (C : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) {τ : ℝ} (hτ : 0 ≤ τ) {y : Obs n} (hy : y ∈ chi2Ellipsoid D τ) :
    |(C *ᵥ (y - D.mean)) k| ≤ τ * Real.sqrt (∑ i : Fin n, (C k i * D.sigma i) ^ 2) := by
  simpa [Matrix.mulVec, dotProduct] using chi2Ellipsoid_linear_coord_bounds D (fun i => C k i) hτ hy

/-- **Shifted Ellipsoid Projection Theorem (center + radius form):** if `y ∈ chi2Ellipsoid D τ`
(`0 ≤ τ`) and `∀ i, |δ i - δ_mid i| ≤ δ_rad i`, then `∑ i, c i * (y i - δ i)` lies within
`± (∑ i, |c i| * δ_rad i + τ * √(∑ i, (c i * D.sigma i)²))` of `∑ i, c i * (D.mean i - δ_mid i)`. -/
theorem chi2Ellipsoid_shifted_linear_bounds_of_abs (D : Measurement n) (c : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {y δ δ_mid δ_rad : Fin n → ℝ}
    (hy : y ∈ chi2Ellipsoid D τ) (hδ : ∀ i, |δ i - δ_mid i| ≤ δ_rad i) :
    let mid := ∑ i : Fin n, c i * (D.mean i - δ_mid i)
    let rad := ∑ i : Fin n, |c i| * δ_rad i + τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2)
    mid - rad ≤ ∑ i : Fin n, c i * (y i - δ i) ∧ ∑ i : Fin n, c i * (y i - δ i) ≤ mid + rad := by
  have h1 := chi2Ellipsoid_linear_coord_bounds D c hτ hy
  have h2 : |∑ i : Fin n, c i * (δ i - δ_mid i)| ≤ ∑ i : Fin n, |c i| * δ_rad i :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simp_rw [abs_mul]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)
  have hdecomp : ∑ i : Fin n, c i * (y i - δ i) - ∑ i : Fin n, c i * (D.mean i - δ_mid i) =
      (∑ i : Fin n, c i * (y i - D.mean i)) - (∑ i : Fin n, c i * (δ i - δ_mid i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have habs := abs_le.mp (show |∑ i : Fin n, c i * (y i - δ i) - ∑ i : Fin n, c i * (D.mean i - δ_mid i)| ≤
      ∑ i : Fin n, |c i| * δ_rad i + τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2) by
    rw [hdecomp]; exact (abs_sub _ _).trans (by linarith))
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- **Shifted Ellipsoid Projection Theorem (interval-enclosure form):** for any enclosed shift
interval `∀ i, δ_lo i ≤ δ i ∧ δ i ≤ δ_hi i`, letting `δ_mid i := (δ_lo i + δ_hi i) / 2` and
`δ_rad i := (δ_hi i - δ_lo i) / 2`, every `y ∈ chi2Ellipsoid D τ` (`0 ≤ τ`) satisfies the exact
projected interval bounds on `∑ i, c i * (y i - δ i)`. -/
theorem chi2Ellipsoid_shifted_linear_bounds (D : Measurement n) (c : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {y δ δ_lo δ_hi : Fin n → ℝ}
    (hy : y ∈ chi2Ellipsoid D τ) (hδ : ∀ i, δ_lo i ≤ δ i ∧ δ i ≤ δ_hi i) :
    let δ_mid : Fin n → ℝ := fun i => (δ_lo i + δ_hi i) / 2
    let δ_rad : Fin n → ℝ := fun i => (δ_hi i - δ_lo i) / 2
    let mid := ∑ i : Fin n, c i * (D.mean i - δ_mid i)
    let rad := ∑ i : Fin n, |c i| * δ_rad i + τ * Real.sqrt (∑ i : Fin n, (c i * D.sigma i) ^ 2)
    mid - rad ≤ ∑ i : Fin n, c i * (y i - δ i) ∧ ∑ i : Fin n, c i * (y i - δ i) ≤ mid + rad :=
  chi2Ellipsoid_shifted_linear_bounds_of_abs D c hτ hy fun i =>
    abs_le.mpr ⟨by linarith [(hδ i).1], by linarith [(hδ i).2]⟩

/-- **Square-Root-Free Rational Certification Lemma:** if `0 ≤ τSq`, `0 ≤ R_rat`, and
`τSq * ∑ i, (c i)² * (D.sigma i² + sigmaTh i²) ≤ R_rat²` in `ℚ`, then on
`D_tot := D.toMeasurement.withTheoryError sigmaTh` we have
`√τSq * √(∑ i, (c i * D_tot.sigma i)²) ≤ R_rat`. -/
theorem chi2Ellipsoid_rat_radius_le (D : RatMeasurement n) (sigmaTh : Fin n → ℚ)
    (hth : ∀ i, 0 ≤ sigmaTh i) (c : Fin n → ℚ) {τSq R_rat : ℚ}
    (hτSq : 0 ≤ τSq) (hR : 0 ≤ R_rat)
    (hcert : τSq * (∑ i : Fin n, (c i) ^ 2 * ((D.sigma i) ^ 2 + (sigmaTh i) ^ 2)) ≤ R_rat ^ 2) :
    let D_tot := D.toMeasurement.withTheoryError (fun i => (sigmaTh i : ℝ)) (fun i => by exact_mod_cast hth i)
    Real.sqrt (τSq : ℝ) * Real.sqrt (∑ i : Fin n, ((c i : ℝ) * D_tot.sigma i) ^ 2) ≤ (R_rat : ℝ) := by
  intro D_tot
  set Sq : ℚ := ∑ i : Fin n, (c i) ^ 2 * ((D.sigma i) ^ 2 + (sigmaTh i) ^ 2)
  have hsum : ∑ i : Fin n, ((c i : ℝ) * D_tot.sigma i) ^ 2 = (Sq : ℝ) := by
    dsimp only [Sq]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Measurement.sigma_withTheoryError_sq]; rfl
  rw [hsum]
  have hτR : (0 : ℝ) ≤ (τSq : ℝ) := by exact_mod_cast hτSq
  have hRR : (0 : ℝ) ≤ (R_rat : ℝ) := by exact_mod_cast hR
  have hSq_nn : (0 : ℚ) ≤ Sq :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSnn : (0 : ℝ) ≤ (Sq : ℝ) := by exact_mod_cast hSq_nn
  have hcertR : (τSq : ℝ) * (Sq : ℝ) ≤ (R_rat : ℝ) ^ 2 := by exact_mod_cast hcert
  have hsq : (Real.sqrt (τSq : ℝ) * Real.sqrt (Sq : ℝ)) ^ 2 ≤ (R_rat : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hτR, Real.sq_sqrt hSnn]; exact hcertR
  nlinarith [mul_nonneg (Real.sqrt_nonneg (τSq : ℝ)) (Real.sqrt_nonneg (Sq : ℝ))]

end EllipsoidProjection

/-! ### 2. Dof-Aware `χ²` Thresholds (`α = 0.05`), Window Extractor & Falsification -/

/-- Pre-registered `α = 0.05` (`95% CL`) critical `χ²` thresholds:
`dof = 1` (1D marginal scale interval, `Δχ² ≤ 3.84`) and `dof = 3` (joint 3D coupling ellipsoid,
`χ² ≤ 7.81`). -/
def chi2Crit1_95 : ℚ := 384 / 100
def chi2Crit3_95 : ℚ := 781 / 100
def tripleToFin3 (v : ℚ × ℚ × ℚ) : Fin 3 → ℚ := ![v.1, v.2.1, v.2.2]
noncomputable def ratMeasWithTheoryErr (D : RatMeasurement 3) (sigmaTh : ℚ × ℚ × ℚ)
    (hth : ∀ i, 0 ≤ tripleToFin3 sigmaTh i) : Measurement 3 :=
  D.toMeasurement.withTheoryError (fun i => (tripleToFin3 sigmaTh i : ℝ)) (fun i => by exact_mod_cast hth i)
def chi2LinVar (D : RatMeasurement 3) (sigmaTh c : ℚ × ℚ × ℚ) : ℚ :=
  ∑ i : Fin 3, (tripleToFin3 c i) ^ 2 * ((D.sigma i) ^ 2 + (tripleToFin3 sigmaTh i) ^ 2)
def chi2LinMid (D : RatMeasurement 3) (delta2 c : ℚ × ℚ × ℚ) : ℚ :=
  c.1 * (D.mean 0 - delta2.1) + c.2.1 * (D.mean 1 - delta2.2.1) + c.2.2 * (D.mean 2 - delta2.2.2)
def chi2LinErr2 (err2 c : ℚ × ℚ × ℚ) : ℚ :=
  |c.1| * err2.1 + |c.2.1| * err2.2.1 + |c.2.2| * err2.2.2

/-- Certified rational `χ²`-ellipsoid future scale window `(tS_lo, tS_hi, tG_lo, tG_hi)` given
rational upper-bound radii `rS, rG` certifying `τSq * chi2LinVar ... ≤ r²`. -/
def floatingChi2FutureWindow (bSM bUV : ℚ × ℚ × ℚ) (D : RatMeasurement 3)
    (delta2 err2 : ℚ × ℚ × ℚ) (rS rG tFloor tP : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let cS := floatingTSCoeffs bSM bUV; let cG := floatingTGCoeffs bSM bUV
  let sMid := chi2LinMid D delta2 cS; let sRad := chi2LinErr2 err2 cS + rS
  let gMid := chi2LinMid D delta2 cG; let gRad := chi2LinErr2 err2 cG + rG
  let tG_lo_raw := gMid - gRad; let tG_hi := gMid + gRad
  let tS_lo := qMax tFloor (sMid - sRad); let tS_hi := qMin tG_hi (sMid + sRad)
  (tS_lo, tS_hi, qMax tP (qMax tS_lo tG_lo_raw), tG_hi)

/-- Consistency predicate for a floating-threshold 2-loop point `(aG, tG, tS)` with shift `δ`
against the exact covariance `χ²` ellipsoid `chi2Ellipsoid D_tot (√τSq)`. -/
def FitsFloatingTwoLoopChi2 (bSM bUV : ℚ × ℚ × ℚ) (D : RatMeasurement 3)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    (τSq tFloor tP : ℚ) (aG tG tS : ℝ) (δ : Fin 3 → ℝ) : Prop :=
  (tFloor : ℝ) ≤ tS ∧ tS ≤ tG ∧ (tP : ℝ) ≤ tG ∧
  |δ 0 - (delta2.1 : ℝ)| ≤ (err2.1 : ℝ) ∧ |δ 1 - (delta2.2.1 : ℝ)| ≤ (err2.2.1 : ℝ) ∧
  |δ 2 - (delta2.2.2 : ℝ)| ≤ (err2.2.2 : ℝ) ∧
  ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS + δ 0,
    aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS + δ 1,
    aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS + δ 2] ∈
    chi2Ellipsoid (ratMeasWithTheoryErr D sigmaResidualTh hth) (Real.sqrt (τSq : ℝ))

private lemma cramer_identities_chi2 {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (aG tG tS : ℝ) :
    let y : Fin 3 → ℝ :=
      ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS,
        aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS,
        aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS]
    (∑ i : Fin 3, (tripleToFin3 (floatingTGCoeffs bSM bUV) i : ℝ) * y i) = tG ∧
      (∑ i : Fin 3, (tripleToFin3 (floatingTSCoeffs bSM bUV) i : ℝ) * y i) = tS := by
  have hdetR : (floatingThresholdDet bSM bUV : ℝ) ≠ 0 := by exact_mod_cast hdet
  simp only [Fin.sum_univ_three, tripleToFin3, floatingTGCoeffs, floatingTSCoeffs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast
  have hd : (floatingThresholdDet bSM bUV : ℝ) =
      ((bUV.2.1 : ℝ) - (bUV.1 : ℝ)) * (((bSM.2.2 : ℝ) - (bUV.2.2 : ℝ)) - ((bSM.1 : ℝ) - (bUV.1 : ℝ))) -
      ((bUV.2.2 : ℝ) - (bUV.1 : ℝ)) * (((bSM.2.1 : ℝ) - (bUV.2.1 : ℝ)) - ((bSM.1 : ℝ) - (bUV.1 : ℝ))) := by
    unfold floatingThresholdDet; push_cast; ring
  exact ⟨by field_simp [hdetR]; rw [hd]; ring, by field_simp [hdetR]; rw [hd]; ring⟩

private lemma qMax_cast (a b : ℚ) : ((qMax a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold qMax; split_ifs with h
  · exact (max_eq_right (by exact_mod_cast h)).symm
  · exact (max_eq_left (by exact_mod_cast (le_of_not_ge h))).symm
private lemma qMin_cast (a b : ℚ) : ((qMin a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold qMin; split_ifs with h
  · exact (min_eq_left (by exact_mod_cast h)).symm
  · exact (min_eq_right (by exact_mod_cast (le_of_not_ge h))).symm

/-- **Soundness of Covariance `χ²`-Ellipsoid Future Scale-Window Extraction:**
Whenever `floatingThresholdDet bSM bUV ≠ 0` and `(rS, rG)` certify the Cauchy–Schwarz projection
radii at pre-registered `τSq ≥ 0`, EVERY `(aG, tG, tS, δ)` satisfying `FitsFloatingTwoLoopChi2`
lies inside `[tS_lo, tS_hi] × [tG_lo, tG_hi]`. -/
theorem floating_chi2_future_window_sound {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (D : RatMeasurement 3)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    {τSq rS rG : ℚ} (hτSq : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hcertS : τSq * chi2LinVar D sigmaResidualTh (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hcertG : τSq * chi2LinVar D sigmaResidualTh (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (tFloor tP : ℚ) {aG tG tS : ℝ} {δ : Fin 3 → ℝ}
    (hfit : FitsFloatingTwoLoopChi2 bSM bUV D delta2 err2 sigmaResidualTh hth τSq tFloor tP aG tG tS δ) :
    let w := floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP
    (w.1 : ℝ) ≤ tS ∧ tS ≤ (w.2.1 : ℝ) ∧ (w.2.2.1 : ℝ) ≤ tG ∧ tG ≤ (w.2.2.2 : ℝ) := by
  rcases hfit with ⟨htF, htSG, htP, he0, he1, he2, hy⟩
  set yFull : Fin 3 → ℝ :=
    ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS + δ 0,
      aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS + δ 1,
      aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS + δ 2]
  have hδ : ∀ i : Fin 3, |δ i - (tripleToFin3 delta2 i : ℝ)| ≤ (tripleToFin3 err2 i : ℝ) := by
    intro i; fin_cases i <;> simpa [tripleToFin3] using ‹_›
  have hsub : ∀ i : Fin 3, yFull i - δ i =
      (![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS,
         aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS,
         aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [yFull]
  have hcoord : ∀ (c : ℚ × ℚ × ℚ) (r : ℚ), 0 ≤ r → τSq * chi2LinVar D sigmaResidualTh c ≤ r ^ 2 →
      ((chi2LinMid D delta2 c - (chi2LinErr2 err2 c + r) : ℚ) : ℝ) ≤
          ∑ i : Fin 3, (tripleToFin3 c i : ℝ) * (yFull i - δ i) ∧
        ∑ i : Fin 3, (tripleToFin3 c i : ℝ) * (yFull i - δ i) ≤
          ((chi2LinMid D delta2 c + (chi2LinErr2 err2 c + r) : ℚ) : ℝ) := by
    intro c r hr hcert
    have hproj := chi2Ellipsoid_shifted_linear_bounds_of_abs
      (ratMeasWithTheoryErr D sigmaResidualTh hth) (fun i => (tripleToFin3 c i : ℝ))
      (Real.sqrt_nonneg _) hy hδ
    have hrad : Real.sqrt (τSq : ℝ) * Real.sqrt (∑ i : Fin 3, ((tripleToFin3 c i : ℝ) *
          (ratMeasWithTheoryErr D sigmaResidualTh hth).sigma i) ^ 2) ≤ (r : ℝ) :=
      chi2Ellipsoid_rat_radius_le D (tripleToFin3 sigmaResidualTh) hth (tripleToFin3 c) hτSq hr hcert
    have hmid : ∑ i : Fin 3, (tripleToFin3 c i : ℝ) *
          ((ratMeasWithTheoryErr D sigmaResidualTh hth).mean i - (tripleToFin3 delta2 i : ℝ)) =
        (chi2LinMid D delta2 c : ℝ) := by
      simp [Fin.sum_univ_three, chi2LinMid, tripleToFin3, ratMeasWithTheoryErr,
        Measurement.withTheoryError, RatMeasurement.toMeasurement]
    have herr : ∑ i : Fin 3, |(tripleToFin3 c i : ℝ)| * (tripleToFin3 err2 i : ℝ) =
        (chi2LinErr2 err2 c : ℝ) := by simp [Fin.sum_univ_three, chi2LinErr2, tripleToFin3]
    dsimp only at hproj; rw [hmid, herr] at hproj; push_cast
    exact ⟨by linarith [hproj.1, hrad], by linarith [hproj.2, hrad]⟩
  have ⟨htG_eq, htS_eq⟩ := cramer_identities_chi2 hdet aG tG tS
  have hS := hcoord (floatingTSCoeffs bSM bUV) rS hrS hcertS
  have hG := hcoord (floatingTGCoeffs bSM bUV) rG hrG hcertG
  simp_rw [hsub] at hS hG; rw [htS_eq] at hS; rw [htG_eq] at hG
  dsimp only [floatingChi2FutureWindow]; simp only [qMax_cast, qMin_cast]
  have htS_lo : max (tFloor : ℝ) ((chi2LinMid D delta2 (floatingTSCoeffs bSM bUV) -
      (chi2LinErr2 err2 (floatingTSCoeffs bSM bUV) + rS) : ℚ) : ℝ) ≤ tS := max_le htF hS.1
  exact ⟨htS_lo, le_min (htSG.trans hG.2) hS.2, max_le htP (max_le (htS_lo.trans htSG) hG.1), hG.2⟩

/-- **Rigorous `χ²`-Ellipsoid Falsification Theorem:** if `tS_hi < tS_lo` (e.g. `tS_hi < tFloor`)
or `tG_hi < tG_lo` (e.g. `tG_hi < tP`), NO physical `(aG, tG, tS)` with shift in `delta2 ± err2`
can achieve `chi2 D_tot y ≤ τSq`. -/
theorem twoLoop_chi2_falsified_of_upper_lt_floor {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (D : RatMeasurement 3)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    {τSq rS rG : ℚ} (hτSq : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hcertS : τSq * chi2LinVar D sigmaResidualTh (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hcertG : τSq * chi2LinVar D sigmaResidualTh (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (tFloor tP : ℚ)
    (hempty : let w := floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP
      w.2.1 < w.1 ∨ w.2.2.2 < w.2.2.1) :
    ∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      ¬ FitsFloatingTwoLoopChi2 bSM bUV D delta2 err2 sigmaResidualTh hth τSq tFloor tP aG tG tS δ := by
  intro aG tG tS δ hfit
  have h := floating_chi2_future_window_sound hdet D delta2 err2 sigmaResidualTh hth
    hτSq hrS hrG hcertS hcertG tFloor tP hfit
  rcases hempty with hS | hG
  · have hSR : ((floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP).2.1 : ℝ) <
        ((floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP).1 : ℝ) := by exact_mod_cast hS
    linarith [h.1, h.2.1]
  · have hGR : ((floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP).2.2.2 : ℝ) <
        ((floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP).2.2.1 : ℝ) := by exact_mod_cast hG
    linarith [h.2.2.1, h.2.2.2]

theorem gutTwoLoopTested_apply (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (a : Fin 3) :
    gutTwoLoopTested bSM bUV BSM BUV x a =
      x 0 + bUV a * (x 1 - x 2) + bSM a * x 2 + totalTwoLoopShift bSM bUV BSM BUV (x 0) (x 1) (x 2) a := by
  simp [gutTwoLoopTested, totalTwoLoopShift, add_assoc]

/-- **`Set.Disjoint` Falsification Corollary on `gutTwoLoopTested`:** under the hypotheses of
`twoLoop_chi2_falsified_of_upper_lt_floor`, the image of any physical subset `S` whose 2-loop
shift lies in `delta2 ± err2` is strictly disjoint from `chi2Ellipsoid D_tot (√τSq)`. -/
theorem twoLoop_chi2_disjoint_of_upper_lt_floor {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (D : RatMeasurement 3) (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ)
    (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    {τSq rS rG : ℚ} (hτSq : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hcertS : τSq * chi2LinVar D sigmaResidualTh (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hcertG : τSq * chi2LinVar D sigmaResidualTh (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (tFloor tP : ℚ)
    (hempty : let w := floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP
      w.2.1 < w.1 ∨ w.2.2.2 < w.2.2.1)
    {S : Set (Fin 3 → ℝ)}
    (hS : ∀ x ∈ S, (tFloor : ℝ) ≤ x 2 ∧ x 2 ≤ x 1 ∧ (tP : ℝ) ≤ x 1 ∧
      let δ := totalTwoLoopShift (fun i => (tripleToFin3 bSM i : ℝ))
        (fun i => (tripleToFin3 bUV i : ℝ)) BSM BUV (x 0) (x 1) (x 2)
      |δ 0 - (delta2.1 : ℝ)| ≤ (err2.1 : ℝ) ∧ |δ 1 - (delta2.2.1 : ℝ)| ≤ (err2.2.1 : ℝ) ∧
      |δ 2 - (delta2.2.2 : ℝ)| ≤ (err2.2.2 : ℝ)) :
    Disjoint (gutTwoLoopTested (fun i => (tripleToFin3 bSM i : ℝ))
        (fun i => (tripleToFin3 bUV i : ℝ)) BSM BUV '' S)
      (chi2Ellipsoid (ratMeasWithTheoryErr D sigmaResidualTh hth) (Real.sqrt (τSq : ℝ))) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨_, ⟨x, hx, rfl⟩, hchi⟩
  have ⟨htF, htSG, htP, h0, h1, h2⟩ := hS x hx
  have hvec : gutTwoLoopTested (fun i => (tripleToFin3 bSM i : ℝ))
        (fun i => (tripleToFin3 bUV i : ℝ)) BSM BUV x =
      let δ := totalTwoLoopShift (fun i => (tripleToFin3 bSM i : ℝ))
        (fun i => (tripleToFin3 bUV i : ℝ)) BSM BUV (x 0) (x 1) (x 2)
      ![x 0 + (bUV.1 : ℝ) * (x 1 - x 2) + (bSM.1 : ℝ) * x 2 + δ 0,
        x 0 + (bUV.2.1 : ℝ) * (x 1 - x 2) + (bSM.2.1 : ℝ) * x 2 + δ 1,
        x 0 + (bUV.2.2 : ℝ) * (x 1 - x 2) + (bSM.2.2 : ℝ) * x 2 + δ 2] := by
    funext i; fin_cases i <;> simp [gutTwoLoopTested_apply, tripleToFin3]
  rw [hvec] at hchi
  exact twoLoop_chi2_falsified_of_upper_lt_floor hdet D delta2 err2 sigmaResidualTh hth
    hτSq hrS hrG hcertS hcertG tFloor tP hempty (x 0) (x 1) (x 2) _ ⟨htF, htSG, htP, h0, h1, h2, hchi⟩

/-! ### 3. Concrete Certified PDG 2024 `χ²`-Ellipsoid Instantiations (`α = 0.05`) -/

/-- PDG 2024 inverse gauge-coupling dataset `(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` at `M_Z`:
`(59.02 ± 0.017, 29.59 ± 0.014, 8.47 ± 0.043)` (PDG 2024, Navas et al.). -/
def pdg2024GaugeTwoLoopRatMeas : RatMeasurement 3 where
  mean := ![5902 / 100, 2959 / 100, 847 / 100]
  sigma := ![17 / 1000, 14 / 1000, 43 / 1000]
  sigma_pos := by intro i; fin_cases i <;> decide +kernel

/-- Tight (`0.1`) and broad (`0.5`) residual theory errors (omitted 2-loop `y_t` + 1-loop splittings). -/
def tightResidualTh : ℚ × ℚ × ℚ := (1 / 10, 1 / 10, 1 / 10)
def broadResidualTh : ℚ × ℚ × ℚ := (1 / 2, 1 / 2, 1 / 2)
lemma tightResidualTh_nonneg : ∀ i, 0 ≤ tripleToFin3 tightResidualTh i := by intro i; fin_cases i <;> decide +kernel
lemma broadResidualTh_nonneg : ∀ i, 0 ≤ tripleToFin3 broadResidualTh i := by intro i; fin_cases i <;> decide +kernel
noncomputable def pdg2024GaugeTightThMeas : Measurement 3 :=
  ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas tightResidualTh tightResidualTh_nonneg
noncomputable def pdg2024GaugeBroadThMeas : Measurement 3 :=
  ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas broadResidualTh broadResidualTh_nonneg

private lemma floating_chi2_window_of_eq {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (D : RatMeasurement 3)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    {τSq rS rG tFloor tP sLo sHi gLo gHi : ℚ} (hτSq : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hcertS : τSq * chi2LinVar D sigmaResidualTh (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hcertG : τSq * chi2LinVar D sigmaResidualTh (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (hw : floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP = (sLo, sHi, gLo, gHi))
    {aG tG tS : ℝ} {δ : Fin 3 → ℝ}
    (hfit : FitsFloatingTwoLoopChi2 bSM bUV D delta2 err2 sigmaResidualTh hth τSq tFloor tP aG tG tS δ) :
    (sLo : ℝ) ≤ tS ∧ tS ≤ (sHi : ℝ) ∧ (gLo : ℝ) ≤ tG ∧ tG ≤ (gHi : ℝ) := by
  have hs := floating_chi2_future_window_sound hdet D delta2 err2 sigmaResidualTh hth
    hτSq hrS hrG hcertS hcertG tFloor tP hfit
  dsimp only at hs; rw [hw] at hs; exact hs

private lemma twoLoop_witness_fits_chi2 {bSM bUV : Fin 3 → ℚ} {BSM BUV : Fin 3 → Fin 3 → ℝ}
    {sigmaTh : ℚ × ℚ × ℚ} (hth : ∀ i, 0 ≤ tripleToFin3 sigmaTh i)
    {aG tG tS ub : ℚ} {d e b : Fin 3 → ℚ}
    (h0 : 0 < aG) (haG : 1 ≤ aG) (htF : lhc2TeVFloor ≤ tS) (htSG : tS ≤ tG) (htP : 5 ≤ tG)
    (haS : ∀ j, 0 < aG + bUV j * (tG - tS)) (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hd : ∀ i, |totalTwoLoopShift (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) BSM BUV (aG : ℝ) (tG : ℝ) (tS : ℝ) i - (d i : ℝ)| ≤ (e i : ℝ))
    (hgap : ∀ i, |aG + bUV i * (tG - tS) + bSM i * tS + d i - pdg2024GaugeTwoLoopRatMeas.mean i| + e i ≤ b i)
    (hub : ∑ i : Fin 3, (b i) ^ 2 / (pdg2024GaugeTwoLoopRatMeas.sigma i ^ 2 + tripleToFin3 sigmaTh i ^ 2) ≤ ub)
    (hub1 : ub ≤ chi2Crit1_95) (hub3 : ub ≤ chi2Crit3_95) :
    ∃ x ∈ FloatingTwoLoopDomain (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (gutTwoLoopFloatingMap (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) BSM BUV x)
      let M := ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas sigmaTh hth
      chi2 M y ≤ (ub : ℝ) ∧ y ∈ chi2Ellipsoid M (Real.sqrt (chi2Crit1_95 : ℝ)) ∧
      y ∈ chi2Ellipsoid M (Real.sqrt (chi2Crit3_95 : ℝ)) := by
  let x₀ : Fin 3 → ℝ := ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]
  have hxDom : x₀ ∈ FloatingTwoLoopDomain (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (lhc2TeVFloor : ℝ) 5 1 := by
    simp only [FloatingTwoLoopDomain, Set.mem_ofPred_eq, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast haG, by exact_mod_cast htF, by exact_mod_cast htSG,
      by exact_mod_cast htP, fun j => by exact_mod_cast haS j, fun j => by exact_mod_cast haMZ j⟩
  set y := testedProj 3 2 (gutTwoLoopFloatingMap (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) BSM BUV x₀)
  have hproj : y = gutTwoLoopTested (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) BSM BUV x₀ :=
    congrFun (gutTwoLoopFloatingMap_testedProj _ _ _ _) x₀
  have hchi : chi2 (ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas sigmaTh hth) y ≤ (ub : ℝ) := by
    rw [ratMeasWithTheoryErr, chi2_withTheoryError]
    have hubR : ∑ i : Fin 3, ((b i : ℝ) ^ 2 / ((pdg2024GaugeTwoLoopRatMeas.sigma i : ℝ) ^ 2 +
        (tripleToFin3 sigmaTh i : ℝ) ^ 2)) ≤ (ub : ℝ) := by exact_mod_cast hub
    refine (Finset.sum_le_sum fun i _ => ?_).trans hubR
    have hgiR : |(aG : ℝ) + (bUV i : ℝ) * ((tG : ℝ) - (tS : ℝ)) + (bSM i : ℝ) * (tS : ℝ) + (d i : ℝ) -
        (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)| + (e i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hgap i
    have hyt : y i - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ) =
        ((aG : ℝ) + (bUV i : ℝ) * ((tG : ℝ) - (tS : ℝ)) + (bSM i : ℝ) * (tS : ℝ) + (d i : ℝ) -
          (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)) +
        (totalTwoLoopShift (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) BSM BUV (aG : ℝ) (tG : ℝ) (tS : ℝ) i - (d i : ℝ)) := by
      rw [hproj, gutTwoLoopTested_apply]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have habs : |y i - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)| ≤ (b i : ℝ) := by
      rw [hyt]; exact (abs_add_le _ _).trans (by linarith [hd i])
    have hsq : (y i - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)) ^ 2 ≤ (b i : ℝ) ^ 2 := by
      rw [← sq_abs (y i - _)]; exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _)]; exact habs.trans (le_abs_self _))
    exact div_le_div_of_nonneg_right hsq (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨x₀, hxDom, hchi, ?_, ?_⟩
  · show chi2 _ y ≤ (Real.sqrt (chi2Crit1_95 : ℝ)) ^ 2
    rw [Real.sq_sqrt (by norm_num [chi2Crit1_95])]; exact hchi.trans (by exact_mod_cast hub1)
  · show chi2 _ y ≤ (Real.sqrt (chi2Crit3_95 : ℝ)) ^ 2
    rw [Real.sq_sqrt (by norm_num [chi2Crit3_95])]; exact hchi.trans (by exact_mod_cast hub3)

/-- **Certified PDG 2024 2-Loop MSSM Covariance `χ²`-Ellipsoid Future Windows & Physical Witness:**
With `sigmaResidualTh = (1/10, 1/10, 1/10)`, `lhc2TeVFloor = 49/100`, `tP = 5`, and `α = 0.05`:
1. **1D marginal (`χ² ≤ 3.84`):** `t_S ∈ [49/100, 327/380]` (`[0.490, 0.861]`, `M_BSM ∈ [~2, ~20] TeV`)
   and `t_G ∈ [96787/19000, 297679/57000]` (`[5.094, 5.222]`).
2. **3D joint (`χ² ≤ 7.81`):** `t_S ∈ [49/100, 18877/19000]` (`[0.490, 0.994]`, `M_BSM ∈ [~2, ~47] TeV`)
   and `t_G ∈ [96293/19000, 299161/57000]` (`[5.068, 5.248]`).
3. **Physical witness:** `x₀ = (25.8, 5.16, 0.54) ∈ FloatingTwoLoopDomain` satisfies `χ² ≤ 1/4`
   on `gutTwoLoopFloatingMap`. -/
theorem mssm_twoLoop_chi2_future_window :
    let delta2 : ℚ × ℚ × ℚ := (55 / 100, 896 / 1000, 32 / 100)
    let err2 : ℚ × ℚ × ℚ := (1 / 200, 1 / 200, 1 / 200)
    let bSM := fun j => ((![41 / 10, -(19 / 6), -7] : Fin 3 → ℚ) j : ℝ)
    let bMSSM := fun j => ((![33 / 5, 1, -3] : Fin 3 → ℚ) j : ℝ)
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 mssmTheory)
        pdg2024GaugeTwoLoopRatMeas delta2 err2 tightResidualTh tightResidualTh_nonneg
        chi2Crit1_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((327 / 380 : ℚ) : ℝ) ∧
      ((96787 / 19000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((297679 / 57000 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 mssmTheory)
        pdg2024GaugeTwoLoopRatMeas delta2 err2 tightResidualTh tightResidualTh_nonneg
        chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((18877 / 19000 : ℚ) : ℝ) ∧
      ((96293 / 19000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((299161 / 57000 : ℚ) : ℝ)) ∧
    (∃ x ∈ FloatingTwoLoopDomain bSM bMSSM (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (gutTwoLoopFloatingMap bSM bMSSM
        (matToReal smBeta2Matrix) (matToReal mssmSusyBeta2Matrix) x)
      chi2 pdg2024GaugeTightThMeas y ≤ ((1 / 4 : ℚ) : ℝ) ∧
      y ∈ chi2Ellipsoid pdg2024GaugeTightThMeas (Real.sqrt (chi2Crit1_95 : ℝ)) ∧
      y ∈ chi2Ellipsoid pdg2024GaugeTightThMeas (Real.sqrt (chi2Crit3_95 : ℝ))) := by
  dsimp only; have ⟨hd0, hd1, hd2⟩ := mssm_twoLoop_pdg2024_future_window.1
  refine ⟨
    fun _ _ _ _ hf => floating_chi2_window_of_eq (by decide +kernel) _ _ _ _ _ (rS := 157 / 500) (rG := 31 / 500)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    fun _ _ _ _ hf => floating_chi2_window_of_eq (by decide +kernel) _ _ _ _ _ (rS := 447 / 1000) (rG := 11 / 125)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoLoop_witness_fits_chi2 (bSM := ![41 / 10, -(19 / 6), -7]) (bUV := ![33 / 5, 1, -3])
      (BSM := matToReal smBeta2Matrix) (BUV := matToReal mssmSusyBeta2Matrix) tightResidualTh_nonneg
      (aG := 258 / 10) (tG := 516 / 100) (tS := 54 / 100) (ub := 1 / 4)
      (d := ![55 / 100, 896 / 1000, 32 / 100]) (e := ![1 / 200, 1 / 200, 1 / 200]) (b := ![41 / 1000, 21 / 1000, 15 / 1000])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
      (fun i => by fin_cases i; exacts [hd0, hd1, hd2]) (fun i => by fin_cases i <;> decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Certified PDG 2024 2-Loop Minimal Split-SUSY `χ²`-Ellipsoid Exclusion & Broad-Threshold
Windows (`α = 0.05`):**
1. **Tight-budget falsification (`σ_th = 0.1`):** degenerate Minimal Split-SUSY is **falsified**
   above `lhc2TeVFloor = 49/100` under BOTH 1D (`χ² ≤ 3.84`, `tS_hi = -327/2300 < 49/100`) AND
   3D (`χ² ≤ 7.81`, `tS_hi = 21/920 < 49/100`) `95% CL` ellipsoids, with `Set.Disjoint` exclusion.
2. **Broad-threshold windows (`σ_th = 0.5`):**
   - **1D (`χ² ≤ 3.84`):** `t_S ∈ [49/100, 15477/11500]`, `t_G ∈ [116271/23000, 133209/23000]`.
   - **3D (`χ² ≤ 7.81`):** `t_S ∈ [49/100, 12327/5750]`, `t_G ∈ [5, 136751/23000]`.
3. **Physical witness (`σ_th = 0.5`):** `x₀ = (35.5, 5.20, 0.49) ∈ FloatingTwoLoopDomain` satisfies
   `χ² ≤ 2 < 3.84 < 7.81` on `gutTwoLoopFloatingMap`. -/
theorem splitSusy_twoLoop_chi2_window_and_exclusion :
    let delta2 : ℚ × ℚ × ℚ := (268 / 1000, 678 / 1000, 348 / 1000)
    let err2 : ℚ × ℚ × ℚ := (1 / 100, 1 / 100, 1 / 100)
    let bSM := fun j => ((![41 / 10, -(19 / 6), -7] : Fin 3 → ℚ) j : ℝ)
    let bSplit := fun j => ((![9 / 2, -(7 / 6), -5] : Fin 3 → ℚ) j : ℝ)
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
          pdg2024GaugeTwoLoopRatMeas delta2 err2 tightResidualTh tightResidualTh_nonneg
          chi2Crit1_95 lhc2TeVFloor 5 aG tG tS δ) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
          pdg2024GaugeTwoLoopRatMeas delta2 err2 tightResidualTh tightResidualTh_nonneg
          chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ) ∧
    (∀ S : Set (Fin 3 → ℝ),
      (∀ x ∈ S, (lhc2TeVFloor : ℝ) ≤ x 2 ∧ x 2 ≤ x 1 ∧ (5 : ℝ) ≤ x 1 ∧
        let δ := totalTwoLoopShift bSM bSplit (matToReal smBeta2Matrix)
          (matToReal splitSusyBeta2Matrix) (x 0) (x 1) (x 2)
        |δ 0 - (delta2.1 : ℝ)| ≤ (err2.1 : ℝ) ∧ |δ 1 - (delta2.2.1 : ℝ)| ≤ (err2.2.1 : ℝ) ∧
        |δ 2 - (delta2.2.2 : ℝ)| ≤ (err2.2.2 : ℝ)) →
      Disjoint (gutTwoLoopTested bSM bSplit (matToReal smBeta2Matrix)
          (matToReal splitSusyBeta2Matrix) '' S)
        (chi2Ellipsoid pdg2024GaugeTightThMeas (Real.sqrt (chi2Crit3_95 : ℝ)))) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas delta2 err2 broadResidualTh broadResidualTh_nonneg
        chi2Crit1_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((15477 / 11500 : ℚ) : ℝ) ∧
      ((116271 / 23000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((133209 / 23000 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas delta2 err2 broadResidualTh broadResidualTh_nonneg
        chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((12327 / 5750 : ℚ) : ℝ) ∧
      ((5 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((136751 / 23000 : ℚ) : ℝ)) ∧
    (∃ x ∈ FloatingTwoLoopDomain bSM bSplit (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (gutTwoLoopFloatingMap bSM bSplit
        (matToReal smBeta2Matrix) (matToReal splitSusyBeta2Matrix) x)
      chi2 pdg2024GaugeBroadThMeas y ≤ ((2 : ℚ) : ℝ) ∧
      y ∈ chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit1_95 : ℝ)) ∧
      y ∈ chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit3_95 : ℝ))) := by
  dsimp only; have ⟨hd0, hd1, hd2⟩ := splitSusy_twoLoop_pdg2024_future_window.1
  refine ⟨
    twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 77 / 200) (rG := 19 / 250)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
    twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 11 / 20) (rG := 109 / 1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
    fun S hS => twoLoop_chi2_disjoint_of_upper_lt_floor (bSM := (41 / 10, -(19 / 6), -7)) (bUV := (9 / 2, -(7 / 6), -5))
      (by decide +kernel) (matToReal smBeta2Matrix) (matToReal splitSusyBeta2Matrix) pdg2024GaugeTwoLoopRatMeas
      (268 / 1000, 678 / 1000, 348 / 1000) (1 / 100, 1 / 100, 1 / 100) tightResidualTh tightResidualTh_nonneg
      (rS := 11 / 20) (rG := 109 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) lhc2TeVFloor 5 (by decide +kernel) hS,
    fun _ _ _ _ hf => floating_chi2_window_of_eq (by decide +kernel) _ _ _ _ _ (rS := 1873 / 1000) (rG := 363 / 1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    fun _ _ _ _ hf => floating_chi2_window_of_eq (by decide +kernel) _ _ _ _ _ (rS := 2671 / 1000) (rG := 517 / 1000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoLoop_witness_fits_chi2 (bSM := ![41 / 10, -(19 / 6), -7]) (bUV := ![9 / 2, -(7 / 6), -5])
      (BSM := matToReal smBeta2Matrix) (BUV := matToReal splitSusyBeta2Matrix) broadResidualTh_nonneg
      (aG := 355 / 10) (tG := 52 / 10) (tS := 49 / 100) (ub := 2)
      (d := ![268 / 1000, 678 / 1000, 348 / 1000]) (e := ![1 / 100, 1 / 100, 1 / 100]) (b := ![58 / 1000, 47 / 100, 41 / 100])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
      (fun i => by fin_cases i; exacts [hd0, hd1, hd2]) (fun i => by fin_cases i <;> decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end EverythingIsALie.Foundations.AutomatedTheorySearch
