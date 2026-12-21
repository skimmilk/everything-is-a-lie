/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import EverythingIsALie.Gauge.Solitons.BelavinPolyakovBogomolny

/-!
# Exact All-Degree 2D Belavin-Polyakov Instantons, Anti-Instantons, and Multi-Center Solutions

First-principles analytic formalization of the all-integer-degree Belavin-Polyakov instantons
and anti-instantons of the 2D `O(3)` / `ℂℙ¹` nonlinear sigma model on `ℝ² := Fin 2 → ℝ`:

1. Real-to-complex identification `fin2ToComplex : (Fin 2 → ℝ) → ℂ` and general pullback
   lemmas for holomorphic (`f ∘ fin2ToComplex`) and anti-holomorphic
   (`conj ∘ f ∘ fin2ToComplex`) maps into `S²` via stereographic projection.
2. For every integer `n : ℤ` and scale `ρ > 0`:
   - `bpInstanton n ρ = stereoInv ∘ bpMap n ρ` is globally `C²`, takes values in `S²`,
     satisfies the exact first-order self-dual (`n ≥ 0`) / anti-self-dual (`n ≤ 0`)
     Belavin-Polyakov equation, and satisfies the exact second-order nonlinear sigma-model
     Euler-Lagrange EOM everywhere on `ℝ²`.
   - Exact radial closed form for `sigmaEnergyDensity` and `sigmaTopDensity`.
3. Exact 2D polar radial Lebesgue integration `integral_radial_fin2` on `Fin 2 → ℝ`,
   exact 2D integrability, scale-invariant energy `E = 4π |n|`, topological degree `Q = n`,
   and exact Bogomolny bound saturation for every `n : ℤ` and every `ρ > 0`.
4. Concrete non-radial multi-center degree-2 instanton `w(z) = z² - a²` (`a > 0`)
   satisfying the exact self-dual equation and second-order sigma-model EOM everywhere on `ℝ²`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BelavinPolyakov2D

open scoped BigOperators Topology
open MeasureTheory Real Filter Set

/-! ## Section 1: 2D Euclidean Norm, Complex Identification, and Holomorphic Pullbacks -/

/-- Squared Euclidean norm `r²(x) = x₀² + x₁²` on `Fin 2 → ℝ`. -/
def r2sq (x : Fin 2 → ℝ) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

/-- Euclidean norm `r(x) = √(x₀² + x₁²)` on `Fin 2 → ℝ`. -/
def eucNorm2 (x : Fin 2 → ℝ) : ℝ := Real.sqrt (r2sq x)

lemma r2sq_nonneg (x : Fin 2 → ℝ) : 0 ≤ r2sq x := by unfold r2sq; positivity

lemma eucNorm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ eucNorm2 x := Real.sqrt_nonneg _

/-- Continuous `ℝ`-linear map identifying `(x₀, x₁) ∈ ℝ²` with `x₀ + i x₁ ∈ ℂ`. -/
def fin2ToComplexCLM : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

/-- Identification `fin2ToComplex (x) = x₀ + i x₁` of `Fin 2 → ℝ` with `ℂ`. -/
def fin2ToComplex (x : Fin 2 → ℝ) : ℂ := fin2ToComplexCLM x

lemma fin2ToComplex_re (x : Fin 2 → ℝ) : (fin2ToComplex x).re = x 0 := by
  simp [fin2ToComplex, fin2ToComplexCLM]

lemma fin2ToComplex_im (x : Fin 2 → ℝ) : (fin2ToComplex x).im = x 1 := by
  simp [fin2ToComplex, fin2ToComplexCLM]

lemma norm_fin2ToComplex (x : Fin 2 → ℝ) : ‖fin2ToComplex x‖ = eucNorm2 x := by
  rw [Complex.norm_def, Complex.normSq_apply, fin2ToComplex_re, fin2ToComplex_im]
  simp [eucNorm2, r2sq, sq]

lemma fin2ToComplexCLM_single_zero : fin2ToComplexCLM (Pi.single 0 (1 : ℝ)) = 1 := by
  simp [fin2ToComplexCLM]

lemma fin2ToComplexCLM_single_one : fin2ToComplexCLM (Pi.single 1 (1 : ℝ)) = Complex.I := by
  simp [fin2ToComplexCLM]

/-- Partial derivatives of a holomorphic map `x ↦ f (x₀ + i x₁)` satisfy Cauchy-Riemann
`∂₀ w = f'(z)` and `∂₁ w = i f'(z) = i ∂₀ w`. -/
lemma partialDeriv2C_holomorphic {f : ℂ → ℂ} {f' : ℂ} {x : Fin 2 → ℝ}
    (hf : HasDerivAt f f' (fin2ToComplex x)) :
    DifferentiableAt ℝ (fun y => f (fin2ToComplex y)) x ∧
    partialDeriv2C 0 (fun y => f (fin2ToComplex y)) x = f' ∧
    partialDeriv2C 1 (fun y => f (fin2ToComplex y)) x = Complex.I * f' := by
  have hfd := (hf.hasFDerivAt.restrictScalars ℝ).comp x fin2ToComplexCLM.hasFDerivAt
  change HasFDerivAt (fun y => f (fin2ToComplex y)) _ x at hfd
  refine ⟨hfd.differentiableAt, ?_, ?_⟩
  · rw [partialDeriv2C_of_hasFDerivAt hfd 0]
    simp [fin2ToComplexCLM_single_zero]
  · rw [partialDeriv2C_of_hasFDerivAt hfd 1]
    simp [fin2ToComplexCLM_single_one, mul_comm]

/-- Partial derivatives of an anti-holomorphic map `x ↦ conj (f (x₀ + i x₁))` satisfy
anti-Cauchy-Riemann `∂₀ w = conj (f'(z))` and `∂₁ w = -i conj (f'(z)) = -i ∂₀ w`. -/
lemma partialDeriv2C_antiHolomorphic {f : ℂ → ℂ} {f' : ℂ} {x : Fin 2 → ℝ}
    (hf : HasDerivAt f f' (fin2ToComplex x)) :
    DifferentiableAt ℝ (fun y => starRingEnd ℂ (f (fin2ToComplex y))) x ∧
    partialDeriv2C 0 (fun y => starRingEnd ℂ (f (fin2ToComplex y))) x = starRingEnd ℂ f' ∧
    partialDeriv2C 1 (fun y => starRingEnd ℂ (f (fin2ToComplex y))) x =
      -(Complex.I * starRingEnd ℂ f') := by
  have hfd0 := (hf.hasFDerivAt.restrictScalars ℝ).comp x fin2ToComplexCLM.hasFDerivAt
  have hfd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hfd0
  change HasFDerivAt (fun y => starRingEnd ℂ (f (fin2ToComplex y))) _ x at hfd
  refine ⟨hfd.differentiableAt, ?_, ?_⟩
  · rw [partialDeriv2C_of_hasFDerivAt hfd 0]
    simp [fin2ToComplexCLM_single_zero]
  · rw [partialDeriv2C_of_hasFDerivAt hfd 1]
    simp [fin2ToComplexCLM_single_one, mul_comm]

/-! ## Section 2: All-`n ∈ ℤ` Belavin-Polyakov Instantons, Anti-Instantons, and EOM -/

/-- Complex stereographic coordinate for the degree-`n` Belavin-Polyakov instanton (`n ≥ 0`,
holomorphic `(z / ρ)^n`) and anti-instanton (`n < 0`, anti-holomorphic `(z̄ / ρ)^|n|`). -/
def bpMap (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  if 0 ≤ n then
    (fin2ToComplex x / (ρ : ℂ)) ^ n.natAbs
  else
    starRingEnd ℂ ((fin2ToComplex x / (ρ : ℂ)) ^ n.natAbs)

lemma bpMap_neg_eq {n : ℤ} (hn : n < 0) (ρ : ℝ) (x : Fin 2 → ℝ) :
    bpMap n ρ x = (starRingEnd ℂ (fin2ToComplex x) / (ρ : ℂ)) ^ n.natAbs := by
  simp [bpMap, not_le.mpr hn, map_pow, map_div₀]

/-- Degree-`n` 2D `O(3)` Belavin-Polyakov instanton (`n ≥ 0`) / anti-instanton (`n < 0`)
at scale `ρ > 0`: `bpInstanton n ρ x = stereoInv (bpMap n ρ x) ∈ S²`. -/
def bpInstanton (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  stereoInv (bpMap n ρ x)

/-- Unit-sphere constraint `‖bpInstanton n ρ x‖² = 1` for all `n : ℤ`, `ρ : ℝ`, `x : ℝ²`. -/
theorem bpInstanton_unit (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) :
    dot3 (bpInstanton n ρ x) (bpInstanton n ρ x) = 1 :=
  stereoInv_unit (bpMap n ρ x)

lemma contDiff_bpMap (n : ℤ) (ρ : ℝ) : ContDiff ℝ 2 (bpMap n ρ) := by
  have hbase : ContDiff ℝ 2 (fun x : Fin 2 → ℝ => (fin2ToComplex x / (ρ : ℂ)) ^ n.natAbs) := by
    have hdiv : ContDiff ℝ 2 (fun x : Fin 2 → ℝ => fin2ToComplex x * ((ρ : ℂ)⁻¹)) :=
      fin2ToComplexCLM.contDiff.mul contDiff_const
    simpa only [div_eq_mul_inv] using hdiv.pow n.natAbs
  unfold bpMap
  split_ifs
  · exact hbase
  · exact Complex.conjCLE.contDiff.comp hbase

/-- Global `C²` regularity of `bpInstanton n ρ` on all of `ℝ²` for every `n : ℤ` and `ρ : ℝ`. -/
theorem contDiff_bpInstanton (n : ℤ) (ρ : ℝ) : ContDiff ℝ 2 (bpInstanton n ρ) :=
  contDiff_pi.mpr fun a => contDiff_stereoInv_comp (contDiff_bpMap n ρ) a

private lemma hasDerivAt_div_pow (k : ℕ) (ρ : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (w / (ρ : ℂ)) ^ k)
      ((k : ℂ) * (z / (ρ : ℂ)) ^ (k - 1) / (ρ : ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ => w / (ρ : ℂ)) (1 / (ρ : ℂ)) z :=
    (hasDerivAt_id z).div_const (ρ : ℂ)
  have h2 := h1.pow k
  refine h2.congr_deriv ?_
  ring

private lemma partialDeriv2C_bpMap (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (bpMap n ρ) x ∧
    (0 ≤ n →
      partialDeriv2C 0 (bpMap n ρ) x =
        (n.natAbs : ℂ) * (fin2ToComplex x / (ρ : ℂ)) ^ (n.natAbs - 1) / (ρ : ℂ) ∧
      partialDeriv2C 1 (bpMap n ρ) x = Complex.I * partialDeriv2C 0 (bpMap n ρ) x) ∧
    (n < 0 →
      partialDeriv2C 0 (bpMap n ρ) x =
        starRingEnd ℂ ((n.natAbs : ℂ) * (fin2ToComplex x / (ρ : ℂ)) ^ (n.natAbs - 1) / (ρ : ℂ)) ∧
      partialDeriv2C 1 (bpMap n ρ) x = -(Complex.I * partialDeriv2C 0 (bpMap n ρ) x)) := by
  have hd := hasDerivAt_div_pow n.natAbs ρ (fin2ToComplex x)
  by_cases hn : 0 ≤ n
  · have heq : bpMap n ρ = fun y => (fin2ToComplex y / (ρ : ℂ)) ^ n.natAbs := by
      funext y; simp [bpMap, hn]
    rw [heq]
    have h := partialDeriv2C_holomorphic hd
    refine ⟨h.1, fun _ => ⟨h.2.1, by rw [h.2.1, h.2.2]⟩, fun hlt => absurd hn (not_le.mpr hlt)⟩
  · have heq : bpMap n ρ = fun y => starRingEnd ℂ ((fin2ToComplex y / (ρ : ℂ)) ^ n.natAbs) := by
      funext y; simp [bpMap, hn]
    rw [heq]
    have h := partialDeriv2C_antiHolomorphic hd
    refine ⟨h.1, fun hge => absurd hge hn, fun _ => ⟨h.2.1, by rw [h.2.1, h.2.2]⟩⟩

/-- Exact first-order self-dual Belavin-Polyakov equation `∂₁ n = +(n × ∂₀ n)` for all
`n ≥ 0`, every `ρ : ℝ`, and every `x : Fin 2 → ℝ`. -/
theorem bpInstanton_selfDual {n : ℤ} (hn : 0 ≤ n) (ρ : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv2Vec 1 (bpInstanton n ρ) x =
      cross3 (bpInstanton n ρ x) (partialDeriv2Vec 0 (bpInstanton n ρ) x) := by
  have h := partialDeriv2C_bpMap n ρ x
  exact (stereoInv_selfDual_iff_cauchyRiemann h.1).mpr (h.2.1 hn).2

/-- Exact first-order anti-self-dual Belavin-Polyakov equation `∂₁ n = -(n × ∂₀ n)` for all
`n ≤ 0`, every `ρ : ℝ`, and every `x : Fin 2 → ℝ`. -/
theorem bpInstanton_antiSelfDual {n : ℤ} (hn : n ≤ 0) (ρ : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv2Vec 1 (bpInstanton n ρ) x =
      -cross3 (bpInstanton n ρ x) (partialDeriv2Vec 0 (bpInstanton n ρ) x) := by
  have h := partialDeriv2C_bpMap n ρ x
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact (stereoInv_antiSelfDual_iff_antiCauchyRiemann h.1).mpr (h.2.2 hlt).2
  · have h0 : partialDeriv2C 0 (bpMap 0 ρ) x = 0 := by simp [(h.2.1 le_rfl).1]
    have h1 : partialDeriv2C 1 (bpMap 0 ρ) x = 0 := by rw [(h.2.1 le_rfl).2, h0, mul_zero]
    exact (stereoInv_antiSelfDual_iff_antiCauchyRiemann h.1).mpr (by rw [h0, h1]; simp)

/-- Exact second-order 2D `O(3)` nonlinear sigma-model Euler-Lagrange PDE
`∂₀² n + ∂₁² n + (‖∂₀ n‖² + ‖∂₁ n‖²) n = 0` for every `n : ℤ`, `ρ : ℝ`, and `x : ℝ²`. -/
theorem bpInstanton_sigmaEOM (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) :
    sigmaEOM (bpInstanton n ρ) x = 0 := by
  have hcd : ∀ a, ContDiffAt ℝ 2 (fun y => bpInstanton n ρ y a) x :=
    fun a => (contDiff_stereoInv_comp (contDiff_bpMap n ρ) a).contDiffAt
  have hunit : ∀ᶠ y in 𝓝 x, dot3 (bpInstanton n ρ y) (bpInstanton n ρ y) = 1 :=
    Filter.Eventually.of_forall (bpInstanton_unit n ρ)
  by_cases hn : 0 ≤ n
  · exact bogomolny_implies_sigmaEOM (s := 1) (by norm_num) hcd hunit
      (Filter.Eventually.of_forall fun y => by simpa using bpInstanton_selfDual hn ρ y)
  · exact bogomolny_implies_sigmaEOM (s := -1) (by norm_num) hcd hunit
      (Filter.Eventually.of_forall fun y => by
        simpa using bpInstanton_antiSelfDual (le_of_not_ge hn) ρ y)

/-! ## Section 3: Exact Radial Closed Forms, 2D Polar Integration, and `E = 4π|n|`, `Q = n` -/

/-- Radial profile of the degree-`k` Belavin-Polyakov energy density at scale `ρ`:
`0` for `k = 0`, and `4 k² (r/ρ)^(2k-2) / (ρ² (1 + (r/ρ)^(2k))²)` for `k ≥ 1`. -/
def bpRadialEnergy (k : ℕ) (ρ r : ℝ) : ℝ :=
  if k = 0 then 0
  else 4 * (k : ℝ) ^ 2 * (r / ρ) ^ (2 * k - 2) / (ρ ^ 2 * (1 + (r / ρ) ^ (2 * k)) ^ 2)

/-- Exact radial closed form of the Belavin-Polyakov energy density for every `n : ℤ`,
every scale `ρ > 0`, and every `x : Fin 2 → ℝ`. -/
theorem bpInstanton_energyDensity_eq (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 2 → ℝ) :
    sigmaEnergyDensity (bpInstanton n ρ) x = bpRadialEnergy n.natAbs ρ (eucNorm2 x) := by
  have h := partialDeriv2C_bpMap n ρ x
  unfold bpInstanton
  rw [(sigmaEnergyDensity_stereoInv_comp h.1).1]
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : partialDeriv2C 0 (bpMap 0 ρ) x = 0 := by simp [(h.2.1 le_rfl).1]
    have h1 : partialDeriv2C 1 (bpMap 0 ρ) x = 0 := by rw [(h.2.1 le_rfl).2, h0, mul_zero]
    simp [bpRadialEnergy, h0, h1]
  · have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
    have hnorm_w : ‖bpMap n ρ x‖ ^ 2 = (eucNorm2 x / ρ) ^ (2 * n.natAbs) := by
      have hsub : ‖(fin2ToComplex x / (ρ : ℂ)) ^ n.natAbs‖ = (eucNorm2 x / ρ) ^ n.natAbs := by
        rw [norm_pow, norm_div, norm_fin2ToComplex, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have hbm : ‖bpMap n ρ x‖ = (eucNorm2 x / ρ) ^ n.natAbs := by
        unfold bpMap; split_ifs
        · exact hsub
        · rw [Complex.norm_conj]; exact hsub
      rw [hbm, ← pow_mul, mul_comm n.natAbs 2]
    have hnorm_d0 : ‖partialDeriv2C 0 (bpMap n ρ) x‖ ^ 2 =
        (n.natAbs : ℝ) ^ 2 * (eucNorm2 x / ρ) ^ (2 * n.natAbs - 2) / ρ ^ 2 := by
      have hsub : ‖(n.natAbs : ℂ) * (fin2ToComplex x / (ρ : ℂ)) ^ (n.natAbs - 1) / (ρ : ℂ)‖ =
          (n.natAbs : ℝ) * (eucNorm2 x / ρ) ^ (n.natAbs - 1) / ρ := by
        rw [norm_div, norm_mul, norm_pow, norm_div, Complex.norm_natCast, norm_fin2ToComplex,
          Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have hd0 : ‖partialDeriv2C 0 (bpMap n ρ) x‖ =
          (n.natAbs : ℝ) * (eucNorm2 x / ρ) ^ (n.natAbs - 1) / ρ := by
        by_cases hn : 0 ≤ n
        · rw [(h.2.1 hn).1]; exact hsub
        · rw [(h.2.2 (lt_of_not_ge hn)).1, Complex.norm_conj]; exact hsub
      rw [hd0, div_pow, mul_pow, ← pow_mul, show (n.natAbs - 1) * 2 = 2 * n.natAbs - 2 by omega]
    have hnorm_d1 : ‖partialDeriv2C 1 (bpMap n ρ) x‖ = ‖partialDeriv2C 0 (bpMap n ρ) x‖ := by
      by_cases hn : 0 ≤ n
      · rw [(h.2.1 hn).2, norm_mul, Complex.norm_I, one_mul]
      · rw [(h.2.2 (lt_of_not_ge hn)).2, norm_neg, norm_mul, Complex.norm_I, one_mul]
    rw [hnorm_d1, hnorm_d0, hnorm_w, bpRadialEnergy, if_neg hk]
    have hden : 1 + (eucNorm2 x / ρ) ^ (2 * n.natAbs) ≠ 0 := by
      have : 0 ≤ (eucNorm2 x / ρ) ^ (2 * n.natAbs) := by rw [pow_mul]; positivity
      linarith
    field_simp [hρ.ne', hden]; ring

/-- Explicit nonzero-degree form of the radial energy density in terms of `(n : ℝ) ^ 2`. -/
theorem bpInstanton_energyDensity_ne_zero {n : ℤ} (hn : n ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin 2 → ℝ) :
    sigmaEnergyDensity (bpInstanton n ρ) x =
      4 * (n : ℝ) ^ 2 * (eucNorm2 x / ρ) ^ (2 * n.natAbs - 2) /
        (ρ ^ 2 * (1 + (eucNorm2 x / ρ) ^ (2 * n.natAbs)) ^ 2) := by
  rw [bpInstanton_energyDensity_eq n hρ x, bpRadialEnergy, if_neg (Int.natAbs_ne_zero.mpr hn)]
  have hsq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq]

/-- Pointwise proportionality between topological degree density and energy density for all
`n : ℤ`, `ρ : ℝ`, and `x : Fin 2 → ℝ`. -/
theorem bpInstanton_topDensity_eq (n : ℤ) (ρ : ℝ) (x : Fin 2 → ℝ) :
    sigmaTopDensity (bpInstanton n ρ) x =
      (if 0 ≤ n then (1 : ℝ) else -1) * sigmaEnergyDensity (bpInstanton n ρ) x / (4 * Real.pi) := by
  have h := partialDeriv2C_bpMap n ρ x
  unfold sigmaTopDensity bpInstanton
  rw [dot3_cross3_stereoInv_comp h.1, (sigmaEnergyDensity_stereoInv_comp h.1).2]
  by_cases hn : 0 ≤ n
  · have hzb : wirtingerZBar (bpMap n ρ) x = 0 := by
      unfold wirtingerZBar; rw [(h.2.1 hn).2]
      have : Complex.I * (Complex.I * partialDeriv2C 0 (bpMap n ρ) x) =
          -partialDeriv2C 0 (bpMap n ρ) x := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [this, add_neg_cancel, mul_zero]
    rw [if_pos hn, hzb, norm_zero]; ring
  · have hz : wirtingerZ (bpMap n ρ) x = 0 := by
      unfold wirtingerZ; rw [(h.2.2 (lt_of_not_ge hn)).2]
      have : Complex.I * -(Complex.I * partialDeriv2C 0 (bpMap n ρ) x) =
          partialDeriv2C 0 (bpMap n ρ) x := by
        rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
      rw [this, sub_self, mul_zero]
    rw [if_neg hn, hz, norm_zero]; ring

/-- Exact 2D polar radial Lebesgue integration on `Fin 2 → ℝ`:
`∫ x : Fin 2 → ℝ, f (eucNorm2 x) = 2π ∫ r in Ioi 0, r * f r`. -/
theorem integral_radial_fin2 {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ => r * f r) (Ioi 0)) :
    Integrable (fun x : Fin 2 → ℝ => f (eucNorm2 x)) ∧
    ∫ x : Fin 2 → ℝ, f (eucNorm2 x) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = eucNorm2 (WithLp.ofLp y) := fun y => by
    rw [EuclideanSpace.norm_eq]
    simp [eucNorm2, r2sq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hf_euc : Integrable (fun y : EuclideanSpace ℝ (Fin 2) => f ‖y‖) := by
    rw [integrable_fun_norm_addHaar (μ := volume)]
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hf
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp : (fun x : Fin 2 → ℝ => f (eucNorm2 x)) =
      fun x => f ‖MeasurableEquiv.toLp 2 (Fin 2 → ℝ) x‖ := by
    funext x; simp [hnorm]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two 0 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal Real.pi_nonneg
  refine ⟨by rw [hcomp]; exact hmp.integrable_comp_of_integrable hf_euc, ?_⟩
  rw [hcomp, hmp.integral_comp' (g := fun y : EuclideanSpace ℝ (Fin 2) => f ‖y‖),
    integral_fun_norm_addHaar (μ := volume) f]
  simp only [finrank_euclideanSpace, Fintype.card_fin, hball, Nat.reduceSub, pow_one,
    nsmul_eq_mul, smul_eq_mul]
  ring

private def bpRadialAntideriv (k : ℕ) (ρ r : ℝ) : ℝ :=
  2 * (k : ℝ) * (r / ρ) ^ (2 * k) / (1 + (r / ρ) ^ (2 * k))

private lemma one_add_pow_even_pos (k : ℕ) (t : ℝ) : 0 < 1 + t ^ (2 * k) := by
  have hnn : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  linarith

private lemma integrableOn_and_integral_r_bpRadialEnergy {k : ℕ} (hk : k ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun r : ℝ => r * bpRadialEnergy k ρ r) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r * bpRadialEnergy k ρ r = 2 * (k : ℝ) := by
  have hcont0 : ContinuousWithinAt (bpRadialAntideriv k ρ) (Ici 0) 0 := by
    have hc : Continuous (bpRadialAntideriv k ρ) := by
      unfold bpRadialAntideriv
      refine Continuous.div ?_ ?_ (fun r => (one_add_pow_even_pos k (r / ρ)).ne')
      · fun_prop
      · fun_prop
    exact hc.continuousAt.continuousWithinAt
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (bpRadialAntideriv k ρ) (r * bpRadialEnergy k ρ r) r := fun r hr => by
    have hu : HasDerivAt (fun t : ℝ => (t / ρ) ^ (2 * k))
        ((2 * k : ℝ) * (r / ρ) ^ (2 * k - 1) / ρ) r := by
      have h1 := ((hasDerivAt_id' r).div_const ρ).pow (2 * k)
      refine h1.congr_deriv ?_; push_cast; ring
    have hden : 1 + (r / ρ) ^ (2 * k) ≠ 0 := (one_add_pow_even_pos k (r / ρ)).ne'
    have hq := (hu.const_mul (2 * (k : ℝ))).div (hu.const_add 1) hden
    refine hq.congr_deriv ?_
    unfold bpRadialEnergy; rw [if_neg hk]
    have hpow : (r / ρ) ^ (2 * k - 1) = (r / ρ) ^ (2 * k - 2) * (r / ρ) := by
      rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
    rw [hpow]; field_simp [hden, hρ.ne']; ring
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * bpRadialEnergy k ρ r := fun r hr => by
    have hr0 : 0 < r := hr
    unfold bpRadialEnergy; rw [if_neg hk]; positivity
  have htop : Tendsto (bpRadialAntideriv k ρ) atTop (𝓝 (2 * (k : ℝ))) := by
    have hdiv_top : Tendsto (fun r : ℝ => r / ρ) atTop atTop :=
      Tendsto.atTop_div_const hρ tendsto_id
    have hpow_top : Tendsto (fun r : ℝ => (r / ρ) ^ (2 * k)) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 * k ≠ 0)).comp hdiv_top
    have hinv_zero : Tendsto (fun r : ℝ => ((r / ρ) ^ (2 * k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow_top
    have hlim : Tendsto (fun r : ℝ => 2 * (k : ℝ) / (1 + ((r / ρ) ^ (2 * k))⁻¹))
        atTop (𝓝 (2 * (k : ℝ))) := by
      have h := tendsto_const_nhds (x := 2 * (k : ℝ)) |>.div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero) (by norm_num)
      simpa [Pi.div_def] using h
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hrp : 0 < (r / ρ) ^ (2 * k) := pow_pos (div_pos hr hρ) (2 * k)
    have hden1 : 1 + (r / ρ) ^ (2 * k) ≠ 0 := (one_add_pow_even_pos k (r / ρ)).ne'
    have hden2 : 1 + ((r / ρ) ^ (2 * k))⁻¹ ≠ 0 := by positivity
    unfold bpRadialAntideriv; field_simp [hrp.ne', hden1, hden2]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnonneg htop
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint htop
  have h0 : bpRadialAntideriv k ρ 0 = 0 := by
    unfold bpRadialAntideriv; rw [zero_div, zero_pow (by omega : 2 * k ≠ 0)]; simp
  rw [h0, sub_zero] at hval
  exact ⟨hint, hval⟩

/-- Exact 2D integrability of `sigmaEnergyDensity (bpInstanton n ρ)` for all `n : ℤ`, `ρ > 0`. -/
theorem bpInstanton_energy_integrable (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (sigmaEnergyDensity (bpInstanton n ρ)) := by
  have heq : sigmaEnergyDensity (bpInstanton n ρ) =
      fun x => bpRadialEnergy n.natAbs ρ (eucNorm2 x) :=
    funext (bpInstanton_energyDensity_eq n hρ)
  rw [heq]
  by_cases hn0 : n = 0
  · subst hn0; simp [bpRadialEnergy]
  · exact (integral_radial_fin2
      (integrableOn_and_integral_r_bpRadialEnergy (Int.natAbs_ne_zero.mpr hn0) hρ).1).1

/-- Exact 2D integrability of `sigmaTopDensity (bpInstanton n ρ)` for all `n : ℤ`, `ρ > 0`. -/
theorem bpInstanton_topCharge_integrable (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (sigmaTopDensity (bpInstanton n ρ)) := by
  have heq : sigmaTopDensity (bpInstanton n ρ) =
      fun x => ((if 0 ≤ n then (1 : ℝ) else -1) / (4 * Real.pi)) *
        sigmaEnergyDensity (bpInstanton n ρ) x :=
    funext fun x => by rw [bpInstanton_topDensity_eq n ρ x]; ring
  rw [heq]
  exact (bpInstanton_energy_integrable n hρ).const_mul _

/-- Exact scale-invariant 2D Lebesgue energy of the degree-`n` Belavin-Polyakov instanton:
`E = ∫_{ℝ²} ε(bpInstanton n ρ) = 4π |n|` for every `n : ℤ` and every `ρ > 0`. -/
theorem bpInstanton_energy_eq (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 2 → ℝ, sigmaEnergyDensity (bpInstanton n ρ) x = 4 * Real.pi * (|n| : ℝ) := by
  have heq : sigmaEnergyDensity (bpInstanton n ρ) =
      fun x => bpRadialEnergy n.natAbs ρ (eucNorm2 x) :=
    funext (bpInstanton_energyDensity_eq n hρ)
  rw [heq]
  by_cases hn0 : n = 0
  · subst hn0; simp [bpRadialEnergy]
  · have hrad := integrableOn_and_integral_r_bpRadialEnergy (Int.natAbs_ne_zero.mpr hn0) hρ
    rw [(integral_radial_fin2 hrad.1).2, hrad.2]
    have habs : (n.natAbs : ℝ) = (|n| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]; ring

/-- Exact scale-invariant 2D Lebesgue topological charge of the degree-`n` Belavin-Polyakov
instanton: `Q = ∫_{ℝ²} q(bpInstanton n ρ) = n` for every `n : ℤ` and every `ρ > 0`. -/
theorem bpInstanton_topCharge_eq (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 2 → ℝ, sigmaTopDensity (bpInstanton n ρ) x = (n : ℝ) := by
  have heq : sigmaTopDensity (bpInstanton n ρ) =
      fun x => ((if 0 ≤ n then (1 : ℝ) else -1) / (4 * Real.pi)) *
        sigmaEnergyDensity (bpInstanton n ρ) x :=
    funext fun x => by rw [bpInstanton_topDensity_eq n ρ x]; ring
  rw [heq, integral_const_mul, bpInstanton_energy_eq n hρ]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  by_cases hn : 0 ≤ n
  · rw [if_pos hn, abs_of_nonneg (by exact_mod_cast hn : (0 : ℝ) ≤ (n : ℝ))]; field_simp [hpi]
  · have hneg : n < 0 := lt_of_not_ge hn
    rw [if_neg hn, abs_of_neg (by exact_mod_cast hneg : (n : ℝ) < 0)]; field_simp [hpi]

/-- Exact Bogomolny bound saturation `E = 4π |Q|` for every `n : ℤ` and every `ρ > 0`. -/
theorem bpInstanton_bogomolny_saturation (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 2 → ℝ, sigmaEnergyDensity (bpInstanton n ρ) x =
      4 * Real.pi * |∫ x : Fin 2 → ℝ, sigmaTopDensity (bpInstanton n ρ) x| := by
  rw [bpInstanton_energy_eq n hρ, bpInstanton_topCharge_eq n hρ]

/-! ## Section 4: Concrete Non-Radial Multi-Center Degree-2 Instanton (`w(z) = z² - a²`) -/

/-- Complex coordinate `w(z) = z² - a²` of a two-center degree-2 Belavin-Polyakov instanton. -/
def twoCenterMap (a : ℝ) (x : Fin 2 → ℝ) : ℂ := (fin2ToComplex x) ^ 2 - (a : ℂ) ^ 2

/-- Two-center degree-2 Belavin-Polyakov instanton `n = stereoInv ∘ (z² - a²) : ℝ² → S²`. -/
def twoCenterInstanton (a : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ := stereoInv (twoCenterMap a x)

lemma contDiff_twoCenterMap (a : ℝ) : ContDiff ℝ 2 (twoCenterMap a) :=
  (fin2ToComplexCLM.contDiff.pow 2).sub contDiff_const

/-- Global `C²` regularity, unit-sphere constraint, self-duality, exact sigma-model EOM,
closed-form energy density, and genuine non-radiality for `a > 0` of `w(z) = z² - a²`. -/
theorem twoCenterInstanton_properties (a : ℝ) :
    (∀ x, dot3 (twoCenterInstanton a x) (twoCenterInstanton a x) = 1) ∧
    ContDiff ℝ 2 (twoCenterInstanton a) ∧
    (∀ x, partialDeriv2Vec 1 (twoCenterInstanton a) x =
      cross3 (twoCenterInstanton a x) (partialDeriv2Vec 0 (twoCenterInstanton a) x)) ∧
    (∀ x, sigmaEOM (twoCenterInstanton a) x = 0) ∧
    (∀ x, sigmaEnergyDensity (twoCenterInstanton a) x =
      16 * r2sq x / (1 + ‖(fin2ToComplex x) ^ 2 - (a : ℂ) ^ 2‖ ^ 2) ^ 2) := by
  have hunit : ∀ x, dot3 (twoCenterInstanton a x) (twoCenterInstanton a x) = 1 :=
    fun x => stereoInv_unit (twoCenterMap a x)
  have hcd : ContDiff ℝ 2 (twoCenterInstanton a) :=
    contDiff_pi.mpr fun j => contDiff_stereoInv_comp (contDiff_twoCenterMap a) j
  have hhol : ∀ x, DifferentiableAt ℝ (twoCenterMap a) x ∧
      partialDeriv2C 0 (twoCenterMap a) x = 2 * fin2ToComplex x ∧
      partialDeriv2C 1 (twoCenterMap a) x = Complex.I * (2 * fin2ToComplex x) := fun x => by
    have hd : HasDerivAt (fun z : ℂ => z ^ 2 - (a : ℂ) ^ 2) (2 * fin2ToComplex x) (fin2ToComplex x) := by
      simpa using ((hasDerivAt_pow 2 (fin2ToComplex x)).sub_const ((a : ℂ) ^ 2))
    exact partialDeriv2C_holomorphic hd
  have hsd : ∀ x, partialDeriv2Vec 1 (twoCenterInstanton a) x =
      cross3 (twoCenterInstanton a x) (partialDeriv2Vec 0 (twoCenterInstanton a) x) := fun x =>
    (stereoInv_selfDual_iff_cauchyRiemann (hhol x).1).mpr (by rw [(hhol x).2.1, (hhol x).2.2])
  have heom : ∀ x, sigmaEOM (twoCenterInstanton a) x = 0 := fun x =>
    bogomolny_implies_sigmaEOM (s := 1) (by norm_num)
      (fun j => (contDiff_stereoInv_comp (contDiff_twoCenterMap a) j).contDiffAt)
      (Filter.Eventually.of_forall hunit)
      (Filter.Eventually.of_forall fun y => by simpa using hsd y)
  have henergy : ∀ x, sigmaEnergyDensity (twoCenterInstanton a) x =
      16 * r2sq x / (1 + ‖(fin2ToComplex x) ^ 2 - (a : ℂ) ^ 2‖ ^ 2) ^ 2 := fun x => by
    unfold twoCenterInstanton
    rw [(sigmaEnergyDensity_stereoInv_comp (hhol x).1).1, (hhol x).2.1, (hhol x).2.2]
    have hn : ‖fin2ToComplex x‖ ^ 2 = r2sq x := by
      rw [norm_fin2ToComplex, eucNorm2, Real.sq_sqrt (r2sq_nonneg x)]
    rw [norm_mul Complex.I _, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, mul_pow, hn]
    simp only [twoCenterMap]; ring
  exact ⟨hunit, hcd, hsd, heom, henergy⟩

/-- For `a > 0`, the two-center degree-2 instanton `w(z) = z² - a²` is genuinely non-radial:
at `(a, 0)` and `(0, a)` (same radius `a`), its energy densities are strictly unequal. -/
theorem twoCenterInstanton_nonradial {a : ℝ} (ha : 0 < a) :
    let x₁ : Fin 2 → ℝ := ![a, 0]
    let x₂ : Fin 2 → ℝ := ![0, a]
    eucNorm2 x₁ = eucNorm2 x₂ ∧
      sigmaEnergyDensity (twoCenterInstanton a) x₂ < sigmaEnergyDensity (twoCenterInstanton a) x₁ := by
  have he := (twoCenterInstanton_properties a).2.2.2.2
  refine ⟨?_, ?_⟩
  · simp [eucNorm2, r2sq]
  · rw [he ![a, 0], he ![0, a]]
    have h1 : fin2ToComplex ![a, 0] = (a : ℂ) := by
      apply Complex.ext <;> simp [fin2ToComplex_re, fin2ToComplex_im]
    have h2 : fin2ToComplex ![0, a] = (a : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [fin2ToComplex_re, fin2ToComplex_im]
    have hr1 : r2sq ![a, 0] = a ^ 2 := by simp [r2sq]
    have hr2 : r2sq ![0, a] = a ^ 2 := by simp [r2sq]
    have hw1 : (fin2ToComplex ![a, 0]) ^ 2 - (a : ℂ) ^ 2 = 0 := by rw [h1, sub_self]
    have hw2 : ‖(fin2ToComplex ![0, a]) ^ 2 - (a : ℂ) ^ 2‖ = 2 * a ^ 2 := by
      rw [h2, mul_pow, Complex.I_sq, mul_neg_one,
        show -(a : ℂ) ^ 2 - (a : ℂ) ^ 2 = -(2 * (a : ℂ) ^ 2) by ring,
        norm_neg, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ha.le]
    rw [hr1, hr2, hw1, hw2, norm_zero]
    have hnum : 0 < 16 * a ^ 2 := by positivity
    have hden : 1 < (1 + (2 * a ^ 2) ^ 2) ^ 2 := by nlinarith [sq_pos_of_pos ha]
    have hdpos : 0 < (1 + (2 * a ^ 2) ^ 2) ^ 2 := by positivity
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow, div_one]
    rw [div_lt_iff₀ hdpos]
    nlinarith

/-! ## Section 5: Master Summary Theorem -/

/-- Master summary theorem for the 2D `O(3)` / `ℂℙ¹` Belavin-Polyakov instantons and
anti-instantons of all integer degrees `n : ℤ` and all scales `ρ > 0`, together with the
concrete non-radial two-center degree-2 instanton `w(z) = z² - a²`. -/
theorem belavin_polyakov_2d_master :
    (∀ (n : ℤ) (ρ : ℝ), 0 < ρ →
      (∀ x, dot3 (bpInstanton n ρ x) (bpInstanton n ρ x) = 1) ∧
      ContDiff ℝ 2 (bpInstanton n ρ) ∧
      (0 ≤ n → ∀ x, partialDeriv2Vec 1 (bpInstanton n ρ) x =
        cross3 (bpInstanton n ρ x) (partialDeriv2Vec 0 (bpInstanton n ρ) x)) ∧
      (n ≤ 0 → ∀ x, partialDeriv2Vec 1 (bpInstanton n ρ) x =
        -cross3 (bpInstanton n ρ x) (partialDeriv2Vec 0 (bpInstanton n ρ) x)) ∧
      (∀ x, sigmaEOM (bpInstanton n ρ) x = 0) ∧
      (∫ x : Fin 2 → ℝ, sigmaEnergyDensity (bpInstanton n ρ) x = 4 * Real.pi * (|n| : ℝ)) ∧
      (∫ x : Fin 2 → ℝ, sigmaTopDensity (bpInstanton n ρ) x = (n : ℝ)) ∧
      (∫ x : Fin 2 → ℝ, sigmaEnergyDensity (bpInstanton n ρ) x =
        4 * Real.pi * |∫ x : Fin 2 → ℝ, sigmaTopDensity (bpInstanton n ρ) x|)) ∧
    (∀ a : ℝ, 0 < a →
      (∀ x, partialDeriv2Vec 1 (twoCenterInstanton a) x =
        cross3 (twoCenterInstanton a x) (partialDeriv2Vec 0 (twoCenterInstanton a) x)) ∧
      (∀ x, sigmaEOM (twoCenterInstanton a) x = 0) ∧
      sigmaEnergyDensity (twoCenterInstanton a) ![0, a] <
        sigmaEnergyDensity (twoCenterInstanton a) ![a, 0]) := by
  refine ⟨fun n ρ hρ => ⟨bpInstanton_unit n ρ, contDiff_bpInstanton n ρ,
    fun hn x => bpInstanton_selfDual hn ρ x,
    fun hn x => bpInstanton_antiSelfDual hn ρ x,
    bpInstanton_sigmaEOM n ρ,
    bpInstanton_energy_eq n hρ,
    bpInstanton_topCharge_eq n hρ,
    bpInstanton_bogomolny_saturation n hρ⟩,
    fun a ha => ⟨(twoCenterInstanton_properties a).2.2.1,
      (twoCenterInstanton_properties a).2.2.2.1,
      (twoCenterInstanton_nonradial ha).2⟩⟩

end EverythingIsALie.Gauge.BelavinPolyakov2D
