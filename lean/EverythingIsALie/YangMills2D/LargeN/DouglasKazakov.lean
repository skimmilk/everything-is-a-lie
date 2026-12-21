/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaWigner
import EverythingIsALie.YangMills2D.LargeN.DouglasKazakovSobolev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Douglas–Kazakov Continuum Large-`N` 2D Yang–Mills on `S²` and Critical Area `A_c = π²`

This module formalizes the Douglas–Kazakov (1993) continuum large-`N` variational
problem for 2D Yang–Mills theory on the sphere `S²` of area `A > 0`:

`dkEnergy A ρ = -(A / 2) ∫ h^2 ρ(h) dh + ∫∫ ρ(x) ρ(y) log |x - y| dx dy`

over compactly supported bounded densities subject to the continuum Young-tableaux
Pauli-exclusion constraint `0 ≤ ρ ≤ 1`, `∫ ρ = 1` (`DKAdmissibleDensity`).

## Main results

- `dkWignerDensity`, `integral_dkWignerDensity`, `integral_sq_mul_dkWignerDensity`,
  `dkWignerDensity_zero`, `dkWignerDensity_le`: exact Wigner semicircle saddle
  of radius `dkRadius A = 2 / √A` and peak height `√A / π`.
- `dkWignerDensity_admissible_iff`: exact Pauli-exclusion threshold
  `DKAdmissibleDensity (dkWignerDensity A) ↔ A ≤ π²` for `A > 0`.
- `dkLogPotential_dkWignerDensity_eq_of_abs_le` &
  `dkLogPotential_dkWignerDensity_eq_of_abs_ge`: exact closed-form logarithmic
  potential everywhere on `ℝ` via `wignerLogPotential`.
- `dkEnergy_dkWignerDensity`: exact small-area free energy
  `dkFreeEnergyWeak A = -3/4 - (1/2) log A`.
- `dk_unconstrained_maximizer` & `dk_small_area_unique_maximizer`: exact
  variational optimality on `(0, ∞)` (unconstrained) and `(0, π²]` (constrained),
  with a.e. uniqueness.
- `dk_supercritical_strict_drop` & `dk_supercritical_uniform_gap`: for every
  `A > π²`, every admissible density satisfies `dkEnergy A ρ < dkFreeEnergyWeak A`,
  with an explicit uniform gap `ε(A) > 0` independent of `ρ`.
- `dkBoxDensity_admissible` & `dkEnergy_dkBoxDensity`: exact evaluation of the
  saturated box density `1_{[-1/2, 1/2]}` giving `dkEnergy A dkBoxDensity = -A/24 - 3/2`.
-/

namespace EverythingIsALie.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.YangMills2D.GrossWittenWadia
open scoped Real

/-- Semicircle support radius `2 / √A` for the small-area Douglas–Kazakov saddle. -/
noncomputable def dkRadius (A : ℝ) : ℝ :=
  2 / Real.sqrt A

/-- Small-area Wigner semicircle density of area `A > 0`. -/
noncomputable def dkWignerDensity (A h : ℝ) : ℝ :=
  if |h| ≤ dkRadius A then (A / (2 * Real.pi)) * Real.sqrt (dkRadius A ^ 2 - h ^ 2) else 0

/-- Exact weak-coupling (small-area) Douglas–Kazakov free energy `-3/4 - (1/2) log A`. -/
noncomputable def dkFreeEnergyWeak (A : ℝ) : ℝ :=
  -(3 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log A

/-- Effective variational potential of the Wigner semicircle saddle. -/
noncomputable def dkSaddlePotential (A x : ℝ) : ℝ :=
  -(A / 2) * x ^ 2 + 2 * dkLogPotential (dkWignerDensity A) x

/-- Constant value of `dkSaddlePotential A` on the support `[-dkRadius A, dkRadius A]`. -/
noncomputable def dkSaddleConst (A : ℝ) : ℝ :=
  -1 - Real.log A

/-- Saturated unit-height box density `1_{[-1/2, 1/2]}`. -/
noncomputable def dkBoxDensity (h : ℝ) : ℝ :=
  if |h| ≤ (1 / 2 : ℝ) then 1 else 0

/-! ### Section 1: Exact Small-Area Wigner Semicircle Density and Moments -/

lemma dkRadius_pos {A : ℝ} (hA : 0 < A) : 0 < dkRadius A := by unfold dkRadius; positivity

lemma dkRadius_sq {A : ℝ} (hA : 0 < A) : dkRadius A ^ 2 = 4 / A := by
  rw [dkRadius, div_pow, Real.sq_sqrt hA.le]; norm_num

lemma dkWignerDensity_eq_sqrt {A : ℝ} (hA : 0 < A) (h : ℝ) :
    dkWignerDensity A h = (A / (2 * Real.pi)) * Real.sqrt (dkRadius A ^ 2 - h ^ 2) := by
  unfold dkWignerDensity
  split_ifs with hle
  · rfl
  · have hsq : dkRadius A ^ 2 < h ^ 2 := by
      rw [← sq_abs h]; exact pow_lt_pow_left₀ (lt_of_not_ge hle) (dkRadius_pos hA).le two_ne_zero
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]

lemma continuous_dkWignerDensity {A : ℝ} (hA : 0 < A) : Continuous (dkWignerDensity A) := by
  rw [funext (dkWignerDensity_eq_sqrt hA)]; fun_prop

lemma dkWignerDensity_nonneg {A : ℝ} (hA : 0 < A) (h : ℝ) : 0 ≤ dkWignerDensity A h := by
  rw [dkWignerDensity_eq_sqrt hA]; positivity

lemma dkWignerDensity_eq_zero_of_gt {A h : ℝ} (hgt : dkRadius A < |h|) :
    dkWignerDensity A h = 0 := by rw [dkWignerDensity, if_neg (not_le.mpr hgt)]

lemma dkWignerDensity_csb {A : ℝ} (hA : 0 < A) : CompactlySupportedBounded (dkWignerDensity A) :=
  CompactlySupportedBounded.of_continuous (continuous_dkWignerDensity hA) (dkRadius_pos hA)
    fun _ hx => dkWignerDensity_eq_zero_of_gt hx

/-- Exact rescaling `h = dkRadius A * u` against `dkWignerDensity A`. -/
lemma integral_mul_dkWignerDensity {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    (∫ h : ℝ, g h * dkWignerDensity A h) =
      (2 / Real.pi) * ∫ u in (-1 : ℝ)..1, g (dkRadius A * u) * Real.sqrt (1 - u ^ 2) := by
  let R : ℝ := dkRadius A
  have hR : 0 < R := dkRadius_pos hA
  have hRsq : R ^ 2 = 4 / A := dkRadius_sq hA
  have hsupp : ∀ h : ℝ, R < |h| → g h * dkWignerDensity A h = 0 := fun h hh => by
    rw [dkWignerDensity_eq_zero_of_gt hh, mul_zero]
  rw [integral_eq_setIntegral_Ioo_of_support hsupp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun h => g h * dkWignerDensity A h) (a := (-1 : ℝ)) (b := 1) (c := R)
  simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
  have hscaled : (∫ h in (-R)..R, g h * dkWignerDensity A h) =
      R * ∫ u in (-1 : ℝ)..1, g (R * u) * dkWignerDensity A (R * u) := by
    have := congrArg (R * ·) (hcomp hR.ne')
    simpa [mul_inv_cancel_left₀ hR.ne'] using this.symm
  rw [hscaled, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext u
  rw [dkWignerDensity_eq_sqrt hA]
  have hfac : R ^ 2 - (R * u) ^ 2 = R ^ 2 * (1 - u ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hAR : A * R ^ 2 = 4 := by rw [hRsq]; field_simp [hA.ne']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    R * (g (R * u) * (A / (2 * Real.pi) * (R * Real.sqrt (1 - u ^ 2))))
        = (A * R ^ 2 / (2 * Real.pi)) * (g (R * u) * Real.sqrt (1 - u ^ 2)) := by ring
    _ = (4 / (2 * Real.pi)) * (g (R * u) * Real.sqrt (1 - u ^ 2)) := by rw [hAR]
    _ = 2 / Real.pi * (g (R * u) * Real.sqrt (1 - u ^ 2)) := by field_simp [hpi]; ring

/-- Total mass of the Wigner semicircle saddle is `1`. -/
theorem integral_dkWignerDensity {A : ℝ} (hA : 0 < A) :
    ∫ h : ℝ, dkWignerDensity A h = 1 := by
  have h := integral_mul_dkWignerDensity hA (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  rw [h, GrossWittenWadia.integral_sqrt_one_sub_sq]
  field_simp [Real.pi_ne_zero]

/-- Exact second moment `∫ h^2 * dkWignerDensity A h = 1 / A`. -/
theorem integral_sq_mul_dkWignerDensity {A : ℝ} (hA : 0 < A) :
    ∫ h : ℝ, h ^ 2 * dkWignerDensity A h = 1 / A := by
  rw [integral_mul_dkWignerDensity hA (fun h => h ^ 2)]
  have hpull : (∫ u in (-1 : ℝ)..1, (dkRadius A * u) ^ 2 * Real.sqrt (1 - u ^ 2)) =
      dkRadius A ^ 2 * ∫ u in (-1 : ℝ)..1, u ^ 2 * Real.sqrt (1 - u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  rw [hpull, integral_sq_mul_sqrt_one_sub_sq, dkRadius_sq hA]
  field_simp [Real.pi_ne_zero, hA.ne']
  ring

/-- Exact peak height of the Wigner semicircle saddle at `h = 0`. -/
theorem dkWignerDensity_zero {A : ℝ} (hA : 0 < A) :
    dkWignerDensity A 0 = Real.sqrt A / Real.pi := by
  rw [dkWignerDensity_eq_sqrt hA, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq (dkRadius_pos hA).le, dkRadius]
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  field_simp [Real.pi_ne_zero, hs.ne']
  linarith [hsq]

/-- Global upper bound `dkWignerDensity A h ≤ √A / π`. -/
theorem dkWignerDensity_le {A : ℝ} (hA : 0 < A) (h : ℝ) :
    dkWignerDensity A h ≤ Real.sqrt A / Real.pi := by
  rw [← dkWignerDensity_zero hA, dkWignerDensity_eq_sqrt hA, dkWignerDensity_eq_sqrt hA,
    zero_pow two_ne_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  linarith [sq_nonneg h]

/-- `dkWignerDensity A` is an unconstrained probability density for every `A > 0`. -/
theorem dkWignerDensity_probDensity {A : ℝ} (hA : 0 < A) :
    DKProbDensity (dkWignerDensity A) :=
  ⟨dkWignerDensity_csb hA, dkWignerDensity_nonneg hA, integral_dkWignerDensity hA⟩

/-- Exact Pauli-exclusion threshold: the Wigner semicircle saddle satisfies the
    Young-tableaux density cap `ρ ≤ 1` if and only if `A ≤ π²`. -/
theorem dkWignerDensity_admissible_iff {A : ℝ} (hA : 0 < A) :
    DKAdmissibleDensity (dkWignerDensity A) ↔ A ≤ Real.pi ^ 2 := by
  constructor
  · intro hadm
    have h0 : Real.sqrt A / Real.pi ≤ 1 := by
      rw [← dkWignerDensity_zero hA]; exact hadm.le_one 0
    have hle : Real.sqrt A ≤ Real.pi := by
      rwa [div_le_one Real.pi_pos] at h0
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg A) hle 2
    rwa [Real.sq_sqrt hA.le] at hsq
  · intro hApi
    refine ⟨dkWignerDensity_probDensity hA, fun h => ?_⟩
    have hle : Real.sqrt A ≤ Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]; exact Real.sqrt_le_sqrt hApi
    exact (dkWignerDensity_le hA h).trans ((div_le_one Real.pi_pos).mpr hle)

/-! ### Section 2: Exact Closed-Form Logarithmic Potential and Free Energy -/

/-- Exact rescaling identity relating `dkLogPotential (dkWignerDensity A)` to
    `wignerLogPotential`. -/
theorem dkLogPotential_dkWignerDensity {A : ℝ} (hA : 0 < A) (x : ℝ) :
    dkLogPotential (dkWignerDensity A) x =
      Real.log (dkRadius A) + wignerLogPotential (x / dkRadius A) := by
  let R : ℝ := dkRadius A
  have hR : 0 < R := dkRadius_pos hA
  rw [dkLogPotential, integral_mul_dkWignerDensity hA (fun y => Real.log |x - y|)]
  have hae : ∀ᵐ u ∂volume, u ≠ x / R := by
    rw [ae_iff]; simp only [not_not]; exact measure_singleton (x / R)
  have hcongr : (∫ u in (-1 : ℝ)..1, Real.log |x - R * u| * Real.sqrt (1 - u ^ 2)) =
      ∫ u in (-1 : ℝ)..1, (Real.log R * Real.sqrt (1 - u ^ 2) +
        Real.log |x / R - u| * Real.sqrt (1 - u ^ 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with u hu _
    have hne : |x / R - u| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
    have hfac : |x - R * u| = R * |x / R - u| := by
      have : x - R * u = R * (x / R - u) := by field_simp [hR.ne']
      rw [this, abs_mul, abs_of_pos hR]
    rw [hfac, Real.log_mul hR.ne' hne]; ring
  rw [hcongr]
  have hsqrt_cont : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ 2)) := by fun_prop
  have hi1 : IntervalIntegrable (fun u : ℝ => Real.log R * Real.sqrt (1 - u ^ 2)) volume (-1) 1 :=
    (continuous_const.mul hsqrt_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ => Real.log |x / R - u| * Real.sqrt (1 - u ^ 2))
      volume (-1) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ => Real.log |x / R - u|) volume (-1) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ => Real.log (x / R - u)) volume (-1) 1 := by
        have h1 := (intervalIntegral.intervalIntegrable_log' (a := x / R - 1)
          (b := x / R - (-1))).comp_sub_left (x / R)
        simpa [sub_sub_cancel] using h1.symm
      simpa [Real.log_abs] using h0
    exact hlog.mul_continuousOn hsqrt_cont.continuousOn
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    GrossWittenWadia.integral_sqrt_one_sub_sq, mul_add]
  have hfirst : (2 / Real.pi) * (Real.log R * (Real.pi / 2)) = Real.log R := by
    field_simp [Real.pi_ne_zero]
  rw [hfirst]; rfl

private lemma dkRadius_log_and_sq {A : ℝ} (hA : 0 < A) (x : ℝ) :
    Real.log (dkRadius A) = Real.log 2 - (1 / 2 : ℝ) * Real.log A ∧
    (x / dkRadius A) ^ 2 = (A / 4) * x ^ 2 :=
  ⟨by rw [dkRadius, Real.log_div two_ne_zero (Real.sqrt_pos.mpr hA).ne', Real.log_sqrt hA.le]; ring,
   by rw [div_pow, dkRadius_sq hA]; field_simp [hA.ne']⟩

/-- Closed-form logarithmic potential inside the Wigner support `|x| ≤ dkRadius A`. -/
theorem dkLogPotential_dkWignerDensity_eq_of_abs_le {A x : ℝ} (hA : 0 < A)
    (hx : |x| ≤ dkRadius A) :
    dkLogPotential (dkWignerDensity A) x =
      (A / 4) * x ^ 2 - 1 / 2 - (1 / 2 : ℝ) * Real.log A := by
  have hR := dkRadius_pos hA
  have hdiv : |x / dkRadius A| ≤ 1 := by rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr hx
  rw [dkLogPotential_dkWignerDensity hA x, wignerLogPotential_eq_of_abs_le_one hdiv,
    (dkRadius_log_and_sq hA x).1, (dkRadius_log_and_sq hA x).2]; ring

/-- Closed-form logarithmic potential outside the Wigner support `|x| ≥ dkRadius A`. -/
theorem dkLogPotential_dkWignerDensity_eq_of_abs_ge {A x : ℝ} (hA : 0 < A)
    (hx : dkRadius A ≤ |x|) :
    dkLogPotential (dkWignerDensity A) x =
      (A / 4) * x ^ 2 - 1 / 2 - (1 / 2 : ℝ) * Real.log A - wignerExcess (|x| / dkRadius A) := by
  have hR := dkRadius_pos hA
  have hdiv : 1 ≤ |x / dkRadius A| := by rw [abs_div, abs_of_pos hR]; exact (one_le_div hR).mpr hx
  rw [dkLogPotential_dkWignerDensity hA x, wignerLogPotential_eq_of_abs_ge_one hdiv,
    (dkRadius_log_and_sq hA x).1, (dkRadius_log_and_sq hA x).2, abs_div, abs_of_pos hR]; ring

/-- Exact free energy of the Wigner semicircle saddle: `-3/4 - (1/2) log A`. -/
theorem dkEnergy_dkWignerDensity {A : ℝ} (hA : 0 < A) :
    dkEnergy A (dkWignerDensity A) = dkFreeEnergyWeak A := by
  have hcsb := dkWignerDensity_csb hA
  have hlogE : dkLogEnergy (dkWignerDensity A) = -(1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log A := by
    rw [dkLogEnergy, dkCrossLogEnergy]
    have hpt : (fun x : ℝ => dkWignerDensity A x * dkLogPotential (dkWignerDensity A) x) =
        fun x => (A / 4) * (x ^ 2 * dkWignerDensity A x) -
          (1 / 2 + (1 / 2 : ℝ) * Real.log A) * dkWignerDensity A x := funext fun x => by
      by_cases hx : |x| ≤ dkRadius A
      · rw [dkLogPotential_dkWignerDensity_eq_of_abs_le hA hx]; ring
      · rw [dkWignerDensity_eq_zero_of_gt (lt_of_not_ge hx)]; ring
    rw [hpt, integral_sub ((hcsb.mul_continuous (continuous_pow 2)).integrable.const_mul (A / 4))
      (hcsb.integrable.const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_mul_dkWignerDensity hA, integral_dkWignerDensity hA]
    field_simp [hA.ne']; ring
  rw [dkEnergy, integral_sq_mul_dkWignerDensity hA, hlogE, dkFreeEnergyWeak]
  field_simp [hA.ne']; ring

/-! ### Section 3: Exact Variational Optimality and Supercritical Gap -/

private lemma dkSaddlePotential_eq_const_of_abs_le {A x : ℝ} (hA : 0 < A)
    (hx : |x| ≤ dkRadius A) : dkSaddlePotential A x = dkSaddleConst A := by
  rw [dkSaddlePotential, dkLogPotential_dkWignerDensity_eq_of_abs_le hA hx, dkSaddleConst]; ring

private lemma dkSaddlePotential_eq_const_sub_excess {A : ℝ} (hA : 0 < A) (x : ℝ) :
    dkSaddlePotential A x = dkSaddleConst A - 2 * wignerExcess (max 1 (|x| / dkRadius A)) := by
  have hR := dkRadius_pos hA
  by_cases hx : |x| ≤ dkRadius A
  · rw [dkSaddlePotential_eq_const_of_abs_le hA hx, max_eq_left ((div_le_one hR).mpr hx), wignerExcess]; simp
  · have hge := (lt_of_not_ge hx).le
    rw [max_eq_right ((one_le_div hR).mpr hge), dkSaddlePotential,
      dkLogPotential_dkWignerDensity_eq_of_abs_ge hA hge, dkSaddleConst]; ring

private lemma dkSaddlePotential_le_const {A : ℝ} (hA : 0 < A) (x : ℝ) :
    dkSaddlePotential A x ≤ dkSaddleConst A := by
  rw [dkSaddlePotential_eq_const_sub_excess hA x]
  rcases eq_or_lt_of_le (le_max_left (1 : ℝ) (|x| / dkRadius A)) with h1 | hgt
  · rw [← h1, wignerExcess]; simp
  · linarith [wignerExcess_pos hgt]

private lemma continuous_dkSaddlePotential {A : ℝ} (hA : 0 < A) : Continuous (dkSaddlePotential A) := by
  rw [funext (dkSaddlePotential_eq_const_sub_excess hA)]
  let y : ℝ → ℝ := fun x => max 1 (|x| / dkRadius A)
  have hy : Continuous y := by fun_prop
  have hlog : Continuous (fun x => Real.log (y x + Real.sqrt (y x ^ 2 - 1))) :=
    Continuous.log (by fun_prop) fun x => by
      linarith [le_max_left (1 : ℝ) (|x| / dkRadius A), Real.sqrt_nonneg (y x ^ 2 - 1)]
  exact continuous_const.sub (continuous_const.mul ((by fun_prop : Continuous fun x =>
    y x * Real.sqrt (y x ^ 2 - 1)).sub hlog))

private lemma dkEnergy_sub_wigner {A : ℝ} (hA : 0 < A) {ρ : ℝ → ℝ} (hρ : DKProbDensity ρ) :
    dkEnergy A ρ - dkFreeEnergyWeak A =
      (∫ h : ℝ, ρ h * (dkSaddlePotential A h - dkSaddleConst A)) +
        dkLogEnergy (fun h => ρ h - dkWignerDensity A h) := by
  let ρ₀ := dkWignerDensity A
  have hρ₀ := dkWignerDensity_probDensity hA
  have hdiff_csb := hρ.csb.sub hρ₀.csb
  have hU_cont := continuous_dkSaddlePotential hA
  have hpot_cont : Continuous (dkLogPotential ρ₀) := by
    rw [show dkLogPotential ρ₀ = fun x => (1 / 2 : ℝ) * (dkSaddlePotential A x + (A / 2) * x ^ 2) from
      funext fun x => by rw [dkSaddlePotential]; ring]
    fun_prop
  have hquad : (∫ h : ℝ, h ^ 2 * ρ h) - (∫ h : ℝ, h ^ 2 * ρ₀ h) = ∫ h : ℝ, h ^ 2 * (ρ h - ρ₀ h) := by
    rw [← integral_sub (hρ.csb.mul_continuous (continuous_pow 2)).integrable
      (hρ₀.csb.mul_continuous (continuous_pow 2)).integrable]
    congr 1; funext h; ring
  have hlin : -(A / 2) * (∫ h : ℝ, h ^ 2 * (ρ h - ρ₀ h)) +
      2 * dkCrossLogEnergy (fun h => ρ h - ρ₀ h) ρ₀ =
      ∫ h : ℝ, ρ h * (dkSaddlePotential A h - dkSaddleConst A) := by
    rw [dkCrossLogEnergy, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hdiff_csb.mul_continuous (continuous_pow 2)).integrable.const_mul _)
        (((hdiff_csb.mul_continuous hpot_cont).integrable.const_mul 2).congr (ae_of_all _ fun _ => by ring))]
    have hmerge : (fun h : ℝ => -(A / 2) * (h ^ 2 * (ρ h - ρ₀ h)) +
        2 * ((ρ h - ρ₀ h) * dkLogPotential ρ₀ h)) = fun h => (ρ h - ρ₀ h) * dkSaddlePotential A h :=
      funext fun h => by rw [dkSaddlePotential]; ring
    have hsubC : ∫ h : ℝ, (ρ h - ρ₀ h) * dkSaddleConst A = 0 := by
      rw [integral_mul_const, integral_sub hρ.csb.integrable hρ₀.csb.integrable,
        hρ.integral_eq_one, hρ₀.integral_eq_one, sub_self, zero_mul]
    rw [hmerge, ← sub_zero (∫ h : ℝ, (ρ h - ρ₀ h) * dkSaddlePotential A h), ← hsubC,
      ← integral_sub ((hdiff_csb.mul_continuous hU_cont).integrable.congr (ae_of_all _ fun _ => mul_comm _ _))
        (hdiff_csb.integrable.mul_const _)]
    congr 1; funext h
    by_cases hx : |h| ≤ dkRadius A
    · rw [dkSaddlePotential_eq_const_of_abs_le hA hx]; ring
    · rw [dkWignerDensity_eq_zero_of_gt (lt_of_not_ge hx)]; ring
  rw [← dkEnergy_dkWignerDensity hA,
    show dkEnergy A ρ - dkEnergy A ρ₀ = -(A / 2) * ((∫ h : ℝ, h ^ 2 * ρ h) - (∫ h : ℝ, h ^ 2 * ρ₀ h)) +
      (dkLogEnergy ρ - dkLogEnergy ρ₀) by rw [dkEnergy, dkEnergy]; ring,
    hquad, dkLogEnergy_sub_expansion hρ.csb hρ₀.csb, ← add_assoc, hlin]

/-- Unconstrained variational maximizer theorem for ALL `A > 0`:
    over all compactly supported bounded probability densities `ρ`,
    `dkEnergy A ρ ≤ dkFreeEnergyWeak A`, with equality iff `ρ = dkWignerDensity A` a.e. -/
theorem dk_unconstrained_maximizer {A : ℝ} (hA : 0 < A) {ρ : ℝ → ℝ} (hρ : DKProbDensity ρ) :
    dkEnergy A ρ ≤ dkFreeEnergyWeak A ∧
      (dkEnergy A ρ = dkFreeEnergyWeak A ↔ ρ =ᵐ[volume] dkWignerDensity A) := by
  let ρ₀ := dkWignerDensity A
  have hρ₀ := dkWignerDensity_probDensity hA
  have hdiff_csb := hρ.csb.sub hρ₀.csb
  have hmean0 : ∫ h : ℝ, (ρ h - ρ₀ h) = 0 := by
    rw [integral_sub hρ.csb.integrable hρ₀.csb.integrable, hρ.integral_eq_one, hρ₀.integral_eq_one, sub_self]
  have hexp := dkEnergy_sub_wigner hA hρ
  have hfirst_nonpos : (∫ h : ℝ, ρ h * (dkSaddlePotential A h - dkSaddleConst A)) ≤ 0 :=
    integral_nonpos fun h =>
      mul_nonpos_of_nonneg_of_nonpos (hρ.nonneg h) (sub_nonpos.mpr (dkSaddlePotential_le_const hA h))
  have hsec_nonpos := dkLogEnergy_nonpos hdiff_csb hmean0
  refine ⟨by linarith, ⟨fun heq => ((dkLogEnergy_eq_zero_iff hdiff_csb hmean0).mp (by linarith)).mono
    fun _ hh => sub_eq_zero.mp hh, fun hae => ?_⟩⟩
  rw [dkEnergy, integral_congr_ae (hae.mono fun _ hh => by rw [hh]),
    dkLogEnergy_congr_ae hρ.csb hρ₀.csb hae, ← dkEnergy, dkEnergy_dkWignerDensity hA]

/-- Exact small-area variational maximizer theorem on `(0, π²]`:
    for every `0 < A ≤ π²` and every admissible density `ρ`,
    `dkEnergy A ρ ≤ dkFreeEnergyWeak A`, with equality iff `ρ = dkWignerDensity A` a.e. -/
theorem dk_small_area_unique_maximizer {A : ℝ} (hA0 : 0 < A) (_hApi : A ≤ Real.pi ^ 2)
    {ρ : ℝ → ℝ} (hρ : DKAdmissibleDensity ρ) :
    dkEnergy A ρ ≤ dkFreeEnergyWeak A ∧
      (dkEnergy A ρ = dkFreeEnergyWeak A ↔ ρ =ᵐ[volume] dkWignerDensity A) :=
  dk_unconstrained_maximizer hA0 hρ.toDKProbDensity

/-- Quantitative uniform supercritical phase-transition gap: for every `A > π²`,
    there exists `ε > 0` (independent of `ρ`) such that every admissible density `ρ`
    satisfies `dkEnergy A ρ ≤ dkFreeEnergyWeak A - ε`. -/
theorem dk_supercritical_uniform_gap {A : ℝ} (hA : Real.pi ^ 2 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, DKAdmissibleDensity ρ →
      dkEnergy A ρ ≤ dkFreeEnergyWeak A - ε := by
  have hA0 : 0 < A := lt_trans (sq_pos_of_pos Real.pi_pos) hA
  have hpeak : 1 < dkWignerDensity A 0 := by
    rw [dkWignerDensity_zero hA0, one_lt_div Real.pi_pos, ← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hA
  let η : ℝ := (dkWignerDensity A 0 - 1) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_dkWignerDensity hA0).continuousAt.eventually
      (Ioi_mem_nhds (by dsimp only [η]; linarith : 1 + η < dkWignerDensity A 0)))
  let g : ℝ → ℝ := fun x => (max (r ^ 2 - x ^ 2) 0) ^ 2
  let g' : ℝ → ℝ := fun x => -4 * x * max (r ^ 2 - x ^ 2) 0
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun _ => sq_nonneg _
  have hg'_cont : Continuous g' := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hg_supp : ∀ x : ℝ, r ≤ |x| → g x = 0 ∧ g' x = 0 := fun x hx => by
    have hsq : r ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hr_pos.le hx 2
    simp [g, g', max_eq_right (by linarith : r ^ 2 - x ^ 2 ≤ 0)]
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    rcases lt_trichotomy |x| r with hlt | heq | hgt
    · have hev : g =ᶠ[𝓝 x] fun t => (r ^ 2 - t ^ 2) ^ 2 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with t ht
        have hsq : t ^ 2 < r ^ 2 := by rw [← sq_abs t]; exact pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
        simp [g, max_eq_left (by linarith : 0 ≤ r ^ 2 - t ^ 2)]
      have hsqx : x ^ 2 < r ^ 2 := by rw [← sq_abs x]; exact pow_lt_pow_left₀ hlt (abs_nonneg x) two_ne_zero
      have hi : HasDerivAt (fun t : ℝ => r ^ 2 - t ^ 2) (0 - 2 * x) x :=
        (hasDerivAt_const x (r ^ 2)).sub (by simpa using hasDerivAt_pow 2 x)
      rw [show g' x = -4 * x * (r ^ 2 - x ^ 2) by simp [g', max_eq_left (by linarith : 0 ≤ r ^ 2 - x ^ 2)]]
      exact ((hi.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · rw [(hg_supp x heq.ge).2, hasDerivAt_iff_isLittleO]
      simp only [(hg_supp x heq.ge).1, sub_zero, smul_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds x (lt_min hr_pos (by positivity : 0 < c / (9 * r ^ 2 + 1)))]
        with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have htx_r : |t - x| < r := lt_of_lt_of_le ht (min_le_left _ _)
      have htx_c : |t - x| < c / (9 * r ^ 2 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg t)]
      by_cases htr : |t| ≤ r
      · have hsum : |t + x| ≤ 3 * r := by
          have := abs_add_le (t - x) (2 * x)
          rw [show (t - x) + 2 * x = t + x by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          linarith [heq]
        have hdiff : |r ^ 2 - t ^ 2| ≤ 3 * r * |t - x| := by
          have hrx : r ^ 2 = x ^ 2 := by rw [← sq_abs x, heq]
          rw [hrx, show x ^ 2 - t ^ 2 = -(t - x) * (t + x) by ring, abs_mul, abs_neg]
          nlinarith [abs_nonneg (t - x)]
        have hg_le : g t ≤ 9 * r ^ 2 * |t - x| ^ 2 := by
          have hsq : 0 ≤ r ^ 2 - t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
          dsimp only [g]; rw [max_eq_left hsq, ← sq_abs (r ^ 2 - t ^ 2)]
          have hpow := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          linarith [show (3 * r * |t - x|) ^ 2 = 9 * r ^ 2 * |t - x| ^ 2 by ring]
        have h1 : |t - x| * (9 * r ^ 2 + 1) < c := (lt_div_iff₀ (by positivity)).mp htx_c
        nlinarith [abs_nonneg (t - x)]
      · rw [(hg_supp t (lt_of_not_ge htr).le).1]; exact mul_nonneg hc.le (abs_nonneg _)
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with t ht
        exact (hg_supp t ht.le).1
      rw [(hg_supp x hgt.le).2]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  have hg_csb := CompactlySupportedBounded.of_continuous hg_cont hr_pos fun x hx => (hg_supp x hx.le).1
  have hg2_csb : CompactlySupportedBounded (fun x => g x ^ 2) :=
    CompactlySupportedBounded.of_continuous (hg_cont.pow 2) hr_pos fun x hx => by
      rw [(hg_supp x hx.le).1, zero_pow two_ne_zero]
  have hIg_pos : 0 < ∫ x : ℝ, g x := by
    have hlow : (0 : ℝ) < r * (3 * r ^ 2 / 4) ^ 2 := by positivity
    have hset : ∫ _ in Icc (-(r / 2)) (r / 2), (3 * r ^ 2 / 4) ^ 2 ≤ ∫ x in Icc (-(r / 2)) (r / 2), g x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hg_csb.integrable.integrableOn measurableSet_Icc fun x hx => ?_
      have hx2 : x ^ 2 ≤ r ^ 2 / 4 := by nlinarith [hx.1, hx.2]
      dsimp only [g]; rw [max_eq_left (by nlinarith : 0 ≤ r ^ 2 - x ^ 2)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hvol : ∫ _ in Icc (-(r / 2)) (r / 2), (3 * r ^ 2 / 4) ^ 2 = r * (3 * r ^ 2 / 4) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    linarith [setIntegral_le_integral (s := Icc (-(r / 2)) (r / 2))
      hg_csb.integrable (ae_of_all _ hg_nonneg)]
  have hEg_pos : 0 < 2 * (∫ x : ℝ, g x ^ 2) + ∫ x : ℝ, g' x ^ 2 := by
    by_contra hle; push Not at hle
    have hg2_eq : ∫ x : ℝ, g x ^ 2 = 0 := by
      have h1 : 0 ≤ ∫ x : ℝ, g x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ ∫ x : ℝ, g' x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hg2_csb.integrable).mp hg2_eq
    linarith [integral_eq_zero_of_ae (hae.mono fun x hx => sq_eq_zero_iff.mp hx)]
  let ε : ℝ := (2 * Real.pi * (η * ∫ x : ℝ, g x) ^ 2) /
    (2 * (∫ x : ℝ, g x ^ 2) + ∫ x : ℝ, g' x ^ 2)
  refine ⟨ε, by positivity, fun ρ hρ => ?_⟩
  let ρ₀ := dkWignerDensity A
  have hρ₀ := dkWignerDensity_probDensity hA0
  have hδ_csb : CompactlySupportedBounded (fun x => ρ₀ x - ρ x) := hρ₀.csb.sub hρ.csb
  have hδ0 : ∫ x : ℝ, (ρ₀ x - ρ x) = 0 := by
    rw [integral_sub hρ₀.csb.integrable hρ.csb.integrable,
      hρ₀.integral_eq_one, hρ.integral_eq_one, sub_self]
  have htest : η * ∫ x : ℝ, g x ≤ ∫ x : ℝ, (ρ₀ x - ρ x) * g x := by
    rw [← integral_const_mul]
    refine integral_mono (hg_csb.integrable.const_mul η)
      ((hδ_csb.mul_continuous hg_cont).integrable.congr (ae_of_all _ fun _ => mul_comm _ _)) fun x => ?_
    by_cases hxr : |x| < r
    · have hgt : 1 + η < ρ₀ x := hr (by simpa [Real.dist_eq] using hxr)
      exact mul_le_mul_of_nonneg_right (by linarith [hρ.le_one x]) (hg_nonneg x)
    · rw [(hg_supp x (le_of_not_gt hxr)).1, mul_zero, mul_zero]
  have hε_le : ε ≤ -dkLogEnergy (fun x => ρ₀ x - ρ x) := by
    have hsq : (η * ∫ x : ℝ, g x) ^ 2 ≤ (∫ x : ℝ, (ρ₀ x - ρ x) * g x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htest 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hEg_pos.le).trans
      (dkLogEnergy_le_neg_sq_div hr_pos hg_deriv hg'_cont hg_supp hδ_csb hδ0)
  have hsymm : dkLogEnergy (fun x => ρ x - ρ₀ x) = dkLogEnergy (fun x => ρ₀ x - ρ x) := by
    have hpot : ∀ x : ℝ, dkLogPotential (fun y => ρ y - ρ₀ y) x =
        -dkLogPotential (fun y => ρ₀ y - ρ y) x := fun x => by
      rw [dkLogPotential, dkLogPotential, ← integral_neg]; congr 1; funext y; ring
    rw [dkLogEnergy, dkCrossLogEnergy, dkLogEnergy, dkCrossLogEnergy]
    congr 1; funext x; rw [hpot x]; ring
  have hfirst_nonpos : (∫ h : ℝ, ρ h * (dkSaddlePotential A h - dkSaddleConst A)) ≤ 0 :=
    integral_nonpos fun h =>
      mul_nonpos_of_nonneg_of_nonpos (hρ.nonneg h) (sub_nonpos.mpr (dkSaddlePotential_le_const hA0 h))
  linarith [dkEnergy_sub_wigner hA0 hρ.toDKProbDensity]

/-- Supercritical strict drop: for every `A > π²`, every admissible density `ρ`
    has energy strictly below the Wigner semicircle value `dkFreeEnergyWeak A`. -/
theorem dk_supercritical_strict_drop {A : ℝ} (hA : Real.pi ^ 2 < A) {ρ : ℝ → ℝ}
    (hρ : DKAdmissibleDensity ρ) : dkEnergy A ρ < dkFreeEnergyWeak A := by
  obtain ⟨ε, hε, hgap⟩ := dk_supercritical_uniform_gap hA
  linarith [hgap ρ hρ]

/-! ### Section 4: Exact Evaluation of the Saturated Box Density `1_{[-1/2, 1/2]}` -/

lemma dkBoxDensity_csb : CompactlySupportedBounded dkBoxDensity := by
  have heq : dkBoxDensity = (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ)) :=
    funext fun h => by simp [dkBoxDensity, indicator, abs_le]
  exact ⟨heq ▸ aestronglyMeasurable_const.indicator measurableSet_Icc,
    ⟨1 / 2, by norm_num, fun h hh => by rw [dkBoxDensity, if_neg (not_le.mpr hh)]⟩,
    ⟨1, zero_le_one, fun h => by unfold dkBoxDensity; split_ifs <;> norm_num⟩⟩

/-- The saturated box density `1_{[-1/2, 1/2]}` is admissible for every area `A > 0`. -/
theorem dkBoxDensity_admissible : DKAdmissibleDensity dkBoxDensity := by
  refine ⟨⟨dkBoxDensity_csb, fun h => by unfold dkBoxDensity; split_ifs <;> norm_num, ?_⟩,
    fun h => by unfold dkBoxDensity; split_ifs <;> norm_num⟩
  rw [integral_eq_setIntegral_Ioo_of_support (fun h hh => by rw [dkBoxDensity, if_neg (not_le.mpr hh)]),
    setIntegral_congr_fun measurableSet_Ioo fun h hh => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hh.1.le, hh.2.le⟩)],
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- Exact second moment of the box density: `∫ h^2 * dkBoxDensity h = 1 / 12`. -/
theorem integral_sq_mul_dkBoxDensity : ∫ h : ℝ, h ^ 2 * dkBoxDensity h = 1 / 12 := by
  rw [integral_eq_setIntegral_Ioo_of_support (fun h hh => by rw [dkBoxDensity, if_neg (not_le.mpr hh), mul_zero]),
    setIntegral_congr_fun measurableSet_Ioo fun h hh => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hh.1.le, hh.2.le⟩), mul_one],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  norm_num

/-- Exact logarithmic potential of `dkBoxDensity` everywhere on `ℝ`. -/
theorem dkLogPotential_dkBoxDensity (x : ℝ) :
    dkLogPotential dkBoxDensity x =
      (1 / 2 - x) * Real.log (1 / 2 - x) + (1 / 2 + x) * Real.log (1 / 2 + x) - 1 := by
  rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (fun y hy => by
      rw [dkBoxDensity, if_neg (not_le.mpr hy), mul_zero]),
    setIntegral_congr_fun measurableSet_Ioo fun y hy => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hy.1.le, hy.2.le⟩), mul_one, Real.log_abs],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_sub_left Real.log x, integral_log]
  rw [show x - 1 / 2 = -(1 / 2 - x) by ring, show x - -(1 / 2) = 1 / 2 + x by ring,
    Real.log_neg_eq_log]; ring

/-- Exact logarithmic self-energy of the box density: `dkLogEnergy dkBoxDensity = -3 / 2`. -/
theorem dkLogEnergy_dkBoxDensity : dkLogEnergy dkBoxDensity = -(3 / 2 : ℝ) := by
  rw [dkLogEnergy, dkCrossLogEnergy,
    integral_eq_setIntegral_Ioo_of_support (fun x hx => by rw [dkBoxDensity, if_neg (not_le.mpr hx), zero_mul]),
    setIntegral_congr_fun measurableSet_Ioo fun x hx => by
      rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hx.1.le, hx.2.le⟩), one_mul, dkLogPotential_dkBoxDensity x],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have hi1 : IntervalIntegrable (fun x : ℝ => (1 / 2 - x) * Real.log (1 / 2 - x)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => (1 / 2 + x) * Real.log (1 / 2 + x)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul]
  have hmul_log : ∫ u in (0 : ℝ)..1, u * Real.log u = -(1 / 4 : ℝ) := by
    have hcont : ContinuousOn (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 * Real.log u - u ^ 2 / 4) (Icc 0 1) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      rw [show (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2 * Real.log u) = fun u => (1 / 2 : ℝ) * u * (u * Real.log u)
        from funext fun _ => by ring]
      exact ((continuous_const.mul continuous_id).mul Real.continuous_mul_log).continuousOn
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * Real.log t - t ^ 2 / 4) (u * Real.log u) u := fun u hu => by
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) u u :=
        ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      refine ((h1.mul (Real.hasDerivAt_log hu.1.ne')).sub
        ((hasDerivAt_pow 2 u).div_const 4)).congr_deriv ?_
      field_simp [hu.1.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      hcont hderiv (Real.continuous_mul_log.intervalIntegrable _ _)]; simp
  rw [intervalIntegral.integral_comp_sub_left (fun u => u * Real.log u) (1 / 2 : ℝ),
    intervalIntegral.integral_comp_add_left (fun u => u * Real.log u) (1 / 2 : ℝ)]
  norm_num [hmul_log]

/-- Exact Douglas–Kazakov energy of the saturated box density: `-A / 24 - 3 / 2`. -/
theorem dkEnergy_dkBoxDensity (A : ℝ) : dkEnergy A dkBoxDensity = -(A / 24) - 3 / 2 := by
  rw [dkEnergy, integral_sq_mul_dkBoxDensity, dkLogEnergy_dkBoxDensity]; ring

end EverythingIsALie.YangMills2D
