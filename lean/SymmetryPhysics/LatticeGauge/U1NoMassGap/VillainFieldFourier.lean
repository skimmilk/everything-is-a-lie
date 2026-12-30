/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.VillainFieldStrength
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Absolutely Convergent Fourier Expansion of the Villain Field-Strength Observable `E_β`

Establishes the exact Fourier series of the smooth `2π`-periodic odd Villain field-strength
observable `villainFieldStrengthU1 β : U1 → ℝ` for every `β > 0`:

1. `villainFieldFourierCoeff β m` obeys `c_0 = 0`, `c_{-m} = -c_m`, and `star c_m = -c_m`.
2. `summable_norm_villainFieldFourierCoeff`: two integrations by parts on `[0, 2π]` yield
   `‖c_m(β)‖ ≤ C(β) / m²` (`m ≠ 0`), hence `Summable (fun m => ‖c_m(β)‖)`.
3. `hasSum_villainFieldStrengthU1_fourier`: pointwise (and uniform) convergence
   `HasSum (fun m => c_m(β) * u1Char m u) (villainFieldStrengthU1 β u : ℂ)` for every `u : U1`,
   placing `E_p` in the uniform `ℓ¹`-closure of the local Wilson-loop `*-algebra` `U1LocalObs`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Deconfinement SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Exponential Weighted Conditional-Variance Bound -/

/-- Exponentially small upper bound for `villainCondVar β θ * villainWeight β θ` valid for
every `β ≥ 1` and every `θ : ℝ`. -/
def condVarWeightBound (β : ℝ) : ℝ :=
  80 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β)

lemma condVarWeightBound_pos (β : ℝ) : 0 < condVarWeightBound β := by
  unfold condVarWeightBound; positivity

/-- **Uniform Exponentially Small Weighted Conditional Variance Bound:**
For EVERY `β ≥ 1` and EVERY `θ : ℝ`,
`villainCondVar β θ * villainWeight β θ ≤ 80 * π² * exp(-(π² / 4) * β)`. -/
theorem villainCondVar_mul_weight_le {β : ℝ} (hβ : 1 ≤ β) (θ : ℝ) :
    villainCondVar β θ * villainWeight β θ ≤ condVarWeightBound β := by
  have hβPos : 0 < β := by linarith
  have hBase : ∀ t : ℝ, |t| ≤ Real.pi → villainCondVar β t * villainWeight β t ≤ condVarWeightBound β := fun t ht => by
    have hvPos := villainWeight_pos hβPos t
    have hS0 := summable_villainWeight hβPos t
    have hS1 : Summable (fun n : ℤ => (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
      (summable_villain_moment hβPos t 1).of_norm_bounded fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
    have hS2 : Summable (fun n : ℤ => (t - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
      (summable_villain_moment hβPos t 2).congr fun n => by rw [sq_abs]
    have hVarLe : villainCondVar β t * villainWeight β t ≤
        ∑' n : ℤ, (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by
      have hExpand : (∑' n : ℤ, (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
          (∑' n : ℤ, (t - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) -
          2 * t * (∑' n : ℤ, (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) +
          t ^ 2 * villainWeight β t := by
        have hEq : (fun n : ℤ => (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
            fun n : ℤ => ((t - 2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) -
              (2 * t) * ((t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2))) +
              t ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := funext fun _ => by ring
        rw [hEq, (hS2.sub (hS1.mul_left (2 * t))).tsum_add (hS0.mul_left (t ^ 2)),
          hS2.tsum_sub (hS1.mul_left (2 * t)), tsum_mul_left, tsum_mul_left]; rfl
      have hMean : (∑' n : ℤ, (t - 2 * Real.pi * (n : ℝ)) * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) =
          villainFieldStrength β t * villainWeight β t :=
        ((eq_div_iff hvPos.ne').mp (villainFieldStrength_eq_expect hβPos t)).symm
      rw [hMean] at hExpand
      unfold villainCondVar
      rw [sub_mul, div_mul_cancel₀ _ hvPos.ne']
      have hSq : 0 ≤ (t - villainFieldStrength β t) ^ 2 * villainWeight β t := by positivity
      linarith
    have hPi4 : (9 / 4 : ℝ) ≤ Real.pi ^ 2 / 4 := by have := Real.pi_gt_three; nlinarith
    have hEach : ∀ n : ℤ,
        (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) ≤
        16 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) *
          Real.exp (-(2 * (n : ℝ) ^ 2)) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp; positivity
      · have hnAbs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs (n : ℝ)]; nlinarith
        have hDist : Real.pi * |(n : ℝ)| ≤ |t - 2 * Real.pi * (n : ℝ)| := by
          have h1 : 2 * Real.pi * |(n : ℝ)| - |t| ≤ |t - 2 * Real.pi * (n : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (2 * Real.pi * (n : ℝ)) t
            rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this; linarith
          nlinarith [Real.pi_pos]
        have hSq : Real.pi ^ 2 * (n : ℝ) ^ 2 ≤ (t - 2 * Real.pi * (n : ℝ)) ^ 2 := by
          rw [← sq_abs (t - 2 * Real.pi * (n : ℝ)), ← sq_abs (n : ℝ), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hDist 2
        have hExpLe : Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / 4) * β) * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hComb : β + (n : ℝ) ^ 2 ≤ 2 * β * (n : ℝ) ^ 2 := by nlinarith
          have hPi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
          nlinarith
        have hnDom : (n : ℝ) ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2) ≤
            4 * Real.exp (-(2 * (n : ℝ) ^ 2)) := by
          have h1 : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * (n : ℝ) ^ 2) := by
            linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * (n : ℝ) ^ 2)]
          calc (n : ℝ) ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2)
              ≤ (4 * Real.exp ((1 / 4 : ℝ) * (n : ℝ) ^ 2)) * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = 4 * Real.exp (((1 / 4 : ℝ) - Real.pi ^ 2 / 4) * (n : ℝ) ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 4 * Real.exp (-(2 * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)])) (by norm_num)
        calc (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)
            = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := by ring
          _ ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 *
                (Real.exp (-(Real.pi ^ 2 / 4) * β) * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hExpLe (by positivity)
          _ = 4 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) *
                ((n : ℝ) ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2)) := by ring
          _ ≤ 4 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) * (4 * Real.exp (-(2 * (n : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hnDom (by positivity)
          _ = _ := by ring
    have hSum2 : (∑' n : ℤ, Real.exp (-(2 * (n : ℝ) ^ 2))) ≤ 5 := by
      have hS := summable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      have hNZ := tsum_exp_neg_mul_sq_ne_zero_le (c := 2) le_rfl
      have hSplitZ : (∑' n : ℤ, Real.exp (-(2 * (n : ℝ) ^ 2))) =
          Real.exp (-(2 * ((0 : ℤ) : ℝ) ^ 2)) + ∑' m : {m : ℤ // m ≠ 0}, Real.exp (-(2 * (m.1 : ℝ) ^ 2)) := by
        rw [hS.tsum_eq_add_tsum_ite (0 : ℤ)]
        congr 1
        rw [show (fun x : ℤ => if x = 0 then (0 : ℝ) else Real.exp (-(2 * (x : ℝ) ^ 2))) =
            Set.indicator {m : ℤ | m ≠ 0} (fun x : ℤ => Real.exp (-(2 * (x : ℝ) ^ 2))) from
            funext fun x => by by_cases hx : x = 0 <;> simp [Set.indicator, hx],
          ← tsum_subtype {m : ℤ | m ≠ 0} (fun x : ℤ => Real.exp (-(2 * (x : ℝ) ^ 2)))]
        rfl
      rw [hSplitZ]; simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero]
      have hE2 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hSumDom : Summable (fun n : ℤ => 16 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) *
        Real.exp (-(2 * (n : ℝ) ^ 2))) :=
      (summable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_left _
    have hSn2 : Summable (fun n : ℤ => (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2)) :=
      hSumDom.of_nonneg_of_le (fun _ => by positivity) hEach
    calc villainCondVar β t * villainWeight β t
        ≤ ∑' n : ℤ, (2 * Real.pi * (n : ℝ)) ^ 2 * Real.exp (-(β / 2) * (t - 2 * Real.pi * (n : ℝ)) ^ 2) := hVarLe
      _ ≤ ∑' n : ℤ, 16 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) * Real.exp (-(2 * (n : ℝ) ^ 2)) :=
          hSn2.tsum_le_tsum hEach hSumDom
      _ = 16 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) * ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) ^ 2)) := tsum_mul_left
      _ ≤ 16 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) * 5 :=
          mul_le_mul_of_nonneg_left hSum2 (by positivity)
      _ = condVarWeightBound β := by unfold condVarWeightBound; ring
  let x := AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θ : U1)
  have hShift : villainCondVar β θ * villainWeight β θ = villainCondVar β (x : ℝ) * villainWeight β (x : ℝ) := by
    have hCoe : ((x : ℝ) : U1) = (θ : U1) := (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply (θ : U1)
    rcases QuotientAddGroup.eq.mp hCoe with ⟨k, hk⟩
    have hEq : (x : ℝ) + (k : ℝ) * (2 * Real.pi) = θ := by
      have : (k : ℤ) • (2 * Real.pi) = -(x : ℝ) + θ := hk
      rw [zsmul_eq_mul] at this; linarith
    rw [← hEq]
    have hPer1 : villainCondVar β ((x : ℝ) + (k : ℝ) * (2 * Real.pi)) = villainCondVar β (x : ℝ) := by
      simpa [mul_comm] using (villainCondVar_periodic β).int_mul k (x : ℝ)
    have hPer2 : villainWeight β ((x : ℝ) + (k : ℝ) * (2 * Real.pi)) = villainWeight β (x : ℝ) := by
      have hP : Function.Periodic (villainWeight β) (2 * Real.pi) := villainWeight_periodic β
      simpa [mul_comm] using hP.int_mul k (x : ℝ)
    rw [hPer1, hPer2]
  rw [hShift]
  exact hBase (x : ℝ) (abs_le.mpr ⟨x.2.1, by linarith [x.2.2]⟩)

/-! ### 2. Absolutely Convergent Fourier Series of `villainFieldStrengthU1 β` -/

/-- Complex Fourier coefficients `c_m(β) = ∫_{U(1)} E_β(θ) e^{-i m θ} dμ(θ)` of `E_β`. -/
def villainFieldFourierCoeff (β : ℝ) (m : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi) (fun u : U1 => (villainFieldStrengthU1 β u : ℂ)) m

lemma villainFieldFourierCoeff_eq_integral (β : ℝ) (m : ℤ) :
    villainFieldFourierCoeff β m =
      (1 / (2 * Real.pi) : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (villainFieldStrength β θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
  unfold villainFieldFourierCoeff fourierCoeff
  change ∫ u : U1, fourier (T := 2 * Real.pi) (-m) u • (villainFieldStrengthU1 β u : ℂ) ∂u1HaarMeasure = _
  rw [integral_u1Haar_eq_interval]; congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [smul_eq_mul, mul_comm, villainFieldStrengthU1_coe]
  change (villainFieldStrength β θ : ℂ) * u1Char (-m) (θ : U1) = _
  rw [u1Char_coe]; congr 2; push_cast; ring

lemma villainFieldFourierCoeff_neg (β : ℝ) (m : ℤ) :
    villainFieldFourierCoeff β (-m) = -villainFieldFourierCoeff β m := by
  unfold villainFieldFourierCoeff fourierCoeff
  change ∫ u : U1, fourier (T := 2 * Real.pi) (-(-m)) u • (villainFieldStrengthU1 β u : ℂ) ∂u1HaarMeasure =
    -(∫ u : U1, fourier (T := 2 * Real.pi) (-m) u • (villainFieldStrengthU1 β u : ℂ) ∂u1HaarMeasure)
  have hMP : MeasurePreserving (MeasurableEquiv.neg U1) u1HaarMeasure u1HaarMeasure :=
    measurePreserving_neg_u1
  rw [← integral_neg, ← hMP.integral_comp'
    (g := fun u : U1 => fourier (T := 2 * Real.pi) (-(-m)) u • (villainFieldStrengthU1 β u : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change fourier (T := 2 * Real.pi) (-(-m)) (-u) • (villainFieldStrengthU1 β (-u) : ℂ) = _
  simp only [neg_neg, smul_eq_mul, villainFieldStrengthU1_neg, Complex.ofReal_neg, mul_neg]
  congr 2; change u1Char m (-u) = u1Char (-m) u; exact u1Char_neg m u

lemma villainFieldFourierCoeff_zero (β : ℝ) : villainFieldFourierCoeff β 0 = 0 := by
  have h := villainFieldFourierCoeff_neg β 0; rw [neg_zero] at h
  have h2 : (2 : ℂ) * villainFieldFourierCoeff β 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma star_villainFieldFourierCoeff (β : ℝ) (m : ℤ) :
    starRingEnd ℂ (villainFieldFourierCoeff β m) = -villainFieldFourierCoeff β m := by
  rw [← villainFieldFourierCoeff_neg]
  unfold villainFieldFourierCoeff fourierCoeff
  change starRingEnd ℂ (∫ u : U1, fourier (T := 2 * Real.pi) (-m) u • (villainFieldStrengthU1 β u : ℂ) ∂u1HaarMeasure) =
    ∫ u : U1, fourier (T := 2 * Real.pi) (-(-m)) u • (villainFieldStrengthU1 β u : ℂ) ∂u1HaarMeasure
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [neg_neg, smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1; change star (u1Char (-m) u) = u1Char m u; rw [star_u1Char, neg_neg]

private lemma hasDerivAt_villainFieldStrength_deriv {β : ℝ} (hβ : 0 < β) :
    ∃ d2 : ℝ → ℝ, Continuous d2 ∧ ∀ x, HasDerivAt (fun t => 1 - β * villainCondVar β t) (d2 x) x := by
  have hEq : (fun t => 1 - β * villainCondVar β t) =
      fun t => -(1 / β) * ((villainWeightDeriv2 β t * villainWeight β t - villainWeightDeriv β t ^ 2) /
        villainWeight β t ^ 2) := funext fun t => by
    have h1 := hasDerivAt_villainFieldStrength hβ t
    have hvPos : villainWeight β t ≠ 0 := (villainWeight_pos hβ t).ne'
    have h2 := ((hasDerivAt_villainWeightDeriv hβ t).div (hasDerivAt_villainWeight hβ t) hvPos).const_mul (-(1 / β))
    have hEqD := h1.unique h2
    rw [hEqD]; ring
  let v := villainWeight β
  let v1 := villainWeightDeriv β
  let v2 := villainWeightDeriv2 β
  let v3 := villainWeightDeriv3 β
  have hvC : Continuous v := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_villainWeight hβ t).continuousAt
  have hv1C : Continuous v1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_villainWeightDeriv hβ t).continuousAt
  have hv2C : Continuous v2 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_villainWeightDeriv2 hβ t).continuousAt
  have hv3C : Continuous v3 := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨u1, hu1, hB1⟩ := shifted_gauss_poly_bound hβ t 1
    obtain ⟨u3, hu3, hB3⟩ := shifted_gauss_poly_bound hβ t 3
    have hContBall : ContinuousOn v3 (Metric.ball t 1) := by
      refine continuousOn_tsum (u := fun n => 3 * β ^ 2 * u1 n + β ^ 3 * u3 n)
        (fun n => (by fun_prop : Continuous fun x : ℝ => (3 * β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) -
          β ^ 3 * (x - 2 * Real.pi * (n : ℝ)) ^ 3) * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2)).continuousOn)
        ((hu1.mul_left _).add (hu3.mul_left _)) fun n x hx => ?_
      have hx1 : |x - t| ≤ 1 := (by simpa [Real.dist_eq] using hx : |x - t| < 1).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hTri : |3 * β ^ 2 * (x - 2 * Real.pi * (n : ℝ)) - β ^ 3 * (x - 2 * Real.pi * (n : ℝ)) ^ 3| ≤
          3 * β ^ 2 * |x - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |x - 2 * Real.pi * (n : ℝ)| ^ 3 := by
        calc _ ≤ |3 * β ^ 2 * (x - 2 * Real.pi * (n : ℝ))| + |β ^ 3 * (x - 2 * Real.pi * (n : ℝ)) ^ 3| := abs_sub _ _
          _ = 3 * β ^ 2 * |x - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |x - 2 * Real.pi * (n : ℝ)| ^ 3 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                abs_of_pos (sq_pos_of_pos hβ), abs_of_pos (pow_pos hβ 3), pow_one, abs_pow]
      have hE := Real.exp_pos (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2)
      have hb1 := hB1 n x hx1
      have hb3 := hB3 n x hx1
      calc _ ≤ (3 * β ^ 2 * |x - 2 * Real.pi * (n : ℝ)| ^ 1 + β ^ 3 * |x - 2 * Real.pi * (n : ℝ)| ^ 3) *
              Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hTri hE.le
        _ = 3 * β ^ 2 * (|x - 2 * Real.pi * (n : ℝ)| ^ 1 * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2)) +
              β ^ 3 * (|x - 2 * Real.pi * (n : ℝ)| ^ 3 * Real.exp (-(β / 2) * (x - 2 * Real.pi * (n : ℝ)) ^ 2)) := by ring
        _ ≤ 3 * β ^ 2 * u1 n + β ^ 3 * u3 n := by nlinarith [sq_pos_of_pos hβ, pow_pos hβ 3]
    exact hContBall.continuousAt (Metric.ball_mem_nhds t zero_lt_one)
  let num : ℝ → ℝ := fun t => v2 t * v t - v1 t ^ 2
  let num' : ℝ → ℝ := fun t => (v3 t * v t + v2 t * v1 t) - 2 * v1 t * v2 t
  let den : ℝ → ℝ := fun t => v t ^ 2
  let den' : ℝ → ℝ := fun t => 2 * v t * v1 t
  refine ⟨fun t => -(1 / β) * ((num' t * den t - num t * den' t) / den t ^ 2), ?_, fun x => ?_⟩
  · refine continuous_const.mul (Continuous.div ?_ (Continuous.pow (hvC.pow 2) 2) fun t =>
      pow_ne_zero 2 (pow_ne_zero 2 (villainWeight_pos hβ t).ne'))
    exact (((hv3C.mul hvC).add (hv2C.mul hv1C)).sub ((continuous_const.mul hv1C).mul hv2C)).mul (hvC.pow 2)
      |>.sub (((hv2C.mul hvC).sub (hv1C.pow 2)).mul ((continuous_const.mul hvC).mul hv1C))
  · rw [hEq]
    have hNum : HasDerivAt num (num' x) x := by
      have h1 := (hasDerivAt_villainWeightDeriv2 hβ x).mul (hasDerivAt_villainWeight hβ x)
      have h2 := ((hasDerivAt_villainWeightDeriv hβ x).pow 2).congr_deriv
        (by ring : 2 * v1 x ^ (2 - 1) * v2 x = 2 * v1 x * v2 x)
      exact h1.sub h2
    have hDen : HasDerivAt den (den' x) x :=
      ((hasDerivAt_villainWeight hβ x).pow 2).congr_deriv (by ring)
    exact (hNum.div hDen (pow_ne_zero 2 (villainWeight_pos hβ x).ne')).const_mul (-(1 / β))

/-- **Absolute Summability of the Villain Field-Strength Fourier Series (`∀ β > 0`):**
Two integrations by parts on `[0, 2π]` give `‖c_m(β)‖ ≤ C(β) / m²` for all `m ≠ 0`. -/
theorem summable_norm_villainFieldFourierCoeff {β : ℝ} (hβ : 0 < β) :
    Summable (fun m : ℤ => ‖villainFieldFourierCoeff β m‖) := by
  obtain ⟨d2, hd2C, hd2⟩ := hasDerivAt_villainFieldStrength_deriv hβ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hd2C.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by positivity⟩)
  let e1 : ℝ → ℝ := fun t => 1 - β * villainCondVar β t
  have he1Per : e1 (2 * Real.pi) = e1 0 := by
    have h1 := hasDerivAt_villainFieldStrength hβ 0
    have hShift : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 0 := (hasDerivAt_id 0).add_const _
    have h2 : HasDerivAt (fun t => villainFieldStrength β (t + 2 * Real.pi)) (e1 (2 * Real.pi) * 1) 0 := by
      have h := (hasDerivAt_villainFieldStrength hβ (0 + 2 * Real.pi)).comp 0 hShift
      simpa only [zero_add, Function.comp_def] using h
    rw [mul_one] at h2
    have hEq : (fun t => villainFieldStrength β (t + 2 * Real.pi)) = villainFieldStrength β :=
      funext (villainFieldStrength_periodic β)
    rw [hEq] at h2; exact h2.unique h1
  have hBound : ∀ m : ℤ, m ≠ 0 → ‖villainFieldFourierCoeff β m‖ ≤ M / (m : ℝ) ^ 2 := fun m hm => by
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hImNe : (-Complex.I * (m : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hmC
    have hExp2pi : Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (((-m : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    have hIBP : ∀ (u u' : ℝ → ℝ), Continuous u' → u (2 * Real.pi) = u 0 →
        (∀ x, HasDerivAt u (u' x) x) →
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
          (1 / (Complex.I * (m : ℂ))) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (u' θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := fun u u' hu'C hPer huD => by
      let v : ℝ → ℂ := fun θ => Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) / (-Complex.I * (m : ℂ))
      have hvD : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt v (Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))) x := fun x _ => by
        have hArg : HasDerivAt (fun θ : ℝ => -Complex.I * (m : ℂ) * (θ : ℂ)) (-Complex.I * (m : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (m : ℂ))
        have hE : HasDerivAt (fun θ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))
            (Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * (-Complex.I * (m : ℂ))) x :=
          HasDerivAt.cexp hArg
        exact (hE.div_const (-Complex.I * (m : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hImNe)
      have huDC : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ : ℝ => (u θ : ℂ)) (u' x : ℂ) x :=
        fun x _ => (huD x).ofReal_comp
      have hPart := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 2 * Real.pi)
        (u := fun θ => (u θ : ℂ)) (u' := fun θ => (u' θ : ℂ))
        (v := v) (v' := fun θ => Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))
        huDC hvD
        ((Complex.continuous_ofReal.comp hu'C).intervalIntegrable _ _)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
      have hBdry : (u (2 * Real.pi) : ℂ) * v (2 * Real.pi) - (u 0 : ℂ) * v 0 = 0 := by
        dsimp only [v]; rw [hPer, hExp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
      rw [hBdry, zero_sub] at hPart
      rw [hPart, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [v]; field_simp [hmC, Complex.I_ne_zero]
    have h1 := hIBP (villainFieldStrength β) e1 (continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt)
      (by simpa using villainFieldStrength_periodic β 0) (hasDerivAt_villainFieldStrength hβ)
    have h2 := hIBP e1 d2 hd2C he1Per hd2
    rw [villainFieldFourierCoeff_eq_integral, h1, h2, Complex.real_smul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hIntLe : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (d2 θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤
        M * (2 * Real.pi) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => (d2 θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) (C := M) fun θ hθ => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        rw [norm_mul, Complex.norm_real,
          show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hM θ ⟨hθ.1.le, hθ.2⟩
      simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using h
    have hStep : (1 / (2 * Real.pi)) * ((1 / |(m : ℝ)|) * ((1 / |(m : ℝ)|) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (d2 θ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖)) ≤
        (1 / (2 * Real.pi)) * ((1 / |(m : ℝ)|) * ((1 / |(m : ℝ)|) * (M * (2 * Real.pi)))) := by
      gcongr
    have hSimp : (1 / (2 * Real.pi)) * ((1 / |(m : ℝ)|) * ((1 / |(m : ℝ)|) * (M * (2 * Real.pi)))) =
        M / (m : ℝ) ^ 2 := by
      have hmR : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm)
      have hSq : |(m : ℝ)| * |(m : ℝ)| = (m : ℝ) ^ 2 := by rw [← sq, sq_abs]
      field_simp [Real.pi_ne_zero, hmR]; nlinarith [hSq]
    exact hStep.trans_eq hSimp
  have hInvSq : Summable (fun m : ℤ => M / (m : ℝ) ^ 2) := by
    have hNat : Summable (fun k : ℕ => M / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left M |>.congr fun k => by ring
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hNat.congr fun k => by simp, hNat.congr fun k => by simp⟩
  refine hInvSq.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [villainFieldFourierCoeff_zero]
  · exact hBound m hm

/-- **Exact Pointwise Fourier Expansion of `villainFieldStrengthU1 β`:**
For EVERY `β > 0` and `u : U1`,
`HasSum (fun m => villainFieldFourierCoeff β m * u1Char m u) (villainFieldStrengthU1 β u : ℂ)`. -/
theorem hasSum_villainFieldStrengthU1_fourier {β : ℝ} (hβ : 0 < β) (u : U1) :
    HasSum (fun m : ℤ => villainFieldFourierCoeff β m * u1Char m u) (villainFieldStrengthU1 β u : ℂ) := by
  let f : C(U1, ℂ) := ⟨fun x => (villainFieldStrengthU1 β x : ℂ),
    Complex.continuous_ofReal.comp (continuous_villainFieldStrengthU1 hβ)⟩
  have hS : Summable (fourierCoeff (T := 2 * Real.pi) f) :=
    (summable_norm_villainFieldFourierCoeff hβ).of_norm
  simpa [f, villainFieldFourierCoeff, u1Char, smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable hS u

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
