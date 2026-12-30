/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.ComplexVillainBounds

/-!
# Complex Charge-1 Higgs Partition Function & Elementary Moment Bounds

Establishes the analyticity, slit-plane lower bound, and `(1 - cos u)^k` moment bounds for the
single-link charge-1 Higgs measure `exp(κ cos u) du` on `U(1)`:

1. **Complex Single-Link Partition Function (`z1HiggsC`):**
   - Entire on `ℂ` (`differentiable_z1HiggsC`), agrees with `(z1HiggsR κ : ℂ)` on `ℝ`.
   - On the horizontal strip `|κ.im| < 1 / 4` (ALL `κ.re ∈ ℝ`), `z1HiggsC κ ∈ Complex.slitPlane`
     and `z1HiggsR κ.re / ‖z1HiggsC κ‖ ≤ 2` (`z1HiggsC_slitPlane_and_ratio`).
2. **Elementary Charge-1 Higgs Moment Bound (`higgs_one_sub_cos_moment_le`):**
   For every real `x ≥ 1` and every `k ≤ 6`:
   `(∫ u, (1 - u1Cos u)^k * exp(x cos u)) / z1HiggsR x ≤ (180 / x)^k`.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory Filter Complex Metric Set
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-- Complex charge-1 Higgs link weight `exp(κ cos u)`. -/
def higgsLinkWeightC (κ : ℂ) (u : U1) : ℂ := Complex.exp (κ * (u1Cos u : ℂ))

/-- Complex single-link Higgs partition function `Z₁(κ) = ∫_{U(1)} exp(κ cos u) du`. -/
def z1HiggsC (κ : ℂ) : ℂ := ∫ u : U1, higgsLinkWeightC κ u ∂u1HaarMeasure

lemma z1HiggsC_ofReal (κ : ℝ) : z1HiggsC (κ : ℂ) = (z1HiggsR κ : ℂ) := by
  unfold z1HiggsC z1HiggsR higgsLinkWeightC
  have hf : Continuous (fun u : U1 => Real.exp (κ * u1Cos u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)
  have hC := Complex.ofRealCLM.integral_comp_comm
    (hf.integrable_of_hasCompactSupport (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _))
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans hC
  change Complex.exp ((κ : ℂ) * (u1Cos u : ℂ)) = ((Real.exp (κ * u1Cos u) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Entire holomorphicity of `z1HiggsC` on `ℂ` (via uniform convergence of Taylor partial sums). -/
theorem differentiable_z1HiggsC : Differentiable ℂ z1HiggsC := by
  let fN : ℕ → ℂ → ℂ := fun N κ =>
    ∑ n ∈ Finset.range N, (κ ^ n / (n.factorial : ℂ)) * ((∫ u : U1, (u1Cos u) ^ n ∂u1HaarMeasure : ℝ) : ℂ)
  have hDiffN : ∀ N : ℕ, DifferentiableOn ℂ (fN N) Set.univ := fun N κ _ =>
    (DifferentiableAt.fun_sum fun n _ =>
      ((differentiableAt_id.pow n).div_const _).mul (differentiableAt_const _)).differentiableWithinAt
  have hLocUnif : TendstoLocallyUniformlyOn fN z1HiggsC atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hKcomp
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
    set M : ℝ := max R 0
    have hHas : HasSum (fun n : ℕ => M ^ n / (n.factorial : ℝ)) (Real.exp M) := by
      simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp M
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hHas.tendsto_sum_nat) ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN κ hκK => ?_⟩
    have hκR : ‖κ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hκK
    have hκLe : ‖κ‖ ≤ M := hκR.trans (le_max_left _ _)
    have hIntTerm : ∀ n : ℕ,
        ∫ u : U1, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ) ∂u1HaarMeasure =
          (κ ^ n / (n.factorial : ℂ)) * ((∫ u : U1, (u1Cos u) ^ n ∂u1HaarMeasure : ℝ) : ℂ) := fun n => by
      have hEq : (fun u : U1 => (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)) =
          fun u => (κ ^ n / (n.factorial : ℂ)) * (((u1Cos u) ^ n : ℝ) : ℂ) := funext fun u => by
        rw [mul_pow, Complex.ofReal_pow]; ring
      rw [hEq, integral_const_mul]; congr 1
      exact Complex.ofRealCLM.integral_comp_comm
        ((continuous_u1Cos.pow n).integrable_of_hasCompactSupport
          (μ := u1HaarMeasure) (HasCompactSupport.of_compactSpace _))
    have hfNEq : fN N κ = ∫ u : U1, (∑ n ∈ Finset.range N, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)) ∂u1HaarMeasure := by
      rw [integral_finsetSum (f := fun n (u : U1) => (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)) _ fun n _ =>
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos)).pow n).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun n _ => (hIntTerm n).symm
    rw [dist_eq_norm, z1HiggsC, hfNEq, ← integral_sub (f := higgsLinkWeightC κ)
      (g := fun u => ∑ n ∈ Finset.range N, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ))
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_finsetSum _ fun n _ =>
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos)).pow n).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hPtBnd : ∀ u : U1, ‖higgsLinkWeightC κ u - ∑ n ∈ Finset.range N, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤
        Real.exp M - ∑ n ∈ Finset.range N, M ^ n / (n.factorial : ℝ) := fun u => by
      have hHasC : HasSum (fun n : ℕ => (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)) (higgsLinkWeightC κ u) := by
        simpa only [higgsLinkWeightC, ← Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (κ * (u1Cos u : ℂ))
      have hSub : higgsLinkWeightC κ u - ∑ n ∈ Finset.range N, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ) =
          ∑' n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ), (κ * (u1Cos u : ℂ)) ^ n.1 / (n.1.factorial : ℂ) := by
        have h := hHasC.summable.sum_add_tsum_compl (s := Finset.range N)
        rw [hHasC.tsum_eq] at h; linear_combination -h
      rw [hSub]
      have hBound := (norm_tsum_le_tsum_norm (hHasC.summable.norm.subtype _)).trans
        (Summable.tsum_le_tsum (fun n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ) => by
          rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          have h1 : ‖κ‖ * |u1Cos u| ≤ M := (mul_le_of_le_one_right (norm_nonneg _) (abs_u1Cos_le_one u)).trans hκLe
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) h1 n.1)
            (Nat.cast_nonneg n.1.factorial))
          (hHasC.summable.norm.subtype _) (hHas.summable.subtype _))
      have hRem : (∑' n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ), M ^ n.1 / (n.1.factorial : ℝ)) =
          Real.exp M - ∑ n ∈ Finset.range N, M ^ n / (n.factorial : ℝ) := by
        have := hHas.summable.sum_add_tsum_compl (s := Finset.range N); rw [hHas.tsum_eq] at this; linarith
      exact hRem ▸ hBound
    have hIntLe : ‖∫ u : U1, (higgsLinkWeightC κ u - ∑ n ∈ Finset.range N, (κ * (u1Cos u : ℂ)) ^ n / (n.factorial : ℂ)) ∂u1HaarMeasure‖ ≤
        Real.exp M - ∑ n ∈ Finset.range N, M ^ n / (n.factorial : ℝ) :=
      (norm_integral_le_integral_norm _).trans ((integral_mono
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos))).sub
          (continuous_finsetSum _ fun n _ =>
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos)).pow n).div_const _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).norm (integrable_const _) hPtBnd).trans (by simp))
    have hDist := hN₀ N hN
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      have := hHas.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity); rw [hHas.tsum_eq] at this; linarith)] at hDist
    exact hIntLe.trans_lt hDist
  exact differentiableOn_univ.mp (hLocUnif.differentiableOn (Filter.Eventually.of_forall hDiffN) isOpen_univ)

/-- On the strip `|κ.im| < 1 / 4` (ALL `κ.re ∈ ℝ`), `z1HiggsC κ ∈ Complex.slitPlane` and
`z1HiggsR κ.re / ‖z1HiggsC κ‖ ≤ 2`. -/
theorem z1HiggsC_slitPlane_and_ratio {κ : ℂ} (hIm : |κ.im| < 1 / 4) :
    (1 / 2 : ℝ) * z1HiggsR κ.re ≤ (z1HiggsC κ).re ∧
    z1HiggsC κ ∈ Complex.slitPlane ∧
    z1HiggsR κ.re / ‖z1HiggsC κ‖ ≤ 2 := by
  have hInt : Integrable (higgsLinkWeightC κ) u1HaarMeasure :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_u1Cos))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hReEq : (z1HiggsC κ).re = ∫ u : U1, Real.exp (κ.re * u1Cos u) * Real.cos (κ.im * u1Cos u) ∂u1HaarMeasure := by
    change Complex.reCLM (∫ u : U1, higgsLinkWeightC κ u ∂u1HaarMeasure) = _
    rw [← Complex.reCLM.integral_comp_comm hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change (Complex.exp (κ * (u1Cos u : ℂ))).re = _
    rw [Complex.exp_re]; simp [Complex.mul_re, Complex.mul_im]
  have hCosGe : ∀ u : U1, (1 / 2 : ℝ) ≤ Real.cos (κ.im * u1Cos u) := fun u => by
    have hAbs : |κ.im * u1Cos u| < 1 / 4 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_u1Cos_le_one u)).trans_lt hIm
    have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hC := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith : |κ.im * u1Cos u| ≤ Real.pi / 3)
    rw [Real.cos_abs, Real.cos_pi_div_three] at hC; exact hC
  have hReLo : (1 / 2 : ℝ) * z1HiggsR κ.re ≤ (z1HiggsC κ).re := by
    rw [hReEq, z1HiggsR, ← integral_const_mul]
    exact integral_mono ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_u1Cos))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun u => by nlinarith [hCosGe u, Real.exp_pos (κ.re * u1Cos u)]
  have hSlit : z1HiggsC κ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (mul_pos (by norm_num) (z1HiggsR_pos κ.re)) hReLo))
  have hNormGe : (1 / 2 : ℝ) * z1HiggsR κ.re ≤ ‖z1HiggsC κ‖ := hReLo.trans (Complex.re_le_norm _)
  have hRatio : z1HiggsR κ.re / ‖z1HiggsC κ‖ ≤ 2 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hSlit))]; linarith
  exact ⟨hReLo, hSlit, hRatio⟩

/-- **Elementary Charge-1 Higgs Moment Bound (`x ≥ 1`, `k ≤ 6`):**
`E_x[(1 - cos u)^k] ≤ (180 / x)^k`. -/
theorem higgs_one_sub_cos_moment_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : k ≤ 6) :
    (∫ u : U1, (1 - u1Cos u) ^ k * Real.exp (x * u1Cos u) ∂u1HaarMeasure) / z1HiggsR x ≤
      (180 / x) ^ k := by
  have hxPos : 0 < x := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · simp only [pow_zero, one_mul]; exact (div_self (z1HiggsR_pos x).ne').le
  have hShiftInt : ∀ f : U1 → ℝ, Continuous f →
      ∫ u : U1, f u ∂u1HaarMeasure = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f (t : U1) := fun f _ => by
    rw [integral_u1Haar_eq_interval, one_div]
    congr 1
    have hPer : Function.Periodic (fun t : ℝ => f (t : U1)) (2 * Real.pi) := fun t => by
      have hEq : ((t + 2 * Real.pi : ℝ) : U1) = (t : U1) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by simp⟩
      exact congrArg f hEq
    have h := hPer.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
    exact h.symm
  have hNumShift : ∫ u : U1, (1 - u1Cos u) ^ k * Real.exp (-x * (1 - u1Cos u)) ∂u1HaarMeasure =
      Real.exp (-x) * ∫ u : U1, (1 - u1Cos u) ^ k * Real.exp (x * u1Cos u) ∂u1HaarMeasure := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [show Real.exp (-x * (1 - u1Cos u)) = Real.exp (-x) * Real.exp (x * u1Cos u) by rw [← Real.exp_add]; congr 1; ring]; ring
  have hDenShift : ∫ u : U1, Real.exp (-x * (1 - u1Cos u)) ∂u1HaarMeasure = Real.exp (-x) * z1HiggsR x := by
    unfold z1HiggsR; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hRatioEq : (∫ u : U1, (1 - u1Cos u) ^ k * Real.exp (x * u1Cos u) ∂u1HaarMeasure) / z1HiggsR x =
      (∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t))) /
        (∫ t in (-Real.pi)..Real.pi, Real.exp (-x * (1 - Real.cos t))) := by
    have h1 := hShiftInt (fun u => (1 - u1Cos u) ^ k * Real.exp (-x * (1 - u1Cos u)))
      (((continuous_const.sub continuous_u1Cos).pow k).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_u1Cos))))
    have h2 := hShiftInt (fun u => Real.exp (-x * (1 - u1Cos u)))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_u1Cos)))
    simp_rw [u1Cos_coe] at h1 h2
    rw [← mul_div_mul_left _ _ (Real.exp_pos (-x)).ne', ← hNumShift, ← hDenShift, h1, h2,
      mul_div_mul_left _ _ (inv_ne_zero (by positivity))]
  rw [hRatioEq]
  have hDenLo : 1 / Real.sqrt x ≤ ∫ t in (-Real.pi)..Real.pi, Real.exp (-x * (1 - Real.cos t)) := by
    set a : ℝ := 1 / Real.sqrt x
    have haPos : 0 < a := div_pos one_pos (Real.sqrt_pos.mpr hxPos)
    have haLe1 : a ≤ 1 := by dsimp only [a]; rw [div_le_one (Real.sqrt_pos.mpr hxPos)]; exact Real.one_le_sqrt.mpr hx
    have hPi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hIntCont : Continuous (fun t : ℝ => Real.exp (-x * (1 - Real.cos t))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos))
    have hSub : ∫ t in (-a)..a, Real.exp (-x * (1 - Real.cos t)) ≤
        ∫ t in (-Real.pi)..Real.pi, Real.exp (-x * (1 - Real.cos t)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hIntCont.intervalIntegrable (μ := volume) (-Real.pi) (-a)) (hIntCont.intervalIntegrable (μ := volume) (-a) a)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hIntCont.intervalIntegrable (μ := volume) (-Real.pi) a) (hIntCont.intervalIntegrable (μ := volume) a Real.pi)
      have hL : 0 ≤ ∫ t in (-Real.pi)..(-a), Real.exp (-x * (1 - Real.cos t)) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      have hR : 0 ≤ ∫ t in a..Real.pi, Real.exp (-x * (1 - Real.cos t)) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      linarith
    have hMid : a ≤ ∫ t in (-a)..a, Real.exp (-x * (1 - Real.cos t)) := by
      have hConst : a = ∫ _t in (-a)..a, (1 / 2 : ℝ) := by simp; ring
      conv_lhs => rw [hConst]
      refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const (μ := volume)) (hIntCont.intervalIntegrable _ _) fun t ht => ?_
      have h1mc : 1 - Real.cos t ≤ t ^ 2 / 2 := by
        have hHalf : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
          have := Real.cos_two_mul (t / 2); have h2 := Real.sin_sq_add_cos_sq (t / 2)
          rw [show 2 * (t / 2) = t by ring] at this; linarith
        have hSin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
        linarith
      have htSq : t ^ 2 ≤ 1 / x := by
        have hSq := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨ht.1, ht.2⟩) 2
        rw [sq_abs] at hSq; dsimp only [a] at hSq
        rwa [div_pow, one_pow, Real.sq_sqrt hxPos.le] at hSq
      have hExp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hxt : x * t ^ 2 ≤ 1 := by
        calc x * t ^ 2 ≤ x * (1 / x) := mul_le_mul_of_nonneg_left htSq hxPos.le
          _ = 1 := mul_one_div_cancel hxPos.ne'
      exact hExp.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact hMid.trans hSub
  have hNumUp : ∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t)) ≤
      (1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k * Real.sqrt (10 * Real.pi) / (x ^ k * Real.sqrt x) := by
    have hJordan : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, t ^ 2 / 5 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ t ^ 2 / 2 := fun t ht => by
      have hHalf : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
        have := Real.cos_two_mul (t / 2); have h2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this; linarith
      constructor
      · have hJ := Real.mul_le_sin (x := |t / 2|) (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
        have hSinAbs : (2 / Real.pi) * |t / 2| ≤ |Real.sin (t / 2)| := by
          rcases le_total 0 (t / 2) with h0 | h0
          · rw [abs_of_nonneg h0] at hJ ⊢; exact hJ.trans (le_abs_self _)
          · rw [abs_of_nonpos h0, Real.sin_neg] at hJ; rw [abs_of_nonpos h0]; exact hJ.trans (neg_le_abs _)
        have hSq := pow_le_pow_left₀ (by positivity) hSinAbs 2
        rw [mul_pow, sq_abs, sq_abs] at hSq
        have hPiSq : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
        have hCoef : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; linarith
        have hAlg : (2 / Real.pi) ^ 2 * (t / 2) ^ 2 = (1 / Real.pi ^ 2) * t ^ 2 := by ring
        rw [hAlg] at hSq; rw [hHalf]
        have hMul : (1 / 5 : ℝ) * t ^ 2 ≤ (2 / Real.pi ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right hCoef (sq_nonneg t)
        have h2 : (2 / Real.pi ^ 2) * t ^ 2 = 2 * ((1 / Real.pi ^ 2) * t ^ 2) := by ring
        linarith
      · have hSin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
        linarith
    have hPt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t)) ≤
          ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * Real.exp (-(x / 10) * t ^ 2) := fun t ht => by
      have hJ := hJordan t ht
      have hPow : (1 - Real.cos t) ^ k ≤ (1 / 2 : ℝ) ^ k * t ^ (2 * k) := by
        rw [show t ^ (2 * k) = (t ^ 2) ^ k from pow_mul t 2 k, ← mul_pow]
        exact pow_le_pow_left₀ (by linarith [Real.cos_le_one t]) (by linarith [hJ.2]) k
      have hExp : Real.exp (-x * (1 - Real.cos t)) ≤ Real.exp (-(x / 10) * t ^ 2) * Real.exp (-(x / 10) * t ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hJ.1])
      have hS : (x * t ^ 2 / (10 * (k : ℝ))) ^ k * Real.exp (-(x / 10) * t ^ 2) ≤ 1 := by
        set s : ℝ := x * t ^ 2 / (10 * (k : ℝ))
        have hs0 : 0 ≤ s := by positivity
        have h1 : s * Real.exp (-s) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith [Real.add_one_le_exp s]
        have hP := pow_le_pow_left₀ (mul_nonneg hs0 (Real.exp_pos _).le) h1 k
        rw [mul_pow, one_pow, ← Real.exp_nat_mul] at hP
        have hArg : (k : ℝ) * (-s) = -(x / 10) * t ^ 2 := by
          dsimp only [s]; have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkPos.ne'; field_simp [hkNe]
        rwa [hArg] at hP
      have hTk : t ^ (2 * k) * Real.exp (-(x / 10) * t ^ 2) ≤ (10 * (k : ℝ)) ^ k / x ^ k := by
        have hEq : (x * t ^ 2 / (10 * (k : ℝ))) ^ k = (x ^ k / (10 * (k : ℝ)) ^ k) * t ^ (2 * k) := by
          rw [pow_mul, div_pow, mul_pow]; ring
        rw [hEq] at hS; rw [le_div_iff₀ (pow_pos hxPos k)]
        have hkP : (0 : ℝ) < (10 * (k : ℝ)) ^ k := by positivity
        have := mul_le_mul_of_nonneg_left hS hkP.le
        have hSimp : (10 * (k : ℝ)) ^ k * ((x ^ k / (10 * (k : ℝ)) ^ k) * t ^ (2 * k) * Real.exp (-(x / 10) * t ^ 2)) =
            t ^ (2 * k) * Real.exp (-(x / 10) * t ^ 2) * x ^ k := by field_simp [hkP.ne']
        linarith
      calc (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t))
          ≤ ((1 / 2 : ℝ) ^ k * t ^ (2 * k)) * (Real.exp (-(x / 10) * t ^ 2) * Real.exp (-(x / 10) * t ^ 2)) :=
            mul_le_mul hPow hExp (Real.exp_pos _).le (mul_nonneg (by positivity) (Even.pow_nonneg ⟨k, by ring⟩ t))
        _ = (1 / 2 : ℝ) ^ k * (t ^ (2 * k) * Real.exp (-(x / 10) * t ^ 2)) * Real.exp (-(x / 10) * t ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) ^ k * ((10 * (k : ℝ)) ^ k / x ^ k) * Real.exp (-(x / 10) * t ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTk (by positivity)) (Real.exp_pos _).le
        _ = ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * Real.exp (-(x / 10) * t ^ 2) := by ring
    have hGInt : ∫ t in (-Real.pi)..Real.pi, Real.exp (-(x / 10) * t ^ 2) ≤ Real.sqrt (10 * Real.pi) / Real.sqrt x := by
      have hG := integral_gaussian (x / 10)
      have hInt : Integrable (fun t : ℝ => Real.exp (-(x / 10) * t ^ 2)) volume := integrable_exp_neg_mul_sq (by positivity)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hLe := setIntegral_le_integral (s := Set.Ioc (-Real.pi) Real.pi) hInt
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      rw [hG] at hLe
      have hEq : Real.sqrt (Real.pi / (x / 10)) = Real.sqrt (10 * Real.pi) / Real.sqrt x := by
        rw [show Real.pi / (x / 10) = (10 * Real.pi) / x by ring, Real.sqrt_div (by positivity)]
      exact hLe.trans_eq hEq
    have hContL : Continuous (fun t : ℝ => (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t))) :=
      ((continuous_const.sub Real.continuous_cos).pow k).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos)))
    have hContR : Continuous (fun t : ℝ => ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * Real.exp (-(x / 10) * t ^ 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    calc ∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t))
        ≤ ∫ t in (-Real.pi)..Real.pi, ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * Real.exp (-(x / 10) * t ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hContL.intervalIntegrable _ _)
            (hContR.intervalIntegrable _ _) hPt
      _ = ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * ∫ t in (-Real.pi)..Real.pi, Real.exp (-(x / 10) * t ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k / x ^ k) * (Real.sqrt (10 * Real.pi) / Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hGInt (by positivity)
      _ = (1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k * Real.sqrt (10 * Real.pi) / (x ^ k * Real.sqrt x) := by ring
  have hSqrtLe : Real.sqrt (10 * Real.pi) ≤ 6 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by have := Real.pi_lt_d2; linarith⟩
  have hDenPos : 0 < 1 / Real.sqrt x := div_pos one_pos (Real.sqrt_pos.mpr hxPos)
  calc (∫ t in (-Real.pi)..Real.pi, (1 - Real.cos t) ^ k * Real.exp (-x * (1 - Real.cos t))) /
        (∫ t in (-Real.pi)..Real.pi, Real.exp (-x * (1 - Real.cos t)))
      ≤ ((1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k * Real.sqrt (10 * Real.pi) / (x ^ k * Real.sqrt x)) /
          (1 / Real.sqrt x) :=
        div_le_div₀ (by positivity) hNumUp hDenPos hDenLo
    _ = Real.sqrt (10 * Real.pi) * (5 * (k : ℝ)) ^ k / x ^ k := by
        have hS : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxPos).ne'
        rw [show (1 / 2 : ℝ) ^ k * (10 * (k : ℝ)) ^ k = (5 * (k : ℝ)) ^ k from by rw [← mul_pow]; congr 1; ring]
        field_simp [hS]
    _ ≤ 6 * (30 : ℝ) ^ k / x ^ k := by
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hxPos.le k)
        have hk6 : 5 * (k : ℝ) ≤ 30 := by
          have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
          linarith
        exact mul_le_mul hSqrtLe (pow_le_pow_left₀ (by positivity) hk6 k) (by positivity) (by norm_num)
    _ ≤ (180 / x) ^ k := by
        rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg hxPos.le k)
        rw [show (180 : ℝ) ^ k = 6 ^ k * 30 ^ k from by rw [← mul_pow]; norm_num]
        have h6 : (6 : ℝ) ≤ (6 : ℝ) ^ k := by
          calc (6 : ℝ) = (6 : ℝ) ^ 1 := (pow_one 6).symm
            _ ≤ (6 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hkPos
        exact mul_le_mul_of_nonneg_right h6 (by positivity)

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
