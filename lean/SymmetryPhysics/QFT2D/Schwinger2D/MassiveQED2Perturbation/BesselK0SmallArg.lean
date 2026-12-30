/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.QED2ClusterFactorization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Euler–Mascheroni Integral Identity & Exact Small-Argument Asymptotic of `K₀(r)`

Proves the analytic small-distance estimates for the modified Bessel function
`besselK0 r = ∫₀^∞ e^{-r cosh u} du` needed for the UV logarithmic divergence and UV-finite
chiral susceptibility difference of the massive 2D Schwinger model:

1. **Integral Representation of `γ = Real.eulerMascheroniConstant`
   (`eulerMascheroniConstant_eq_integral`):**
   proves `γ = ∫₀¹ (1 - e^{-t}) / t dt - ∫₁^∞ e^{-t} / t dt` directly from
   `Real.tendsto_harmonic_sub_log` via dominated convergence on
   `H_n - log n = ∫₀¹ (1 - (1 - t/n)^n) / t dt - ∫₁^n (1 - t/n)^n / t dt`.
2. **Basic Analytic Properties of `besselK0` (`besselK0_pos`, `besselK0_anti`,
   `two_besselK0_le_exp_div_sqrt`, `continuousOn_besselK0`, `besselK0_eq_properTime_integral`):**
   proves strict positivity, antitonicity, exponential Bessel decay `2 K₀(r) ≤ √(2π / r) e^{-r}`,
   continuity on `(0, ∞)`, and the proper-time representation
   `K₀(r) = ∫_{r/2}^∞ e^{-t - r²/(4t)} / t dt`.
3. **Exact Small-Argument Asymptotic (`abs_besselK0_sub_neg_log_sub_eulerMascheroni`,
   `abs_exp_two_besselK0_sub_inv_sq`):**
   proves `|K₀(r) - (-log(r/2) - γ)| ≤ r/2 + r²/4` for every `0 < r ≤ 2`, yielding
   `|e^{2 K₀(r)} - 4 / (r² e^{2γ})| ≤ 8 e² / (r e^{2γ})` for every `0 < r ≤ 1`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Integral Representation of the Euler–Mascheroni Constant `γ` -/

private lemma bernoulli_sub_le_pow {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)]

private lemma harmonic_eq_integral_Ioc (n : ℕ) :
    (harmonic n : ℝ) = ∫ x in (0 : ℝ)..1, (1 - (1 - x) ^ n) / x := by
  have hpoly : ∀ x : ℝ, x ≠ 0 → (1 - (1 - x) ^ n) / x = ∑ k ∈ Finset.range n, (1 - x) ^ k := by
    intro x hx
    have hne : (1 - x : ℝ) ≠ 1 := fun h => hx (by linarith)
    have hgeom := geom_sum_eq hne n
    rw [show (1 - x) - 1 = -x by ring] at hgeom
    rw [hgeom, div_neg]
    field_simp [hx]; ring
  have hcongr : ∫ x in (0 : ℝ)..1, (1 - (1 - x) ^ n) / x =
      ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, (1 - x) ^ k := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx _
    exact hpoly x hx
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomp := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ k) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_pow]
    simp
  · intro k _
    exact ((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1

private lemma harmonic_sub_log_eq_integrals {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) - Real.log (n : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) 1, (1 - (1 - t / (n : ℝ)) ^ n) / t) -
      (∫ t in Set.Ioi (1 : ℝ),
        Set.indicator (Set.Ioc (1 : ℝ) (n : ℝ)) (fun t => (1 - t / (n : ℝ)) ^ n / t) t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hscale : (harmonic n : ℝ) = ∫ t in (0 : ℝ)..(n : ℝ), (1 - (1 - t / (n : ℝ)) ^ n) / t := by
    rw [harmonic_eq_integral_Ioc n]
    have hcomp := intervalIntegral.integral_comp_div (f := fun x : ℝ => (1 - (1 - x) ^ n) / x)
      (a := (0 : ℝ)) (b := (n : ℝ)) (c := (n : ℝ)) hn_pos.ne'
    rw [zero_div, div_self hn_pos.ne', smul_eq_mul] at hcomp
    have hdiv : (∫ x in (0 : ℝ)..1, (1 - (1 - x) ^ n) / x) =
        (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), (1 - (1 - t / (n : ℝ)) ^ n) / (t / (n : ℝ)) := by
      rw [hcomp, inv_mul_cancel_left₀ hn_pos.ne']
    rw [hdiv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hn_pos.ne', ht]
  have hcont_poly : Continuous (fun t : ℝ => ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * (1 - t / (n : ℝ)) ^ k) := by
    fun_prop
  have hpoly_eq : ∀ t : ℝ, t ≠ 0 →
      (1 - (1 - t / (n : ℝ)) ^ n) / t = ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * (1 - t / (n : ℝ)) ^ k := by
    intro t ht
    have hne : (1 - t / (n : ℝ)) ≠ 1 := fun h => ht (by
      have h0 : t / (n : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp h0).resolve_right hn_pos.ne')
    have hgeom := geom_sum_eq hne n
    rw [show 1 - t / (n : ℝ) - 1 = -(t / (n : ℝ)) by ring] at hgeom
    rw [← Finset.mul_sum, hgeom]
    field_simp [hn_pos.ne', ht]; ring
  have hint_0n : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (1 - (1 - t / (n : ℝ)) ^ n) / t) volume a b := by
    intro a b
    refine (hcont_poly.intervalIntegrable a b).congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_of_ae hne] with t ht
    exact (hpoly_eq t ht).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_0n 0 1) (hint_0n 1 (n : ℝ))
  have h0_not : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (n : ℝ) := by
    rw [Set.uIcc_of_le hn_ge1]; intro h; linarith [h.1]
  have hinv_int : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume 1 (n : ℝ) :=
    (continuousOn_const.div continuousOn_id fun t ht => by rintro rfl; exact h0_not ht).intervalIntegrable
  have hpow_int : IntervalIntegrable (fun t : ℝ => (1 - t / (n : ℝ)) ^ n / t) volume 1 (n : ℝ) :=
    (((continuousOn_const.sub (continuousOn_id.div_const _)).pow n).div continuousOn_id
      fun t ht => by rintro rfl; exact h0_not ht).intervalIntegrable
  have h1n_sub : (∫ t in (1 : ℝ)..(n : ℝ), (1 - (1 - t / (n : ℝ)) ^ n) / t) =
      Real.log (n : ℝ) - ∫ t in (1 : ℝ)..(n : ℝ), (1 - t / (n : ℝ)) ^ n / t := by
    have hfun : (fun t : ℝ => (1 - (1 - t / (n : ℝ)) ^ n) / t) =
        fun t : ℝ => (1 : ℝ) / t - (1 - t / (n : ℝ)) ^ n / t := funext fun t => sub_div _ _ _
    rw [hfun, intervalIntegral.integral_sub hinv_int hpow_int]
    have hlog : ∫ t in (1 : ℝ)..(n : ℝ), (1 : ℝ) / t = Real.log (n : ℝ) := by
      simp_rw [one_div]
      rw [integral_inv h0_not, div_one]
    rw [hlog]
  have hind : (∫ t in Set.Ioi (1 : ℝ),
        Set.indicator (Set.Ioc (1 : ℝ) (n : ℝ)) (fun t => (1 - t / (n : ℝ)) ^ n / t) t) =
      ∫ t in (1 : ℝ)..(n : ℝ), (1 - t / (n : ℝ)) ^ n / t := by
    rw [intervalIntegral.integral_of_le hn_ge1, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  rw [hscale, ← hsplit, h1n_sub, intervalIntegral.integral_of_le zero_le_one, hind]
  ring

/-- **Integral Representation of the Euler–Mascheroni Constant `γ`:**
`γ = ∫₀¹ (1 - e^{-t}) / t dt - ∫₁^∞ e^{-t} / t dt`. -/
theorem eulerMascheroniConstant_eq_integral :
    Real.eulerMascheroniConstant =
      (∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-t)) / t) -
      (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t) := by
  have hlim1 : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (0 : ℝ) 1, (1 - (1 - t / (n : ℝ)) ^ n) / t)
      atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-t)) / t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        (ContinuousOn.div (continuousOn_const.sub ((continuousOn_const.sub
          (continuousOn_id.div_const _)).pow n)) continuousOn_id fun t ht => ht.1.ne').aestronglyMeasurable
          measurableSet_Ioc
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htn1 : t / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (ht.2.trans hn_ge1)
      have hbern := bernoulli_sub_le_pow htn1 n
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hbern
      have hle1 : (1 - t / (n : ℝ)) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [div_nonneg ht.1.le hn_pos.le])
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht.1.le)]
      exact (div_le_one ht.1).mpr (by linarith)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hexp := Real.tendsto_one_add_div_pow_exp (-t)
      have hsub : Tendsto (fun n : ℕ => 1 - (1 - t / (n : ℝ)) ^ n) atTop (nhds (1 - Real.exp (-t))) := by
        simpa [sub_eq_add_neg, neg_div] using tendsto_const_nhds.sub hexp
      exact hsub.div_const t
  have hlim2 : Tendsto (fun n : ℕ => ∫ t in Set.Ioi (1 : ℝ),
        Set.indicator (Set.Ioc (1 : ℝ) (n : ℝ)) (fun t => (1 - t / (n : ℝ)) ^ n / t) t)
      atTop (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => Real.exp (-t)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => by
        refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
        exact (ContinuousOn.div ((continuousOn_const.sub (continuousOn_id.div_const _)).pow n)
          continuousOn_id fun t ht => (lt_trans zero_lt_one ht).ne').aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases hmem : t ∈ Set.Ioc (1 : ℝ) (n : ℝ)
      · rw [Set.indicator_of_mem hmem]
        have h1 : 0 ≤ 1 - t / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hmem.2)
        have h2 : 1 - t / (n : ℝ) ≤ Real.exp (-(t / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-(t / (n : ℝ)))]
        have hpow : (1 - t / (n : ℝ)) ^ n ≤ Real.exp (-t) := by
          calc (1 - t / (n : ℝ)) ^ n
              ≤ Real.exp (-(t / (n : ℝ))) ^ n := pow_le_pow_left₀ h1 h2 n
            _ = Real.exp ((n : ℝ) * -(t / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
            _ = Real.exp (-t) := by congr 1; field_simp [hn_pos.ne']
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h1 n) (lt_trans zero_lt_one ht).le)]
        calc (1 - t / (n : ℝ)) ^ n / t
            ≤ Real.exp (-t) / 1 := div_le_div₀ (Real.exp_pos _).le hpow zero_lt_one ht.le
          _ = Real.exp (-t) := div_one _
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact (Real.exp_pos _).le
    · exact (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hexp := Real.tendsto_one_add_div_pow_exp (-t)
      have hdiv : Tendsto (fun n : ℕ => (1 - t / (n : ℝ)) ^ n / t) atTop (nhds (Real.exp (-t) / t)) := by
        simpa [sub_eq_add_neg, neg_div] using hexp.div_const t
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil t)] with n hn
      have htn : t ≤ (n : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hn)
      have hmem : t ∈ Set.Ioc (1 : ℝ) (n : ℝ) := ⟨ht, htn⟩
      rw [Set.indicator_of_mem hmem]
  have hsub := hlim1.sub hlim2
  have hev : (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ =>
        (∫ t in Set.Ioc (0 : ℝ) 1, (1 - (1 - t / (n : ℝ)) ^ n) / t) -
        (∫ t in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ioc (1 : ℝ) (n : ℝ)) (fun t => (1 - t / (n : ℝ)) ^ n / t) t)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact harmonic_sub_log_eq_integrals hn
  exact tendsto_nhds_unique Real.tendsto_harmonic_sub_log (hsub.congr' hev.symm)

/-! ### 2. `besselK0` Properties & Exact Small-Argument Asymptotic -/

private lemma one_le_cosh_real (u : ℝ) : 1 ≤ Real.cosh u := by
  linarith [one_add_half_sq_le_cosh u, sq_nonneg u]

/-- Strict positivity `0 < besselK0 r` for all `r > 0`. -/
theorem besselK0_pos {r : ℝ} (hr : 0 < r) : 0 < besselK0 r := by
  have hd : (r, (0 : ℝ)) ≠ (0, 0) := fun h => hr.ne' (congrArg Prod.fst h)
  have hdist : euclidDist2D (r, 0) = r := by
    unfold euclidDist2D; simp [Real.sqrt_sq hr.le]
  have h4 := four_pi_yukawaGreen2D_eq_two_besselK0 zero_lt_one hd
  rw [one_mul, hdist] at h4
  have hpos : 0 < 4 * Real.pi * yukawaGreen2D 1 (r, 0) :=
    mul_pos (by positivity) (yukawaGreen2D_pos zero_lt_one hd)
  change 0 < QED2ClusteringAndTorusBosonization.besselK0 r
  linarith

/-- Antitonicity of `besselK0` on `(0, ∞)`: `0 < r₁ ≤ r₂ → besselK0 r₂ ≤ besselK0 r₁`. -/
theorem besselK0_anti {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    besselK0 r₂ ≤ besselK0 r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  refine setIntegral_mono_on (integrable_exp_neg_mul_cosh hr₂).integrableOn
    (integrable_exp_neg_mul_cosh hr₁).integrableOn measurableSet_Ioi fun u _ => ?_
  exact Real.exp_le_exp.mpr (by nlinarith [one_le_cosh_real u])

/-- Exponential Bessel upper bound `2 * besselK0 r ≤ √(2π / r) * exp (-r)` for all `r > 0`. -/
theorem two_besselK0_le_exp_div_sqrt {r : ℝ} (hr : 0 < r) :
    2 * besselK0 r ≤ Real.sqrt (2 * Real.pi / r) * Real.exp (-r) := by
  have hd : (r, (0 : ℝ)) ≠ (0, 0) := fun h => hr.ne' (congrArg Prod.fst h)
  have hdist : euclidDist2D (r, 0) = r := by
    unfold euclidDist2D; simp [Real.sqrt_sq hr.le]
  have h4 := four_pi_yukawaGreen2D_eq_two_besselK0 zero_lt_one hd
  have hbd := four_pi_yukawaGreen2D_le_exp_div_sqrt zero_lt_one hd
  rw [one_mul, hdist] at h4
  rw [hdist, div_one, neg_one_mul] at hbd
  change 2 * QED2ClusteringAndTorusBosonization.besselK0 r ≤ _
  rw [← h4]
  calc 4 * Real.pi * yukawaGreen2D 1 (r, 0)
      ≤ Real.sqrt (2 * Real.pi) * (Real.exp (-r) / Real.sqrt r) := hbd
    _ = (Real.sqrt (2 * Real.pi) / Real.sqrt r) * Real.exp (-r) := by ring
    _ = Real.sqrt (2 * Real.pi / r) * Real.exp (-r) := by rw [Real.sqrt_div (by positivity)]

/-- Continuity of `besselK0` on `(0, ∞)`. -/
theorem continuousOn_besselK0 : ContinuousOn besselK0 (Set.Ioi (0 : ℝ)) := by
  intro r₀ hr₀
  have hcont : ContinuousAt besselK0 r₀ := by
    refine continuousAt_of_dominated (bound := fun u : ℝ => Real.exp (-(r₀ / 2) * Real.cosh u)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun r => (by fun_prop : Continuous _).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨r₀ / 2, half_pos hr₀, fun r hr => ?_⟩
      rw [Real.dist_eq] at hr
      have hr_lo : r₀ / 2 ≤ r := by linarith [(abs_lt.mp hr).1]
      exact Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [one_le_cosh_real u])
    · exact (integrable_exp_neg_mul_cosh (half_pos hr₀)).integrableOn
    · exact Eventually.of_forall fun u =>
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousAt
  exact hcont.continuousWithinAt

/-- **Proper-Time Representation of `besselK0`:**
for every `r > 0`, `besselK0 r = ∫ t in Set.Ioi (r / 2), Real.exp (-t - r ^ 2 / (4 * t)) / t`. -/
theorem besselK0_eq_properTime_integral {r : ℝ} (hr : 0 < r) :
    besselK0 r = ∫ t in Set.Ioi (r / 2), Real.exp (-t - r ^ 2 / (4 * t)) / t := by
  set c : ℝ := r / 2
  have hc : 0 < c := half_pos hr
  let φ : ℝ → ℝ := fun u => c * Real.exp u
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi c := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
      nlinarith
    · intro ht
      refine ⟨Real.log (t / c), Real.log_pos ((one_lt_div hc).mpr ht), ?_⟩
      rw [Real.exp_log (div_pos (lt_trans hc ht) hc), mul_div_cancel₀ _ hc.ne']
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun u _ v _ huv =>
    Real.exp_injective (mul_left_cancel₀ hc.ne' huv)
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ u) (Set.Ioi 0) u := fun u _ =>
    ((Real.hasDerivAt_exp u).const_mul c).hasDerivWithinAt
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  unfold besselK0
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hφ_pos : 0 < φ u := mul_pos hc (Real.exp_pos u)
  rw [smul_eq_mul, abs_of_pos hφ_pos, mul_div_cancel₀ _ hφ_pos.ne']
  congr 1
  rw [Real.cosh_eq, Real.exp_neg]
  dsimp [φ, c]
  field_simp [hr.ne', (Real.exp_pos u).ne']
  ring

/-- **Exact Small-Argument Asymptotic of `K₀(r)` with Explicit `O(r)` Error Bound:**
for every `0 < r ≤ 2`,
`|besselK0 r - (-Real.log (r / 2) - Real.eulerMascheroniConstant)| ≤ r / 2 + r ^ 2 / 4`. -/
theorem abs_besselK0_sub_neg_log_sub_eulerMascheroni {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    |besselK0 r - (-Real.log (r / 2) - Real.eulerMascheroniConstant)| ≤ r / 2 + r ^ 2 / 4 := by
  have hc0 : 0 < r / 2 := half_pos hr0
  have hc1 : r / 2 ≤ 1 := by linarith
  have hexp_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (1 : ℝ)) volume := by
    simpa [neg_mul, one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi (1 : ℝ)) volume := by
    refine hexp_Ioi.mono'
      ((ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
        fun t ht => (lt_trans zero_lt_one ht).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (lt_trans zero_lt_one ht).le)]
    exact div_le_self (Real.exp_pos _).le ht.le
  have hint_K_all : IntegrableOn (fun t : ℝ => Real.exp (-t - r ^ 2 / (4 * t)) / t)
      (Set.Ioi (r / 2)) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hc1]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t - r ^ 2 / (4 * t)) / t) (Set.Icc (r / 2) 1) := by
        refine ContinuousOn.div (Real.continuous_exp.comp_continuousOn ?_) continuousOn_id
          fun t ht => (lt_of_lt_of_le hc0 ht.1).ne'
        refine continuousOn_id.neg.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht => ?_)
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
        positivity
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t - r ^ 2 / (4 * t)) / t) (Set.Ioi (1 : ℝ)) := by
        refine ContinuousOn.div (Real.continuous_exp.comp_continuousOn ?_) continuousOn_id
          fun t ht => (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)).ne'
        refine continuousOn_id.neg.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht => ?_)
        have ht0 : 0 < t := lt_trans zero_lt_one (Set.mem_Ioi.mp ht)
        positivity
      refine hint_exp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
      have hnn : 0 ≤ r ^ 2 / (4 * t) := by positivity
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) ht0.le
  have hint_one_sub : IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((ContinuousOn.div (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        continuousOn_id fun t ht => ht.1.ne').aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht.1.le)]
    exact (div_le_one ht.1).mpr (by linarith)
  have hK_split : besselK0 r =
      (∫ t in Set.Ioc (r / 2) 1, Real.exp (-t - r ^ 2 / (4 * t)) / t) +
      (∫ t in Set.Ioi 1, Real.exp (-t - r ^ 2 / (4 * t)) / t) := by
    rw [besselK0_eq_properTime_integral hr0, ← Set.Ioc_union_Ioi_eq_Ioi hc1,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_K_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_K_all.mono_set (Set.Ioi_subset_Ioi hc1))]
  have hlog : -Real.log (r / 2) = ∫ t in Set.Ioc (r / 2) 1, (1 : ℝ) / t := by
    rw [← intervalIntegral.integral_of_le hc1]
    have h0 : (0 : ℝ) ∉ Set.uIcc (r / 2) 1 := by
      rw [Set.uIcc_of_le hc1]; intro h; linarith [h.1]
    simp_rw [one_div]
    rw [integral_inv h0, Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub]
  have hgamma_split : (∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-t)) / t) =
      (∫ t in Set.Ioc (0 : ℝ) (r / 2), (1 - Real.exp (-t)) / t) +
      (∫ t in Set.Ioc (r / 2) 1, (1 - Real.exp (-t)) / t) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hc0.le hc1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_one_sub.mono_set (Set.Ioc_subset_Ioc_right hc1))
        (hint_one_sub.mono_set (Set.Ioc_subset_Ioc_left hc0.le))]
  have hint_inv_c1 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t) (Set.Ioc (r / 2) 1) volume :=
    ((continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hc0 ht.1).ne').integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_et_c1 : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioc (r / 2) 1) volume :=
    ((ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
      fun t ht => (lt_of_lt_of_le hc0 ht.1).ne').integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmid_diff : (∫ t in Set.Ioc (r / 2) 1, (1 - Real.exp (-t)) / t) -
      (∫ t in Set.Ioc (r / 2) 1, (1 : ℝ) / t) =
      -(∫ t in Set.Ioc (r / 2) 1, Real.exp (-t) / t) := by
    have hfun : (fun t : ℝ => (1 - Real.exp (-t)) / t) =
        fun t : ℝ => (1 : ℝ) / t - Real.exp (-t) / t := funext fun t => sub_div _ _ _
    rw [hfun, integral_sub hint_inv_c1 hint_et_c1]; ring
  set A : ℝ := ∫ t in Set.Ioc (0 : ℝ) (r / 2), (1 - Real.exp (-t)) / t
  set B : ℝ := ∫ t in Set.Ioc (r / 2) 1, Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t
  set C : ℝ := ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t
  have hdecomp : besselK0 r - (-Real.log (r / 2) - Real.eulerMascheroniConstant) = A - B - C := by
    rw [hK_split, hlog, eulerMascheroniConstant_eq_integral, hgamma_split]
    have hB : (∫ t in Set.Ioc (r / 2) 1, Real.exp (-t - r ^ 2 / (4 * t)) / t) -
        (∫ t in Set.Ioc (r / 2) 1, Real.exp (-t) / t) = -B := by
      rw [← integral_sub (hint_K_all.mono_set Set.Ioc_subset_Ioi_self) hint_et_c1, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [show -t - r ^ 2 / (4 * t) = -t + -(r ^ 2 / (4 * t)) by ring, Real.exp_add]; ring
    have hC : (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t - r ^ 2 / (4 * t)) / t) -
        (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t) = -C := by
      rw [← integral_sub (hint_K_all.mono_set (Set.Ioi_subset_Ioi hc1)) hint_exp, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [show -t - r ^ 2 / (4 * t) = -t + -(r ^ 2 / (4 * t)) by ring, Real.exp_add]; ring
    linarith [hmid_diff, hB, hC]
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun t ht =>
    div_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith [ht.1])]) ht.1.le
  have hA_le : A ≤ r / 2 := by
    have hle := setIntegral_mono_on (hint_one_sub.mono_set (Set.Ioc_subset_Ioc_right hc1))
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun t ht => by
        have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        exact (div_le_one ht.1).mpr (by linarith)
    simpa [Measure.real_def, Real.volume_Ioc, hc0.le] using hle
  have hB_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t)
      (Set.Ioc (r / 2) 1) volume :=
    (hint_et_c1.sub (hint_K_all.mono_set Set.Ioc_subset_Ioi_self)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => by
        dsimp only [Pi.sub_apply]
        rw [show -t - r ^ 2 / (4 * t) = -t + -(r ^ 2 / (4 * t)) by ring, Real.exp_add]; ring)
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioc fun t ht => by
    have ht0 : 0 < t := lt_trans hc0 ht.1
    have hnn : 0 ≤ r ^ 2 / (4 * t) := by positivity
    have h1 : Real.exp (-(r ^ 2 / (4 * t))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) ht0.le
  have hB_le : B ≤ r / 2 := by
    have hint_rhs : IntegrableOn (fun t : ℝ => (r ^ 2 / 4) * (t ^ 2)⁻¹) (Set.Ioc (r / 2) 1) volume :=
      ((continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht =>
        pow_ne_zero 2 (lt_of_lt_of_le hc0 ht.1).ne')).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on hB_int hint_rhs measurableSet_Ioc fun t ht => by
      have ht0 : 0 < t := lt_trans hc0 ht.1
      have hnn : 0 ≤ r ^ 2 / (4 * t) := by positivity
      have h1 : 1 - Real.exp (-(r ^ 2 / (4 * t))) ≤ r ^ 2 / (4 * t) := by
        linarith [Real.add_one_le_exp (-(r ^ 2 / (4 * t)))]
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t
          ≤ 1 * (r ^ 2 / (4 * t)) / t := by
            gcongr
            exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        _ = (r ^ 2 / 4) * (t ^ 2)⁻¹ := by field_simp [ht0.ne']
    have hval : (∫ t in Set.Ioc (r / 2) 1, (r ^ 2 / 4) * (t ^ 2)⁻¹) = (r ^ 2 / 4) * (2 / r - 1) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hc1]
      have hpow : ∫ t in (r / 2)..(1 : ℝ), (t ^ 2)⁻¹ = 2 / r - 1 := by
        have hd : ∀ t ∈ Set.uIcc (r / 2) 1, HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := by
          intro t ht
          rw [Set.uIcc_of_le hc1] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hc0 ht.1).ne'
          exact ((hasDerivAt_inv ht0).neg).congr_deriv (neg_neg _)
        have hcont_inv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (r / 2) 1) :=
          (continuousOn_id.pow 2).inv₀ fun t ht => by
            rw [Set.uIcc_of_le hc1] at ht; exact pow_ne_zero 2 (lt_of_lt_of_le hc0 ht.1).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
        field_simp [hr0.ne']; ring
      rw [hpow]
    have hbound : (r ^ 2 / 4) * (2 / r - 1) ≤ r / 2 := by
      have : (r ^ 2 / 4) * (2 / r - 1) = r / 2 - r ^ 2 / 4 := by field_simp [hr0.ne']; ring
      nlinarith
    exact (hle.trans_eq hval).trans hbound
  have hC_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t)
      (Set.Ioi (1 : ℝ)) volume :=
    (hint_exp.sub (hint_K_all.mono_set (Set.Ioi_subset_Ioi hc1))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
        dsimp only [Pi.sub_apply]
        rw [show -t - r ^ 2 / (4 * t) = -t + -(r ^ 2 / (4 * t)) by ring, Real.exp_add]; ring)
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ r ^ 2 / (4 * t) := by positivity
    have h1 : Real.exp (-(r ^ 2 / (4 * t))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) ht0.le
  have hC_le : C ≤ r ^ 2 / 4 := by
    have hint_rhs : IntegrableOn (fun t : ℝ => (r ^ 2 / 4) * Real.exp (-t)) (Set.Ioi (1 : ℝ)) volume :=
      hexp_Ioi.const_mul _
    have hle := setIntegral_mono_on hC_int hint_rhs measurableSet_Ioi fun t ht => by
      have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have h1 : 1 - Real.exp (-(r ^ 2 / (4 * t))) ≤ r ^ 2 / (4 * t) := by
        linarith [Real.add_one_le_exp (-(r ^ 2 / (4 * t)))]
      have h2 : r ^ 2 / (4 * t) / t ≤ r ^ 2 / 4 := by
        rw [div_div]
        have h4t : 4 ≤ 4 * t * t := by nlinarith [ht1]
        exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) h4t
      calc Real.exp (-t) * (1 - Real.exp (-(r ^ 2 / (4 * t)))) / t
          ≤ Real.exp (-t) * (r ^ 2 / (4 * t)) / t := by gcongr
        _ = Real.exp (-t) * (r ^ 2 / (4 * t) / t) := by ring
        _ ≤ Real.exp (-t) * (r ^ 2 / 4) := by gcongr
        _ = (r ^ 2 / 4) * Real.exp (-t) := by ring
    have hval : (∫ t in Set.Ioi (1 : ℝ), (r ^ 2 / 4) * Real.exp (-t)) = (r ^ 2 / 4) * Real.exp (-1) := by
      rw [integral_const_mul]
      congr 1
      have hI := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) (1 : ℝ)
      simpa [neg_mul, one_mul] using hI
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact (hle.trans_eq hval).trans (by nlinarith [sq_nonneg r])
  rw [hdecomp, abs_le]
  constructor <;> linarith

/-- **Short-Distance Asymptotic of `exp (2 * besselK0 r)`:**
for all `0 < r ≤ 1`,
`|Real.exp (2 * besselK0 r) - 4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))| ≤ 8 * Real.exp 2 / (r * Real.exp (2 * Real.eulerMascheroniConstant))`. -/
theorem abs_exp_two_besselK0_sub_inv_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.exp (2 * besselK0 r) - 4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))| ≤
      8 * Real.exp 2 / (r * Real.exp (2 * Real.eulerMascheroniConstant)) := by
  set δ : ℝ := 2 * (besselK0 r - (-Real.log (r / 2) - Real.eulerMascheroniConstant))
  have hδ : |δ| ≤ 2 * r := by
    have h := abs_besselK0_sub_neg_log_sub_eulerMascheroni hr0 (hr1.trans one_le_two)
    dsimp [δ]; rw [abs_mul, abs_of_pos two_pos]
    nlinarith
  have hδ2 : |δ| ≤ 2 := hδ.trans (by linarith)
  have hexp_split : Real.exp (2 * besselK0 r) =
      (4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) * Real.exp δ := by
    have harg : 2 * besselK0 r = (-2 * Real.log (r / 2) - 2 * Real.eulerMascheroniConstant) + δ := by
      dsimp [δ]; ring
    rw [harg, Real.exp_add, Real.exp_sub]
    have hlog : Real.exp (-2 * Real.log (r / 2)) = 4 / r ^ 2 := by
      rw [show -2 * Real.log (r / 2) = -(2 * Real.log (r / 2)) by ring, Real.exp_neg,
        show (2 : ℝ) * Real.log (r / 2) = ((2 : ℕ) : ℝ) * Real.log (r / 2) by norm_num,
        Real.exp_nat_mul, Real.exp_log (half_pos hr0)]
      field_simp [hr0.ne']; ring
    rw [hlog, div_div]
  have hsub_exp : |Real.exp δ - 1| ≤ |δ| * Real.exp 2 := by
    have h1 : ∀ u : ℝ, 0 ≤ u → Real.exp u - 1 ≤ u * Real.exp u := fun u _ => by
      have hneg : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg (by linarith [Real.one_le_exp h]), abs_of_nonneg h]
      exact (h1 δ h).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [abs_of_nonneg h])) h)
    · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h]), abs_of_nonpos h]
      have hle1 : 1 - Real.exp δ ≤ -δ := by linarith [Real.add_one_le_exp δ]
      have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      nlinarith
  rw [hexp_split, show (4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) * Real.exp δ -
      4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant)) =
      (4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) * (Real.exp δ - 1) by ring,
    abs_mul, abs_of_pos (by positivity)]
  calc (4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) * |Real.exp δ - 1|
      ≤ (4 / (r ^ 2 * Real.exp (2 * Real.eulerMascheroniConstant))) * (2 * r * Real.exp 2) := by
        gcongr; exact hsub_exp.trans (mul_le_mul_of_nonneg_right hδ (Real.exp_pos 2).le)
    _ = 8 * Real.exp 2 / (r * Real.exp (2 * Real.eulerMascheroniConstant)) := by
        field_simp [hr0.ne', (Real.exp_pos _).ne']; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation
