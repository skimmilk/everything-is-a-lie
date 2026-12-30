/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.LatticePartialFractions
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Harmonic-vs-Hyperbolic Asymptotics & Massive Exponential Tail Decay

Proves the two analytic asymptotic estimates entering the infinite-volume limit of the 2D
Schwinger chiral condensate:

1. **Exact Non-Asymptotic Sandwich & Limit (`harmonicSubHypot`, `harmonicSubHypot_sub_log_bounds`,
   `tendsto_harmonicSubHypot_sub_log`):**
   for `F(μ) = ∑'_{k : ℕ} (1 / (k + 1) - 1 / √((k + 1)² + μ²))`, proves via the Mean Value Theorem
   on `log(x + √(x² + μ²))` and Mathlib's `Real.tendsto_harmonic_sub_log` that for every `μ > 0`,
   `γ - log 2 ≤ F(μ) - log μ ≤ γ - log 2 + log(1/μ + √(1/μ² + 1))`, hence
   `F(μ) - log μ → γ - log 2` as `μ → ∞`.
2. **Exponential Coth Tail Decay (`expCothTail`, `summable_expCothTail`,
   `tendsto_expCothTail_zero`):**
   proves that the massive exponential correction tail vanishes exponentially fast as `μ → ∞` for
   every fixed aspect ratio `ρ > 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real BigOperators
open Filter _root_.Topology

noncomputable section

/-! ### 1. Harmonic-vs-Hyperbolic Asymptotic `F(μ) - log μ → γ - log 2` -/

/-- Pure dimensionless difference `F(μ) = ∑'_{k : ℕ} (1 / (k + 1) - 1 / √((k + 1)² + μ²))`. -/
def harmonicSubHypot (μ : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))

private lemma le_sqrt_sq_add_sq {x μ : ℝ} (hx : 0 ≤ x) : x ≤ Real.sqrt (x ^ 2 + μ ^ 2) :=
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (x ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg μ])

lemma harmonicSubHypot_term_nonneg (μ : ℝ) (k : ℕ) :
    0 ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hk (le_sqrt_sq_add_sq hk.le))

lemma summable_harmonicSubHypot (μ : ℝ) :
    Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) := by
  have hbase : Summable (fun k : ℕ => (μ ^ 2 / 2) * (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    refine Summable.mul_left _ ?_
    rw [summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ 3)⁻¹) 1]
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (harmonicSubHypot_term_nonneg μ) (fun k => ?_) hbase
  set x : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  set r : ℝ := Real.sqrt (x ^ 2 + μ ^ 2)
  have hr : x ≤ r := le_sqrt_sq_add_sq hx.le
  have hr_pos : 0 < r := lt_of_lt_of_le hx hr
  have hr_sq : r ^ 2 = x ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hrat : 1 / x - 1 / r = μ ^ 2 / (x * r * (r + x)) := by
    have hdiff : (r - x) * (r + x) = μ ^ 2 := by nlinarith [hr_sq]
    field_simp [hx.ne', hr_pos.ne', (show r + x ≠ 0 by linarith)]
    linarith
  rw [hrat]
  have hden : 2 * x ^ 3 ≤ x * r * (r + x) := by nlinarith [hx, hr]
  calc μ ^ 2 / (x * r * (r + x))
      ≤ μ ^ 2 / (2 * x ^ 3) := div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) hden
    _ = μ ^ 2 / 2 * (x ^ 3)⁻¹ := by field_simp [hx.ne']

private lemma hasDerivAt_log_add_sqrt_sq_add {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 + μ ^ 2)))
      (1 / Real.sqrt (x ^ 2 + μ ^ 2)) x := by
  have hrad : 0 < x ^ 2 + μ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + μ ^ 2) := Real.sqrt_pos.mpr hrad
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 + μ ^ 2) := by
    have habs : |x| < Real.sqrt (x ^ 2 + μ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos hμ])
    linarith [neg_abs_le x]
  have hd_sq : HasDerivAt (fun t : ℝ => t ^ 2 + μ ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (μ ^ 2))
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + μ ^ 2))
      (2 * x / (2 * Real.sqrt (x ^ 2 + μ ^ 2))) x :=
    hd_sq.sqrt hrad.ne'
  have hd_inner : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 + μ ^ 2))
      (1 + 2 * x / (2 * Real.sqrt (x ^ 2 + μ ^ 2))) x :=
    (hasDerivAt_id x).add hd_sqrt
  have hd_log := hd_inner.log hsum_pos.ne'
  have hsimp : (1 + 2 * x / (2 * Real.sqrt (x ^ 2 + μ ^ 2))) / (x + Real.sqrt (x ^ 2 + μ ^ 2)) =
      1 / Real.sqrt (x ^ 2 + μ ^ 2) := by
    field_simp [hsqrt_pos.ne', hsum_pos.ne']; ring
  rwa [hsimp] at hd_log

private lemma harmonic_cast_eq_sum_range (N : ℕ) :
    (harmonic N : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp [one_div]

private lemma sqrt_div_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt a / b = Real.sqrt (a / b ^ 2) := by
  calc Real.sqrt a / b
      = Real.sqrt a / Real.sqrt (b ^ 2) := by rw [Real.sqrt_sq hb.le]
    _ = Real.sqrt (a / b ^ 2) := (Real.sqrt_div ha (b ^ 2)).symm

/-- **Exact Non-Asymptotic Sandwich for `harmonicSubHypot μ - log μ`:**
for EVERY `μ > 0`,
`γ - log 2 ≤ harmonicSubHypot μ - log μ ≤ γ - log 2 + log(1/μ + √(1/μ² + 1))`. -/
theorem harmonicSubHypot_sub_log_bounds {μ : ℝ} (hμ : 0 < μ) :
    Real.eulerMascheroniConstant - Real.log 2 ≤ harmonicSubHypot μ - Real.log μ ∧
    harmonicSubHypot μ - Real.log μ ≤
      Real.eulerMascheroniConstant - Real.log 2 + Real.log (1 / μ + Real.sqrt (1 / μ ^ 2 + 1)) := by
  let A : ℝ → ℝ := fun t => Real.log (t + Real.sqrt (t ^ 2 + μ ^ 2))
  have hmvt_le : ∀ (a b : ℝ), 0 ≤ a → a < b →
      (b - a) / Real.sqrt (b ^ 2 + μ ^ 2) ≤ A b - A a ∧
      A b - A a ≤ (b - a) / Real.sqrt (a ^ 2 + μ ^ 2) := fun a b ha hab => by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope A (fun t => 1 / Real.sqrt (t ^ 2 + μ ^ 2))
      hab (fun t _ => (hasDerivAt_log_add_sqrt_sq_add hμ t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_log_add_sqrt_sq_add hμ t)
    have hdiff : A b - A a = (b - a) / Real.sqrt (ξ ^ 2 + μ ^ 2) := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba] at hslope ⊢
      linarith
    rw [hdiff]
    have hξ0 : 0 ≤ ξ := le_trans ha hξ.1.le
    have hsq1 : a ^ 2 + μ ^ 2 ≤ ξ ^ 2 + μ ^ 2 := by nlinarith [hξ.1, ha]
    have hsq2 : ξ ^ 2 + μ ^ 2 ≤ b ^ 2 + μ ^ 2 := by nlinarith [hξ.2, hξ0]
    exact ⟨div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hsq2),
      div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hsq1)⟩
  have hstep_upper : ∀ k : ℕ, 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) ≤ A (k + 1) - A k := fun k => by
    have h := (hmvt_le k (k + 1) (Nat.cast_nonneg k) (by linarith)).1
    have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
    rw [hsub] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hstep_lower : ∀ k : ℕ, A (k + 2) - A (k + 1) ≤ 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := fun k => by
    have h := (hmvt_le (k + 1) (k + 2) (by positivity) (by linarith)).2
    have hsub : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
    rw [hsub] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_bounds : ∀ N : ℕ,
      (harmonic N : ℝ) - (A N - A 0) ≤
        ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) ∧
      ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) ≤
        (harmonic N : ℝ) - (A (N + 1) - A 1) := fun N => by
    have hup : ∑ k ∈ Finset.range N, 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) ≤ A N - A 0 := by
      calc ∑ k ∈ Finset.range N, 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)
          ≤ ∑ k ∈ Finset.range N, (A ((k + 1 : ℕ) : ℝ) - A (k : ℝ)) :=
            Finset.sum_le_sum fun k _ => by simpa [Nat.cast_add, Nat.cast_one] using hstep_upper k
        _ = A N - A 0 := by simpa using Finset.sum_range_sub (fun n : ℕ => A (n : ℝ)) N
    have hlo : A (N + 1) - A 1 ≤ ∑ k ∈ Finset.range N, 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := by
      calc A (N + 1) - A 1
          = ∑ k ∈ Finset.range N, (A (((k + 1) + 1 : ℕ) : ℝ) - A ((k + 1 : ℕ) : ℝ)) := by
            simpa [Nat.cast_add, Nat.cast_one] using
              (Finset.sum_range_sub (fun n : ℕ => A ((n + 1 : ℕ) : ℝ)) N).symm
        _ ≤ ∑ k ∈ Finset.range N, 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) :=
            Finset.sum_le_sum fun k _ => by
              have h2 : (((k + 1) + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
              have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              rw [h2, h1]
              simpa [Nat.cast_add, Nat.cast_one] using hstep_lower k
    rw [Finset.sum_sub_distrib, ← harmonic_cast_eq_sum_range]
    exact ⟨by linarith, by linarith⟩
  have hlim_F : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)))
      atTop (nhds (harmonicSubHypot μ)) :=
    (summable_harmonicSubHypot μ).hasSum.tendsto_sum_nat
  have hA0 : A 0 = Real.log μ := by
    dsimp [A]; rw [sq, zero_mul, zero_add, zero_add, Real.sqrt_sq hμ.le]
  have hA_asymp : ∀ (c : ℝ),
      Tendsto (fun N : ℕ => A ((N : ℝ) + c) - Real.log ((N : ℝ) + c)) atTop (nhds (Real.log 2)) := fun c => by
    have hrew : ∀ᶠ N : ℕ in atTop,
        A ((N : ℝ) + c) - Real.log ((N : ℝ) + c) =
          Real.log (1 + Real.sqrt (1 + (μ / ((N : ℝ) + c)) ^ 2)) := by
      filter_upwards [eventually_gt_atTop (Nat.ceil (max 0 (-c)) + 1)] with N hN
      have hNc : 0 < (N : ℝ) + c := by
        have h1 : (Nat.ceil (max 0 (-c)) : ℝ) < (N : ℝ) := by
          exact_mod_cast (show Nat.ceil (max 0 (-c)) < N by omega)
        have h2 : max 0 (-c) ≤ (Nat.ceil (max 0 (-c)) : ℝ) := Nat.le_ceil _
        linarith [le_max_right (0 : ℝ) (-c)]
      have hpos1 : 0 < ((N : ℝ) + c) + Real.sqrt (((N : ℝ) + c) ^ 2 + μ ^ 2) := by positivity
      dsimp [A]
      rw [← Real.log_div hpos1.ne' hNc.ne']
      congr 1
      have hsqrt_div : Real.sqrt (((N : ℝ) + c) ^ 2 + μ ^ 2) / ((N : ℝ) + c) =
          Real.sqrt (1 + (μ / ((N : ℝ) + c)) ^ 2) := by
        rw [sqrt_div_pos (by positivity) hNc]
        congr 1; field_simp [hNc.ne']
      rw [add_div, div_self hNc.ne', hsqrt_div]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hinv : Tendsto (fun N : ℕ => μ / ((N : ℝ) + c)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrad : Tendsto (fun N : ℕ => 1 + Real.sqrt (1 + (μ / ((N : ℝ) + c)) ^ 2)) atTop (nhds 2) := by
      have h1 : Tendsto (fun N : ℕ => 1 + (μ / ((N : ℝ) + c)) ^ 2) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)
      have h2 : Tendsto (fun N : ℕ => Real.sqrt (1 + (μ / ((N : ℝ) + c)) ^ 2)) atTop (nhds 1) := by
        simpa [Function.comp_def, Real.sqrt_one] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp h1)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add h2
    exact (Real.continuousAt_log two_ne_zero).tendsto.comp hrad
  have hlim_lo : Tendsto (fun N : ℕ => (harmonic N : ℝ) - (A N - A 0)) atTop
      (nhds (Real.eulerMascheroniConstant - Real.log 2 + Real.log μ)) := by
    have heq : (fun N : ℕ => (harmonic N : ℝ) - (A N - A 0)) =
        fun N => ((harmonic N : ℝ) - Real.log N) - (A ((N : ℝ) + 0) - Real.log ((N : ℝ) + 0)) + Real.log μ :=
      funext fun N => by rw [add_zero, hA0]; ring
    rw [heq]
    exact (Real.tendsto_harmonic_sub_log.sub (hA_asymp 0)).add tendsto_const_nhds
  have hlim_hi : Tendsto (fun N : ℕ => (harmonic N : ℝ) - (A (N + 1) - A 1)) atTop
      (nhds (Real.eulerMascheroniConstant - Real.log 2 + A 1)) := by
    have heq : (fun N : ℕ => (harmonic N : ℝ) - (A (N + 1) - A 1)) =
        fun N => ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1)) -
          (A ((N : ℝ) + 1) - Real.log ((N : ℝ) + 1)) + A 1 :=
      funext fun N => by ring
    rw [heq]
    exact (Real.tendsto_harmonic_sub_log_add_one.sub (hA_asymp 1)).add tendsto_const_nhds
  have hlo_ineq : Real.eulerMascheroniConstant - Real.log 2 + Real.log μ ≤ harmonicSubHypot μ :=
    le_of_tendsto_of_tendsto hlim_lo hlim_F (Eventually.of_forall fun N => (hsum_bounds N).1)
  have hhi_ineq : harmonicSubHypot μ ≤ Real.eulerMascheroniConstant - Real.log 2 + A 1 :=
    le_of_tendsto_of_tendsto hlim_F hlim_hi (Eventually.of_forall fun N => (hsum_bounds N).2)
  have hA1_sub : A 1 - Real.log μ = Real.log (1 / μ + Real.sqrt (1 / μ ^ 2 + 1)) := by
    dsimp [A]
    have hpos1 : 0 < 1 + Real.sqrt (1 ^ 2 + μ ^ 2) := by positivity
    rw [← Real.log_div hpos1.ne' hμ.ne']
    congr 1
    have hsqrt_div : Real.sqrt (1 ^ 2 + μ ^ 2) / μ = Real.sqrt (1 / μ ^ 2 + 1) := by
      rw [sqrt_div_pos (by positivity) hμ]
      congr 1; field_simp [hμ.ne']
    rw [add_div, hsqrt_div]
  exact ⟨by linarith, by linarith⟩

/-- **Exact Harmonic-vs-Hyperbolic Limit:**
`harmonicSubHypot μ - log μ → γ - log 2` as `μ → ∞`. -/
theorem tendsto_harmonicSubHypot_sub_log :
    Tendsto (fun μ : ℝ => harmonicSubHypot μ - Real.log μ) atTop
      (nhds (Real.eulerMascheroniConstant - Real.log 2)) := by
  have hupper : Tendsto (fun μ : ℝ =>
      Real.eulerMascheroniConstant - Real.log 2 + Real.log (1 / μ + Real.sqrt (1 / μ ^ 2 + 1)))
      atTop (nhds (Real.eulerMascheroniConstant - Real.log 2)) := by
    have hinv : Tendsto (fun μ : ℝ => (1 : ℝ) / μ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv2 : Tendsto (fun μ : ℝ => (1 : ℝ) / μ ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have harg : Tendsto (fun μ : ℝ => 1 / μ + Real.sqrt (1 / μ ^ 2 + 1)) atTop (nhds 1) := by
      have h1 : Tendsto (fun μ : ℝ => 1 / μ ^ 2 + 1) atTop (nhds 1) := by
        simpa using hinv2.add (tendsto_const_nhds (x := (1 : ℝ)))
      have h2 : Tendsto (fun μ : ℝ => Real.sqrt (1 / μ ^ 2 + 1)) atTop (nhds 1) := by
        simpa [Function.comp_def, Real.sqrt_one] using
          Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa using hinv.add h2
    have hlog : Tendsto (fun μ : ℝ => Real.log (1 / μ + Real.sqrt (1 / μ ^ 2 + 1))) atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      simpa [Function.comp_def, Real.log_one] using hc
    simpa using (tendsto_const_nhds (x := Real.eulerMascheroniConstant - Real.log 2)).add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ using (harmonicSubHypot_sub_log_bounds hμ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ using (harmonicSubHypot_sub_log_bounds hμ).2

/-! ### 2. Exponential Massive Coth Tail & Decay as `μ → ∞` -/

/-- Exponentially decaying massive coth tail at aspect ratio `ρ > 0` and dimensionless mass `μ > 0`. -/
def expCothTail (ρ μ : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
    (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) *
      (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))))

lemma summable_expCothTail {ρ μ : ℝ} (hρ : 0 < ρ) :
    Summable (fun k : ℕ =>
      2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
        (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) *
          (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2))))) := by
  have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_eta_log_series hρ)
  · have hrad : (1 : ℝ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := by
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      exact hk.trans (le_sqrt_sq_add_sq (by linarith))
    have hlt : Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hden : 0 < 1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) := by
      linarith
    positivity
  · set x : ℝ := ((k + 1 : ℕ) : ℝ)
    set r : ℝ := Real.sqrt (x ^ 2 + μ ^ 2)
    have hx : 0 < x := by dsimp [x]; positivity
    have hxr : x ≤ r := le_sqrt_sq_add_sq hx.le
    have hexp_le : Real.exp (-2 * Real.pi * ρ * r) ≤ Real.exp (-2 * Real.pi * ρ * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hx_lt : Real.exp (-2 * Real.pi * ρ * x) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * ρ * x) := by linarith
    have hden_le : x * (1 - Real.exp (-2 * Real.pi * ρ * x)) ≤ r * (1 - Real.exp (-2 * Real.pi * ρ * r)) := by
      nlinarith
    calc 2 * Real.exp (-2 * Real.pi * ρ * r) / (r * (1 - Real.exp (-2 * Real.pi * ρ * r)))
        ≤ 2 * Real.exp (-2 * Real.pi * ρ * x) / (r * (1 - Real.exp (-2 * Real.pi * ρ * r))) :=
          div_le_div_of_nonneg_right (by linarith) (by nlinarith)
      _ ≤ 2 * Real.exp (-2 * Real.pi * ρ * x) / (x * (1 - Real.exp (-2 * Real.pi * ρ * x))) :=
          div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden_le

/-- The massive exponential coth tail vanishes as `μ → ∞` for every fixed `ρ > 0`. -/
theorem tendsto_expCothTail_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (expCothTail ρ) atTop (nhds 0) := by
  have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2_lt : Real.exp (-2 * Real.pi * ρ) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  set C : ℝ := (2 / (1 - Real.exp (-2 * Real.pi * ρ))) * ∑' k : ℕ, q ^ (k + 1)
  have hq_sum : Summable (fun k : ℕ => q ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left q).congr fun k => (pow_succ' q k).symm
  have hbound : ∀ μ : ℝ, 1 ≤ μ →
      0 ≤ expCothTail ρ μ ∧ expCothTail ρ μ ≤ C * Real.exp (-Real.pi * ρ * μ) := fun μ hμ => by
    constructor
    · refine tsum_nonneg fun k => ?_
      have hrad : (1 : ℝ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) := by
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        exact hk.trans (le_sqrt_sq_add_sq (by linarith))
      have hlt : Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have hden : 0 < 1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) := by
        linarith
      positivity
    · have hterm_le : ∀ k : ℕ,
          2 * Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)) /
            (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2) *
              (1 - Real.exp (-2 * Real.pi * ρ * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2 + μ ^ 2)))) ≤
          (2 / (1 - Real.exp (-2 * Real.pi * ρ)) * Real.exp (-Real.pi * ρ * μ)) * q ^ (k + 1) := fun k => by
        set x : ℝ := ((k + 1 : ℕ) : ℝ)
        set r : ℝ := Real.sqrt (x ^ 2 + μ ^ 2)
        have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        have hr1 : 1 ≤ r := hx1.trans (le_sqrt_sq_add_sq (by linarith))
        have hsum_le : (x + μ) / 2 ≤ r := by
          calc (x + μ) / 2
              = Real.sqrt (((x + μ) / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (x ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - μ)])
        have hexp_le : Real.exp (-2 * Real.pi * ρ * r) ≤ Real.exp (-Real.pi * ρ * μ) * q ^ (k + 1) := by
          have hqpow : q ^ (k + 1) = Real.exp (-Real.pi * ρ * x) := by
            dsimp [q, x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hqpow, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hden_ge : 1 - Real.exp (-2 * Real.pi * ρ) ≤ r * (1 - Real.exp (-2 * Real.pi * ρ * r)) := by
          have hexp1 : Real.exp (-2 * Real.pi * ρ * r) ≤ Real.exp (-2 * Real.pi * ρ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          nlinarith [show 0 < 1 - Real.exp (-2 * Real.pi * ρ) by linarith]
        calc 2 * Real.exp (-2 * Real.pi * ρ * r) / (r * (1 - Real.exp (-2 * Real.pi * ρ * r)))
            ≤ 2 * (Real.exp (-Real.pi * ρ * μ) * q ^ (k + 1)) / (1 - Real.exp (-2 * Real.pi * ρ)) :=
              (div_le_div_of_nonneg_right (by linarith) (by linarith [show 0 < 1 - Real.exp (-2 * Real.pi * ρ) by linarith])).trans
                (div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge)
          _ = (2 / (1 - Real.exp (-2 * Real.pi * ρ)) * Real.exp (-Real.pi * ρ * μ)) * q ^ (k + 1) := by ring
      have htsum_le := (summable_expCothTail (μ := μ) hρ).tsum_le_tsum hterm_le (hq_sum.mul_left _)
      rw [tsum_mul_left] at htsum_le
      calc expCothTail ρ μ
          ≤ 2 / (1 - Real.exp (-2 * Real.pi * ρ)) * Real.exp (-Real.pi * ρ * μ) * ∑' k : ℕ, q ^ (k + 1) := htsum_le
        _ = C * Real.exp (-Real.pi * ρ * μ) := by dsimp [C]; ring
  have hlim_hi : Tendsto (fun μ : ℝ => C * Real.exp (-Real.pi * ρ * μ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun μ : ℝ => Real.exp (-Real.pi * ρ * μ)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa [mul_zero] using h1.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ using (hbound μ hμ).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ using (hbound μ hμ).2

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
