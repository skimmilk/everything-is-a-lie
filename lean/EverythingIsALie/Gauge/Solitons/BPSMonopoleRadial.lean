/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Prasad-Sommerfield Radial Profiles, Bogomolny ODEs, Asymptotics, and Radial Integral

First-principles analytic properties of the Prasad-Sommerfield BPS monopole radial profile
functions for every Higgs VEV `v > 0`:

1. `psH v r = v r / tanh(v r) - 1` (`psH v 0 = 0`) and `psK v r = v r / sinh(v r)`
   (`psK v 0 = 1`), with exact first-order Bogomolny radial ODEs via `HasDerivAt`:
   `r K'(r) = -K(r) H(r)` and `r H'(r) = H(r) + 1 - K(r)²`.
2. Exact boundary asymptotics as `r → 0⁺` (`H_v(r)/r → 0`, `(1 - K_v(r))/r² → v²/6`,
   `H_v(r)(1 - K_v(r)²)/r → 0`) and as `r → +∞` (`H_v(r)/r → v`, `K_v(r) → 0`,
   `H_v(r)(1 - K_v(r)²)/r → v`).
3. Exact radial energy density `radialEnergy v r`, exact total-derivative antiderivative
   `radialAntideriv v r = H_v(r) (1 - K_v(r)²) / r`, integrability of `r² radialEnergy v r`
   on `(0, ∞)`, and exact radial integral `∫_0^∞ r² radialEnergy v r dr = v`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSMonopole3D

open scoped Topology
open MeasureTheory Real Filter Set

/-! ## Section 1: Radial Profile Definitions and First-Order Bogomolny ODEs -/

/-- Prasad-Sommerfield Higgs radial profile `H_v(r) = v r / tanh(v r) - 1` (`H_v(0) = 0`). -/
def psH (v r : ℝ) : ℝ :=
  if r = 0 then 0 else (v * r) * Real.cosh (v * r) / Real.sinh (v * r) - 1

/-- Prasad-Sommerfield gauge radial profile `K_v(r) = v r / sinh(v r)` (`K_v(0) = 1`). -/
def psK (v r : ℝ) : ℝ :=
  if r = 0 then 1 else (v * r) / Real.sinh (v * r)

lemma psH_zero (v : ℝ) : psH v 0 = 0 := by simp [psH]
lemma psK_zero (v : ℝ) : psK v 0 = 1 := by simp [psK]

lemma psH_of_ne_zero (v : ℝ) {r : ℝ} (hr : r ≠ 0) :
    psH v r = (v * r) * Real.cosh (v * r) / Real.sinh (v * r) - 1 := by simp [psH, hr]

lemma psK_of_ne_zero (v : ℝ) {r : ℝ} (hr : r ≠ 0) :
    psK v r = (v * r) / Real.sinh (v * r) := by simp [psK, hr]

lemma psH_eq_tanh (v : ℝ) {r : ℝ} (hr : r ≠ 0) :
    psH v r = v * r / Real.tanh (v * r) - 1 := by
  rw [psH_of_ne_zero v hr, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]

lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Exact derivative of the gauge profile `psK v` for `v > 0` and `r > 0`. -/
theorem hasDerivAt_psK {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    HasDerivAt (psK v) (-(psK v r * psH v r) / r) r := by
  have hu : 0 < v * r := mul_pos hv hr
  have hs : Real.sinh (v * r) ≠ 0 := (sinh_pos_of_pos hu).ne'
  have hnum : HasDerivAt (fun t => v * t) v r := by simpa using (hasDerivAt_id' r).const_mul v
  have hden : HasDerivAt (fun t => Real.sinh (v * t)) (Real.cosh (v * r) * v) r :=
    (Real.hasDerivAt_sinh (v * r)).comp r hnum
  have hdiv : HasDerivAt (fun t => (v * t) / Real.sinh (v * t))
      ((v * Real.sinh (v * r) - (v * r) * (Real.cosh (v * r) * v)) / Real.sinh (v * r) ^ 2) r :=
    hnum.fun_div hden hs
  have heq : psK v =ᶠ[𝓝 r] fun t => (v * t) / Real.sinh (v * t) := by
    filter_upwards [eventually_ne_nhds hr.ne'] with t ht
    exact psK_of_ne_zero v ht
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [psK_of_ne_zero v hr.ne', psH_of_ne_zero v hr.ne']
  field_simp [hs, hr.ne']; ring

/-- Exact derivative of the Higgs profile `psH v` for `v > 0` and `r > 0`. -/
theorem hasDerivAt_psH {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    HasDerivAt (psH v) ((psH v r + 1 - (psK v r) ^ 2) / r) r := by
  have hu : 0 < v * r := mul_pos hv hr
  have hs : Real.sinh (v * r) ≠ 0 := (sinh_pos_of_pos hu).ne'
  have hlin : HasDerivAt (fun t => v * t) v r := by simpa using (hasDerivAt_id' r).const_mul v
  have hcosh : HasDerivAt (fun t => Real.cosh (v * t)) (Real.sinh (v * r) * v) r :=
    (Real.hasDerivAt_cosh (v * r)).comp r hlin
  have hsinh : HasDerivAt (fun t => Real.sinh (v * t)) (Real.cosh (v * r) * v) r :=
    (Real.hasDerivAt_sinh (v * r)).comp r hlin
  have hnum := hlin.fun_mul hcosh
  have hsub := (hnum.fun_div hsinh hs).sub_const 1
  have heq : psH v =ᶠ[𝓝 r] fun t => (v * t) * Real.cosh (v * t) / Real.sinh (v * t) - 1 := by
    filter_upwards [eventually_ne_nhds hr.ne'] with t ht
    exact psH_of_ne_zero v ht
  refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [psH_of_ne_zero v hr.ne', psK_of_ne_zero v hr.ne']
  have hcs : Real.cosh (v * r) ^ 2 = Real.sinh (v * r) ^ 2 + 1 := by linarith [Real.cosh_sq (v * r)]
  field_simp [hs, hr.ne']
  rw [hcs]; ring

/-- First-order Bogomolny radial ODE for `psK`: `r K'(r) = -K(r) H(r)`. -/
theorem psK_bogomolny_ode {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    r * deriv (psK v) r = -psK v r * psH v r := by
  rw [(hasDerivAt_psK hv hr).deriv]; field_simp [hr.ne']

/-- First-order Bogomolny radial ODE for `psH`: `r H'(r) = H(r) + 1 - K(r)²`. -/
theorem psH_bogomolny_ode {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    r * deriv (psH v) r = psH v r + 1 - (psK v r) ^ 2 := by
  rw [(hasDerivAt_psH hv hr).deriv]; field_simp [hr.ne']

/-! ## Section 2: Positivity and Boundary Asymptotics (`r → 0⁺` and `r → +∞`) -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hd : ∀ x ∈ Icc 0 b, 0 ≤ f' x) :
    ∀ x ∈ Icc 0 b, 0 ≤ f x := by
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hf x).deriv]; exact hd x (interior_subset hx))
  intro x hx
  exact h0.trans (hmono ⟨le_rfl, hb⟩ hx hx.1)

private lemma sinh_cosh_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u + u ^ 3 / 6 ≤ Real.sinh u ∧ Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 60 ∧
    1 + u ^ 2 / 2 ≤ Real.cosh u ∧ Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 12 := by
  have hcosh1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cosh x - 1 := fun x _ => by
    linarith [Real.one_le_cosh x]
  have hsinh_ge_u : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sinh x - x :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x)) (by simp) hcosh1
  have hcosh_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cosh x - 1 - x ^ 2 / 2 :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => by
        have h := ((Real.hasDerivAt_cosh x).sub_const 1).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
        exact h.congr_deriv (by ring))
      (by simp) hsinh_ge_u
  have hsinh_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sinh x - x - x ^ 3 / 6 :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => by
        have h := ((Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x)).fun_sub
          ((hasDerivAt_pow 3 x).div_const 6)
        exact h.congr_deriv (by ring))
      (by simp) hcosh_lb
  have hcosh_le2 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 - Real.cosh x := fun x hx => by
    rw [Real.cosh_eq]
    have he1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    have he2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    linarith [Real.exp_one_lt_d9]
  have hsinh_le2u : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * x - Real.sinh x :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => by
        have h := ((hasDerivAt_id' x).const_mul 2).fun_sub (Real.hasDerivAt_sinh x)
        exact h.congr_deriv (by ring))
      (by simp) hcosh_le2
  have hcosh_le_sq : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + x ^ 2 - Real.cosh x :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => by
        have h := ((hasDerivAt_pow 2 x).const_add 1).fun_sub (Real.hasDerivAt_cosh x)
        exact h.congr_deriv (by ring))
      (by simp) hsinh_le2u
  have hsinh_le_cu : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x + x ^ 3 / 3 - Real.sinh x :=
    nonneg_of_deriv_nonneg zero_le_one
      (fun x => by
        have h := ((hasDerivAt_id' x).fun_add ((hasDerivAt_pow 3 x).div_const 3)).fun_sub
          (Real.hasDerivAt_sinh x)
        exact h.congr_deriv (by ring))
      (by simp) hcosh_le_sq
  have hcosh_ub : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x :=
    nonneg_of_deriv_nonneg (f' := fun x => x + x ^ 3 / 3 - Real.sinh x) zero_le_one
      (fun x => by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 2 + t ^ 4 / 12)
            (2 * x ^ (2 - 1) / 2 + 4 * x ^ (4 - 1) / 12) x :=
          (((hasDerivAt_pow 2 x).div_const 2).const_add 1).fun_add ((hasDerivAt_pow 4 x).div_const 12)
        exact (h1.fun_sub (Real.hasDerivAt_cosh x)).congr_deriv (by ring))
      (by simp) (fun x hx => by linarith [hsinh_le_cu x hx])
  have hsinh_ub : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x + x ^ 3 / 6 + x ^ 5 / 60 - Real.sinh x :=
    nonneg_of_deriv_nonneg (f' := fun x => 1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x) zero_le_one
      (fun x => by
        have h1 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 6 + t ^ 5 / 60)
            (1 + 3 * x ^ (3 - 1) / 6 + 5 * x ^ (5 - 1) / 60) x :=
          ((hasDerivAt_id' x).fun_add ((hasDerivAt_pow 3 x).div_const 6)).fun_add
            ((hasDerivAt_pow 5 x).div_const 60)
        exact (h1.fun_sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring))
      (by simp) hcosh_ub
  have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
  exact ⟨by linarith [hsinh_lb u hmem], by linarith [hsinh_ub u hmem],
    by linarith [hcosh_lb u hmem], by linarith [hcosh_ub u hmem]⟩

lemma psH_pos_of_pos {v r : ℝ} (hv : 0 < v) (hr : 0 < r) : 0 < psH v r := by
  have hu : 0 < v * r := mul_pos hv hr
  have hs : 0 < Real.sinh (v * r) := sinh_pos_of_pos hu
  have hstrict : 0 < (v * r) * Real.cosh (v * r) - Real.sinh (v * r) := by
    have hmono : StrictMonoOn (fun x => x * Real.cosh x - Real.sinh x) (Icc 0 (v * r)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (v * r))
        (fun x _ => by fun_prop)
        (fun x hx => by
          have hxpos : 0 < x := by rw [interior_Icc] at hx; exact hx.1
          have h : HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x :=
            (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
              (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
          rw [h.deriv]
          exact mul_pos hxpos (sinh_pos_of_pos hxpos))
    simpa using hmono ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu
  rw [psH_of_ne_zero v hr.ne', sub_pos, one_lt_div hs]
  linarith

/-- Boundary asymptotics as `r → 0⁺`: `H_v(r)/r → 0`, `(1 - K_v(r))/r² → v²/6`,
and `H_v(r)(1 - K_v(r)²)/r → 0`. -/
theorem ps_asymptotics_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (fun r => psH v r / r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r => (1 - psK v r) / r ^ 2) (𝓝[>] 0) (𝓝 (v ^ 2 / 6)) ∧
    Tendsto (fun r => psH v r * (1 - (psK v r) ^ 2) / r) (𝓝[>] 0) (𝓝 0) := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ v * r ≤ 1 := by
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / v :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / v by positivity))
    filter_upwards [self_mem_nhdsWithin, hlt] with r hr0 hr1
    exact ⟨hr0, (le_div_iff₀' hv).mp hr1.le⟩
  have hH : Tendsto (fun r => psH v r / r) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun r : ℝ => v * (v * r / 3 + (v * r) ^ 3 / 12)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => v * (v * r / 3 + (v * r) ^ 3 / 12)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg (psH_pos_of_pos hv hr).le hr.le
    · filter_upwards [hsmall] with r ⟨hr, hvr⟩
      have hu : 0 < v * r := mul_pos hv hr
      have hb := sinh_cosh_bounds hu.le hvr
      have hs : 0 < Real.sinh (v * r) := sinh_pos_of_pos hu
      have hge : v * r ≤ Real.sinh (v * r) := by nlinarith [pow_nonneg hu.le 3]
      rw [psH_of_ne_zero v hr.ne']
      have hnum : (v * r) * Real.cosh (v * r) - Real.sinh (v * r) ≤
          (v * r) ^ 3 / 3 + (v * r) ^ 5 / 12 := by nlinarith [hb.1, hb.2.2.2]
      have heq : ((v * r) * Real.cosh (v * r) / Real.sinh (v * r) - 1) / r =
          v * (((v * r) * Real.cosh (v * r) - Real.sinh (v * r)) / ((v * r) * Real.sinh (v * r))) := by
        field_simp [hs.ne', hr.ne', hv.ne']
      rw [heq]; gcongr
      calc ((v * r) * Real.cosh (v * r) - Real.sinh (v * r)) / ((v * r) * Real.sinh (v * r))
          ≤ ((v * r) ^ 3 / 3 + (v * r) ^ 5 / 12) / ((v * r) * (v * r)) := by
            have hnn : 0 ≤ (v * r) ^ 3 / 3 + (v * r) ^ 5 / 12 := by positivity
            exact div_le_div₀ hnn hnum (mul_pos hu hu) (mul_le_mul_of_nonneg_left hge hu.le)
        _ = v * r / 3 + (v * r) ^ 3 / 12 := by field_simp [hu.ne']
  have hK1 : Tendsto (fun r => psK v r) (𝓝[>] 0) (𝓝 1) := by
    have hlow : Tendsto (fun r : ℝ => 1 / (1 + (v * r) ^ 2 / 6 + (v * r) ^ 4 / 60)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ => 1 / (1 + (v * r) ^ 2 / 6 + (v * r) ^ 4 / 60)) 0 := by
        fun_prop (disch := norm_num)
      simpa using (hc.continuousWithinAt (s := Ioi 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hsmall] with r ⟨hr, hvr⟩
      have hu : 0 < v * r := mul_pos hv hr
      have hb := sinh_cosh_bounds hu.le hvr
      have hs : 0 < Real.sinh (v * r) := sinh_pos_of_pos hu
      rw [psK_of_ne_zero v hr.ne', div_le_div_iff₀ (by positivity) hs]
      nlinarith [hb.2.1]
    · filter_upwards [hsmall] with r ⟨hr, hvr⟩
      have hu : 0 < v * r := mul_pos hv hr
      have hb := sinh_cosh_bounds hu.le hvr
      have hs : 0 < Real.sinh (v * r) := sinh_pos_of_pos hu
      rw [psK_of_ne_zero v hr.ne', div_le_one hs]
      nlinarith [hb.1, pow_nonneg hu.le 3]
  have hK2 : Tendsto (fun r => (1 - psK v r) / r ^ 2) (𝓝[>] 0) (𝓝 (v ^ 2 / 6)) := by
    have hq : Tendsto (fun r : ℝ => (Real.sinh (v * r) - v * r) / (v * r) ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 6)) := by
      have hup : Tendsto (fun r : ℝ => 1 / 6 + (v * r) ^ 2 / 60) (𝓝[>] 0) (𝓝 (1 / 6)) := by
        have hc : Continuous (fun r : ℝ => 1 / 6 + (v * r) ^ 2 / 60) := by fun_prop
        simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [hsmall] with r ⟨hr, hvr⟩
        have hu : 0 < v * r := mul_pos hv hr
        rw [le_div_iff₀ (pow_pos hu 3)]
        linarith [(sinh_cosh_bounds hu.le hvr).1]
      · filter_upwards [hsmall] with r ⟨hr, hvr⟩
        have hu : 0 < v * r := mul_pos hv hr
        rw [div_le_iff₀ (pow_pos hu 3)]
        linarith [(sinh_cosh_bounds hu.le hvr).2.1]
    have hprod := (tendsto_const_nhds (x := v ^ 2)).mul (hq.mul hK1)
    have hlim : v ^ 2 * (1 / 6 * 1) = v ^ 2 / 6 := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hu : 0 < v * r := mul_pos hv hr0
    have hs : Real.sinh (v * r) ≠ 0 := (sinh_pos_of_pos hu).ne'
    rw [psK_of_ne_zero v hr0.ne']
    field_simp [hs, hr0.ne', hv.ne']
  have hF : Tendsto (fun r => psH v r * (1 - (psK v r) ^ 2) / r) (𝓝[>] 0) (𝓝 0) := by
    have hmul := hH.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hK1.pow 2))
    simpa [mul_div_right_comm] using hmul
  exact ⟨hH, hK2, hF⟩

/-- Boundary asymptotics as `r → +∞`: `H_v(r)/r → v`, `K_v(r) → 0`,
and `H_v(r)(1 - K_v(r)²)/r → v`. -/
theorem ps_asymptotics_atTop {v : ℝ} (hv : 0 < v) :
    Tendsto (fun r => psH v r / r) atTop (𝓝 v) ∧
    Tendsto (fun r => psK v r) atTop (𝓝 0) ∧
    Tendsto (fun r => psH v r * (1 - (psK v r) ^ 2) / r) atTop (𝓝 v) := by
  have hvr : Tendsto (fun r : ℝ => v * r) atTop atTop :=
    Tendsto.const_mul_atTop hv tendsto_id
  have h2vr : Tendsto (fun r : ℝ => 2 * (v * r)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos hvr
  have hexp2 : Tendsto (fun r : ℝ => Real.exp (-(2 * (v * r)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h2vr
  have hcoth : Tendsto (fun r : ℝ => Real.cosh (v * r) / Real.sinh (v * r)) atTop (𝓝 1) := by
    have hratio : Tendsto (fun r : ℝ =>
        (1 + Real.exp (-(2 * (v * r)))) / (1 - Real.exp (-(2 * (v * r))))) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp2).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2) (by norm_num)
      simpa [Pi.div_def] using h
    refine hratio.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hr0 : 0 < r := hr
    have hu : 0 < v * r := mul_pos hv hr0
    have he : Real.exp (v * r) ≠ 0 := (Real.exp_pos _).ne'
    have hden : Real.exp (v * r) - (Real.exp (v * r))⁻¹ ≠ 0 := by
      have h1 : (Real.exp (v * r))⁻¹ < Real.exp (v * r) := by
        rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h1ne : 1 - ((Real.exp (v * r)) ^ 2)⁻¹ ≠ 0 := by
      have h1 : 1 < Real.exp (v * r) := Real.one_lt_exp_iff.mpr hu
      have h2 : 1 < (Real.exp (v * r)) ^ 2 := by nlinarith
      have h3 : ((Real.exp (v * r)) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      linarith
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg,
      show 2 * (v * r) = v * r + v * r by ring, Real.exp_add, ← sq]
    field_simp [he, hden, h1ne]
  have hH : Tendsto (fun r => psH v r / r) atTop (𝓝 v) := by
    have h1 : Tendsto (fun r : ℝ => v * (Real.cosh (v * r) / Real.sinh (v * r)) - 1 / r)
        atTop (𝓝 v) := by
      simpa using ((tendsto_const_nhds (x := v)).mul hcoth).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    refine h1.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hr0 : 0 < r := hr
    rw [psH_of_ne_zero v hr0.ne']
    have hs : Real.sinh (v * r) ≠ 0 := (sinh_pos_of_pos (mul_pos hv hr0)).ne'
    field_simp [hs, hr0.ne']
  have hK : Tendsto (fun r => psK v r) atTop (𝓝 0) := by
    have hue : Tendsto (fun r : ℝ => (v * r) * Real.exp (-(v * r))) atTop (𝓝 0) := by
      simpa [Function.comp_def, pow_one] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hvr
    have h1 : Tendsto (fun r : ℝ =>
        2 * ((v * r) * Real.exp (-(v * r))) / (1 - Real.exp (-(2 * (v * r))))) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hue).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2) (by norm_num)
      simpa [Pi.div_def] using h
    refine h1.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hr0 : 0 < r := hr
    have hu : 0 < v * r := mul_pos hv hr0
    have he : Real.exp (v * r) ≠ 0 := (Real.exp_pos _).ne'
    have hden : Real.exp (v * r) - (Real.exp (v * r))⁻¹ ≠ 0 := by
      have h1 : (Real.exp (v * r))⁻¹ < Real.exp (v * r) := by
        rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h1ne : 1 - ((Real.exp (v * r)) ^ 2)⁻¹ ≠ 0 := by
      have h1 : 1 < Real.exp (v * r) := Real.one_lt_exp_iff.mpr hu
      have h2 : 1 < (Real.exp (v * r)) ^ 2 := by nlinarith
      have h3 : ((Real.exp (v * r)) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      linarith
    rw [psK_of_ne_zero v hr0.ne', Real.sinh_eq, Real.exp_neg, Real.exp_neg,
      show 2 * (v * r) = v * r + v * r by ring, Real.exp_add, ← sq]
    field_simp [he, hden, h1ne]
  have hF : Tendsto (fun r => psH v r * (1 - (psK v r) ^ 2) / r) atTop (𝓝 v) := by
    have hmul := hH.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hK.pow 2))
    simpa [mul_div_right_comm] using hmul
  exact ⟨hH, hK, hF⟩

/-! ## Section 3: Radial Energy Density, Total-Derivative Antiderivative, and 1D Integral -/

/-- Exact radial energy density `(1 / r⁴) (2 (K_v H_v)² + (1 - K_v²)²)` of the BPS monopole. -/
def radialEnergy (v r : ℝ) : ℝ :=
  (1 / r ^ 4) * (2 * (psK v r * psH v r) ^ 2 + (1 - (psK v r) ^ 2) ^ 2)

/-- Exact radial antiderivative `F_v(r) = H_v(r) (1 - K_v(r)²) / r` satisfying
`F_v'(r) = r² * radialEnergy v r`. -/
def radialAntideriv (v r : ℝ) : ℝ :=
  psH v r * (1 - (psK v r) ^ 2) / r

/-- Exact total-derivative identity:
`d/dr [ H_v(r) (1 - K_v(r)²) / r ] = r² * radialEnergy v r` for every `v > 0` and `r > 0`. -/
theorem hasDerivAt_radialAntideriv {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    HasDerivAt (radialAntideriv v) (r ^ 2 * radialEnergy v r) r := by
  have hK2 : HasDerivAt (fun t => (psK v t) ^ 2) (2 * psK v r * (-(psK v r * psH v r) / r)) r := by
    have hm := (hasDerivAt_psK hv hr).fun_mul (hasDerivAt_psK hv hr)
    have hsq : (fun t => (psK v t) ^ 2) = fun t => psK v t * psK v t := funext fun t => sq _
    rw [hsq]; exact hm.congr_deriv (by ring)
  have h1 := ((hasDerivAt_psH hv hr).fun_mul (hK2.const_sub 1)).fun_div (hasDerivAt_id' r) hr.ne'
  refine h1.congr_deriv ?_
  unfold radialEnergy
  field_simp [hr.ne']; ring

/-- Integrability of `r² * radialEnergy v r` on `(0, ∞)` and exact radial integral `= v`. -/
theorem integrableOn_and_integral_r2_radialEnergy {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun r => r ^ 2 * radialEnergy v r) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 2 * radialEnergy v r = v := by
  have hcont0 : ContinuousWithinAt (radialAntideriv v) (Ici 0) 0 := by
    have h0 : radialAntideriv v 0 = 0 := by simp [radialAntideriv]
    rw [ContinuousWithinAt, h0]
    have ht : Tendsto (radialAntideriv v) (𝓝[>] 0) (𝓝 0) := (ps_asymptotics_zero hv).2.2
    have hIci : 𝓝[Ici (0 : ℝ)] 0 = 𝓝[>] 0 ⊔ pure 0 := by
      rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext t; simp [le_iff_lt_or_eq, eq_comm],
        nhdsWithin_union, nhdsWithin_singleton]
    rw [hIci, tendsto_sup]
    exact ⟨ht, (tendsto_pure_nhds (radialAntideriv v) 0).mono_right (by rw [h0])⟩
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 2 * radialEnergy v r := fun r hr => by
    unfold radialEnergy; positivity
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (radialAntideriv v) (r ^ 2 * radialEnergy v r) r :=
    fun r hr => hasDerivAt_radialAntideriv hv hr
  have htop : Tendsto (radialAntideriv v) atTop (𝓝 v) := (ps_asymptotics_atTop hv).2.2
  have hint : IntegrableOn (fun r => r ^ 2 * radialEnergy v r) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnonneg htop
  have hval : ∫ r in Ioi (0 : ℝ), r ^ 2 * radialEnergy v r = v := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint htop
    simpa [radialAntideriv] using h
  exact ⟨hint, hval⟩

end EverythingIsALie.Gauge.BPSMonopole3D
