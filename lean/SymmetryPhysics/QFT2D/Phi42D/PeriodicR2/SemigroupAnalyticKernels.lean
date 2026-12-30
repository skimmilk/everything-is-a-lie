/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic Spectral Kernels for Holomorphic Contraction Semigroups

Defines the globally continuous spectral kernels `cpowSpec z w` (`w^z` on `{w | 0 < w.re}`, `0` on
`{w | w.re ≤ 0}`) and `cpowDerivSpec z w` (`(log w) · w^z`) for `0 < z.re`, proves their algebraic
properties, global continuity on `ℂ`, and the uniform quadratic Taylor error bound
`cpowSpec_taylor_bound` on `{w : ℂ | 0 ≤ w.re ∧ w.re ≤ 1}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real Topology
open Filter Topology Complex

noncomputable section

/-- Complex power kernel `w ↦ w^z` on `{w | 0 < w.re}` extended by `0` for `w.re ≤ 0`. -/
def cpowSpec (z w : ℂ) : ℂ :=
  if 0 < w.re then Complex.exp (z * (Real.log w.re : ℂ)) else 0

/-- Derivative kernel `w ↦ (log w) · w^z` on `{w | 0 < w.re}` extended by `0` for `w.re ≤ 0`. -/
def cpowDerivSpec (z w : ℂ) : ℂ :=
  if 0 < w.re then (Real.log w.re : ℂ) * Complex.exp (z * (Real.log w.re : ℂ)) else 0

theorem norm_cpowSpec_of_pos {z w : ℂ} (hw : 0 < w.re) :
    ‖cpowSpec z w‖ = w.re ^ z.re := by
  rw [cpowSpec, if_pos hw, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm, Real.rpow_def_of_pos hw]

theorem norm_cpowSpec_le_one {z w : ℂ} (hz : 0 < z.re) (hw1 : w.re ≤ 1) :
    ‖cpowSpec z w‖ ≤ 1 := by
  by_cases hw : 0 < w.re
  · rw [norm_cpowSpec_of_pos hw]
    exact Real.rpow_le_one hw.le hw1 hz.le
  · rw [cpowSpec, if_neg hw, norm_zero]; exact zero_le_one

theorem cpowSpec_add (z₁ z₂ w : ℂ) :
    cpowSpec (z₁ + z₂) w = cpowSpec z₁ w * cpowSpec z₂ w := by
  by_cases hw : 0 < w.re
  · simp only [cpowSpec, if_pos hw, add_mul, Complex.exp_add]
  · simp [cpowSpec, if_neg hw]

theorem cpowSpec_star (z w : ℂ) :
    star (cpowSpec z w) = cpowSpec (star z) w := by
  by_cases hw : 0 < w.re
  · simp only [cpowSpec, if_pos hw, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  · simp [cpowSpec, if_neg hw]

theorem cpowSpec_one_eq {w : ℂ} (hw0 : 0 ≤ w.re) (hwim : w.im = 0) :
    cpowSpec 1 w = w := by
  rcases eq_or_lt_of_le hw0 with h0 | hpos
  · rw [cpowSpec, if_neg (by linarith)]; apply Complex.ext <;> simp [← h0, hwim]
  · rw [cpowSpec, if_pos hpos, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos]
    apply Complex.ext <;> simp [hwim]

theorem cpowSpec_half_sq {w : ℂ} (hw0 : 0 ≤ w.re) (hwim : w.im = 0) :
    cpowSpec ((1 / 2 : ℝ) : ℂ) (w ^ 2) = w := by
  have hsq_re : (w ^ 2).re = w.re ^ 2 := by simp [sq, hwim]
  rcases eq_or_lt_of_le hw0 with h0 | hpos
  · rw [cpowSpec, if_neg (by rw [hsq_re, ← h0]; norm_num)]
    apply Complex.ext <;> simp [← h0, hwim]
  · have hsq_pos : 0 < (w ^ 2).re := by rw [hsq_re]; positivity
    rw [cpowSpec, if_pos hsq_pos, hsq_re, Real.log_pow, Nat.cast_ofNat]
    have hmul : ((1 / 2 : ℝ) : ℂ) * ((2 * Real.log w.re : ℝ) : ℂ) = (Real.log w.re : ℂ) := by
      push_cast; ring
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log hpos]
    apply Complex.ext <;> simp [hwim]

theorem continuous_cpowSpec {z : ℂ} (hz : 0 < z.re) : Continuous (cpowSpec z) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases lt_trichotomy (0 : ℝ) w₀.re with hpos | h0 | hneg
  · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hcont : ContinuousAt (fun w : ℂ => Complex.exp (z * (Real.log w.re : ℂ))) w₀ :=
      (Complex.continuous_exp.continuousAt).comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hpos.ne').comp Complex.continuous_re.continuousAt)))
    exact hcont.congr (Filter.eventually_of_mem (hopen.mem_nhds hpos) fun w hw => (if_pos hw).symm)
  · rw [ContinuousAt, cpowSpec, if_neg (by linarith), Metric.tendsto_nhds_nhds]
    intro ε hε
    let δ : ℝ := (min ε 1) ^ (z.re⁻¹)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (lt_min hε zero_lt_one) _
    refine ⟨δ / 2, half_pos hδ, fun w hw => ?_⟩
    rw [dist_zero_right]
    by_cases hwp : 0 < w.re
    · rw [norm_cpowSpec_of_pos hwp]
      have hre_lt : w.re < δ := by
        have habs : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        rw [← h0, sub_zero, abs_of_pos hwp] at habs
        rw [dist_eq_norm] at hw; linarith
      calc w.re ^ z.re < δ ^ z.re := Real.rpow_lt_rpow hwp.le hre_lt hz
        _ = min ε 1 := by
            dsimp only [δ]; rw [← Real.rpow_mul (lt_min hε zero_lt_one).le, inv_mul_cancel₀ hz.ne', Real.rpow_one]
        _ ≤ ε := min_le_left _ _
    · rw [cpowSpec, if_neg hwp, norm_zero]; exact hε
  · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    exact continuousAt_const.congr (Filter.eventually_of_mem (hopen.mem_nhds hneg) fun w hw =>
      (if_neg (not_lt.mpr hw.le)).symm)

private lemma real_abs_log_mul_rpow_le {α x : ℝ} (hα : 0 < α) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.log x| * x ^ α ≤ (α / 2)⁻¹ * x ^ (α / 2) := by
  rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
  have h1 : (α / 2) * (-Real.log x) ≤ Real.exp ((α / 2) * (-Real.log x)) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have hexp : Real.exp ((α / 2) * (-Real.log x)) = x ^ (-(α / 2)) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [hexp] at h1
  have h2 : -Real.log x ≤ (α / 2)⁻¹ * x ^ (-(α / 2)) :=
    (le_inv_mul_iff₀ (half_pos hα)).mpr h1
  calc -Real.log x * x ^ α
      ≤ ((α / 2)⁻¹ * x ^ (-(α / 2))) * x ^ α := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
    _ = (α / 2)⁻¹ * (x ^ (-(α / 2)) * x ^ α) := mul_assoc _ _ _
    _ = (α / 2)⁻¹ * x ^ (α / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring

theorem continuous_cpowDerivSpec {z : ℂ} (hz : 0 < z.re) : Continuous (cpowDerivSpec z) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases lt_trichotomy (0 : ℝ) w₀.re with hpos | h0 | hneg
  · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hlog : ContinuousAt (fun w : ℂ => (Real.log w.re : ℂ)) w₀ :=
      Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log hpos.ne').comp Complex.continuous_re.continuousAt)
    have hcont : ContinuousAt (fun w : ℂ => (Real.log w.re : ℂ) * Complex.exp (z * (Real.log w.re : ℂ))) w₀ :=
      hlog.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog))
    exact hcont.congr (Filter.eventually_of_mem (hopen.mem_nhds hpos) fun w hw => (if_pos hw).symm)
  · rw [ContinuousAt, cpowDerivSpec, if_neg (by linarith), Metric.tendsto_nhds_nhds]
    intro ε hε
    let C : ℝ := (z.re / 2)⁻¹
    have hC : 0 < C := inv_pos.mpr (half_pos hz)
    let η : ℝ := min 1 ((min (ε / C) 1) ^ ((z.re / 2)⁻¹))
    have hη : 0 < η := lt_min zero_lt_one (Real.rpow_pos_of_pos (lt_min (div_pos hε hC) zero_lt_one) _)
    refine ⟨η / 2, half_pos hη, fun w hw => ?_⟩
    rw [dist_zero_right]
    by_cases hwp : 0 < w.re
    · have hre_lt : w.re < η := by
        have habs : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
        rw [← h0, sub_zero, abs_of_pos hwp] at habs
        rw [dist_eq_norm] at hw; linarith
      have hw1 : w.re ≤ 1 := hre_lt.le.trans (min_le_left _ _)
      have hnorm : ‖cpowDerivSpec z w‖ = |Real.log w.re| * w.re ^ z.re := by
        rw [cpowDerivSpec, if_pos hwp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          ← norm_cpowSpec_of_pos hwp, cpowSpec, if_pos hwp]
      rw [hnorm]
      calc |Real.log w.re| * w.re ^ z.re
          ≤ C * w.re ^ (z.re / 2) := real_abs_log_mul_rpow_le hz hwp hw1
        _ < C * ((min (ε / C) 1) ^ ((z.re / 2)⁻¹)) ^ (z.re / 2) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hwp.le (hre_lt.trans_le (min_le_right _ _)) (half_pos hz)) hC
        _ = C * min (ε / C) 1 := by
            rw [← Real.rpow_mul (lt_min (div_pos hε hC) zero_lt_one).le,
              inv_mul_cancel₀ (half_pos hz).ne', Real.rpow_one]
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
        _ = ε := mul_div_cancel₀ ε hC.ne'
    · rw [cpowDerivSpec, if_neg hwp, norm_zero]; exact hε
  · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    exact continuousAt_const.congr (Filter.eventually_of_mem (hopen.mem_nhds hneg) fun w hw =>
      (if_neg (not_lt.mpr hw.le)).symm)

private lemma norm_complex_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro t ht
    let g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * w)
    have hdg : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g (w * Complex.exp ((s : ℂ) * w)) (Set.Icc 0 t) s := fun s _ => by
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      have hcomp : HasDerivAt g (Complex.exp ((s : ℂ) * w) * w) s :=
        (Complex.hasDerivAt_exp ((s : ℂ) * w)).comp s hlin
      exact (hcomp.congr_deriv (mul_comm _ _)).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun s hs => by
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
      calc ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
        _ = |s| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = s * ‖w‖ := by rw [abs_of_nonneg hs.1]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hs.2.trans ht.2) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdg hbd (convex_Icc 0 t)
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    simp only [g, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (by positivity) ht.2)
  let h : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w
  have hdh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (w * (Complex.exp ((t : ℂ) * w) - 1)) (Set.Icc 0 1) t := fun t _ => by
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * w)) (Complex.exp ((t : ℂ) * w) * w) t :=
      (Complex.hasDerivAt_exp ((t : ℂ) * w)).comp t hlin
    have hsub := (hexp.sub_const 1).sub hlin
    exact (hsub.congr_deriv (by ring)).hasDerivWithinAt
  have hbd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := fun t ht => by
    rw [norm_mul, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 t ht) (norm_nonneg w)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdh hbd2 (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [h] using hmvt2

theorem cpowSpec_taylor_bound {z₀ z w : ℂ} (hz₀ : 0 < z₀.re)
    (hdist : ‖z - z₀‖ ≤ z₀.re / 2) (hw1 : w.re ≤ 1) :
    ‖cpowSpec z w - cpowSpec z₀ w - (z - z₀) * cpowDerivSpec z₀ w‖ ≤
      (2 / (z₀.re / 2) ^ 2) * ‖z - z₀‖ ^ 2 := by
  by_cases hwp : 0 < w.re
  · let r : ℝ := -Real.log w.re
    have hr : 0 ≤ r := neg_nonneg.mpr (Real.log_nonpos hwp.le hw1)
    let u : ℂ := (z - z₀) * (Real.log w.re : ℂ)
    have hrew : cpowSpec z w - cpowSpec z₀ w - (z - z₀) * cpowDerivSpec z₀ w =
        Complex.exp (z₀ * (Real.log w.re : ℂ)) * (Complex.exp u - 1 - u) := by
      simp only [cpowSpec, cpowDerivSpec, if_pos hwp, u]
      have hexp_split : Complex.exp (z * (Real.log w.re : ℂ)) =
          Complex.exp (z₀ * (Real.log w.re : ℂ)) * Complex.exp ((z - z₀) * (Real.log w.re : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_split]; ring
    have hu_norm : ‖u‖ = ‖z - z₀‖ * r := by
      dsimp only [u]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hwp.le hw1)]
    have hexp_z0 : ‖Complex.exp (z₀ * (Real.log w.re : ℂ))‖ = Real.exp (-r * z₀.re) := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, r]; ring
    rw [hrew, norm_mul, hexp_z0]
    let δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀
    have hquad : r ^ 2 * Real.exp (-r * δ) ≤ 2 / δ ^ 2 := by
      have h2 := Real.pow_div_factorial_le_exp (r * δ) (mul_nonneg hr hδ.le) 2
      simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
      have hmul : (r * δ) ^ 2 * Real.exp (-r * δ) ≤ 2 := by
        calc (r * δ) ^ 2 * Real.exp (-r * δ)
            ≤ (2 * Real.exp (r * δ)) * Real.exp (-r * δ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 2 * Real.exp (r * δ + -r * δ) := by rw [mul_assoc, ← Real.exp_add]
          _ = 2 := by rw [show r * δ + -r * δ = 0 by ring, Real.exp_zero, mul_one]
      rw [mul_pow] at hmul
      exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)
    calc Real.exp (-r * z₀.re) * ‖Complex.exp u - 1 - u‖
        ≤ Real.exp (-r * z₀.re) * (‖u‖ ^ 2 * Real.exp ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_complex_exp_sub_one_sub_le u) (Real.exp_pos _).le
      _ ≤ Real.exp (-r * z₀.re) * ((‖z - z₀‖ * r) ^ 2 * Real.exp (δ * r)) := by
          rw [hu_norm]
          gcongr
      _ = (r ^ 2 * Real.exp (-r * δ)) * ‖z - z₀‖ ^ 2 := by
          rw [mul_pow]
          calc Real.exp (-r * z₀.re) * (‖z - z₀‖ ^ 2 * r ^ 2 * Real.exp (δ * r))
              = r ^ 2 * (Real.exp (-r * z₀.re) * Real.exp (δ * r)) * ‖z - z₀‖ ^ 2 := by ring
            _ = (r ^ 2 * Real.exp (-r * δ)) * ‖z - z₀‖ ^ 2 := by
                rw [← Real.exp_add, show -r * z₀.re + δ * r = -r * δ by dsimp [δ]; ring]
      _ ≤ (2 / δ ^ 2) * ‖z - z₀‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
  · simp only [cpowSpec, cpowDerivSpec, if_neg hwp, mul_zero, sub_self, norm_zero]
    positivity

/-- Dyadic positive rational approximation `m_k / 2^k → t` for any `t > 0`. -/
theorem exists_dyadic_tendsto {t : ℝ} (ht : 0 < t) :
    ∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ Tendsto (fun k => ((m k : ℝ) * (1 / 2 : ℝ) ^ k)) atTop (𝓝 t) := by
  refine ⟨fun k => Nat.floor (t * (2 : ℝ) ^ k) + 1, fun _ => Nat.succ_pos _, ?_⟩
  have hlow : ∀ k : ℕ, t ≤ ((Nat.floor (t * (2 : ℝ) ^ k) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
    have h1 : t * (2 : ℝ) ^ k < (Nat.floor (t * (2 : ℝ) ^ k) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : t * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = t := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
    push_cast; linarith
  have hhi : ∀ k : ℕ, ((Nat.floor (t * (2 : ℝ) ^ k) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ t + (1 / 2 : ℝ) ^ k := fun k => by
    have h1 : (Nat.floor (t * (2 : ℝ) ^ k) : ℝ) ≤ t * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hmul : t * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = t := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (Nat.floor (t * (2 : ℝ) ^ k) : ℝ) + 1 ≤ t * (2 : ℝ) ^ k + 1)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
    push_cast; linarith
  have hhi_tend : Tendsto (fun k : ℕ => t + (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_tend hlow hhi

/-- 1D identity theorem on the open right half-plane `{z : ℂ | 0 < z.re}`: any holomorphic function
vanishing on `(0, ∞)` vanishes identically on `{z : ℂ | 0 < z.re}`. -/
theorem eq_zero_of_differentiableOn_rightHalfPlane_of_real_pos {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re}) (hpos : ∀ t : ℝ, 0 < t → F (t : ℂ) = 0) :
    ∀ {z : ℂ}, 0 < z.re → F z = 0 := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := fun x hx y hy a b ha hb hab => by
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; rw [zero_mul, zero_add, hab, one_mul]; exact hy
    · rcases hb.eq_or_lt with rfl | hb'
      · rw [add_zero] at hab; rw [zero_mul, add_zero, hab, one_mul]; exact hx
      · exact add_pos (mul_pos ha' hx) (mul_pos hb' hy)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]; intro s hs
    rcases mem_nhdsWithin.mp hs with ⟨t, ht_open, h1, hsub⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ht_open 1 h1
    let z : ℂ := ((1 + r / 2 : ℝ) : ℂ)
    have hz_ne : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz_t : z ∈ t := hball (by
      rw [Metric.mem_ball, Complex.dist_eq]
      have : z - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]; linarith)
    exact ⟨z, hsub ⟨hz_t, hz_ne⟩, hpos (1 + r / 2) (by linarith)⟩
  intro z hz
  exact (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected (by simp) hfreq hz

end

end SymmetryPhysics.QFT2D.Phi42D
