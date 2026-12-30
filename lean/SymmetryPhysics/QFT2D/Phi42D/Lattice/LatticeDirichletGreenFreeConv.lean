/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenHeat

/-!
# Continuum Free Green Function and Discrete-to-Continuum Free Convergence

Constructs the continuum 2D massive free Green function `freeGreenR2` via its heat-kernel integral
and proves discrete-to-continuum convergence of `freeLatticeGreen` as `δ → 0⁺`:

1. `freeHeat1D`, `freeGreenR2`, `freeGreenR2_rot2D`, `freeGreenR2_eq_fourier`, `continuousOn_freeGreenR2`,
   and `freeGreenR2_le_rpow`.
2. `tendsto_latticeHeat1D`, `tendsto_freeLatticeGreen_of_tendsto`, and uniform convergence on
   compact annuli `tendsto_freeLatticeGreen_uniform_annulus`.
3. `tendsto_freeLatticeGreen_floor_Lp`: `L²_loc` and `L⁴_loc` convergence on every bounded
   measurable `K ⊆ ℝ²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Continuum Free Heat Kernel and Free Green Function `freeGreenR2` -/

/-- 1D continuum free heat kernel `(4π t)^{-1/2} exp(-u² / (4t))`. -/
def freeHeat1D (t u : ℝ) : ℝ := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(u ^ 2) / (4 * t))

/-- Continuum free massive Green function on `ℝ²`:
`C_{ℝ²}(z) = ∫_0^∞ e^{-m² t} (4π t)^{-1} exp(-|z|² / (4t)) dt`. -/
def freeGreenR2 (m : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * freeHeat1D t z.1 * freeHeat1D t z.2

theorem freeGreenR2_nonneg (m : ℝ) (z : ℝ × ℝ) : 0 ≤ freeGreenR2 m z :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => by unfold freeHeat1D; positivity

theorem freeHeat1D_mul_freeHeat1D {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) :
    freeHeat1D t z.1 * freeHeat1D t z.2 = (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) := by
  unfold freeHeat1D
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z.1 ^ 2) / (4 * t))) *
        ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z.2 ^ 2) / (4 * t)))
      = ((Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
        (Real.exp (-(z.1 ^ 2) / (4 * t)) * Real.exp (-(z.2 ^ 2) / (4 * t))) := by ring
    _ = (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) := by
        rw [hsq, ← Real.exp_add]; congr 2; ring

theorem freeGreenR2_eq_radial (m : ℝ) (z : ℝ × ℝ) :
    freeGreenR2 m z = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [mul_assoc, freeHeat1D_mul_freeHeat1D ht z, ← mul_assoc]

theorem freeGreenR2_rot2D (m θ : ℝ) (z : ℝ × ℝ) : freeGreenR2 m (rot2D θ z) = freeGreenR2 m z := by
  rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [rot2D_sq_norm]

theorem freeGreenR2_neg (m : ℝ) (z : ℝ × ℝ) : freeGreenR2 m (-z) = freeGreenR2 m z := by
  rw [freeGreenR2_eq_radial, freeGreenR2_eq_radial]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by simp [Prod.fst_neg, Prod.snd_neg]

/-- Exact 1D Gaussian Fourier representation of `freeHeat1D`. -/
theorem freeHeat1D_eq_fourier {t : ℝ} (ht : 0 < t) (u : ℝ) :
    freeHeat1D t u = (2 * Real.pi)⁻¹ * ∫ p : ℝ, Real.cos (p * u) * Real.exp (-t * p ^ 2) := by
  have hb : ((-t : ℝ) : ℂ).re < 0 := by simpa using ht
  have hre := congrArg Complex.re (integral_cexp_quadratic (b := ((-t : ℝ) : ℂ)) hb ((u : ℂ) * Complex.I) 0)
  have hint_c : Integrable (fun p : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (p : ℂ) ^ 2 + ((u : ℂ) * Complex.I) * (p : ℂ) + 0)) volume := by
    refine (integrable_exp_neg_mul_sq ht).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Complex.norm_exp]; simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two]
  have hL : (∫ p : ℝ, Complex.exp (((-t : ℝ) : ℂ) * (p : ℂ) ^ 2 + ((u : ℂ) * Complex.I) * (p : ℂ) + 0)).re =
      ∫ p : ℝ, Real.cos (p * u) * Real.exp (-t * p ^ 2) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only; rw [Complex.reCLM_apply, add_zero, Complex.exp_add,
      show ((-t : ℝ) : ℂ) * (p : ℂ) ^ 2 = ((-t * p ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((u : ℂ) * Complex.I) * (p : ℂ) = ((p * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero]; ring
  have hR : ((Real.pi / -((-t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (0 - ((u : ℂ) * Complex.I) ^ 2 / (4 * ((-t : ℝ) : ℂ)))).re =
      Real.sqrt (Real.pi / t) * Real.exp (-(u ^ 2) / (4 * t)) := by
    rw [show (Real.pi / -((-t : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) by
        rw [show (Real.pi : ℂ) / -((-t : ℝ) : ℂ) = ((Real.pi / t : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow],
      show 0 - ((u : ℂ) * Complex.I) ^ 2 / (4 * ((-t : ℝ) : ℂ)) = ((-(u ^ 2) / (4 * t) : ℝ) : ℂ) by
        rw [mul_pow, Complex.I_sq]; push_cast; field_simp [ht.ne']; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL, hR] at hre; rw [hre]; unfold freeHeat1D
  have hsq : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / t) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, show 4 * Real.pi * t = 4 * (Real.pi * t) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_mul Real.pi_pos.le]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']
    linarith [Real.mul_self_sqrt Real.pi_pos.le]
  rw [← mul_assoc, hsq]

/-- Helper bound: `(4π t)⁻¹ exp(-r² / (4t)) ≤ (π r²)⁻¹` for all `t > 0, r > 0`. -/
theorem radial_heat_le_inv_sq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (4 * Real.pi * t)⁻¹ * Real.exp (-(r ^ 2 / (4 * t))) ≤ (Real.pi * r ^ 2)⁻¹ := by
  have h1 : r ^ 2 / (4 * t) ≤ Real.exp (r ^ 2 / (4 * t)) := by linarith [Real.add_one_le_exp (r ^ 2 / (4 * t))]
  have h2 : Real.exp (-(r ^ 2 / (4 * t))) ≤ 4 * t / r ^ 2 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h1).trans_eq (by field_simp [hr.ne', ht.ne'])
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hr.ne', ht.ne'])

/-- Continuity of `freeGreenR2 m` away from the origin `0 ∈ ℝ²`. -/
theorem continuousAt_freeGreenR2 {m : ℝ} (hm : 0 < m) {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    ContinuousAt (freeGreenR2 m) u := by
  have hu_pos : 0 < euclidNorm2D u := (euclidNorm2D_pos_iff u).mpr hu
  let r : ℝ := euclidNorm2D u / 2
  have hr : 0 < r := half_pos hu_pos
  have hrew : freeGreenR2 m = fun z => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) :=
    funext (freeGreenR2_eq_radial m)
  rw [hrew]
  refine continuousAt_of_dominated (bound := fun t => (Real.pi * r ^ 2)⁻¹ * Real.exp (-(m ^ 2) * t)) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul _) ?_
  · refine Eventually.of_forall fun z => ?_
    exact (by fun_prop : Measurable fun t : ℝ => Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ *
      Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))).aestronglyMeasurable
  · have hnhd : {z : ℝ × ℝ | r < euclidNorm2D z} ∈ nhds u :=
      (isOpen_lt continuous_const (by unfold euclidNorm2D; fun_prop)).mem_nhds (by dsimp [r]; linarith)
    filter_upwards [hnhd] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, mul_comm (Real.exp (-(m ^ 2) * t))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hsq : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rw [← euclidNorm2D_sq z]; exact sq_le_sq' (by linarith [euclidNorm2D_nonneg z]) (le_of_lt hz)
    have hexp : Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) ≤ Real.exp (-(r ^ 2 / (4 * t))) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (radial_heat_le_inv_sq hr ht0)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact (by fun_prop : Continuous fun z : ℝ × ℝ => Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ *
      Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))).continuousAt

/-- Exponential decay of `freeGreenR2 m z` away from `0`: for `r > 0` and `euclidNorm2D z ≥ r`,
`freeGreenR2 m z ≤ (2 / (π r²) + (2 π m²)⁻¹) * exp(-m * euclidNorm2D z / 2)`. -/
theorem freeGreenR2_exp_le {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {z : ℝ × ℝ} (hz : r ≤ euclidNorm2D z) :
    freeGreenR2 m z ≤ (2 / (Real.pi * r ^ 2)) * (m ^ 2 / 2)⁻¹ * Real.exp (-m * euclidNorm2D z / 2) := by
  rw [freeGreenR2_eq_radial]
  let d : ℝ := euclidNorm2D z
  have hd : 0 < d := lt_of_lt_of_le hr hz
  have hint_dom : IntegrableOn (fun t : ℝ => (2 / (Real.pi * r ^ 2)) * Real.exp (-m * d / 2) * Real.exp (-(m ^ 2 / 2) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (show -(m ^ 2 / 2) < 0 by nlinarith [sq_pos_of_pos hm]) 0).const_mul _
  have hint_f : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul (Real.pi * r ^ 2)⁻¹).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, mul_comm (Real.exp (-(m ^ 2) * t))]
    have hsq : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by rw [← euclidNorm2D_sq z]; exact sq_le_sq' (by linarith) hz
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))) (by positivity)).trans (radial_heat_le_inv_sq hr ht0)) (Real.exp_pos _).le
  have hmono := setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    have hsplit : Real.exp (-(m ^ 2) * t) * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t))) =
        Real.exp (-(m ^ 2 / 2) * t) * Real.exp (-((m ^ 2 / 2) * t + d ^ 2 / (8 * t))) * Real.exp (-(d ^ 2 / (8 * t))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, show d ^ 2 = z.1 ^ 2 + z.2 ^ 2 from euclidNorm2D_sq z]; congr 1; ring
    have hamgm : m * d / 2 ≤ (m ^ 2 / 2) * t + d ^ 2 / (8 * t) := by
      refine sub_nonneg.mp ?_; rw [show (m ^ 2 / 2) * t + d ^ 2 / (8 * t) - m * d / 2 = (2 * m * t - d) ^ 2 / (8 * t) by field_simp [ht0.ne']; ring]; positivity
    have h1 : Real.exp (-((m ^ 2 / 2) * t + d ^ 2 / (8 * t))) ≤ Real.exp (-m * d / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (4 * Real.pi * t)⁻¹ * Real.exp (-(d ^ 2 / (8 * t))) ≤ 2 / (Real.pi * r ^ 2) := by
      have hlin : d ^ 2 / (8 * t) ≤ Real.exp (d ^ 2 / (8 * t)) := by linarith [Real.add_one_le_exp (d ^ 2 / (8 * t))]
      have he : Real.exp (-(d ^ 2 / (8 * t))) ≤ 8 * t / d ^ 2 := by rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hlin).trans_eq (by field_simp [hd.ne', ht0.ne'])
      have hsq : r ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) hz
      calc (4 * Real.pi * t)⁻¹ * Real.exp (-(d ^ 2 / (8 * t)))
          ≤ (4 * Real.pi * t)⁻¹ * (8 * t / d ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = 2 / (Real.pi * d ^ 2) := by field_simp [Real.pi_ne_zero, ht0.ne', hd.ne']; ring
        _ ≤ 2 / (Real.pi * r ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
    calc Real.exp (-(m ^ 2) * t) * (4 * Real.pi * t)⁻¹ * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))
        = (Real.exp (-(m ^ 2) * t) * Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * t)))) * (4 * Real.pi * t)⁻¹ := by ring
      _ = Real.exp (-(m ^ 2 / 2) * t) * Real.exp (-((m ^ 2 / 2) * t + d ^ 2 / (8 * t))) * ((4 * Real.pi * t)⁻¹ * Real.exp (-(d ^ 2 / (8 * t)))) := by rw [hsplit]; ring
      _ ≤ Real.exp (-(m ^ 2 / 2) * t) * Real.exp (-m * d / 2) * (2 / (Real.pi * r ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2 (by positivity) (by positivity)
      _ = 2 / (Real.pi * r ^ 2) * Real.exp (-m * d / 2) * Real.exp (-(m ^ 2 / 2) * t) := by ring
  rw [integral_const_mul, integral_Ioi_exp_neg_mul (show 0 < m ^ 2 / 2 by positivity) 0, mul_zero, Real.exp_zero, one_mul] at hmono
  linarith

/-! ### 2. Pointwise and Uniform-on-Annuli Free Lattice Convergence -/

theorem tendsto_latticeScale_floor {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) (w : ℝ × ℝ) :
    Tendsto (fun n => latticeScale (δ n) (latticeFloor (δ n) w)) atTop (nhds w) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hδ0.const_mul (Real.sqrt 2))) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hbd := euclidNorm2D_sub_latticeScale_floor_le (hδ_pos n) w
  have hlt := hN n hn; rw [Real.dist_eq, mul_zero, sub_zero, abs_of_pos (by have := hδ_pos n; positivity)] at hlt
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm _ w.1, abs_sub_comm _ w.2]
  refine max_lt (lt_of_le_of_lt ?_ hlt) (lt_of_le_of_lt ?_ hlt)
  · exact le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w.2 - (latticeScale (δ n) (latticeFloor (δ n) w)).2)])) hbd
  · exact le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w.1 - (latticeScale (δ n) (latticeFloor (δ n) w)).1)])) hbd

/-- **1D Lattice-to-Continuum Heat Kernel Convergence:** as `δ_n → 0⁺` and `δ_n * z_n → u`,
`latticeHeat1D (δ_n) t (z_n) → freeHeat1D t u`. -/
theorem tendsto_latticeHeat1D {t u : ℝ} (ht : 0 < t) {δ : ℕ → ℝ} {z : ℕ → ℤ}
    (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0))
    (hz : Tendsto (fun n => δ n * (z n : ℝ)) atTop (nhds u)) :
    Tendsto (fun n => latticeHeat1D (δ n) t (z n)) atTop (nhds (freeHeat1D t u)) := by
  let F : ℕ → ℝ → ℝ := fun n p =>
    (Set.Icc (-(Real.pi / δ n)) (Real.pi / δ n)).indicator
      (fun p => Real.cos (p * (δ n * (z n : ℝ))) * Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (δ n * p / 2) ^ 2)) p
  have hrew : ∀ n, latticeHeat1D (δ n) t (z n) = (2 * Real.pi)⁻¹ * ∫ p : ℝ, F n p := fun n => by
    unfold latticeHeat1D
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun k => Real.cos ((z n : ℝ) * k) * Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (k / 2) ^ 2))
      (a := -(Real.pi / δ n)) (b := Real.pi / δ n) (hδ_pos n).ne'
    rw [show δ n * -(Real.pi / δ n) = -Real.pi by field_simp [(hδ_pos n).ne'],
      show δ n * (Real.pi / δ n) = Real.pi by field_simp [(hδ_pos n).ne'], smul_eq_mul] at hsub
    have h1 : (2 * Real.pi * δ n)⁻¹ * ∫ k in (-Real.pi)..Real.pi,
        Real.cos ((z n : ℝ) * k) * Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (k / 2) ^ 2) =
        (2 * Real.pi)⁻¹ * ∫ p in (-(Real.pi / δ n))..(Real.pi / δ n),
          Real.cos (p * (δ n * (z n : ℝ))) * Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (δ n * p / 2) ^ 2) := by
      have hm := congrArg ((2 * Real.pi)⁻¹ * ·) hsub
      rw [← mul_assoc, show (2 * Real.pi)⁻¹ * (δ n)⁻¹ = (2 * Real.pi * δ n)⁻¹ by ring] at hm
      rw [← hm]; congr 1; exact intervalIntegral.integral_congr fun p _ => by ring_nf
    rw [h1]; congr 1
    have hle : -(Real.pi / δ n) ≤ Real.pi / δ n := by have : 0 < Real.pi / δ n := div_pos Real.pi_pos (hδ_pos n); linarith
    rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ p ∂volume, p ≠ -(Real.pi / δ n) := by rw [ae_iff]; simp
    filter_upwards [hne] with p hp
    by_cases hp2 : p ∈ Set.Ioc (-(Real.pi / δ n)) (Real.pi / δ n)
    · simp [F, hp2, Set.Ioc_subset_Icc_self hp2]
    · have hp3 : p ∉ Set.Icc (-(Real.pi / δ n)) (Real.pi / δ n) := fun h => hp2 ⟨lt_of_le_of_ne h.1 hp.symm, h.2⟩
      simp [F, hp2, hp3]
  simp_rw [hrew]; rw [freeHeat1D_eq_fourier ht u]; refine Tendsto.const_mul (2 * Real.pi)⁻¹ ?_
  refine tendsto_integral_of_dominated_convergence (fun p => Real.exp (-(4 / Real.pi ^ 2 * t) * p ^ 2))
    (fun n => ((by fun_prop : Continuous _).measurable.indicator measurableSet_Icc).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq (by positivity)) (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · dsimp only [F]; by_cases hp : p ∈ Set.Icc (-(Real.pi / δ n)) (Real.pi / δ n)
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_exp.mpr ?_)
      have hk : δ n * p ∈ Set.Icc (-Real.pi) Real.pi := by
        have h1 := mul_le_mul_of_nonneg_left hp.1 (hδ_pos n).le
        have h2 := mul_le_mul_of_nonneg_left hp.2 (hδ_pos n).le
        rw [mul_neg, mul_div_cancel₀ _ (hδ_pos n).ne'] at h1; rw [mul_div_cancel₀ _ (hδ_pos n).ne'] at h2; exact ⟨h1, h2⟩
      have hmul := mul_le_mul_of_nonneg_left (sin_sq_half_ge_jordan hk) (by positivity : 0 ≤ 4 * t * (δ n)⁻¹ ^ 2)
      have hlhs : 4 * t * (δ n)⁻¹ ^ 2 * (δ n * p / Real.pi) ^ 2 = (4 / Real.pi ^ 2 * t) * p ^ 2 := by
        field_simp [(hδ_pos n).ne', Real.pi_ne_zero]
      linarith
    · rw [indicator_of_notMem hp, norm_zero]; exact (Real.exp_pos _).le
  · have hmem : ∀ᶠ n in atTop, p ∈ Set.Icc (-(Real.pi / δ n)) (Real.pi / δ n) := by
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hδ0) (Real.pi / (|p| + 1)) (by positivity))] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hn
      exact abs_le.mp (by have := (lt_div_iff₀ (show 0 < |p| + 1 by positivity)).mp hn; linarith [(lt_div_iff₀ (hδ_pos n)).mpr (by linarith : (|p| + 1) * δ n < Real.pi)])
    have hsin_lim : Tendsto (fun n => 4 * t * (δ n)⁻¹ ^ 2 * Real.sin (δ n * p / 2) ^ 2) atTop (nhds (t * p ^ 2)) := by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hratio : Tendsto (fun h : ℝ => Real.sin h / h) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
          simpa [div_eq_inv_mul, Real.sin_zero, sub_zero] using (by simpa using Real.hasDerivAt_sin 0 : HasDerivAt Real.sin 1 0).tendsto_slope_zero
        have hcomp : Tendsto (fun n => Real.sin (δ n * p / 2) / (δ n * p / 2)) atTop (nhds 1) :=
          hratio.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hδ0.mul_const p).div_const 2,
            Eventually.of_forall fun n => div_ne_zero (mul_ne_zero (hδ_pos n).ne' hp0) two_ne_zero⟩)
        have hsq := (hcomp.pow 2).mul_const (t * p ^ 2); rw [one_pow, one_mul] at hsq
        exact hsq.congr fun n => by field_simp [(hδ_pos n).ne', hp0]; ring
    have hcore : Tendsto (fun n => Real.cos (p * (δ n * (z n : ℝ))) * Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (δ n * p / 2) ^ 2))
        atTop (nhds (Real.cos (p * u) * Real.exp (-t * p ^ 2))) := by
      have he : Tendsto (fun n => Real.exp (-4 * t * (δ n)⁻¹ ^ 2 * Real.sin (δ n * p / 2) ^ 2)) atTop (nhds (Real.exp (-t * p ^ 2))) := by
        have h1 := Real.continuous_exp.continuousAt.tendsto.comp hsin_lim.neg
        rw [show -(t * p ^ 2) = -t * p ^ 2 by ring] at h1
        exact h1.congr fun n => by dsimp only [Function.comp_apply]; congr 1; ring
      exact (Real.continuous_cos.continuousAt.tendsto.comp (hz.const_mul p)).mul he
    exact hcore.congr' (hmem.mono fun n hn => by simp [F, hn])

/-- **2D Free Lattice-to-Continuum Green Function Convergence (`G_{δ_n,ℝ²}(z_n) → C_{ℝ²}(u)`):**
holds for ANY sequences `δ_n → 0⁺` and `δ_n • z_n → u ≠ (0, 0)`. -/
theorem tendsto_freeLatticeGreen_of_tendsto {m : ℝ} (hm : 0 < m) {u : ℝ × ℝ} (hu : u ≠ (0, 0))
    {δ : ℕ → ℝ} {z : ℕ → ℤ × ℤ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0))
    (hz : Tendsto (fun n => latticeScale (δ n) (z n)) atTop (nhds u)) :
    Tendsto (fun n => freeLatticeGreen (δ n) m (z n)) atTop (nhds (freeGreenR2 m u)) := by
  have hu_pos : 0 < euclidNorm2D u := (euclidNorm2D_pos_iff u).mpr hu
  have hnorm_lim : Tendsto (fun n => euclidNorm2D (latticeScale (δ n) (z n))) atTop (nhds (euclidNorm2D u)) :=
    (by unfold euclidNorm2D; fun_prop : Continuous euclidNorm2D).continuousAt.tendsto.comp hz
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hnorm_lim.eventually (Ioi_mem_nhds (show euclidNorm2D u / 2 < euclidNorm2D u by linarith)))
  let r : ℝ := euclidNorm2D u / 2; have hr : 0 < r := half_pos hu_pos
  let M : ℝ := max (2 * heatGaussConst * heatIbpConst / r ^ 2) (heatGaussConst ^ 2)
  have htail : Tendsto (fun k : ℕ => freeLatticeGreen (δ (k + N₀)) m (z (k + N₀))) atTop (nhds (freeGreenR2 m u)) := by
    simp_rw [fun k => freeLatticeGreen_eq_integral_heat1D (hδ_pos (k + N₀)) hm (z (k + N₀))]
    unfold freeGreenR2
    refine tendsto_integral_of_dominated_convergence (fun t => M * Real.exp (-(m ^ 2) * t))
      (fun k => (integrableOn_latticeHeatProd (hδ_pos (k + N₀)) hm (z (k + N₀))).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul M) (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      by_cases ht1 : t ≤ 1
      · have hd : r < euclidNorm2D (latticeScale (δ (k + N₀)) (z (k + N₀))) := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
        have hdsq : r ^ 2 ≤ (δ (k + N₀) * ((z (k + N₀)).1 : ℝ)) ^ 2 + (δ (k + N₀) * ((z (k + N₀)).2 : ℝ)) ^ 2 := by
          change r ^ 2 ≤ (latticeScale (δ (k + N₀)) (z (k + N₀))).1 ^ 2 + (latticeScale (δ (k + N₀)) (z (k + N₀))).2 ^ 2
          rw [← euclidNorm2D_sq (latticeScale (δ (k + N₀)) (z (k + N₀)))]; exact sq_le_sq' (by linarith [euclidNorm2D_nonneg (latticeScale (δ (k + N₀)) (z (k + N₀)))]) hd.le
        have hpair : ∀ a b : ℤ, r ^ 2 / 2 ≤ (δ (k + N₀) * (a : ℝ)) ^ 2 →
            |latticeHeat1D (δ (k + N₀)) t a| * |latticeHeat1D (δ (k + N₀)) t b| ≤ 2 * heatGaussConst * heatIbpConst / r ^ 2 := fun a b hge => by
          have h1 := abs_latticeHeat1D_le_ibp (hδ_pos (k + N₀)) ht0 a; rw [abs_mul, abs_of_pos (by nlinarith [sq_pos_of_pos hr])] at h1
          have h1' : |latticeHeat1D (δ (k + N₀)) t a| ≤ 2 * heatIbpConst * Real.sqrt t / r ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [abs_nonneg (latticeHeat1D (δ (k + N₀)) t a)]
          exact (mul_le_mul h1' (abs_latticeHeat1D_le_inv_sqrt (hδ_pos (k + N₀)) ht0 b) (abs_nonneg _)
            (by have := heatIbpConst_pos; positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr ht0).ne', hr.ne'])
        rw [abs_mul]
        rcases le_total ((δ (k + N₀) * ((z (k + N₀)).2 : ℝ)) ^ 2) ((δ (k + N₀) * ((z (k + N₀)).1 : ℝ)) ^ 2) with h | h
        · exact (hpair _ _ (by linarith)).trans (le_max_left _ _)
        · rw [mul_comm]; exact (hpair _ _ (by linarith)).trans (le_max_left _ _)
      · push Not at ht1; rw [abs_mul]
        have h12 := mul_le_mul (abs_latticeHeat1D_le_inv_sqrt (hδ_pos (k + N₀)) ht0 (z (k + N₀)).1)
          (abs_latticeHeat1D_le_inv_sqrt (hδ_pos (k + N₀)) ht0 (z (k + N₀)).2) (abs_nonneg _) (by have := heatGaussConst_pos; positivity)
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt ht0.le] at h12
        exact (h12.trans (div_le_self (sq_nonneg _) ht1.le)).trans (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 := tendsto_latticeHeat1D ht (fun k => hδ_pos (k + N₀)) (hδ0.comp (tendsto_add_atTop_nat N₀))
        ((continuous_fst.continuousAt.tendsto.comp hz).comp (tendsto_add_atTop_nat N₀))
      have h2 := tendsto_latticeHeat1D ht (fun k => hδ_pos (k + N₀)) (hδ0.comp (tendsto_add_atTop_nat N₀))
        ((continuous_snd.continuousAt.tendsto.comp hz).comp (tendsto_add_atTop_nat N₀))
      exact (h1.const_mul (Real.exp (-(m ^ 2) * t))).mul h2
  exact (tendsto_add_atTop_iff_nat N₀).mp htail

/-- Uniform convergence of `freeLatticeGreen` to `freeGreenR2` on any compact annulus `{r ≤ |u| ≤ R}`. -/
theorem tendsto_freeLatticeGreen_uniform_annulus {m r R : ℝ} (hm : 0 < m) (hr : 0 < r)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℤ × ℤ,
      r ≤ euclidNorm2D (latticeScale (δ n) z) → euclidNorm2D (latticeScale (δ n) z) ≤ R →
      |freeLatticeGreen (δ n) m z - freeGreenR2 m (latticeScale (δ n) z)| < ε := by
  intro ε hε; by_contra hnot; push Not at hnot
  have hch : ∀ k : ℕ, ∃ n ≥ k, ∃ z : ℤ × ℤ,
      r ≤ euclidNorm2D (latticeScale (δ n) z) ∧ euclidNorm2D (latticeScale (δ n) z) ≤ R ∧
      ε ≤ |freeLatticeGreen (δ n) m z - freeGreenR2 m (latticeScale (δ n) z)| := hnot
  choose idx hidx zseq hz_lo hz_hi hz_err using hch
  let A : Set (ℝ × ℝ) := {u : ℝ × ℝ | r ≤ euclidNorm2D u ∧ euclidNorm2D u ≤ R}
  have hA_comp : IsCompact A := by
    have hcontN : Continuous euclidNorm2D := by unfold euclidNorm2D; fun_prop
    have hcl : IsClosed A := (isClosed_le continuous_const hcontN).inter (isClosed_le hcontN continuous_const)
    have hbd : Bornology.IsBounded A := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨max R 0, fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |u.1| ≤ euclidNorm2D u := by unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2])
      have h2 : |u.2| ≤ euclidNorm2D u := by unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1])
      exact max_le (h1.trans (hu.2.trans (le_max_left R 0))) (h2.trans (hu.2.trans (le_max_left R 0)))⟩
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  obtain ⟨u, huA, φ, hφ_mono, hφ_lim⟩ := hA_comp.tendsto_subseq (fun k => ⟨hz_lo k, hz_hi k⟩)
  have hu_ne : u ≠ (0, 0) := (euclidNorm2D_pos_iff u).mp (lt_of_lt_of_le hr huA.1)
  have hidx_top : Tendsto (fun k => idx (φ k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => ⟨M, fun k hk => (hidx (φ k)).trans' (hk.trans (hφ_mono.id_le k))⟩
  have h1 := tendsto_freeLatticeGreen_of_tendsto hm hu_ne (fun k => hδ_pos (idx (φ k))) (hδ0.comp hidx_top) hφ_lim
  have h2 := (continuousAt_freeGreenR2 hm hu_ne).tendsto.comp hφ_lim
  have hdiff : Tendsto (fun k => |freeLatticeGreen (δ (idx (φ k))) m (zseq (φ k)) - freeGreenR2 m (latticeScale (δ (idx (φ k))) (zseq (φ k)))|) atTop (nhds 0) := by
    simpa [sub_self, abs_zero] using (h1.sub h2).abs
  have hge := ge_of_tendsto hdiff (Eventually.of_forall fun k => hz_err (φ k))
  linarith

/-- Continuum `r^{-1/8}` bound `freeGreenR2 m u ≤ 16 * freeGreenLogConst m * (1 + |u|^{-1/8})` for `u ≠ 0`. -/
theorem freeGreenR2_le_rpow {m : ℝ} (hm : 0 < m) {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    freeGreenR2 m u ≤ (16 * freeGreenLogConst m) * (1 + (euclidNorm2D u) ^ (-(1 : ℝ) / 8)) := by
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine le_of_tendsto (tendsto_freeLatticeGreen_of_tendsto hm hu hδp hδ0 (tendsto_latticeScale_floor hδp hδ0 u))
    (Eventually.of_forall fun n => ?_)
  have h0 : latticeFloor (δ n) (0, 0) = 0 := by simp [latticeFloor]
  simpa [h0] using freeLatticeGreen_floor_le_rpow (hδp n) hm (x := u) (y := (0, 0)) hu

/-! ### 3. `L²_loc` and `L⁴_loc` Free Lattice Green Function Convergence -/

/-- Integrability of `|x₁ - y₁|^{-1/2}` on `K × K` for any bounded `K ⊆ ℝ²`. -/
theorem integrableOn_fst_sub_rpow_neg_half {K : Set (ℝ × ℝ)} (hKb : Bornology.IsBounded K) :
    IntegrableOn (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2)) (K ×ˢ K) volume := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℝ × ℝ)
  let B : ℝ := max R 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let S : Set ℝ := Set.Icc (-B) B
  have hKsub : K ⊆ S ×ˢ S := fun x hx => by
    have h1 := Metric.mem_closedBall.mp (hR hx)
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact ⟨abs_le.mp ((le_max_left _ _).trans (h1.trans (le_max_left R 1))),
      abs_le.mp ((le_max_right _ _).trans (h1.trans (le_max_left R 1)))⟩
  have h1d : IntegrableOn (fun s : ℝ => |s| ^ (-(1 : ℝ) / 2)) (Set.Icc (-(2 * B)) (2 * B)) volume := by
    have hpos : IntegrableOn (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 (2 * B)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).1
    have hneg_pre : (fun s : ℝ => -s) ⁻¹' Set.Ioc 0 (2 * B) = Set.Ico (-(2 * B)) 0 := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
    have hneg : IntegrableOn (fun s : ℝ => (-s) ^ (-(1 : ℝ) / 2)) (Set.Ico (-(2 * B)) 0) volume := by
      rw [← hneg_pre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun s : ℝ => s ^ (-(1 : ℝ) / 2)) (s := Set.Ioc 0 (2 * B))).mpr hpos
    have h1 : IntegrableOn (fun s : ℝ => |s| ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 (2 * B)) volume :=
      hpos.congr_fun (fun s hs => by simp [abs_of_pos hs.1]) measurableSet_Ioc
    have h2 : IntegrableOn (fun s : ℝ => |s| ^ (-(1 : ℝ) / 2)) (Set.Ico (-(2 * B)) 0) volume :=
      hneg.congr_fun (fun s hs => by simp [abs_of_nonpos hs.2.le]) measurableSet_Ico
    have hu : Set.Ico (-(2 * B)) 0 ∪ Set.Ioc 0 (2 * B) = Set.Icc (-(2 * B)) (2 * B) \ {0} := by
      ext s; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩; rcases lt_or_gt_of_ne hne with h | h; exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h, h2⟩]
    have hae : (Set.Icc (-(2 * B)) (2 * B) \ {(0 : ℝ)} : Set ℝ) =ᵐ[volume] Set.Icc (-(2 * B)) (2 * B) :=
      sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp))
    exact (by rw [← hu]; exact h2.union h1 : IntegrableOn _ (Set.Icc (-(2 * B)) (2 * B) \ {0}) volume).congr_set_ae hae.symm
  have hsub_int : ∀ a ∈ S, IntegrableOn (fun b : ℝ => |a - b| ^ (-(1 : ℝ) / 2)) S volume ∧
      ∫ b in S, ‖|a - b| ^ (-(1 : ℝ) / 2)‖ ≤ ∫ s in Set.Icc (-(2 * B)) (2 * B), |s| ^ (-(1 : ℝ) / 2) := fun a ha => by
    have htr : IntegrableOn (fun b : ℝ => |b - a| ^ (-(1 : ℝ) / 2)) ((fun b => b - a) ⁻¹' Set.Icc (-(2 * B)) (2 * B)) volume :=
      ((measurePreserving_sub_right volume a).integrableOn_comp_preimage (measurableEmbedding_subRight a)
        (f := fun s : ℝ => |s| ^ (-(1 : ℝ) / 2)) (s := Set.Icc (-(2 * B)) (2 * B))).mpr h1d
    have hsub_s : S ⊆ (fun b => b - a) ⁻¹' Set.Icc (-(2 * B)) (2 * B) := fun b hb => by
      simp only [Set.mem_preimage, Set.mem_Icc] at hb ⊢; exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    refine ⟨(htr.mono_set hsub_s).congr_fun (fun b _ => by rw [abs_sub_comm]) measurableSet_Icc, ?_⟩
    have hnorm : ∫ b in S, ‖|a - b| ^ (-(1 : ℝ) / 2)‖ = ∫ b in S, |b - a| ^ (-(1 : ℝ) / 2) :=
      setIntegral_congr_fun measurableSet_Icc fun b _ => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sub_comm]
    rw [hnorm]
    calc ∫ b in S, |b - a| ^ (-(1 : ℝ) / 2)
        ≤ ∫ b in (fun b => b - a) ⁻¹' Set.Icc (-(2 * B)) (2 * B), |b - a| ^ (-(1 : ℝ) / 2) :=
          setIntegral_mono_set htr (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hsub_s.eventuallyLE
      _ = ∫ s in Set.Icc (-(2 * B)) (2 * B), |s| ^ (-(1 : ℝ) / 2) :=
          (measurePreserving_sub_right volume a).setIntegral_preimage_emb (measurableEmbedding_subRight a)
            (fun s : ℝ => |s| ^ (-(1 : ℝ) / 2)) (Set.Icc (-(2 * B)) (2 * B))
  have hS_fin : volume S ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hSS_fin : volume (S ×ˢ S) ≠ ⊤ := by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top hS_fin hS_fin
  have hbox : IntegrableOn (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2)) ((S ×ˢ S) ×ˢ (S ×ˢ S)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (integrable_prod_iff (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).abs.pow_const _).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
      have h1 : IntegrableOn (fun y : ℝ × ℝ => |x.1 - y.1| ^ (-(1 : ℝ) / 2) * (1 : ℝ)) (S ×ˢ S) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (hsub_int x.1 hx.1).1.mul_prod (integrableOn_const hS_fin)
      exact h1.congr_fun (fun _ _ => by simp) (measurableSet_Icc.prod measurableSet_Icc)
    · let M : ℝ := (volume S).toReal * ∫ s in Set.Icc (-(2 * B)) (2 * B), |s| ^ (-(1 : ℝ) / 2)
      refine (integrableOn_const (C := M) hSS_fin).mono'
        ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).abs.pow_const _).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : ∫ y in S ×ˢ S, ‖|x.1 - y.1| ^ (-(1 : ℝ) / 2)‖ =
          (∫ y₁ in S, ‖|x.1 - y₁| ^ (-(1 : ℝ) / 2)‖) * (volume S).toReal := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          show (fun y : ℝ × ℝ => ‖|x.1 - y.1| ^ (-(1 : ℝ) / 2)‖) = fun y => ‖|x.1 - y.1| ^ (-(1 : ℝ) / 2)‖ * (1 : ℝ) from funext fun _ => (mul_one _).symm,
          integral_prod_mul (f := fun y₁ : ℝ => ‖|x.1 - y₁| ^ (-(1 : ℝ) / 2)‖) (g := fun _ : ℝ => (1 : ℝ)),
          setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
      dsimp only [Function.comp_apply, Pi.sub_apply]; rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_left (hsub_int x.1 hx.1).2 ENNReal.toReal_nonneg
  exact hbox.mono_set (Set.prod_mono hKsub hKsub)

/-- **Free Lattice Green Function `L^p_loc` Convergence (`p = 2` and `p = 4`):**
for any bounded `K ⊆ ℝ²`, `m > 0`, and `δ_n → 0⁺`,
`∫_{(x,y) ∈ K × K} |G_{δ_n, ℝ²}(⌊x/δ_n⌋ - ⌊y/δ_n⌋) - C_{ℝ²}(x - y)|^p → 0`. -/
theorem tendsto_freeLatticeGreen_floor_Lp {m : ℝ} (hm : 0 < m) {K : Set (ℝ × ℝ)}
    (hKb : Bornology.IsBounded K) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0))
    (p : ℕ) (hp : p = 2 ∨ p = 4) :
    Tendsto (fun n => ∫ xy in K ×ˢ K,
        |freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2) -
          freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)| ^ p) atTop (nhds 0) := by
  let C : ℝ := 32 * freeGreenLogConst m
  have hC : 0 < C := by have := freeGreenLogConst_pos m; positivity
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => (2 * C) ^ p * (2 + |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2))
  have hKfin : volume (K ×ˢ K) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℝ × ℝ)
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.prod_mono hR hR)) ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top
  have hG_int : IntegrableOn G (K ×ˢ K) volume :=
    ((integrableOn_const hKfin).add (integrableOn_fst_sub_rpow_neg_half hKb)).const_mul ((2 * C) ^ p)
  have hae_ne : ∀ᵐ xy ∂(volume.restrict (K ×ˢ K)), xy.1.1 ≠ xy.2.1 := by
    have hzero : volume {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = 0 := by
      have hmeas : MeasurableSet {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
      have hsec : ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = {x.1} ×ˢ Set.univ :=
        fun x => by ext y; simp [eq_comm]
      rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
      simp_rw [hsec, Measure.volume_eq_prod, Measure.prod_prod]; simp
    exact ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero)
  have hmeas_disc : ∀ n, Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2)) := fun n => by
    have hf : Measurable (latticeFloor (δ n)) :=
      (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
    exact (measurable_of_countable (freeLatticeGreen (δ n) m)).comp ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
  have hlim_ae : ∀ᵐ xy ∂(volume.restrict (K ×ˢ K)), Tendsto (fun n =>
      freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2)) atTop
      (nhds (freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2))) := by
    filter_upwards [hae_ne] with xy hne
    have hu : (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2) ≠ (0, 0) := fun h0 => hne (sub_eq_zero.mp (congrArg Prod.fst h0))
    have h1 := tendsto_latticeScale_floor hδ_pos hδ0 xy.1; have h2 := tendsto_latticeScale_floor hδ_pos hδ0 xy.2
    have hz : Tendsto (fun n => latticeScale (δ n) (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2))
        atTop (nhds (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)) :=
      (((continuous_fst.continuousAt.tendsto.comp h1).sub (continuous_fst.continuousAt.tendsto.comp h2)).prodMk_nhds
        ((continuous_snd.continuousAt.tendsto.comp h1).sub (continuous_snd.continuousAt.tendsto.comp h2))).congr
        fun n => by ext <;> simp [latticeScale, mul_sub]
    exact tendsto_freeLatticeGreen_of_tendsto hm hu hδ_pos hδ0 hz
  have hmeas_cont : AEStronglyMeasurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)) (volume.restrict (K ×ˢ K)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmeas_disc n).aestronglyMeasurable) hlim_ae
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have hpt : ∀ᵐ xy ∂(volume.restrict (K ×ˢ K)), Tendsto (fun n =>
      |freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2) -
        freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)| ^ p) atTop (nhds 0) :=
    hlim_ae.mono fun xy hlim => by
      simpa [sub_self, abs_zero, zero_pow hp0] using (hlim.sub_const (freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2))).abs.pow p
  have hdom : ∀ n, ∀ᵐ xy ∂(volume.restrict (K ×ˢ K)),
      ‖|freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2) -
        freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)| ^ p‖ ≤ G xy := fun n => by
    filter_upwards [hae_ne] with xy hne
    have hxy : xy.1 ≠ xy.2 := fun h => hne (congrArg Prod.fst h)
    have hu : (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2) ≠ (0, 0) := fun h0 => hne (sub_eq_zero.mp (congrArg Prod.fst h0))
    set d := euclidNorm2D (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)
    have hd_pos : 0 < d := (euclidNorm2D_pos_iff _).mpr hu
    have habs : |freeLatticeGreen (δ n) m (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2) -
        freeGreenR2 m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)| ≤ C * (1 + d ^ (-(1 : ℝ) / 8)) := by
      have h1 := freeLatticeGreen_floor_le_rpow (hδ_pos n) hm hxy; have h2 := freeGreenR2_le_rpow hm hu
      have hnn1 := freeLatticeGreen_nonneg (hδ_pos n) hm (latticeFloor (δ n) xy.1 - latticeFloor (δ n) xy.2)
      have hnn2 := freeGreenR2_nonneg m (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)
      rw [abs_le]; dsimp only [C]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    have hpow_le : (C * (1 + d ^ (-(1 : ℝ) / 8))) ^ p ≤ (2 * C) ^ p * (1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ))) := by
      have hmpow : (max 1 (d ^ (-(1 : ℝ) / 8))) ^ p ≤ 1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ)) := by
        rcases le_total 1 (d ^ (-(1 : ℝ) / 8)) with h | h
        · rw [max_eq_right h, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; linarith
        · rw [max_eq_left h, one_pow]; linarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8 * (p : ℝ))]
      have hsum : (1 + d ^ (-(1 : ℝ) / 8)) ^ p ≤ 2 ^ p * (1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ))) := by
        calc (1 + d ^ (-(1 : ℝ) / 8)) ^ p ≤ (2 * max 1 (d ^ (-(1 : ℝ) / 8))) ^ p :=
              pow_le_pow_left₀ (by positivity) (by linarith [le_max_left (1 : ℝ) (d ^ (-(1 : ℝ) / 8)), le_max_right (1 : ℝ) (d ^ (-(1 : ℝ) / 8))]) p
          _ = 2 ^ p * (max 1 (d ^ (-(1 : ℝ) / 8))) ^ p := mul_pow _ _ _
          _ ≤ 2 ^ p * (1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ))) := mul_le_mul_of_nonneg_left hmpow (by positivity)
      calc (C * (1 + d ^ (-(1 : ℝ) / 8))) ^ p = C ^ p * (1 + d ^ (-(1 : ℝ) / 8)) ^ p := mul_pow _ _ _
        _ ≤ C ^ p * (2 ^ p * (1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ)))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 * C) ^ p * (1 + d ^ (-(1 : ℝ) / 8 * (p : ℝ))) := by rw [← mul_assoc, ← mul_pow, mul_comm C 2]
    have hexp_le : d ^ (-(1 : ℝ) / 8 * (p : ℝ)) ≤ 1 + |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2) := by
      have ha_pos : 0 < |xy.1.1 - xy.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have ha_le : |xy.1.1 - xy.2.1| ≤ d := by
        dsimp [d, euclidNorm2D]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (xy.1.2 - xy.2.2)])
      have hd_le_a : d ^ (-(1 : ℝ) / 2) ≤ |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hd_pos.le, Real.rpow_neg ha_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_le_rpow ha_pos.le ha_le (by norm_num))
      rcases le_total 1 d with hd1 | hd1
      · linarith [Real.rpow_le_one_of_one_le_of_nonpos hd1 (show -(1 : ℝ) / 8 * (p : ℝ) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) p]), Real.rpow_nonneg ha_pos.le (-(1 : ℝ) / 2)]
      · have hexp : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 8 * (p : ℝ) := by rcases hp with rfl | rfl <;> norm_num
        linarith [Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hexp]
    exact ((pow_le_pow_left₀ (abs_nonneg _) habs p).trans hpow_le).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  simpa using tendsto_integral_of_dominated_convergence G
    (fun n => ((hmeas_disc n).aestronglyMeasurable.sub hmeas_cont).norm.pow p) hG_int hdom hpt

end

end SymmetryPhysics.QFT2D.Phi42D
