/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.OscillatingModeMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# 2D Massive Yukawa Green's Function, Torus Heat-Kernel Poisson Summation & Volume Limit

Constructs the 2D Euclidean massive Yukawa Green's function `Δ_m(d) = (1/(2π)) K₀(m |d|)` via
its Schwinger proper-time representation and derives the periodic massive Green's function on any
rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`):

1. **2D Massive Yukawa Green's Function (`euclidDist2D`, `yukawaGreen2D`,
   `yukawaGreen2D_eq_cosh_integral`, `yukawaGreen2D_pos`, `yukawaGreen2D_le_exp_div_sqrt`):**
   proves the exact `cosh` integral identity
   `Δ_m(d) = (1/(4π)) ∫_{-∞}^∞ exp(-m |d| cosh u) du`, strict positivity for `d ≠ 0`, and the
   exact Bessel-type exponential decay `Δ_m(d) ≤ exp(-m |d|) / √(8π m |d|)`.
2. **1D & 2D Heat-Kernel Poisson Summation (`heatKernel1D`, `heatKernel1D_eq_poisson`,
   `torusHeatKernel`, `torusHeatKernel_eq_mul`, `torusHeatKernel_eq_poisson`):**
   derives exact 1D and 2D torus heat-kernel Poisson summation directly from Mathlib's
   `jacobiTheta₂_functional_equation`.
3. **Torus Periodic Massive Green's Function & Infinite-Volume Limit (`torusMassiveGreen`,
   `summable_torusMassiveGreen_terms`, `torusMassiveGreen_eq_heat_integral`,
   `tendsto_torusMassiveGreen_atTop`):**
   proves exact agreement with the heat-kernel proper-time integral for every `d ∉ L₁ ℤ × L₂ ℤ`
   and exponential convergence `torusMassiveGreen (s L₁) (s L₂) m d → yukawaGreen2D m d` as
   `s → ∞` for every fixed `d ≠ 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. 2D Massive Yukawa Green's Function `Δ_m(d) = (1/(2π)) K₀(m |d|)` -/

/-- Euclidean distance `|d| = √(d₁² + d₂²)` on `ℝ²`. -/
def euclidDist2D (d : ℝ × ℝ) : ℝ :=
  Real.sqrt (d.1 ^ 2 + d.2 ^ 2)

lemma euclidDist2D_nonneg (d : ℝ × ℝ) : 0 ≤ euclidDist2D d :=
  Real.sqrt_nonneg _

lemma euclidDist2D_sq (d : ℝ × ℝ) : euclidDist2D d ^ 2 = d.1 ^ 2 + d.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma euclidDist2D_pos {d : ℝ × ℝ} (hd : d ≠ (0, 0)) : 0 < euclidDist2D d := by
  unfold euclidDist2D
  refine Real.sqrt_pos.mpr ?_
  have hne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · linarith [sq_pos_of_ne_zero h1, sq_nonneg d.2]
  · linarith [sq_pos_of_ne_zero h2, sq_nonneg d.1]

lemma euclidDist2D_neg (d : ℝ × ℝ) : euclidDist2D (-d) = euclidDist2D d := by
  unfold euclidDist2D; simp

/-- 2D Euclidean massive Yukawa Green's function `Δ_m(d) = (1/(2π)) K₀(m |d|)` defined by its
Schwinger proper-time integral `(1/(4π)) ∫₀^∞ t⁻¹ exp(-m² t - |d|² / (4 t)) dt`. -/
def yukawaGreen2D (m : ℝ) (d : ℝ × ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ t in Set.Ioi (0 : ℝ), (1 / t) * Real.exp (-(m ^ 2) * t - (d.1 ^ 2 + d.2 ^ 2) / (4 * t))

lemma yukawaGreen2D_nonneg (m : ℝ) (d : ℝ × ℝ) : 0 ≤ yukawaGreen2D m d := by
  unfold yukawaGreen2D
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (div_nonneg zero_le_one ht.le) (Real.exp_pos _).le

lemma yukawaGreen2D_neg (m : ℝ) (d : ℝ × ℝ) : yukawaGreen2D m (-d) = yukawaGreen2D m d := by
  unfold yukawaGreen2D; simp

/-- Elementary hyperbolic lower bound `1 + u² / 2 ≤ cosh u` for all `u ∈ ℝ`. -/
lemma one_add_half_sq_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ (Real.exp x + Real.exp (-x)) / 2 - 1 - x ^ 2 / 2 by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · linarith [hnonneg u hu]
    · have h := hnonneg (-u) (neg_nonneg.mpr hu)
      rw [neg_neg, neg_sq] at h
      linarith
  intro x hx
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h1_ge : ∀ t : ℝ, 1 ≤ (Real.exp t + Real.exp (-t)) / 2 := fun t => by
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hsinh : ∀ y : ℝ, 0 ≤ y → y ≤ (Real.exp y - Real.exp (-y)) / 2 := fun y hy => by
    have hmono : MonotoneOn (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2 - t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous _).continuousOn
        (by fun_prop : Differentiable ℝ _).differentiableOn fun t _ => ?_
      have hd_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using ((hasDerivAt_id t).neg).exp
      have hd : HasDerivAt (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2 - s)
          ((Real.exp t - (-Real.exp (-t))) / 2 - 1) t :=
        (((Real.hasDerivAt_exp t).sub hd_neg).div_const 2).sub (hasDerivAt_id t)
      rw [hd.deriv, sub_neg_eq_add]
      linarith [h1_ge t]
    have h0 := hmono h0_mem hy hy
    simp at h0; linarith
  have hmono2 : MonotoneOn (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2 - 1 - t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous _).continuousOn
      (by fun_prop : Differentiable ℝ _).differentiableOn fun t ht => ?_
    have hd_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using ((hasDerivAt_id t).neg).exp
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa [pow_one] using ((hasDerivAt_pow 2 t).div_const 2)
    have hd : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2 - 1 - s ^ 2 / 2)
        ((Real.exp t + (-Real.exp (-t))) / 2 - t) t :=
      ((((Real.hasDerivAt_exp t).add hd_neg).div_const 2).sub_const 1).sub hsq
    rw [hd.deriv, ← sub_eq_add_neg]
    have ht0 : 0 ≤ t := by
      have : t ∈ interior (Set.Ici (0 : ℝ)) := ht
      rw [interior_Ici] at this; exact this.le
    linarith [hsinh t ht0]
  have h0 := hmono2 h0_mem hx hx
  simp at h0; linarith

lemma integrable_exp_neg_mul_cosh {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (-a * Real.cosh u)) volume := by
  refine ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (Real.exp (-a))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc := one_add_half_sq_le_cosh u
  nlinarith

/-- **Exact `cosh` Integral Representation of `yukawaGreen2D`:**
for `m > 0` and `d ≠ (0, 0)`,
`yukawaGreen2D m d = (1 / (4π)) ∫_{-∞}^∞ exp(-m |d| cosh u) du`. -/
theorem yukawaGreen2D_eq_cosh_integral {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    yukawaGreen2D m d =
      (1 / (4 * Real.pi)) * ∫ u : ℝ, Real.exp (-(m * euclidDist2D d) * Real.cosh u) := by
  set r : ℝ := euclidDist2D d
  have hr : 0 < r := euclidDist2D_pos hd
  set c : ℝ := r / (2 * m)
  have hc : 0 < c := by dsimp [c]; positivity
  let φ : ℝ → ℝ := fun u => c * Real.exp u
  have hφ_img : φ '' Set.univ = Set.Ioi 0 := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, rfl⟩; positivity
    · intro ht
      refine ⟨Real.log (t / c), ?_⟩
      rw [Real.exp_log (div_pos ht hc), mul_div_cancel₀ _ hc.ne']
  have hφ_inj : Set.InjOn φ Set.univ := fun u _ v _ huv => by
    dsimp [φ] at huv
    exact Real.exp_injective (mul_left_cancel₀ hc.ne' huv)
  have hφ_deriv : ∀ u ∈ Set.univ, HasDerivWithinAt φ (φ u) Set.univ u := fun u _ =>
    ((Real.hasDerivAt_exp u).const_mul c).hasDerivWithinAt
  unfold yukawaGreen2D
  congr 1
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφ_deriv hφ_inj]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hφ_pos : 0 < φ u := mul_pos hc (Real.exp_pos u)
  rw [smul_eq_mul, abs_of_pos hφ_pos, ← mul_assoc, mul_one_div_cancel hφ_pos.ne', one_mul]
  congr 1
  have hr2 : d.1 ^ 2 + d.2 ^ 2 = r ^ 2 := (euclidDist2D_sq d).symm
  rw [hr2, Real.cosh_eq]
  dsimp [φ, c]
  rw [Real.exp_neg]
  field_simp [hm.ne', hr.ne', (Real.exp_pos u).ne']
  ring

/-- **Strict Positivity of the 2D Yukawa Green's Function (`m > 0`, `d ≠ 0`).** -/
theorem yukawaGreen2D_pos {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    0 < yukawaGreen2D m d := by
  rw [yukawaGreen2D_eq_cosh_integral hm hd]
  refine mul_pos (by positivity) ?_
  have hint := integrable_exp_neg_mul_cosh (mul_pos hm (euclidDist2D_pos hd))
  have h1 : 0 < ∫ u in Set.Icc (0 : ℝ) 1, Real.exp (-(m * euclidDist2D d) * Real.cosh u) := by
    have hlo : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-(m * euclidDist2D d) * Real.exp 1) ≤ Real.exp (-(m * euclidDist2D d) * Real.cosh u) := by
      intro u hu
      refine Real.exp_le_exp.mpr ?_
      have hc : Real.cosh u ≤ Real.exp 1 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
        have h2 : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hu.1])
        linarith
      nlinarith [mul_pos hm (euclidDist2D_pos hd)]
    have hpos_const : 0 < ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-(m * euclidDist2D d) * Real.exp 1) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
      exact Real.exp_pos _
    exact lt_of_lt_of_le hpos_const (setIntegral_mono_on
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) hint.integrableOn measurableSet_Icc hlo)
  exact lt_of_lt_of_le h1 (setIntegral_le_integral hint (Eventually.of_forall fun _ => (Real.exp_pos _).le))

/-- **Exact Exponential Bessel Upper Bound for the 2D Yukawa Green's Function:**
for every `m > 0` and `d ≠ (0, 0)`,
`yukawaGreen2D m d ≤ exp(-m |d|) / √(8π m |d|)`. -/
theorem yukawaGreen2D_le_exp_div_sqrt {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    yukawaGreen2D m d ≤
      Real.exp (-(m * euclidDist2D d)) / Real.sqrt (8 * Real.pi * m * euclidDist2D d) := by
  set a : ℝ := m * euclidDist2D d
  have ha : 0 < a := mul_pos hm (euclidDist2D_pos hd)
  rw [yukawaGreen2D_eq_cosh_integral hm hd]
  have hle : ∫ u : ℝ, Real.exp (-a * Real.cosh u) ≤
      ∫ u : ℝ, Real.exp (-a) * Real.exp (-(a / 2) * u ^ 2) := by
    refine integral_mono (integrable_exp_neg_mul_cosh ha)
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _) fun u => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc := one_add_half_sq_le_cosh u
    nlinarith
  rw [integral_const_mul, integral_gaussian (a / 2)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (4 * Real.pi))
  have hrhs : (1 / (4 * Real.pi)) * (Real.exp (-a) * Real.sqrt (Real.pi / (a / 2))) =
      Real.exp (-a) / Real.sqrt (8 * Real.pi * m * euclidDist2D d) := by
    have hsqrt_eq : Real.sqrt (Real.pi / (a / 2)) / (4 * Real.pi) =
        1 / Real.sqrt (8 * Real.pi * a) := by
      have h4pi : 4 * Real.pi = Real.sqrt (16 * Real.pi ^ 2) := by
        rw [show 16 * Real.pi ^ 2 = (4 * Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [h4pi, ← Real.sqrt_div (by positivity), one_div, ← Real.sqrt_inv]
      congr 1; field_simp [Real.pi_ne_zero, ha.ne']; ring
    have ha_eq : 8 * Real.pi * m * euclidDist2D d = 8 * Real.pi * a := by dsimp [a]; ring
    rw [ha_eq]
    calc (1 / (4 * Real.pi)) * (Real.exp (-a) * Real.sqrt (Real.pi / (a / 2)))
        = Real.exp (-a) * (Real.sqrt (Real.pi / (a / 2)) / (4 * Real.pi)) := by ring
      _ = Real.exp (-a) * (1 / Real.sqrt (8 * Real.pi * a)) := by rw [hsqrt_eq]
      _ = Real.exp (-a) / Real.sqrt (8 * Real.pi * a) := by ring
  linarith

/-! ### 2. 1D & 2D Heat-Kernel Poisson Summation on `T²(L₁, L₂)` -/

/-- 1D periodic circle heat kernel on `ℝ / L ℤ`. -/
def heatKernel1D (L d t : ℝ) : ℝ :=
  (1 / L) * ∑' k : ℤ, Real.exp (-(2 * Real.pi * (k : ℝ) / L) ^ 2 * t) *
    Real.cos (2 * Real.pi * (k : ℝ) * d / L)

/-- 2D rectangular-torus heat kernel on `T²(L₁, L₂)`. -/
def torusHeatKernel (L₁ L₂ : ℝ) (d : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / (L₁ * L₂)) * ∑' k : ℤ × ℤ,
    Real.exp (-lapEigRect L₁ L₂ k * t) *
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))

lemma summable_exp_neg_quad_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le hlt)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n => by simp⟩

lemma summable_heatKernel1D_terms {L : ℝ} (hL : 0 < L) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ => Real.exp (-(2 * Real.pi * (k : ℝ) / L) ^ 2 * t) *
      Real.cos (2 * Real.pi * (k : ℝ) * d / L)) := by
  set c : ℝ := (2 * Real.pi / L) ^ 2 * t
  have hc : 0 < c := by dsimp [c]; positivity
  refine (summable_exp_neg_quad_int hc).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hrew : -(2 * Real.pi * (k : ℝ) / L) ^ 2 * t = -c * (k : ℝ) ^ 2 := by dsimp [c]; ring
  rw [hrew]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- **Exact 1D Heat-Kernel Poisson Summation (from `jacobiTheta₂_functional_equation`):**
for `L > 0`, `d ∈ ℝ`, and `t > 0`,
`(1 / L) ∑_{k ∈ ℤ} e^{-(2π k / L)² t} cos(2π k d / L) = (1 / √(4π t)) ∑_{n ∈ ℤ} e^{-(d + n L)² / (4 t)}`. -/
theorem heatKernel1D_eq_poisson {L : ℝ} (hL : 0 < L) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernel1D L d t =
      (1 / Real.sqrt (4 * Real.pi * t)) * ∑' n : ℤ, Real.exp (-(d + (n : ℝ) * L) ^ 2 / (4 * t)) := by
  set τ : ℂ := Complex.I * ((4 * Real.pi * t / L ^ 2 : ℝ) : ℂ)
  have hτ_im : 0 < τ.im := by
    dsimp [τ]; rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp; positivity
  set z : ℂ := ((d / L : ℝ) : ℂ)
  have hfe := jacobiTheta₂_functional_equation z τ
  have hre_lhs : (jacobiTheta₂ z τ).re =
      ∑' k : ℤ, Real.exp (-(2 * Real.pi * (k : ℝ) / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * (k : ℝ) * d / L) := by
    unfold jacobiTheta₂
    have hs := (summable_jacobiTheta₂_term_iff z τ).mpr hτ_im
    have hre := (Complex.reCLM.hasSum hs.hasSum).tsum_eq.symm
    change Complex.reCLM (∑' k : ℤ, jacobiTheta₂_term k z τ) = _
    rw [hre]; refine tsum_congr fun k => ?_
    change (jacobiTheta₂_term k z τ).re = _
    dsimp [jacobiTheta₂_term, z, τ]
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * ((d / L : ℝ) : ℂ) +
        Real.pi * Complex.I * (k : ℂ) ^ 2 * (Complex.I * ((4 * Real.pi * t / L ^ 2 : ℝ) : ℂ)) =
        ((-(2 * Real.pi * (k : ℝ) / L) ^ 2 * t : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) * d / L : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hL.ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hmt : -Complex.I * τ = ((4 * Real.pi * t / L ^ 2 : ℝ) : ℂ) := by
    dsimp [τ]; push_cast
    linear_combination -(4 * (Real.pi : ℂ) * (t : ℂ) / (L : ℂ) ^ 2) * Complex.I_mul_I
  have hcpow : ((4 * Real.pi * t / L ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (4 * Real.pi * t) / L : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]
  have htau_inv : -1 / τ = Complex.I * ((L ^ 2 / (4 * Real.pi * t) : ℝ) : ℂ) := by
    dsimp [τ]; push_cast
    have hL2 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
    have h4pt : (4 * (Real.pi : ℂ) * (t : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, ht.ne']
    field_simp [Complex.I_ne_zero, hL2, h4pt]
    ring_nf; rw [Complex.I_sq]; ring
  have htau_inv_im : 0 < (-1 / τ).im := by
    rw [htau_inv, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp; positivity
  have hre_rhs : (1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) *
      Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) * jacobiTheta₂ (z / τ) (-1 / τ)).re =
      (L / Real.sqrt (4 * Real.pi * t)) *
        ∑' n : ℤ, Real.exp (-(d + (n : ℝ) * L) ^ 2 / (4 * t)) := by
    rw [hmt, hcpow]
    have hpre : (1 : ℂ) / ((Real.sqrt (4 * Real.pi * t) / L : ℝ) : ℂ) =
        ((L / Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL.ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [hpre, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    unfold jacobiTheta₂
    rw [← tsum_mul_left]
    have hs := ((summable_jacobiTheta₂_term_iff (z / τ) (-1 / τ)).mpr htau_inv_im).mul_left
      (Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ))
    have hre := (Complex.reCLM.hasSum hs.hasSum).tsum_eq.symm
    change Complex.reCLM (∑' n : ℤ, Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) *
      jacobiTheta₂_term n (z / τ) (-1 / τ)) = _
    rw [hre]
    rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => Real.exp (-(d + (n : ℝ) * L) ^ 2 / (4 * t)))]
    refine tsum_congr fun n => ?_
    change (Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) *
      jacobiTheta₂_term n (z / τ) (-1 / τ)).re = Real.exp (-(d + ((-n : ℤ) : ℝ) * L) ^ 2 / (4 * t))
    dsimp [jacobiTheta₂_term]
    rw [← Complex.exp_add]
    have harg : -Real.pi * Complex.I * z ^ 2 / τ +
        (2 * Real.pi * Complex.I * (n : ℂ) * (z / τ) + Real.pi * Complex.I * (n : ℂ) ^ 2 * (-1 / τ)) =
        ((-(d + ((-n : ℤ) : ℝ) * L) ^ 2 / (4 * t) : ℝ) : ℂ) := by
      rw [htau_inv]; dsimp [z, τ]; push_cast
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero, hLC, htC, hpiC]
      ring_nf; rw [Complex.I_sq]; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hEq := congrArg Complex.re hfe
  rw [hre_lhs, hre_rhs] at hEq
  unfold heatKernel1D
  rw [hEq, ← mul_assoc]
  congr 1; field_simp [hL.ne', (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Exact Factorization of the 2D Rectangular-Torus Heat Kernel:**
`torusHeatKernel L₁ L₂ d t = heatKernel1D L₁ d.1 t * heatKernel1D L₂ d.2 t`. -/
theorem torusHeatKernel_eq_mul {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ)
    {t : ℝ} (ht : 0 < t) :
    torusHeatKernel L₁ L₂ d t = heatKernel1D L₁ d.1 t * heatKernel1D L₂ d.2 t := by
  let a : ℤ → ℝ := fun k₁ => Real.exp (-(2 * Real.pi * (k₁ : ℝ) / L₁) ^ 2 * t)
  let b : ℤ → ℝ := fun k₂ => Real.exp (-(2 * Real.pi * (k₂ : ℝ) / L₂) ^ 2 * t)
  have ha_sum : Summable a :=
    (summable_exp_neg_quad_int (show 0 < (2 * Real.pi / L₁) ^ 2 * t by positivity)).congr fun k => by
      dsimp [a]; congr 1; ring
  have hb_sum : Summable b :=
    (summable_exp_neg_quad_int (show 0 < (2 * Real.pi / L₂) ^ 2 * t by positivity)).congr fun k => by
      dsimp [b]; congr 1; ring
  have hcc : Summable (fun k : ℤ × ℤ =>
      (a k.1 * Real.cos (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
      (b k.2 * Real.cos (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂))) :=
    (ha_sum.mul_of_nonneg hb_sum (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded
      fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        calc a k.1 * |Real.cos _| * (b k.2 * |Real.cos _|)
            ≤ a k.1 * 1 * (b k.2 * 1) := mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
              (by positivity) (by positivity)
          _ = a k.1 * b k.2 := by ring
  have hss : Summable (fun k : ℤ × ℤ =>
      (a k.1 * Real.sin (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
      (b k.2 * Real.sin (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂))) :=
    (ha_sum.mul_of_nonneg hb_sum (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded
      fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        calc a k.1 * |Real.sin _| * (b k.2 * |Real.sin _|)
            ≤ a k.1 * 1 * (b k.2 * 1) := mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
              (by positivity) (by positivity)
          _ = a k.1 * b k.2 := by ring
  have hss_zero : (∑' k : ℤ × ℤ,
      (a k.1 * Real.sin (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
      (b k.2 * Real.sin (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂))) = 0 := by
    let eFlip : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)
    have hflip := eFlip.tsum_eq (fun k : ℤ × ℤ =>
      (a k.1 * Real.sin (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
      (b k.2 * Real.sin (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂)))
    have hneg : (∑' k : ℤ × ℤ,
        (a (eFlip k).1 * Real.sin (2 * Real.pi * ((eFlip k).1 : ℝ) * d.1 / L₁)) *
        (b (eFlip k).2 * Real.sin (2 * Real.pi * ((eFlip k).2 : ℝ) * d.2 / L₂))) =
        -(∑' k : ℤ × ℤ,
        (a k.1 * Real.sin (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
        (b k.2 * Real.sin (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂))) := by
      rw [← tsum_neg]; refine tsum_congr fun ⟨k₁, k₂⟩ => ?_
      change a (-k₁) * Real.sin (2 * Real.pi * ((-k₁ : ℤ) : ℝ) * d.1 / L₁) *
          (b k₂ * Real.sin (2 * Real.pi * (k₂ : ℝ) * d.2 / L₂)) =
        -(a k₁ * Real.sin (2 * Real.pi * (k₁ : ℝ) * d.1 / L₁) *
          (b k₂ * Real.sin (2 * Real.pi * (k₂ : ℝ) * d.2 / L₂)))
      dsimp only [a]
      rw [Int.cast_neg]
      have h1 : -(2 * Real.pi * -(k₁ : ℝ) / L₁) ^ 2 * t = -(2 * Real.pi * (k₁ : ℝ) / L₁) ^ 2 * t := by ring
      have h2 : 2 * Real.pi * -(k₁ : ℝ) * d.1 / L₁ = -(2 * Real.pi * (k₁ : ℝ) * d.1 / L₁) := by ring
      rw [h1, h2, Real.sin_neg]; ring
    linarith
  have hsplit : (∑' k : ℤ × ℤ, Real.exp (-lapEigRect L₁ L₂ k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) =
      ∑' k : ℤ × ℤ,
        (a k.1 * Real.cos (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
        (b k.2 * Real.cos (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂)) := by
    have hpt : ∀ k : ℤ × ℤ,
        Real.exp (-lapEigRect L₁ L₂ k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂)) =
        (a k.1 * Real.cos (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
          (b k.2 * Real.cos (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂)) -
        (a k.1 * Real.sin (2 * Real.pi * (k.1 : ℝ) * d.1 / L₁)) *
          (b k.2 * Real.sin (2 * Real.pi * (k.2 : ℝ) * d.2 / L₂)) := fun k => by
      unfold lapEigRect; dsimp [a, b]
      rw [show -((2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 + (2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2) * t =
          -(2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 * t + -(2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2 * t by ring,
        Real.exp_add,
        show 2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂) =
          2 * Real.pi * (k.1 : ℝ) * d.1 / L₁ + 2 * Real.pi * (k.2 : ℝ) * d.2 / L₂ by ring,
        Real.cos_add]; ring
    simp_rw [hpt]; rw [hcc.tsum_sub hss, hss_zero, sub_zero]
  unfold torusHeatKernel heatKernel1D
  rw [hsplit]
  have hs1 := (summable_heatKernel1D_terms hL₁ d.1 ht).norm
  have hs2 := (summable_heatKernel1D_terms hL₂ d.2 ht).norm
  rw [← tsum_mul_tsum_of_summable_norm hs1 hs2]
  ring

/-- **Exact 2D Torus Heat-Kernel Poisson Summation:**
`torusHeatKernel L₁ L₂ d t = (1/(4π t)) ∑_{n ∈ ℤ²} exp(-((d₁ + n₁ L₁)² + (d₂ + n₂ L₂)²) / (4 t))`. -/
theorem torusHeatKernel_eq_poisson {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ)
    {t : ℝ} (ht : 0 < t) :
    torusHeatKernel L₁ L₂ d t =
      (1 / (4 * Real.pi * t)) *
        ∑' n : ℤ × ℤ, Real.exp (-((d.1 + (n.1 : ℝ) * L₁) ^ 2 + (d.2 + (n.2 : ℝ) * L₂) ^ 2) / (4 * t)) := by
  rw [torusHeatKernel_eq_mul hL₁ hL₂ d ht, heatKernel1D_eq_poisson hL₁ d.1 ht,
    heatKernel1D_eq_poisson hL₂ d.2 ht]
  have h1 : Summable (fun n₁ : ℤ => Real.exp (-(d.1 + (n₁ : ℝ) * L₁) ^ 2 / (4 * t))) := by
    have hbd : ∀ n₁ : ℤ, Real.exp (-(d.1 + (n₁ : ℝ) * L₁) ^ 2 / (4 * t)) ≤
        Real.exp (d.1 ^ 2 / (4 * t)) * Real.exp (-(L₁ ^ 2 / (8 * t)) * (n₁ : ℝ) ^ 2) := fun n₁ => by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiff : d.1 ^ 2 / (4 * t) + -(L₁ ^ 2 / (8 * t)) * (n₁ : ℝ) ^ 2 - -(d.1 + (n₁ : ℝ) * L₁) ^ 2 / (4 * t) =
          ((n₁ : ℝ) * L₁ + 2 * d.1) ^ 2 / (8 * t) := by field_simp [ht.ne']; ring
      linarith [show 0 ≤ ((n₁ : ℝ) * L₁ + 2 * d.1) ^ 2 / (8 * t) by positivity]
    exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbd
      ((summable_exp_neg_quad_int (by positivity : 0 < L₁ ^ 2 / (8 * t))).mul_left _)
  have h2 : Summable (fun n₂ : ℤ => Real.exp (-(d.2 + (n₂ : ℝ) * L₂) ^ 2 / (4 * t))) := by
    have hbd : ∀ n₂ : ℤ, Real.exp (-(d.2 + (n₂ : ℝ) * L₂) ^ 2 / (4 * t)) ≤
        Real.exp (d.2 ^ 2 / (4 * t)) * Real.exp (-(L₂ ^ 2 / (8 * t)) * (n₂ : ℝ) ^ 2) := fun n₂ => by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiff : d.2 ^ 2 / (4 * t) + -(L₂ ^ 2 / (8 * t)) * (n₂ : ℝ) ^ 2 - -(d.2 + (n₂ : ℝ) * L₂) ^ 2 / (4 * t) =
          ((n₂ : ℝ) * L₂ + 2 * d.2) ^ 2 / (8 * t) := by field_simp [ht.ne']; ring
      linarith [show 0 ≤ ((n₂ : ℝ) * L₂ + 2 * d.2) ^ 2 / (8 * t) by positivity]
    exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbd
      ((summable_exp_neg_quad_int (by positivity : 0 < L₂ ^ 2 / (8 * t))).mul_left _)
  have hsqrt : (1 / Real.sqrt (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * t)) =
      1 / (4 * Real.pi * t) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [mul_mul_mul_comm, hsqrt, tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
  congr 1; refine tsum_congr fun n => ?_
  rw [← Real.exp_add]; congr 1; ring

lemma torusHeatKernel_nonneg {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ torusHeatKernel L₁ L₂ d t := by
  rw [torusHeatKernel_eq_poisson hL₁ hL₂ d ht]
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)


end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
