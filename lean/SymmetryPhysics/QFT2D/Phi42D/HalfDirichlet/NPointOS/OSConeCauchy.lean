/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.OSShiftDeriv

/-!
# Single-Cut Lightcone Holomorphic Derivatives and Sharp Cauchy Estimate

Establishes the sharp single-cut Cauchy estimate for arbitrarily iterated lightcone derivatives
`D^+ = -(∂₁ + i ∂₂)` and `D^- = -(∂₁ - i ∂₂)` across any OS time cut:

1. `dirHDConeFormDeriv`: explicit `dirHDDiagMeasure`-polarized lightcone derivative forms
   `∂_{w_+}^a ∂_{w_-}^b dirHDConeForm (w_+ + w_-, i (w_+ - w_-)) u v` on `{Re w_+ > 0} × {Re w_- > 0}`.
2. `dirHDConeFormDeriv_norm_le`: two-step 1D Cauchy estimate giving
   `‖dirHDConeFormDeriv a b u v w_+ w_-‖ ≤ (a! / (Re w_+)^a) * (b! / (Re w_-)^b) * ‖u‖ * ‖v‖`.
3. `dirHDOSMkCLin_inner_derivLCIter_shift`: exact identification between the algebraic Leibniz
   lightcone derivatives on `CPosPolyR2` and `dirHDConeFormDeriv` at `((τ - i y)/2, (τ + i y)/2)`.
4. `dirHDOSMkCLin_inner_derivLCIter_shift_norm_le`: sharp single-cut bound
   `‖⟪u, mkCLin ((P.derivLCIter a b).shift τ y)⟫_ℂ‖ ≤ (2^{a+b} a! b! / τ^{a+b}) ‖u‖ ‖mkCLin P‖`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Lightcone Spectral Integrand and Polarized Holomorphic Derivatives -/

/-- Spectral integrand `(-(E + p))^a (-(E - p))^b exp(-w_+ (E + p) - w_- (E - p))`. -/
def coneLCIntegrand (a b : ℕ) (wP wM p : ℂ) : ℂ :=
  (-((p.re + p.im : ℝ) : ℂ)) ^ a * (-((p.re - p.im : ℝ) : ℂ)) ^ b *
    Complex.exp (-wP * ((p.re + p.im : ℝ) : ℂ) - wM * ((p.re - p.im : ℝ) : ℂ))

lemma coneLCIntegrand_zero (wP wM p : ℂ) :
    coneLCIntegrand 0 0 wP wM p = coneExpKernel (wP + wM, I * (wP - wM)) p := by
  unfold coneLCIntegrand coneExpKernel
  simp only [pow_zero, one_mul]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma pow_mul_exp_neg_le_factorial_div (n : ℕ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    r ^ n * Real.exp (-(δ * r)) ≤ (n.factorial : ℝ) / δ ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (δ * r) (mul_nonneg hδ.le hr) n
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(δ * r))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_pow, div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), one_mul] at hmul
  rw [le_div_iff₀ (pow_pos hδ n)]
  linarith

lemma coneLCIntegrand_norm_le (a b : ℕ) {wP wM p : ℂ} {δP δM : ℝ}
    (hδP : 0 < δP) (hδM : 0 < δM) (hwP : δP ≤ wP.re) (hwM : δM ≤ wM.re) (hp : |p.im| ≤ p.re) :
    ‖coneLCIntegrand a b wP wM p‖ ≤ ((a.factorial : ℝ) / δP ^ a) * ((b.factorial : ℝ) / δM ^ b) := by
  have h1 : 0 ≤ p.re + p.im := by linarith [(abs_le.mp hp).1]
  have h2 : 0 ≤ p.re - p.im := by linarith [(abs_le.mp hp).2]
  unfold coneLCIntegrand
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, Complex.norm_exp]
  have hre : (-wP * ((p.re + p.im : ℝ) : ℂ) - wM * ((p.re - p.im : ℝ) : ℂ)).re =
      -(wP.re * (p.re + p.im)) + -(wM.re * (p.re - p.im)) := by simp; ring
  rw [hre, Real.exp_add]
  have he1 : Real.exp (-(wP.re * (p.re + p.im))) ≤ Real.exp (-(δP * (p.re + p.im))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-(wM.re * (p.re - p.im))) ≤ Real.exp (-(δM * (p.re - p.im))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc (p.re + p.im) ^ a * (p.re - p.im) ^ b * (Real.exp (-(wP.re * (p.re + p.im))) * Real.exp (-(wM.re * (p.re - p.im))))
      = ((p.re + p.im) ^ a * Real.exp (-(wP.re * (p.re + p.im)))) *
          ((p.re - p.im) ^ b * Real.exp (-(wM.re * (p.re - p.im)))) := by ring
    _ ≤ ((p.re + p.im) ^ a * Real.exp (-(δP * (p.re + p.im)))) *
          ((p.re - p.im) ^ b * Real.exp (-(δM * (p.re - p.im)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (pow_nonneg h1 _))
          (mul_le_mul_of_nonneg_left he2 (pow_nonneg h2 _)) (by positivity) (by positivity)
    _ ≤ ((a.factorial : ℝ) / δP ^ a) * ((b.factorial : ℝ) / δM ^ b) :=
        mul_le_mul (pow_mul_exp_neg_le_factorial_div a hδP h1) (pow_mul_exp_neg_le_factorial_div b hδM h2)
          (by positivity) (by positivity)

/-- Diagonal spectral-measure integral for lightcone derivatives of order `(a, b)`. -/
def dirHDDiagDeriv (a b : ℕ)
    (x : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    (wP wM : ℂ) : ℂ :=
  ∫ p, coneLCIntegrand a b wP wM p ∂(dirHDDiagMeasure (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) x)

/-- Polarized lightcone derivative form `∂_{w_+}^a ∂_{w_-}^b dirHDConeForm (w_+ + w_-, i (w_+ - w_-)) u v`. -/
def dirHDConeFormDeriv (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    (wP wM : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * (dirHDDiagDeriv hm hlam a b (u + v) wP wM - dirHDDiagDeriv hm hlam a b (u - v) wP wM -
    I * (dirHDDiagDeriv hm hlam a b (u + I • v) wP wM - dirHDDiagDeriv hm hlam a b (u - I • v) wP wM))

lemma dirHDConeFormDeriv_zero (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    (wP wM : ℂ) :
    dirHDConeFormDeriv hm hlam 0 0 u v wP wM =
      dirHDConeForm (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) (wP + wM, I * (wP - wM)) u v := by
  unfold dirHDConeFormDeriv dirHDDiagDeriv dirHDConeForm
  simp_rw [coneLCIntegrand_zero]

lemma dirHDConeFormDeriv_zero_norm_le
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    ‖dirHDConeFormDeriv hm hlam 0 0 u v wP wM‖ ≤ ‖u‖ * ‖v‖ := by
  rw [dirHDConeFormDeriv_zero]
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hmem : (wP + wM, I * (wP - wM)) ∈ closedEuclidTube2D := by
    change |(I * (wP - wM)).im| ≤ (wP + wM).re
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
      Complex.sub_re, Complex.add_re]
    rw [abs_le]; constructor <;> linarith
  rw [← dirHDConeClosedC_inner hMB hmem]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((dirHDConeClosedC hMB _ hmem).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (dirHDConeClosedC_norm_le hMB hmem))) (norm_nonneg u))

private lemma dirHDDiagDeriv_hasDerivAt_left (a b : ℕ)
    (x : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    HasDerivAt (fun w => dirHDDiagDeriv hm hlam a b x w wM) (dirHDDiagDeriv hm hlam (a + 1) b x wP wM) wP := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
  let δP : ℝ := wP.re / 2
  have hδP : 0 < δP := half_pos hwP
  let B : ℝ := (((a + 1).factorial : ℝ) / δP ^ (a + 1)) * ((b.factorial : ℝ) / wM.re ^ b)
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun p => coneLCIntegrand a b w wM p) (dirHDDiagMeasure hMB x) := by
    unfold coneLCIntegrand; fun_prop
  have hint : Integrable (fun p => coneLCIntegrand a b wP wM p) (dirHDDiagMeasure hMB x) :=
    (integrable_const (((a.factorial : ℝ) / wP.re ^ a) * ((b.factorial : ℝ) / wM.re ^ b))).mono' (hmeas wP)
      ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
        coneLCIntegrand_norm_le a b hwP hwM le_rfl le_rfl hp)
  have hderiv_pt (p : ℂ) (w : ℂ) :
      HasDerivAt (fun z => coneLCIntegrand a b z wM p) (coneLCIntegrand (a + 1) b w wM p) w := by
    unfold coneLCIntegrand
    have h1 : HasDerivAt (fun z : ℂ => -z * ((p.re + p.im : ℝ) : ℂ) - wM * ((p.re - p.im : ℝ) : ℂ))
        (-((p.re + p.im : ℝ) : ℂ)) w := by
      have ha := ((hasDerivAt_id w).neg.mul_const ((p.re + p.im : ℝ) : ℂ)).sub_const (wM * ((p.re - p.im : ℝ) : ℂ))
      simpa using ha
    have h2 := (h1.cexp).const_mul ((-((p.re + p.im : ℝ) : ℂ)) ^ a * (-((p.re - p.im : ℝ) : ℂ)) ^ b)
    exact h2.congr_deriv (by rw [pow_succ]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds wP hδP)
    (Eventually.of_forall hmeas) hint (by unfold coneLCIntegrand; fun_prop)
    ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp w hw => by
      have hw_re : δP ≤ w.re := by
        have h1 : |w.re - wP.re| ≤ ‖w - wP‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - wP)
        have h2 : ‖w - wP‖ < δP := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        dsimp only [δP] at h2 ⊢; linarith [(abs_le.mp (h1.trans h2.le)).1]
      exact coneLCIntegrand_norm_le (a + 1) b hδP hwM hw_re le_rfl hp)
    (integrable_const B) (ae_of_all _ fun p w _ => hderiv_pt p w)).2

private lemma dirHDDiagDeriv_hasDerivAt_right (a b : ℕ)
    (x : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    HasDerivAt (fun w => dirHDDiagDeriv hm hlam a b x wP w) (dirHDDiagDeriv hm hlam a (b + 1) x wP wM) wM := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
  let δM : ℝ := wM.re / 2
  have hδM : 0 < δM := half_pos hwM
  let B : ℝ := ((a.factorial : ℝ) / wP.re ^ a) * (((b + 1).factorial : ℝ) / δM ^ (b + 1))
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun p => coneLCIntegrand a b wP w p) (dirHDDiagMeasure hMB x) := by
    unfold coneLCIntegrand; fun_prop
  have hint : Integrable (fun p => coneLCIntegrand a b wP wM p) (dirHDDiagMeasure hMB x) :=
    (integrable_const (((a.factorial : ℝ) / wP.re ^ a) * ((b.factorial : ℝ) / wM.re ^ b))).mono' (hmeas wM)
      ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
        coneLCIntegrand_norm_le a b hwP hwM le_rfl le_rfl hp)
  have hderiv_pt (p : ℂ) (w : ℂ) :
      HasDerivAt (fun z => coneLCIntegrand a b wP z p) (coneLCIntegrand a (b + 1) wP w p) w := by
    unfold coneLCIntegrand
    have h1 : HasDerivAt (fun z : ℂ => -wP * ((p.re + p.im : ℝ) : ℂ) - z * ((p.re - p.im : ℝ) : ℂ))
        (-((p.re - p.im : ℝ) : ℂ)) w := by
      have ha : HasDerivAt (fun z : ℂ => -wP * ((p.re + p.im : ℝ) : ℂ) - z * ((p.re - p.im : ℝ) : ℂ))
          (0 - 1 * ((p.re - p.im : ℝ) : ℂ)) w :=
        (hasDerivAt_const w (-wP * ((p.re + p.im : ℝ) : ℂ))).sub
          ((hasDerivAt_id w).mul_const ((p.re - p.im : ℝ) : ℂ))
      exact ha.congr_deriv (by ring)
    have h2 := (h1.cexp).const_mul ((-((p.re + p.im : ℝ) : ℂ)) ^ a * (-((p.re - p.im : ℝ) : ℂ)) ^ b)
    exact h2.congr_deriv (by rw [pow_succ]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds wM hδM)
    (Eventually.of_forall hmeas) hint (by unfold coneLCIntegrand; fun_prop)
    ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp w hw => by
      have hw_re : δM ≤ w.re := by
        have h1 : |w.re - wM.re| ≤ ‖w - wM‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - wM)
        have h2 : ‖w - wM‖ < δM := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        dsimp only [δM] at h2 ⊢; linarith [(abs_le.mp (h1.trans h2.le)).1]
      exact coneLCIntegrand_norm_le a (b + 1) hwP hδM le_rfl hw_re hp)
    (integrable_const B) (ae_of_all _ fun p w _ => hderiv_pt p w)).2

theorem dirHDConeFormDeriv_hasDerivAt_left (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    HasDerivAt (fun w => dirHDConeFormDeriv hm hlam a b u v w wM)
      (dirHDConeFormDeriv hm hlam (a + 1) b u v wP wM) wP := by
  unfold dirHDConeFormDeriv
  exact (((dirHDDiagDeriv_hasDerivAt_left hm hlam a b (u + v) hwP hwM).sub
    (dirHDDiagDeriv_hasDerivAt_left hm hlam a b (u - v) hwP hwM)).sub
    (((dirHDDiagDeriv_hasDerivAt_left hm hlam a b (u + I • v) hwP hwM).sub
      (dirHDDiagDeriv_hasDerivAt_left hm hlam a b (u - I • v) hwP hwM)).const_mul I)).const_mul _

theorem dirHDConeFormDeriv_hasDerivAt_right (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    HasDerivAt (fun w => dirHDConeFormDeriv hm hlam a b u v wP w)
      (dirHDConeFormDeriv hm hlam a (b + 1) u v wP wM) wM := by
  unfold dirHDConeFormDeriv
  exact (((dirHDDiagDeriv_hasDerivAt_right hm hlam a b (u + v) hwP hwM).sub
    (dirHDDiagDeriv_hasDerivAt_right hm hlam a b (u - v) hwP hwM)).sub
    (((dirHDDiagDeriv_hasDerivAt_right hm hlam a b (u + I • v) hwP hwM).sub
      (dirHDDiagDeriv_hasDerivAt_right hm hlam a b (u - I • v) hwP hwM)).const_mul I)).const_mul _

/-! ### 2. Two-Step 1D Cauchy Estimate -/

private lemma dirHDConeFormDeriv_eq_iteratedDeriv_left (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wM : ℂ} (hwM : 0 < wM.re) :
    ∀ {wP : ℂ}, 0 < wP.re →
      dirHDConeFormDeriv hm hlam a b u v wP wM =
        iteratedDeriv a (fun w => dirHDConeFormDeriv hm hlam 0 b u v w wM) wP := by
  induction a with
  | zero => intro wP _; simp
  | succ a ih =>
    intro wP hwP
    rw [iteratedDeriv_succ]
    have hev : (fun w => iteratedDeriv a (fun z => dirHDConeFormDeriv hm hlam 0 b u v z wM) w) =ᶠ[𝓝 wP]
        fun w => dirHDConeFormDeriv hm hlam a b u v w wM := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwP] with w hw
      exact (ih hw).symm
    rw [hev.deriv_eq]
    exact (dirHDConeFormDeriv_hasDerivAt_left hm hlam a b u v hwP hwM).deriv.symm

private lemma dirHDConeFormDeriv_eq_iteratedDeriv_right (b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP : ℂ} (hwP : 0 < wP.re) :
    ∀ {wM : ℂ}, 0 < wM.re →
      dirHDConeFormDeriv hm hlam 0 b u v wP wM =
        iteratedDeriv b (fun w => dirHDConeFormDeriv hm hlam 0 0 u v wP w) wM := by
  induction b with
  | zero => intro wM _; simp
  | succ b ih =>
    intro wM hwM
    rw [iteratedDeriv_succ]
    have hev : (fun w => iteratedDeriv b (fun z => dirHDConeFormDeriv hm hlam 0 0 u v wP z) w) =ᶠ[𝓝 wM]
        fun w => dirHDConeFormDeriv hm hlam 0 b u v wP w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hwM] with w hw
      exact (ih hw).symm
    rw [hev.deriv_eq]
    exact (dirHDConeFormDeriv_hasDerivAt_right hm hlam 0 b u v hwP hwM).deriv.symm

private lemma norm_iteratedDeriv_le_rightHalfPlane {f : ℂ → ℂ} {M : ℝ} (n : ℕ) {w₀ : ℂ} (hw₀ : 0 < w₀.re)
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re}) (hM : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f w₀‖ ≤ ((n.factorial : ℝ) / w₀.re ^ n) * M := by
  have hrad (r : ℝ) (hr0 : 0 < r) (hr : r < w₀.re) : ‖iteratedDeriv n f w₀‖ ≤ (n.factorial : ℝ) * M / r ^ n := by
    have hsub : Metric.closedBall w₀ r ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
      change 0 < z.re
      have h1 : |z.re - w₀.re| ≤ ‖z - w₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w₀)
      have h2 : ‖z - w₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith [(abs_le.mp (h1.trans h2)).1]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr0
      ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hsub),
        hdiff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
      (fun z hz => hM z (hsub (Metric.sphere_subset_closedBall hz)))
  have hlim : Tendsto (fun k : ℕ => (n.factorial : ℝ) * M / (w₀.re * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ n)
      atTop (𝓝 (((n.factorial : ℝ) / w₀.re ^ n) * M)) := by
    have hrat : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          fun k : ℕ => (1 : ℝ) - 1 / ((↑(k + 1) : ℝ) + 1) := funext fun k => by
        push_cast; have hne : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hrad_lim : Tendsto (fun k : ℕ => w₀.re * ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 w₀.re) := by
      simpa [mul_div_assoc] using hrat.const_mul w₀.re
    have hdiv : Tendsto (fun k : ℕ => (n.factorial : ℝ) * M / (w₀.re * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ n)
        atTop (𝓝 ((n.factorial : ℝ) * M / w₀.re ^ n)) :=
      (tendsto_const_nhds (x := (n.factorial : ℝ) * M)).div (hrad_lim.pow n) (pow_pos hw₀ n).ne'
    simpa [div_mul_eq_mul_div] using hdiv
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => hrad _ (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- **Two-Step 1D Cauchy Estimate on `{Re w_+ > 0} × {Re w_- > 0}`:**
`‖dirHDConeFormDeriv a b u v w_+ w_-‖ ≤ (a! / (Re w_+)^a) * (b! / (Re w_-)^b) * (‖u‖ * ‖v‖)`. -/
theorem dirHDConeFormDeriv_norm_le (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {wP wM : ℂ} (hwP : 0 < wP.re) (hwM : 0 < wM.re) :
    ‖dirHDConeFormDeriv hm hlam a b u v wP wM‖ ≤
      ((a.factorial : ℝ) / wP.re ^ a) * ((b.factorial : ℝ) / wM.re ^ b) * (‖u‖ * ‖v‖) := by
  have hstep1 (w : ℂ) (hw : 0 < w.re) :
      ‖dirHDConeFormDeriv hm hlam 0 b u v w wM‖ ≤ ((b.factorial : ℝ) / wM.re ^ b) * (‖u‖ * ‖v‖) := by
    rw [dirHDConeFormDeriv_eq_iteratedDeriv_right hm hlam b u v hw hwM]
    exact norm_iteratedDeriv_le_rightHalfPlane b hwM
      (fun z hz => (dirHDConeFormDeriv_hasDerivAt_right hm hlam 0 0 u v hw hz).differentiableAt.differentiableWithinAt)
      (fun z hz => dirHDConeFormDeriv_zero_norm_le hm hlam u v hw hz)
  rw [dirHDConeFormDeriv_eq_iteratedDeriv_left hm hlam a b u v hwM hwP]
  refine (norm_iteratedDeriv_le_rightHalfPlane a hwP
    (fun z hz => (dirHDConeFormDeriv_hasDerivAt_left hm hlam 0 b u v hz hwM).differentiableAt.differentiableWithinAt)
    hstep1).trans_eq (by ring)

/-! ### 3. Algebraic-to-Holomorphic Bridge and Single-Cut Cauchy Theorem -/

private lemma dirHDConeFormDeriv_hasDerivAt_tau (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => dirHDConeFormDeriv hm hlam a b u v
        (((t : ℂ) - I * (y : ℂ)) / 2) (((t : ℂ) + I * (y : ℂ)) / 2))
      ((2 : ℂ)⁻¹ * (dirHDConeFormDeriv hm hlam (a + 1) b u v (((τ : ℂ) - I * (y : ℂ)) / 2) (((τ : ℂ) + I * (y : ℂ)) / 2) +
        dirHDConeFormDeriv hm hlam a (b + 1) u v (((τ : ℂ) - I * (y : ℂ)) / 2) (((τ : ℂ) + I * (y : ℂ)) / 2))) τ := by
  let wP : ℝ → ℂ := fun t => ((t : ℂ) - I * (y : ℂ)) / 2
  let wM : ℝ → ℂ := fun t => ((t : ℂ) + I * (y : ℂ)) / 2
  have hwP_re : 0 < (wP τ).re := by simp [wP]; linarith
  have hwM_re : 0 < (wM τ).re := by simp [wM]; linarith
  have hdP : HasDerivAt wP (2 : ℂ)⁻¹ τ := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := τ)).sub_const (I * (y : ℂ))).div_const (2 : ℂ)
    simpa [wP] using h1
  have hdM : HasDerivAt wM (2 : ℂ)⁻¹ τ := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := τ)).add_const (I * (y : ℂ))).div_const (2 : ℂ)
    simpa [wM] using h1
  -- Differentiate the 2-variable function `(zP, zM) ↦ dirHDConeFormDeriv a b u v zP zM` via `dirHDDiagDeriv`
  have hdiag (x : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
      HasDerivAt (fun t : ℝ => dirHDDiagDeriv hm hlam a b x (wP t) (wM t))
        ((2 : ℂ)⁻¹ * (dirHDDiagDeriv hm hlam (a + 1) b x (wP τ) (wM τ) +
          dirHDDiagDeriv hm hlam a (b + 1) x (wP τ) (wM τ))) τ := by
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
    let δ : ℝ := τ / 4
    have hδ : 0 < δ := by positivity
    let B : ℝ := (((a + 1).factorial : ℝ) / δ ^ (a + 1)) * ((b.factorial : ℝ) / δ ^ b) +
      ((a.factorial : ℝ) / δ ^ a) * (((b + 1).factorial : ℝ) / δ ^ (b + 1))
    have hpt (p : ℂ) (t : ℝ) :
        HasDerivAt (fun s : ℝ => coneLCIntegrand a b (wP s) (wM s) p)
          ((2 : ℂ)⁻¹ * (coneLCIntegrand (a + 1) b (wP t) (wM t) p + coneLCIntegrand a (b + 1) (wP t) (wM t) p)) t := by
      unfold coneLCIntegrand
      have he : HasDerivAt (fun s : ℝ => -wP s * ((p.re + p.im : ℝ) : ℂ) - wM s * ((p.re - p.im : ℝ) : ℂ))
          (-(p.re : ℂ)) t := by
        have h1 : (fun s : ℝ => -wP s * ((p.re + p.im : ℝ) : ℂ) - wM s * ((p.re - p.im : ℝ) : ℂ)) =
            fun s : ℝ => -(s : ℂ) * (p.re : ℂ) + I * (y : ℂ) * (p.im : ℂ) := funext fun s => by
          dsimp [wP, wM]; push_cast; ring
        rw [h1]
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const (p.re : ℂ)).add_const (I * (y : ℂ) * (p.im : ℂ)))
      exact (he.cexp.const_mul _).congr_deriv (by
        rw [pow_succ, pow_succ]; push_cast; ring)
    have hint1 : Integrable (fun p => coneLCIntegrand (a + 1) b (wP τ) (wM τ) p) (dirHDDiagMeasure hMB x) :=
      (integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le (a + 1) b hwP_re hwM_re le_rfl le_rfl hp)
    have hint2 : Integrable (fun p => coneLCIntegrand a (b + 1) (wP τ) (wM τ) p) (dirHDDiagMeasure hMB x) :=
      (integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le a (b + 1) hwP_re hwM_re le_rfl le_rfl hp)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ (half_pos hτ))
      (Eventually.of_forall fun s => by unfold coneLCIntegrand; fun_prop)
      ((integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le a b hwP_re hwM_re le_rfl le_rfl hp))
      (by unfold coneLCIntegrand; fun_prop)
      ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp t ht => by
        have ht_re : δ ≤ (wP t).re ∧ δ ≤ (wM t).re := by
          have h1 : |t - τ| < τ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          constructor <;> simp only [wP, wM, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re,
            Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_zero, sub_self, add_zero, δ] <;> linarith [(abs_lt.mp h1).1]
        have hbd1 := coneLCIntegrand_norm_le (a + 1) b hδ hδ ht_re.1 ht_re.2 hp
        have hbd2 := coneLCIntegrand_norm_le a (b + 1) hδ hδ ht_re.1 ht_re.2 hp
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
        calc (2 : ℝ)⁻¹ * ‖coneLCIntegrand (a + 1) b (wP t) (wM t) p + coneLCIntegrand a (b + 1) (wP t) (wM t) p‖
            ≤ 1 * (‖coneLCIntegrand (a + 1) b (wP t) (wM t) p‖ + ‖coneLCIntegrand a (b + 1) (wP t) (wM t) p‖) :=
              mul_le_mul (by norm_num) (norm_add_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ B := by dsimp only [B]; linarith)
      (integrable_const B) (ae_of_all _ fun p t _ => hpt p t)).2
    refine hd.congr_deriv ?_
    unfold dirHDDiagDeriv
    rw [integral_const_mul, integral_add hint1 hint2]
  unfold dirHDConeFormDeriv
  have hc := (((hdiag (u + v)).sub (hdiag (u - v))).sub (((hdiag (u + I • v)).sub (hdiag (u - I • v))).const_mul I)).const_mul (4 : ℂ)⁻¹
  exact hc.congr_deriv (by ring)

private lemma dirHDConeFormDeriv_hasDerivAt_y (a b : ℕ)
    (u v : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun s : ℝ => dirHDConeFormDeriv hm hlam a b u v
        (((τ : ℂ) - I * (s : ℂ)) / 2) (((τ : ℂ) + I * (s : ℂ)) / 2))
      ((-I / 2) * (dirHDConeFormDeriv hm hlam (a + 1) b u v (((τ : ℂ) - I * (y : ℂ)) / 2) (((τ : ℂ) + I * (y : ℂ)) / 2) -
        dirHDConeFormDeriv hm hlam a (b + 1) u v (((τ : ℂ) - I * (y : ℂ)) / 2) (((τ : ℂ) + I * (y : ℂ)) / 2))) y := by
  let wP : ℝ → ℂ := fun s => ((τ : ℂ) - I * (s : ℂ)) / 2
  let wM : ℝ → ℂ := fun s => ((τ : ℂ) + I * (s : ℂ)) / 2
  have hwP_re (s : ℝ) : (wP s).re = τ / 2 := by simp [wP]
  have hwM_re (s : ℝ) : (wM s).re = τ / 2 := by simp [wM]
  have hτ2 : 0 < τ / 2 := half_pos hτ
  have hdiag (x : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
      HasDerivAt (fun s : ℝ => dirHDDiagDeriv hm hlam a b x (wP s) (wM s))
        ((-I / 2) * (dirHDDiagDeriv hm hlam (a + 1) b x (wP y) (wM y) -
          dirHDDiagDeriv hm hlam a (b + 1) x (wP y) (wM y))) y := by
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    have : IsFiniteMeasure (dirHDDiagMeasure hMB x) := inferInstance
    let B : ℝ := (((a + 1).factorial : ℝ) / (τ / 2) ^ (a + 1)) * ((b.factorial : ℝ) / (τ / 2) ^ b) +
      ((a.factorial : ℝ) / (τ / 2) ^ a) * (((b + 1).factorial : ℝ) / (τ / 2) ^ (b + 1))
    have hpt (p : ℂ) (s : ℝ) :
        HasDerivAt (fun r : ℝ => coneLCIntegrand a b (wP r) (wM r) p)
          ((-I / 2) * (coneLCIntegrand (a + 1) b (wP s) (wM s) p - coneLCIntegrand a (b + 1) (wP s) (wM s) p)) s := by
      unfold coneLCIntegrand
      have he : HasDerivAt (fun r : ℝ => -wP r * ((p.re + p.im : ℝ) : ℂ) - wM r * ((p.re - p.im : ℝ) : ℂ))
          (I * (p.im : ℂ)) s := by
        have h1 : (fun r : ℝ => -wP r * ((p.re + p.im : ℝ) : ℂ) - wM r * ((p.re - p.im : ℝ) : ℂ)) =
            fun r : ℝ => -(τ : ℂ) * (p.re : ℂ) + I * (r : ℂ) * (p.im : ℂ) := funext fun r => by
          dsimp [wP, wM]; push_cast; ring
        rw [h1]
        have hadd := (hasDerivAt_const s (-(τ : ℂ) * (p.re : ℂ))).add
          (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul I).mul_const (p.im : ℂ))
        exact hadd.congr_deriv (by simp)
      exact (he.cexp.const_mul _).congr_deriv (by
        rw [pow_succ, pow_succ]; push_cast; ring)
    have hint1 : Integrable (fun p => coneLCIntegrand (a + 1) b (wP y) (wM y) p) (dirHDDiagMeasure hMB x) :=
      (integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le (a + 1) b hτ2 hτ2 (hwP_re y).ge (hwM_re y).ge hp)
    have hint2 : Integrable (fun p => coneLCIntegrand a (b + 1) (wP y) (wM y) p) (dirHDDiagMeasure hMB x) :=
      (integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le a (b + 1) hτ2 hτ2 (hwP_re y).ge (hwM_re y).ge hp)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y zero_lt_one)
      (Eventually.of_forall fun r => by unfold coneLCIntegrand; fun_prop)
      ((integrable_const _).mono' (by unfold coneLCIntegrand; fun_prop)
        ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp =>
          coneLCIntegrand_norm_le a b hτ2 hτ2 (hwP_re y).ge (hwM_re y).ge hp))
      (by unfold coneLCIntegrand; fun_prop)
      ((dirHDSpectralMeasure_ae_forward_cone hMB x).mono fun p hp r _ => by
        have hbd1 := coneLCIntegrand_norm_le (a + 1) b hτ2 hτ2 (hwP_re r).ge (hwM_re r).ge hp
        have hbd2 := coneLCIntegrand_norm_le a (b + 1) hτ2 hτ2 (hwP_re r).ge (hwM_re r).ge hp
        rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
        calc (1 / 2 : ℝ) * ‖coneLCIntegrand (a + 1) b (wP r) (wM r) p - coneLCIntegrand a (b + 1) (wP r) (wM r) p‖
            ≤ 1 * (‖coneLCIntegrand (a + 1) b (wP r) (wM r) p‖ + ‖coneLCIntegrand a (b + 1) (wP r) (wM r) p‖) :=
              mul_le_mul (by norm_num) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ B := by dsimp only [B]; linarith)
      (integrable_const B) (ae_of_all _ fun p r _ => hpt p r)).2
    refine hd.congr_deriv ?_
    unfold dirHDDiagDeriv
    rw [integral_const_mul, integral_sub hint1 hint2]
  unfold dirHDConeFormDeriv
  have hc := (((hdiag (u + v)).sub (hdiag (u - v))).sub (((hdiag (u + I • v)).sub (hdiag (u - I • v))).const_mul I)).const_mul (4 : ℂ)⁻¹
  exact hc.congr_deriv (by ring)

/-- **Exact Algebraic-to-Holomorphic Lightcone Derivative Bridge:**
for every `a b : ℕ`, `u : DirHDOSHilbertC`, `P : CPosPolyR2`, `τ > 0`, `y ∈ ℝ`,
`⟪u, mkCLin ((P.derivLCIter a b).shift τ y)⟫_ℂ = dirHDConeFormDeriv a b u (mkCLin P) ((τ - i y)/2) ((τ + i y)/2)`. -/
theorem dirHDOSMkCLin_inner_derivLCIter_shift (a b : ℕ)
    (u : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    (P : CPosPolyR2) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift τ hτ.le (CPosPolyR2.spaceShift y (CPosPolyR2.derivLCIter a b P)))⟫_ℂ =
      dirHDConeFormDeriv hm hlam a b u (dirHDOSMkCLin hm hlam P)
        (((τ : ℂ) - I * (y : ℂ)) / 2) (((τ : ℂ) + I * (y : ℂ)) / 2) := by
  have hstep (a' b' : ℕ) (Q : CPosPolyR2)
      (hQ : ∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
        ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s Q))⟫_ℂ =
          dirHDConeFormDeriv hm hlam a' b' u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)) :
      (∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
        ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s (CPosPolyR2.derivLC false Q)))⟫_ℂ =
          dirHDConeFormDeriv hm hlam (a' + 1) b' u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)) ∧
      (∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
        ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s (CPosPolyR2.derivLC true Q)))⟫_ℂ =
          dirHDConeFormDeriv hm hlam a' (b' + 1) u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)) := by
    have hdt (t : ℝ) (ht : 0 < t) (s : ℝ) :
        -⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s (CPosPolyR2.deriv1 Q)))⟫_ℂ =
          (2 : ℂ)⁻¹ * (dirHDConeFormDeriv hm hlam (a' + 1) b' u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2) +
          dirHDConeFormDeriv hm hlam a' (b' + 1) u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)) := by
      have hL := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (dirHDOSMkCLin_hasDerivAt_timeShift hm hlam (CPosPolyR2.spaceShift s Q) ht)
      have hev : (fun r : ℝ => ((innerSL ℂ u).restrictScalars ℝ) (if h : 0 ≤ r then
          dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift r h (CPosPolyR2.spaceShift s Q)) else 0)) =ᶠ[𝓝 t]
          fun r : ℝ => dirHDConeFormDeriv hm hlam a' b' u (dirHDOSMkCLin hm hlam P)
            (((r : ℂ) - I * (s : ℂ)) / 2) (((r : ℂ) + I * (s : ℂ)) / 2) := by
        filter_upwards [Ioi_mem_nhds ht] with r hr
        rw [dif_pos hr.le]; exact hQ hr s
      have hR := dirHDConeFormDeriv_hasDerivAt_tau hm hlam a' b' u (dirHDOSMkCLin hm hlam P) ht s
      have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
      change ⟪u, -(dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.deriv1 (CPosPolyR2.spaceShift s Q))))⟫_ℂ = _ at heq
      rw [inner_neg_right, CPosPolyR2.deriv1_spaceShift] at heq
      exact heq
    have hds (t : ℝ) (ht : 0 < t) (s : ℝ) :
        -⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s (CPosPolyR2.deriv2 Q)))⟫_ℂ =
          (-I / 2) * (dirHDConeFormDeriv hm hlam (a' + 1) b' u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2) -
          dirHDConeFormDeriv hm hlam a' (b' + 1) u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)) := by
      have hcomm (Q' : CPosPolyR2) (r : ℝ) : CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift r Q') =
          CPosPolyR2.spaceShift r (CPosPolyR2.timeShift t ht.le Q') := by
        refine Finsupp.induction_linear Q' (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
        simp only [CPosPolyR2.timeShift, CPosPolyR2.spaceShift, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, List.map_map]
        congr 1; exact List.map_congr_left fun f _ => PosTestFnR2.translateTime_translateSpace r ht.le f
      have hL := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (dirHDOSMkCLin_hasDerivAt_spaceShift hm hlam (CPosPolyR2.timeShift t ht.le Q) s)
      have hev : (fun r : ℝ => dirHDConeFormDeriv hm hlam a' b' u (dirHDOSMkCLin hm hlam P)
            (((t : ℂ) - I * (r : ℂ)) / 2) (((t : ℂ) + I * (r : ℂ)) / 2)) =ᶠ[𝓝 s]
          (((innerSL ℂ u).restrictScalars ℝ) ∘ fun r : ℝ =>
            dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift r (CPosPolyR2.timeShift t ht.le Q))) :=
        Eventually.of_forall fun r => by
          dsimp only [Function.comp_def]
          change _ = ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift r (CPosPolyR2.timeShift t ht.le Q))⟫_ℂ
          rw [← hcomm Q r, hQ ht r]
      have hR := dirHDConeFormDeriv_hasDerivAt_y hm hlam a' b' u (dirHDOSMkCLin hm hlam P) ht s
      have heq := (hL.congr_of_eventuallyEq hev).unique hR
      change ⟪u, -(dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift s (CPosPolyR2.deriv2 (CPosPolyR2.timeShift t ht.le Q))))⟫_ℂ = _ at heq
      rw [inner_neg_right, CPosPolyR2.deriv2_timeShift, ← hcomm (CPosPolyR2.deriv2 Q) s] at heq
      exact heq
    constructor
    · intro t ht s
      simp only [CPosPolyR2.derivLC, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, map_sub, map_neg, map_smul, inner_sub_right,
        inner_neg_right, inner_smul_right]
      have h1 := hdt t ht s; have h2 := hds t ht s
      set A := dirHDConeFormDeriv hm hlam (a' + 1) b' u (dirHDOSMkCLin hm hlam P)
        (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)
      set B := dirHDConeFormDeriv hm hlam a' (b' + 1) u (dirHDOSMkCLin hm hlam P)
        (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)
      have hcalc : (2 : ℂ)⁻¹ * (A + B) + I * ((-I / 2) * (A - B)) = A := by
        ring_nf; rw [Complex.I_sq]; ring
      linear_combination h1 + I * h2 + hcalc
    · intro t ht s
      simp only [CPosPolyR2.derivLC, ↓reduceIte, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, map_add, map_neg, map_smul, inner_add_right, inner_neg_right,
        inner_smul_right]
      have h1 := hdt t ht s; have h2 := hds t ht s
      set A := dirHDConeFormDeriv hm hlam (a' + 1) b' u (dirHDOSMkCLin hm hlam P)
        (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)
      set B := dirHDConeFormDeriv hm hlam a' (b' + 1) u (dirHDOSMkCLin hm hlam P)
        (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2)
      have hcalc : (2 : ℂ)⁻¹ * (A + B) - I * ((-I / 2) * (A - B)) = B := by
        ring_nf; rw [Complex.I_sq]; ring
      linear_combination h1 - I * h2 + hcalc
  have hbase : ∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
      ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s P))⟫_ℂ =
        dirHDConeFormDeriv hm hlam 0 0 u (dirHDOSMkCLin hm hlam P)
          (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2) := fun {t} ht s => by
    rw [← dirHDOSMkCLin_coneClosedC_real hm hlam P ht.le s,
      dirHDConeClosedC_inner, dirHDConeFormDeriv_zero]
    congr 1; ext <;> (ring_nf; try simp [Complex.I_sq])
  have hb_step : ∀ k : ℕ, ∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
      ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s ((CPosPolyR2.derivLC true)^[k] P)))⟫_ℂ =
        dirHDConeFormDeriv hm hlam 0 k u (dirHDOSMkCLin hm hlam P)
          (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2) := by
    intro k; induction k with
    | zero => exact hbase
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep 0 k _ ih).2
  have ha_step : ∀ j : ℕ, ∀ {t : ℝ} (ht : 0 < t) (s : ℝ),
      ⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t ht.le (CPosPolyR2.spaceShift s (CPosPolyR2.derivLCIter j b P)))⟫_ℂ =
        dirHDConeFormDeriv hm hlam j b u (dirHDOSMkCLin hm hlam P)
          (((t : ℂ) - I * (s : ℂ)) / 2) (((t : ℂ) + I * (s : ℂ)) / 2) := by
    intro j; induction j with
    | zero => exact hb_step b
    | succ j ih =>
      unfold CPosPolyR2.derivLCIter at ih ⊢
      rw [Function.iterate_succ_apply']
      exact (hstep j b _ ih).1
  exact ha_step a hτ y

/-- **Headline Sharp Single-Cut Cauchy Estimate:**
for all `a b : ℕ`, `u : DirHDOSHilbertC`, `P : CPosPolyR2`, `τ > 0`, `y ∈ ℝ`,
`‖⟪u, mkCLin ((P.derivLCIter a b).shift τ y)⟫_ℂ‖ ≤ (2^{a+b} a! b! / τ^{a+b}) ‖u‖ ‖mkCLin P‖`. -/
theorem dirHDOSMkCLin_inner_derivLCIter_shift_norm_le (a b : ℕ)
    (u : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
    (P : CPosPolyR2) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ‖⟪u, dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift τ hτ.le (CPosPolyR2.spaceShift y (CPosPolyR2.derivLCIter a b P)))⟫_ℂ‖ ≤
      ((2 : ℝ) ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) / τ ^ (a + b)) *
        ‖u‖ * ‖dirHDOSMkCLin hm hlam P‖ := by
  rw [dirHDOSMkCLin_inner_derivLCIter_shift hm hlam a b u P hτ y]
  have h1 : (((τ : ℂ) - I * (y : ℂ)) / 2).re = τ / 2 := by simp
  have h2 : (((τ : ℂ) + I * (y : ℂ)) / 2).re = τ / 2 := by simp
  have hbd := dirHDConeFormDeriv_norm_le hm hlam a b u (dirHDOSMkCLin hm hlam P)
    (by rw [h1]; exact half_pos hτ) (by rw [h2]; exact half_pos hτ)
  rw [h1, h2] at hbd
  refine hbd.trans_eq ?_
  rw [div_pow, div_pow, pow_add (2 : ℝ), pow_add τ]
  field_simp [hτ.ne']

end

end SymmetryPhysics.QFT2D.Phi42D
