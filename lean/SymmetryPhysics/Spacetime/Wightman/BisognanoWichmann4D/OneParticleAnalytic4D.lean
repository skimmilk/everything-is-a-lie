/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.RapiditySpectral4D
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analytic Continuation in Complex Rapidity & 1-Particle Wedge Inclusion `K(W_R) ⊆ H_BW`

Proves the analytic core of the 1-particle 4D Bisognano–Wichmann theorem for every real-valued
Schwartz test function `f : TestFn4D` supported in `rightWedge`:

1. **Rapidity `L¹` Integrability (`integrable_fourierOnShell_rapidity`):** Using Schwartz decay
   in `(p₀, p₂, p₃)`, proves that `v ↦ fourierOnShell hm f (rapidityToMom m v)` lies in
   `L¹(EuclideanSpace ℝ (Fin 3))` (and every `η`-slice lies in `L¹(ℝ)`).
2. **Complex Rapidity Strip Analyticity (`complexRapidityFourier`):** Extends the on-shell
   Fourier transform `η ↦ fourierOnShell hm f (rapidityToMom m ![η, q₁, q₂])` to a bounded
   continuous function on the closed strip `-π ≤ Im w ≤ 0`, holomorphic on `-π < Im w < 0`,
   with lower boundary value at `w = η - iπ` equal to `star (fourierOnShell hm f (rapidityToMom m ![η, -q₁, -q₂]))`.
3. **Cauchy Rectangle Shift & 1-Particle Wedge Inclusion
   (`posShellLp_mem_deltaOneHalfDomain_of_rightWedge`):** Applies Cauchy's rectangle theorem on
   `[-R, R] × [-π, 0]` and sends `R → ∞` via dominated convergence to conclude that
   `posShellLp hm f ∈ deltaOneHalfDomain hm` and `δ^{1/2} (posShellLp hm f) = j₁ (posShellLp hm f)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology FourierTransform RealInnerProductSpace Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Interval

noncomputable section

/-! ### Section 1: `L¹` Integrability of `fourierOnShell hm f` in Rapidity Coordinates -/

private lemma fourier4D_one_sub_sq_deriv_local (μ : Fin 4) (f : TestFn4D) (p : Momentum) :
    fourier4D (⇑(f - schwartzCoordDeriv μ (schwartzCoordDeriv μ f))) p =
      ((1 + p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := by
  have hdiff (h : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => h (Function.update x μ t)) := fun t => by
    have hu : HasDerivAt (fun s : ℝ => Function.update x μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
      hasDerivAt_pi.mpr fun ν => by
        by_cases hν : ν = μ
        · subst hν; simpa [Function.update] using hasDerivAt_id' t
        · simpa [Function.update, hν] using hasDerivAt_const t (x ν)
    exact ((h.hasFDerivAt _).comp_hasDerivAt t hu).differentiableAt
  have h2 : fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ f)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := by
    rw [← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
      fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _)
        (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ f).integrable)
        (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
      fourier4D_coordDeriv μ f p (hdiff f) f.integrable (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ f).integrable)]
    have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
    rw [← mul_assoc]; congr 1; push_cast
    linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
      (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
  have hint_ph (h : TestFn4D) : Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * h x) volume :=
    h.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsub : fourier4D (⇑(f - schwartzCoordDeriv μ (schwartzCoordDeriv μ f))) p =
      fourier4D f p - fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ f)) p := by
    unfold fourier4D; rw [← integral_sub (hint_ph f) (hint_ph _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_sub])
  rw [hsub, h2]; push_cast; ring

/-- Explicit decay bound `‖fourierOnShell hm f (rapidityToMom m v)‖ ≤ C * exp(-|v 0|) * (1 + v 1²)⁻¹ * (1 + v 2²)⁻¹`. -/
lemma norm_fourierOnShell_rapidity_le {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖fourierOnShell hm f (rapidityToMom m v)‖ ≤
        C * Real.exp (-|v 0|) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := by
  let L (μ : Fin 4) (h : TestFn4D) : TestFn4D := h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h)
  let g : TestFn4D := L 0 (L 2 (L 3 f)); set C₀ : ℝ := ∫ x : Momentum, ‖g x‖
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C₀ * (4 / m ^ 2), by positivity, fun v => ?_⟩
  have hfg : ((1 + onShellFourMom hm (rapidityToMom m v) 0 ^ 2 : ℝ) : ℂ) *
      ((1 + onShellFourMom hm (rapidityToMom m v) 2 ^ 2 : ℝ) : ℂ) *
      ((1 + onShellFourMom hm (rapidityToMom m v) 3 ^ 2 : ℝ) : ℂ) *
      fourierOnShell hm f (rapidityToMom m v) = fourier4D g (onShellFourMom hm (rapidityToMom m v)) := by
    dsimp only [g, L, fourierOnShell]
    rw [fourier4D_one_sub_sq_deriv_local, fourier4D_one_sub_sq_deriv_local, fourier4D_one_sub_sq_deriv_local]; ring
  have hnorm_g : ‖fourier4D g (onShellFourMom hm (rapidityToMom m v))‖ ≤ C₀ := by
    have hbd (x : Momentum) : ‖Complex.exp (I * (minkDot (onShellFourMom hm (rapidityToMom m v)) x : ℂ)) * g x‖ ≤ ‖g x‖ := by
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((g.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable) (ae_of_all _ hbd)).norm)
      g.integrable.norm hbd)
  have hmul : (1 + omegaMass m (rapidityToMom m v) ^ 2) * (1 + v 1 ^ 2) * (1 + v 2 ^ 2) *
      ‖fourierOnShell hm f (rapidityToMom m v)‖ ≤ C₀ := by
    have h1 := congr_arg norm hfg
    simp only [norm_mul, Complex.norm_real, onShellFourMom_zero, onShellFourMom_two, onShellFourMom_three,
      rapidityToMom, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
    exact h1.le.trans hnorm_g
  have hω_ge : m * (Real.exp |v 0| / 2) ≤ omegaMass m (rapidityToMom m v) := by
    rw [omegaMass_rapidityToMom hm v]
    have hm_le : m ≤ transMass m (v 1) (v 2) :=
      calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
        _ ≤ transMass m (v 1) (v 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 1), sq_nonneg (v 2)])
    have hch_ge : Real.exp |v 0| / 2 ≤ Real.cosh (v 0) := by
      rw [Real.cosh_eq]; rcases le_total 0 (v 0) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(v 0))]
      · rw [abs_of_nonpos h0]; linarith [Real.exp_pos (v 0)]
    exact mul_le_mul hm_le hch_ge (by positivity) (transMass_pos hm _ _).le
  have hexp_le : (m ^ 2 / 4) * Real.exp |v 0| ≤ 1 + omegaMass m (rapidityToMom m v) ^ 2 := by
    have h1 : (m * (Real.exp |v 0| / 2)) ^ 2 ≤ omegaMass m (rapidityToMom m v) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hω_ge 2
    have h2 : Real.exp |v 0| ≤ Real.exp |v 0| ^ 2 := by nlinarith [Real.one_le_exp (abs_nonneg (v 0))]
    nlinarith [sq_nonneg m]
  have hpos1 : 0 < 1 + omegaMass m (rapidityToMom m v) ^ 2 := by positivity
  have hinv_le : (1 + omegaMass m (rapidityToMom m v) ^ 2)⁻¹ ≤ (4 / m ^ 2) * Real.exp (-|v 0|) := by
    rw [Real.exp_neg, inv_le_comm₀ hpos1 (by positivity)]
    have : ((4 / m ^ 2) * (Real.exp |v 0|)⁻¹)⁻¹ = (m ^ 2 / 4) * Real.exp |v 0| := by field_simp [hm.ne']
    rw [this]; exact hexp_le
  have hdiv : ‖fourierOnShell hm f (rapidityToMom m v)‖ ≤
      C₀ * (1 + omegaMass m (rapidityToMom m v) ^ 2)⁻¹ * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ :=
    ((le_div_iff₀' (by positivity : 0 < (1 + omegaMass m (rapidityToMom m v) ^ 2) * (1 + v 1 ^ 2) * (1 + v 2 ^ 2))).mpr hmul).trans_eq
      (by field_simp [hpos1.ne', (by positivity : (0 : ℝ) < 1 + v 1 ^ 2).ne', (by positivity : (0 : ℝ) < 1 + v 2 ^ 2).ne'])
  calc ‖fourierOnShell hm f (rapidityToMom m v)‖
      ≤ C₀ * (1 + omegaMass m (rapidityToMom m v) ^ 2)⁻¹ * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := hdiv
    _ ≤ C₀ * ((4 / m ^ 2) * Real.exp (-|v 0|)) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := by gcongr
    _ = C₀ * (4 / m ^ 2) * Real.exp (-|v 0|) * (1 + v 1 ^ 2)⁻¹ * (1 + v 2 ^ 2)⁻¹ := by ring

theorem integrable_fourierOnShell_rapidity {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) => fourierOnShell hm f (rapidityToMom m v)) volume := by
  obtain ⟨C, _, hbd⟩ := norm_fourierOnShell_rapidity_le hm f
  have hdom_pi : Integrable (fun u : Fin 3 → ℝ => C * Real.exp (-|u 0|) * (1 + u 1 ^ 2)⁻¹ * (1 + u 2 ^ 2)⁻¹) volume := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-|t|)) volume := by simpa using integrable_exp_neg_mul_abs (α := 1) one_pos
    have hprod : Integrable (fun u : Fin 3 → ℝ =>
        ∏ i : Fin 3, (match i with | 0 => Real.exp (-|u 0|) | 1 => (1 + u 1 ^ 2)⁻¹ | 2 => (1 + u 2 ^ 2)⁻¹)) volume := by
      rw [volume_pi]; refine Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun i t => match i with | 0 => Real.exp (-|t|) | 1 => (1 + t ^ 2)⁻¹ | 2 => (1 + t ^ 2)⁻¹)
        (fun i => by fin_cases i; exact h0; exact integrable_inv_one_add_sq; exact integrable_inv_one_add_sq)
    exact (hprod.const_mul C).congr (ae_of_all _ fun u => by simp [Fin.prod_univ_three]; ring)
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv.measurableEmbedding |>.mpr hdom_pi).mono'
    ((continuous_fourierOnShell hm f).comp (continuous_rapidityToMom m)).aestronglyMeasurable (ae_of_all _ hbd)

lemma integrable_fourierOnShell_rapidity_slice {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q₁ q₂ : ℝ) :
    Integrable (fun η : ℝ => fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) volume := by
  obtain ⟨C, _, hbd⟩ := norm_fourierOnShell_rapidity_le hm f
  have hdom : Integrable (fun η : ℝ => (C * (1 + q₁ ^ 2)⁻¹ * (1 + q₂ ^ 2)⁻¹) * Real.exp (-|η|)) volume :=
    (by simpa using integrable_exp_neg_mul_abs (α := 1) one_pos : Integrable (fun t : ℝ => Real.exp (-|t|)) volume).const_mul _
  refine hdom.mono' ((continuous_fourierOnShell hm f).comp ((continuous_rapidityToMom m).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const)))).aestronglyMeasurable
    (ae_of_all _ fun η => ?_)
  have h := hbd (WithLp.toLp 2 ![η, q₁, q₂])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact h.trans_eq (by ring)

/-! ### Section 2: Complex Rapidity Strip Analyticity & Cauchy Rectangle Theorem -/

/-- Complexified on-shell 4-momentum `(m_⊥ cosh w, m_⊥ sinh w, q₁, q₂)` and its Fourier integral. -/
def complexRapidityFourMom (m q₁ q₂ : ℝ) (w : ℂ) : Fin 4 → ℂ :=
  ![(transMass m q₁ q₂ : ℂ) * Complex.cosh w, (transMass m q₁ q₂ : ℂ) * Complex.sinh w, (q₁ : ℂ), (q₂ : ℂ)]

def complexRapidityFourier (m : ℝ) (f : TestFn4D) (q₁ q₂ : ℝ) (w : ℂ) : ℂ :=
  ∫ x : Momentum, Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * f x

private lemma minkowskiPairRC_complexRapidity_eq (m q₁ q₂ : ℝ) (x : Momentum) (w : ℂ) :
    minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w) =
      (x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w) -
        (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
        (x 2 : ℂ) * (q₁ : ℂ) - (x 3 : ℂ) * (q₂ : ℂ) := rfl

private lemma aesm_complexRapidity_integrand (m : ℝ) (f : TestFn4D) (q₁ q₂ : ℝ) (w : ℂ) :
    AEStronglyMeasurable (fun x : Momentum =>
      Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * f x) volume := by
  simp_rw [minkowskiPairRC_complexRapidity_eq]
  exact ((Complex.continuous_exp.comp (by fun_prop)).mul f.continuous).aestronglyMeasurable

private lemma complex_cosh_im (w : ℂ) : (Complex.cosh w).im = Real.sinh w.re * Real.sin w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma complex_sinh_im (w : ℂ) : (Complex.sinh w).im = Real.cosh w.re * Real.sin w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma re_complexRapidity_exponent (m q₁ q₂ : ℝ) (x : Momentum) (w : ℂ) :
    (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)).re =
      transMass m q₁ q₂ * (x 1 * Real.cosh w.re - x 0 * Real.sinh w.re) * Real.sin w.im := by
  rw [minkowskiPairRC_complexRapidity_eq]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, complex_cosh_im, complex_sinh_im]
  ring

private lemma sin_nonpos_of_mem_Icc_neg_pi_zero {y : ℝ} (hy : y ∈ Set.Icc (-Real.pi) 0) : Real.sin y ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hy.2) (by linarith [hy.1])
  rw [Real.sin_neg] at this; linarith

private lemma norm_complexRapidity_exp_le {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) (x : Momentum)
    {w : ℂ} (hw : w.im ∈ Set.Icc (-Real.pi) 0) :
    ‖Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w))‖ ≤
      Real.exp (transMass m q₁ q₂ * (x 1 - |x 0|) * Real.cosh w.re * Real.sin w.im) := by
  rw [Complex.norm_exp, re_complexRapidity_exponent]; refine Real.exp_le_exp.mpr ?_
  have hsh : |Real.sinh w.re| ≤ Real.cosh w.re := by
    have hsq : Real.sinh w.re ^ 2 ≤ Real.cosh w.re ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq w.re]
    rw [← sq_abs (Real.sinh w.re)] at hsq; nlinarith [abs_nonneg (Real.sinh w.re), Real.cosh_pos w.re]
  have hxs : x 0 * Real.sinh w.re ≤ |x 0| * Real.cosh w.re :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsh (abs_nonneg _))
  exact mul_le_mul_of_nonpos_right
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (transMass_pos hm q₁ q₂).le)
    (sin_nonpos_of_mem_Icc_neg_pi_zero hw)

private lemma norm_complexRapidity_integrand_le {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ : ℝ) {w : ℂ} (hw : w.im ∈ Set.Icc (-Real.pi) 0)
    (x : Momentum) :
    ‖Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * f x‖ ≤ ‖f x‖ := by
  by_cases hfx : f x = 0
  · simp [hfx]
  · rw [norm_mul]
    have hexp_le1 : Real.exp (transMass m q₁ q₂ * (x 1 - |x 0|) * Real.cosh w.re * Real.sin w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (transMass_pos hm _ _).le (sub_nonneg.mpr (hf hfx).le)) (Real.cosh_pos _).le)
        (sin_nonpos_of_mem_Icc_neg_pi_zero hw))
    exact (mul_le_mul_of_nonneg_right ((norm_complexRapidity_exp_le hm q₁ q₂ x hw).trans hexp_le1)
      (norm_nonneg _)).trans (one_mul _).le

private lemma minkDot_onShell_rapidity {m : ℝ} (hm : 0 < m) (η q₁ q₂ : ℝ) (x : Momentum) :
    minkDot (onShellFourMom hm (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) x =
      (transMass m q₁ q₂ * Real.cosh η) * x 0 - (transMass m q₁ q₂ * Real.sinh η) * x 1 - q₁ * x 2 - q₂ * x 3 := by
  unfold minkDot
  rw [(onShellFourMom_zero hm _).trans (omegaMass_rapidityToMom hm _),
    onShellFourMom_one hm _, onShellFourMom_two hm _, onShellFourMom_three hm _]; rfl

lemma complexRapidityFourier_real {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q₁ q₂ η : ℝ) :
    complexRapidityFourier m f q₁ q₂ (η : ℂ) =
      fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])) := by
  unfold complexRapidityFourier fourierOnShell fourier4D
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ (η : ℂ))) * f x =
    Complex.exp (I * (minkDot (onShellFourMom hm (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) x : ℂ)) * f x
  congr 2; rw [minkowskiPairRC_complexRapidity_eq, minkDot_onShell_rapidity hm, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

lemma complexRapidityFourier_lower {m : ℝ} (hm : 0 < m) {f : TestFn4D} (hreal : conjTestFn f = f)
    (q₁ q₂ η : ℝ) :
    complexRapidityFourier m f q₁ q₂ ((η : ℂ) + (-Real.pi : ℝ) * I) =
      star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))) := by
  have htm : transMass m (-q₁) (-q₂) = transMass m q₁ q₂ := by unfold transMass; simp
  have hneg : ((-Real.pi : ℝ) : ℂ) * I = -(Real.pi * I) := by push_cast; ring
  have hch : Complex.cosh ((η : ℂ) + (-Real.pi : ℝ) * I) = -(Real.cosh η : ℂ) := by
    rw [Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hneg, Complex.cosh_neg, Complex.sinh_neg,
      Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  have hsh : Complex.sinh ((η : ℂ) + (-Real.pi : ℝ) * I) = -(Real.sinh η : ℂ) := by
    rw [Complex.sinh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hneg, Complex.cosh_neg, Complex.sinh_neg,
      Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  unfold complexRapidityFourier fourierOnShell fourier4D; rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  have hfx : (starRingEnd ℂ) (f x) = f x := by
    simpa [conjTestFn_apply] using congr_fun (congr_arg DFunLike.coe hreal) x
  rw [map_mul, hfx, ← Complex.exp_conj]; congr 2
  rw [minkowskiPairRC_complexRapidity_eq, hch, hsh, minkDot_onShell_rapidity hm, htm]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

lemma continuousOn_complexRapidityFourier {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ : ℝ) :
    ContinuousOn (complexRapidityFourier m f q₁ q₂) {w : ℂ | w.im ∈ Set.Icc (-Real.pi) 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun ⟨w, _⟩ => aesm_complexRapidity_integrand m f q₁ q₂ w)
    (fun ⟨w, hw⟩ => ae_of_all _ fun x => norm_complexRapidity_integrand_le hm hf q₁ q₂ hw x)
    f.integrable.norm (ae_of_all _ fun x => by simp_rw [minkowskiPairRC_complexRapidity_eq]; fun_prop)

lemma differentiableOn_complexRapidityFourier {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ : ℝ) :
    DifferentiableOn ℂ (complexRapidityFourier m f q₁ q₂) {w : ℂ | w.im ∈ Set.Ioo (-Real.pi) 0} := by
  intro w₀ hw₀
  set ε : ℝ := min (w₀.im - (-Real.pi)) (0 - w₀.im)
  have hε : 0 < ε := lt_min (sub_pos.mpr hw₀.1) (sub_pos.mpr hw₀.2)
  have htm : 0 < transMass m q₁ q₂ := transMass_pos hm q₁ q₂
  let F' : ℂ → Momentum → ℂ := fun w x =>
    I * ((x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
      (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w)) *
    (Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * f x)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w₀ ε).exists_bound_of_continuousOn Complex.continuous_sinh.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall w₀ ε).exists_bound_of_continuousOn Complex.continuous_cosh.continuousOn
  set M : ℝ := max (max M₁ M₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMbd : ∀ w ∈ Metric.ball w₀ ε, ‖Complex.sinh w‖ ≤ M ∧ ‖Complex.cosh w‖ ≤ M := fun w hw =>
    ⟨(hM₁ w (Metric.ball_subset_closedBall hw)).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM₂ w (Metric.ball_subset_closedBall hw)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  let bound : Momentum → ℝ := fun x => (2 * transMass m q₁ q₂ * M) * (‖x‖ * ‖f x‖)
  have hbound_int : Integrable bound volume :=
    (f.integrable_pow_mul volume 1 |>.congr (ae_of_all _ fun x => by simp)).const_mul _
  have hball_strip : ∀ w ∈ Metric.ball w₀ ε, w.im ∈ Set.Icc (-Real.pi) 0 := fun w hw => by
    have him : |w.im - w₀.im| < ε := by
      simpa using (Complex.abs_im_le_norm (w - w₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    rcases abs_lt.mp him with ⟨h1, h2⟩
    exact ⟨by linarith [min_le_left (w₀.im - (-Real.pi)) (0 - w₀.im)],
           by linarith [min_le_right (w₀.im - (-Real.pi)) (0 - w₀.im)]⟩
  have hderiv : HasDerivAt (complexRapidityFourier m f q₁ q₂) (∫ x : Momentum, F' w₀ x) w₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hε)
      (Eventually.of_forall fun w => aesm_complexRapidity_integrand m f q₁ q₂ w)
      (f.integrable.norm.mono' (aesm_complexRapidity_integrand m f q₁ q₂ w₀)
        (ae_of_all _ fun x => norm_complexRapidity_integrand_le hm hf q₁ q₂ (Ioo_subset_Icc_self hw₀) x))
      ?_ ?_ hbound_int ?_).2
    · exact ((continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_apply 0)).mul continuous_const).sub
        ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const))).aestronglyMeasurable).mul
        (aesm_complexRapidity_integrand m f q₁ q₂ w₀)
    · refine ae_of_all _ fun x w hw => ?_
      rcases hMbd w hw with ⟨hsh, hch⟩
      have hfac : ‖I * ((x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
          (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w))‖ ≤ 2 * transMass m q₁ q₂ * M * ‖x‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have htr (k : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ M) :
            ‖(x k : ℂ) * ((transMass m q₁ q₂ : ℂ) * z)‖ ≤ transMass m q₁ q₂ * M * ‖x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg htm.le]
          calc ‖x k‖ * (transMass m q₁ q₂ * ‖z‖) ≤ ‖x‖ * (transMass m q₁ q₂ * M) :=
                mul_le_mul (norm_le_pi_norm x k) (mul_le_mul_of_nonneg_left hz htm.le) (by positivity) (norm_nonneg _)
            _ = transMass m q₁ q₂ * M * ‖x‖ := by ring
        exact (norm_sub_le _ _).trans (by linarith [htr 0 _ hsh, htr 1 _ hch])
      dsimp only [F', bound]; rw [norm_mul]
      calc _ ≤ (2 * transMass m q₁ q₂ * M * ‖x‖) * ‖f x‖ :=
            mul_le_mul hfac (norm_complexRapidity_integrand_le hm hf q₁ q₂ (hball_strip w hw) x) (norm_nonneg _) (by positivity)
        _ = 2 * transMass m q₁ q₂ * M * (‖x‖ * ‖f x‖) := by ring
    · refine ae_of_all _ fun x w _ => ?_
      have harg : HasDerivAt (fun z : ℂ => I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ z))
          (I * ((x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
            (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w))) w := by
        simp_rw [minkowskiPairRC_complexRapidity_eq]
        have h1 := ((Complex.hasDerivAt_cosh w).const_mul (transMass m q₁ q₂ : ℂ)).const_mul (x 0 : ℂ)
        have h2 := ((Complex.hasDerivAt_sinh w).const_mul (transMass m q₁ q₂ : ℂ)).const_mul (x 1 : ℂ)
        simpa using (((h1.sub h2).sub (hasDerivAt_const w _)).sub (hasDerivAt_const w _)).const_mul I
      have hmul : (Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) *
          (I * ((x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
            (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w)))) * f x = F' w x := by
        dsimp only [F']; ring
      rw [← hmul]; exact (harg.cexp).mul_const (f x)
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma exp_vert_bound (ν y : ℝ) (hy : y ∈ Set.Icc (-Real.pi) 0) (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((r : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (2 * Real.pi ^ 2 * |ν|) := by
  rw [Complex.norm_exp]
  have hre : (-2 * Real.pi * I * (ν : ℂ) * ((r : ℂ) + (y : ℂ) * I)).re = 2 * Real.pi * ν * y := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]; refine Real.exp_le_exp.mpr ?_
  have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  calc 2 * Real.pi * ν * y ≤ |2 * Real.pi * ν * y| := le_abs_self _
    _ = 2 * Real.pi * |ν| * |y| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * |ν| * Real.pi := mul_le_mul_of_nonneg_left hy_abs (by positivity)
    _ = 2 * Real.pi ^ 2 * |ν| := by ring

private lemma tendsto_complexRapidityFourier_vert {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ ν sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun R : ℝ => ∫ y : ℝ in (-Real.pi)..0,
        Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((sgn * R : ℝ) + (y : ℂ) * I)) *
          complexRapidityFourier m f q₁ q₂ ((sgn * R : ℝ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
  let Cν : ℝ := Real.exp (2 * Real.pi ^ 2 * |ν|) * ∫ x : Momentum, ‖f x‖
  have him_eq (r y : ℝ) : (((r : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
  have hre_eq (r y : ℝ) : (((r : ℝ) : ℂ) + (y : ℂ) * I).re = r := by simp
  have hpt : ∀ y ∈ Set.Ioo (-Real.pi) 0,
      Tendsto (fun R : ℝ => Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((sgn * R : ℝ) + (y : ℂ) * I)) *
          complexRapidityFourier m f q₁ q₂ ((sgn * R : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := fun y hy => by
    have hsin : Real.sin y < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hy.2) (by linarith [hy.1])
      rw [Real.sin_neg] at this; linarith
    have hF0 : Tendsto (fun R : ℝ => complexRapidityFourier m f q₁ q₂ ((sgn * R : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∫ _ : Momentum, (0 : ℂ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
        (Eventually.of_forall fun R => aesm_complexRapidity_integrand m f q₁ q₂ _)
        (Eventually.of_forall fun R => ae_of_all _ fun x =>
          norm_complexRapidity_integrand_le hm hf q₁ q₂ (by rw [him_eq]; exact Ioo_subset_Icc_self hy) x)
        f.integrable.norm (ae_of_all _ fun x => ?_)
      by_cases hfx : f x = 0
      · simp [hfx]
      · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
          (g := fun R => Real.exp (transMass m q₁ q₂ * (x 1 - |x 0|) * Real.cosh (sgn * R) * Real.sin y) * ‖f x‖)
          (fun _ => norm_nonneg _)
          (fun R => by
            rw [norm_mul]
            have h1 := norm_complexRapidity_exp_le hm q₁ q₂ x (w := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)
              (by rw [him_eq]; exact Ioo_subset_Icc_self hy)
            rw [hre_eq, him_eq] at h1
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) ?_)
        have hcoeff : transMass m q₁ q₂ * (x 1 - |x 0|) * Real.sin y < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (transMass_pos hm _ _) (sub_pos.mpr (hf hfx))) hsin
        have hch : Tendsto (fun R : ℝ => Real.cosh (sgn * R)) atTop atTop := by
          have heq : (fun R : ℝ => Real.cosh (sgn * R)) = fun R => Real.cosh R := funext fun R => by
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsgn with rfl | rfl <;> simp
          rw [heq]
          exact tendsto_atTop_mono (fun R => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)])
            (Real.tendsto_exp_atTop.atTop_div_const two_pos)
        have harg : Tendsto (fun R : ℝ => transMass m q₁ q₂ * (x 1 - |x 0|) * Real.cosh (sgn * R) * Real.sin y)
            atTop atBot := by
          have heq : (fun R : ℝ => transMass m q₁ q₂ * (x 1 - |x 0|) * Real.cosh (sgn * R) * Real.sin y) =
              fun R => (transMass m q₁ q₂ * (x 1 - |x 0|) * Real.sin y) * Real.cosh (sgn * R) := funext fun _ => by ring
          rw [heq]; exact Filter.Tendsto.const_mul_atTop_of_neg hcoeff hch
        simpa using (Real.tendsto_exp_atBot.comp harg).mul_const ‖f x‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun R => Real.exp (2 * Real.pi ^ 2 * |ν|) * ‖complexRapidityFourier m f q₁ q₂ (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖)
      (fun _ => norm_nonneg _)
      (fun R => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (exp_vert_bound ν y (Ioo_subset_Icc_self hy) (sgn * R)) (norm_nonneg _))
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hF0).const_mul (Real.exp (2 * Real.pi ^ 2 * |ν|))))
  have hconv : Tendsto (fun R : ℝ => ∫ y : ℝ in Set.Ioc (-Real.pi) 0,
      Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((sgn * R : ℝ) + (y : ℂ) * I)) *
        complexRapidityFourier m f q₁ q₂ ((sgn * R : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ : ℝ in Set.Ioc (-Real.pi) 0, (0 : ℂ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioc (-Real.pi) 0))
      (fun _ => Cν) (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R => ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · have hcont : ContinuousOn (fun y : ℝ => Complex.exp (-2 * Real.pi * I * (ν : ℂ) * ((sgn * R : ℝ) + (y : ℂ) * I)) *
          complexRapidityFourier m f q₁ q₂ ((sgn * R : ℝ) + (y : ℂ) * I)) (Set.Icc (-Real.pi) 0) :=
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))).continuousOn.mul
          ((continuousOn_complexRapidityFourier hm hf q₁ q₂).comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            fun y hy => by simpa using hy)
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
      rw [norm_mul]
      have hbd_x : ∀ x : Momentum, ‖Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂
          (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))) * f x‖ ≤ ‖f x‖ :=
        norm_complexRapidity_integrand_le hm hf q₁ q₂ (by rw [him_eq]; exact Ioc_subset_Icc_self hy)
      have hle2 : ‖complexRapidityFourier m f q₁ q₂ (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ ∫ x : Momentum, ‖f x‖ :=
        (norm_integral_le_integral_norm _).trans (integral_mono
          ((f.integrable.norm.mono' (aesm_complexRapidity_integrand m f q₁ q₂ _) (ae_of_all _ hbd_x)).norm)
          f.integrable.norm hbd_x)
      exact mul_le_mul (exp_vert_bound ν y (Ioc_subset_Icc_self hy) (sgn * R)) hle2 (norm_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_iff.mpr (by rw [show {y : ℝ | ¬ y ≠ 0} = {0} by ext; simp]; exact measure_singleton 0 :
          volume.restrict (Set.Ioc (-Real.pi) 0) {y : ℝ | ¬ y ≠ 0} = 0)] with y hy hy0
      exact hpt y ⟨hy.1, lt_of_le_of_ne hy.2 hy0⟩
  simpa only [intervalIntegral.integral_of_le (neg_nonpos.mpr Real.pi_pos.le)] using hconv

/-- **1D Cauchy Shift Identity:** For real `f : TestFn4D` supported in `rightWedge`,
`e^{2π² ν} ∫ e^{-2π i ν η} f̂(rapidity(η, q₁, q₂)) dη = ∫ e^{-2π i ν η} star(f̂(rapidity(η, -q₁, -q₂))) dη`. -/
theorem cauchy_rapidity_shift_slice {m : ℝ} (hm : 0 < m) {f : TestFn4D} (hreal : conjTestFn f = f)
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ ν : ℝ) :
    (Real.exp (2 * Real.pi ^ 2 * ν) : ℂ) *
        ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
          fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])) =
      ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))) := by
  let G : ℂ → ℂ := fun w => Complex.exp (-2 * Real.pi * I * (ν : ℂ) * w) * complexRapidityFourier m f q₁ q₂ w
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) - (∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) +
        I • (∫ y : ℝ in (-Real.pi)..0, G ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-Real.pi)..0, G ((-R : ℂ) + (y : ℂ) * I)) = 0 := fun R _ => by
    simpa using Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G
      ((-R : ℝ) + (-Real.pi : ℝ) * I) ((R : ℝ) + (0 : ℝ) * I)
      ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuousOn_complexRapidityFourier hm hf q₁ q₂).mono fun w hw => by
          simpa [Set.uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le)] using hw.2))
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn.mul
        ((differentiableOn_complexRapidityFourier hm hf q₁ q₂).mono fun w hw => by
          simpa [min_eq_left (neg_nonpos.mpr Real.pi_pos.le), max_eq_right (neg_nonpos.mpr Real.pi_pos.le)] using hw.2))
  have htop_int : Integrable (fun η : ℝ => Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
      fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂]))) volume :=
    (integrable_fourierOnShell_rapidity_slice hm f q₁ q₂).norm.mono'
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).aestronglyMeasurable.mul
        (integrable_fourierOnShell_rapidity_slice hm f q₁ q₂).aestronglyMeasurable)
      (ae_of_all _ fun η => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hbot_int : Integrable (fun η : ℝ => Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
      star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂])))) volume :=
    (integrable_fourierOnShell_rapidity_slice hm f (-q₁) (-q₂)).norm.mono'
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).aestronglyMeasurable.mul
        (integrable_fourierOnShell_rapidity_slice hm f (-q₁) (-q₂)).aestronglyMeasurable.star)
      (ae_of_all _ fun η => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star])
  have htop_lim : Tendsto (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) atTop
      (𝓝 (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])))) := by
    rw [show (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (0 : ℝ) * I)) =
        fun R => ∫ η : ℝ in (-R)..R, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
          fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])) from funext fun R =>
      intervalIntegral.integral_congr fun η _ => by
        dsimp only [G]; rw [Complex.ofReal_zero, zero_mul, add_zero, complexRapidityFourier_real hm]; congr 2; push_cast; ring]
    exact intervalIntegral_tendsto_integral htop_int tendsto_neg_atTop_atBot tendsto_id
  have hbot_lim : Tendsto (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) atTop
      (𝓝 ((Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))))) := by
    rw [show (fun R : ℝ => ∫ η : ℝ in (-R)..R, G ((η : ℂ) + (-Real.pi : ℝ) * I)) =
        fun R => (Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) * ∫ η : ℝ in (-R)..R, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
            star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂]))) from funext fun R => by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun η _ => ?_
      dsimp only [G]; rw [complexRapidityFourier_lower hm hreal, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; linear_combination 2 * (Real.pi : ℂ) ^ 2 * (ν : ℂ) * Complex.I_sq]
    exact (intervalIntegral_tendsto_integral hbot_int tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hv1 : Tendsto (fun R : ℝ => I • ∫ y : ℝ in (-Real.pi)..0, G ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa [G] using (tendsto_complexRapidityFourier_vert hm hf q₁ q₂ ν 1 (by norm_num)).const_smul I
  have hv2 : Tendsto (fun R : ℝ => I • ∫ y : ℝ in (-Real.pi)..0, G ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa [G] using (tendsto_complexRapidityFourier_vert hm hf q₁ q₂ ν (-1) (by norm_num)).const_smul I
  have hzero : (Real.exp (-(2 * Real.pi ^ 2 * ν)) : ℂ) *
      (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -q₁, -q₂])))) -
      ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ν) * I) *
        fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, q₁, q₂])) = 0 :=
    tendsto_nhds_unique (by simpa only [add_zero, sub_zero] using ((hbot_lim.sub htop_lim).add hv1).sub hv2)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => (hrect R (by linarith)).symm⟩))
  rw [← sub_eq_zero.mp hzero, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

/-! ### Section 3: 1-Particle Wedge Inclusion `K₀(W_R) ⊆ H_BW` -/

/-- **1-Particle Analytic Wedge Inclusion:**
For every real-valued `f : TestFn4D` supported in `rightWedge`, its on-shell 1-particle wavepacket
`ψ_f := posShellLp hm f` lies in `dom(δ^{1/2})` and satisfies `δ^{1/2} ψ_f = j₁ ψ_f`. -/
theorem posShellLp_mem_deltaOneHalfDomain_of_rightWedge {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hreal : conjTestFn f = f) (hf : Function.support f ⊆ rightWedge) :
    ∃ hmem : posShellLp hm (schwartzToFreeTestFn hm f) ∈ deltaOneHalfDomain hm,
      deltaOneHalf hm ⟨posShellLp hm (schwartzToFreeTestFn hm f), hmem⟩ =
        wedgeConjOneParticle hm (posShellLp hm (schwartzToFreeTestFn hm f)) := by
  set ψ := posShellLp hm (schwartzToFreeTestFn hm f)
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℂ := fun v =>
    (Real.sqrt (1 / 2) : ℂ) * fourierOnShell hm f (rapidityToMom m v)
  let g₂ : EuclideanSpace ℝ (Fin 3) → ℂ := fun v =>
    (Real.sqrt (1 / 2) : ℂ) * star (fourierOnShell hm f (rapidityToMom m (flipTransverse3 v)))
  have hg₁_int : Integrable g₁ volume := (integrable_fourierOnShell_rapidity hm f).const_mul _
  have hg₂_int : Integrable g₂ volume :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((flipTransverse3.measurePreserving.integrable_comp_emb
        flipTransverse3.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
        (integrable_fourierOnShell_rapidity hm f))).const_mul _
  have hg₁_ae : (rapidityLpEquiv hm ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] g₁ := by
    filter_upwards [rapidityLpEquiv_coeFn hm ψ,
      ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
        ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae_eq_comp
          (schwartzToFreeTestFn hm f).mem_pos.coeFn_toLp)] with v h1 h2
    exact h1.trans (congr_arg _ h2)
  have hg₂_ae : (rapidityLpEquiv hm (wedgeConjOneParticle hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] g₂ := by
    rw [rapidityLpEquiv_wedgeConj hm ψ]
    filter_upwards [lpConj_coeFn volume _,
      Lp.coeFn_compMeasurePreserving (rapidityLpEquiv hm ψ) flipTransverse3.measurePreserving,
      flipTransverse3.measurePreserving.quasiMeasurePreserving.ae_eq_comp hg₁_ae] with v h1 h2 h3
    simp only [Function.comp_apply] at h3
    have h2' : (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving
        (rapidityLpEquiv hm ψ)) v = (rapidityLpEquiv hm ψ) (flipTransverse3 v) := h2
    rw [h1, h2', h3]; dsimp only [g₁, g₂]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  have hg₁_mem : MemLp g₁ 2 volume := (Lp.memLp (rapidityLpEquiv hm ψ)).ae_eq hg₁_ae
  have hg₂_mem : MemLp g₂ 2 volume := (Lp.memLp (rapidityLpEquiv hm (wedgeConjOneParticle hm ψ))).ae_eq hg₂_ae
  have hF₁ : (rapidityFourier1 hm ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₁ := by
    change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquiv hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₁
    rw [show rapidityLpEquiv hm ψ = hg₁_mem.toLp g₁ from Lp.ext (hg₁_ae.trans hg₁_mem.coeFn_toLp.symm)]
    exact lp_fourier_coeFn_of_integrable hg₁_int hg₁_mem
  have hF₂ : (rapidityFourier1 hm (wedgeConjOneParticle hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₂ := by
    change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquiv hm (wedgeConjOneParticle hm ψ)) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 g₂
    rw [show rapidityLpEquiv hm (wedgeConjOneParticle hm ψ) = hg₂_mem.toLp g₂ from Lp.ext (hg₂_ae.trans hg₂_mem.coeFn_toLp.symm)]
    exact lp_fourier_coeFn_of_integrable hg₂_int hg₂_mem
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 3), (deltaOneHalfWeight ξ : ℂ) * 𝓕 g₁ ξ = 𝓕 g₂ ξ := fun ξ => by
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    let toE3 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving (e3.symm.trans toE3)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      (PiLp.volume_preserving_toLp (Fin 3)).comp (by
        rw [volume_pi, volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm)
    have hfub (g : EuclideanSpace ℝ (Fin 3) → ℂ) (hg : Integrable g volume) :
        𝓕 g ξ = ∫ qperp : Fin 2 → ℝ, Complex.exp (↑(-2 * Real.pi * (qperp 0 * ξ 1 + qperp 1 * ξ 2)) * I) *
            ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) * g (WithLp.toLp 2 ![η, qperp 0, qperp 1]) := by
      have hint_e : Integrable (fun v : EuclideanSpace ℝ (Fin 3) => Complex.exp (↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) * I) • g v) volume :=
        hg.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul
          hg.aestronglyMeasurable) (ae_of_all _ fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [Real.fourier_eq', ← hmp.integral_comp (e3.symm.trans toE3).measurableEmbedding,
        integral_prod_symm (f := fun z : ℝ × (Fin 2 → ℝ) =>
          Complex.exp (↑(-2 * Real.pi * ⟪(e3.symm.trans toE3) z, ξ⟫_ℝ) * I) • g ((e3.symm.trans toE3) z))
        ((hmp.integrable_comp_emb (e3.symm.trans toE3).measurableEmbedding).mpr hint_e)]
      refine integral_congr_ae (ae_of_all _ fun qperp => ?_); dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η => ?_); dsimp only
      have hv : (e3.symm.trans toE3) (η, qperp) = WithLp.toLp 2 ![η, qperp 0, qperp 1] := by ext i; fin_cases i <;> rfl
      rw [hv, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hfub g₁ hg₁_int, hfub g₂ hg₂_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun qperp => ?_); dsimp only; rw [mul_left_comm]; congr 1
    dsimp only [g₁, g₂]
    have hfl (η : ℝ) : flipTransverse3 (WithLp.toLp 2 ![η, qperp 0, qperp 1]) = WithLp.toLp 2 ![η, -qperp 0, -qperp 1] := by
      ext i; fin_cases i <;> rfl
    rw [show (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
          ((Real.sqrt (1 / 2) : ℂ) * fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, qperp 0, qperp 1])))) =
        (Real.sqrt (1 / 2) : ℂ) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
          fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, qperp 0, qperp 1])) from by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ => by ring),
      show (∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
          ((Real.sqrt (1 / 2) : ℂ) * star (fourierOnShell hm f (rapidityToMom m (flipTransverse3 (WithLp.toLp 2 ![η, qperp 0, qperp 1])))))) =
        (Real.sqrt (1 / 2) : ℂ) * ∫ η : ℝ, Complex.exp (↑(-2 * Real.pi * η * ξ 0) * I) *
          star (fourierOnShell hm f (rapidityToMom m (WithLp.toLp 2 ![η, -qperp 0, -qperp 1]))) from by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun η => by dsimp only; rw [hfl]; ring),
      mul_left_comm]
    exact congr_arg _ (cauchy_rapidity_shift_slice hm hreal hf (qperp 0) (qperp 1) (ξ 0))
  have hae : (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ ξ) =ᵐ[volume]
      rapidityFourier1 hm (wedgeConjOneParticle hm ψ) := by
    filter_upwards [hF₁, hF₂] with ξ h1 h2; rw [h1, h2, hpt ξ]
  have hmem : ψ ∈ deltaOneHalfDomain hm := (Lp.memLp (rapidityFourier1 hm (wedgeConjOneParticle hm ψ))).ae_eq hae.symm
  refine ⟨hmem, (rapidityFourier1 hm).injective (Lp.ext ?_)⟩
  filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨ψ, hmem⟩, hae] with ξ h1 h2; exact h1.trans h2

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
