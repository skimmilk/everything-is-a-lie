/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.Orbits
import Mathlib.Analysis.Fourier.Inversion

/-!
# Positive-Definite Functions and Gaussian Mollification on `ℝ⁴`

Supporting analytic machinery for Bochner's theorem on Minkowski 4-momentum space
`Momentum = Fin 4 → ℝ`:

1. `IsPosDefMomentum` and `minkReflect`: positive-definiteness of functions `Momentum → ℂ`
   and the spatial reflection converting `minkDot` to the Euclidean dot product.
2. Basic properties of positive-definite functions (`φ(0) ≥ 0` real, `φ(-a) = star (φ a)`,
   `‖φ a‖ ≤ (φ 0).re`).
3. **Double-Gaussian identity & Riemann-sum positivity**: for a continuous positive-definite
   `φ` on `EuclideanSpace ℝ (Fin 4)` and `ε > 0`, the Fourier transform of the Gaussian
   mollification `φ_ε(x) = exp(-ε‖x‖²) φ(x)` is real and nonnegative everywhere.
-/

namespace EverythingIsALie.Spacetime.Wigner
open Complex MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Positive-Definite Functions & Spatial Reflection -/

/-- A function `φ : Momentum → ℂ` is positive-definite if every finite Hermitian form
`∑ i, ∑ j, star (c i) * c j * φ (a j - a i)` is a nonnegative real number. -/
def IsPosDefMomentum (φ : Momentum → ℂ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Momentum) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (a j - a i)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (a j - a i)).re

/-- Spatial reflection `(p₀, p₁, p₂, p₃) ↦ (p₀, -p₁, -p₂, -p₃)`, converting the Minkowski pairing
into the Euclidean dot product. -/
def minkReflect (p : Momentum) : Momentum := ![p 0, -p 1, -p 2, -p 3]

lemma minkReflect_involutive : Function.Involutive minkReflect := fun p => by
  ext μ; fin_cases μ <;> simp [minkReflect]

lemma continuous_minkReflect : Continuous minkReflect :=
  continuous_pi fun μ => by
    fin_cases μ <;> dsimp only [minkReflect] <;> fun_prop

lemma measurable_minkReflect : Measurable minkReflect := continuous_minkReflect.measurable

lemma minkDot_minkReflect_right (a p : Momentum) :
    minkDot a (minkReflect p) = ∑ μ : Fin 4, a μ * p μ := by
  unfold minkDot minkReflect
  rw [Fin.sum_univ_four]
  simp [mul_neg, sub_neg_eq_add]

/-- Euclidean 4-space `EuclideanSpace ℝ (Fin 4)` used for Fourier analysis and Prokhorov compactness. -/
abbrev Euc4 := EuclideanSpace ℝ (Fin 4)

/-- Positive-definiteness on Euclidean 4-space `Euc4`. -/
def IsPosDefEuc (φ : Euc4 → ℂ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Euc4) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (a j - a i)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (a j - a i)).re

lemma isPosDefEuc_zero {φ : Euc4 → ℂ} (hφ : IsPosDefEuc φ) :
    (φ 0).im = 0 ∧ 0 ≤ (φ 0).re := by
  simpa using hφ 1 ![0] ![1]

private lemma isPosDefEuc_two_sum {φ : Euc4 → ℂ} (hφ : IsPosDefEuc φ) (x : Euc4) (z : ℂ) :
    (φ 0 + z * φ x + star z * φ (-x) + star z * z * φ 0).im = 0 ∧
    0 ≤ (φ 0 + z * φ x + star z * φ (-x) + star z * z * φ 0).re := by
  have h := hφ 2 ![0, x] ![1, z]
  convert h using 2 <;> simp [Fin.sum_univ_two] <;> ring

lemma isPosDefEuc_neg {φ : Euc4 → ℂ} (hφ : IsPosDefEuc φ) (x : Euc4) :
    φ (-x) = star (φ x) := by
  have h0im : (φ 0).im = 0 := (isPosDefEuc_zero hφ).1
  have him (z : ℂ) : (z * φ x + star z * φ (-x)).im = 0 := by
    have h := (isPosDefEuc_two_sum hφ x z).1
    have hzz : (star z * z * φ 0).im = 0 := by
      have : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h0im]; ring
    simp only [Complex.add_im, h0im, hzz, zero_add, add_zero] at h
    exact h
  have h1 := him 1
  have hI := him I
  simp only [one_mul, star_one, Complex.add_im] at h1
  simp at hI
  apply Complex.ext <;> simp <;> linarith

lemma isPosDefEuc_norm_le {φ : Euc4 → ℂ} (hφ : IsPosDefEuc φ) (x : Euc4) :
    ‖φ x‖ ≤ (φ 0).re := by
  by_cases hx : φ x = 0
  · rw [hx, norm_zero]; exact (isPosDefEuc_zero hφ).2
  · have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr hx
    let z : ℂ := -(star (φ x) / (‖φ x‖ : ℂ))
    have hzx : z * φ x = -((‖φ x‖ : ℝ) : ℂ) := by
      dsimp only [z]
      rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    have hsz : star z * φ (-x) = -((‖φ x‖ : ℝ) : ℂ) := by
      rw [isPosDefEuc_neg hφ x, ← star_mul', hzx]; simp
    have hzz : star z * z = 1 := by
      dsimp only [z]
      rw [star_neg, star_div₀, star_star, neg_mul_neg, Complex.star_def, Complex.conj_ofReal,
        div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    have hre := (isPosDefEuc_two_sum hφ x z).2
    rw [hzx, hsz, hzz, one_mul] at hre
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith

lemma isPosDefEuc_of_nonneg_mul {φ : Euc4 → ℂ} (hφ : IsPosDefEuc φ) {c : ℝ} (hc : 0 ≤ c) :
    IsPosDefEuc (fun x => (c : ℂ) * φ x) := fun n a d => by
  have h := hφ n a d
  have hsum : (∑ i : Fin n, ∑ j : Fin n, star (d i) * d j * ((c : ℂ) * φ (a j - a i))) =
      (c : ℂ) * (∑ i : Fin n, ∑ j : Fin n, star (d i) * d j * φ (a j - a i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h.1]
  exact ⟨by ring, by nlinarith [h.2]⟩

/-! ### Section 2: Gaussian Integrals & Double-Gaussian Positivity -/

lemma integrable_rexp_neg_mul_sq_euc {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Euc4 => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc4)
    (b := (b : ℂ)) (by simpa using hb) 0 0
  have hnorm : (fun x : Euc4 => ‖Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪0, x⟫)‖) =
      fun x : Euc4 => Real.exp (-b * ‖x‖ ^ 2) := funext fun x => by
    simp only [zero_mul, add_zero]
    rw [show -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  exact hnorm ▸ h.norm

lemma integral_rexp_neg_mul_sq_euc {b : ℝ} (hb : 0 < b) :
    ∫ x : Euc4, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ 2 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc4) hb
  have hdim : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin
  rw [hdim] at h
  norm_num at h
  simpa [neg_mul] using h

private lemma parallelogram_shift (x u : Euc4) :
    ‖u‖ ^ 2 + ‖x + u‖ ^ 2 = 2 * ‖u + (1 / 2 : ℝ) • x‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [norm_add_sq_real x u, norm_add_sq_real u ((1 / 2 : ℝ) • x), norm_smul,
    Real.norm_of_nonneg (by positivity), inner_smul_right, real_inner_comm x u]
  ring

/-- Double-Gaussian identity: `(π / (4ε))² · 𝓕 φ_ε(w)` equals the Hermitian double integral
`∫ (u, y), star (ψ u) * ψ y * φ (y - u)` with `ψ(y) = exp(-2πi ⟪y, w⟫) exp(-2ε ‖y‖²)`. -/
private lemma fourier_mollified_eq_double_integral {φ : Euc4 → ℂ} (hcont : Continuous φ)
    (hφ : IsPosDefEuc φ) {ε : ℝ} (hε : 0 < ε) (w : Euc4) :
    let φε : Euc4 → ℂ := fun x => ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * φ x
    let ψ : Euc4 → ℂ := fun y =>
      Complex.exp (-2 * Real.pi * I * (⟪y, w⟫ : ℂ)) * ((Real.exp (-2 * ε * ‖y‖ ^ 2) : ℝ) : ℂ)
    (((Real.pi / (4 * ε)) ^ 2 : ℝ) : ℂ) * 𝓕 φε w =
      ∫ p : Euc4 × Euc4, star (ψ p.1) * ψ p.2 * φ (p.2 - p.1) := by
  intro φε ψ
  have hbd : ∀ x, ‖φ x‖ ≤ (φ 0).re := isPosDefEuc_norm_le hφ
  have hψ_norm : ∀ y, ‖ψ y‖ = Real.exp (-2 * ε * ‖y‖ ^ 2) := fun y => by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * (Real.pi : ℂ) * I * (⟪y, w⟫ : ℂ) = ((-2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hstar_mul (u y : Euc4) :
      star (ψ u) * ψ y = Complex.exp (-2 * Real.pi * I * (⟪y - u, w⟫ : ℂ)) *
        ((Real.exp (-2 * ε * (‖u‖ ^ 2 + ‖y‖ ^ 2)) : ℝ) : ℂ) := by
    dsimp only [ψ]
    rw [star_mul', Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (-2 * (Real.pi : ℂ) * I * (⟪u, w⟫ : ℂ)) =
        2 * (Real.pi : ℂ) * I * (⟪u, w⟫ : ℂ) := by
      simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    calc Complex.exp (2 * Real.pi * I * (⟪u, w⟫ : ℂ)) * ((Real.exp (-2 * ε * ‖u‖ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * I * (⟪y, w⟫ : ℂ)) * ((Real.exp (-2 * ε * ‖y‖ ^ 2) : ℝ) : ℂ))
      _ = (Complex.exp (2 * Real.pi * I * (⟪u, w⟫ : ℂ)) *
            Complex.exp (-2 * Real.pi * I * (⟪y, w⟫ : ℂ))) *
          (((Real.exp (-2 * ε * ‖u‖ ^ 2) * Real.exp (-2 * ε * ‖y‖ ^ 2) : ℝ) : ℂ)) := by
            push_cast; ring
      _ = Complex.exp (-2 * Real.pi * I * (⟪y - u, w⟫ : ℂ)) *
          ((Real.exp (-2 * ε * (‖u‖ ^ 2 + ‖y‖ ^ 2)) : ℝ) : ℂ) := by
            congr 1
            · rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
            · rw [← Real.exp_add]; congr 2; ring
  have hF_int : Integrable (fun p : Euc4 × Euc4 => star (ψ p.1) * ψ p.2 * φ (p.2 - p.1)) := by
    have hdom : Integrable (fun p : Euc4 × Euc4 =>
        ((φ 0).re * Real.exp (-2 * ε * ‖p.1‖ ^ 2)) * Real.exp (-2 * ε * ‖p.2‖ ^ 2)) := by
      rw [Measure.volume_eq_prod]
      have h2' : Integrable (fun x : Euc4 => Real.exp (-2 * ε * ‖x‖ ^ 2)) := by
        simpa [neg_mul] using integrable_rexp_neg_mul_sq_euc (b := 2 * ε) (by positivity)
      exact (h2'.const_mul _).mul_prod h2'
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_star, hψ_norm, hψ_norm]
    have hnn : 0 ≤ Real.exp (-2 * ε * ‖p.1‖ ^ 2) * Real.exp (-2 * ε * ‖p.2‖ ^ 2) := by positivity
    nlinarith [hbd (p.2 - p.1)]
  have hshift_int : Integrable (fun p : Euc4 × Euc4 => star (ψ p.1) * ψ (p.2 + p.1) * φ p.2) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff (by fun_prop)]
    have h2' : Integrable (fun x : Euc4 => Real.exp (-2 * ε * ‖x‖ ^ 2)) := by
      simpa [neg_mul] using integrable_rexp_neg_mul_sq_euc (b := 2 * ε) (by positivity)
    refine ⟨ae_of_all _ fun u => ?_, ?_⟩
    · have h1 : Integrable (fun y => star (ψ u) * ψ y * φ (y - u)) := by
        refine (h2'.const_mul (Real.exp (-2 * ε * ‖u‖ ^ 2) * (φ 0).re)).mono'
          (by fun_prop) (ae_of_all _ fun y => ?_)
        rw [norm_mul, norm_mul, norm_star, hψ_norm, hψ_norm]
        have : 0 ≤ Real.exp (-2 * ε * ‖u‖ ^ 2) * Real.exp (-2 * ε * ‖y‖ ^ 2) := by positivity
        nlinarith [hbd (y - u)]
      simpa [add_sub_cancel_right] using h1.comp_add_right u
    · have hdom_u : Integrable (fun u : Euc4 =>
          ((φ 0).re * ∫ y : Euc4, Real.exp (-2 * ε * ‖y‖ ^ 2)) * Real.exp (-2 * ε * ‖u‖ ^ 2)) :=
        h2'.const_mul _
      refine hdom_u.mono' (by
        exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun p : Euc4 × Euc4 =>
          ‖star (ψ p.1) * ψ (p.2 + p.1) * φ p.2‖)).integral_prod_right') (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hshift : ∫ x : Euc4, ‖star (ψ u) * ψ (x + u) * φ x‖ =
          ∫ y : Euc4, ‖star (ψ u) * ψ y * φ (y - u)‖ := by
        simpa [add_sub_cancel_right] using
          integral_add_right_eq_self (fun y : Euc4 => ‖star (ψ u) * ψ y * φ (y - u)‖) u
      rw [hshift]
      calc ∫ y : Euc4, ‖star (ψ u) * ψ y * φ (y - u)‖
        _ ≤ ∫ y : Euc4, ((φ 0).re * Real.exp (-2 * ε * ‖u‖ ^ 2)) * Real.exp (-2 * ε * ‖y‖ ^ 2) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (h2'.const_mul _) (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_mul, norm_mul, norm_star, hψ_norm, hψ_norm]
            have hnn : 0 ≤ Real.exp (-2 * ε * ‖u‖ ^ 2) * Real.exp (-2 * ε * ‖y‖ ^ 2) := by positivity
            nlinarith [hbd (y - u)]
        _ = (φ 0).re * (∫ y : Euc4, Real.exp (-2 * ε * ‖y‖ ^ 2)) * Real.exp (-2 * ε * ‖u‖ ^ 2) := by
            rw [integral_const_mul]; ring
  rw [Measure.volume_eq_prod Euc4 Euc4, integral_prod _ (Measure.volume_eq_prod Euc4 Euc4 ▸ hF_int)]
  have hstep1 : (∫ u : Euc4, ∫ y : Euc4, star (ψ u) * ψ y * φ (y - u)) =
      ∫ u : Euc4, ∫ x : Euc4, star (ψ u) * ψ (x + u) * φ x := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun y : Euc4 => star (ψ u) * ψ y * φ (y - u)) u).symm
  rw [hstep1, integral_integral_swap (Measure.volume_eq_prod Euc4 Euc4 ▸ hshift_int)]
  have hinner (x : Euc4) : (∫ u : Euc4, star (ψ u) * ψ (x + u) * φ x) =
      (((Real.pi / (4 * ε)) ^ 2 : ℝ) : ℂ) * (Real.fourierChar (-⟪x, w⟫) • φε x) := by
    have hpt (u : Euc4) : star (ψ u) * ψ (x + u) * φ x =
        ((Real.exp (-(4 * ε) * ‖u + (1 / 2 : ℝ) • x‖ ^ 2) : ℝ) : ℂ) *
          (Real.fourierChar (-⟪x, w⟫) • φε x) := by
      rw [hstar_mul u (x + u), add_sub_cancel_right, parallelogram_shift x u,
        Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      dsimp only [φε]
      have hexp : Real.exp (-2 * ε * (2 * ‖u + (1 / 2 : ℝ) • x‖ ^ 2 + 1 / 2 * ‖x‖ ^ 2)) =
          Real.exp (-(4 * ε) * ‖u + (1 / 2 : ℝ) • x‖ ^ 2) * Real.exp (-ε * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hc : ((2 * Real.pi * -⟪x, w⟫ : ℝ) : ℂ) * I = -2 * Real.pi * I * (⟪x, w⟫ : ℂ) := by
        push_cast; ring
      rw [Complex.ofReal_mul, hc]
      ring
    simp_rw [hpt]
    rw [integral_mul_const]
    congr 1
    have h4 : Integrable (fun u : Euc4 => Real.exp (-(4 * ε) * ‖u + (1 / 2 : ℝ) • x‖ ^ 2)) :=
      (integrable_rexp_neg_mul_sq_euc (b := 4 * ε) (by positivity)).comp_add_right ((1 / 2 : ℝ) • x)
    rw [show (∫ a : Euc4, ((Real.exp (-(4 * ε) * ‖a + (1 / 2 : ℝ) • x‖ ^ 2) : ℝ) : ℂ)) =
        ((∫ a : Euc4, Real.exp (-(4 * ε) * ‖a + (1 / 2 : ℝ) • x‖ ^ 2) : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm h4,
      integral_add_right_eq_self (fun u : Euc4 => Real.exp (-(4 * ε) * ‖u‖ ^ 2)) ((1 / 2 : ℝ) • x),
      integral_rexp_neg_mul_sq_euc (by positivity)]
  simp_rw [hinner]
  rw [integral_const_mul, Real.fourier_eq]

/-- Riemann-sum positivity: for continuous positive-definite `φ` and bounded integrable `ψ`,
`∫ (u, y), star (ψ u) * ψ y * φ (y - u)` is a nonnegative real number. -/
private lemma double_integral_posDef_nonneg {φ ψ : Euc4 → ℂ} (hcont : Continuous φ)
    (hψ_cont : Continuous ψ) (hφ : IsPosDefEuc φ) (hψ_bd : ∀ y, ‖ψ y‖ ≤ 1)
    (hF_int : Integrable (fun p : Euc4 × Euc4 => star (ψ p.1) * ψ p.2 * φ (p.2 - p.1))) :
    (∫ p : Euc4 × Euc4, star (ψ p.1) * ψ p.2 * φ (p.2 - p.1)).im = 0 ∧
    0 ≤ (∫ p : Euc4 × Euc4, star (ψ p.1) * ψ p.2 * φ (p.2 - p.1)).re := by
  let eEquiv : (Fin 4 → ℝ) ≃ᵐ Euc4 := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  let e : (Fin 4 → ℝ) → Euc4 := WithLp.toLp 2
  have he_mp : MeasurePreserving eEquiv volume volume := PiLp.volume_preserving_toLp (Fin 4)
  have he2_mp : MeasurePreserving (eEquiv.prodCongr eEquiv) volume volume := he_mp.prod he_mp
  let G : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ := fun u y => star (ψ (e u)) * ψ (e y) * φ (e y - e u)
  have hG_cont : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => G p.1 p.2 := by
    dsimp only [G, e]
    have hce : Continuous (WithLp.toLp 2 : (Fin 4 → ℝ) → Euc4) := PiLp.continuous_toLp 2 _
    fun_prop
  have hG_eq : ∫ p : Euc4 × Euc4, star (ψ p.1) * ψ p.2 * φ (p.2 - p.1) =
      ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), G p.1 p.2 := by
    have h := (he2_mp.integral_comp'
      (g := fun p : Euc4 × Euc4 => star (ψ p.1) * ψ p.2 * φ (p.2 - p.1))).symm
    convert h using 2
    funext p; rfl
  have hG_int : Integrable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => G p.1 p.2) := by
    exact he2_mp.integrable_comp_of_integrable hF_int
  have hG_bd (u y : Fin 4 → ℝ) : ‖G u y‖ ≤ (φ 0).re := by
    dsimp only [G]; rw [norm_mul, norm_mul, norm_star]
    calc ‖ψ (e u)‖ * ‖ψ (e y)‖ * ‖φ (e y - e u)‖
      _ ≤ 1 * 1 * (φ 0).re := by gcongr; exacts [hψ_bd _, hψ_bd _, isPosDefEuc_norm_le hφ _]
      _ = (φ 0).re := by ring
  let box : ℕ → Set (Fin 4 → ℝ) := fun m =>
    Set.univ.pi fun _ : Fin 4 => Set.Ico (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
  have hbox_meas (m : ℕ) : MeasurableSet (box m) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hbox_nn (m : ℕ) :
      (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), (box m ×ˢ box m).indicator (fun p => G p.1 p.2) p).im = 0 ∧
      0 ≤ (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), (box m ×ˢ box m).indicator (fun p => G p.1 p.2) p).re := by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hL : 0 < L := by positivity
    let step (n : ℕ) : ℝ := (2 * L) / ((n + 1 : ℕ) : ℝ)
    have hstep_pos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
    let subI (n : ℕ) (k : Fin (n + 1)) : Set ℝ :=
      Set.Ico (-L + (k : ℝ) * step n) (-L + ((k : ℕ) + 1 : ℝ) * step n)
    let cell (n : ℕ) (α : Fin 4 → Fin (n + 1)) : Set (Fin 4 → ℝ) :=
      Set.univ.pi fun μ => subI n (α μ)
    let pt (n : ℕ) (α : Fin 4 → Fin (n + 1)) : Fin 4 → ℝ :=
      fun μ => -L + (α μ : ℝ) * step n
    let rSum (n : ℕ) (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℂ :=
      ∑ α : Fin 4 → Fin (n + 1), ∑ β : Fin 4 → Fin (n + 1),
        (cell n α ×ˢ cell n β).indicator (fun _ => G (pt n α) (pt n β)) p
    have hcell_meas (n : ℕ) (α : Fin 4 → Fin (n + 1)) : MeasurableSet (cell n α) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hcell_vol (n : ℕ) (α : Fin 4 → Fin (n + 1)) :
        volume (cell n α) = ENNReal.ofReal (step n ^ 4) := by
      rw [show (volume : Measure (Fin 4 → ℝ)) = Measure.pi (fun _ : Fin 4 => volume) from rfl,
        Measure.pi_pi]
      have hI (μ : Fin 4) : volume (subI n (α μ)) = ENNReal.ofReal (step n) := by
        dsimp only [subI]; rw [Real.volume_Ico]; congr 1; ring
      simp_rw [hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (hstep_pos n).le]
    have hsubI_disj (n : ℕ) {k₁ k₂ : Fin (n + 1)} (hne : k₁ ≠ k₂) :
        Disjoint (subI n k₁) (subI n k₂) := Set.disjoint_left.mpr fun t h1 h2 => by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hk : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [h1.2, h2.1, hstep_pos n]
      · have hk : ((k₂ : ℕ) + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [h2.2, h1.1, hstep_pos n]
    have hcell_disj (n : ℕ) {α₁ α₂ : Fin 4 → Fin (n + 1)} (hne : α₁ ≠ α₂) :
        Disjoint (cell n α₁) (cell n α₂) := by
      have ⟨μ, hμ⟩ : ∃ μ, α₁ μ ≠ α₂ μ := Function.ne_iff.mp hne
      exact Set.disjoint_left.mpr fun u h1 h2 =>
        Set.disjoint_left.mp (hsubI_disj n hμ) (h1 μ trivial) (h2 μ trivial)
    have hmem_box_iff (n : ℕ) (u : Fin 4 → ℝ) :
        u ∈ box m ↔ ∃ α : Fin 4 → Fin (n + 1), u ∈ cell n α := by
      constructor
      · intro hu
        have hcoord (μ : Fin 4) : ∃ k : Fin (n + 1), u μ ∈ subI n k := by
          have hμ := hu μ trivial
          set q : ℝ := (u μ + L) / step n
          have hq0 : 0 ≤ q := div_nonneg (by linarith [hμ.1]) (hstep_pos n).le
          have hqN : q < (n + 1 : ℕ) := by
            dsimp only [q, step]; rw [div_lt_iff₀ (by positivity)]
            have : (2 * L) / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = 2 * L :=
              div_mul_cancel₀ _ (by positivity)
            linarith [hμ.2]
          let k : ℕ := ⌊q⌋₊
          refine ⟨⟨k, (Nat.floor_lt hq0).mpr hqN⟩, ?_, ?_⟩
          · have h2 : (k : ℝ) * step n ≤ u μ + L := (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le hq0)
            linarith
          · have h2 : u μ + L < ((k : ℝ) + 1) * step n := (div_lt_iff₀ (hstep_pos n)).mp (Nat.lt_floor_add_one q)
            linarith
        choose α hα using hcoord
        exact ⟨α, fun μ _ => hα μ⟩
      · rintro ⟨α, hα⟩ μ _
        have hμ := hα μ trivial
        have h1 : (0 : ℝ) ≤ (α μ : ℝ) * step n := by positivity
        have h2 : (((α μ : ℕ) + 1 : ℝ)) * step n ≤ 2 * L := by
          have hk : ((α μ : ℕ) + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (α μ).isLt
          calc (((α μ : ℕ) + 1 : ℝ)) * step n
            _ ≤ ((n + 1 : ℕ) : ℝ) * step n := by gcongr
            _ = 2 * L := by dsimp [step]; field_simp
        exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    have hrSum_int (n : ℕ) :
        ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), rSum n p =
          ((step n ^ 8 : ℝ) : ℂ) * ∑ α : Fin 4 → Fin (n + 1), ∑ β : Fin 4 → Fin (n + 1),
            G (pt n α) (pt n β) := by
      have hint_term (α β : Fin 4 → Fin (n + 1)) :
          Integrable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
            (cell n α ×ˢ cell n β).indicator (fun _ => G (pt n α) (pt n β)) p) := by
        refine (integrable_indicator_iff ((hcell_meas n α).prod (hcell_meas n β))).mpr ?_
        refine integrableOn_const ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod, hcell_vol, hcell_vol]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
      dsimp only [rSum]
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint_term α β]
      simp_rw [integral_finsetSum _ fun β _ => hint_term _ β]
      simp_rw [integral_indicator_const _ ((hcell_meas n _).prod (hcell_meas n _))]
      have hvol_eq (α β : Fin 4 → Fin (n + 1)) :
          volume.real (cell n α ×ˢ cell n β) = step n ^ 8 := by
        rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, hcell_vol, hcell_vol,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
        ring
      simp_rw [hvol_eq, Complex.real_smul, ← Finset.mul_sum]
    have hrSum_nn (n : ℕ) :
        (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), rSum n p).im = 0 ∧
        0 ≤ (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), rSum n p).re := by
      rw [hrSum_int n]
      let eqv := Fintype.equivFin (Fin 4 → Fin (n + 1))
      let M := Fintype.card (Fin 4 → Fin (n + 1))
      have hpd := hφ M (fun i => e (pt n (eqv.symm i))) (fun i => ψ (e (pt n (eqv.symm i))))
      have hsum_eq : (∑ α : Fin 4 → Fin (n + 1), ∑ β : Fin 4 → Fin (n + 1), G (pt n α) (pt n β)) =
          ∑ i : Fin M, ∑ j : Fin M,
            star (ψ (e (pt n (eqv.symm i)))) * ψ (e (pt n (eqv.symm j))) *
              φ (e (pt n (eqv.symm j)) - e (pt n (eqv.symm i))) :=
        Fintype.sum_equiv eqv _ _ fun α => Fintype.sum_equiv eqv _ _ fun β => by simp [G]
      rw [hsum_eq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hpd.1]
      exact ⟨by ring, by nlinarith [hpd.2, pow_nonneg (hstep_pos n).le 8]⟩
    have hdom_box : Integrable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        (box m ×ˢ box m).indicator (fun _ => (φ 0).re) p) := by
      rw [integrable_indicator_iff ((hbox_meas m).prod (hbox_meas m))]
      refine integrableOn_const ?_
      have hbm : volume (box m) < ⊤ := by
        rw [show (volume : Measure (Fin 4 → ℝ)) = Measure.pi (fun _ : Fin 4 => volume) from rfl,
          Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top hbm hbm).ne
    have hrSum_eval (n : ℕ) {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)} {α β : Fin 4 → Fin (n + 1)}
        (hα : p.1 ∈ cell n α) (hβ : p.2 ∈ cell n β) : rSum n p = G (pt n α) (pt n β) := by
      dsimp only [rSum]
      rw [Finset.sum_eq_single α _ (by simp)]
      · rw [Finset.sum_eq_single β _ (by simp)]
        · simp [Set.indicator_of_mem, hα, hβ]
        · intro β' _ hne
          exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hcell_disj n hne) h.2 hβ) _
      · intro α' _ hne
        exact Finset.sum_eq_zero fun β' _ =>
          Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hcell_disj n hne) h.1 hα) _
    have hrSum_zero (n : ℕ) {p : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hp : p ∉ box m ×ˢ box m) :
        rSum n p = 0 := by
      dsimp only [rSum]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      exact Set.indicator_of_notMem (fun h => hp ⟨(hmem_box_iff n p.1).mpr ⟨α, h.1⟩,
        (hmem_box_iff n p.2).mpr ⟨β, h.2⟩⟩) _
    have hrSum_tendsto : Tendsto (fun n => ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), rSum n p) atTop
        (𝓝 (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          (box m ×ˢ box m).indicator (fun p => G p.1 p.2) p)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun p => (box m ×ˢ box m).indicator (fun _ => (φ 0).re) p) ?_ hdom_box ?_ ?_
      · intro n
        exact Finset.aestronglyMeasurable_fun_sum _ fun α _ =>
          Finset.aestronglyMeasurable_fun_sum _ fun β _ =>
            aestronglyMeasurable_const.indicator ((hcell_meas n α).prod (hcell_meas n β))
      · intro n
        refine ae_of_all _ fun p => ?_
        by_cases hp : p ∈ box m ×ˢ box m
        · obtain ⟨α, hα⟩ := (hmem_box_iff n p.1).mp hp.1
          obtain ⟨β, hβ⟩ := (hmem_box_iff n p.2).mp hp.2
          rw [hrSum_eval n hα hβ, Set.indicator_of_mem hp]; exact hG_bd _ _
        · rw [hrSum_zero n hp, norm_zero, Set.indicator_of_notMem hp]
      · refine ae_of_all _ fun p => ?_
        by_cases hp : p ∈ box m ×ˢ box m
        · rw [Set.indicator_of_mem hp]
          have hpt_seq : ∀ n, ∃ α β, p.1 ∈ cell n α ∧ p.2 ∈ cell n β ∧ rSum n p = G (pt n α) (pt n β) := by
            intro n
            obtain ⟨α, hα⟩ := (hmem_box_iff n p.1).mp hp.1
            obtain ⟨β, hβ⟩ := (hmem_box_iff n p.2).mp hp.2
            exact ⟨α, β, hα, hβ, hrSum_eval n hα hβ⟩
          choose α β hα hβ hrEq using hpt_seq
          have hstep0 : Tendsto step atTop (𝓝 0) := by
            dsimp only [step]
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have ht_pt (q : Fin 4 → ℝ) (γ : ∀ n, Fin 4 → Fin (n + 1)) (hγ : ∀ n, q ∈ cell n (γ n)) :
              Tendsto (fun n => pt n (γ n)) atTop (𝓝 q) := by
            rw [tendsto_pi_nhds]; intro μ
            rw [Metric.tendsto_nhds]; intro δ hδ
            filter_upwards [(Metric.tendsto_nhds.mp hstep0) δ hδ] with n hn
            rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos n)] at hn
            have hμ := hγ n μ trivial
            rw [Real.dist_eq, abs_lt]
            exact ⟨by dsimp [pt]; linarith [hμ.2], by dsimp [pt]; linarith [hμ.1]⟩
          exact ((hG_cont.tendsto (p.1, p.2)).comp
            ((ht_pt p.1 α hα).prodMk_nhds (ht_pt p.2 β hβ))).congr fun n => (hrEq n).symm
        · rw [Set.indicator_of_notMem hp]
          exact tendsto_const_nhds.congr fun n => (hrSum_zero n hp).symm
    exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hrSum_tendsto)
        (tendsto_const_nhds.congr fun n => (hrSum_nn n).1.symm),
      ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hrSum_tendsto) fun n =>
        (hrSum_nn n).2⟩
  have hbox_tendsto : Tendsto (fun m =>
      ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), (box m ×ˢ box m).indicator (fun p => G p.1 p.2) p)
      atTop (𝓝 (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ), G p.1 p.2)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖G p.1 p.2‖)
      (fun m => hG_int.aestronglyMeasurable.indicator ((hbox_meas m).prod (hbox_meas m)))
      hG_int.norm (fun m => ae_of_all _ fun p => by
        by_cases hp : p ∈ box m ×ˢ box m <;> simp [Set.indicator, hp])
      (ae_of_all _ fun p => ?_)
    obtain ⟨M, hM⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm => ?_
    have hp_mem : p ∈ box m ×ˢ box m := by
      have hle : max ‖p.1‖ ‖p.2‖ < ((m + 1 : ℕ) : ℝ) :=
        hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      refine ⟨fun μ _ => ?_, fun μ _ => ?_⟩
      · have h1 : |p.1 μ| ≤ ‖p.1‖ := norm_le_pi_norm p.1 μ
        exact ⟨by linarith [(abs_le.mp h1).1, le_max_left ‖p.1‖ ‖p.2‖],
               by linarith [(abs_le.mp h1).2, le_max_left ‖p.1‖ ‖p.2‖]⟩
      · have h2 : |p.2 μ| ≤ ‖p.2‖ := norm_le_pi_norm p.2 μ
        exact ⟨by linarith [(abs_le.mp h2).1, le_max_right ‖p.1‖ ‖p.2‖],
               by linarith [(abs_le.mp h2).2, le_max_right ‖p.1‖ ‖p.2‖]⟩
    exact Set.indicator_of_mem hp_mem _
  rw [hG_eq]
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hbox_tendsto)
      (tendsto_const_nhds.congr fun m => (hbox_nn m).1.symm),
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hbox_tendsto) fun m =>
      (hbox_nn m).2⟩

/-- For any continuous positive-definite function `φ` on `Euc4` and `ε > 0`, the Fourier
transform of `φ_ε(x) = exp(-ε‖x‖²) φ(x)` is real and nonnegative everywhere. -/
theorem fourier_mollified_nonneg {φ : Euc4 → ℂ} (hcont : Continuous φ)
    (hφ : IsPosDefEuc φ) {ε : ℝ} (hε : 0 < ε) (w : Euc4) :
    let φε : Euc4 → ℂ := fun x => ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) * φ x
    (𝓕 φε w).im = 0 ∧ 0 ≤ (𝓕 φε w).re := by
  intro φε
  let ψ : Euc4 → ℂ := fun y =>
    Complex.exp (-2 * Real.pi * I * (⟪y, w⟫ : ℂ)) * ((Real.exp (-2 * ε * ‖y‖ ^ 2) : ℝ) : ℂ)
  have hψ_norm : ∀ y, ‖ψ y‖ = Real.exp (-2 * ε * ‖y‖ ^ 2) := fun y => by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * (Real.pi : ℂ) * I * (⟪y, w⟫ : ℂ) = ((-2 * Real.pi * ⟪y, w⟫ : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hψ_bd : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
    rw [hψ_norm]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  have hF_int : Integrable (fun p : Euc4 × Euc4 => star (ψ p.1) * ψ p.2 * φ (p.2 - p.1)) := by
    have hdom : Integrable (fun p : Euc4 × Euc4 =>
        ((φ 0).re * Real.exp (-2 * ε * ‖p.1‖ ^ 2)) * Real.exp (-2 * ε * ‖p.2‖ ^ 2)) := by
      rw [Measure.volume_eq_prod]
      have h2' : Integrable (fun x : Euc4 => Real.exp (-2 * ε * ‖x‖ ^ 2)) := by
        simpa [neg_mul] using integrable_rexp_neg_mul_sq_euc (b := 2 * ε) (by positivity)
      exact (h2'.const_mul _).mul_prod h2'
    refine hdom.mono' (by dsimp only [ψ]; fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_star, hψ_norm, hψ_norm]
    have hnn : 0 ≤ Real.exp (-2 * ε * ‖p.1‖ ^ 2) * Real.exp (-2 * ε * ‖p.2‖ ^ 2) := by positivity
    nlinarith [isPosDefEuc_norm_le hφ (p.2 - p.1)]
  have hdbl := fourier_mollified_eq_double_integral hcont hφ hε w
  have hnn := double_integral_posDef_nonneg hcont (by dsimp only [ψ]; fun_prop) hφ hψ_bd hF_int
  rw [← hdbl] at hnn
  have hc_pos : 0 < (Real.pi / (4 * ε)) ^ 2 := by positivity
  rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hnn
  exact ⟨by nlinarith [hnn.1], by nlinarith [hnn.2]⟩

end
end EverythingIsALie.Spacetime.Wigner