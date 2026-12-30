/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# 2D Gaussian Generating Function & Riesz-Kernel Positive-Definiteness via 2D Fourier Transform

Proves the exact 2D Gaussian–exponential generating function `integral_complex_gaussian_exp`, the
Gamma–Gaussian representation `riesz_kernel_gaussian_integral` of `‖z‖^{-2α}`, the exact 2D
Fourier identity `riesz_kernel_fourier_identity`
`∬ |z - w|^{-2(1 - σ)} f̄(z) g(w) dz dw = C(σ) ∫ |ξ|^{-2σ} (𝓕 f)̄(ξ) (𝓕 g)(ξ) dξ` (`0 < σ < 1`),
and strict positive-definiteness `riesz_kernel_pos_def` on `𝓢(ℂ, ℂ)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-! ### Section 3: 2D Gaussian Generating Function & Riesz-Kernel 2D Fourier Identity -/

/-- Exact 2D Gaussian–exponential generating function on `ℂ`:
`∫_ℂ exp(-2π i ⟪z, ξ⟫_ℝ) exp(w z) exp(-π t |z|²) dz = t⁻¹ exp(-i ξ w / t) exp(-π |ξ|² / t)`. -/
theorem integral_complex_gaussian_exp {t : ℝ} (ht : 0 < t) (w ξ : ℂ) :
    ∫ z : ℂ, Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (Complex.exp (w * z) * ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ)) ∂(volume : Measure ℂ) =
      ((t : ℂ)⁻¹) * Complex.exp (-I * ξ * w / (t : ℂ)) * ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm (volume.prod volume) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm
  let e : (Fin 2 → ℝ) ≃ᵐ ℂ := (MeasurableEquiv.finTwoArrow (α := ℝ)).trans Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e (volume : Measure (Fin 2 → ℝ)) (volume : Measure ℂ) :=
    hmp.comp (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  rw [← he.integral_comp e.measurableEmbedding]
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by simp [mul_pos Real.pi_pos ht]
  let c : Fin 2 → ℂ := ![w - 2 * Real.pi * I * (ξ.re : ℂ), I * w - 2 * Real.pi * I * (ξ.im : ℂ)]
  have hrew : (fun v : Fin 2 → ℝ => Complex.exp (((-2 * Real.pi * ⟪e v, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (Complex.exp (w * e v) * ((Real.exp (-Real.pi * t * ‖e v‖ ^ 2) : ℝ) : ℂ))) =
      fun v : Fin 2 → ℝ => Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ∑ i : Fin 2, (v i : ℂ) ^ 2 + ∑ i : Fin 2, c i * (v i : ℂ)) := by
    ext v; rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hev : e v = (v 0 : ℂ) + (v 1 : ℂ) * I := by apply Complex.ext <;> simp [e, MeasurableEquiv.finTwoArrow]
    have hre : (e v).re = v 0 := by rw [hev]; simp
    have him : (e v).im = v 1 := by rw [hev]; simp
    have hnorm : ‖e v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [real_inner_complex_eq, hre, him, hnorm, hev]
    simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
  rw [hrew, GaussianFourier.integral_cexp_neg_mul_sum_add (b := ((Real.pi * t : ℝ) : ℂ)) hb c]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfac : ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((Fintype.card (Fin 2) : ℂ) / 2) = (t : ℂ)⁻¹ := by
    rw [Fintype.card_fin, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one, Complex.ofReal_mul]; field_simp [hpi_ne, ht_ne]
  rw [hfac, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]; congr 2
  have hsum : ∑ i : Fin 2, c i ^ 2 = -4 * Real.pi * I * ξ * w - 4 * (Real.pi : ℂ) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]; simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set x : ℝ := ξ.re; set y : ℝ := ξ.im
    have hξ : ξ = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im ξ).symm
    have hξn : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
    rw [hξn, hξ]; linear_combination (w ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * Complex.I_sq
  rw [hsum, Complex.ofReal_mul]; push_cast; field_simp [hpi_ne, ht_ne]; ring

/-- Exact Gamma–Gaussian integral representation of the 2D Riesz kernel `‖z‖^{-2α}` (`α > 0, z ≠ 0`). -/
theorem riesz_kernel_gaussian_integral {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ (-2 * α) = (Real.pi ^ α / Real.Gamma α) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-Real.pi * t * ‖z‖ ^ 2) := by
  set c : ℝ := Real.pi * ‖z‖ ^ 2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have hsub : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (α - 1) =
      c ^ α * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-Real.pi * t * ‖z‖ ^ 2) := by
    have hch := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (α - 1)) 0 hc
    simp only [mul_zero] at hch
    have hsm : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * (c * t) ^ (α - 1) =
        c ^ (α - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-Real.pi * t * ‖z‖ ^ 2) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.mul_rpow hc.le (le_of_lt ht)]; dsimp only [c]; ring_nf
    rw [hsm, smul_eq_mul] at hch
    have h1 := congr_arg (c * ·) hch
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
    rw [← h1, show c * c ^ (α - 1) = c ^ α by
      calc c * c ^ (α - 1) = c ^ (1 : ℝ) * c ^ (α - 1) := by rw [Real.rpow_one]
        _ = c ^ (1 + (α - 1)) := (Real.rpow_add hc _ _).symm
        _ = c ^ α := by ring_nf]
  have hpow : c ^ α = Real.pi ^ α * ‖z‖ ^ (2 * α) := by
    dsimp only [c]; rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_mul (norm_nonneg z)]; norm_num
  rw [← Real.Gamma_eq_integral hα, hpow] at hsub
  have hΓ_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hz_ne : ‖z‖ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _).ne'
  rw [show ‖z‖ ^ (-2 * α) = (‖z‖ ^ (2 * α))⁻¹ by rw [← Real.rpow_neg (norm_nonneg z)]; ring_nf]
  field_simp [hΓ_ne, hz_ne]; rw [hsub]; ring_nf; congr 2; ext t; ring_nf

/-- Normalization constant `C(σ) = π^{1 - 2σ} Γ(σ) / Γ(1 - σ) > 0` for the 2D Riesz kernel. -/
def rieszConst (σ : ℝ) : ℝ := Real.pi ^ (1 - 2 * σ) * Real.Gamma σ / Real.Gamma (1 - σ)

lemma rieszConst_pos {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 < rieszConst σ :=
  div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hσ0))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hσ1))

private lemma integrable_real_gaussian_complex {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℂ => Real.exp (-c * ‖ξ‖ ^ 2)) volume := by
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (c : ℂ)) (by simpa using hc) 0 0).re
  refine h1.congr (ae_of_all _ fun ξ => ?_)
  change (Complex.exp (-(c : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : ℂ), ξ⟫_ℝ : ℂ))).re = Real.exp (-c * ‖ξ‖ ^ 2)
  rw [zero_mul, add_zero, show -(c : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-c * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integral_real_gaussian_pi {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℂ, Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) ∂volume = t⁻¹ := by
  have h1 := integral_complex_gaussian_exp ht 0 0
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one] at h1
  have hof : ∫ z : ℂ, ((Real.exp (-Real.pi * t * ‖z‖ ^ 2) : ℝ) : ℂ) ∂volume =
      ((∫ z : ℂ, Real.exp (-Real.pi * t * ‖z‖ ^ 2) ∂volume : ℝ) : ℂ) := integral_ofReal
  rw [hof] at h1
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_inv] using h1)

/-- **2D Gaussian Convolution Plancherel Identity:** For `t > 0` and `f, g ∈ 𝓢(ℂ, ℂ)`,
`∬ e^{-π t |z - w|²} f̄(z) g(w) dz dw = t⁻¹ ∫ e^{-π |ξ|² / t} (𝓕 f)̄(ξ) (𝓕 g)(ξ) dξ`. -/
lemma gaussian_conv_fourier_eq {t : ℝ} (ht : 0 < t) (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, ∫ w : ℂ, ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      ((t : ℂ)⁻¹) * ∫ ξ : ℂ, ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
  have hker (z w : ℂ) : ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) =
      ((t : ℂ)⁻¹) * ∫ ξ : ℂ, ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) * Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I)) ∂volume := by
    have h1 := integral_complex_gaussian_exp (inv_pos.mpr ht) 0 (w - z)
    simp only [zero_mul, Complex.exp_zero, one_mul, mul_zero, div_inv_eq_mul, Complex.ofReal_inv, inv_inv, mul_one] at h1
    rw [norm_sub_rev w z, show -Real.pi * ‖z - w‖ ^ 2 * t = -Real.pi * t * ‖z - w‖ ^ 2 by ring] at h1
    have h2 := congr_arg (fun x : ℂ => ((t : ℂ)⁻¹) * x) h1
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul] at h2
    rw [← h2]; congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
    rw [← Complex.exp_add, show -Real.pi * t⁻¹ * ‖ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 / t by ring,
      mul_comm (((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ))]
    congr 2; rw [inner_sub_right, real_inner_comm ξ w, real_inner_comm ξ z]; push_cast; ring
  have hgt_int : Integrable (fun ξ : ℂ => Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)) volume := by
    simpa only [show ∀ ξ : ℂ, -Real.pi * ‖ξ‖ ^ 2 / t = -(Real.pi / t) * ‖ξ‖ ^ 2 from fun _ => by ring] using
      integrable_real_gaussian_complex (div_pos Real.pi_pos ht)
  let F : ℂ × ℂ × ℂ → ℂ := fun p => ((Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t) : ℝ) : ℂ) *
      (Complex.exp (((2 * Real.pi * ⟪p.2.1, p.1⟫_ℝ : ℝ) : ℂ) * I) * star (f p.2.1)) *
      (Complex.exp (((-2 * Real.pi * ⟪p.2.2, p.1⟫_ℝ : ℝ) : ℂ) * I) * g p.2.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.prod volume)) := by
    have hc1 : Continuous fun p : ℂ × ℂ × ℂ => ((Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.comp continuous_fst |>.pow 2)).div_const t))
    have hc2 : Continuous fun p : ℂ × ℂ × ℂ => Complex.exp (((2 * Real.pi * ⟪p.2.1, p.1⟫_ℝ : ℝ) : ℂ) * I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_fst.comp continuous_snd).inner continuous_fst))).mul continuous_const)
    have hc3 : Continuous fun p : ℂ × ℂ × ℂ => Complex.exp (((-2 * Real.pi * ⟪p.2.2, p.1⟫_ℝ : ℝ) : ℂ) * I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_snd.comp continuous_snd).inner continuous_fst))).mul continuous_const)
    exact ((hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul (f.continuous.star.aestronglyMeasurable.comp_fst.comp_snd))).mul
      (hc3.aestronglyMeasurable.mul (g.continuous.aestronglyMeasurable.comp_snd.comp_snd)))
  have hF_int : Integrable F (volume.prod (volume.prod volume)) :=
    (hgt_int.mul_prod (f.integrable.norm.mul_prod g.integrable.norm)).mono' hF_meas (ae_of_all _ fun p => by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]; ring_nf; exact le_rfl)
  have hlhs : ∫ z : ℂ, ∫ w : ℂ, ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      ((t : ℂ)⁻¹) * ∫ ξ : ℂ, ∫ p : ℂ × ℂ, F (ξ, p) ∂(volume.prod volume) ∂volume := by
    rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int, integral_prod _ hF_int.integral_prod_right, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only; rw [hker z w, mul_assoc, mul_assoc, ← integral_mul_const]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); simp only [F]; ring
  rw [hlhs]; congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
  have hF_xi : Integrable (fun p : ℂ × ℂ => F (ξ, p)) (volume.prod volume) := by
    have h1 : Integrable (fun z : ℂ => Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) * star (f z)) volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp f.integrable).norm.mono'
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul f.continuous.star.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact le_rfl)
    have h2 : Integrable (fun w : ℂ => Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) * g w) volume :=
      g.integrable.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
        (ae_of_all _ fun w => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact ((h1.mul_prod h2).const_mul ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ)).congr (ae_of_all _ fun ⟨z, w⟩ => by simp only [F]; ring)
  rw [integral_prod _ hF_xi]
  have hstar_f : star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) = ∫ z : ℂ, Complex.exp (((2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * I) * star (f z) ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    rw [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring
  have hfg : ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ∫ w : ℂ, Complex.exp (((-2 * Real.pi * ⟪w, ξ⟫_ℝ : ℝ) : ℂ) * I) * g w ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]; congr 2; push_cast; ring
  simp only [F, mul_assoc, integral_const_mul, ← integral_mul_const, hstar_f, hfg]

private lemma integrableOn_rpow_Ioc_zero_one {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t : ℝ => t ^ a) (Set.Ioc 0 1) volume :=
  (intervalIntegral.intervalIntegrable_rpow' ha).1

private lemma integrableOn_Ioi_t_rpow_exp {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.exp (-c * t)) (Set.Ioi 0) volume := by
  have hG := Real.GammaIntegral_convergent hα
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ (α - 1)) (Set.Ioi 0) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => Real.exp (-u) * u ^ (α - 1)) (c := (0 : ℝ)) hc).mpr (by simpa [mul_zero] using hG)
  refine IntegrableOn.congr_fun (h1.const_mul (c ^ (1 - α))) (fun t ht => ?_) measurableSet_Ioi
  have hcc : c ^ (1 - α) * c ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hc, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  change c ^ (1 - α) * (Real.exp (-(c * t)) * (c * t) ^ (α - 1)) = t ^ (α - 1) * Real.exp (-c * t)
  rw [Real.mul_rpow hc.le (le_of_lt ht)]
  calc c ^ (1 - α) * (Real.exp (-(c * t)) * (c ^ (α - 1) * t ^ (α - 1)))
      = (c ^ (1 - α) * c ^ (α - 1)) * (t ^ (α - 1) * Real.exp (-c * t)) := by ring_nf
    _ = t ^ (α - 1) * Real.exp (-c * t) := by rw [hcc, one_mul]

private lemma integral_Ioi_inv_gaussian {σ : ℝ} (hσ : 0 < σ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) =
      (Real.Gamma σ / Real.pi ^ σ) * ‖ξ‖ ^ (-2 * σ) := by
  have hsub : ∫ t in Set.Ioi (0 : ℝ), t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-Real.pi * u * ‖ξ‖ ^ 2) := by
    have hbij : Set.BijOn Inv.inv (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      ⟨fun _ hx => Set.mem_Ioi.mpr (inv_pos.mpr hx), fun _ _ _ _ h => inv_injective h, fun y hy => ⟨y⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr hy), inv_inv y⟩⟩
    have h_img := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt) hbij.injOn
      (fun u : ℝ => u ^ (σ - 1) * Real.exp (-Real.pi * u * ‖ξ‖ ^ 2))
    rw [hbij.image_eq] at h_img; rw [h_img]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), smul_eq_mul, Real.inv_rpow ht0.le, ← mul_assoc,
      show (t ^ 2)⁻¹ * (t ^ (σ - 1))⁻¹ = t ^ (-σ - 1) by
        rw [← Real.rpow_neg ht0.le, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; ring]
    congr 2; ring
  rw [hsub, riesz_kernel_gaussian_integral hσ hξ]
  have hpi : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hG : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ).ne'
  field_simp [hpi, hG]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf

/-- **Riesz-Kernel 2D Fourier Identity (`0 < σ < 1`):** For every `f, g ∈ 𝓢(ℂ, ℂ)`,
`∬ |z - w|^{-2(1 - σ)} f̄(z) g(w) dz dw = C(σ) ∫ |ξ|^{-2σ} (𝓕 f)̄(ξ) (𝓕 g)(ξ) dξ`
where `C(σ) = π^{1 - 2σ} Γ(σ) / Γ(1 - σ) > 0`. -/
theorem riesz_kernel_fourier_identity {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, ∫ w : ℂ, ((‖z - w‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      ((rieszConst σ : ℝ) : ℂ) * ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * σ) : ℝ) : ℂ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
  have h1s : 0 < 1 - σ := sub_pos.mpr hσ1
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  obtain ⟨Mg, hMg0, hMg⟩ := schwartz_bounded_c g
  have hF_lhs_meas : AEStronglyMeasurable (fun p : ℝ × ℂ × ℂ =>
      ((p.1 ^ (-σ) * Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) * star (f p.2.1) * g p.2.2)
      (μt.prod (volume.prod volume)) := by
    have hm1 : Measurable fun p : ℝ × ℂ × ℂ => ((p.1 ^ (-σ) * Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_fst.pow_const (-σ)).mul
        (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).mul
          ((continuous_norm.comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))).measurable.pow_const 2))))
    exact (hm1.aestronglyMeasurable.mul (f.continuous.star.aestronglyMeasurable.comp_fst.comp_snd)).mul
      (g.continuous.aestronglyMeasurable.comp_snd.comp_snd)
  have hF_lhs_int : Integrable (fun p : ℝ × ℂ × ℂ =>
      ((p.1 ^ (-σ) * Real.exp (-Real.pi * p.1 * ‖p.2.1 - p.2.2‖ ^ 2) : ℝ) : ℂ) * star (f p.2.1) * g p.2.2)
      (μt.prod (volume.prod volume)) := by
    refine ⟨hF_lhs_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF_lhs_meas.enorm]
    -- Bound the inner `(z, w)` lintegral by `min(‖f‖₁ ‖g‖₁, Mg ‖f‖₁ t⁻¹)` times `t^{-σ}`:
    set If : ℝ := ∫ z : ℂ, ‖f z‖ ∂volume; set Ig : ℝ := ∫ w : ℂ, ‖g w‖ ∂volume
    have hIf : 0 ≤ If := integral_nonneg fun _ => norm_nonneg _
    have hIg : 0 ≤ Ig := integral_nonneg fun _ => norm_nonneg _
    have hinner_le (t : ℝ) (ht : 0 < t) :
        ∫⁻ p : ℂ × ℂ, ‖((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2‖ₑ ∂(volume.prod volume) ≤
          if t ≤ 1 then ENNReal.ofReal (t ^ (-σ) * (If * Ig)) else ENNReal.ofReal (t ^ (-σ - 1) * (If * Mg)) := by
      have hrew : ∀ p : ℂ × ℂ, ‖((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2‖ₑ =
          ENNReal.ofReal (t ^ (-σ)) * ENNReal.ofReal (Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) := fun p => by
        rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, norm_star,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]; congr 1; ring
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      split_ifs with ht1
      · calc ENNReal.ofReal (t ^ (-σ)) * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) ∂(volume.prod volume)
            ≤ ENNReal.ofReal (t ^ (-σ)) * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖f p.1‖ * ‖g p.2‖) ∂(volume.prod volume) :=
              mul_le_mul_right (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht.le) (sq_nonneg _))))) _
          _ = ENNReal.ofReal (t ^ (-σ)) * ENNReal.ofReal (If * Ig) := by
              congr 1; rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable.norm.mul_prod g.integrable.norm)
                (ae_of_all _ fun _ => by positivity)]; congr 1
              exact integral_prod_mul (fun z : ℂ => ‖f z‖) (fun w : ℂ => ‖g w‖)
          _ = ENNReal.ofReal (t ^ (-σ) * (If * Ig)) := (ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)).symm
      · have hgauss_w (z : ℂ) : ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖z - w‖ ^ 2)) ∂volume = ENNReal.ofReal t⁻¹ := by
          have hI : ∫ w : ℂ, Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) ∂volume = t⁻¹ := by
            have h2 : ∫ w : ℂ, Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) ∂volume = ∫ u : ℂ, Real.exp (-Real.pi * t * ‖u‖ ^ 2) ∂volume :=
              integral_sub_left_eq_self (fun u : ℂ => Real.exp (-Real.pi * t * ‖u‖ ^ 2)) volume z
            rw [h2, integral_real_gaussian_pi ht]
          rw [← hI]; exact (ofReal_integral_eq_lintegral_ofReal
            (by simpa [norm_sub_rev, neg_mul] using (integrable_real_gaussian_complex (mul_pos Real.pi_pos ht)).comp_sub_left z)
            (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
        have hstep : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) * (‖f p.1‖ * ‖g p.2‖)) ∂(volume.prod volume) ≤
            ENNReal.ofReal (t⁻¹ * (If * Mg)) := by
          calc _ ≤ ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖f p.1‖ * Mg) * ENNReal.ofReal (Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2)) ∂(volume.prod volume) := by
                refine lintegral_mono fun ⟨z, w⟩ => ?_
                rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by
                  have := mul_le_mul_of_nonneg_left (hMg w) (norm_nonneg (f z)); nlinarith [Real.exp_pos (-Real.pi * t * ‖z - w‖ ^ 2)])
            _ = ∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ * Mg) * (∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖z - w‖ ^ 2)) ∂volume) ∂volume := by
                rw [lintegral_prod _ (by fun_prop)]
                exact lintegral_congr fun z => lintegral_const_mul' (ENNReal.ofReal (‖f z‖ * Mg)) _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal t⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ * Mg) ∂volume := by
                simp_rw [hgauss_w, mul_comm _ (ENNReal.ofReal t⁻¹)]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal (t⁻¹ * (If * Mg)) := by
                rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable.norm.mul_const Mg) (ae_of_all _ fun _ => by positivity),
                  integral_mul_const, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
        calc ENNReal.ofReal (t ^ (-σ)) * _ ≤ ENNReal.ofReal (t ^ (-σ)) * ENNReal.ofReal (t⁻¹ * (If * Mg)) := by gcongr
          _ = ENNReal.ofReal (t ^ (-σ - 1) * (If * Mg)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]; congr 1
              rw [← mul_assoc, show t ^ (-σ) * t⁻¹ = t ^ (-σ - 1) by
                rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; ring_nf]
    have hbd_int : IntegrableOn (fun t : ℝ => if t ≤ 1 then t ^ (-σ) * (If * Ig) else t ^ (-σ - 1) * (If * Mg)) (Set.Ioi 0) volume := by
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      refine IntegrableOn.union
        (IntegrableOn.congr_fun ((integrableOn_rpow_Ioc_zero_one (a := -σ) (by linarith)).mul_const (If * Ig)) (fun t ht => by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -σ - 1 < -1 by linarith) zero_lt_one).mul_const (If * Mg))
          (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    calc ∫⁻ t : ℝ, _ ∂μt
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (if t ≤ 1 then t ^ (-σ) * (If * Ig) else t ^ (-σ - 1) * (If * Mg)) ∂μt := by
          refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have := hinner_le t ht; split_ifs at this ⊢ <;> exact this
      _ < ∞ := (hasFiniteIntegral_iff_ofReal (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht; split_ifs <;> exact mul_nonneg (Real.rpow_nonneg ht0.le _) (by positivity))).mp hbd_int.hasFiniteIntegral
  obtain ⟨Mff, hMff0, hMff⟩ := schwartz_bounded_c (𝓕 f)
  obtain ⟨Mfg, hMfg0, hMfg⟩ := schwartz_bounded_c (𝓕 g)
  have hF_rhs_meas : AEStronglyMeasurable (fun p : ℝ × ℂ =>
      ((p.1 ^ (-σ - 1) * Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) * star ((𝓕 f) p.2) * (𝓕 g) p.2)
      (μt.prod volume) := by
    have hm1 : Measurable fun p : ℝ × ℂ => ((p.1 ^ (-σ - 1) * Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_fst.pow_const (-σ - 1)).mul
        (Real.continuous_exp.measurable.comp ((measurable_const.mul ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).div measurable_fst)))
    exact (hm1.aestronglyMeasurable.mul (𝓕 f).continuous.star.aestronglyMeasurable.comp_snd).mul (𝓕 g).continuous.aestronglyMeasurable.comp_snd
  have hF_rhs_int : Integrable (fun p : ℝ × ℂ =>
      ((p.1 ^ (-σ - 1) * Real.exp (-Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) * star ((𝓕 f) p.2) * (𝓕 g) p.2)
      (μt.prod volume) := by
    refine ⟨hF_rhs_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF_rhs_meas.enorm]
    have hfg_int : Integrable (fun ξ : ℂ => ‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) volume :=
      ((𝓕 f).integrable.norm.mul_const Mfg).mono' ((𝓕 f).continuous.norm.aestronglyMeasurable.mul (𝓕 g).continuous.norm.aestronglyMeasurable)
        (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hMfg ξ) (norm_nonneg _))
    set Ifg : ℝ := ∫ ξ : ℂ, ‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖ ∂volume
    have hIfg : 0 ≤ Ifg := integral_nonneg fun _ => by positivity
    have hbd_int : IntegrableOn (fun t : ℝ => if t ≤ 1 then t ^ (-σ) * (Mff * Mfg) else t ^ (-σ - 1) * Ifg) (Set.Ioi 0) volume := by
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      refine IntegrableOn.union
        (IntegrableOn.congr_fun ((integrableOn_rpow_Ioc_zero_one (a := -σ) (by linarith)).mul_const (Mff * Mfg)) (fun t ht => by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -σ - 1 < -1 by linarith) zero_lt_one).mul_const Ifg)
          (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    calc ∫⁻ t : ℝ, _ ∂μt
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (if t ≤ 1 then t ^ (-σ) * (Mff * Mfg) else t ^ (-σ - 1) * Ifg) ∂μt := by
          refine lintegral_mono_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht
          have hrew : ∀ ξ : ℂ, ‖((t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star ((𝓕 f) ξ) * (𝓕 g) ξ‖ₑ =
              ENNReal.ofReal (t ^ (-σ - 1)) * ENNReal.ofReal (Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) * (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖)) := fun ξ => by
            rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, norm_star,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]; congr 1; ring
          simp_rw [hrew]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          split_ifs with ht1
          · have hgauss_xi : ∫⁻ ξ : ℂ, ENNReal.ofReal (Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)) ∂volume = ENNReal.ofReal t := by
              have hI' : ∫ ξ : ℂ, Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) ∂volume = t := by
                have h1 := integral_real_gaussian_pi (inv_pos.mpr ht0)
                rw [inv_inv] at h1
                simpa only [show ∀ ξ : ℂ, -Real.pi * t⁻¹ * ‖ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 / t from fun _ => by ring] using h1
              conv_rhs => rw [← hI']
              exact (ofReal_integral_eq_lintegral_ofReal
                (by simpa only [show ∀ ξ : ℂ, -Real.pi * ‖ξ‖ ^ 2 / t = -(Real.pi / t) * ‖ξ‖ ^ 2 from fun _ => by ring] using
                  integrable_real_gaussian_complex (div_pos Real.pi_pos ht0))
                (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
            calc ENNReal.ofReal (t ^ (-σ - 1)) * _
                ≤ ENNReal.ofReal (t ^ (-σ - 1)) * (ENNReal.ofReal (Mff * Mfg) * ∫⁻ ξ : ℂ, ENNReal.ofReal (Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t)) ∂volume) := by
                  gcongr; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun ξ => ?_
                  rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by
                    have := mul_le_mul (hMff ξ) (hMfg ξ) (norm_nonneg _) hMff0; nlinarith [Real.exp_pos (-Real.pi * ‖ξ‖ ^ 2 / t)])
              _ = ENNReal.ofReal (t ^ (-σ) * (Mff * Mfg)) := by
                  rw [hgauss_xi, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]; congr 1
                  rw [mul_comm (Mff * Mfg) t, ← mul_assoc, show t ^ (-σ - 1) * t = t ^ (-σ) by
                    calc t ^ (-σ - 1) * t = t ^ (-σ - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
                      _ = t ^ ((-σ - 1) + 1) := (Real.rpow_add ht0 _ _).symm
                      _ = t ^ (-σ) := by ring_nf]
          · calc ENNReal.ofReal (t ^ (-σ - 1)) * _
                ≤ ENNReal.ofReal (t ^ (-σ - 1)) * ∫⁻ ξ : ℂ, ENNReal.ofReal (‖(𝓕 f) ξ‖ * ‖(𝓕 g) ξ‖) ∂volume :=
                  mul_le_mul_right (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_le_one_iff.mpr
                    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) ht0.le)))) _
              _ = ENNReal.ofReal (t ^ (-σ - 1) * Ifg) := by
                  rw [← ofReal_integral_eq_lintegral_ofReal hfg_int (ae_of_all _ fun _ => by positivity),
                    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
      _ < ∞ := (hasFiniteIntegral_iff_ofReal (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht; split_ifs <;> exact mul_nonneg (Real.rpow_nonneg ht0.le _) (by positivity))).mp hbd_int.hasFiniteIntegral
  have hLHS_fub : ∫ z : ℂ, ∫ w : ℂ, ((‖z - w‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume =
      (((Real.pi ^ (1 - σ) / Real.Gamma (1 - σ) : ℝ) : ℂ)) *
        ∫ t : ℝ, ∫ p : ℂ × ℂ, ((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2 ∂(volume.prod volume) ∂μt := by
    have hdiag : (volume.prod volume : Measure (ℂ × ℂ)) {p : ℂ × ℂ | p.1 = p.2} = 0 := by
      have hm : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} := (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply hm]
      have hfn : (fun z : ℂ => volume (Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1 = p.2})) = fun _ => 0 := funext fun z => by
        rw [show Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {z} by ext w; simp [eq_comm], measure_singleton]
      rw [hfn, lintegral_zero]
    have hae_zw : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
        ((Real.pi ^ (1 - σ) / Real.Gamma (1 - σ) : ℝ) : ℂ) *
          (∫ t : ℝ, ((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2 ∂μt) =
        ((‖p.1 - p.2‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f p.1) * g p.2 := by
      filter_upwards [compl_mem_ae_iff.mpr hdiag] with ⟨z, w⟩ hzw
      have hne : z - w ≠ 0 := sub_ne_zero.mpr (by simpa using hzw)
      simp only [mul_assoc, integral_mul_const]
      have hof : ∫ t : ℝ, ((t ^ (-σ) * Real.exp (-Real.pi * (t * ‖z - w‖ ^ 2)) : ℝ) : ℂ) ∂μt =
          ((∫ t : ℝ, t ^ (-σ) * Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) ∂μt : ℝ) : ℂ) := by
        calc ∫ t : ℝ, ((t ^ (-σ) * Real.exp (-Real.pi * (t * ‖z - w‖ ^ 2)) : ℝ) : ℂ) ∂μt
            = ((∫ t : ℝ, t ^ (-σ) * Real.exp (-Real.pi * (t * ‖z - w‖ ^ 2)) ∂μt : ℝ) : ℂ) := integral_ofReal
          _ = ((∫ t : ℝ, t ^ (-σ) * Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) ∂μt : ℝ) : ℂ) := by
            congr 1; exact integral_congr_ae (ae_of_all _ fun t => by ring_nf)
      rw [← mul_assoc, hof, ← Complex.ofReal_mul]
      have h1 := riesz_kernel_gaussian_integral h1s hne
      rw [show (1 - σ) - 1 = -σ by ring] at h1; rw [← h1]
    have hint_p : Integrable (fun p : ℂ × ℂ => ((‖p.1 - p.2‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f p.1) * g p.2) (volume.prod volume) :=
      (hF_lhs_int.integral_prod_right.const_mul ((Real.pi ^ (1 - σ) / Real.Gamma (1 - σ) : ℝ) : ℂ)).congr hae_zw
    rw [← integral_prod _ hint_p, ← integral_congr_ae hae_zw, integral_const_mul, ← integral_prod_symm _ hF_lhs_int,
      integral_prod _ hF_lhs_int]
  have hRHS_fub : ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * σ) : ℝ) : ℂ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume =
      (((Real.pi ^ σ / Real.Gamma σ : ℝ) : ℂ)) *
        ∫ t : ℝ, ∫ ξ : ℂ, ((t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume ∂μt := by
    rw [← integral_prod _ hF_rhs_int, integral_prod_symm _ hF_rhs_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with ξ hξ
    have hξ0 : ξ ≠ 0 := by simpa using hξ
    simp only [mul_assoc, integral_mul_const]
    have hof : ∫ t : ℝ, ((t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) ∂μt =
        ((∫ t : ℝ, t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) ∂μt : ℝ) : ℂ) := integral_ofReal
    have hpi : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hG : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
    have hcoef : Real.pi ^ σ / Real.Gamma σ * (Real.Gamma σ / Real.pi ^ σ * ‖ξ‖ ^ (-2 * σ)) = ‖ξ‖ ^ (-2 * σ) := by
      field_simp [hpi, hG]
    rw [hof, ← mul_assoc ((Real.pi ^ σ / Real.Gamma σ : ℝ) : ℂ), ← Complex.ofReal_mul,
      integral_Ioi_inv_gaussian hσ0 hξ0, hcoef]
  have hmid : ∫ t : ℝ, ∫ p : ℂ × ℂ, ((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2 ∂(volume.prod volume) ∂μt =
      ∫ t : ℝ, ∫ ξ : ℂ, ((t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star ((𝓕 f) ξ) * (𝓕 g) ξ ∂volume ∂μt := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have h1 := gaussian_conv_fourier_eq ht0 f g
    have hint_t : Integrable (fun p : ℂ × ℂ => ((Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2) (volume.prod volume) :=
      (f.integrable.norm.mul_prod g.integrable.norm).mono'
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2)))).aestronglyMeasurable.mul
          f.continuous.star.aestronglyMeasurable.comp_fst).mul g.continuous.aestronglyMeasurable.comp_snd)
        (ae_of_all _ fun ⟨z, w⟩ => by
          rw [norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht0.le) (sq_nonneg _))))
    have hL : ∫ p : ℂ × ℂ, ((t ^ (-σ) * Real.exp (-Real.pi * t * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) * star (f p.1) * g p.2 ∂(volume.prod volume) =
        ((t ^ (-σ) : ℝ) : ℂ) * ∫ z : ℂ, ∫ w : ℂ, ((Real.exp (-Real.pi * t * ‖z - w‖ ^ 2) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume := by
      rw [← integral_prod _ hint_t, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ⟨z, w⟩ => ?_); push_cast; ring
    have hR : ∫ ξ : ℂ, ((t ^ (-σ - 1) * Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star ((𝓕 f) ξ) * (𝓕 g) ξ ∂volume =
        ((t ^ (-σ) : ℝ) : ℂ) * (((t : ℂ)⁻¹) * ∫ ξ : ℂ, ((Real.exp (-Real.pi * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) * star ((𝓕 f) ξ) * (𝓕 g) ξ ∂volume) := by
      rw [← mul_assoc, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have hpow : (t ^ (-σ - 1) : ℝ) = t ^ (-σ) * t⁻¹ := by rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; ring_nf
      rw [hpow]; push_cast; ring
    rw [hL, hR, h1]
  rw [hLHS_fub, hRHS_fub, hmid, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2; unfold rieszConst
  have hpi : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hG : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
  have hG1 : Real.Gamma (1 - σ) ≠ 0 := (Real.Gamma_pos_of_pos h1s).ne'
  have hpi_mul : Real.pi ^ (1 - 2 * σ) * Real.pi ^ σ = Real.pi ^ (1 - σ) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  field_simp [hpi, hG, hG1]
  rw [show 1 - σ * 2 = 1 - 2 * σ by ring, hpi_mul]

/-- Integrability of `‖ξ‖^{-2σ} ‖(𝓕 f) ξ‖²` on `ℂ` for `0 < σ < 1` and `f ∈ 𝓢(ℂ, ℂ)`. -/
lemma riesz_fourier_integrable {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun ξ : ℂ => ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2) volume := by
  have hnn : ∀ ξ : ℂ, 0 ≤ ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 :=
    fun ξ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  obtain ⟨M, hM0, hM⟩ := schwartz_bounded_c (𝓕 f)
  have hball_int : IntegrableOn (fun ξ : ℂ => ‖ξ‖ ^ (-2 * σ)) (Metric.closedBall (0 : ℂ) 1) volume := by
    have h_eq : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : ℂ) 1)),
        ENNReal.ofReal (‖ξ‖ ^ (-2 * σ)) =
          ENNReal.ofReal (Real.pi ^ σ / Real.Gamma σ) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) ∂volume := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      rw [riesz_kernel_gaussian_integral hσ0 hξ0,
        ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos hσ0).le)]
      congr 1
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) (Set.Ioi 0) volume :=
        IntegrableOn.congr_fun (integrableOn_Ioi_t_rpow_exp hσ0 (mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ0))))
          (fun t _ => by ring_nf) measurableSet_Ioi
      exact ofReal_integral_eq_lintegral_ofReal hint_t
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
    refine ⟨(continuous_norm.measurable.pow_const (-2 * σ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      lintegral_congr_ae h_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    set V₁ : ℝ := (volume (Metric.closedBall (0 : ℂ) 1)).toReal
    have hbd : IntegrableOn (fun t : ℝ => if t ≤ 1 then t ^ (σ - 1) * V₁ else t ^ (σ - 2)) (Set.Ioi 0) volume := by
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      refine IntegrableOn.union
        (IntegrableOn.congr_fun ((integrableOn_rpow_Ioc_zero_one (a := σ - 1) (by linarith)).mul_const V₁) (fun t ht => by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun (integrableOn_Ioi_rpow_of_lt (show σ - 2 < -1 by linarith) zero_lt_one)
          (fun t ht => by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ξ in Metric.closedBall (0 : ℂ) 1,
            ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) ∂volume ∂volume
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (if t ≤ 1 then t ^ (σ - 1) * V₁ else t ^ (σ - 2)) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht
          simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          split_ifs with ht1
          · rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]; gcongr
            calc ∫⁻ ξ in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) ∂volume
                ≤ ∫⁻ _ in Metric.closedBall (0 : ℂ) 1, (1 : ℝ≥0∞) ∂volume :=
                  lintegral_mono fun ξ => by
                    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by
                      have := mul_nonneg (mul_nonneg Real.pi_pos.le ht0.le) (sq_nonneg ‖ξ‖); linarith))
              _ = ENNReal.ofReal V₁ := by simp [V₁, ENNReal.ofReal_toReal (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne]
          · calc ENNReal.ofReal (t ^ (σ - 1)) * ∫⁻ ξ in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) ∂volume
                ≤ ENNReal.ofReal (t ^ (σ - 1)) * ∫⁻ ξ : ℂ, ENNReal.ofReal (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) ∂volume := by
                  gcongr; exact Measure.restrict_le_self
              _ = ENNReal.ofReal (t ^ (σ - 1)) * ENNReal.ofReal t⁻¹ := by
                  congr 1
                  rw [← integral_real_gaussian_pi ht0]; exact (ofReal_integral_eq_lintegral_ofReal
                    (by simpa only [neg_mul] using integrable_real_gaussian_complex (mul_pos Real.pi_pos ht0))
                    (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
              _ = ENNReal.ofReal (t ^ (σ - 2)) := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]; congr 1
                  rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; ring_nf
      _ < ∞ := (hasFiniteIntegral_iff_ofReal (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht; have hV : 0 ≤ V₁ := ENNReal.toReal_nonneg
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg ht0.le _) hV
          · exact Real.rpow_nonneg ht0.le _)).mp hbd.hasFiniteIntegral
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : ℂ) 1)]
  refine IntegrableOn.union ?_ ?_
  · exact (hball_int.mul_const (M ^ 2)).mono'
      ((continuous_norm.measurable.pow_const (-2 * σ)).aestronglyMeasurable.mul ((𝓕 f).continuous.norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (hnn ξ)]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM ξ) 2) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hff2 : Integrable (fun ξ : ℂ => ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2) volume :=
      ((𝓕 f).integrable.norm.mul_const M).mono' ((𝓕 f).continuous.norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_mul_of_nonneg_left (hM ξ) (norm_nonneg _))
    refine hff2.integrableOn.mono' ((continuous_norm.measurable.pow_const (-2 * σ)).aestronglyMeasurable.mul ((𝓕 f).continuous.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    have hgt1 : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    rw [Real.norm_of_nonneg (hnn ξ)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith))

/-- **Positive-Definiteness of the 2D Riesz Kernel (`0 < σ < 1`) via 2D Fourier Transform:**
For every `f ∈ 𝓢(ℂ, ℂ)`, `0 ≤ Re ∬ |z - w|^{-2(1 - σ)} f̄(z) f(w) dz dw`, with strict positivity
whenever `f ≠ 0`. -/
theorem riesz_kernel_pos_def {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : 𝓢(ℂ, ℂ)) :
    0 ≤ (∫ z : ℂ, ∫ w : ℂ, ((‖z - w‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f z) * f w ∂volume ∂volume).re ∧
    (f ≠ 0 → 0 < (∫ z : ℂ, ∫ w : ℂ, ((‖z - w‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f z) * f w ∂volume ∂volume).re) := by
  rw [riesz_kernel_fourier_identity hσ0 hσ1 f f]
  have hintegrand (ξ : ℂ) : ((‖ξ‖ ^ (-2 * σ) : ℝ) : ℂ) * star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
      ((‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hintegrand]
  have hof : ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) ∂volume =
      ((∫ ξ : ℂ, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume : ℝ) : ℂ) := integral_ofReal
  rw [hof, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnn : ∀ ξ : ℂ, 0 ≤ ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 := fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  refine ⟨mul_nonneg (rieszConst_pos hσ0 hσ1).le (integral_nonneg hnn), fun hf => mul_pos (rieszConst_pos hσ0 hσ1) ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : ℂ, ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ₀ ≠ 0 := Function.ne_iff.mp fun h0 => hf (by
    have h1 : (𝓕 f) = 0 := DFunLike.ext' h0; simpa using congr_arg 𝓕⁻ h1)
  obtain ⟨ξ₁, hξ₁_ne0, hξ₁_val⟩ : ∃ ξ₁ : ℂ, ξ₁ ≠ 0 ∧ ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ₁ ≠ 0 := by
    by_cases h0 : ξ₀ = 0
    · subst h0; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage (𝓕 f).continuous) 0 hξ₀
      exact ⟨((δ / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (half_pos hδ).ne',
        hball (by simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)⟩
    · exact ⟨ξ₀, h0, hξ₀⟩
  set c_val : ℝ := ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ₁‖ / 2
  have hc_val : 0 < c_val := half_pos (norm_pos_iff.mpr hξ₁_val)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (𝓕 f).continuous.norm.continuousAt c_val hc_val
  set r : ℝ := min δ (‖ξ₁‖ / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (half_pos (norm_pos_iff.mpr hξ₁_ne0))
  set B : Set ℂ := Metric.ball ξ₁ r
  have hB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos (Metric.measure_ball_pos volume ξ₁ hr_pos).ne' measure_ball_lt_top.ne
  have hlower : ∀ ξ ∈ B, (2 * ‖ξ₁‖) ^ (-2 * σ) * c_val ^ 2 ≤ ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 := fun ξ hξ => by
    have hdist : dist ξ ξ₁ < r := hξ
    have h2 : ‖ξ - ξ₁‖ < ‖ξ₁‖ / 2 := (dist_eq_norm ξ ξ₁ ▸ hdist).trans_le (min_le_right _ _)
    have hnorm_le : ‖ξ‖ ≤ 2 * ‖ξ₁‖ := by linarith [norm_sub_norm_le ξ ξ₁, norm_nonneg ξ₁]
    have hnorm_pos : 0 < ‖ξ‖ := by linarith [norm_sub_norm_le ξ₁ ξ, norm_sub_rev ξ ξ₁]
    have hff_ge : c_val ≤ ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ := by
      have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_ball (hdist.trans_le (min_le_left _ _)))).1; dsimp only [c_val] at h1 ⊢; linarith
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith))
      (pow_le_pow_left₀ hc_val.le hff_ge 2) (sq_nonneg _) (Real.rpow_nonneg hnorm_pos.le _)
  have hint := riesz_fourier_integrable hσ0 hσ1 f
  have hset_ge : (2 * ‖ξ₁‖) ^ (-2 * σ) * c_val ^ 2 * (volume B).toReal ≤ ∫ ξ in B, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume := by
    calc (2 * ‖ξ₁‖) ^ (-2 * σ) * c_val ^ 2 * (volume B).toReal = ∫ _ in B, ((2 * ‖ξ₁‖) ^ (-2 * σ) * c_val ^ 2) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ ξ in B, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hint.integrableOn Metric.isOpen_ball.measurableSet hlower
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos (norm_pos_iff.mpr hξ₁_ne0)) _) (sq_pos_of_pos hc_val)) hB_pos).trans_le
    (hset_ge.trans (setIntegral_le_integral hint (ae_of_all _ hnn)))

end
end SymmetryPhysics.Spacetime.Wigner
