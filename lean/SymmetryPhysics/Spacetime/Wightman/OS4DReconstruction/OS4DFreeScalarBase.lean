/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DWightmanBridge
import SymmetryPhysics.Spacetime.Wightman.FreeDiracAndOSBridge4D
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# 4D Euclidean Fourier Transform and 1D Lorentzian Propagator Identity

Provides the Euclidean harmonic analysis foundations used to construct the 4D free massive
Euclidean scalar Schwinger distributions:

1. **Exact 1D Lorentzian Fourier Transform (`lorentzian_fourier_1d`):**
   `(2 π)⁻¹ ∫ e^{i p₀ τ} / (p₀² + ω²) dp₀ = e^{-ω |τ|} / (2 ω)` for `ω > 0, τ ∈ ℝ`.
2. **4D Euclidean Fourier Transform (`euclidFourierCLE n`, `euclidFourier1`, `euclidFourier1CLE`):**
   Continuous linear equivalences on `SchwartzConfig n` and `TestFn4D`, with exact `ISO(4)`,
   permutation, conjugation, and `prodSchwartz` covariance.
3. **Rapid Decay Bound (`euclidFourier1_decay_seminorm`):**
   Uniform `((1 + ‖p‖²)⁴)⁻¹` decay controlled by a single fixed finite order `s : ℕ` of
   Schwartz seminorms on `TestFn4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal FourierTransform

noncomputable section

/-! ### Section 1: 1D Lorentzian Fourier Transform Identity -/

/-- Exact 1D Fourier integral of the Euclidean Lorentzian propagator:
`(2 π)⁻¹ ∫ e^{i p₀ τ} / (p₀² + ω²) dp₀ = e^{-ω |τ|} / (2 ω)` for `ω > 0` and `τ ∈ ℝ`. -/
theorem lorentzian_fourier_1d {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ p₀ : ℝ, Complex.exp (I * ((p₀ * τ : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ) =
      ((Real.exp (-ω * |τ|) / (2 * ω) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t => ((Real.exp (-ω * |t|) / (2 * ω) : ℝ) : ℂ)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_int_pos : IntegrableOn (fun t : ℝ => Real.exp (-ω * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (a := -ω) (by linarith) 0
  have hg_int : Integrable g volume := by
    have h_abs : Integrable (fun t : ℝ => Real.exp (-ω * |t|)) volume := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-ω * |t|)) (Set.Ioi 0) volume :=
        hg_int_pos.congr_fun (fun t ht => by
          rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (-ω * |t|)) (Set.Iic 0) volume := by
        have h := integrableOn_exp_mul_Iic (a := ω) hω 0
        exact h.congr_fun (fun t ht => by
          dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic
      have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
      rw [← integrableOn_univ, ← hu]
      exact h2.union h1
    refine (h_abs.div_const (2 * ω)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfour_g (ξ : ℝ) : 𝓕 g ξ = (((2 * Real.pi * ξ) ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [Real.fourier_eq]
    have hchar (x : ℝ) : Real.fourierChar (-⟪x, ξ⟫_ℝ) • g x =
        Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x := by
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have hinner : ⟪x, ξ⟫_ℝ = x * ξ := by simp [mul_comm]
      rw [hinner]; congr 2; push_cast; ring
    simp_rw [hchar]
    have hsplit : ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x =
        (∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x) +
        (∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x) := by
      have hint_all : Integrable (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x) volume :=
        hg_int.norm.mono'
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_all
      rw [Set.compl_Iic] at this
      exact this.symm
    rw [hsplit]
    have hIoi : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x =
        ((2 * ω : ℝ) : ℂ)⁻¹ * ((((ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I))⁻¹) := by
      have hcongr : Set.EqOn (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x)
          (fun x : ℝ => ((2 * ω : ℝ) : ℂ)⁻¹ * Complex.exp ((-((ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I)) * (x : ℂ)))
          (Set.Ioi 0) := fun x hx => by
        dsimp only [g]
        rw [abs_of_pos (Set.mem_Ioi.mp hx), Complex.ofReal_div, Complex.ofReal_exp, div_eq_mul_inv,
          mul_comm (Complex.exp _) (((2 * ω : ℝ) : ℂ)⁻¹), ← mul_assoc, mul_comm _ (((2 * ω : ℝ) : ℂ)⁻¹),
          mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_complex_Ioi (a := -((ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I)) (by simp [hω]) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div]
    have hIic : ∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x =
        ((2 * ω : ℝ) : ℂ)⁻¹ * ((((ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I))⁻¹) := by
      have hcongr : Set.EqOn (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I) * g x)
          (fun x : ℝ => ((2 * ω : ℝ) : ℂ)⁻¹ * Complex.exp ((((ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I)) * (x : ℂ)))
          (Set.Iic 0) := fun x hx => by
        dsimp only [g]
        rw [abs_of_nonpos (Set.mem_Iic.mp hx), Complex.ofReal_div, Complex.ofReal_exp, div_eq_mul_inv,
          mul_comm (Complex.exp _) (((2 * ω : ℝ) : ℂ)⁻¹), ← mul_assoc, mul_comm _ (((2 * ω : ℝ) : ℂ)⁻¹),
          mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
        integral_exp_mul_complex_Iic (a := (ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I) (by simp [hω]) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
    rw [hIic, hIoi, ← mul_add]
    have h1 : (ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have h2 : (ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    have hω_ne : ((2 * ω : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * ω ≠ 0 by positivity)
    have hprod : ((ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I) * ((ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I) =
        (((2 * Real.pi * ξ) ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -((2 * Real.pi * ξ : ℂ) ^ 2) * Complex.I_sq
    rw [inv_add_inv h1 h2, hprod, div_eq_mul_inv]
    have hsum : ((ω : ℂ) - (2 * Real.pi * ξ : ℝ) * I) + ((ω : ℂ) + (2 * Real.pi * ξ : ℝ) * I) =
        ((2 * ω : ℝ) : ℂ) := by push_cast; ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul]
  have hfour_int : Integrable (𝓕 g) volume := by
    rw [show 𝓕 g = fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹ from funext hfour_g]
    have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hsc : Integrable (fun ξ : ℝ => (1 + (2 * Real.pi / ω * ξ) ^ 2)⁻¹) volume :=
      hbase.comp_mul_left' (show 2 * Real.pi / ω ≠ 0 by positivity)
    have hcont_f : Continuous fun ξ : ℝ => (((2 * Real.pi * ξ) ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun ξ => by
        exact_mod_cast (show (2 * Real.pi * ξ) ^ 2 + ω ^ 2 ≠ 0 by positivity)
    refine (hsc.div_const (ω ^ 2)).mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine le_of_eq ?_
    have hω2 : ω ^ 2 ≠ 0 := by positivity
    field_simp [hω2]; ring
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hfour_int) τ
  rw [Real.fourierInv_eq] at hinv
  simp_rw [hfour_g] at hinv
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv_eq : ∫ ξ : ℝ, Real.fourierChar ⟪ξ, τ⟫_ℝ •
      (((2 * Real.pi * ξ) ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ p₀ : ℝ, Complex.exp (I * ((p₀ * τ : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
    have h1 := Measure.integral_comp_mul_left
      (fun p₀ : ℝ => Complex.exp (I * ((p₀ * τ : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))
      (a := 2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr hpi_pos), Complex.real_smul, Complex.ofReal_inv] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hinner : ⟪ξ, τ⟫_ℝ = ξ * τ := by simp [mul_comm]
    rw [hinner, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, div_eq_mul_inv]
    congr 2; push_cast; ring
  rw [← hinv_eq]; exact hinv

/-! ### Section 2: 4D Euclidean Fourier Transform CLE on `SchwartzConfig n` and `TestFn4D` -/

/-- 4D Euclidean Fourier transform `SchwartzConfig n ≃L[ℂ] SchwartzConfig n`, obtained by composing
`nPointMinkFourierPosCLE n` with the spatial sign flip `minkFlipConfigCLE n`. -/
def euclidFourierCLE (n : ℕ) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  (nPointMinkFourierPosCLE n).trans (schwartzCompCLE (minkFlipConfigCLE n))

lemma euclidFourierCLE_apply (n : ℕ) (Φ : SchwartzConfig n) (p : Fin n → Momentum) :
    euclidFourierCLE n Φ p =
      ∫ x : Fin n → Momentum,
        Φ x * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (x k) : ℝ) : ℂ)) := by
  have h1 : euclidFourierCLE n Φ p = nPointMinkFourierPos n Φ (minkFlipConfigCLE n p) := by
    simp [euclidFourierCLE, schwartzCompCLE, nPointMinkFourierPosCLE_apply]
  rw [h1]
  unfold nPointMinkFourierPos
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  congr 2
  rw [Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [minkDot, minkowskiBilin, minkFlipConfigCLE, etaDiag, euclidDot4D]

/-- Single-variable 4D Euclidean Fourier transform `f̂_E(p) = ∫ f(x) e^{i p · x} d⁴x`. -/
def euclidFourier1 (f : TestFn4D) (p : Momentum) : ℂ :=
  ∫ x : Momentum, f x * Complex.exp (I * (euclidDot4D p x : ℂ))

lemma euclidFourier1_eq_cle (f : TestFn4D) (p : Momentum) :
    euclidFourier1 f p = euclidFourierCLE 1 (prodSchwartz ![f]) (fun _ => p) := by
  rw [euclidFourierCLE_apply]
  let e : (Fin 1 → Momentum) ≃ᵐ Momentum := MeasurableEquiv.funUnique (Fin 1) Momentum
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum
  unfold euclidFourier1
  rw [← hmp.integral_comp' (g := fun x : Momentum => f x * Complex.exp (I * (euclidDot4D p x : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have he : e x = x 0 := rfl
  have hp : prodSchwartz ![f] x = f (x 0) := by
    change ∏ k : Fin 1, (![f] k) (x k) = f (x 0); simp
  rw [he, hp, Fin.sum_univ_one]

/-- Single-variable 4D Euclidean Fourier transform as a continuous linear equivalence `TestFn4D ≃L[ℂ] TestFn4D`. -/
def euclidFourier1CLE : TestFn4D ≃L[ℂ] TestFn4D :=
  let u : (Fin 1 → Momentum) ≃L[ℝ] Momentum := ContinuousLinearEquiv.funUnique (Fin 1) ℝ Momentum
  (schwartzCompCLE u).trans ((euclidFourierCLE 1).trans (schwartzCompCLE u.symm))

lemma euclidFourier1CLE_apply (f : TestFn4D) (p : Momentum) :
    euclidFourier1CLE f p = euclidFourier1 f p := by
  rw [euclidFourier1_eq_cle]
  change euclidFourierCLE 1 (schwartzCompCLE (ContinuousLinearEquiv.funUnique (Fin 1) ℝ Momentum) f)
    (fun _ => p) = euclidFourierCLE 1 (prodSchwartz ![f]) (fun _ => p)
  have harg : schwartzCompCLE (ContinuousLinearEquiv.funUnique (Fin 1) ℝ Momentum) f = prodSchwartz ![f] := by
    ext x
    change f (x 0) = ∏ k : Fin 1, (![f] k) (x k)
    simp
  rw [harg]

lemma euclidFourier1_continuous (f : TestFn4D) : Continuous (euclidFourier1 f) := by
  have h : euclidFourier1 f = fun p => euclidFourier1CLE f p :=
    funext fun p => (euclidFourier1CLE_apply f p).symm
  rw [h]; exact (euclidFourier1CLE f).continuous

lemma euclidFourier1_conj (f : TestFn4D) (p : Momentum) :
    euclidFourier1 (conjTestFn f) (-p) = star (euclidFourier1 f p) := by
  unfold euclidFourier1
  change _ = (starRingEnd ℂ) (∫ x : Momentum, f x * Complex.exp (I * (euclidDot4D p x : ℂ)))
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change star (f x) * _ = (starRingEnd ℂ) (f x * _)
  rw [map_mul]
  congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; unfold euclidDot4D; simp; ring

lemma euclidFourierCLE_prodSchwartz {n : ℕ} (f : Fin n → TestFn4D) (p : Fin n → Momentum) :
    euclidFourierCLE n (prodSchwartz f) p = ∏ k : Fin n, euclidFourier1 (f k) (p k) := by
  rw [euclidFourierCLE_apply]
  have hpt (x : Fin n → Momentum) :
      prodSchwartz f x * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (x k) : ℝ) : ℂ)) =
        ∏ k : Fin n, (f k (x k) * Complex.exp (I * (euclidDot4D (p k) (x k) : ℂ))) := by
    change (∏ k : Fin n, f k (x k)) * _ = _
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib]
  simp_rw [hpt]
  rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (k : Fin n) (x : Momentum) => f k x * Complex.exp (I * (euclidDot4D (p k) x : ℂ)))]
  rfl

lemma euclidFourierCLE_trans {n : ℕ} (a : Momentum) (Φ : SchwartzConfig n) (p : Fin n → Momentum) :
    euclidFourierCLE n (transConfigSchwartz n a Φ) p =
      Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) a : ℝ) : ℂ)) * euclidFourierCLE n Φ p := by
  rw [euclidFourierCLE_apply, euclidFourierCLE_apply, ← integral_const_mul]
  let e : (Fin n → Momentum) ≃ᵐ (Fin n → Momentum) := MeasurableEquiv.addRight (fun _ : Fin n => a)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_add_right volume (fun _ : Fin n => a)
  rw [← hmp.integral_comp' (g := fun x : Fin n → Momentum =>
    transConfigSchwartz n a Φ x * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (x k) : ℝ) : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hsub : (fun k : Fin n => (x k + a) - a) = x := funext fun k => add_sub_cancel_right _ _
  have hdot (k : Fin n) : euclidDot4D (p k) (e x k) = euclidDot4D (p k) (x k) + euclidDot4D (p k) a := by
    unfold euclidDot4D
    change p k 0 * (x k 0 + a 0) + p k 1 * (x k 1 + a 1) + p k 2 * (x k 2 + a 2) + p k 3 * (x k 3 + a 3) = _
    ring
  dsimp only
  change Φ (fun k => (x k + a) - a) * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (e x k) : ℝ) : ℂ)) = _
  rw [hsub]
  simp_rw [hdot, Finset.sum_add_distrib, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

lemma measurePreserving_so4CLE (R : SO4) : MeasurePreserving (so4CLE R) volume volume := by
  have hmeas : Measurable (so4CLE R) := (so4CLE R).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  have hdet : LinearMap.det (so4CLE R).toLinearEquiv.symm.toLinearMap = 1 := by
    have hmat : (so4CLE R).toLinearEquiv.symm.toLinearMap = Matrix.toLin' R.1ᵀ := rfl
    have hdetR : R.1.det = 1 := R.2.2
    rw [hmat, LinearMap.det_toLin', Matrix.det_transpose, hdetR]
  rw [Measure.map_apply hmeas hs]
  change volume ((so4CLE R).toLinearEquiv ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv, hdet, abs_one, ENNReal.ofReal_one, one_mul]

lemma measurePreserving_so4ConfigCLE (n : ℕ) (R : SO4) :
    MeasurePreserving (so4ConfigCLE n R) volume volume := by
  have hmeas : Measurable (so4ConfigCLE n R) := (so4ConfigCLE n R).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : so4ConfigCLE n R ⁻¹' Set.univ.pi s = Set.univ.pi fun k => so4CLE R ⁻¹' s k := by
    ext x; simp [so4ConfigCLE, so4CLE]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ => (measurePreserving_so4CLE R).measure_preimage (hs k).nullMeasurableSet

lemma euclidDot4D_so4 (R : SO4) (x y : Momentum) :
    euclidDot4D (R.1 *ᵥ x) (R.1 *ᵥ y) = euclidDot4D x y := by
  have hdot (u v : Momentum) : euclidDot4D u v = dotProduct u v := by
    unfold euclidDot4D dotProduct; rw [Fin.sum_univ_four]
  have hR : R.1ᵀ * R.1 = 1 := R.2.1.1
  rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hR, Matrix.one_mulVec]

lemma euclidNormSq4D_so4 (R : SO4) (x : Momentum) : euclidNormSq4D (R.1 *ᵥ x) = euclidNormSq4D x :=
  euclidDot4D_so4 R x x

lemma euclidFourierCLE_so4 {n : ℕ} (R : SO4) (Φ : SchwartzConfig n) (p : Fin n → Momentum) :
    euclidFourierCLE n (so4ConfigSchwartz n R Φ) p =
      euclidFourierCLE n Φ (fun k => R.1ᵀ *ᵥ p k) := by
  rw [euclidFourierCLE_apply, euclidFourierCLE_apply]
  let e : (Fin n → Momentum) ≃ᵐ (Fin n → Momentum) := (so4ConfigCLE n R).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_so4ConfigCLE n R
  rw [← hmp.integral_comp'
    (g := fun x : Fin n → Momentum =>
      so4ConfigSchwartz n R Φ x * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (x k) : ℝ) : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he (k : Fin n) : e x k = R.1 *ᵥ x k := rfl
  have hcancel : (fun k : Fin n => R.1ᵀ *ᵥ (e x k)) = x := funext fun k => (so4CLE R).left_inv (x k)
  have hdot (k : Fin n) : euclidDot4D (p k) (e x k) = euclidDot4D (R.1ᵀ *ᵥ p k) (x k) := by
    rw [he]
    have h1 := euclidDot4D_so4 R (R.1ᵀ *ᵥ p k) (x k)
    have h2 : R.1 *ᵥ (R.1ᵀ *ᵥ p k) = p k := (so4CLE R).right_inv (p k)
    rwa [h2] at h1
  change Φ (fun k => R.1ᵀ *ᵥ (e x k)) * _ = _
  rw [hcancel]
  simp_rw [hdot]

lemma measurePreserving_permConfigCLE (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permConfigCLE n σ) volume volume := by
  have hmeas : Measurable (permConfigCLE n σ) := (permConfigCLE n σ).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : permConfigCLE n σ ⁻¹' Set.univ.pi s = Set.univ.pi fun k => s (σ.symm k) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, permConfigCLE, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => by simpa using h (σ k)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun k => volume (s k)

lemma euclidFourierCLE_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Φ : SchwartzConfig n) (p : Fin n → Momentum) :
    euclidFourierCLE n (permConfigSchwartz n σ Φ) p =
      euclidFourierCLE n Φ (fun k => p (σ k)) := by
  rw [euclidFourierCLE_apply, euclidFourierCLE_apply]
  let e : (Fin n → Momentum) ≃ᵐ (Fin n → Momentum) :=
    (permConfigCLE n σ.symm).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_permConfigCLE n σ.symm
  rw [← hmp.integral_comp'
    (g := fun x : Fin n → Momentum =>
      permConfigSchwartz n σ Φ x * Complex.exp (I * ((∑ k : Fin n, euclidDot4D (p k) (x k) : ℝ) : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he (k : Fin n) : e x k = x (σ.symm k) := rfl
  change Φ (fun k => e x (σ k)) * _ = _
  have hcancel : (fun k : Fin n => e x (σ k)) = x := funext fun k => by rw [he]; simp
  rw [hcancel]; congr 3
  have hsum : ∑ k : Fin n, euclidDot4D (p k) (e x k) = ∑ k : Fin n, euclidDot4D (p (σ k)) (x k) := by
    simp_rw [he]
    calc ∑ k : Fin n, euclidDot4D (p k) (x (σ.symm k))
        = ∑ k : Fin n, euclidDot4D (p (σ (σ.symm k))) (x (σ.symm k)) :=
          Finset.sum_congr rfl fun k _ => by simp
      _ = ∑ k : Fin n, euclidDot4D (p (σ k)) (x k) :=
          Equiv.sum_comp σ.symm fun k => euclidDot4D (p (σ k)) (x k)
  rw [hsum]

/-! ### Section 3: Integrability and Rapid Decay Seminorm Bounds on `ℝ⁴` -/

lemma integrable_one_div_one_add_norm_sq_four :
    Integrable (fun p : Momentum => ((1 + ‖p‖ ^ 2) ^ 4 : ℝ)⁻¹) volume := by
  have h1d : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hprod : Integrable (fun p : Momentum => ∏ μ : Fin 4, (1 + (p μ) ^ 2)⁻¹) volume :=
    Integrable.fin_nat_prod (μ := fun _ : Fin 4 => (volume : Measure ℝ))
      (f := fun _ t => (1 + t ^ 2)⁻¹) (fun _ => h1d)
  have hcont : Continuous fun p : Momentum => ((1 + ‖p‖ ^ 2) ^ 4 : ℝ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p => by positivity
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle (μ : Fin 4) : (p μ) ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := norm_le_pi_norm p μ
    rw [Real.norm_eq_abs] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at hsq
  have hden : ∏ μ : Fin 4, (1 + (p μ) ^ 2) ≤ (1 + ‖p‖ ^ 2) ^ 4 := by
    calc ∏ μ : Fin 4, (1 + (p μ) ^ 2) ≤ ∏ _ : Fin 4, (1 + ‖p‖ ^ 2) :=
          Finset.prod_le_prod (fun μ _ => by positivity) fun μ _ => by linarith [hle μ]
      _ = (1 + ‖p‖ ^ 2) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun _ _ => by positivity) hden

lemma euclidFourier1_decay_seminorm :
    ∃ (C : ℝ) (s : ℕ), 0 ≤ C ∧ ∀ (f : TestFn4D) (p : Momentum),
      ‖euclidFourier1 f p‖ ≤
        C * (∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f) *
          ((1 + ‖p‖ ^ 2) ^ 4)⁻¹ := by
  have hws := schwartz_withSeminorms ℂ Momentum ℂ
  have hcont0 : Continuous ((SchwartzMap.seminorm ℂ 0 0).comp euclidFourier1CLE.toLinearMap) :=
    (hws.continuous_seminorm (0, 0)).comp euclidFourier1CLE.continuous
  have hcont8 : Continuous ((SchwartzMap.seminorm ℂ 8 0).comp euclidFourier1CLE.toLinearMap) :=
    (hws.continuous_seminorm (8, 0)).comp euclidFourier1CLE.continuous
  obtain ⟨S₀, C₀, -, hbd0⟩ := Seminorm.bound_of_continuous hws _ hcont0
  obtain ⟨S₈, C₈, -, hbd8⟩ := Seminorm.bound_of_continuous hws _ hcont8
  let S : Finset (ℕ × ℕ) := S₀ ∪ S₈
  let s : ℕ := S.sup fun q => max q.1 q.2
  refine ⟨16 * ((C₀ : ℝ) + (C₈ : ℝ)), s, by positivity, fun f p => ?_⟩
  have hsup_le (T : Finset (ℕ × ℕ)) (hTS : T ⊆ S) :
      (T.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f ≤
        ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f := by
    have hle_sum : ∀ U : Finset (ℕ × ℕ),
        (U.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f ≤
          ∑ q ∈ U, SchwartzMap.seminorm ℂ q.1 q.2 f := by
      classical
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
        exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
          (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
    refine (hle_sum T).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
      (fun r _ _ => apply_nonneg (SchwartzMap.seminorm ℂ r.1 r.2) f))
    have hle := Finset.le_sup (f := fun r : ℕ × ℕ => max r.1 r.2) (hTS hq)
    exact Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ((le_max_left _ _).trans hle),
      Finset.mem_Iic.mpr ((le_max_right _ _).trans hle)⟩
  have h0 : SchwartzMap.seminorm ℂ 0 0 (euclidFourier1CLE f) ≤
      (C₀ : ℝ) * ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f := by
    have h : SchwartzMap.seminorm ℂ 0 0 (euclidFourier1CLE f) ≤
        (C₀ : ℝ) * (S₀.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f := hbd0 f
    exact h.trans (mul_le_mul_of_nonneg_left (hsup_le S₀ Finset.subset_union_left) C₀.2)
  have h8 : SchwartzMap.seminorm ℂ 8 0 (euclidFourier1CLE f) ≤
      (C₈ : ℝ) * ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f := by
    have h : SchwartzMap.seminorm ℂ 8 0 (euclidFourier1CLE f) ≤
        (C₈ : ℝ) * (S₈.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f := hbd8 f
    exact h.trans (mul_le_mul_of_nonneg_left (hsup_le S₈ Finset.subset_union_right) C₈.2)
  have hpt0 : ‖euclidFourier1 f p‖ ≤ SchwartzMap.seminorm ℂ 0 0 (euclidFourier1CLE f) := by
    rw [← euclidFourier1CLE_apply]; simpa using SchwartzMap.le_seminorm ℂ 0 0 (euclidFourier1CLE f) p
  have hpt8 : ‖p‖ ^ 8 * ‖euclidFourier1 f p‖ ≤ SchwartzMap.seminorm ℂ 8 0 (euclidFourier1CLE f) := by
    rw [← euclidFourier1CLE_apply]
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 8 0 (euclidFourier1CLE f) p
  have hpoly : (1 + ‖p‖ ^ 2) ^ 4 ≤ 16 * (1 + ‖p‖ ^ 8) := by
    have hmax : 1 + ‖p‖ ^ 2 ≤ 2 * max 1 (‖p‖ ^ 2) := by
      have h1 : (1 : ℝ) ≤ max 1 (‖p‖ ^ 2) := le_max_left _ _
      have h2 : ‖p‖ ^ 2 ≤ max 1 (‖p‖ ^ 2) := le_max_right _ _
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hmax 4
    have hmax4 : (max (1 : ℝ) (‖p‖ ^ 2)) ^ 4 ≤ 1 + ‖p‖ ^ 8 := by
      rcases le_total 1 (‖p‖ ^ 2) with h | h
      · rw [max_eq_right h, ← pow_mul]; norm_num
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg p) 8]
    calc (1 + ‖p‖ ^ 2) ^ 4 ≤ (2 * max 1 (‖p‖ ^ 2)) ^ 4 := hpow
      _ = 16 * (max 1 (‖p‖ ^ 2)) ^ 4 := by ring
      _ ≤ 16 * (1 + ‖p‖ ^ 8) := by linarith
  have hden_pos : (0 : ℝ) < (1 + ‖p‖ ^ 2) ^ 4 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
  calc ‖euclidFourier1 f p‖ * (1 + ‖p‖ ^ 2) ^ 4
      ≤ ‖euclidFourier1 f p‖ * (16 * (1 + ‖p‖ ^ 8)) := by gcongr
    _ = 16 * (‖euclidFourier1 f p‖ + ‖p‖ ^ 8 * ‖euclidFourier1 f p‖) := by ring
    _ ≤ 16 * (SchwartzMap.seminorm ℂ 0 0 (euclidFourier1CLE f) +
          SchwartzMap.seminorm ℂ 8 0 (euclidFourier1CLE f)) := by linarith
    _ ≤ 16 * ((C₀ : ℝ) * (∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f) +
          (C₈ : ℝ) * (∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f)) := by linarith
    _ = 16 * ((C₀ : ℝ) + (C₈ : ℝ)) *
          ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f := by ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
