/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarDist

/-!
# OS Laplace–Fourier Factorization and 2-Point `schwinger4D` Coordinate Match

Connects the 4D free massive Euclidean momentum-space propagator `euclidProp2 hm` on reflected
positive-time test functions `(thetaTestFn f.1, g.1)` (`f, g : PosTestFn4D`) to:

1. **OS Laplace–Fourier Factorization (`euclidProp2_theta_eq_laplace`):**
   `euclidProp2 hm (thetaTestFn f.1) g.1 = ∫ p⃗, star (osLaplaceFourier hm f p⃗) * osLaplaceFourier hm g p⃗ ∂(onShellMeasure m)`,
   proved via `lorentzian_fourier_1d` and Fubini on `ℝ × ℝ³`, establishing immediate positive
   semidefiniteness of the time-reflected covariance matrix `B`.
2. **Coordinate-Space `schwinger4D` Integral Identity (`euclidProp2_theta_eq_schwinger4D`):**
   `euclidProp2 hm (thetaTestFn f.1) g.1 = ∫ (x, y), thetaTestFn f.1 x * g.1 y * schwinger4D hm (y 0 - x 0) (y⃗ - x⃗)`,
   proved via cubic boundary vanishing of `PosTestFn4D` at `y⁰ = 0⁺` and Tonelli/Fubini.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

/-! ### Section 1: Splitting `ℝ⁴ ≃ ℝ × ℝ³` and OS Laplace–Fourier Transform -/

/-- Measure-preserving split of 4-momentum/spacetime `ℝ⁴ ≃ᵐ ℝ × ℝ³`. -/
def split4DMeasEquiv : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) where
  toFun p := (p 0, fun i => p i.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv p := by ext μ; fin_cases μ <;> rfl
  right_inv q := Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ)
  measurable_invFun := measurable_pi_lambda _ fun μ => by
    fin_cases μ
    · exact measurable_fst
    · exact (measurable_pi_apply 0).comp measurable_snd
    · exact (measurable_pi_apply 1).comp measurable_snd
    · exact (measurable_pi_apply 2).comp measurable_snd

lemma measurePreserving_split4D :
    MeasurePreserving split4DMeasEquiv (volume : Measure Momentum)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) := by
  have hinv_mp : MeasurePreserving split4DMeasEquiv.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) (volume : Measure Momentum) := by
    refine ⟨split4DMeasEquiv.symm.measurable, ?_⟩
    rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply split4DMeasEquiv.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : split4DMeasEquiv.symm ⁻¹' Set.univ.pi s =
        s 0 ×ˢ Set.univ.pi fun i : Fin 3 => s i.succ := by
      ext ⟨t, v⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, split4DMeasEquiv,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨h0, hv⟩ μ => by
        refine Fin.cases h0 hv μ⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    exact (Fin.prod_univ_succ fun i : Fin 4 => volume (s i)).symm
  exact hinv_mp.symm split4DMeasEquiv.symm

lemma measurePreserving_timeReflect4D :
    MeasurePreserving timeReflectCLE.toHomeomorph.toMeasurableEquiv (volume : Measure Momentum) volume := by
  have hmeas : Measurable timeReflectCLE := timeReflectCLE.continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  have hdet : LinearMap.det timeReflectCLE.toLinearEquiv.symm.toLinearMap = -1 := by
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
    have hmat : timeReflectCLE.toLinearEquiv.symm.toLinearMap = Matrix.toLin' M := by
      ext x μ; fin_cases μ <;> simp [timeReflectCLE, timeReflect4D, M, Matrix.mulVec_diagonal]
    rw [hmat, LinearMap.det_toLin', Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  change (Measure.map timeReflectCLE volume) s = volume s
  rw [Measure.map_apply hmeas hs]
  change volume (timeReflectCLE.toLinearEquiv ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv, hdet, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

/-- OS Laplace–Fourier transform of a positive-time test function `f : PosTestFn4D`:
`(L_m f)(p⃗) = ∫_{ℝ⁴} f(x⁰, x⃗) e^{-ω_m(p⃗) x⁰} e^{-i p⃗ · x⃗} d⁴x`. -/
def osLaplaceFourier {m : ℝ} (_hm : 0 < m) (f : PosTestFn4D) (p : Fin 3 → ℝ) : ℂ :=
  ∫ x : Momentum, f.1 x *
    ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
    Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ))

lemma integrable_osLaplaceFourier_integrand {m : ℝ} (hm : 0 < m) (f : PosTestFn4D) (p : Fin 3 → ℝ) :
    Integrable (fun x : Momentum => f.1 x *
      ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
      Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ))) volume := by
  have hcont : Continuous fun x : Momentum => f.1 x *
      ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
      Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)) := by
    have hf := f.1.continuous
    fun_prop
  refine f.1.integrable.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x 0 ≤ 0
  · rw [f.2 x hx]; simp
  · push Not at hx
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ) =
        ((-(p 0 * x 1 + p 1 * x 2 + p 2 * x 3) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hω : 0 < omegaMass m p := massShellEnergy_pos hm p
    have hexp : Real.exp (-omegaMass m p * x 0) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_right (norm_nonneg _) hexp

private lemma euclidNormSq4D_cons (p₀ : ℝ) (p : Fin 3 → ℝ) (m : ℝ) :
    euclidNormSq4D (Fin.cons p₀ p) + m ^ 2 = p₀ ^ 2 + (omegaMass m p) ^ 2 := by
  unfold euclidNormSq4D euclidDot4D omegaMass massShellEnergy
  have hnn : 0 ≤ m ^ 2 + ∑ i : Fin 3, (p i) ^ 2 :=
    add_nonneg (sq_nonneg m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hnn, Fin.sum_univ_three]
  change p₀ * p₀ + p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + m ^ 2 = _
  ring

/-- Inner `p₀`-integral evaluation for `euclidProp2 hm (thetaTestFn f.1) g.1`. -/
private lemma euclidProp2_theta_inner_p0 {m : ℝ} (hm : 0 < m) (f g : PosTestFn4D) (p : Fin 3 → ℝ) :
    (∫ p₀ : ℝ,
      euclidFourier1 (thetaTestFn f.1) (Fin.cons p₀ p) *
      euclidFourier1 g.1 (-Fin.cons p₀ p) *
      (euclidPropWeight m (Fin.cons p₀ p) : ℂ)) =
    (invEnergyDensity m p : ℂ) * (star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p) := by
  let ω := omegaMass m p
  have hω : 0 < ω := massShellEnergy_pos hm p
  have hrew (p₀ : ℝ) :
      euclidFourier1 (thetaTestFn f.1) (Fin.cons p₀ p) * euclidFourier1 g.1 (-Fin.cons p₀ p) *
        (euclidPropWeight m (Fin.cons p₀ p) : ℂ) =
      ∫ xy : Momentum × Momentum,
        thetaTestFn f.1 xy.1 * g.1 xy.2 *
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))) := by
    unfold euclidFourier1
    rw [← MeasureTheory.integral_prod_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only
    have hdot1 : euclidDot4D (Fin.cons p₀ p) xy.1 =
        p₀ * xy.1 0 + p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 := by
      unfold euclidDot4D; rfl
    have hdot2 : euclidDot4D (-Fin.cons p₀ p) xy.2 =
        -(p₀ * xy.2 0 + p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3) := by
      unfold euclidDot4D
      change -p₀ * xy.2 0 + -p 0 * xy.2 1 + -p 1 * xy.2 2 + -p 2 * xy.2 3 = _
      ring
    have hw : (euclidPropWeight m (Fin.cons p₀ p) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹) := by
      unfold euclidPropWeight
      rw [euclidNormSq4D_cons, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
    rw [hdot1, hdot2, hw, div_eq_mul_inv]
    have hexp : Complex.exp (I * ((p₀ * xy.1 0 + p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 : ℝ) : ℂ)) *
        Complex.exp (I * ((-(p₀ * xy.2 0 + p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3) : ℝ) : ℂ)) =
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc thetaTestFn f.1 xy.1 * Complex.exp (I * ((p₀ * xy.1 0 + p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 : ℝ) : ℂ)) *
            (g.1 xy.2 * Complex.exp (I * ((-(p₀ * xy.2 0 + p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3) : ℝ) : ℂ))) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹))
        = thetaTestFn f.1 xy.1 * g.1 xy.2 *
            (Complex.exp (I * ((p₀ * xy.1 0 + p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 : ℝ) : ℂ)) *
             Complex.exp (I * ((-(p₀ * xy.2 0 + p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3) : ℝ) : ℂ))) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹)) := by ring
      _ = thetaTestFn f.1 xy.1 * g.1 xy.2 *
            (Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
              Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ))) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹)) := by rw [hexp]
      _ = _ := by ring
  simp_rw [hrew]
  have hlor_int : Integrable (fun p₀ : ℝ => (2 * Real.pi)⁻¹ * (p₀ ^ 2 + ω ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun p₀ : ℝ => (1 + (p₀ / ω) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_div hω.ne'
    have h2 := (h1.div_const (ω ^ 2)).const_mul (2 * Real.pi)⁻¹
    refine h2.congr (ae_of_all _ fun p₀ => ?_)
    have hω2 : ω ^ 2 ≠ 0 := by positivity
    field_simp [hω2]; ring
  have hxy_int : Integrable (fun xy : Momentum × Momentum => ‖thetaTestFn f.1 xy.1‖ * ‖g.1 xy.2‖) volume :=
    (thetaTestFn f.1).integrable.norm.mul_prod g.1.integrable.norm
  have hjoint : Integrable (Function.uncurry fun (p₀ : ℝ) (xy : Momentum × Momentum) =>
      thetaTestFn f.1 xy.1 * g.1 xy.2 *
      Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))))
      (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun (p₀ : ℝ) (xy : Momentum × Momentum) =>
        thetaTestFn f.1 xy.1 * g.1 xy.2 *
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)))) := by
      have hf := (thetaTestFn f.1).continuous
      have hg := g.1.continuous
      have hden : Continuous fun q : ℝ × (Momentum × Momentum) => (((q.1 ^ 2 + ω ^ 2 : ℝ) : ℂ))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun q => by
          exact_mod_cast (show q.1 ^ 2 + ω ^ 2 ≠ 0 by positivity)
      simp only [Function.uncurry_def, div_eq_mul_inv]
      fun_prop
    refine (hlor_int.mul_prod hxy_int).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨p₀, xy⟩ => ?_)
    dsimp only [Function.uncurry_def]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    simp only [mul_one, one_div]; ring_nf; exact le_rfl
  rw [MeasureTheory.integral_integral_swap hjoint]
  have hinner (xy : Momentum × Momentum) :
      (∫ p₀ : ℝ,
        thetaTestFn f.1 xy.1 * g.1 xy.2 *
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)))) =
      (invEnergyDensity m p : ℂ) *
      ((thetaTestFn f.1 xy.1 * ((Real.exp (-ω * (-xy.1 0)) : ℝ) : ℂ) *
          Complex.exp (I * ((p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 : ℝ) : ℂ))) *
        (g.1 xy.2 * ((Real.exp (-ω * xy.2 0) : ℝ) : ℂ) *
          Complex.exp (-I * ((p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3 : ℝ) : ℂ)))) := by
    rw [integral_const_mul, integral_const_mul, lorentzian_fourier_1d hω (xy.1 0 - xy.2 0)]
    by_cases hx : 0 ≤ xy.1 0
    · have h0 : thetaTestFn f.1 xy.1 = 0 := by
        rw [thetaTestFn_apply, f.2 (timeReflect4D xy.1) (by simp [timeReflect4D]; linarith), star_zero]
      simp [h0]
    · by_cases hy : xy.2 0 ≤ 0
      · simp [g.2 xy.2 hy]
      · push Not at hx hy
        have habs : |xy.1 0 - xy.2 0| = (-xy.1 0) + xy.2 0 := by
          rw [abs_of_neg (by linarith)]; ring
        rw [habs, mul_add, Real.exp_add, invEnergyDensity, div_eq_mul_inv, Complex.ofReal_mul,
          Complex.ofReal_mul, Complex.ofReal_inv]
        have hexp : Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) + p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) =
            Complex.exp (I * ((p 0 * xy.1 1 + p 1 * xy.1 2 + p 2 * xy.1 3 : ℝ) : ℂ)) *
            Complex.exp (-I * ((p 0 * xy.2 1 + p 1 * xy.2 2 + p 2 * xy.2 3 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; unfold ω omegaMass; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, show (volume : Measure (Momentum × Momentum)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_mul
      (f := fun x : Momentum => thetaTestFn f.1 x * ((Real.exp (-ω * (-x 0)) : ℝ) : ℂ) *
        Complex.exp (I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)))
      (g := fun y : Momentum => g.1 y * ((Real.exp (-ω * y 0) : ℝ) : ℂ) *
        Complex.exp (-I * ((p 0 * y 1 + p 1 * y 2 + p 2 * y 3 : ℝ) : ℂ)))]
  congr 1; congr 1
  unfold osLaplaceFourier
  change _ = (starRingEnd ℂ) (∫ x : Momentum, _)
  rw [← integral_conj, ← measurePreserving_timeReflect4D.integral_comp'
    (g := fun x : Momentum => thetaTestFn f.1 x * ((Real.exp (-ω * (-x 0)) : ℝ) : ℂ) *
      Complex.exp (I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  change thetaTestFn f.1 (timeReflect4D x) * ((Real.exp (-ω * (-(timeReflect4D x) 0)) : ℝ) : ℂ) *
      Complex.exp (I * ((p 0 * (timeReflect4D x) 1 + p 1 * (timeReflect4D x) 2 + p 2 * (timeReflect4D x) 3 : ℝ) : ℂ)) =
    (starRingEnd ℂ) (f.1 x * ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
      Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)))
  rw [thetaTestFn_apply, timeReflect4D_invol, map_mul, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  simp [timeReflect4D, ω]

/-- Integrability of `p⃗ ↦ star (osLaplaceFourier hm f p⃗) * osLaplaceFourier hm g p⃗` wrt `onShellMeasure m`. -/
lemma integrable_osLaplaceFourier_mul {m : ℝ} (hm : 0 < m) (f g : PosTestFn4D) :
    Integrable (fun p : Fin 3 → ℝ => star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p)
      (onShellMeasure m) := by
  have hint4 := integrable_euclidProp2_integrand hm (thetaTestFn f.1) g.1
  have hint_prod : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
      euclidFourier1 (thetaTestFn f.1) (Fin.cons q.1 q.2) *
      euclidFourier1 g.1 (-Fin.cons q.1 q.2) *
      (euclidPropWeight m (Fin.cons q.1 q.2) : ℂ)) (volume.prod volume) := by
    have hcomp := (measurePreserving_split4D.symm split4DMeasEquiv).integrable_comp_emb
      split4DMeasEquiv.symm.measurableEmbedding |>.mpr hint4
    exact hcomp
  have hint3 := hint_prod.integral_prod_right
  have hcongr : (fun p : Fin 3 → ℝ =>
      ∫ p₀ : ℝ, euclidFourier1 (thetaTestFn f.1) (Fin.cons p₀ p) *
        euclidFourier1 g.1 (-Fin.cons p₀ p) * (euclidPropWeight m (Fin.cons p₀ p) : ℂ)) =
      fun p : Fin 3 → ℝ => (invEnergyDensity m p : ℂ) *
        (star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p) :=
    funext fun p => euclidProp2_theta_inner_p0 hm f g p
  rw [hcongr] at hint3
  rw [onShellMeasure, lorentzInvMeasure]
  have hnn : (fun p : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m p)) =
      fun p => ((Real.toNNReal (invEnergyDensity m p) : ℝ≥0) : ℝ≥0∞) := by
    ext p; simp [ENNReal.ofReal]
  rw [hnn, integrable_withDensity_iff_integrable_smul
    (continuous_invEnergyDensity hm).measurable.real_toNNReal]
  refine hint3.congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (invEnergyDensity_pos hm p).le]

/-- **OS Laplace–Fourier Factorization Theorem:**
For all positive-time test functions `f, g : PosTestFn4D`,
`euclidProp2 hm (thetaTestFn f.1) g.1 = ∫ p⃗, star (osLaplaceFourier hm f p⃗) * osLaplaceFourier hm g p⃗ ∂(onShellMeasure m)`. -/
theorem euclidProp2_theta_eq_laplace {m : ℝ} (hm : 0 < m) (f g : PosTestFn4D) :
    euclidProp2 hm (thetaTestFn f.1) g.1 =
      ∫ p : Fin 3 → ℝ,
        star (osLaplaceFourier hm f p) * osLaplaceFourier hm g p ∂(onShellMeasure m) := by
  unfold euclidProp2
  have hmp_symm := measurePreserving_split4D.symm split4DMeasEquiv
  rw [← hmp_symm.integral_comp'
    (g := fun p : Momentum =>
      euclidFourier1 (thetaTestFn f.1) p * euclidFourier1 g.1 (-p) * (euclidPropWeight m p : ℂ))]
  have hint_prod : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
      euclidFourier1 (thetaTestFn f.1) (Fin.cons q.1 q.2) *
      euclidFourier1 g.1 (-Fin.cons q.1 q.2) *
      (euclidPropWeight m (Fin.cons q.1 q.2) : ℂ)) (volume.prod volume) :=
    (hmp_symm.integrable_comp_emb split4DMeasEquiv.symm.measurableEmbedding).mpr
      (integrable_euclidProp2_integrand hm (thetaTestFn f.1) g.1)
  change ∫ q : ℝ × (Fin 3 → ℝ),
      euclidFourier1 (thetaTestFn f.1) (Fin.cons q.1 q.2) *
      euclidFourier1 g.1 (-Fin.cons q.1 q.2) *
      (euclidPropWeight m (Fin.cons q.1 q.2) : ℂ) ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  simp_rw [euclidProp2_theta_inner_p0 hm f g]
  rw [onShellMeasure, lorentzInvMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le, Complex.real_smul]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
