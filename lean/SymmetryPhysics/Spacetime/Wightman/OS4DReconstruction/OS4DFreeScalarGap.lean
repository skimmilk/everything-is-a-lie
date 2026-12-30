/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarWickMatch
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarSchwingerMatch

/-!
# 4D Free Massive Euclidean Scalar: Time-Gapped Coordinate Propagator and All-`n` Tube Matching

Proves the coordinate-space time-gapped 2-point propagator identity and the all-`n` Euclidean-to-
forward-tube matching identity for the 4D free massive scalar field (`m > 0`):

- `integrable_schwinger4D_of_gap`: joint and marginal integrability of `f(x) g(y) schwinger4D(y - x)`
  when `f, g : TestFn4D` are separated by a uniform positive Euclidean time gap `δ > 0`;
- `euclidProp2_eq_schwinger4D_of_gap`: exact equality between the momentum-space Euclidean
  propagator `euclidProp2 hm f g` and the coordinate-space integral against `schwinger4D hm`;
- `wightmanDist_freeScalar_indep_bool`: independence of `wightmanDist (freeScalarStandardWightmanField hm)`
  on Boolean field/adjoint flags and trivial `Fin 1` spinor indices;
- `freeEuclidSchwingerDist_eq_tubeLaplace_of_timeSeparated`: exact all-`n` matching
  `freeEuclidSchwingerDist hm (n + 1) (prodSchwartz f) = ∫ x, (∏ k, f k (x k)) * tubeLaplace n W_diff (euclidWickDiff n x)`
  for every strictly time-separated tuple `f : Fin (n + 1) → TestFn4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

private lemma euclidProp2_inner_p0 {m : ℝ} (hm : 0 < m) (f g : TestFn4D) (p : Fin 3 → ℝ) :
    (∫ p₀ : ℝ,
      euclidFourier1 f (Fin.cons p₀ p) * euclidFourier1 g (-Fin.cons p₀ p) *
        (euclidPropWeight m (Fin.cons p₀ p) : ℂ)) =
    (invEnergyDensity m p : ℂ) *
      ∫ xy : Momentum × Momentum,
        f xy.1 * g xy.2 * (Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℂ) *
          Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
            p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) := by
  let ω : ℝ := omegaMass m p
  have hω : 0 < ω := massShellEnergy_pos hm p
  have hpt (p₀ : ℝ) :
      euclidFourier1 f (Fin.cons p₀ p) * euclidFourier1 g (-Fin.cons p₀ p) *
        (euclidPropWeight m (Fin.cons p₀ p) : ℂ) =
      ∫ xy : Momentum × Momentum,
        f xy.1 * g xy.2 *
          Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
            p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))) := by
    have hmul : euclidFourier1 f (Fin.cons p₀ p) * euclidFourier1 g (-Fin.cons p₀ p) =
        ∫ xy : Momentum × Momentum,
          (f xy.1 * Complex.exp (I * (euclidDot4D (Fin.cons p₀ p) xy.1 : ℂ))) *
          (g xy.2 * Complex.exp (I * (euclidDot4D (-Fin.cons p₀ p) xy.2 : ℂ))) := by
      unfold euclidFourier1
      exact (MeasureTheory.integral_prod_mul
        (f := fun x : Momentum => f x * Complex.exp (I * (euclidDot4D (Fin.cons p₀ p) x : ℂ)))
        (g := fun y : Momentum => g y * Complex.exp (I * (euclidDot4D (-Fin.cons p₀ p) y : ℂ)))).symm
    rw [hmul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only
    have hc0 : (Fin.cons p₀ p : Momentum) 0 = p₀ := rfl
    have hc1 : (Fin.cons p₀ p : Momentum) 1 = p 0 := rfl
    have hc2 : (Fin.cons p₀ p : Momentum) 2 = p 1 := rfl
    have hc3 : (Fin.cons p₀ p : Momentum) 3 = p 2 := rfl
    have hw : (euclidPropWeight m (Fin.cons p₀ p) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))⁻¹ := by
      have hsq : euclidNormSq4D (Fin.cons p₀ p) + m ^ 2 = p₀ ^ 2 + ω ^ 2 := by
        unfold euclidNormSq4D euclidDot4D ω omegaMass massShellEnergy
        rw [Real.sq_sqrt (massShellEnergy_sq_arg_pos hm p).le, Fin.sum_univ_three,
          hc0, hc1, hc2, hc3]
        ring
      unfold euclidPropWeight; rw [hsq, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
    have hexp : Complex.exp (I * (euclidDot4D (Fin.cons p₀ p) xy.1 : ℂ)) *
        Complex.exp (I * (euclidDot4D (-Fin.cons p₀ p) xy.2 : ℂ)) =
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
          p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      unfold euclidDot4D
      simp only [Pi.neg_apply, hc0, hc1, hc2, hc3]
      push_cast; ring
    rw [hw, div_eq_mul_inv]
    calc f xy.1 * Complex.exp (I * (euclidDot4D (Fin.cons p₀ p) xy.1 : ℂ)) *
          (g xy.2 * Complex.exp (I * (euclidDot4D (-Fin.cons p₀ p) xy.2 : ℂ))) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹)
        = f xy.1 * g xy.2 *
            (Complex.exp (I * (euclidDot4D (Fin.cons p₀ p) xy.1 : ℂ)) *
             Complex.exp (I * (euclidDot4D (-Fin.cons p₀ p) xy.2 : ℂ))) *
            (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)⁻¹) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  have hjoint : Integrable (Function.uncurry fun (p₀ : ℝ) (xy : Momentum × Momentum) =>
      f xy.1 * g xy.2 *
        Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
          p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ))))
      (volume.prod volume) := by
    have hlor_int : Integrable (fun p₀ : ℝ => (2 * Real.pi)⁻¹ * (p₀ ^ 2 + ω ^ 2)⁻¹) volume := by
      have h2 := integrable_inv_one_add_sq.comp_div hω.ne'
      have heq : (fun p₀ : ℝ => (2 * Real.pi)⁻¹ * (p₀ ^ 2 + ω ^ 2)⁻¹) =
          fun p₀ => ((2 * Real.pi)⁻¹ * ω⁻¹ ^ 2) * (1 + (p₀ / ω) ^ 2)⁻¹ := funext fun p₀ => by
        field_simp [hω.ne']; ring
      rw [heq]; exact h2.const_mul _
    have hxy_int : Integrable (fun xy : Momentum × Momentum => ‖f xy.1‖ * ‖g xy.2‖) volume :=
      f.integrable.norm.mul_prod g.integrable.norm
    have hcont : Continuous (Function.uncurry fun (p₀ : ℝ) (xy : Momentum × Momentum) =>
        f xy.1 * g xy.2 *
          Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
            p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)))) := by
      have hne : ∀ q : ℝ × (Momentum × Momentum), ((q.1 ^ 2 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := fun q => by
        exact_mod_cast (by positivity : (0 : ℝ) < q.1 ^ 2 + ω ^ 2).ne'
      fun_prop (disch := assumption)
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
        f xy.1 * g xy.2 *
          Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
            p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (Complex.exp (I * ((p₀ * (xy.1 0 - xy.2 0) : ℝ) : ℂ)) / ((p₀ ^ 2 + ω ^ 2 : ℝ) : ℂ)))) =
      (invEnergyDensity m p : ℂ) *
        (f xy.1 * g xy.2 * (Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℂ) *
          Complex.exp (I * ((p 0 * (xy.1 1 - xy.2 1) + p 1 * (xy.1 2 - xy.2 2) +
            p 2 * (xy.1 3 - xy.2 3) : ℝ) : ℂ))) := by
    rw [integral_const_mul, integral_const_mul, lorentzian_fourier_1d hω (xy.1 0 - xy.2 0),
      abs_sub_comm, invEnergyDensity, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    dsimp only [ω]; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul]

private def gapSchwingerKernel (m : ℝ) (f g : TestFn4D)
    (xy : Momentum × Momentum) (p : Fin 3 → ℝ) : ℂ :=
  f xy.1 * g xy.2 * (Real.exp (-omegaMass m p * |xy.2 0 - xy.1 0|) : ℂ) *
    Complex.exp (I * ((p 0 * (xy.2 1 - xy.1 1) + p 1 * (xy.2 2 - xy.1 2) +
      p 2 * (xy.2 3 - xy.1 3) : ℝ) : ℂ))

/-- Joint integrability of `gapSchwingerKernel m f g` on `(Momentum × Momentum) × ℝ³` with respect
to `volume.prod (onShellMeasure m)` whenever `f, g` have a positive Euclidean time gap `δ > 0`. -/
lemma integrable_gapSchwingerKernel {m : ℝ} (hm : 0 < m) (f g : TestFn4D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ x y : Momentum, f x ≠ 0 → g y ≠ 0 → δ ≤ y 0 - x 0) :
    Integrable (Function.uncurry (gapSchwingerKernel m f g)) (volume.prod (onShellMeasure m)) := by
  have hF_meas : AEStronglyMeasurable (Function.uncurry (gapSchwingerKernel m f g))
      (volume.prod (onShellMeasure m)) := by
    have hcont : Continuous (Function.uncurry (gapSchwingerKernel m f g)) := by
      unfold Function.uncurry gapSchwingerKernel omegaMass
      have h1 : Continuous fun q : (Momentum × Momentum) × (Fin 3 → ℝ) =>
          (Real.exp (-massShellEnergy m q.2 * |q.1.2 0 - q.1.1 0|) : ℂ) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (((continuous_massShellEnergy m).comp continuous_snd).neg.mul
            (((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).sub
              ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))).abs))
      have h2 : Continuous fun q : (Momentum × Momentum) × (Fin 3 → ℝ) =>
          f q.1.1 * g q.1.2 :=
        (f.continuous.comp (continuous_fst.comp continuous_fst)).mul
          (g.continuous.comp (continuous_snd.comp continuous_fst))
      have h3 : Continuous fun q : (Momentum × Momentum) × (Fin 3 → ℝ) =>
          Complex.exp (I * ((q.2 0 * (q.1.2 1 - q.1.1 1) + q.2 1 * (q.1.2 2 - q.1.1 2) +
            q.2 2 * (q.1.2 3 - q.1.1 3) : ℝ) : ℂ)) := by fun_prop
      exact (h2.mul h1).mul h3
    exact hcont.aestronglyMeasurable
  refine ⟨hF_meas, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF_meas.enorm]
  have hinner_le (xy : Momentum × Momentum) :
      ∫⁻ p : Fin 3 → ℝ, ‖Function.uncurry (gapSchwingerKernel m f g) (xy, p)‖ₑ ∂(onShellMeasure m) ≤
        ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖ * ((2 * m)⁻¹ * (6 / δ) ^ 3)) := by
    by_cases hf0 : f xy.1 = 0
    · simp_rw [show ∀ p, ‖Function.uncurry (gapSchwingerKernel m f g) (xy, p)‖ₑ = 0 from
        fun p => by simp [gapSchwingerKernel, hf0]]; simp
    · by_cases hg0 : g xy.2 = 0
      · simp_rw [show ∀ p, ‖Function.uncurry (gapSchwingerKernel m f g) (xy, p)‖ₑ = 0 from
          fun p => by simp [gapSchwingerKernel, hg0]]; simp
      · have hτ : δ ≤ xy.2 0 - xy.1 0 := hgap xy.1 xy.2 hf0 hg0
        have hτ_pos : 0 < xy.2 0 - xy.1 0 := hδ.trans_le hτ
        have hnorm (p : Fin 3 → ℝ) :
            ‖Function.uncurry (gapSchwingerKernel m f g) (xy, p)‖ₑ ≤
              ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖) *
                ENNReal.ofReal (Real.exp (-omegaMass m p * δ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖gapSchwingerKernel m f g xy p‖ ≤ _
          dsimp only [gapSchwingerKernel]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le,
            mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hτ_pos]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [massShellEnergy_pos hm p]
        have hm_exp : Measurable fun p : Fin 3 → ℝ =>
            ENNReal.ofReal (Real.exp (-omegaMass m p * δ)) :=
          (Real.continuous_exp.comp ((continuous_massShellEnergy m).neg.mul continuous_const)).measurable.ennreal_ofReal
        calc ∫⁻ p : Fin 3 → ℝ, ‖Function.uncurry (gapSchwingerKernel m f g) (xy, p)‖ₑ ∂(onShellMeasure m)
            ≤ ∫⁻ p : Fin 3 → ℝ, ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖) *
                ENNReal.ofReal (Real.exp (-omegaMass m p * δ)) ∂(onShellMeasure m) :=
              lintegral_mono hnorm
          _ = ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖) *
                ∫⁻ p : Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-omegaMass m p * δ)) ∂(onShellMeasure m) :=
              lintegral_const_mul _ hm_exp
          _ ≤ ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖) * ENNReal.ofReal ((2 * m)⁻¹ * (6 / δ) ^ 3) :=
              mul_le_mul' le_rfl (lintegral_exp_neg_omegaMass_bound hm hδ)
          _ = ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖ * ((2 * m)⁻¹ * (6 / δ) ^ 3)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
  have hdom : Integrable (fun xy : Momentum × Momentum =>
      ‖f xy.1‖ * ‖g xy.2‖ * ((2 * m)⁻¹ * (6 / δ) ^ 3)) volume :=
    (f.integrable.norm.mul_prod g.integrable.norm).mul_const _
  refine (lintegral_mono hinner_le).trans_lt ?_
  have hlt := hdom.2
  rw [HasFiniteIntegral] at hlt
  have heq : (fun xy : Momentum × Momentum =>
      ENNReal.ofReal (‖f xy.1‖ * ‖g xy.2‖ * ((2 * m)⁻¹ * (6 / δ) ^ 3))) =
      fun xy => ‖‖f xy.1‖ * ‖g xy.2‖ * ((2 * m)⁻¹ * (6 / δ) ^ 3)‖ₑ := funext fun xy =>
    (Real.enorm_eq_ofReal (by positivity)).symm
  rwa [heq]

/-- Marginal integrability of `xy ↦ f xy.1 * g xy.2 * schwinger4D hm (xy.2 0 - xy.1 0) (xy.2⃗ - xy.1⃗)`
for time-gapped test functions `f, g : TestFn4D`. -/
lemma integrable_schwinger4D_of_gap {m : ℝ} (hm : 0 < m) (f g : TestFn4D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ x y : Momentum, f x ≠ 0 → g y ≠ 0 → δ ≤ y 0 - x 0) :
    Integrable (fun xy : Momentum × Momentum =>
      f xy.1 * g xy.2 *
        schwinger4D hm (xy.2 0 - xy.1 0) (fun i : Fin 3 => xy.2 i.succ - xy.1 i.succ)) volume :=
  (integrable_gapSchwingerKernel hm f g hδ hgap).integral_prod_left.congr
    (ae_of_all _ fun xy => by
      dsimp only [Function.uncurry_def, gapSchwingerKernel, schwinger4D]
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
      rfl)

/-- **Time-Gapped Coordinate-Space 2-Point Propagator Identity:**
For any `f, g : TestFn4D` separated by a uniform positive Euclidean time gap `δ > 0`,
`euclidProp2 hm f g = ∫ xy, f xy.1 * g xy.2 * schwinger4D hm (xy.2 0 - xy.1 0) (xy.2⃗ - xy.1⃗)`. -/
theorem euclidProp2_eq_schwinger4D_of_gap {m : ℝ} (hm : 0 < m) (f g : TestFn4D)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ x y : Momentum, f x ≠ 0 → g y ≠ 0 → δ ≤ y 0 - x 0) :
    euclidProp2 hm f g =
      ∫ xy : Momentum × Momentum,
        f xy.1 * g xy.2 *
          schwinger4D hm (xy.2 0 - xy.1 0) (fun i : Fin 3 => xy.2 i.succ - xy.1 i.succ) := by
  have hF_int := integrable_gapSchwingerKernel hm f g hδ hgap
  have hstep1 : euclidProp2 hm f g =
      ∫ p : Fin 3 → ℝ, (∫ xy : Momentum × Momentum, gapSchwingerKernel m f g xy p) ∂(onShellMeasure m) := by
    unfold euclidProp2
    have hmp_symm := measurePreserving_split4D.symm split4DMeasEquiv
    rw [← hmp_symm.integral_comp'
      (g := fun p : Momentum => euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ))]
    have hint_prod : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
        euclidFourier1 f (Fin.cons q.1 q.2) * euclidFourier1 g (-Fin.cons q.1 q.2) *
          (euclidPropWeight m (Fin.cons q.1 q.2) : ℂ)) (volume.prod volume) :=
      (hmp_symm.integrable_comp_emb split4DMeasEquiv.symm.measurableEmbedding).mpr
        (integrable_euclidProp2_integrand hm f g)
    change ∫ q : ℝ × (Fin 3 → ℝ),
        euclidFourier1 f (Fin.cons q.1 q.2) * euclidFourier1 g (-Fin.cons q.1 q.2) *
          (euclidPropWeight m (Fin.cons q.1 q.2) : ℂ) ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    simp_rw [euclidProp2_inner_p0 hm f g]
    rw [← (measurePreserving_neg_onShellMeasure m).integral_comp negFin3Equiv.measurableEmbedding]
    rw [integral_onShellMeasure_eq hm]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hω : omegaMass m (-p) = omegaMass m p := by
      unfold omegaMass massShellEnergy; simp [Fin.sum_univ_three]
    have hd : (invEnergyDensity m p : ℂ) = ((2 * omegaMass m p : ℝ) : ℂ)⁻¹ := by
      unfold invEnergyDensity omegaMass; simp [one_div]
    rw [hd, mul_comm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only [gapSchwingerKernel]
    rw [hω]; congr 2; simp only [Pi.neg_apply]; push_cast; ring
  rw [hstep1, ← MeasureTheory.integral_integral_swap (f := gapSchwingerKernel m f g) hF_int]
  refine integral_congr_ae (ae_of_all _ fun xy => ?_)
  dsimp only [gapSchwingerKernel, schwinger4D]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  rfl

/-- `wightmanDist (freeScalarStandardWightmanField hm) b α` is independent of the Boolean
field/adjoint flags `b` and trivial `Fin 1` spinor indices `α`. -/
lemma wightmanDist_freeScalar_indep_bool {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin n → Bool) (α : Fin n → Fin 1) :
    wightmanDist (freeScalarStandardWightmanField hm) b α =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) := by
  refine temperedDist_ext_prodSchwartz fun f => ?_
  rw [wightmanDist_prodSchwartz, wightmanDist_prodSchwartz]
  congr 1; congr 1
  have hword : ∀ l : List (Bool × Fin 1 × TestFn4D),
      evalPureStarWord (freeScalarPureWightmanField hm) l =
        evalPureStarWord (freeScalarPureWightmanField hm) (l.map fun p => (false, (0 : Fin 1), p.2.2)) := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨bp, αp, fp⟩
      have hα : αp = 0 := Subsingleton.elim _ _
      subst hα
      simp only [List.map_cons, evalPureStarWord, pureFieldOrAdj]
      cases bp <;> simp [ih]; rfl
  have hmap : (List.ofFn fun k : Fin n => (b k, α k, f k)).map (fun p => (false, (0 : Fin 1), p.2.2)) =
      List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k) := by
    rw [List.map_ofFn]; rfl
  change evalPureStarWord (freeScalarPureWightmanField hm) _ =
    evalPureStarWord (freeScalarPureWightmanField hm) _
  rw [hword, hmap]

private def pairingProdEquiv {n : ℕ} (P : Pairing n) :
    (Fin n → Momentum) ≃ᵐ (pairsOf P → Momentum × Momentum) where
  toFun x e := (x e.1, x (P.1 e.1))
  invFun y k :=
    if hk : k < P.1 k then (y ⟨k, show k ∈ pairsOf P from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
    else (y ⟨P.1 k, show P.1 k ∈ pairsOf P from Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [P.2.1]; exact lt_of_le_of_ne (not_lt.mp hk) (fun h => P.2.2 k h)⟩⟩).2
  left_inv x := funext fun k => by
    dsimp only; split_ifs with hk
    · rfl
    · exact congr_arg x (P.2.1 k)
  right_inv y := funext fun e => by
    have hlt : e.1 < P.1 e.1 := (Finset.mem_filter.mp e.2).2
    have hnot : ¬ P.1 e.1 < P.1 (P.1 e.1) := by rw [P.2.1]; exact not_lt_of_gt hlt
    refine Prod.ext (by dsimp only; rw [dif_pos hlt]) ?_
    dsimp only; rw [dif_neg hnot]
    exact congr_arg (fun a : pairsOf P => (y a).2) (Subtype.ext (P.2.1 e.1))
  measurable_toFun := measurable_pi_lambda _ fun e =>
    (measurable_pi_apply e.1).prodMk (measurable_pi_apply (P.1 e.1))
  measurable_invFun := measurable_pi_lambda _ fun k => by
    change Measurable fun y : pairsOf P → Momentum × Momentum =>
      if hk : k < P.1 k then (y ⟨k, show k ∈ pairsOf P from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
      else (y ⟨P.1 k, show P.1 k ∈ pairsOf P from Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [P.2.1]; exact lt_of_le_of_ne (not_lt.mp hk) (fun h => P.2.2 k h)⟩⟩).2
    split_ifs
    · exact measurable_fst.comp (measurable_pi_apply _)
    · exact measurable_snd.comp (measurable_pi_apply _)

private lemma measurePreserving_pairingProdEquiv {n : ℕ} (P : Pairing n) :
    MeasurePreserving (pairingProdEquiv P) (volume : Measure (Fin n → Momentum))
      (Measure.pi fun _ : pairsOf P => (volume : Measure (Momentum × Momentum))) := by
  let eIdx : pairsOf P ⊕ pairsOf P ≃ Fin n :=
    { toFun := fun
        | Sum.inl e => e.1
        | Sum.inr e => P.1 e.1
      invFun := fun k =>
        if hk : k < P.1 k then Sum.inl ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        else Sum.inr ⟨P.1 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [P.2.1]; exact lt_of_le_of_ne (not_lt.mp hk) (fun h => P.2.2 k h)⟩⟩
      left_inv := fun u => by
        rcases u with e | e
        · have hlt : e.1 < P.1 e.1 := (Finset.mem_filter.mp e.2).2
          simp [dif_pos hlt]
        · have hlt : e.1 < P.1 e.1 := (Finset.mem_filter.mp e.2).2
          have hnot : ¬ P.1 e.1 < P.1 (P.1 e.1) := by rw [P.2.1]; exact not_lt_of_gt hlt
          simp only [dif_neg hnot]
          exact congr_arg Sum.inr (Subtype.ext (P.2.1 e.1))
      right_inv := fun k => by
        dsimp only; split_ifs with hk
        · rfl
        · exact P.2.1 k }
  have hmp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx.symm)
      (volume : Measure (Fin n → Momentum))
      (Measure.pi fun _ : pairsOf P ⊕ pairsOf P => (volume : Measure Momentum)) := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : pairsOf P ⊕ pairsOf P => (volume : Measure Momentum)) eIdx.symm
  have hmp2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : pairsOf P ⊕ pairsOf P => Momentum)
      (Measure.pi fun _ : pairsOf P ⊕ pairsOf P => (volume : Measure Momentum))
      ((Measure.pi fun _ : pairsOf P => (volume : Measure Momentum)).prod
       (Measure.pi fun _ : pairsOf P => (volume : Measure Momentum))) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : pairsOf P ⊕ pairsOf P => (volume : Measure Momentum))
  have hmp3 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Momentum Momentum (pairsOf P)).symm
      ((Measure.pi fun _ : pairsOf P => (volume : Measure Momentum)).prod
       (Measure.pi fun _ : pairsOf P => (volume : Measure Momentum)))
      (Measure.pi fun _ : pairsOf P => ((volume : Measure Momentum).prod (volume : Measure Momentum))) :=
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow Momentum Momentum (pairsOf P)
      (fun _ => (volume : Measure Momentum)) (fun _ => (volume : Measure Momentum))).symm
      (MeasurableEquiv.arrowProdEquivProdArrow Momentum Momentum (pairsOf P))
  have hcomp := hmp3.comp (hmp2.comp hmp1)
  have hfn : (fun x : Fin n → Momentum =>
      (MeasurableEquiv.arrowProdEquivProdArrow Momentum Momentum (pairsOf P)).symm
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => Momentum)
          (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx.symm x))) =
      pairingProdEquiv P := funext fun x => funext fun e => by
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx.symm x) (Sum.inl e) = x e.1 := by
      have hinv : eIdx.symm e.1 = Sum.inl e := eIdx.symm_apply_eq.mpr rfl
      have := Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum) eIdx.symm x e.1
      simpa [MeasurableEquiv.piCongrLeft, hinv] using this
    have h2 : (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx.symm x) (Sum.inr e) = x (P.1 e.1) := by
      have hinv : eIdx.symm (P.1 e.1) = Sum.inr e := eIdx.symm_apply_eq.mpr rfl
      have := Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum) eIdx.symm x (P.1 e.1)
      simpa [MeasurableEquiv.piCongrLeft, hinv] using this
    exact Prod.ext h1 h2
  refine ⟨(pairingProdEquiv P).measurable, ?_⟩
  rw [← hfn]
  exact hcomp.map_eq

/-- **All-`n` Euclidean–Minkowski Tube-Laplace Matching for the 4D Free Massive Scalar (`m > 0`):**
For every `n : ℕ` and every strictly time-separated tuple `f : Fin (n + 1) → TestFn4D`,
the `(n + 1)`-point Euclidean Schwinger distribution `freeEuclidSchwingerDist hm (n + 1) (prodSchwartz f)`
equals the coordinate-space integral against `tubeLaplace n (wightmanDiffDist F) (euclidWickDiff n x)`. -/
theorem freeEuclidSchwingerDist_eq_tubeLaplace_of_timeSeparated {m : ℝ} (hm : 0 < m)
    (n : ℕ) (f : Fin (n + 1) → TestFn4D) (hsep : IsTimeSeparated f) :
    freeEuclidSchwingerDist hm (n + 1) (prodSchwartz f) =
      ∫ x : Fin (n + 1) → Momentum,
        (∏ k : Fin (n + 1), f k (x k)) *
          tubeLaplace n
            (wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0))
            (euclidWickDiff n x) := by
  by_cases hex0 : ∃ k₀ : Fin (n + 1), f k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hex0
    have hprod0 : prodSchwartz f = 0 := by
      ext x; change (∏ k, f k (x k)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀]; rfl)
    rw [hprod0, map_zero]
    symm
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      dsimp only
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀]; rfl), zero_mul]
      rfl)
  · push Not at hex0
    have hne_pt (k : Fin (n + 1)) : ∃ z : Momentum, f k z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hex0 k (by ext z; exact hall z)
    obtain ⟨δ, hδ, hgap⟩ := hsep
    have hgap_all : ∀ {a b : Fin (n + 1)}, a < b →
        ∀ x y : Momentum, f a x ≠ 0 → f b y ≠ 0 → δ ≤ y 0 - x 0 := by
      intro a b hab
      rcases b with ⟨bv, hbv⟩
      induction bv with
      | zero => exact absurd (Fin.lt_def.mp hab) (Nat.not_lt_zero _)
      | succ bv ih =>
        intro x y hx hy
        by_cases ha : a.1 = bv
        · have ha' : a = (⟨bv, by omega⟩ : Fin n).castSucc := Fin.ext ha
          have hb' : (⟨bv + 1, hbv⟩ : Fin (n + 1)) = (⟨bv, by omega⟩ : Fin n).succ := Fin.ext rfl
          rw [ha'] at hx; rw [hb'] at hy
          exact hgap ⟨bv, by omega⟩ x y hx hy
        · obtain ⟨z, hz⟩ := hne_pt ⟨bv, by omega⟩
          have hlt' : a < ⟨bv, by omega⟩ :=
            Fin.lt_def.mpr (by have h := Fin.lt_def.mp hab; dsimp only at h ⊢; omega)
          have h1 := ih (by omega) hlt' x z hx hz
          have h2 := hgap ⟨bv, by omega⟩ z y hz hy
          linarith
    rw [freeEuclidSchwingerDist_prodSchwartz]
    have hP_eq (P : Pairing (n + 1)) :
        (∏ e : pairsOf P, euclidProp2 hm (f e.1) (f (P.1 e.1))) =
        ∫ x : Fin (n + 1) → Momentum,
          (∏ k : Fin (n + 1), f k (x k)) *
            ∏ e : pairsOf P, schwinger4D hm (x (P.1 e.1) 0 - x e.1 0)
              (fun a : Fin 3 => x (P.1 e.1) a.succ - x e.1 a.succ) := by
      have hedge (e : pairsOf P) :
          euclidProp2 hm (f e.1) (f (P.1 e.1)) =
          ∫ xy : Momentum × Momentum,
            f e.1 xy.1 * f (P.1 e.1) xy.2 *
              schwinger4D hm (xy.2 0 - xy.1 0) (fun a : Fin 3 => xy.2 a.succ - xy.1 a.succ) :=
        euclidProp2_eq_schwinger4D_of_gap hm (f e.1) (f (P.1 e.1)) hδ
          (hgap_all (Finset.mem_filter.mp e.2).2)
      simp_rw [hedge]
      rw [← MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : pairsOf P => (volume : Measure (Momentum × Momentum)))
        (f := fun e xy => f e.1 xy.1 * f (P.1 e.1) xy.2 *
          schwinger4D hm (xy.2 0 - xy.1 0) (fun a : Fin 3 => xy.2 a.succ - xy.1 a.succ))]
      rw [← (measurePreserving_pairingProdEquiv P).integral_comp']
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [pairingProdEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [pairsOf_partition P, Finset.prod_union (pairsOf_disjoint P),
        Finset.prod_image (fun a _ b _ h => P.1.injective h),
        ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (pairsOf P)]
    have hP_int (P : Pairing (n + 1)) :
        Integrable (fun x : Fin (n + 1) → Momentum =>
          (∏ k : Fin (n + 1), f k (x k)) *
            ∏ e : pairsOf P, schwinger4D hm (x (P.1 e.1) 0 - x e.1 0)
              (fun a : Fin 3 => x (P.1 e.1) a.succ - x e.1 a.succ)) volume := by
      let eFin := Fintype.equivFin (pairsOf P)
      have hmp := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (Fintype.card (pairsOf P)) => (volume : Measure (Momentum × Momentum))) eFin
      have hfin := Integrable.fin_nat_prod (μ := fun _ : Fin (Fintype.card (pairsOf P)) =>
          (volume : Measure (Momentum × Momentum)))
        (f := fun i xy => f (eFin.symm i).1 xy.1 * f (P.1 (eFin.symm i).1) xy.2 *
          schwinger4D hm (xy.2 0 - xy.1 0) (fun a => xy.2 a.succ - xy.1 a.succ))
        fun i => integrable_schwinger4D_of_gap hm (f (eFin.symm i).1) (f (P.1 (eFin.symm i).1)) hδ
          (hgap_all (Finset.mem_filter.mp (eFin.symm i).2).2)
      have h1 : Integrable (fun y : pairsOf P → Momentum × Momentum =>
          ∏ e : pairsOf P, f e.1 (y e).1 * f (P.1 e.1) (y e).2 *
            schwinger4D hm ((y e).2 0 - (y e).1 0) (fun a => (y e).2 a.succ - (y e).1 a.succ))
          (Measure.pi fun _ : pairsOf P => volume) := by
        have hcomp := (hmp.integrable_comp_emb
          (MeasurableEquiv.piCongrLeft (fun _ => Momentum × Momentum) eFin).measurableEmbedding).mpr hfin
        refine hcomp.congr (ae_of_all _ fun y => ?_)
        have hpi (i : Fin (Fintype.card (pairsOf P))) :
            (MeasurableEquiv.piCongrLeft (fun _ => Momentum × Momentum) eFin y) i = y (eFin.symm i) := by
          have := Equiv.piCongrLeft_apply_apply (P := fun _ => Momentum × Momentum) eFin y (eFin.symm i)
          simpa [MeasurableEquiv.piCongrLeft] using this
        dsimp only [Function.comp_apply]
        simp_rw [hpi]
        exact Equiv.prod_comp eFin.symm fun e => f e.1 (y e).1 * f (P.1 e.1) (y e).2 *
          schwinger4D hm ((y e).2 0 - (y e).1 0) (fun a => (y e).2 a.succ - (y e).1 a.succ)
      have hcomp := ((measurePreserving_pairingProdEquiv P).integrable_comp_emb
        (pairingProdEquiv P).measurableEmbedding).mpr h1
      exact hcomp.congr (ae_of_all _ fun x => by
        dsimp only [Function.comp_apply, pairingProdEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        rw [Finset.prod_mul_distrib]; congr 1
        rw [pairsOf_partition P, Finset.prod_union (pairsOf_disjoint P),
          Finset.prod_image (fun a _ b _ h => P.1.injective h),
          ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (pairsOf P)])
    simp_rw [hP_eq]
    rw [← integral_finsetSum _ fun P _ => hP_int P]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    by_cases hfx : (∏ k : Fin (n + 1), f k (x k)) = 0
    · simp [hfx]
    · have hne_k (k : Fin (n + 1)) : f k (x k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hfx k (Finset.mem_univ k)
      have hord : ∀ k : Fin n, x k.castSucc 0 < x k.succ 0 := fun k =>
        sub_pos.mp (hδ.trans_le (hgap k (x k.castSucc) (x k.succ) (hne_k k.castSucc) (hne_k k.succ)))
      congr 1
      exact (tubeLaplace_freeScalar_euclidWickDiff hm n x hord).symm

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
