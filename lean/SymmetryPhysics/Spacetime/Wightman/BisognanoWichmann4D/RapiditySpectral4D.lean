/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.LpFourierRules4D
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rapidity Coordinates, `L²` Fourier Diagonalization of `(0, 1)`-Boosts, and 1-Particle `δ^{1/2}`

Constructs the explicit spectral diagonalization of the 1-particle `(0, 1)`-boost subgroup
`u(Λ₁(t))` and wedge conjugation `j₁` on `L²(H_m⁺, d³q / (2 ω_m(q)))` (`m > 0`):

1. **1-Particle Rapidity Diffeomorphism (`rapidityToMom`, `rapidityLpEquiv`, `rapidityFourier1`):**
   Changes variables `q = (√(m² + q₁² + q₂²) sinh η, q₁, q₂)` with exact Jacobian
   `d³q / (2 ω_m(q)) = (1/2) dη dq₁ dq₂`, yielding the unitary equivalence
   `rapidityFourier1 hm : Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))`.
2. **Exact Spectral Diagonalization (`rapidityFourier1_boost`, `rapidityFourier1_wedgeConj`):**
   Under `rapidityFourier1 hm`, `boostOneParticle hm t` becomes pointwise multiplication by
   `exp(-2 π i t ν₀)` and `wedgeConjOneParticle hm` becomes `(ν₀, ξ₁, ξ₂) ↦ star (φ (-ν₀, ξ₁, ξ₂))`.
3. **1-Particle Modular Operator `δ^{1/2}` and `δ^{it}` (`deltaOneHalf`, `deltaOneIt`):**
   Constructs `δ^{1/2}` as positive multiplication by `exp(2 π² ν₀)` in Fourier-rapidity space
   with `δ^{it} = boostOneParticle hm (-2π t)`, proving self-adjointness, positivity, injectivity,
   closedness of `δ^{1/2}` and `j₁ · δ^{1/2}`, and `(j₁ · δ^{1/2})² = id` on `dom(δ^{1/2})`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology FourierTransform RealInnerProductSpace
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 1-Particle Rapidity Diffeomorphism & Unitary Equivalence -/

/-- Transverse mass `m_⊥(q₁, q₂) = √(m² + q₁² + q₂²) > 0`. -/
def transMass (m q₁ q₂ : ℝ) : ℝ := Real.sqrt (m ^ 2 + q₁ ^ 2 + q₂ ^ 2)
lemma transMass_pos {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) : 0 < transMass m q₁ q₂ := Real.sqrt_pos.mpr (by positivity)
lemma transMass_sq {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) : transMass m q₁ q₂ ^ 2 = m ^ 2 + q₁ ^ 2 + q₂ ^ 2 := Real.sq_sqrt (by positivity)
lemma continuous_transMass (m : ℝ) : Continuous (fun p : ℝ × ℝ => transMass m p.1 p.2) :=
  Real.continuous_sqrt.comp ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
/-- Rapidity-to-momentum diffeomorphism `(η, q₁, q₂) ↦ (m_⊥ sinh η, q₁, q₂)` and its inverse. -/
def rapidityToMom (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := ![transMass m (v 1) (v 2) * Real.sinh (v 0), v 1, v 2]
def momToRapidity (m : ℝ) (q : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.arsinh (q 0 / transMass m (q 1) (q 2)), q 1, q 2]

lemma omegaMass_rapidityToMom {m : ℝ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin 3)) :
    omegaMass m (rapidityToMom m v) = transMass m (v 1) (v 2) * Real.cosh (v 0) := by
  unfold omegaMass massShellEnergy rapidityToMom
  have hsq : m ^ 2 + ∑ i : Fin 3, (![transMass m (v 1) (v 2) * Real.sinh (v 0), v 1, v 2] : Fin 3 → ℝ) i ^ 2 =
      (transMass m (v 1) (v 2) * Real.cosh (v 0)) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hm2 := transMass_sq hm (v 1) (v 2)
    have hch := Real.cosh_sq_sub_sinh_sq (v 0)
    nlinarith
  rw [hsq, Real.sqrt_sq (mul_nonneg (transMass_pos hm _ _).le (Real.cosh_pos _).le)]

lemma momToRapidity_rapidityToMom {m : ℝ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin 3)) :
    momToRapidity m (rapidityToMom m v) = v := by
  ext i; fin_cases i
  · change Real.arsinh (transMass m (v 1) (v 2) * Real.sinh (v 0) / transMass m (v 1) (v 2)) = v 0
    rw [mul_div_cancel_left₀ _ (transMass_pos hm _ _).ne', Real.arsinh_sinh]
  · rfl
  · rfl
lemma rapidityToMom_momToRapidity {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    rapidityToMom m (momToRapidity m q) = q := by
  ext i; fin_cases i
  · change transMass m (q 1) (q 2) * Real.sinh (Real.arsinh (q 0 / transMass m (q 1) (q 2))) = q 0
    rw [Real.sinh_arsinh, mul_div_cancel₀ _ (transMass_pos hm _ _).ne']
  · rfl
  · rfl
lemma continuous_rapidityToMom (m : ℝ) : Continuous (rapidityToMom m) :=
  continuous_pi fun i => by
    fin_cases i
    · exact ((continuous_transMass m).comp ((EuclideanSpace.proj 1).continuous.prodMk
        (EuclideanSpace.proj 2).continuous)).mul (Real.continuous_sinh.comp (EuclideanSpace.proj 0).continuous)
    · exact (EuclideanSpace.proj 1).continuous
    · exact (EuclideanSpace.proj 2).continuous
lemma continuous_momToRapidity {m : ℝ} (hm : 0 < m) : Continuous (momToRapidity m) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
    fin_cases i
    · have ht : Continuous fun q : Fin 3 → ℝ => transMass m (q 1) (q 2) :=
        (continuous_transMass m).comp (Continuous.prodMk (continuous_apply (1 : Fin 3)) (continuous_apply (2 : Fin 3)))
      exact Real.continuous_arsinh.comp ((continuous_apply 0).div ht fun q => (transMass_pos hm (q 1) (q 2)).ne')
    · exact continuous_apply 1
    · exact continuous_apply 2)
def rapidityMeasEquiv {m : ℝ} (hm : 0 < m) : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := rapidityToMom m, invFun := momToRapidity m,
      left_inv := momToRapidity_rapidityToMom hm, right_inv := rapidityToMom_momToRapidity hm,
      continuous_toFun := continuous_rapidityToMom m, continuous_invFun := continuous_momToRapidity hm }

/-- Exact Jacobian of the rapidity diffeomorphism: `d³q / (2 ω_m(q)) = (1/2) dη dq₁ dq₂`. -/
theorem measurePreserving_rapidityToMom {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (rapidityToMom m)
      ((ENNReal.ofReal (1 / 2)) • (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (onShellMeasure m) := by
  refine ⟨(continuous_rapidityToMom m).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (continuous_rapidityToMom m).measurable hs, Measure.smul_apply, smul_eq_mul,
    onShellMeasure, lorentzInvMeasure, withDensity_apply _ hs]
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let toE3 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hmp_e3 : MeasurePreserving e3.symm ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (Fin 3 → ℝ)) := by
    rw [volume_pi, volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
  have hmp_eucl : MeasurePreserving (e3.symm.trans toE3)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp hmp_e3
  rw [← lintegral_indicator hs, ← hmp_e3.lintegral_comp_emb e3.symm.measurableEmbedding]
  rw [lintegral_prod_symm (f := fun z : ℝ × (Fin 2 → ℝ) =>
      Set.indicator s (fun q => ENNReal.ofReal (invEnergyDensity m q)) (e3.symm z))
    (((continuous_invEnergyDensity hm).measurable.ennreal_ofReal.indicator hs).comp e3.symm.measurable).aemeasurable]
  have hms : MeasurableSet (rapidityToMom m ⁻¹' s) := (continuous_rapidityToMom m).measurable hs
  have hm_prod : Measurable fun z : ℝ × (Fin 2 → ℝ) =>
      Set.indicator (rapidityToMom m ⁻¹' s) (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) ((e3.symm.trans toE3) z) :=
    (measurable_const.indicator hms).comp (e3.symm.trans toE3).measurable
  rw [← lintegral_indicator_one hms,
    ← hmp_eucl.lintegral_comp_emb (e3.symm.trans toE3).measurableEmbedding]
  rw [lintegral_prod_symm (f := fun z : ℝ × (Fin 2 → ℝ) =>
      Set.indicator (rapidityToMom m ⁻¹' s) 1 ((e3.symm.trans toE3) z)) hm_prod.aemeasurable,
    ← lintegral_const_mul _ (hm_prod.lintegral_prod_left)]
  refine lintegral_congr fun qperp => ?_
  have hm_slice : Measurable fun x : ℝ =>
      Set.indicator (rapidityToMom m ⁻¹' s) (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) ((e3.symm.trans toE3) (x, qperp)) :=
    hm_prod.comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_const_mul _ hm_slice]
  let φ : ℝ → ℝ := fun η => transMass m (qperp 0) (qperp 1) * Real.sinh η
  have hφ_deriv : ∀ η ∈ (Set.univ : Set ℝ), HasDerivWithinAt φ (transMass m (qperp 0) (qperp 1) * Real.cosh η) Set.univ η :=
    fun η _ => ((Real.hasDerivAt_sinh η).const_mul _).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ Set.univ := fun η₁ _ η₂ _ h =>
    Real.sinh_injective (mul_left_cancel₀ (transMass_pos hm (qperp 0) (qperp 1)).ne' h)
  have hφ_surj : φ '' Set.univ = Set.univ := Set.eq_univ_of_forall fun y =>
    ⟨Real.arsinh (y / transMass m (qperp 0) (qperp 1)), Set.mem_univ _, by
      simp [φ, Real.sinh_arsinh, mul_div_cancel₀ _ (transMass_pos hm _ _).ne']⟩
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hφ_deriv hφ_inj
    (fun q₀ => Set.indicator s (fun q => ENNReal.ofReal (invEnergyDensity m q)) (e3.symm (q₀, qperp)))
  rw [hφ_surj, Measure.restrict_univ] at hsub
  rw [hsub]; refine lintegral_congr fun η => ?_
  have heq_vec : e3.symm (φ η, qperp) = rapidityToMom m ((e3.symm.trans toE3) (η, qperp)) := by
    ext i; fin_cases i
    · change φ η = transMass m (qperp 0) (qperp 1) * Real.sinh η; rfl
    · rfl
    · rfl
  have hmem_iff : e3.symm (φ η, qperp) ∈ s ↔ (e3.symm.trans toE3) (η, qperp) ∈ rapidityToMom m ⁻¹' s := by
    rw [Set.mem_preimage, heq_vec]
  by_cases hmem : e3.symm (φ η, qperp) ∈ s
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hmem_iff.mp hmem), Pi.one_apply, mul_one,
      heq_vec, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have hpos : 0 < transMass m (qperp 0) (qperp 1) * Real.cosh η :=
      mul_pos (transMass_pos hm _ _) (Real.cosh_pos _)
    rw [abs_of_pos hpos, invEnergyDensity, show massShellEnergy m (rapidityToMom m ((e3.symm.trans toE3) (η, qperp))) =
        transMass m (qperp 0) (qperp 1) * Real.cosh η from omegaMass_rapidityToMom hm _]
    field_simp [(transMass_pos hm (qperp 0) (qperp 1)).ne', (Real.cosh_pos η).ne']
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hmem_iff.mpr hmem), mul_zero, mul_zero]

lemma measurePreserving_momToRapidity {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (momToRapidity m) (onShellMeasure m)
      ((ENNReal.ofReal (1 / 2)) • (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
  (measurePreserving_rapidityToMom hm).symm (rapidityMeasEquiv hm)

/-- 1-particle unitary equivalence `L²(H_m⁺, dμ_m) ≃ₗᵢ[ℂ] L²(ℝ³, volume)` via rapidity coordinates. -/
def rapidityLpEquiv {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  let F := Lp.compMeasurePreservingₗᵢ ℂ (rapidityToMom m) (measurePreserving_rapidityToMom hm)
  let G := Lp.compMeasurePreservingₗᵢ ℂ (momToRapidity m) (measurePreserving_momToRapidity hm)
  let eComp : Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((ENNReal.ofReal (1 / 2)) • (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
    { toFun := F, invFun := G
      map_add' := fun ψ₁ ψ₂ => map_add F ψ₁ ψ₂
      map_smul' := fun c ψ => map_smul F c ψ
      left_inv := fun ψ => Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (F ψ) (measurePreserving_momToRapidity hm),
          (measurePreserving_momToRapidity hm).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving ψ (measurePreserving_rapidityToMom hm))] with q h1 h2
        simp only [Function.comp_apply, rapidityToMom_momToRapidity hm] at h2
        exact h1.trans h2)
      right_inv := fun g => Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (G g) (measurePreserving_rapidityToMom hm),
          (measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving g (measurePreserving_momToRapidity hm))] with v h1 h2
        simp only [Function.comp_apply, momToRapidity_rapidityToMom hm] at h2
        exact h1.trans h2)
      norm_map' := F.norm_map }
  eComp.trans (lpSmulMeasureEquiv (volume : Measure (EuclideanSpace ℝ (Fin 3))) (by norm_num : (0 : ℝ) < 1 / 2))

lemma rapidityLpEquiv_coeFn {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (rapidityLpEquiv hm ψ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun v => (Real.sqrt (1 / 2) : ℂ) * ψ (rapidityToMom m v) := by
  filter_upwards [lpSmulMeasureEquiv_coeFn (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (by norm_num : (0 : ℝ) < 1 / 2)
      (Lp.compMeasurePreservingₗᵢ ℂ (rapidityToMom m) (measurePreserving_rapidityToMom hm) ψ),
    ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
      (Lp.coeFn_compMeasurePreserving ψ (measurePreserving_rapidityToMom hm))] with v h1 h2
  exact h1.trans (congr_arg _ h2)

/-- 1-particle Fourier-rapidity unitary `L²(H_m⁺, dμ_m) ≃ₗᵢ[ℂ] L²(ℝ³, volume)`. -/
def rapidityFourier1 {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (rapidityLpEquiv hm).trans (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ)

/-! ### Section 2: Exact Boost & Wedge Conjugation Diagonalization in Fourier-Rapidity Space -/

private def e0Eucl3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma boostSpatial_boost01_rapidity {m : ℝ} (hm : 0 < m) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    boostSpatial hm (boost01SL2C t)⁻¹ (rapidityToMom m v) = rapidityToMom m (v - t • e0Eucl3) := by
  rw [boost01SL2C_inv]
  have hact := sl2Act_boost01SL2C (-t) (onShellFourMom hm (rapidityToMom m v))
  have hω := omegaMass_rapidityToMom hm v
  ext i; fin_cases i
  · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 1 =
      transMass m ((v - t • e0Eucl3) 1) ((v - t • e0Eucl3) 2) * Real.sinh ((v - t • e0Eucl3) 0)
    rw [hact]
    simp only [Matrix.cons_val_one, onShellFourMom_zero, hω, onShellFourMom_one]
    simp only [rapidityToMom, Matrix.cons_val_zero, PiLp.sub_apply, PiLp.smul_apply, e0Eucl3,
      EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, mul_zero, sub_zero]
    rw [Real.sinh_sub, Real.sinh_neg, Real.cosh_neg]; ring
  · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 2 = (v - t • e0Eucl3) 1
    rw [hact]; simp [rapidityToMom, e0Eucl3]
  · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 3 = (v - t • e0Eucl3) 2
    rw [hact]; simp [rapidityToMom, e0Eucl3]

lemma rapidityLpEquiv_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    rapidityLpEquiv hm (boostOneParticle hm t ψ) =
      Lp.compMeasurePreservingₗᵢ ℂ (fun v : EuclideanSpace ℝ (Fin 3) => v - t • e0Eucl3)
        (measurePreserving_sub_right volume (t • e0Eucl3)) (rapidityLpEquiv hm ψ) := by
  apply Lp.ext
  filter_upwards [rapidityLpEquiv_coeFn hm (boostOneParticle hm t ψ),
    ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
      ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae_eq_comp
        (scalarOneParticleUnitary_coeFn hm ⟨boost01SL2C t, 0⟩ ψ)),
    Lp.coeFn_compMeasurePreserving (rapidityLpEquiv hm ψ) (measurePreserving_sub_right volume (t • e0Eucl3)),
    (measurePreserving_sub_right volume (t • e0Eucl3)).quasiMeasurePreserving.ae_eq_comp
      (rapidityLpEquiv_coeFn hm ψ)] with v h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h3 h4
  change (rapidityLpEquiv hm (boostOneParticle hm t ψ)) v =
    (Lp.compMeasurePreserving (fun v => v - t • e0Eucl3) _ (rapidityLpEquiv hm ψ)) v
  rw [h1, h3, h4]
  have h2' : (boostOneParticle hm t ψ) (rapidityToMom m v) =
      ψ (boostSpatial hm (boost01SL2C t)⁻¹ (rapidityToMom m v)) := by
    simpa [boostOneParticle, minkDot_zero_left] using h2
  rw [h2', boostSpatial_boost01_rapidity hm t v]

/-- **Exact 1-Particle Boost Diagonalization:**
In Fourier-rapidity space, `boostOneParticle hm t` multiplies by `exp(-2 π i t ν₀)`. -/
theorem rapidityFourier1_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (rapidityFourier1 hm (boostOneParticle hm t ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (↑(-2 * Real.pi * t * ξ 0) * I) * rapidityFourier1 hm ψ ξ := by
  have h := lp_fourier_translate (t • e0Eucl3) (rapidityLpEquiv hm ψ)
  rw [← rapidityLpEquiv_boost hm t ψ] at h
  filter_upwards [h] with ξ hξ
  change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquiv hm (boostOneParticle hm t ψ))) ξ = _
  rw [hξ]; congr 3
  have hip : ⟪t • e0Eucl3, ξ⟫_ℝ = t * ξ 0 := by
    rw [inner_smul_left, e0Eucl3, EuclideanSpace.inner_single_left]; simp
  rw [hip]; push_cast; ring

/-- Orthogonal reflection `(η, q₁, q₂) ↦ (η, -q₁, -q₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
def flipTransverse3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  invFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![v 0, -v 1, -v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![v 0, -v 1, -v 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, -v 1, -v 2] : EuclideanSpace ℝ (Fin 3)), norm_nonneg v]

/-- Orthogonal reflection `(ν₀, ξ₁, ξ₂) ↦ (-ν₀, ξ₁, ξ₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
def flipCoord0 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  flipTransverse3.trans (LinearIsometryEquiv.neg ℝ)

@[simp] lemma flipCoord0_zero (ξ : EuclideanSpace ℝ (Fin 3)) : flipCoord0 ξ 0 = -ξ 0 := rfl
@[simp] lemma flipCoord0_one (ξ : EuclideanSpace ℝ (Fin 3)) : flipCoord0 ξ 1 = ξ 1 := by
  change -(-ξ 1) = ξ 1; ring
@[simp] lemma flipCoord0_two (ξ : EuclideanSpace ℝ (Fin 3)) : flipCoord0 ξ 2 = ξ 2 := by
  change -(-ξ 2) = ξ 2; ring
lemma flipCoord0_involutive (ξ : EuclideanSpace ℝ (Fin 3)) : flipCoord0 (flipCoord0 ξ) = ξ := by
  ext i; fin_cases i <;> simp

lemma rapidityLpEquiv_wedgeConj {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    rapidityLpEquiv hm (wedgeConjOneParticle hm ψ) =
      lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving
        (rapidityLpEquiv hm ψ)) := by
  apply Lp.ext
  filter_upwards [rapidityLpEquiv_coeFn hm (wedgeConjOneParticle hm ψ),
    ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
      ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae_eq_comp
        (wedgeConjOneParticle_coeFn hm ψ)),
    lpConj_coeFn volume _,
    Lp.coeFn_compMeasurePreserving (rapidityLpEquiv hm ψ) flipTransverse3.measurePreserving,
    flipTransverse3.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rapidityLpEquiv_coeFn hm ψ)] with v h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h5
  have h4' : (Lp.compMeasurePreservingₗᵢ ℂ flipTransverse3 flipTransverse3.measurePreserving
      (rapidityLpEquiv hm ψ)) v = (rapidityLpEquiv hm ψ) (flipTransverse3 v) := h4
  rw [h1, h2, h3, h4', h5, star_mul']
  have hr : star (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (1 / 2) : ℂ) := Complex.conj_ofReal _
  have hvec : ![rapidityToMom m v 0, -rapidityToMom m v 1, -rapidityToMom m v 2] =
      rapidityToMom m (flipTransverse3 v) := by
    ext i; fin_cases i
    · change transMass m (v 1) (v 2) * Real.sinh (v 0) =
        transMass m (-v 1) (-v 2) * Real.sinh (v 0)
      simp [transMass]
    · rfl
    · rfl
  rw [hr, hvec, mul_comm]

/-- **Exact 1-Particle Wedge Conjugation in Fourier-Rapidity Space:**
`(ℱ₁ (j₁ ψ))(ν₀, ξ₁, ξ₂) = star ((ℱ₁ ψ)(-ν₀, ξ₁, ξ₂))`. -/
theorem rapidityFourier1_wedgeConj {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (rapidityFourier1 hm (wedgeConjOneParticle hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => star (rapidityFourier1 hm ψ (flipCoord0 ξ)) := by
  have h := lp_fourier_conj_linearIsometry flipTransverse3 (rapidityLpEquiv hm ψ)
  rw [← rapidityLpEquiv_wedgeConj hm ψ] at h; exact h

/-! ### Section 3: 1-Particle Modular Operator `δ^{1/2}` and Modular Group `δ^{it}` -/

/-- Positive spectral multiplier `exp(2 π² ν₀)` for the 1-particle modular operator `δ^{1/2}`. -/
def deltaOneHalfWeight (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.exp (2 * Real.pi ^ 2 * ξ 0)

lemma deltaOneHalfWeight_pos (ξ : EuclideanSpace ℝ (Fin 3)) : 0 < deltaOneHalfWeight ξ := Real.exp_pos _
lemma continuous_deltaOneHalfWeight : Continuous deltaOneHalfWeight :=
  Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)
lemma deltaOneHalfWeight_flipCoord0 (ξ : EuclideanSpace ℝ (Fin 3)) :
    deltaOneHalfWeight (flipCoord0 ξ) = (deltaOneHalfWeight ξ)⁻¹ := by
  unfold deltaOneHalfWeight; rw [flipCoord0_zero, ← Real.exp_neg]; congr 1; ring

/-- Domain `dom(δ^{1/2}) ⊆ L²(H_m⁺)` where `e^{2π² ν₀} (ℱ₁ ψ) ∈ L²(ℝ³)`. -/
def deltaOneHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (Lp ℂ 2 (onShellMeasure m)) where
  carrier := { ψ | MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ ξ) 2 volume }
  add_mem' {ψ χ} hψ hχ :=
    (hψ.add hχ).ae_eq (by
      filter_upwards [Lp.coeFn_add (rapidityFourier1 hm ψ) (rapidityFourier1 hm χ)] with ξ hξ
      dsimp only [Pi.add_apply]; rw [map_add, hξ, Pi.add_apply, mul_add])
  zero_mem' := (MemLp.zero (p := 2) (μ := volume)).ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ hξ
    rw [map_zero, hξ]; simp)
  smul_mem' c {ψ} hψ :=
    (hψ.const_mul c).ae_eq (by
      filter_upwards [Lp.coeFn_smul c (rapidityFourier1 hm ψ)] with ξ hξ
      rw [map_smul, hξ, Pi.smul_apply, smul_eq_mul]; ring)

/-- 1-particle positive self-adjoint modular operator `δ^{1/2}` on `deltaOneHalfDomain hm`. -/
def deltaOneHalf {m : ℝ} (hm : 0 < m) : deltaOneHalfDomain hm →ₗ[ℂ] Lp ℂ 2 (onShellMeasure m) where
  toFun ψ := (rapidityFourier1 hm).symm (ψ.2.toLp _)
  map_add' ψ χ := by
    apply (rapidityFourier1 hm).injective
    rw [map_add, (rapidityFourier1 hm).apply_symm_apply, (rapidityFourier1 hm).apply_symm_apply,
      (rapidityFourier1 hm).apply_symm_apply]
    apply Lp.ext
    filter_upwards [(ψ + χ).2.coeFn_toLp, Lp.coeFn_add (ψ.2.toLp _) (χ.2.toLp _),
      ψ.2.coeFn_toLp, χ.2.coeFn_toLp,
      Lp.coeFn_add (rapidityFourier1 hm ψ.1) (rapidityFourier1 hm χ.1)] with ξ h1 ha h2 h3 h4
    change _ = (ψ.2.toLp _ + χ.2.toLp _) ξ
    rw [h1, ha, Pi.add_apply, h2, h3]; change _ * rapidityFourier1 hm (ψ.1 + χ.1) ξ = _
    rw [map_add, h4, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    apply (rapidityFourier1 hm).injective
    rw [map_smul, (rapidityFourier1 hm).apply_symm_apply, (rapidityFourier1 hm).apply_symm_apply]
    apply Lp.ext
    filter_upwards [(c • ψ).2.coeFn_toLp, Lp.coeFn_smul c (ψ.2.toLp _), ψ.2.coeFn_toLp,
      Lp.coeFn_smul c (rapidityFourier1 hm ψ.1)] with ξ h1 hs h2 h3
    simp only [RingHom.id_apply]; rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul]
    change _ * rapidityFourier1 hm (c • ψ.1) ξ = _; rw [map_smul, h3, Pi.smul_apply, smul_eq_mul]; ring

lemma rapidityFourier1_deltaOneHalf {m : ℝ} (hm : 0 < m) (ψ : deltaOneHalfDomain hm) :
    (rapidityFourier1 hm (deltaOneHalf hm ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ.1 ξ := by
  change ((rapidityFourier1 hm ((rapidityFourier1 hm).symm (ψ.2.toLp _))) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] _
  rw [(rapidityFourier1 hm).apply_symm_apply]; exact ψ.2.coeFn_toLp

/-- 1-particle modular unitary group `δ^{it} = u(Λ₁(-2π t))`. -/
def deltaOneIt {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (onShellMeasure m) :=
  boostOneParticle hm (-2 * Real.pi * t)

lemma rapidityFourier1_deltaOneIt {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (rapidityFourier1 hm (deltaOneIt hm t ψ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) * rapidityFourier1 hm ψ ξ := by
  filter_upwards [rapidityFourier1_boost hm (-2 * Real.pi * t) ψ] with ξ hξ
  change (rapidityFourier1 hm (boostOneParticle hm (-2 * Real.pi * t) ψ)) ξ = _
  rw [hξ]; congr 3; push_cast; ring

theorem deltaOneHalf_symm {m : ℝ} (hm : 0 < m) (ψ χ : deltaOneHalfDomain hm) :
    ⟪deltaOneHalf hm ψ, χ.1⟫_ℂ = ⟪ψ.1, deltaOneHalf hm χ⟫_ℂ := by
  rw [← (rapidityFourier1 hm).inner_map_map (deltaOneHalf hm ψ) χ.1,
    ← (rapidityFourier1 hm).inner_map_map ψ.1 (deltaOneHalf hm χ), L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rapidityFourier1_deltaOneHalf hm ψ, rapidityFourier1_deltaOneHalf hm χ] with ξ hψ hχ
  rw [hψ, hχ, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

theorem deltaOneHalf_nonneg {m : ℝ} (hm : 0 < m) (ψ : deltaOneHalfDomain hm) :
    0 ≤ (⟪ψ.1, deltaOneHalf hm ψ⟫_ℂ).re := by
  rw [← (rapidityFourier1 hm).inner_map_map ψ.1 (deltaOneHalf hm ψ), L2.inner_def,
    ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [rapidityFourier1_deltaOneHalf hm ψ] with ξ hψ
  change 0 ≤ (⟪rapidityFourier1 hm ψ.1 ξ, rapidityFourier1 hm (deltaOneHalf hm ψ) ξ⟫_ℂ).re
  rw [hψ, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (deltaOneHalfWeight_pos ξ).le (sq_nonneg _)

theorem deltaOneHalf_injective {m : ℝ} (hm : 0 < m) {ψ : deltaOneHalfDomain hm}
    (h0 : deltaOneHalf hm ψ = 0) : ψ = 0 := by
  apply Subtype.ext; apply (rapidityFourier1 hm).injective
  simp only [ZeroMemClass.coe_zero, map_zero]; apply Lp.ext
  filter_upwards [rapidityFourier1_deltaOneHalf hm ψ,
    Lp.ext_iff.mp (congr_arg (rapidityFourier1 hm) h0),
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2 hz
  have hmul : (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ.1 ξ = 0 := by
    rw [← h1, h2, map_zero, hz]; rfl
  exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (deltaOneHalfWeight_pos ξ).ne') |>.trans hz.symm

/-- **Self-Adjointness of `δ^{1/2}`:** if `⟪δ^{1/2} ψ, χ⟫ = ⟪ψ, η⟫` for all `ψ ∈ dom(δ^{1/2})`,
then `χ ∈ dom(δ^{1/2})` and `δ^{1/2} χ = η`. -/
theorem deltaOneHalf_selfAdjoint {m : ℝ} (hm : 0 < m) {χ η : Lp ℂ 2 (onShellMeasure m)}
    (hadj : ∀ ψ : deltaOneHalfDomain hm, ⟪deltaOneHalf hm ψ, χ⟫_ℂ = ⟪ψ.1, η⟫_ℂ) :
    ∃ hχ : χ ∈ deltaOneHalfDomain hm, deltaOneHalf hm ⟨χ, hχ⟩ = η := by
  have hae_ball : ∀ n : ℕ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (n + 1 : ℝ) →
        (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm χ ξ = rapidityFourier1 hm η ξ := fun n => by
    let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 (n + 1 : ℝ)
    let M : ℝ := Real.exp (2 * Real.pi ^ 2 * (n + 1 : ℝ))
    have hS_meas : MeasurableSet S := measurableSet_closedBall
    have hW_bd : ∀ ξ ∈ S, deltaOneHalfWeight ξ ≤ M := fun ξ hξ => by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h0 : |ξ 0| ≤ (n + 1 : ℝ) := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ξ 0).trans
          (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hξ)
      exact (le_abs_self _).trans h0
    have hmem_ind (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        MemLp (S.indicator g) 2 volume := (Lp.memLp g).indicator hS_meas
    have hmem_dom (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        (rapidityFourier1 hm).symm ((hmem_ind g).toLp _) ∈ deltaOneHalfDomain hm := by
      change MemLp _ 2 volume
      refine ((Lp.memLp g).norm.const_mul M).mono'
        ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [show (rapidityFourier1 hm ((rapidityFourier1 hm).symm ((hmem_ind g).toLp _)) :
          EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] S.indicator g by
        rw [(rapidityFourier1 hm).apply_symm_apply]; exact (hmem_ind g).coeFn_toLp] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
      by_cases hmem : ξ ∈ S
      · rw [Set.indicator_of_mem hmem]; exact mul_le_mul_of_nonneg_right (hW_bd ξ hmem) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hmem, norm_zero, mul_zero]; positivity
    have hdiff_mem : MemLp (fun ξ => S.indicator (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm χ ξ -
        rapidityFourier1 hm η ξ) ξ) 2 volume := by
      have h1 : MemLp (S.indicator (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm χ ξ)) 2 volume :=
        ((Lp.memLp (rapidityFourier1 hm χ)).norm.const_mul M).mono'
          (((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _)).indicator hS_meas) (ae_of_all _ fun ξ => by
          by_cases hmem : ξ ∈ S
          · rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
            exact mul_le_mul_of_nonneg_right (hW_bd ξ hmem) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
      exact (h1.sub ((Lp.memLp (rapidityFourier1 hm η)).indicator hS_meas)).ae_eq
        (ae_of_all _ fun ξ => by by_cases hmem : ξ ∈ S <;> simp [hmem])
    set d : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := hdiff_mem.toLp _
    have hd_zero : d = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
      have hψ := hadj ⟨(rapidityFourier1 hm).symm ((hmem_ind d).toLp _), hmem_dom d⟩
      rw [← (rapidityFourier1 hm).inner_map_map _ χ, ← (rapidityFourier1 hm).inner_map_map _ η,
        L2.inner_def, L2.inner_def] at hψ
      rw [L2.inner_def]
      have h1 : ∫ ξ, ⟪d ξ, d ξ⟫_ℂ = (∫ ξ, ⟪(rapidityFourier1 hm (deltaOneHalf hm
          ⟨(rapidityFourier1 hm).symm ((hmem_ind d).toLp _), hmem_dom d⟩)) ξ, rapidityFourier1 hm χ ξ⟫_ℂ) -
          (∫ ξ, ⟪(rapidityFourier1 hm ((rapidityFourier1 hm).symm ((hmem_ind d).toLp _))) ξ, rapidityFourier1 hm η ξ⟫_ℂ) := by
        rw [← integral_sub (L2.integrable_inner (𝕜 := ℂ) _ _) (L2.integrable_inner (𝕜 := ℂ) _ _)]
        refine integral_congr_ae ?_
        filter_upwards [hdiff_mem.coeFn_toLp,
          rapidityFourier1_deltaOneHalf hm ⟨(rapidityFourier1 hm).symm ((hmem_ind d).toLp _), hmem_dom d⟩,
          show (rapidityFourier1 hm ((rapidityFourier1 hm).symm ((hmem_ind d).toLp _)) :
              EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] S.indicator d by
            rw [(rapidityFourier1 hm).apply_symm_apply]; exact (hmem_ind d).coeFn_toLp] with ξ hd1 hδ1 hi1
        rw [hδ1, hi1, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply]
        by_cases hmem : ξ ∈ S
        · rw [Set.indicator_of_mem hmem, hd1, Set.indicator_of_mem hmem, map_mul, Complex.conj_ofReal]; ring
        · rw [Set.indicator_of_notMem hmem, hd1, Set.indicator_of_notMem hmem]; simp
      rw [h1, hψ, sub_self]
    filter_upwards [Lp.ext_iff.mp hd_zero, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      hdiff_mem.coeFn_toLp] with ξ h1 h2 h3 hmem
    have h0 : S.indicator (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm χ ξ -
        rapidityFourier1 hm η ξ) ξ = 0 := by rw [← h3, h1, h2]; rfl
    rw [Set.indicator_of_mem hmem, sub_eq_zero] at h0; exact h0
  have hae : (fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm χ ξ) =ᵐ[volume] rapidityFourier1 hm η := by
    filter_upwards [ae_all_iff.mpr hae_ball] with ξ hξ
    obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
    exact hξ n (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
  have hχ : χ ∈ deltaOneHalfDomain hm := (Lp.memLp (rapidityFourier1 hm η)).ae_eq hae.symm
  refine ⟨hχ, (rapidityFourier1 hm).injective (Lp.ext ?_)⟩
  filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨χ, hχ⟩, hae] with ξ h1 h2
  exact h1.trans h2

/-- Closedness of the graph of `δ^{1/2}` (direct corollary of self-adjointness). -/
theorem deltaOneHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
      ∃ h : p.1 ∈ deltaOneHalfDomain hm, deltaOneHalf hm ⟨p.1, h⟩ = p.2 } := by
  refine isClosed_iff_forall_filter.mpr fun p l hl hle hlim => ?_
  have hlim1 : Tendsto (fun q : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) => q.1) l (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim2 : Tendsto (fun q : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) => q.2) l (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  refine deltaOneHalf_selfAdjoint hm fun ψ => ?_
  have h1 : Tendsto (fun q : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) =>
      ⟪deltaOneHalf hm ψ, q.1⟫_ℂ) l (𝓝 ⟪deltaOneHalf hm ψ, p.1⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim1
  have h2 : Tendsto (fun q : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) =>
      ⟪ψ.1, q.2⟫_ℂ) l (𝓝 ⟪ψ.1, p.2⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim2
  have hev : (fun q => ⟪deltaOneHalf hm ψ, q.1⟫_ℂ) =ᶠ[l] (fun q => ⟪ψ.1, q.2⟫_ℂ) :=
    Filter.mem_of_superset (Filter.le_principal_iff.mp hle) fun q ⟨hq, hq2⟩ => by
      change ⟪deltaOneHalf hm ψ, q.1⟫_ℂ = ⟪ψ.1, q.2⟫_ℂ
      rw [← hq2]; exact deltaOneHalf_symm hm ψ ⟨q.1, hq⟩
  exact tendsto_nhds_unique h1 (h2.congr' hev.symm)

private lemma wedgeConj_deltaOneHalf_ae {m : ℝ} (hm : 0 < m) (ψ : deltaOneHalfDomain hm) :
    (fun ξ => (deltaOneHalfWeight ξ : ℂ) *
        rapidityFourier1 hm (wedgeConjOneParticle hm (deltaOneHalf hm ψ)) ξ) =ᵐ[volume]
      rapidityFourier1 hm (wedgeConjOneParticle hm ψ.1) := by
  filter_upwards [rapidityFourier1_wedgeConj hm (deltaOneHalf hm ψ),
    rapidityFourier1_wedgeConj hm ψ.1,
    flipCoord0.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rapidityFourier1_deltaOneHalf hm ψ)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    deltaOneHalfWeight_flipCoord0, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (deltaOneHalfWeight_pos ξ).ne', Complex.ofReal_one, one_mul]

/-- Intertwining: `j₁ · δ^{1/2}` preserves `dom(δ^{1/2})` and squares to the identity. -/
theorem wedgeConj_deltaOneHalf_mem {m : ℝ} (hm : 0 < m) (ψ : deltaOneHalfDomain hm) :
    ∃ hmem : wedgeConjOneParticle hm (deltaOneHalf hm ψ) ∈ deltaOneHalfDomain hm,
      deltaOneHalf hm ⟨wedgeConjOneParticle hm (deltaOneHalf hm ψ), hmem⟩ =
        wedgeConjOneParticle hm ψ.1 := by
  have hmem : wedgeConjOneParticle hm (deltaOneHalf hm ψ) ∈ deltaOneHalfDomain hm :=
    (Lp.memLp (rapidityFourier1 hm (wedgeConjOneParticle hm ψ.1))).ae_eq (wedgeConj_deltaOneHalf_ae hm ψ).symm
  refine ⟨hmem, (rapidityFourier1 hm).injective (Lp.ext ?_)⟩
  filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨_, hmem⟩, wedgeConj_deltaOneHalf_ae hm ψ] with ξ h1 h2
  exact h1.trans h2

lemma deltaOneIt_preserves_domain {m : ℝ} (hm : 0 < m) (t : ℝ) {ψ : Lp ℂ 2 (onShellMeasure m)}
    (hψ : ψ ∈ deltaOneHalfDomain hm) : deltaOneIt hm t ψ ∈ deltaOneHalfDomain hm := by
  have hph : MemLp (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      ((deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ ξ)) 2 volume :=
    ⟨(Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul continuous_const)).aestronglyMeasurable.mul
      hψ.aestronglyMeasurable,
      by rw [eLpNorm_congr_norm_ae (g := fun ξ => (deltaOneHalfWeight ξ : ℂ) * rapidityFourier1 hm ψ ξ)
           (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])]
         exact hψ.eLpNorm_lt_top⟩
  refine hph.ae_eq ?_
  filter_upwards [rapidityFourier1_deltaOneIt hm t ψ] with ξ hξ
  rw [hξ]; ring

lemma deltaOneHalf_deltaOneIt {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : deltaOneHalfDomain hm) :
    deltaOneHalf hm ⟨deltaOneIt hm t ψ.1, deltaOneIt_preserves_domain hm t ψ.2⟩ =
      deltaOneIt hm t (deltaOneHalf hm ψ) := by
  apply (rapidityFourier1 hm).injective; apply Lp.ext
  filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨deltaOneIt hm t ψ.1, deltaOneIt_preserves_domain hm t ψ.2⟩,
    rapidityFourier1_deltaOneIt hm t ψ.1,
    rapidityFourier1_deltaOneIt hm t (deltaOneHalf hm ψ),
    rapidityFourier1_deltaOneHalf hm ψ] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

/-- Closedness of the graph of `j₁ · δ^{1/2}` in `ℋ₁ × ℋ₁`. -/
theorem wedgeConj_deltaOneHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
      ∃ h : p.1 ∈ deltaOneHalfDomain hm, wedgeConjOneParticle hm (deltaOneHalf hm ⟨p.1, h⟩) = p.2 } := by
  have heq : { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
      ∃ h : p.1 ∈ deltaOneHalfDomain hm, wedgeConjOneParticle hm (deltaOneHalf hm ⟨p.1, h⟩) = p.2 } =
      (fun p => (p.1, wedgeConjOneParticle hm p.2)) ⁻¹'
        { p | ∃ h : p.1 ∈ deltaOneHalfDomain hm, deltaOneHalf hm ⟨p.1, h⟩ = p.2 } := by
    ext ⟨u, v⟩; change (∃ h, _) ↔ (∃ h, _)
    constructor
    · rintro ⟨h, hq⟩; exact ⟨h, by dsimp only at hq ⊢; rw [← hq, wedgeConjOneParticle_involutive]⟩
    · rintro ⟨h, he⟩; exact ⟨h, by dsimp only at he ⊢; rw [he, wedgeConjOneParticle_involutive]⟩
  rw [heq]
  exact (deltaOneHalf_closed hm).preimage (continuous_fst.prodMk ((wedgeConjOneParticle hm).continuous.comp continuous_snd))

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
