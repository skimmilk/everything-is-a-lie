/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.ComplexLorentzGroup
import EverythingIsALie.Spacetime.Wightman.ForwardLightCone
import EverythingIsALie.Spacetime.Wigner.L2Representations
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 4D Free Massive Klein–Gordon Wightman 2-Point Function & Backward-Tube Kernel

Constructs the concrete, non-vacuous 4D free massive Klein–Gordon 2-point kernel and smeared
Wightman 2-point function (`m > 0`) on the Lorentz-invariant mass hyperboloid `H_m⁺`:

1. **On-Shell Measure & Backward-Tube Kernel `freeScalarW2Kernel`:** Reuses `lorentzInvMeasure m`
   (`d³p / (2 ω_m(p))`), proves exponential decay integrability on the backward tube `Im(z) ∈ -V₊`,
   exact `SL(2, ℂ)` Lorentz invariance, purely spatial kernel microcausality (`ξ₀ = 0`), and
   covariant spacelike kernel symmetry for every spacelike `ξ` (`minkowskiQuad ξ < 0`).
2. **Smeared Wightman 2-Point Function `freeScalarW2`:** Exact 4D Fourier transform `fourier4D` and
   on-shell pairing proving positive definiteness, strict non-triviality on the 4D Gaussian witness
   `gaussianTest4D`, exact `PoincareCover` invariance, spectral condition on `ClosedForwardCone`,
   and the genuine spacetime Klein–Gordon PDE `(□ + m²) W₂ = 0` via coordinate integration by parts.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: On-Shell Mass Hyperboloid, Complex Pairing, & Exponential Integrability -/

/-- Relativistic on-shell energy `ω_m(p) = √(m² + ‖p‖²)` and on-shell 4-momentum `(ω_m(p), p)`. -/
abbrev omegaMass (m : ℝ) (p : Fin 3 → ℝ) : ℝ := massShellEnergy m p
def onShellFourMom {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Momentum := (massShellChart hm p).1
/-- Lorentz-invariant measure `d³p / (2 ω_m(p))` on `ℝ³`. -/
abbrev onShellMeasure (m : ℝ) : Measure (Fin 3 → ℝ) := lorentzInvMeasure m
/-- Real-complex Minkowski pairing `p · z = p₀ z₀ - p₁ z₁ - p₂ z₂ - p₃ z₃`. -/
def minkowskiPairRC (p : Momentum) (z : Fin 4 → ℂ) : ℂ := minkowskiBilinC (fun μ => (p μ : ℂ)) z

@[simp] lemma onShellFourMom_zero {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : onShellFourMom hm p 0 = omegaMass m p :=
  massShellChart_zero hm p
@[simp] lemma onShellFourMom_succ {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (i : Fin 3) : onShellFourMom hm p i.succ = p i :=
  massShellChart_succ hm p i
@[simp] lemma onShellFourMom_one {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : onShellFourMom hm p 1 = p 0 := onShellFourMom_succ hm p 0
@[simp] lemma onShellFourMom_two {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : onShellFourMom hm p 2 = p 1 := onShellFourMom_succ hm p 1
@[simp] lemma onShellFourMom_three {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : onShellFourMom hm p 3 = p 2 := onShellFourMom_succ hm p 2
lemma onShellFourMom_minkNormSq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : minkNormSq (onShellFourMom hm p) = m ^ 2 :=
  (massShellChart hm p).2.1
lemma onShellFourMom_mem_closedForwardCone {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    onShellFourMom hm p ∈ ClosedForwardCone :=
  ⟨(massShellChart hm p).2.2.le, by rw [show minkowskiQuad (onShellFourMom hm p) = minkNormSq (onShellFourMom hm p) from (minkNormSq_eq _).symm, onShellFourMom_minkNormSq]; positivity⟩
lemma minkowskiPairRC_ofReal (p x : Momentum) : minkowskiPairRC p (fun μ => (x μ : ℂ)) = (minkDot p x : ℂ) := by
  simp [minkowskiPairRC, minkowskiBilinC, minkDot]
lemma re_neg_I_mul_minkowskiPairRC (p : Momentum) (z : Fin 4 → ℂ) :
    (-I * minkowskiPairRC p z).re = minkDot p (fun μ => (z μ).im) := by
  simp [minkowskiPairRC, minkowskiBilinC, minkDot]

/-- Exact bridge `∫ F ∂(onShellMeasure m) = ∫ F(p) * (2 ω_m(p))⁻¹ dp`. -/
theorem integral_onShellMeasure_eq {m : ℝ} (hm : 0 < m) (F : (Fin 3 → ℝ) → ℂ) :
    ∫ p : Fin 3 → ℝ, F p ∂(onShellMeasure m) = ∫ p : Fin 3 → ℝ, F p * ((2 * omegaMass m p : ℝ) : ℂ)⁻¹ := by
  have hm_meas : Measurable fun p : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m p) :=
    (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
  rw [onShellMeasure, lorentzInvMeasure, integral_withDensity_eq_integral_toReal_smul hm_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
  rw [ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le, Complex.real_smul]; simp [invEnergyDensity, mul_comm]

lemma abs_le_omegaMass (m : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) : |p i| ≤ omegaMass m p := by
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  have h1 : p i ^ 2 ≤ ∑ j : Fin 3, p j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg m]

lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) : Integrable (fun x : ℝ => Real.exp (-α * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun (fun x (hx : 0 < x) => by simp [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Iic 0) volume := by
    have hneg : IntegrableOn (fun x : ℝ => Real.exp (-α * |-x|)) (Set.Ioi 0) volume :=
      h1.congr_fun (fun x _ => by simp) measurableSet_Ioi
    have hpre : -(Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
    have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-α * |x|)) (Set.Iio 0) volume := by
      simpa [hpre, neg_neg] using hneg.comp_neg
    exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext x; simp]
  exact h2.union h1

/-- **Exponential Decay Integrability on the Mass Shell:** `e^{-c ω_m(p)}` is integrable for all `c > 0`. -/
theorem integrable_exp_neg_mul_omegaMass {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Integrable (fun p : Fin 3 → ℝ => Real.exp (-c * omegaMass m p)) (onShellMeasure m) := by
  have hdom_vol : Integrable (fun p : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(c / 3) * |p i|)) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-(c / 3) * |x|)) fun _ => integrable_exp_neg_mul_abs (by positivity)
  have hdom : Integrable (fun p : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(c / 3) * |p i|)) (onShellMeasure m) :=
    (hdom_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)
  refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul (continuous_massShellEnergy m))).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin 3, -(c / 3) * |p i| = -(c / 3) * (|p 0| + |p 1| + |p 2|) := by rw [Fin.sum_univ_three]; ring
  rw [hsum]
  have hle : |p 0| + |p 1| + |p 2| ≤ 3 * omegaMass m p := by linarith [abs_le_omegaMass m p 0, abs_le_omegaMass m p 1, abs_le_omegaMass m p 2]
  nlinarith

def negFin3Equiv : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := (Homeomorph.neg (Fin 3 → ℝ)).toMeasurableEquiv

lemma measurePreserving_neg_onShellMeasure (m : ℝ) :
    MeasurePreserving (fun p : Fin 3 → ℝ => -p) (onShellMeasure m) (onShellMeasure m) := by
  refine ⟨continuous_neg.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply continuous_neg.measurable hs, onShellMeasure, lorentzInvMeasure,
      withDensity_apply _ (continuous_neg.measurable hs), withDensity_apply _ hs]
  have heq : (fun p : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m p)) =
      (fun p => ENNReal.ofReal (invEnergyDensity m p)) ∘ (fun p => -p) := funext fun p => by
    dsimp only [Function.comp_apply]; congr 1; unfold invEnergyDensity massShellEnergy; simp [Fin.sum_univ_three]
  conv_lhs => rw [heq]
  exact (Measure.measurePreserving_neg (volume : Measure (Fin 3 → ℝ))).setLIntegral_comp_preimage_emb
    negFin3Equiv.measurableEmbedding (fun p => ENNReal.ofReal (invEnergyDensity m p)) s

/-! ### Section 2: Backward-Tube Kernel `freeScalarW2Kernel`, Lorentz Invariance, & Spacelike Symmetry -/

/-- Backward tube `Im(z) ∈ -V₊`, ensuring exponential decay `‖e^{-i p·z}‖ ≤ e^{-δ ω_m(p)}`. -/
def InBackwardTube (z : Fin 4 → ℂ) : Prop :=
  0 < -(z 0).im ∧ Real.sqrt (((z 1).im) ^ 2 + ((z 2).im) ^ 2 + ((z 3).im) ^ 2) < -(z 0).im

/-- Exact 4D massive Klein–Gordon Wightman 2-point kernel on the backward tube. -/
def freeScalarW2Kernel {m : ℝ} (hm : 0 < m) (z : Fin 4 → ℂ) : ℂ :=
  ∫ p : Fin 3 → ℝ, Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p) z) ∂(onShellMeasure m)

theorem integrable_freeScalarW2Kernel {m : ℝ} (hm : 0 < m) {z : Fin 4 → ℂ} (hz : InBackwardTube z) :
    Integrable (fun p : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p) z)) (onShellMeasure m) := by
  set r := Real.sqrt (((z 1).im) ^ 2 + ((z 2).im) ^ 2 + ((z 3).im) ^ 2)
  set δ := -(z 0).im - r
  have hδ : 0 < δ := sub_pos.mpr hz.2
  have hcont : Continuous fun p : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p) z) := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    unfold minkowskiPairRC minkowskiBilinC
    simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
    exact ((((Complex.continuous_ofReal.comp (continuous_massShellEnergy m)).mul continuous_const).sub
      ((Complex.continuous_ofReal.comp (continuous_apply 0)).mul continuous_const)).sub
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)).sub
      ((Complex.continuous_ofReal.comp (continuous_apply 2)).mul continuous_const)
  refine (integrable_exp_neg_mul_omegaMass hm hδ).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Complex.norm_exp, re_neg_I_mul_minkowskiPairRC]; refine Real.exp_le_exp.mpr ?_
  have hcs : (p 0 * (z 1).im + p 1 * (z 2).im + p 2 * (z 3).im) ^ 2 ≤
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (((z 1).im) ^ 2 + ((z 2).im) ^ 2 + ((z 3).im) ^ 2) := by
    nlinarith [sq_nonneg (p 0 * (z 2).im - p 1 * (z 1).im), sq_nonneg (p 0 * (z 3).im - p 2 * (z 1).im),
      sq_nonneg (p 1 * (z 3).im - p 2 * (z 2).im)]
  have hnorm_p : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ omegaMass m p ^ 2 := by
    rw [omegaMass, massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm p).le, Fin.sum_univ_three]; linarith [sq_nonneg m]
  have hr2 : r ^ 2 = ((z 1).im) ^ 2 + ((z 2).im) ^ 2 + ((z 3).im) ^ 2 := Real.sq_sqrt (by positivity)
  have hbound : -(p 0 * (z 1).im + p 1 * (z 2).im + p 2 * (z 3).im) ≤ omegaMass m p * r := by
    have hsq : (p 0 * (z 1).im + p 1 * (z 2).im + p 2 * (z 3).im) ^ 2 ≤ (omegaMass m p * r) ^ 2 := by
      rw [mul_pow, hr2]; exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_p (by positivity))
    nlinarith [mul_nonneg (massShellEnergy_pos hm p).le (Real.sqrt_nonneg (((z 1).im) ^ 2 + ((z 2).im) ^ 2 + ((z 3).im) ^ 2))]
  have hdot : minkDot (onShellFourMom hm p) (fun μ => (z μ).im) =
      omegaMass m p * (z 0).im - (p 0 * (z 1).im + p 1 * (z 2).im + p 2 * (z 3).im) := by
    unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]; ring
  rw [hdot]; simp only [δ]; linarith

/-- Complexified `SL(2, ℂ)` action on `ℂ⁴`. -/
def lorentzActC (A : SL2C) (z : Fin 4 → ℂ) : Fin 4 → ℂ := fun μ => ∑ ν : Fin 4, (lorentzMat A μ ν : ℂ) * z ν

lemma minkowskiPairRC_lorentzActC (A : SL2C) (p : Momentum) (z : Fin 4 → ℂ) :
    minkowskiPairRC p (lorentzActC A z) = minkowskiPairRC (sl2Act A⁻¹ p) z := by
  have hre_im : ∀ x : Momentum, minkowskiPairRC p (lorentzActC A (fun μ => (x μ : ℂ))) =
      minkowskiPairRC (sl2Act A⁻¹ p) (fun μ => (x μ : ℂ)) := fun x => by
    have hact : lorentzActC A (fun μ => (x μ : ℂ)) = fun μ => (sl2Act A x μ : ℂ) := funext fun μ => by
      rw [← lorentzMat_mulVec_eq_sl2Act]; simp [lorentzActC, Matrix.mulVec, dotProduct]
    rw [hact, minkowskiPairRC_ofReal, minkowskiPairRC_ofReal, minkDot_comm p, minkDot_sl2Act_left, minkDot_comm]
  have hlin : ∀ u v : Fin 4 → ℂ, lorentzActC A (fun μ => u μ + v μ * I) =
      fun μ => lorentzActC A u μ + lorentzActC A v μ * I := fun u v => funext fun μ => by
    simp only [lorentzActC, mul_add, Finset.sum_add_distrib, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun ν _ => by ring
  have hbilin_add : ∀ q (u v : Fin 4 → ℂ), minkowskiPairRC q (fun μ => u μ + v μ * I) =
      minkowskiPairRC q u + minkowskiPairRC q v * I := fun q u v => by simp [minkowskiPairRC, minkowskiBilinC]; ring
  have hz : z = fun μ => ((z μ).re : ℂ) + ((z μ).im : ℂ) * I := funext fun μ => (Complex.re_add_im (z μ)).symm
  conv_lhs => rw [hz, hlin, hbilin_add]
  conv_rhs => rw [hz, hbilin_add]
  rw [hre_im (fun μ => (z μ).re), hre_im (fun μ => (z μ).im)]

def boostSpatialEquiv {m : ℝ} (hm : 0 < m) (A : SL2C) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := boostSpatial hm A, invFun := boostSpatial hm A⁻¹,
      left_inv := fun q => by rw [← Function.comp_apply (f := boostSpatial hm A⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl,
      right_inv := fun q => by rw [← Function.comp_apply (f := boostSpatial hm A), ← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl,
      continuous_toFun := continuous_boostSpatial hm A, continuous_invFun := continuous_boostSpatial hm A⁻¹ }

/-- **Exact Lorentz Invariance of `freeScalarW2Kernel`.** -/
theorem freeScalarW2Kernel_lorentz_invariant {m : ℝ} (hm : 0 < m) (A : SL2C) (z : Fin 4 → ℂ) :
    freeScalarW2Kernel hm (lorentzActC A z) = freeScalarW2Kernel hm z := by
  unfold freeScalarW2Kernel
  have hpt : (fun p : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p) (lorentzActC A z))) =
      fun p => (fun q : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) z)) (boostSpatial hm A⁻¹ p) := by
    ext p; rw [minkowskiPairRC_lorentzActC]; congr 3; unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
  rw [hpt]
  exact (measurePreserving_boostSpatial hm A⁻¹).integral_comp (boostSpatialEquiv hm A⁻¹).measurableEmbedding
    (fun q => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) z))

/-- Regularized boundary-value 4-vector `ξ - i ε v` and canonical time axis `e₀ = (1, 0, 0, 0)`. -/
def regVec (ξ v : Momentum) (ε : ℝ) : Fin 4 → ℂ := fun μ => (ξ μ : ℂ) - I * (ε : ℂ) * (v μ : ℂ)
def e0Vec : Momentum := ![1, 0, 0, 0]

/-- **Exact Purely Spatial Kernel Microcausality:** for every `ξ` with `ξ₀ = 0` and every `ε`,
`W₂(ξ - i ε e₀) = W₂(-ξ - i ε e₀)`. -/
theorem freeScalarW2Kernel_spatial_symm {m : ℝ} (hm : 0 < m) {ξ : Momentum} (hξ0 : ξ 0 = 0) (ε : ℝ) :
    freeScalarW2Kernel hm (regVec ξ e0Vec ε) = freeScalarW2Kernel hm (regVec (-ξ) e0Vec ε) := by
  unfold freeScalarW2Kernel
  have hpt : (fun p : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm p) (regVec ξ e0Vec ε))) =
      fun p => (fun q : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (regVec (-ξ) e0Vec ε))) (-p) := by
    ext p; congr 2
    have hω : omegaMass m (-p) = omegaMass m p := by unfold omegaMass massShellEnergy; simp [Fin.sum_univ_three]
    simp only [minkowskiPairRC, minkowskiBilinC, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
      onShellFourMom_three, regVec, e0Vec, hξ0, hω, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  rw [hpt]
  exact (measurePreserving_neg_onShellMeasure m).integral_comp negFin3Equiv.measurableEmbedding
    (fun q => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (regVec (-ξ) e0Vec ε)))

/-- **Exact Covariant Spacelike Kernel Microcausality:** for every spacelike `ξ` (`minkowskiQuad ξ < 0`),
there is an explicit `B ∈ SL(2, ℂ)` with `B · ξ = -ξ` fixing the rest-frame timelike axis `v` (`v² = 1, v₀ > 0, v·ξ = 0`),
giving `W₂(ξ - i ε v) = W₂(-ξ - i ε v)` for every `ε`. -/
theorem freeScalarW2Kernel_spacelike_symm {m : ℝ} (hm : 0 < m) {ξ : Momentum} (hξ : minkowskiQuad ξ < 0) :
    ∃ (B : SL2C) (v : Momentum), sl2Act B ξ = -ξ ∧ sl2Act B v = v ∧ minkowskiQuad v = 1 ∧ 0 < v 0 ∧ minkDot v ξ = 0 ∧
      ∀ ε : ℝ, freeScalarW2Kernel hm (regVec ξ v ε) = freeScalarW2Kernel hm (regVec (-ξ) v ε) := by
  have hnorm : minkNormSq ξ < 0 := by simpa [minkNormSq_eq, minkowskiQuad] using hξ
  obtain ⟨A, hA⟩ := sl2Act_tachyonic_transitive hnorm
  let S : SL2C := ⟨!![(0 : ℂ), 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
  let B : SL2C := A * S * A⁻¹; let v : Momentum := sl2Act A e0Vec
  have hS_tach : sl2Act S (tachyonicRep (Real.sqrt (-minkNormSq ξ))) = -tachyonicRep (Real.sqrt (-minkNormSq ξ)) :=
    pauliMat_injective (by rw [pauliMat_sl2Act, pauliMat_neg]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, tachyonicRep, S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply])
  have hS_e0 : sl2Act S e0Vec = e0Vec := pauliMat_injective (by
    rw [pauliMat_sl2Act]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, e0Vec, S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply])
  have hBξ : sl2Act B ξ = -ξ := by rw [← hA]; simp only [B, sl2Act_mul, ← sl2Act_mul A⁻¹ A, inv_mul_cancel, sl2Act_one, hS_tach, sl2Act_neg]
  have hBv : sl2Act B v = v := by simp only [B, v, sl2Act_mul, ← sl2Act_mul A⁻¹ A, inv_mul_cancel, sl2Act_one, hS_e0]
  have hv_quad : minkowskiQuad v = 1 := by
    rw [show minkowskiQuad v = minkNormSq v from (minkNormSq_eq v).symm, sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, e0Vec]
  have hv0 : 0 < v 0 := sl2Act_preserves_future_causal A (by simp [minkNormSq_eq, e0Vec]) (by simp [e0Vec])
  have hv_orth : minkDot v ξ = 0 := by rw [← hA, sl2Act_preserves_minkDot]; simp [minkDot, e0Vec, tachyonicRep]
  refine ⟨B, v, hBξ, hBv, hv_quad, hv0, hv_orth, fun ε => ?_⟩
  have hact : lorentzActC B (regVec ξ v ε) = regVec (-ξ) v ε := funext fun μ => by
    have h1 : ∑ ν : Fin 4, (lorentzMat B μ ν : ℂ) * (ξ ν : ℂ) = ((-ξ) μ : ℂ) := by
      have := congr_fun (lorentzMat_mulVec_eq_sl2Act B ξ) μ; rw [hBξ] at this
      exact_mod_cast by simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ ν : Fin 4, (lorentzMat B μ ν : ℂ) * (v ν : ℂ) = (v μ : ℂ) := by
      have := congr_fun (lorentzMat_mulVec_eq_sl2Act B v) μ; rw [hBv] at this
      exact_mod_cast by simpa [Matrix.mulVec, dotProduct] using this
    simp only [lorentzActC, regVec, mul_sub, Finset.sum_sub_distrib, h1]
    rw [show ∑ ν : Fin 4, (lorentzMat B μ ν : ℂ) * (I * (ε : ℂ) * (v ν : ℂ)) =
        I * (ε : ℂ) * ∑ ν : Fin 4, (lorentzMat B μ ν : ℂ) * (v ν : ℂ) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring, h2]
  rw [← hact, freeScalarW2Kernel_lorentz_invariant]

/-! ### Section 3: 4D Fourier Transform, Smeared `freeScalarW2`, Positivity, Poincaré Invariance, & Klein–Gordon PDE -/

/-- 4D Minkowski Fourier transform `f̂(p) = ∫_{ℝ⁴} e^{i p·x} f(x) d⁴x`, on-shell restriction, conjugation, and Poincaré action. -/
def fourier4D (f : (Fin 4 → ℝ) → ℂ) (p : Momentum) : ℂ := ∫ x : Fin 4 → ℝ, Complex.exp (I * (minkDot p x : ℂ)) * f x
def fourierOnShell {m : ℝ} (hm : 0 < m) (f : (Fin 4 → ℝ) → ℂ) (q : Fin 3 → ℝ) : ℂ := fourier4D f (onShellFourMom hm q)
def conjFn (f : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ := fun x => star (f x)
@[simp] lemma conjFn_conjFn (f : (Fin 4 → ℝ) → ℂ) : conjFn (conjFn f) = f := funext fun x => star_star (f x)
def poincareAct4D (g : PoincareCover) (f : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ := fun x => f (sl2Act g.rot⁻¹ (x - g.trans))

/-- **Exact 4D Massive Klein–Gordon Smeared Wightman 2-Point Function:**
`W₂(f, g) = ∫ d³p / (2 ω_m(p)) · star(f̂(ω_p, p)) · ĝ(ω_p, p)`. -/
def freeScalarW2 {m : ℝ} (hm : 0 < m) (f g : (Fin 4 → ℝ) → ℂ) : ℂ :=
  ∫ q : Fin 3 → ℝ, star (fourierOnShell hm f q) * fourierOnShell hm g q ∂(onShellMeasure m)

theorem freeScalarW2_eq_volume {m : ℝ} (hm : 0 < m) (f g : (Fin 4 → ℝ) → ℂ) :
    freeScalarW2 hm f g = ∫ q : Fin 3 → ℝ, star (fourierOnShell hm f q) * fourierOnShell hm g q * ((2 * omegaMass m q : ℝ) : ℂ)⁻¹ :=
  integral_onShellMeasure_eq hm _

/-- **Positive Definiteness:** `0 ≤ Re W₂(f, f)` for all `f`. -/
theorem freeScalarW2_pos_semidef {m : ℝ} (hm : 0 < m) (f : (Fin 4 → ℝ) → ℂ) : 0 ≤ (freeScalarW2 hm f f).re := by
  by_cases hi : Integrable (fun q : Fin 3 → ℝ => star (fourierOnShell hm f q) * fourierOnShell hm f q) (onShellMeasure m)
  · unfold freeScalarW2; rw [← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_nonneg fun q => ?_
    simpa [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj', Complex.normSq_apply] using Complex.normSq_nonneg (fourierOnShell hm f q)
  · unfold freeScalarW2; rw [integral_undef hi]; simp

/-- Explicit 4D Gaussian test function `f₀(x) = exp(-∑_μ x_μ²)`. -/
def gaussianTest4D (x : Fin 4 → ℝ) : ℂ := (Real.exp (-(∑ μ : Fin 4, x μ ^ 2)) : ℂ)

theorem fourier4D_gaussianTest4D (p : Momentum) :
    fourier4D gaussianTest4D p = ((Real.pi ^ 2 * Real.exp (-(∑ μ : Fin 4, p μ ^ 2) / 4) : ℝ) : ℂ) := by
  have h1d : ∀ a : ℝ, ∫ t : ℝ, Complex.exp (I * ((a * t : ℝ) : ℂ)) * (Real.exp (-(t ^ 2)) : ℂ) =
      ((Real.sqrt Real.pi * Real.exp (-(a ^ 2) / 4) : ℝ) : ℂ) := fun a => by
    have h := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (a : ℂ)
    have hpt : (fun t : ℝ => Complex.exp (I * ((a * t : ℝ) : ℂ)) * (Real.exp (-(t ^ 2)) : ℂ)) =
        fun t : ℝ => Complex.exp (I * (a : ℂ) * (t : ℂ)) * Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2) := funext fun t => by
      rw [Complex.ofReal_exp]; push_cast; simp [mul_assoc]
    rw [hpt, h]
    have hpi : ((Real.pi : ℂ) / 1) ^ ((1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
      rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
    rw [hpi, Complex.ofReal_mul, Complex.ofReal_exp]; congr 1; push_cast; ring_nf
  have hfac : (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * gaussianTest4D x) =
      fun x => ∏ μ : Fin 4, (Complex.exp (I * (((etaDiag μ * p μ) * x μ : ℝ) : ℂ)) * (Real.exp (-(x μ ^ 2)) : ℂ)) := funext fun x => by
    rw [Fin.prod_univ_four]; simp only [gaussianTest4D, minkDot, Fin.sum_univ_four]
    have he0 : etaDiag 0 = 1 := rfl; have he1 : etaDiag 1 = -1 := rfl
    have he2 : etaDiag 2 = -1 := rfl; have he3 : etaDiag 3 = -1 := rfl
    rw [he0, he1, he2, he3]
    simp_rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [fourier4D, hfac, volume_pi, integral_fintype_prod_eq_prod (f := fun μ t => Complex.exp (I * (((etaDiag μ * p μ) * t : ℝ) : ℂ)) * (Real.exp (-(t ^ 2)) : ℂ))]
  simp_rw [h1d]; rw [Fin.prod_univ_four]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have he0 : etaDiag 0 = 1 := rfl; have he1 : etaDiag 1 = -1 := rfl
  have he2 : etaDiag 2 = -1 := rfl; have he3 : etaDiag 3 = -1 := rfl
  rw [he0, he1, he2, he3]; simp only [Fin.sum_univ_four, ← Complex.ofReal_mul]
  congr 1; calc
    Real.sqrt Real.pi * Real.exp (-(1 * p 0) ^ 2 / 4) * (Real.sqrt Real.pi * Real.exp (-(-1 * p 1) ^ 2 / 4)) *
      (Real.sqrt Real.pi * Real.exp (-(-1 * p 2) ^ 2 / 4)) * (Real.sqrt Real.pi * Real.exp (-(-1 * p 3) ^ 2 / 4))
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (Real.exp (-(1 * p 0) ^ 2 / 4) * Real.exp (-(-1 * p 1) ^ 2 / 4) * Real.exp (-(-1 * p 2) ^ 2 / 4) * Real.exp (-(-1 * p 3) ^ 2 / 4)) := by ring
    _ = Real.pi ^ 2 * Real.exp (-(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / 4) := by
          rw [hsq, ← sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

lemma memLp_fourierOnShell_gaussian {m : ℝ} (hm : 0 < m) :
    MemLp (fourierOnShell hm gaussianTest4D) 2 (onShellMeasure m) := by
  have heq : fourierOnShell hm gaussianTest4D =
      fun q : Fin 3 → ℝ => ((Real.pi ^ 2 * Real.exp (-(m ^ 2) / 4) * Real.exp (-(∑ i : Fin 3, q i ^ 2) / 2) : ℝ) : ℂ) := funext fun q => by
    unfold fourierOnShell; rw [fourier4D_gaussianTest4D]; congr 1
    have h0 : onShellFourMom hm q 0 ^ 2 = m ^ 2 + ∑ i : Fin 3, q i ^ 2 := by
      rw [onShellFourMom_zero, omegaMass, massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm q).le]
    rw [Fin.sum_univ_four, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three, h0, Fin.sum_univ_three, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  have hcont : Continuous fun q : Fin 3 → ℝ => ((Real.pi ^ 2 * Real.exp (-(m ^ 2) / 4) * Real.exp (-(∑ i : Fin 3, q i ^ 2) / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg.div_const 2)))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hsq : (fun q : Fin 3 → ℝ => ‖((Real.pi ^ 2 * Real.exp (-(m ^ 2) / 4) * Real.exp (-(∑ i : Fin 3, q i ^ 2) / 2) : ℝ) : ℂ)‖ ^ 2) =
      fun q => (Real.pi ^ 2 * Real.exp (-(m ^ 2) / 4)) ^ 2 * ∏ i : Fin 3, Real.exp (-1 * q i ^ 2) := funext fun q => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, sq (Real.exp _), ← Real.exp_add, ← Real.exp_sum]
    congr 2; rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hsq]
  have hint_vol : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-1 * q i ^ 2)) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-1 * x ^ 2)) fun _ => integrable_exp_neg_mul_sq one_pos
  exact ((hint_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)).const_mul _

/-- **Strict Non-Triviality:** `0 < Re W₂(gaussianTest4D, gaussianTest4D)`. -/
theorem freeScalarW2_gaussian_pos {m : ℝ} (hm : 0 < m) : 0 < (freeScalarW2 hm gaussianTest4D gaussianTest4D).re := by
  have hint : Integrable (fun q : Fin 3 → ℝ => star (fourierOnShell hm gaussianTest4D q) * fourierOnShell hm gaussianTest4D q) (onShellMeasure m) :=
    ((memLp_fourierOnShell_gaussian hm).star).integrable_mul (memLp_fourierOnShell_gaussian hm)
  unfold freeScalarW2; rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  have hpos_pt : ∀ q : Fin 3 → ℝ, 0 < (star (fourierOnShell hm gaussianTest4D q) * fourierOnShell hm gaussianTest4D q).re := fun q => by
    unfold fourierOnShell; rw [fourier4D_gaussianTest4D]; simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  have hball_pos : (0 : ℝ≥0∞) < onShellMeasure m (Metric.ball 0 1) := by
    rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
    rw [hsupp, Set.univ_inter]
    exact Metric.measure_ball_pos volume 0 one_pos
  have hne : ¬ (fun q => (star (fourierOnShell hm gaussianTest4D q) * fourierOnShell hm gaussianTest4D q).re) =ᵐ[onShellMeasure m] 0 := by
    intro h0; have hzero : onShellMeasure m Set.univ = 0 := measure_mono_null (fun q _ hq => (hpos_pt q).ne' hq) h0
    exact hball_pos.ne' (le_antisymm (hzero ▸ measure_mono (Set.subset_univ _)) bot_le)
  exact lt_of_le_of_ne (integral_nonneg fun q => (hpos_pt q).le) fun h =>
    hne ((integral_eq_zero_iff_of_nonneg (fun q => (hpos_pt q).le) hint.re).mp h.symm)

/-- **4D Fourier Covariance under Poincaré Transformations:** `f̂_{g · f}(p) = e^{i a · p} f̂(A⁻¹ p)`. -/
theorem fourier4D_poincareAct4D (g : PoincareCover) (f : (Fin 4 → ℝ) → ℂ) (p : Momentum) :
    fourier4D (poincareAct4D g f) p = Complex.exp (I * (minkDot g.trans p : ℂ)) * fourier4D f (sl2Act g.rot⁻¹ p) := by
  let L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun y => sl2Act g.rot y, invFun := fun y => sl2Act g.rot⁻¹ y,
      map_add' := fun _ _ => sl2Act_add _ _ _, map_smul' := fun _ _ => sl2Act_smul _ _ _,
      left_inv := fun y => by dsimp only; rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one],
      right_inv := fun y => by dsimp only; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] }
  have hdet : LinearMap.det (L.symm.toLinearMap) = 1 := by
    have hmat : L.symm.toLinearMap = Matrix.toLin' (lorentzMat g.rot⁻¹) := LinearMap.ext fun y => (lorentzMat_mulVec_eq_sl2Act g.rot⁻¹ y).symm
    rw [hmat, LinearMap.det_toLin', lorentzMat_det]
  have hmeasL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have hmpL : MeasurePreserving L volume volume := by
    refine ⟨hmeasL, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeasL hs, Measure.addHaar_preimage_linearEquiv volume L s, hdet]; simp
  unfold fourier4D poincareAct4D
  rw [← integral_add_left_eq_self (fun x => Complex.exp (I * (minkDot p x : ℂ)) * f (sl2Act g.rot⁻¹ (x - g.trans))) g.trans]
  have hsub : (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p (g.trans + x) : ℂ)) * f (sl2Act g.rot⁻¹ (g.trans + x - g.trans))) =
      fun x => Complex.exp (I * (minkDot g.trans p : ℂ)) * (Complex.exp (I * (minkDot p x : ℂ)) * f (sl2Act g.rot⁻¹ x)) := funext fun x => by
    rw [add_sub_cancel_left, minkDot_add_right, minkDot_comm p g.trans]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  rw [hsub, integral_const_mul]; congr 1
  rw [← hmpL.integral_comp L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => Complex.exp (I * (minkDot p x : ℂ)) * f (sl2Act g.rot⁻¹ x))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change Complex.exp (I * (minkDot p (sl2Act g.rot y) : ℂ)) * f (sl2Act g.rot⁻¹ (sl2Act g.rot y)) = _
  rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one, minkDot_comm p, minkDot_sl2Act_left, minkDot_comm]

/-- **Exact Poincaré Invariance of `freeScalarW2`.** -/
theorem freeScalarW2_poincare_invariant {m : ℝ} (hm : 0 < m) (g : PoincareCover) (f h : (Fin 4 → ℝ) → ℂ) :
    freeScalarW2 hm (poincareAct4D g f) (poincareAct4D g h) = freeScalarW2 hm f h := by
  unfold freeScalarW2 fourierOnShell
  have hpt : (fun q : Fin 3 → ℝ => star (fourier4D (poincareAct4D g f) (onShellFourMom hm q)) *
        fourier4D (poincareAct4D g h) (onShellFourMom hm q)) =
      fun q => (fun q' : Fin 3 → ℝ => star (fourier4D f (onShellFourMom hm q')) * fourier4D h (onShellFourMom hm q')) (boostSpatial hm g.rot⁻¹ q) := by
    ext q; simp only [fourier4D_poincareAct4D, star_mul]
    have hphase : star (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ))) *
        Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]
    have hshell : sl2Act g.rot⁻¹ (onShellFourMom hm q) = onShellFourMom hm (boostSpatial hm g.rot⁻¹ q) := by
      unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
    rw [hshell]; calc
      star (fourier4D f (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q))) * star (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ))) *
          (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) * fourier4D h (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q)))
          = (star (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ))) * Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ))) *
              (star (fourier4D f (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q))) * fourier4D h (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q))) := by ring
      _ = _ := by rw [hphase, one_mul]
  rw [hpt]
  exact (measurePreserving_boostSpatial hm g.rot⁻¹).integral_comp (boostSpatialEquiv hm g.rot⁻¹).measurableEmbedding
    (fun q => star (fourier4D f (onShellFourMom hm q)) * fourier4D h (onShellFourMom hm q))

/-- **Spectral Condition:** `W₂(f, g) = 0` whenever `f̂` vanishes on the closed forward cone `V̄₊`. -/
theorem freeScalarW2_spectral_condition {m : ℝ} (hm : 0 < m) {f g : (Fin 4 → ℝ) → ℂ}
    (hf : ∀ p ∈ ClosedForwardCone, fourier4D f p = 0) : freeScalarW2 hm f g = 0 := by
  unfold freeScalarW2 fourierOnShell
  have hzero : ∀ q : Fin 3 → ℝ, star (fourier4D f (onShellFourMom hm q)) * fourier4D g (onShellFourMom hm q) = 0 := fun q => by
    rw [hf _ (onShellFourMom_mem_closedForwardCone hm q), star_zero, zero_mul]
  rw [integral_congr_ae (ae_of_all _ hzero), integral_zero]

/-- Coordinate partial derivative `∂_μ f` and 4D Klein–Gordon differential operator `(□ + m²) f`. -/
def coordDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)
def kleinGordonOp (m : ℝ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  coordDeriv 0 (coordDeriv 0 f) x - coordDeriv 1 (coordDeriv 1 f) x -
    coordDeriv 2 (coordDeriv 2 f) x - coordDeriv 3 (coordDeriv 3 f) x + ((m ^ 2 : ℝ) : ℂ) * f x

private lemma integrable_phase_mul_4D (p : Momentum) {h : (Fin 4 → ℝ) → ℂ} (hh : Integrable h volume) :
    Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * h x) volume :=
  hh.norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
      (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))).aestronglyMeasurable).mul
    hh.aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- Genuine 4D integration by parts: `fourier4D (∂_μ f) p = -i η_{μμ} p_μ · fourier4D f p`. -/
theorem fourier4D_coordDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (p : Momentum)
    (hdiff : ∀ x : Fin 4 → ℝ, Differentiable ℝ (fun t : ℝ => f (Function.update x μ t)))
    (hf : Integrable f volume) (hdf : Integrable (coordDeriv μ f) volume) :
    fourier4D (coordDeriv μ f) p = -I * ((etaDiag μ * p μ : ℝ) : ℂ) * fourier4D f p := by
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin 4 => (volume : Measure ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) μ).symm
  have hfi : Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * f x) (Measure.pi fun _ => volume) := by
    rw [← volume_pi]; exact integrable_phase_mul_4D p hf
  have hdfi : Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv μ f x) (Measure.pi fun _ => volume) := by
    rw [← volume_pi]; exact integrable_phase_mul_4D p hdf
  have hfi_p := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  have hdfi_p := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hdfi
  unfold fourier4D; rw [volume_pi]
  rw [← hmp.integral_comp' (g := fun x => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv μ f x),
      ← hmp.integral_comp' (g := fun x => Complex.exp (I * (minkDot p x : ℂ)) * f x),
      integral_prod_symm (fun z => Complex.exp (I * (minkDot p (e.symm z) : ℂ)) * coordDeriv μ f (e.symm z)) hdfi_p,
      integral_prod_symm (fun z => Complex.exp (I * (minkDot p (e.symm z) : ℂ)) * f (e.symm z)) hfi_p, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hfi_p.prod_left_ae, hdfi_p.prod_left_ae] with y hfy hdfy
  set x0 : Fin 4 → ℝ := e.symm (0, y)
  have hupd : ∀ t : ℝ, e.symm (t, y) = Function.update x0 μ t := fun t => by
    ext ν; by_cases hν : ν = μ
    · subst hν; simp [x0, e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν; simp [x0, e]
  have hx0 : x0 μ = 0 := by simp [x0, e]
  have hdot : ∀ t : ℝ, minkDot p (Function.update x0 μ t) = minkDot p x0 + etaDiag μ * p μ * t := fun t => by
    fin_cases μ
    · have h0 : x0 0 = 0 := hx0; simp [minkDot, etaDiag, Function.update, h0]; ring
    · have h1 : x0 1 = 0 := hx0; simp [minkDot, etaDiag, Function.update, h1]; ring
    · have h2 : x0 2 = 0 := hx0; simp [minkDot, etaDiag, Function.update, h2]; ring
    · have h3 : x0 3 = 0 := hx0; simp [minkDot, etaDiag, Function.update, h3]; ring
  have hderiv_u : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (I * (minkDot p (Function.update x0 μ s) : ℂ)))
      (I * ((etaDiag μ * p μ : ℝ) : ℂ) * Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => I * (minkDot p (Function.update x0 μ s) : ℂ)) (I * ((etaDiag μ * p μ : ℝ) : ℂ)) t := by
      have hlin : (fun s : ℝ => I * (minkDot p (Function.update x0 μ s) : ℂ)) =
          fun s : ℝ => I * (minkDot p x0 : ℂ) + (I * ((etaDiag μ * p μ : ℝ) : ℂ)) * (s : ℂ) := funext fun s => by rw [hdot s]; push_cast; ring
      rw [hlin]
      have hadd := (hasDerivAt_const t (I * (minkDot p x0 : ℂ))).add ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * ((etaDiag μ * p μ : ℝ) : ℂ)))
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, mul_one] at hadd; exact hadd
    simpa [mul_comm] using h1.cexp
  have hderiv_v : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (Function.update x0 μ s)) (coordDeriv μ f (Function.update x0 μ t)) t := fun t => by
    have hcd : coordDeriv μ f (Function.update x0 μ t) = deriv (fun s : ℝ => f (Function.update x0 μ s)) t := by
      unfold coordDeriv; simp [Function.update_idem]
    rw [hcd]; exact (hdiff x0 t).hasDerivAt
  have huv' : Integrable (fun t : ℝ => Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ)) * coordDeriv μ f (Function.update x0 μ t)) volume :=
    hdfy.congr (ae_of_all _ fun t => by simp [hupd])
  have huv : Integrable (fun t : ℝ => Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ)) * f (Function.update x0 μ t)) volume :=
    hfy.congr (ae_of_all _ fun t => by simp [hupd])
  have hu'v : Integrable (fun t : ℝ => (I * ((etaDiag μ * p μ : ℝ) : ℂ) * Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ))) * f (Function.update x0 μ t)) volume :=
    (huv.const_mul (I * ((etaDiag μ * p μ : ℝ) : ℂ))).congr (ae_of_all _ fun t => by ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hderiv_u t) (fun t _ => hderiv_v t) huv' hu'v huv
  rw [show ∫ t : ℝ, Complex.exp (I * (minkDot p (e.symm (t, y)) : ℂ)) * coordDeriv μ f (e.symm (t, y)) =
        ∫ t : ℝ, Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ)) * coordDeriv μ f (Function.update x0 μ t) from
      integral_congr_ae (ae_of_all _ fun t => by simp [hupd]),
      show ∫ t : ℝ, Complex.exp (I * (minkDot p (e.symm (t, y)) : ℂ)) * f (e.symm (t, y)) =
        ∫ t : ℝ, Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ)) * f (Function.update x0 μ t) from
      integral_congr_ae (ae_of_all _ fun t => by simp [hupd]), hibp,
      show ∫ t : ℝ, (I * ((etaDiag μ * p μ : ℝ) : ℂ) * Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ))) * f (Function.update x0 μ t) =
        I * ((etaDiag μ * p μ : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (I * (minkDot p (Function.update x0 μ t) : ℂ)) * f (Function.update x0 μ t) by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun t => by ring)]; ring

/-- **Exact Klein–Gordon PDE:** `(□ + m²) W₂ = 0` for any `C²` integrable test function `f`. -/
theorem freeScalarW2_klein_gordon {m : ℝ} (hm : 0 < m) (f g : (Fin 4 → ℝ) → ℂ)
    (hf : Integrable f volume)
    (hdiff1 : ∀ μ x, Differentiable ℝ (fun t : ℝ => f (Function.update x μ t)))
    (hd1 : ∀ μ, Integrable (coordDeriv μ f) volume)
    (hdiff2 : ∀ μ x, Differentiable ℝ (fun t : ℝ => coordDeriv μ f (Function.update x μ t)))
    (hd2 : ∀ μ, Integrable (coordDeriv μ (coordDeriv μ f)) volume) :
    freeScalarW2 hm (kleinGordonOp m f) g = 0 ∧ freeScalarW2 hm g (kleinGordonOp m f) = 0 := by
  have hfourier : ∀ p : Momentum, fourier4D (kleinGordonOp m f) p = ((m ^ 2 - minkNormSq p : ℝ) : ℂ) * fourier4D f p := fun p => by
    have h2 : ∀ μ : Fin 4, fourier4D (coordDeriv μ (coordDeriv μ f)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := fun μ => by
      rw [fourier4D_coordDeriv μ _ p (hdiff2 μ) (hd1 μ) (hd2 μ), fourier4D_coordDeriv μ f p (hdiff1 μ) hf (hd1 μ)]
      have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
      have hsq : (-I * ((etaDiag μ * p μ : ℝ) : ℂ)) * (-I * ((etaDiag μ * p μ : ℝ) : ℂ)) = -((p μ ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq - (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
      rw [← mul_assoc, hsq]
    let g0 : (Fin 4 → ℝ) → ℂ := fun x => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv 0 (coordDeriv 0 f) x
    let g1 : (Fin 4 → ℝ) → ℂ := fun x => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv 1 (coordDeriv 1 f) x
    let g2 : (Fin 4 → ℝ) → ℂ := fun x => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv 2 (coordDeriv 2 f) x
    let g3 : (Fin 4 → ℝ) → ℂ := fun x => Complex.exp (I * (minkDot p x : ℂ)) * coordDeriv 3 (coordDeriv 3 f) x
    let g4 : (Fin 4 → ℝ) → ℂ := fun x => ((m ^ 2 : ℝ) : ℂ) * (Complex.exp (I * (minkDot p x : ℂ)) * f x)
    have hi0 : Integrable g0 volume := integrable_phase_mul_4D p (hd2 0)
    have hi1 : Integrable g1 volume := integrable_phase_mul_4D p (hd2 1)
    have hi2 : Integrable g2 volume := integrable_phase_mul_4D p (hd2 2)
    have hi3 : Integrable g3 volume := integrable_phase_mul_4D p (hd2 3)
    have hi4 : Integrable g4 volume := (integrable_phase_mul_4D p hf).const_mul _
    unfold fourier4D kleinGordonOp
    have hlin : (fun x => Complex.exp (I * (minkDot p x : ℂ)) * (coordDeriv 0 (coordDeriv 0 f) x - coordDeriv 1 (coordDeriv 1 f) x -
          coordDeriv 2 (coordDeriv 2 f) x - coordDeriv 3 (coordDeriv 3 f) x + ((m ^ 2 : ℝ) : ℂ) * f x)) =
        fun x => (((g0 x - g1 x) - g2 x) - g3 x) + g4 x := funext fun x => by simp only [g0, g1, g2, g3, g4]; ring
    have hi01 : Integrable (fun x => g0 x - g1 x) volume := hi0.sub hi1
    have hi012 : Integrable (fun x => g0 x - g1 x - g2 x) volume := hi01.sub hi2
    have hi0123 : Integrable (fun x => g0 x - g1 x - g2 x - g3 x) volume := hi012.sub hi3
    rw [hlin, integral_add hi0123 hi4, integral_sub hi012 hi3, integral_sub hi01 hi2, integral_sub hi0 hi1,
        show ∫ x, g4 x = ((m ^ 2 : ℝ) : ℂ) * fourier4D f p from integral_const_mul _ _]
    change fourier4D (coordDeriv 0 (coordDeriv 0 f)) p - fourier4D (coordDeriv 1 (coordDeriv 1 f)) p -
        fourier4D (coordDeriv 2 (coordDeriv 2 f)) p - fourier4D (coordDeriv 3 (coordDeriv 3 f)) p + ((m ^ 2 : ℝ) : ℂ) * fourier4D f p =
        ((m ^ 2 - minkNormSq p : ℝ) : ℂ) * fourier4D f p
    rw [h2 0, h2 1, h2 2, h2 3, minkNormSq_eq]; push_cast; ring
  have hon : ∀ q : Fin 3 → ℝ, fourierOnShell hm (kleinGordonOp m f) q = 0 := fun q => by
    unfold fourierOnShell; rw [hfourier, onShellFourMom_minkNormSq]; simp
  exact ⟨by unfold freeScalarW2; simp [hon], by unfold freeScalarW2; simp [hon]⟩

end
end EverythingIsALie.Spacetime.WightmanTube