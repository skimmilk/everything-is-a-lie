/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeScalarWightman4D
import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Extended-Tube Analytic Continuation & Massive Scalar Källén–Lehmann 2-Point Kernel

1. **Extended-Tube Principal Square Root & Kernel (`extTubeSqrt`, `freeScalarW2Ext`):** Proves
   `-minkQuadC z ∈ Complex.slitPlane` and `0 < (extTubeSqrt z).re` on all of `ExtendedTube`,
   constructs the `SL(2, ℂ) × SL(2, ℂ)`-invariant massive scalar 2-point kernel
   `freeScalarW2Ext hm z = ∫ e^{-√(-z²) ω_m(q)} dμ_m(q)`, establishes the explicit `108 / (m u³)`
   decay bound (`norm_freeScalarW2Ext_le`), and builds `freeScalarKallenLehmannTwoPoint hm`.
2. **Forward-Tube Analytic Identity (`freeScalarW2Kernel_eq_ext`):** Proves
   `freeScalarW2Kernel hm z = freeScalarW2Ext hm z` for every `z ∈ ForwardTube` via Lorentz
   reduction on purely imaginary timelike points `-i V₊` and 1D complex-analytic continuation
   along `ζ ↦ ζ x - i y`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Extended-Tube Principal Square Root & Massive Källén–Lehmann 2-Point Structure -/

/-- Principal square root `√(-z²)` on `ExtendedTube`. -/
def extTubeSqrt (z : Fin 4 → ℂ) : ℂ := (-minkQuadC z) ^ (1 / 2 : ℂ)

lemma neg_minkQuadC_mem_slitPlane_of_mem_forwardTube {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    -minkQuadC z ∈ Complex.slitPlane := by
  set x : Momentum := fun μ => (z μ).re
  set y : Momentum := fun μ => -(z μ).im
  have hz_eq (μ : Fin 4) : z μ = (x μ : ℂ) - I * (y μ : ℂ) := Complex.ext (by simp [x]) (by simp [y])
  have hre : (-minkQuadC z).re = minkNormSq y - minkNormSq x := by
    simp only [Complex.neg_re, minkQuadC, hz_eq, minkNormSq_eq, sq]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have him : (-minkQuadC z).im = 2 * minkDot x y := by
    simp only [Complex.neg_im, minkQuadC, hz_eq, minkDot, sq]
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [Complex.mem_slitPlane_iff]
  by_cases h0 : (-minkQuadC z).im = 0
  · left; rw [hre]
    have hdot : x 0 * y 0 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
      have : minkDot x y = 0 := by linarith
      unfold minkDot at this; linarith
    have hy2 := hz.2; rw [minkNormSq_eq] at hy2
    have hcs : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
        sq_nonneg (x 2 * y 3 - x 3 * y 2)]
    have hx_le : minkNormSq x ≤ 0 := by
      rw [minkNormSq_eq]; rw [← hdot] at hcs
      have hy0_sq : 0 < y 0 ^ 2 := sq_pos_of_pos hz.1
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), mul_pow (x 0) (y 0) 2]
    linarith [hz.2]
  · exact Or.inr h0

lemma neg_minkQuadC_mem_slitPlane_of_mem_extendedTube {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) :
    -minkQuadC w ∈ Complex.slitPlane := by
  rcases hw with ⟨A, B, z, hz, rfl⟩
  rw [complexLorentzAct_preserves_minkQuadC]
  exact neg_minkQuadC_mem_slitPlane_of_mem_forwardTube hz

lemma re_cpow_half_pos {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) : 0 < (ζ ^ (1 / 2 : ℂ)).re := by
  have hne : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have him : (Complex.log ζ * (1 / 2 : ℂ)).im = ζ.arg / 2 := by simp [Complex.log_im]; ring
  rw [him]; refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have hlt : ζ.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi ζ) fun hpi => by
    have ⟨hr, hi⟩ := Complex.arg_eq_pi_iff.mp hpi
    rcases Complex.mem_slitPlane_iff.mp hζ with hpos | him'
    · linarith
    · exact him' hi
  exact ⟨by linarith [Complex.neg_pi_lt_arg ζ], by linarith⟩

lemma cpow_half_sq {ζ : ℂ} (hζ : ζ ≠ 0) : (ζ ^ (1 / 2 : ℂ)) ^ 2 = ζ := by
  rw [sq, ← Complex.cpow_add _ _ hζ]; norm_num

lemma sqrt_re_le_re_cpow_half {ζ : ℂ} (hζ : 0 < ζ.re) :
    Real.sqrt ζ.re ≤ (ζ ^ (1 / 2 : ℂ)).re := by
  have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζ)
  have hw_pos : 0 < (ζ ^ (1 / 2 : ℂ)).re := re_cpow_half_pos hslit
  have hsq : (ζ ^ (1 / 2 : ℂ)) ^ 2 = ζ := cpow_half_sq (Complex.slitPlane_ne_zero hslit)
  have hre : ζ.re = (ζ ^ (1 / 2 : ℂ)).re ^ 2 - (ζ ^ (1 / 2 : ℂ)).im ^ 2 := by
    have := congr_arg Complex.re hsq; rw [sq, Complex.mul_re] at this; linarith
  rw [← Real.sqrt_sq hw_pos.le]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ζ ^ (1 / 2 : ℂ)).im])

lemma extTubeSqrt_pureImagTime {r : ℝ} (hr : 0 < r) : extTubeSqrt (pureImagTime r) = (r : ℂ) := by
  unfold extTubeSqrt; rw [minkQuadC_pureImagTime, neg_neg, ← Complex.ofReal_pow,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]

lemma extTubeSqrt_re_pos_of_mem_extendedTube {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) :
    0 < (extTubeSqrt w).re := re_cpow_half_pos (neg_minkQuadC_mem_slitPlane_of_mem_extendedTube hw)

/-- Extended-tube massive scalar 2-point kernel `W_ext(z) = ∫ e^{-√(-z²) ω_m(q)} dμ_m(q)`. -/
def freeScalarW2Ext {m : ℝ} (_hm : 0 < m) (z : Fin 4 → ℂ) : ℂ :=
  ∫ q : Fin 3 → ℝ, Complex.exp (-extTubeSqrt z * (omegaMass m q : ℂ)) ∂(onShellMeasure m)

lemma integrable_freeScalarW2Ext_of_re_pos {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun q : Fin 3 → ℝ => Complex.exp (-w * (omegaMass m q : ℂ))) (onShellMeasure m) := by
  have hcont : Continuous fun q : Fin 3 → ℝ => Complex.exp (-w * (omegaMass m q : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_massShellEnergy m)))
  refine (integrable_exp_neg_mul_omegaMass hm hw).mono' hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Complex.norm_exp]; simp

lemma freeScalarW2Ext_covariant {m : ℝ} (hm : 0 < m) (A B : SL2C) (z : Fin 4 → ℂ) :
    freeScalarW2Ext hm (complexLorentzAct A B z) = freeScalarW2Ext hm z := by
  simp only [freeScalarW2Ext, extTubeSqrt, complexLorentzAct_preserves_minkQuadC]

lemma freeScalarW2Ext_neg {m : ℝ} (hm : 0 < m) (z : Fin 4 → ℂ) :
    freeScalarW2Ext hm (-z) = freeScalarW2Ext hm z := by
  simp only [freeScalarW2Ext, extTubeSqrt, minkQuadC_neg]

lemma freeScalarW2Ext_pureImagTime {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    freeScalarW2Ext hm (pureImagTime r) =
      ((∫ q : Fin 3 → ℝ, Real.exp (-r * omegaMass m q) ∂(onShellMeasure m) : ℝ) : ℂ) := by
  unfold freeScalarW2Ext; rw [extTubeSqrt_pureImagTime hr]
  have heq : (fun q : Fin 3 → ℝ => Complex.exp (-(r : ℂ) * (omegaMass m q : ℂ))) =
      fun q => ((Real.exp (-r * omegaMass m q) : ℝ) : ℂ) := funext fun q => by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [heq]; exact Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_omegaMass hm hr)

private lemma integral_exp_neg_mul_abs_eq {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ, Real.exp (-α * |x|) = 2 / α := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * |x|) = 1 / α := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * |x|) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by rw [abs_of_pos hx]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(α⁻¹) * Real.exp (-α * t)) (Real.exp (-α * x)) x :=
      fun x _ => by
        have h := ((hasDerivAt_id x).const_mul (-α)).exp.const_mul (-(α⁻¹))
        refine h.congr_deriv ?_; simp only [id_eq, mul_one, mul_neg, neg_mul, neg_neg]; field_simp [hα.ne']
    have hlim : Tendsto (fun t : ℝ => -(α⁻¹) * Real.exp (-α * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
      simpa using h0.const_mul (-(α⁻¹))
    simpa [one_div] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0) hlim
  have h2 : ∫ x in Set.Iic (0 : ℝ), Real.exp (-α * |x|) = 1 / α := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x => Real.exp (-α * |x|)) (Set.Iio 0)
    rw [show ∫ x in Set.Iio (0 : ℝ), Real.exp (-α * |x|) = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * |x|) from by
      simpa [Set.neg_Iio, abs_neg] using h.symm, h1]
  have hint := integrable_exp_neg_mul_abs hα
  rw [← setIntegral_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext x; simp,
    setIntegral_union (s := Set.Iic 0) (t := Set.Ioi 0)
      (Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2')
      measurableSet_Ioi hint.integrableOn hint.integrableOn, h1, h2]; ring

/-- Uniform `108 / (m u³)` decay bound on `freeScalarW2Ext` whenever `0 < u ≤ Re √(-z²)`. -/
theorem norm_freeScalarW2Ext_le {m u : ℝ} (hm : 0 < m) (hu : 0 < u) {z : Fin 4 → ℂ}
    (hle : u ≤ (extTubeSqrt z).re) : ‖freeScalarW2Ext hm z‖ ≤ 108 / (m * u ^ 3) := by
  have hdom_vol : Integrable (fun p : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(u / 3) * |p i|)) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-(u / 3) * |x|)) fun _ => integrable_exp_neg_mul_abs (by positivity)
  have hdom_sm : Integrable (fun p : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(u / 3) * |p i|))
      (ENNReal.ofReal (1 / (2 * m)) • (volume : Measure (Fin 3 → ℝ))) := hdom_vol.smul_measure ENNReal.ofReal_ne_top
  have hdom : Integrable (fun p : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(u / 3) * |p i|)) (onShellMeasure m) :=
    hdom_sm.mono_measure (lorentzInvMeasure_le_volume hm)
  have hpt : ∀ q : Fin 3 → ℝ, ‖Complex.exp (-extTubeSqrt z * (omegaMass m q : ℂ))‖ ≤
      ∏ i : Fin 3, Real.exp (-(u / 3) * |q i|) := fun q => by
    rw [Complex.norm_exp, ← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    rw [show ∑ i : Fin 3, -(u / 3) * |q i| = -(u / 3) * (|q 0| + |q 1| + |q 2|) by rw [Fin.sum_univ_three]; ring,
      show (-extTubeSqrt z * (omegaMass m q : ℂ)).re = -(extTubeSqrt z).re * omegaMass m q by simp [Complex.mul_re]]
    have h1 : |q 0| + |q 1| + |q 2| ≤ 3 * omegaMass m q := by
      linarith [abs_le_omegaMass m q 0, abs_le_omegaMass m q 1, abs_le_omegaMass m q 2]
    nlinarith [massShellEnergy_pos hm q]
  have hvol_val : ∫ p : Fin 3 → ℝ, ∏ i : Fin 3, Real.exp (-(u / 3) * |p i|) = (6 / u) ^ 3 := by
    rw [volume_pi, integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(u / 3) * |x|))]
    simp only [integral_exp_neg_mul_abs_eq (by positivity : 0 < u / 3), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; field_simp [hu.ne']; ring
  calc ‖freeScalarW2Ext hm z‖
      ≤ ∫ q, ‖Complex.exp (-extTubeSqrt z * (omegaMass m q : ℂ))‖ ∂(onShellMeasure m) := norm_integral_le_integral_norm _
    _ ≤ ∫ q, (∏ i : Fin 3, Real.exp (-(u / 3) * |q i|)) ∂(onShellMeasure m) :=
          integral_mono (integrable_freeScalarW2Ext_of_re_pos hm (hu.trans_le hle)).norm hdom hpt
    _ ≤ ∫ q, (∏ i : Fin 3, Real.exp (-(u / 3) * |q i|)) ∂(ENNReal.ofReal (1 / (2 * m)) • (volume : Measure (Fin 3 → ℝ))) :=
          integral_mono_measure (lorentzInvMeasure_le_volume hm) (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hdom_sm
    _ = (1 / (2 * m)) * (6 / u) ^ 3 := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hvol_val]
    _ = 108 / (m * u ^ 3) := by field_simp [hm.ne', hu.ne']; ring

private lemma continuous_onShellFourMom_ext {m : ℝ} (hm : 0 < m) : Continuous (onShellFourMom hm) :=
  continuous_pi fun μ => by
    fin_cases μ
    · exact (continuous_massShellEnergy m).congr fun q => (onShellFourMom_zero hm q).symm
    · exact (continuous_apply (0 : Fin 3)).congr fun q => (onShellFourMom_one hm q).symm
    · exact (continuous_apply (1 : Fin 3)).congr fun q => (onShellFourMom_two hm q).symm
    · exact (continuous_apply (2 : Fin 3)).congr fun q => (onShellFourMom_three hm q).symm

/-- Mass-shell spectral measure `μ_m` on `Momentum = Fin 4 → ℝ` pushed forward from `onShellMeasure m`. -/
def onShellMomentumMeasure {m : ℝ} (hm : 0 < m) : Measure Momentum :=
  Measure.map (onShellFourMom hm) (onShellMeasure m)

lemma onShellMomentumMeasure_support {m : ℝ} (hm : 0 < m) :
    onShellMomentumMeasure hm ClosedForwardConeᶜ = 0 := by
  rw [onShellMomentumMeasure, Measure.map_apply (continuous_onShellFourMom_ext hm).measurable closedForwardCone_measurable.compl]
  have hempty : (onShellFourMom hm) ⁻¹' ClosedForwardConeᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq => by
    have h := onShellFourMom_mem_closedForwardCone hm q
    exact hq ⟨h.1, by rw [← show minkowskiQuad _ = minkNormSq _ from (minkNormSq_eq _).symm]; exact h.2⟩
  rw [hempty, measure_empty]

private lemma onShellMomentumMeasure_tempered {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : Momentum => Real.exp (-r * p 0)) (onShellMomentumMeasure hm) := by
  have hcont_exp : Continuous fun p : Momentum => Real.exp (-r * p 0) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))
  rw [onShellMomentumMeasure, integrable_map_measure hcont_exp.aestronglyMeasurable
    (continuous_onShellFourMom_ext hm).measurable.aemeasurable]
  exact (integrable_exp_neg_mul_omegaMass hm hr).congr (ae_of_all _ fun q => by simp [onShellFourMom_zero])

/-- **Massive Free Scalar Källén–Lehmann 2-Point Structure (`scalarSpinorRep`).** -/
def freeScalarKallenLehmannTwoPoint {m : ℝ} (hm : 0 < m) : KallenLehmannTwoPoint scalarSpinorRep where
  W_plus z := Matrix.of fun _ _ => freeScalarW2Ext hm z
  W_minus z := Matrix.of fun _ _ => freeScalarW2Ext hm z
  μ_plus _ := onShellMomentumMeasure hm
  μ_minus _ := onShellMomentumMeasure hm
  support_plus _ := onShellMomentumMeasure_support hm
  support_minus _ := onShellMomentumMeasure_support hm
  tempered_plus _ _ hr := onShellMomentumMeasure_tempered hm hr
  tempered_minus _ _ hr := onShellMomentumMeasure_tempered hm hr
  covariant_plus A B z _ := by
    simp [scalarSpinorRep, SpinorRep.adjHoloRep, freeScalarW2Ext_covariant]
  covariant_minus A B z _ := by
    simp [scalarSpinorRep, SpinorRep.adjHoloRep, freeScalarW2Ext_covariant]
  diag_laplace_plus _ r hr := by
    have hcont_exp : Continuous fun p : Momentum => Real.exp (-r * p 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))
    rw [show (Matrix.of fun _ _ : Fin 1 => freeScalarW2Ext hm (pureImagTime r)) _ _ =
        freeScalarW2Ext hm (pureImagTime r) from rfl,
      freeScalarW2Ext_pureImagTime hm hr, onShellMomentumMeasure,
      integral_map (continuous_onShellFourMom_ext hm).measurable.aemeasurable hcont_exp.aestronglyMeasurable]
    congr 1; exact integral_congr_ae (ae_of_all _ fun q => by simp [onShellFourMom_zero])
  diag_laplace_minus _ r hr := by
    have hcont_exp : Continuous fun p : Momentum => Real.exp (-r * p 0) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))
    rw [show (Matrix.of fun _ _ : Fin 1 => freeScalarW2Ext hm (pureImagTime r)) _ _ =
        freeScalarW2Ext hm (pureImagTime r) from rfl,
      freeScalarW2Ext_pureImagTime hm hr, onShellMomentumMeasure,
      integral_map (continuous_onShellFourMom_ext hm).measurable.aemeasurable hcont_exp.aestronglyMeasurable]
    congr 1; exact integral_congr_ae (ae_of_all _ fun q => by simp [onShellFourMom_zero])

theorem freeScalarKallenLehmannTwoPoint_comm {m : ℝ} (hm : 0 < m) :
    SatisfiesSpacelikeComm (freeScalarKallenLehmannTwoPoint hm) := fun ξ _ => by
  ext i j
  simp only [freeScalarKallenLehmannTwoPoint, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [show realVecC (-ξ) = -realVecC ξ from funext fun μ => by simp [realVecC], freeScalarW2Ext_neg, sub_self]

/-! ### Section 2: Exact Forward-Tube Identity `freeScalarW2Kernel = freeScalarW2Ext` -/

private lemma freeScalarW2Kernel_pureImag {m : ℝ} (hm : 0 < m) {y : Momentum} (hy : y ∈ OpenForwardCone) :
    freeScalarW2Kernel hm (fun μ => -I * (y μ : ℂ)) = freeScalarW2Ext hm (fun μ => -I * (y μ : ℂ)) := by
  set r := Real.sqrt (minkNormSq y)
  have hr : 0 < r := Real.sqrt_pos.mpr hy.2
  have hms : y ∈ { p : Momentum | minkNormSq p = r ^ 2 ∧ 0 < p 0 } := ⟨(Real.sq_sqrt hy.2.le).symm, hy.1⟩
  let A : SL2C := (massiveBoost hr ⟨y, hms⟩)⁻¹
  have hAy : sl2Act A y = ![r, 0, 0, 0] := by
    have h2 := congr_arg (sl2Act A) (sl2Act_massiveBoost hr ⟨y, hms⟩)
    rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at h2; exact h2.symm
  have hact : lorentzActC A (fun μ => -I * (y μ : ℂ)) = pureImagTime r := funext fun μ => by
    have hreal : ∑ ν : Fin 4, (lorentzMat A μ ν : ℂ) * (y ν : ℂ) = ((![r, 0, 0, 0] : Momentum) μ : ℂ) := by
      have := congr_fun (lorentzMat_mulVec_eq_sl2Act A y) μ; rw [hAy] at this
      exact_mod_cast by simpa [Matrix.mulVec, dotProduct] using this
    calc lorentzActC A (fun μ => -I * (y μ : ℂ)) μ
        = -I * ∑ ν : Fin 4, (lorentzMat A μ ν : ℂ) * (y ν : ℂ) := by
            unfold lorentzActC; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = -I * ((![r, 0, 0, 0] : Momentum) μ : ℂ) := by rw [hreal]
      _ = pureImagTime r μ := by fin_cases μ <;> simp [pureImagTime]
  rw [← freeScalarW2Kernel_lorentz_invariant hm A, hact]
  have hquad : minkQuadC (fun μ => -I * (y μ : ℂ)) = minkQuadC (pureImagTime r) := by
    rw [minkQuadC_pureImagTime, minkQuadC]
    have hsq : minkNormSq y = r ^ 2 := (Real.sq_sqrt hy.2.le).symm
    rw [minkNormSq_eq] at hsq
    have h1 : (y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2 = (r : ℂ) ^ 2 := by exact_mod_cast hsq
    linear_combination -h1 + ((y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2) * Complex.I_sq
  rw [show freeScalarW2Ext hm (fun μ => -I * (y μ : ℂ)) = freeScalarW2Ext hm (pureImagTime r) by
    simp only [freeScalarW2Ext, extTubeSqrt, hquad], freeScalarW2Ext_pureImagTime hm hr]
  unfold freeScalarW2Kernel
  have heq : (fun q : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (pureImagTime r))) =
      fun q => ((Real.exp (-r * omegaMass m q) : ℝ) : ℂ) := funext fun q => by
    rw [Complex.ofReal_exp]; congr 1
    simp only [minkowskiPairRC, minkowskiBilinC, pureImagTime, onShellFourMom_zero]
    push_cast; linear_combination (omegaMass m q : ℂ) * (r : ℂ) * Complex.I_sq
  rw [heq]; exact Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_omegaMass hm hr)

private lemma mul_exp_le_exp_half {c t : ℝ} (hc : 0 < c) :
    t * Real.exp (-c * t) ≤ (2 / c) * Real.exp (-(c / 2) * t) := by
  have h1 : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by linarith [Real.add_one_le_exp ((c / 2) * t)]
  have h2 : t * Real.exp (-c * t) =
      ((c / 2) * t * Real.exp (-(c / 2 * t))) * ((2 / c) * Real.exp (-(c / 2) * t)) := by
    have hexp : Real.exp (-c * t) = Real.exp (-(c / 2 * t)) * Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hc.ne']
  have h3 : (c / 2) * t * Real.exp (-(c / 2 * t)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
  have h4 : 0 ≤ (2 / c) * Real.exp (-(c / 2) * t) := by positivity
  rw [h2]; exact (mul_le_mul_of_nonneg_right h3 h4).trans_eq (one_mul _)

/-- **Forward-Tube Analytic Identity:** `freeScalarW2Kernel hm z = freeScalarW2Ext hm z` for all `z ∈ ForwardTube`. -/
theorem freeScalarW2Kernel_eq_ext {m : ℝ} (hm : 0 < m) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    freeScalarW2Kernel hm z = freeScalarW2Ext hm z := by
  set x : Momentum := fun μ => (z μ).re
  set y : Momentum := fun μ => -(z μ).im
  let γ : ℂ → (Fin 4 → ℂ) := fun ζ μ => ζ * (x μ : ℂ) - I * (y μ : ℂ)
  let U : Set ℂ := { ζ | γ ζ ∈ ForwardTube }
  have hγ_im (ζ : ℂ) (μ : Fin 4) : -(γ ζ μ).im = y μ - ζ.im * x μ := by simp [γ]
  have hU_open : IsOpen U := by
    have hcont : Continuous fun ζ : ℂ => fun μ : Fin 4 => -(γ ζ μ).im :=
      continuous_pi fun μ => by simp_rw [hγ_im]; exact continuous_const.sub (Complex.continuous_im.mul continuous_const)
    have hO : IsOpen OpenForwardCone := by
      rw [show OpenForwardCone = EverythingIsALie.Spacetime.WightmanTube.ForwardCone from Set.ext fun v => by
        simp [OpenForwardCone, EverythingIsALie.Spacetime.WightmanTube.ForwardCone, minkNormSq_eq, minkowskiQuad]]
      exact isOpen_forwardCone
    exact hO.preimage hcont
  have hU_conv : Convex ℝ U := fun ζ₁ h₁ ζ₂ h₂ a b ha hb hab => by
    have hfc : ∀ w, w ∈ OpenForwardCone ↔ w ∈ EverythingIsALie.Spacetime.WightmanTube.ForwardCone := fun w => by
      simp [OpenForwardCone, EverythingIsALie.Spacetime.WightmanTube.ForwardCone, minkNormSq_eq, minkowskiQuad]
    rw [Set.mem_ofPred_eq, ForwardTube, Set.mem_ofPred_eq, hfc]
    have heq : (fun μ => -(γ (a • ζ₁ + b • ζ₂) μ).im) =
        a • (fun μ => -(γ ζ₁ μ).im) + b • (fun μ => -(γ ζ₂ μ).im) := funext fun μ => by
      simp only [hγ_im, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linear_combination -(y μ) * hab
    rw [heq]; exact convex_forwardCone ((hfc _).mp h₁) ((hfc _).mp h₂) ha hb hab
  have h0U : (0 : ℂ) ∈ U := by simpa [U, ForwardTube, γ, y] using hz
  have h1U : (1 : ℂ) ∈ U := by simpa [U, ForwardTube, γ, y] using hz
  have hdiff_K : DifferentiableOn ℂ (fun ζ => freeScalarW2Kernel hm (γ ζ)) U := fun ζ₀ hζ₀ => by
    have hζ₀_fc : (fun μ => -(γ ζ₀ μ).im) ∈ OpenForwardCone := hζ₀
    set w₀ : Momentum := fun μ => -(γ ζ₀ μ).im
    set δ₀ := (w₀ 0 - Real.sqrt (w₀ 1 ^ 2 + w₀ 2 ^ 2 + w₀ 3 ^ 2)) / 2
    have hδ₀ : 0 < δ₀ := by
      have h := (minkDot_nonneg_of_forwardCone (p := (0 : Momentum)) ⟨le_rfl, by simp [minkNormSq_eq]⟩ hζ₀_fc).2; positivity
    have hgap_cont : Continuous fun ζ : ℂ =>
        (-(γ ζ 0).im) - Real.sqrt ((-(γ ζ 1).im) ^ 2 + (-(γ ζ 2).im) ^ 2 + (-(γ ζ 3).im) ^ 2) := by
      have hc (μ : Fin 4) : Continuous fun ζ : ℂ => -(γ ζ μ).im := by
        simp_rw [hγ_im]; exact continuous_const.sub (Complex.continuous_im.mul continuous_const)
      exact (hc 0).sub (Real.continuous_sqrt.comp ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)))
    have hnbd : { ζ : ℂ | δ₀ < (-(γ ζ 0).im) - Real.sqrt ((-(γ ζ 1).im) ^ 2 + (-(γ ζ 2).im) ^ 2 + (-(γ ζ 3).im) ^ 2) } ∩ U ∈ 𝓝 ζ₀ :=
      Filter.inter_mem ((isOpen_lt continuous_const hgap_cont).mem_nhds
        (show δ₀ < w₀ 0 - Real.sqrt (w₀ 1 ^ 2 + w₀ 2 ^ 2 + w₀ 3 ^ 2) by dsimp only [δ₀] at hδ₀ ⊢; linarith))
        (hU_open.mem_nhds hζ₀)
    set M := |x 0| + |x 1| + |x 2| + |x 3|
    have hM_nn : 0 ≤ M := by positivity
    have hcont_exp (ζ : ℂ) : Continuous fun q : Fin 3 → ℝ => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (γ ζ)) := by
      refine Complex.continuous_exp.comp (continuous_const.mul ?_)
      unfold minkowskiPairRC minkowskiBilinC
      simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
      exact ((((Complex.continuous_ofReal.comp (continuous_massShellEnergy m)).mul continuous_const).sub
        ((Complex.continuous_ofReal.comp (continuous_apply 0)).mul continuous_const)).sub
        ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)).sub
        ((Complex.continuous_ofReal.comp (continuous_apply 2)).mul continuous_const)
    have hcont_F' : Continuous fun q : Fin 3 → ℝ =>
        (-I * (minkDot (onShellFourMom hm q) x : ℂ)) * Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (γ ζ₀)) := by
      have hc1 : Continuous fun q : Fin 3 → ℝ => (-I * (minkDot (onShellFourMom hm q) x : ℂ)) := by
        unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          (((((continuous_massShellEnergy m).mul continuous_const).sub ((continuous_apply 0).mul continuous_const)).sub
            ((continuous_apply 1).mul continuous_const)).sub ((continuous_apply 2).mul continuous_const)))
      exact hc1.mul (hcont_exp ζ₀)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := onShellMeasure m)
      (F := fun ζ q => Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (γ ζ)))
      (F' := fun ζ q => (-I * (minkDot (onShellFourMom hm q) x : ℂ)) *
        Complex.exp (-I * minkowskiPairRC (onShellFourMom hm q) (γ ζ)))
      (bound := fun q => M * (2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q)) hnbd
      (Eventually.of_forall fun ζ => (hcont_exp ζ).aestronglyMeasurable)
      (integrable_freeScalarW2Kernel hm ⟨hζ₀_fc.1, by
        have h := (minkDot_nonneg_of_forwardCone (p := (0 : Momentum)) ⟨le_rfl, by simp [minkNormSq_eq]⟩ hζ₀_fc).2
        simpa [w₀, neg_sq] using sub_pos.mp h⟩)
      hcont_F'.aestronglyMeasurable
      (ae_of_all _ fun q ζ hζ => by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp, re_neg_I_mul_minkowskiPairRC]
        have hp_cone : onShellFourMom hm q ∈ ClosedForwardCone := by
          have h := onShellFourMom_mem_closedForwardCone hm q
          exact ⟨h.1, by rw [← show minkowskiQuad _ = minkNormSq _ from (minkNormSq_eq _).symm]; exact h.2⟩
        have hdot_bd : |minkDot (onShellFourMom hm q) x| ≤ M * omegaMass m q := by
          unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
          have hω := (massShellEnergy_pos hm q).le
          calc |omegaMass m q * x 0 - q 0 * x 1 - q 1 * x 2 - q 2 * x 3|
              ≤ |omegaMass m q * x 0| + |q 0 * x 1| + |q 1 * x 2| + |q 2 * x 3| := by
                linarith [abs_sub (omegaMass m q * x 0 - q 0 * x 1 - q 1 * x 2) (q 2 * x 3),
                  abs_sub (omegaMass m q * x 0 - q 0 * x 1) (q 1 * x 2), abs_sub (omegaMass m q * x 0) (q 0 * x 1)]
            _ = omegaMass m q * |x 0| + |q 0| * |x 1| + |q 1| * |x 2| + |q 2| * |x 3| := by
                simp only [abs_mul, abs_of_nonneg hω]
            _ ≤ M * omegaMass m q := by
                simp only [M]; nlinarith [abs_le_omegaMass m q 0, abs_le_omegaMass m q 1, abs_le_omegaMass m q 2,
                  abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
        have him_bd : minkDot (onShellFourMom hm q) (fun μ => (γ ζ μ).im) ≤ -δ₀ * omegaMass m q := by
          have hζ_fc : (fun μ => -(γ ζ μ).im) ∈ OpenForwardCone := hζ.2
          have h1 := (minkDot_nonneg_of_forwardCone hp_cone hζ_fc).1
          have hneg : minkDot (onShellFourMom hm q) (fun μ => -(γ ζ μ).im) =
              -minkDot (onShellFourMom hm q) (fun μ => (γ ζ μ).im) := by unfold minkDot; ring
          have hgap : δ₀ < -(γ ζ 0).im - Real.sqrt ((-(γ ζ 1).im) ^ 2 + (-(γ ζ 2).im) ^ 2 + (-(γ ζ 3).im) ^ 2) := hζ.1
          rw [onShellFourMom_zero] at h1; nlinarith [massShellEnergy_pos hm q]
        calc |minkDot (onShellFourMom hm q) x| * Real.exp (minkDot (onShellFourMom hm q) (fun μ => (γ ζ μ).im))
            ≤ (M * omegaMass m q) * Real.exp (-δ₀ * omegaMass m q) :=
              mul_le_mul hdot_bd (Real.exp_le_exp.mpr him_bd) (Real.exp_pos _).le (mul_nonneg hM_nn (massShellEnergy_pos hm q).le)
          _ = M * (omegaMass m q * Real.exp (-δ₀ * omegaMass m q)) := by ring
          _ ≤ M * ((2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q)) :=
              mul_le_mul_of_nonneg_left (mul_exp_le_exp_half hδ₀) hM_nn
          _ = M * (2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q) := by ring)
      ((integrable_exp_neg_mul_omegaMass hm (by positivity : 0 < δ₀ / 2)).const_mul _)
      (ae_of_all _ fun q ζ _ => by
        have hlin : HasDerivAt (fun w : ℂ => -I * minkowskiPairRC (onShellFourMom hm q) (γ w))
            (-I * (minkDot (onShellFourMom hm q) x : ℂ)) ζ := by
          have hrew : (fun w : ℂ => -I * minkowskiPairRC (onShellFourMom hm q) (γ w)) =
              fun w => (-I * (minkDot (onShellFourMom hm q) x : ℂ)) * w +
                (-I * minkowskiPairRC (onShellFourMom hm q) (fun μ => -I * (y μ : ℂ))) := funext fun w => by
            simp only [minkowskiPairRC, minkowskiBilinC, minkDot, γ]; push_cast; ring
          rw [hrew]; simpa using ((hasDerivAt_id ζ).const_mul (-I * (minkDot (onShellFourMom hm q) x : ℂ))).add_const
            (-I * minkowskiPairRC (onShellFourMom hm q) (fun μ => -I * (y μ : ℂ)))
        simpa [mul_comm] using hlin.cexp)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hdiff_E : DifferentiableOn ℂ (fun ζ => freeScalarW2Ext hm (γ ζ)) U := fun ζ₀ hζ₀ => by
    have hq_poly : ∀ ζ : ℂ, HasDerivAt (fun w : ℂ => -minkQuadC (γ w))
        (-(2 * (ζ * (minkNormSq x : ℂ) - I * (minkDot x y : ℂ)))) ζ := fun ζ => by
      have hrew : (fun w : ℂ => -minkQuadC (γ w)) =
          fun w => -((minkNormSq x : ℂ) * w ^ 2 - 2 * I * (minkDot x y : ℂ) * w - (minkNormSq y : ℂ)) := funext fun w => by
        simp only [minkQuadC, minkNormSq_eq, minkDot, γ]; push_cast
        linear_combination -((y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2) * Complex.I_sq
      rw [hrew]
      have h1 := ((hasDerivAt_pow 2 ζ).const_mul (minkNormSq x : ℂ)).sub
        ((hasDerivAt_id ζ).const_mul (2 * I * (minkDot x y : ℂ)))
      refine (h1.sub_const (minkNormSq y : ℂ)).neg.congr_deriv ?_; norm_num; ring
    have hw_deriv : ∀ ζ ∈ U, HasDerivAt (fun w : ℂ => extTubeSqrt (γ w))
        ((1 / 2 : ℂ) * (-minkQuadC (γ ζ)) ^ ((1 / 2 : ℂ) - 1) *
          (-(2 * (ζ * (minkNormSq x : ℂ) - I * (minkDot x y : ℂ))))) ζ := fun ζ hζ =>
      (hq_poly ζ).cpow_const (neg_minkQuadC_mem_slitPlane_of_mem_forwardTube hζ)
    set w' : ℂ → ℂ := fun ζ => (1 / 2 : ℂ) * (-minkQuadC (γ ζ)) ^ ((1 / 2 : ℂ) - 1) *
      (-(2 * (ζ * (minkNormSq x : ℂ) - I * (minkDot x y : ℂ))))
    have hw_cont : ContinuousAt (fun ζ => extTubeSqrt (γ ζ)) ζ₀ := (hw_deriv ζ₀ hζ₀).continuousAt
    set δ₀ := (extTubeSqrt (γ ζ₀)).re / 2
    have hδ₀ : 0 < δ₀ := half_pos (re_cpow_half_pos (neg_minkQuadC_mem_slitPlane_of_mem_forwardTube hζ₀))
    have hw'_cont : ContinuousAt w' ζ₀ := by
      have h1 : ContinuousAt (fun ζ => -minkQuadC (γ ζ)) ζ₀ := (hq_poly ζ₀).continuousAt
      have h2 : ContinuousAt (fun ζ => (-minkQuadC (γ ζ)) ^ ((1 / 2 : ℂ) - 1)) ζ₀ :=
        ContinuousAt.comp (g := fun w : ℂ => w ^ ((1 / 2 : ℂ) - 1))
          ((Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ) - 1)
            (neg_minkQuadC_mem_slitPlane_of_mem_forwardTube hζ₀)).hasDerivAt.continuousAt) h1
      exact (continuousAt_const.mul h2).mul (continuousAt_const.mul
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const)).neg
    have hnbd : ({ ζ : ℂ | δ₀ < (extTubeSqrt (γ ζ)).re } ∩ { ζ : ℂ | ‖w' ζ‖ < ‖w' ζ₀‖ + 1 }) ∩ U ∈ 𝓝 ζ₀ :=
      Filter.inter_mem (Filter.inter_mem
        ((Complex.continuous_re.continuousAt.comp hw_cont).eventually
          (Ioi_mem_nhds (show δ₀ < (extTubeSqrt (γ ζ₀)).re by dsimp only [δ₀] at hδ₀ ⊢; linarith)))
        ((continuous_norm.continuousAt.comp hw'_cont).eventually
          (Iio_mem_nhds (show ‖w' ζ₀‖ < ‖w' ζ₀‖ + 1 by linarith))))
        (hU_open.mem_nhds hζ₀)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := onShellMeasure m)
      (F := fun ζ q => Complex.exp (-extTubeSqrt (γ ζ) * (omegaMass m q : ℂ)))
      (F' := fun ζ q => (-w' ζ * (omegaMass m q : ℂ)) * Complex.exp (-extTubeSqrt (γ ζ) * (omegaMass m q : ℂ)))
      (bound := fun q => (‖w' ζ₀‖ + 1) * (2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q)) hnbd
      (Eventually.of_forall fun ζ => (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_massShellEnergy m)))).aestronglyMeasurable)
      (integrable_freeScalarW2Ext_of_re_pos hm (re_cpow_half_pos (neg_minkQuadC_mem_slitPlane_of_mem_forwardTube hζ₀)))
      (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_massShellEnergy m))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_massShellEnergy m))))).aestronglyMeasurable)
      (ae_of_all _ fun q ζ hζ => by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (massShellEnergy_pos hm q).le,
          Complex.norm_exp, show (-extTubeSqrt (γ ζ) * (omegaMass m q : ℂ)).re = -(extTubeSqrt (γ ζ)).re * omegaMass m q by simp]
        have hδ_lt : δ₀ < (extTubeSqrt (γ ζ)).re := hζ.1.1
        have hexp_le : Real.exp (-(extTubeSqrt (γ ζ)).re * omegaMass m q) ≤ Real.exp (-δ₀ * omegaMass m q) :=
          Real.exp_le_exp.mpr (by nlinarith [hδ_lt, massShellEnergy_pos hm q])
        calc ‖w' ζ‖ * omegaMass m q * Real.exp (-(extTubeSqrt (γ ζ)).re * omegaMass m q)
            = ‖w' ζ‖ * (omegaMass m q * Real.exp (-(extTubeSqrt (γ ζ)).re * omegaMass m q)) := by ring
          _ ≤ (‖w' ζ₀‖ + 1) * (omegaMass m q * Real.exp (-δ₀ * omegaMass m q)) :=
              mul_le_mul (le_of_lt hζ.1.2) (mul_le_mul_of_nonneg_left hexp_le (massShellEnergy_pos hm q).le)
                (mul_nonneg (massShellEnergy_pos hm q).le (Real.exp_pos _).le) (by positivity)
          _ ≤ (‖w' ζ₀‖ + 1) * ((2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q)) :=
              mul_le_mul_of_nonneg_left (mul_exp_le_exp_half hδ₀) (by positivity)
          _ = (‖w' ζ₀‖ + 1) * (2 / δ₀) * Real.exp (-(δ₀ / 2) * omegaMass m q) := by ring)
      ((integrable_exp_neg_mul_omegaMass hm (by positivity : 0 < δ₀ / 2)).const_mul _)
      (ae_of_all _ fun q ζ hζ => by
        simpa [w', mul_comm] using (((hw_deriv ζ hζ.2).neg).mul_const (omegaMass m q : ℂ)).cexp)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), freeScalarW2Kernel hm (γ ζ) = freeScalarW2Ext hm (γ ζ) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨r, hr, hrb⟩ := Metric.mem_nhdsWithin_iff.mp hs
    set t := min (ε / 2) (r / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos hr)
    refine ⟨I * (t : ℂ), hrb ⟨by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos ht]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr),
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')⟩, ?_⟩
    have hmem : I * (t : ℂ) ∈ U := hball (by simp [Metric.mem_ball, dist_eq_norm, abs_of_pos ht]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have hγ_eq : γ (I * (t : ℂ)) = fun μ => -I * ((y μ - t * x μ : ℝ) : ℂ) := funext fun μ => by
      simp only [γ]; push_cast; ring
    have hy' : (fun μ => y μ - t * x μ) ∈ OpenForwardCone := by
      have : (fun μ => -(γ (I * (t : ℂ)) μ).im) = fun μ => y μ - t * x μ := funext fun μ => by simp [hγ_im]
      rwa [← this]
    rw [hγ_eq]; exact freeScalarW2Kernel_pureImag hm hy'
  have heqOn := ((analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff_K).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff_E) hU_conv.isPreconnected h0U hfreq
  have hz1 : γ 1 = z := funext fun μ => Complex.ext (by simp [γ, x]) (by simp [γ, y])
  simpa [hz1] using heqOn h1U

end
end EverythingIsALie.Spacetime.Wightman
