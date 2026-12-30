/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanMeasure

/-!
# Exact `SO⁺(1, 1)` Boost and Spatial-Parity Invariance of `dirHDWightmanMeasure2`

Proves two exact symmetry laws for the unconditional interacting 2-point Wightman spectral measure
`dirHDWightmanMeasure2 hm hlam` (`m > 0, lam ≥ 0`):

1. **`dirHDWightmanMeasure2_map_minkMomBoost`:**
   `(dirHDWightmanMeasure2 hm hlam).map (minkMomBoost β) = dirHDWightmanMeasure2 hm hlam`
   for every rapidity `β : ℝ`.
2. **`dirHDWightmanMeasure2_map_conj`:**
   `(dirHDWightmanMeasure2 hm hlam).map (starRingEnd ℂ) = dirHDWightmanMeasure2 hm hlam`
   (spatial momentum parity `p ↦ -p`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section WightmanMeasure2Symmetry

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Unconditional Exact `SO⁺(1, 1)` Lorentz-Boost Invariance of `dirHDWightmanMeasure2`:**
`(dirHDWightmanMeasure2 hm hlam).map (minkMomBoost β) = dirHDWightmanMeasure2 hm hlam` for every `β : ℝ`. -/
theorem dirHDWightmanMeasure2_map_minkMomBoost (β : ℝ) :
    (dirHDWightmanMeasure2 hm hlam).map (minkMomBoost β) = dirHDWightmanMeasure2 hm hlam := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let ν := dirHDWightmanMeasure2 hm hlam
  let u₁ := dirHDOSMkC m hm lam hlam hMB
    (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
  let t₀ : ℝ := 4 * Real.exp |β| + 1
  have ht₀_gt : 4 < t₀ := by
    have : 1 ≤ Real.exp |β| := Real.one_le_exp (abs_nonneg β)
    dsimp only [t₀]; linarith
  have hboost_tube (τ a : ℝ) :
      (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - ((4 : ℂ), 0)) ∈ euclidTube2D := by
    change |(lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - ((4 : ℂ), 0)).2.im| <
      (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - ((4 : ℂ), 0)).1.re
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    unfold lorentzBoost2D rot2DC
    have hc : Complex.cos (I * (β : ℂ)) = (Real.cosh β : ℂ) := by
      rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.cos_mul_I, Complex.ofReal_cosh]
    have hs : Complex.sin (I * (β : ℂ)) = I * (Real.sinh β : ℂ) := by
      rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
    rw [hc, hs]
    have hre : ((Real.cosh β : ℂ) * ((t₀ : ℂ) + I * (τ : ℂ)) - I * (Real.sinh β : ℂ) * (a : ℂ) - 4).re =
        t₀ * Real.cosh β - 4 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.add_re]; ring
    have him : (I * (Real.sinh β : ℂ) * ((t₀ : ℂ) + I * (τ : ℂ)) + (Real.cosh β : ℂ) * (a : ℂ)).im =
        t₀ * Real.sinh β := by
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re]; ring
    rw [hre, him, abs_mul, abs_of_pos (by linarith : 0 < t₀)]
    have hdiff : Real.cosh β - |Real.sinh β| = Real.exp (-|β|) := by
      rcases le_total 0 β with hβ | hβ
      · have hs : 0 ≤ Real.sinh β := by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -β ≤ β by linarith)]
        rw [abs_of_nonneg hβ, abs_of_nonneg hs, Real.cosh_eq, Real.sinh_eq]; ring
      · have hs : Real.sinh β ≤ 0 := by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show β ≤ -β by linarith)]
        rw [abs_of_nonpos hβ, abs_of_nonpos hs, Real.cosh_eq, Real.sinh_eq, neg_neg]; ring
    have hmul : t₀ * Real.exp (-|β|) = 4 + Real.exp (-|β|) := by
      dsimp only [t₀]
      rw [add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
    have hexp_pos : 0 < Real.exp (-|β|) := Real.exp_pos _
    nlinarith
  let ρ : ℂ → ℝ := fun z => Real.exp (-t₀ * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2
  have hρ_m : Measurable ρ :=
    ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul
      ((continuous_euclidLF _).norm.pow 2)).measurable
  have hμ₁_eq : dirHDDiagMeasure hMB u₁ = ν.withDensity fun z =>
      ENNReal.ofReal (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2) := by
    have h := dirHDDiagMeasure_posTestFn_eq hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
    rw [h]; refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    have hlf : euclidLF (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two).fn z =
        Complex.exp (-(2 : ℝ) * (z.re : ℂ)) * euclidLF normRadialDisk.fn z := by
      unfold euclidLF
      rw [← (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (2, 0)).integral_comp'
        (f := MeasurableEquiv.addRight (2, 0)), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hx : (x.1 + 2 - 2, x.2 - 0) = x := by ext <;> ring
      simp only [DiskTestFnR2.toPosTestFnR2, MeasurableEquiv.coe_addRight, TestFnR2.translate_toFun,
        Prod.fst_add, Prod.snd_add, add_zero]
      rw [hx]; unfold coneExpKernel; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    dsimp only; rw [hlf, norm_mul, mul_pow, Complex.norm_exp]
    have hre : (-(2 : ℝ) * (z.re : ℂ)).re = -2 * z.re := by simp
    rw [hre, ← Real.exp_nat_mul]; congr 1; push_cast; ring_nf
  have hρ_eq_μ₁ : ν.withDensity (fun z => ENNReal.ofReal (ρ z)) =
      (dirHDDiagMeasure hMB u₁).withDensity fun z => ENNReal.ofReal (Real.exp (-(t₀ - 4) * z.re)) := by
    have hm_a : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul
        ((continuous_euclidLF _).norm.pow 2)).measurable
    have hm_b : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-(t₀ - 4) * z.re))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable
    rw [hμ₁_eq, ← withDensity_mul _ hm_a hm_b]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [Pi.mul_apply, ρ]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have hfin_R : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (ρ z)) := by
    rw [hρ_eq_μ₁]
    exact ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ z, ENNReal.ofReal (Real.exp (-(t₀ - 4) * z.re)) ∂(dirHDDiagMeasure hMB u₁)
          ≤ ∫⁻ _z, 1 ∂(dirHDDiagMeasure hMB u₁) :=
            lintegral_mono_ae ((dirHDSpectralMeasure_ae_forward_cone hMB u₁).mono fun z hz => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                (Real.exp_le_one_iff.mpr (by nlinarith [(abs_nonneg _).trans hz])))
        _ < ⊤ := by rw [lintegral_const, one_mul]; exact measure_lt_top _ _⟩
  have hm_ρ : Measurable (fun z : ℂ => ENNReal.ofReal (ρ z)) := ENNReal.measurable_ofReal.comp hρ_m
  have hm_t4 : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-(t₀ - 4) * z.re))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable
  have hm_u1 : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul
      ((continuous_euclidLF _).norm.pow 2)).measurable
  have hfin_L : IsFiniteMeasure ((ν.map (minkMomBoost β)).withDensity fun z => ENNReal.ofReal (ρ z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map hm_ρ (measurable_minkMomBoost β)]
    have hΦ_inv (z : ℂ) : ‖euclidLF normRadialDisk.fn (minkMomBoost β z)‖ = ‖euclidLF normRadialDisk.fn z‖ := by
      rw [(euclidLF_radial_cone_props normRadialDisk normRadialDisk_nonneg
        normRadialDisk_integral normRadialDisk_rotate).1 β z]
    have hbd_boost : ∀ᵐ z ∂ν, ρ (minkMomBoost β z) ≤ Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2 :=
      (dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
        dsimp only [ρ]; rw [hΦ_inv z]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        rw [minkMomBoost_re]
        have h1 : z.re * Real.cosh β + z.im * Real.sinh β ≥ z.re * Real.exp (-|β|) := by
          have hsub : Real.cosh β - |Real.sinh β| = Real.exp (-|β|) := by
            rcases le_total 0 β with hβ | hβ
            · have hs : 0 ≤ Real.sinh β := by
                rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -β ≤ β by linarith)]
              rw [abs_of_nonneg hβ, abs_of_nonneg hs, Real.cosh_eq, Real.sinh_eq]; ring
            · have hs : Real.sinh β ≤ 0 := by
                rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show β ≤ -β by linarith)]
              rw [abs_of_nonpos hβ, abs_of_nonpos hs, Real.cosh_eq, Real.sinh_eq, neg_neg]; ring
          have h2 : -(z.im * Real.sinh β) ≤ |z.im| * |Real.sinh β| := by rw [← abs_mul]; exact neg_le_abs _
          have h3 : |z.im| * |Real.sinh β| ≤ z.re * |Real.sinh β| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
          have h4 : z.re * Real.cosh β - z.re * |Real.sinh β| = z.re * Real.exp (-|β|) := by rw [← mul_sub, hsub]
          linarith
        have h2 : t₀ * Real.exp (-|β|) = 4 + Real.exp (-|β|) := by
          dsimp only [t₀]
          rw [add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
        nlinarith [(abs_nonneg _).trans hz, Real.exp_pos (-|β|)]
    calc ∫⁻ z, ENNReal.ofReal (ρ (minkMomBoost β z)) ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2) ∂ν :=
          lintegral_mono_ae (hbd_boost.mono fun z hz => ENNReal.ofReal_le_ofReal hz)
      _ = (dirHDDiagMeasure hMB u₁) Set.univ := by
          rw [hμ₁_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ < ⊤ := measure_lt_top _ _⟩
  have hwd_eq : (ν.map (minkMomBoost β)).withDensity (fun z => ENNReal.ofReal (ρ z)) =
      ν.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
    let τ : ℝ := -w.re; let a : ℝ := w.im
    have hexp_w (z : ℂ) : Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) *
        Complex.exp (-((t₀ : ℝ) : ℂ) * (z.re : ℂ)) =
        coneExpKernel ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) z := by
      unfold coneExpKernel; rw [← Complex.exp_add]; congr 1
      have hre : (starRingEnd ℂ w * z).re = w.re * z.re + w.im * z.im := by simp [Complex.mul_re]
      rw [hre]; dsimp only [τ, a]; push_cast; ring
    have hRHS_eval : (∫ z, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂
          (ν.withDensity fun z => ENNReal.ofReal (ρ z))) =
        dirHDTwoPointExt hm hlam zero_lt_one one_lt_two normRadialDisk
          ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) := by
      rw [hρ_eq_μ₁, integral_withDensity_eq_integral_toReal_smul hm_t4
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hw_mem : ((((t₀ - 4 : ℝ) : ℂ) + I * (τ : ℂ)), (a : ℂ)) ∈ euclidTube2D := by
        change |(a : ℂ).im| < (((t₀ - 4 : ℝ) : ℂ) + I * (τ : ℂ)).re; simp [sub_pos.mpr ht₀_gt]
      have hshift : (((2 * (2 : ℝ) : ℝ) : ℂ) + (((t₀ - 4 : ℝ) : ℂ) + I * (τ : ℂ)), (a : ℂ)) =
          ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) := by ext <;> push_cast <;> ring
      rw [← hshift, dirHDTwoPointExt_eq_twoPointTube hm hlam zero_lt_one one_lt_two normRadialDisk
        normRadialDisk_rotate hw_mem]
      unfold dirHDTwoPointTube dirHDMultiCutTube; rw [dirHDConeForm_self]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
      unfold coneExpKernel; rw [← Complex.exp_add]; congr 1
      have hre : (starRingEnd ℂ w * z).re = w.re * z.re + w.im * z.im := by simp [Complex.mul_re]
      rw [hre]; dsimp only [τ, a]; push_cast; ring
    have hLHS_eval : (∫ z, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂
          ((ν.map (minkMomBoost β)).withDensity fun z => ENNReal.ofReal (ρ z))) =
        dirHDTwoPointExt hm hlam zero_lt_one one_lt_two normRadialDisk
          (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ))) := by
      have hsm_m : AEStronglyMeasurable
          (fun x : ℂ => (ENNReal.ofReal (ρ x)).toReal • Complex.exp (I * (((starRingEnd ℂ w * x).re : ℝ) : ℂ)))
          (ν.map (minkMomBoost β)) :=
        hm_ρ.ennreal_toReal.aestronglyMeasurable.smul
          (Spacetime.Wigner.continuous_cexp_complex w).aestronglyMeasurable
      rw [integral_withDensity_eq_integral_toReal_smul hm_ρ
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_map (measurable_minkMomBoost β).aemeasurable hsm_m]
      have hΦ_inv (z : ℂ) : ‖euclidLF normRadialDisk.fn (minkMomBoost β z)‖ = ‖euclidLF normRadialDisk.fn z‖ := by
        rw [(euclidLF_radial_cone_props normRadialDisk normRadialDisk_nonneg
          normRadialDisk_integral normRadialDisk_rotate).1 β z]
      have hboost_mem := hboost_tube τ a
      have hshift : (((2 * (2 : ℝ) : ℝ) : ℂ) + (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - (4, 0)).1,
          (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - (4, 0)).2) =
          lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) := by
        apply Prod.ext
        · simp only [Prod.fst_sub]; push_cast; ring
        · simp only [Prod.snd_sub, sub_zero]
      rw [← hshift, dirHDTwoPointExt_eq_twoPointTube hm hlam zero_lt_one one_lt_two normRadialDisk
        normRadialDisk_rotate hboost_mem]
      unfold dirHDTwoPointTube dirHDMultiCutTube; rw [dirHDConeForm_self, hμ₁_eq,
        integral_withDensity_eq_integral_toReal_smul hm_u1
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [ρ]
      rw [hΦ_inv z, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_exp]
      have h1 : Complex.exp ((-t₀ * (minkMomBoost β z).re : ℝ) : ℂ) *
            Complex.exp (I * (((starRingEnd ℂ w * minkMomBoost β z).re : ℝ) : ℂ)) =
          coneExpKernel (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ))) z := by
        rw [coneExpKernel_lorentzBoost2D, ← hexp_w (minkMomBoost β z)]; push_cast; ring
      have h2 : Complex.exp ((-4 * z.re : ℝ) : ℂ) *
            coneExpKernel (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ)) - (4, 0)) z =
          coneExpKernel (lorentzBoost2D β ((t₀ : ℂ) + I * (τ : ℂ), (a : ℂ))) z := by
        unfold coneExpKernel; rw [← Complex.exp_add]; congr 1
        simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]; push_cast; ring
      rw [Complex.ofReal_pow]
      linear_combination (‖euclidLF normRadialDisk.fn z‖ ^ 2 : ℂ) * (h1.trans h2.symm)
    rw [hLHS_eval, hRHS_eval, dirHDTwoPointExt_lorentzBoost_invariant]
  refine ae_withDensity_cancel_pos hρ_m
    ((ae_map_iff (measurable_minkMomBoost β).aemeasurable
      (measurableSet_lt measurable_const hρ_m)).mpr
      ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
        have hphi : 0 < ‖euclidLF normRadialDisk.fn (minkMomBoost β z)‖ :=
          lt_of_lt_of_le zero_lt_one (euclidLF_normRadialDisk_norm_ge_one (minkMomBoost_cone hz))
        dsimp only [ρ]; positivity))
    ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
      have hphi : 0 < ‖euclidLF normRadialDisk.fn z‖ :=
        lt_of_lt_of_le zero_lt_one (euclidLF_normRadialDisk_norm_ge_one hz)
      dsimp only [ρ]; positivity)
    hwd_eq

/-- **Unconditional Exact Spatial Parity Invariance of `dirHDWightmanMeasure2`:**
`(dirHDWightmanMeasure2 hm hlam).map (starRingEnd ℂ) = dirHDWightmanMeasure2 hm hlam`. -/
theorem dirHDWightmanMeasure2_map_conj :
    (dirHDWightmanMeasure2 hm hlam).map (starRingEnd ℂ) = dirHDWightmanMeasure2 hm hlam := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let u₁ := dirHDOSMkC m hm lam hlam hMB
    (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
  have hμ₁_conj : (dirHDDiagMeasure hMB u₁).map (starRingEnd ℂ) = dirHDDiagMeasure hMB u₁ := by
    refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
    rw [integral_map Complex.continuous_conj.measurable.aemeasurable
      (Spacetime.Wigner.continuous_cexp_complex w).aestronglyMeasurable]
    have hre (z : ℂ) : (starRingEnd ℂ w * starRingEnd ℂ z).re = (starRingEnd ℂ (starRingEnd ℂ w) * z).re := by
      rw [← map_mul, Complex.conj_re]; simp
    have hrew : (∫ z, Complex.exp (I * (((starRingEnd ℂ w * starRingEnd ℂ z).re : ℝ) : ℂ)) ∂(dirHDDiagMeasure hMB u₁)) =
        ∫ z, Complex.exp (I * (((starRingEnd ℂ (starRingEnd ℂ w) * z).re : ℝ) : ℂ)) ∂(dirHDDiagMeasure hMB u₁) :=
      integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [hre z])
    rw [hrew, ← dirHDDiagMeasure_fourier hMB u₁ (starRingEnd ℂ w), ← dirHDDiagMeasure_fourier hMB u₁ w]
    have htube (s : ℝ) : ⟪u₁, dirHDSpacetimeU hMB ((w.re : ℂ) + I * (s : ℂ)) u₁⟫_ℂ =
        dirHDTwoPointTube hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
          (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (I * ((-w.re : ℝ) : ℂ), (s : ℂ)) := by
      have hU := congr_arg (fun T => T u₁) (dirHDConeClosedC_minkowski_eq hMB (-w.re) s)
      have hrew_U : dirHDSpacetimeU hMB ((w.re : ℂ) + I * (s : ℂ)) u₁ =
          (dirHDSpacetimeUnitaryC m hm lam hlam hMB (-w.re) s).toLinearIsometry.toContinuousLinearMap u₁ := by
        simp [dirHDSpacetimeU]
      rw [hrew_U, ← hU, dirHDConeClosedC_inner]; rfl
    have hw1 : starRingEnd ℂ w = (w.re : ℂ) + I * ((-w.im : ℝ) : ℂ) := by apply Complex.ext <;> simp
    have hw2 : w = (w.re : ℂ) + I * (w.im : ℂ) := by apply Complex.ext <;> simp
    have hL_eq : ⟪u₁, dirHDSpacetimeU hMB (starRingEnd ℂ w) u₁⟫_ℂ =
        dirHDTwoPointTube hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
          (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (I * ((-w.re : ℝ) : ℂ), ((-w.im : ℝ) : ℂ)) := by
      rw [hw1]; exact htube (-w.im)
    have hR_eq : ⟪u₁, dirHDSpacetimeU hMB w u₁⟫_ℂ =
        dirHDTwoPointTube hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
          (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (I * ((-w.re : ℝ) : ℂ), (w.im : ℂ)) := by
      conv_lhs => rw [hw2]
      exact htube w.im
    rw [hL_eq, hR_eq]
    have hcont := dirHDMultiCutTube_continuousOn hm hlam
      (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
      (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
    let seq (s : ℝ) (n : ℕ) : ℂ × ℂ := (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * ((-w.re : ℝ) : ℂ), (s : ℂ))
    have hseq_open (s : ℝ) (n : ℕ) : seq s n ∈ euclidTube2D := by
      change |(s : ℂ).im| < (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * ((-w.re : ℝ) : ℂ)).re
      simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
      positivity
    have hseq_lim (s : ℝ) : Tendsto (fun n => dirHDTwoPointTube hm hlam
        (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
        (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (seq s n))
        atTop (𝓝 (dirHDTwoPointTube hm hlam
        (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
        (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (I * ((-w.re : ℝ) : ℂ), (s : ℂ)))) := by
      refine (hcont.continuousWithinAt (by change |(s : ℂ).im| ≤ (I * ((-w.re : ℝ) : ℂ)).re; simp)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => euclidTube2D_subset_closed (hseq_open s n)))
      have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * ((-w.re : ℝ) : ℂ)) atTop
          (𝓝 (I * ((-w.re : ℝ) : ℂ))) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).add
          tendsto_const_nhds
      exact h0.prodMk_nhds tendsto_const_nhds
    have hstep (n : ℕ) : dirHDTwoPointTube hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
        (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (seq (-w.im) n) =
        dirHDTwoPointTube hm hlam (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two)
          (normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two) (seq w.im n) := by
      rw [← dirHDTwoPointExt_eq_twoPointTube hm hlam zero_lt_one one_lt_two normRadialDisk
          normRadialDisk_rotate (hseq_open (-w.im) n),
        ← dirHDTwoPointExt_eq_twoPointTube hm hlam zero_lt_one one_lt_two normRadialDisk
          normRadialDisk_rotate (hseq_open w.im n)]
      unfold dirHDTwoPointExt; simp [seq]
    exact tendsto_nhds_unique ((hseq_lim (-w.im)).congr hstep) (hseq_lim w.im)
  have hphi_conj (z : ℂ) : ‖euclidLF normRadialDisk.fn (starRingEnd ℂ z)‖ = ‖euclidLF normRadialDisk.fn z‖ := by
    have hconj : euclidLF normRadialDisk.fn (starRingEnd ℂ z) = starRingEnd ℂ (euclidLF normRadialDisk.fn z) := by
      unfold euclidLF; rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [map_mul, Complex.conj_ofReal, coneExpKernel_conj]
      congr 1; unfold coneExpKernel; congr 1
      simp only [Complex.conj_ofReal, Complex.conj_re, Complex.conj_im]; push_cast; ring
    rw [hconj, Complex.norm_conj]
  unfold dirHDWightmanMeasure2
  let ρ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (4 * z.re) / ‖euclidLF normRadialDisk.fn z‖ ^ 2)
  have hρ_m : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable.div
      ((continuous_euclidLF _).norm.pow 2).measurable)
  ext s hs
  rw [Measure.map_apply Complex.continuous_conj.measurable hs,
    withDensity_apply _ (Complex.continuous_conj.measurable hs), withDensity_apply _ hs]
  have hρ_inv (z : ℂ) : ρ (starRingEnd ℂ z) = ρ z := by dsimp only [ρ]; simp [hphi_conj]
  calc ∫⁻ z in (starRingEnd ℂ) ⁻¹' s, ρ z ∂(dirHDDiagMeasure hMB u₁)
      = ∫⁻ z, ((starRingEnd ℂ) ⁻¹' s).indicator ρ z ∂(dirHDDiagMeasure hMB u₁) :=
        (lintegral_indicator (Complex.continuous_conj.measurable hs) _).symm
    _ = ∫⁻ z, (s.indicator ρ) (starRingEnd ℂ z) ∂(dirHDDiagMeasure hMB u₁) :=
        lintegral_congr fun z => by by_cases hz : starRingEnd ℂ z ∈ s <;> simp [Set.indicator, hz, hρ_inv]
    _ = ∫⁻ z, s.indicator ρ z ∂((dirHDDiagMeasure hMB u₁).map (starRingEnd ℂ)) :=
        (lintegral_map (hρ_m.indicator hs) Complex.continuous_conj.measurable).symm
    _ = ∫⁻ z in s, ρ z ∂(dirHDDiagMeasure hMB u₁) := by rw [hμ₁_conj, lintegral_indicator hs]

end WightmanMeasure2Symmetry

end

end SymmetryPhysics.QFT2D.Phi42D
