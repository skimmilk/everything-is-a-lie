/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanConv

/-!
# Unconditional Interacting 2-Point Wightman Spectral Measure `dirHDWightmanMeasure2`

Constructs the unconditional, polynomially tempered interacting 2-point Wightman spectral measure
`dirHDWightmanMeasure2 hm hlam : Measure ℂ` for `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`) on the
closed forward light cone `Γ_+ = {z : ℂ | |z.im| ≤ z.re}`:

1. **Definition & Forward-Cone Support (`dirHDWightmanMeasure2`, `dirHDWightmanMeasure2_ae_cone`):**
   `ν_W := (dirHDDiagMeasure hMB u₁).withDensity (e^{4 E} / ‖euclidLF normRadialDisk.fn z‖²)`.
2. **Universal `PosTestFnR2` Spectral Factorization (`dirHDDiagMeasure_posTestFn_eq`):**
   for EVERY `g : PosTestFnR2` (with NO radial symmetry assumption),
   `dirHDDiagMeasure hMB (dirHDOSMkC [g]) = ν_W.withDensity (‖euclidLF g.fn z‖²)`.
3. **Unconditional Polynomial Temperedness (`dirHDWightmanMeasure2_Iic_le`,
   `dirHDWightmanMeasure2_integrable_inv_pow6`, `dirHDWightmanMeasure2_integrable_exp_neg`):**
   proves `ν_W {z | z.re ≤ Λ} ≤ C Λ⁴` for all `Λ ≥ 1`, `∫ (1 + z.re)⁻⁶ ∂ν_W < ∞`, and
   `∫ exp(-δ z.re) ∂ν_W < ∞` for all `δ > 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section WightmanMeasure2

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Definition, Cone Support, and Universal `PosTestFnR2` Factorization -/

/-- **Unconditional Interacting 2-Point Wightman Spectral Measure** on energy–momentum space
`ℂ ≃ ℝ²` (`z = E + i p`) for `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`). -/
def dirHDWightmanMeasure2 : Measure ℂ :=
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let u₁ := dirHDOSMkC m hm lam hlam hMB
    (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
  (dirHDDiagMeasure hMB u₁).withDensity fun z =>
    ENNReal.ofReal (Real.exp (4 * z.re) / ‖euclidLF normRadialDisk.fn z‖ ^ 2)

lemma euclidLF_normRadialDisk_norm_ge_one {z : ℂ} (hz : |z.im| ≤ z.re) :
    1 ≤ ‖euclidLF normRadialDisk.fn z‖ := by
  have hp := (euclidLF_radial_cone_props normRadialDisk normRadialDisk_nonneg
    normRadialDisk_integral normRadialDisk_rotate).2 hz
  exact hp.2.trans (Complex.re_le_norm _)

theorem dirHDWightmanMeasure2_ae_cone :
    ∀ᵐ z ∂(dirHDWightmanMeasure2 hm hlam), |z.im| ≤ z.re := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let u₁ := dirHDOSMkC m hm lam hlam hMB
    (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (dirHDSpectralMeasure_ae_forward_cone hMB u₁)

lemma ae_withDensity_cancel_pos {μ ν : Measure ℂ} {f : ℂ → ℝ} (hf_m : Measurable f)
    (hpos_μ : ∀ᵐ z ∂μ, 0 < f z) (hpos_ν : ∀ᵐ z ∂ν, 0 < f z)
    (heq : μ.withDensity (fun z => ENNReal.ofReal (f z)) =
      ν.withDensity (fun z => ENNReal.ofReal (f z))) :
    μ = ν := by
  have hinv_m : Measurable (fun z : ℂ => ENNReal.ofReal (f z)⁻¹) :=
    ENNReal.measurable_ofReal.comp hf_m.inv
  have hfm : Measurable (fun z : ℂ => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf_m
  have hL : (μ.withDensity (fun z => ENNReal.ofReal (f z))).withDensity
      (fun z => ENNReal.ofReal (f z)⁻¹) = μ := by
    rw [← withDensity_mul _ hfm hinv_m]
    have hae : ((fun z => ENNReal.ofReal (f z)) * fun z => ENNReal.ofReal (f z)⁻¹) =ᵐ[μ] 1 :=
      hpos_μ.mono fun z hz => by
        dsimp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul hz.le, mul_inv_cancel₀ hz.ne', ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  have hR : (ν.withDensity (fun z => ENNReal.ofReal (f z))).withDensity
      (fun z => ENNReal.ofReal (f z)⁻¹) = ν := by
    rw [← withDensity_mul _ hfm hinv_m]
    have hae : ((fun z => ENNReal.ofReal (f z)) * fun z => ENNReal.ofReal (f z)⁻¹) =ᵐ[ν] 1 :=
      hpos_ν.mono fun z hz => by
        dsimp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul hz.le, mul_inv_cancel₀ hz.ne', ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  rw [← hL, heq, hR]

private lemma dirHDDiagMeasure_transfer_eq {t : ℝ} (ht : 0 ≤ t)
    (u : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    dirHDDiagMeasure hMB
        (dirHDConeClosedC hMB ((t : ℂ), 0) (by simpa [closedEuclidTube2D] using ht) u) =
      (dirHDDiagMeasure hMB u).withDensity fun z => ENNReal.ofReal (Real.exp (-2 * t * z.re)) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hfin : IsFiniteMeasure ((dirHDDiagMeasure hMB u).withDensity fun z =>
      ENNReal.ofReal (Real.exp (-2 * t * z.re))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * t * z.re)) ∂(dirHDDiagMeasure hMB u)
        ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂(dirHDDiagMeasure hMB u) :=
          lintegral_mono_ae ((dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (Real.exp_le_one_iff.mpr (by nlinarith [(abs_nonneg _).trans hz])))
      _ < ⊤ := by rw [lintegral_const, one_mul]; exact measure_lt_top _ _⟩
  refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
  rw [← dirHDDiagMeasure_fourier hMB _ w]
  have hm_f : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * t * z.re))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm_f (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hU_eq : dirHDSpacetimeU hMB w
        (dirHDConeClosedC hMB ((t : ℂ), 0) (by simpa [closedEuclidTube2D] using ht) u) =
      dirHDConeClosedC hMB (I * ((-w.re : ℝ) : ℂ), (w.im : ℂ))
        (by change |((w.im : ℝ) : ℂ).im| ≤ (I * ((-w.re : ℝ) : ℂ)).re; simp)
        (dirHDConeClosedC hMB ((t : ℂ), 0) (by simpa [closedEuclidTube2D] using ht) u) := by
    have h := congr_arg
      (fun T => T (dirHDConeClosedC hMB ((t : ℂ), 0) (by simpa [closedEuclidTube2D] using ht) u))
      (dirHDConeClosedC_minkowski_eq hMB (-w.re) w.im)
    exact h.symm
  rw [hU_eq, dirHDConeClosedC_adjoint, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, ← dirHDConeClosedC_add, ← dirHDConeClosedC_add,
    dirHDConeClosedC_inner_self]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
  unfold coneExpKernel; rw [← Complex.exp_add]; congr 1
  have hre : (starRingEnd ℂ w * z).re = w.re * z.re + w.im * z.im := by simp [Complex.mul_re]
  rw [hre]; simp only [Prod.fst_add, Prod.snd_add, Complex.conj_ofReal, map_zero, neg_zero]
  push_cast; ring

/-- **Universal `PosTestFnR2` Spectral Factorization:**
for EVERY `g : PosTestFnR2` (with NO radial symmetry assumption),
`dirHDDiagMeasure hMB (dirHDOSMkC [g]) = (dirHDWightmanMeasure2 hm hlam).withDensity (‖euclidLF g.fn z‖²)`. -/
theorem dirHDDiagMeasure_posTestFn_eq (g : PosTestFnR2) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1)) =
      (dirHDWightmanMeasure2 hm hlam).withDensity fun z =>
        ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let R : ℕ := g.fn.suppRadius
  have hR1 : 1 ≤ R := g.fn.one_le_suppRadius
  let c : ℝ := (R : ℝ) + 1
  have hc : (R : ℝ) < c := by dsimp only [c]; linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hrho_supp : normRadialDisk.fn.SupportedIn 1 := fun x hx =>
    normRadialDisk.diskSupp x fun hmem => by
      change x.1 ^ 2 + x.2 ^ 2 < 1 ^ 2 at hmem
      rcases hx with h | h | h | h <;> norm_num at h <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have hrho_eq : testFnShiftPos normRadialDisk.fn hrho_supp (c := 2) (by norm_num) =
      normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two := by ext x; rfl
  have hfact := dirHDDiagMeasure_conv_factorization hMB (by norm_num : 1 ≤ 1) hR1
    normRadialDisk.fn g.fn hrho_supp g.fn.supportedIn_suppRadius (by norm_num : ((1 : ℕ) : ℝ) < 2) hc
  rw [hrho_eq] at hfact
  have hg_shift : dirHDOSMkC m hm lam hlam hMB
        (Finsupp.single [testFnShiftPos g.fn g.fn.supportedIn_suppRadius hc] 1) =
      dirHDConeClosedC hMB ((c : ℂ), 0) (by simpa [closedEuclidTube2D] using hc_nn)
        (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1)) := by
    have hreal_c := congr_arg
      (fun T => T (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1)))
      (dirHDConeClosedC_real_eq hMB hc_nn 0)
    simp only [Complex.ofReal_zero] at hreal_c
    rw [hreal_c]
    change _ = HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB c hc_nn)
      (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB 0)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB (Finsupp.single [g] 1))))
    rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
      HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk]
    congr 1
    simp only [posPolyTimeShift, posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    ext x; simp [testFnShiftPos, PosTestFnR2.translateTime, PosTestFnR2.translateSpace]
  rw [hg_shift, dirHDDiagMeasure_transfer_eq hm hlam hc_nn] at hfact
  let u₁ := dirHDOSMkC m hm lam hlam hMB
    (Finsupp.single [normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two] 1)
  have hm1 : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * c * z.re))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable
  have hm2 : Measurable (fun z : ℂ =>
      ENNReal.ofReal (Real.exp (-2 * 2 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul
        ((continuous_euclidLF _).norm.pow 2)).measurable
  have hm_w : Measurable (fun z : ℂ =>
      ENNReal.ofReal (Real.exp (4 * z.re) / ‖euclidLF normRadialDisk.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable.div
        ((continuous_euclidLF _).norm.pow 2).measurable)
  have hm_g : Measurable (fun z : ℂ => ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_euclidLF _).norm.pow 2).measurable
  let factor : ℂ → ℝ := fun z =>
    Real.exp (-2 * c * z.re) * (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)
  have hfac_m : Measurable factor :=
    (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).measurable.mul
      ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul
        ((continuous_euclidLF _).norm.pow 2)).measurable
  have hL_eq : ((dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1))).withDensity
        fun z => ENNReal.ofReal (Real.exp (-2 * c * z.re))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-2 * 2 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)) =
      (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1))).withDensity
        fun z => ENNReal.ofReal (factor z) := by
    rw [← withDensity_mul _ hm1 hm2]
    refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [Pi.mul_apply, factor]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring_nf
  have hR_eq : ((dirHDWightmanMeasure2 hm hlam).withDensity
        fun z => ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2)).withDensity
        (fun z => ENNReal.ofReal (factor z)) =
      (dirHDDiagMeasure hMB u₁).withDensity
        fun z => ENNReal.ofReal (Real.exp (-2 * c * z.re) * ‖euclidLF g.fn z‖ ^ 2) := by
    unfold dirHDWightmanMeasure2
    have hm_wg : Measurable ((fun z : ℂ => ENNReal.ofReal (Real.exp (4 * z.re) / ‖euclidLF normRadialDisk.fn z‖ ^ 2)) *
        fun z : ℂ => ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2)) := hm_w.mul hm_g
    have hm_fac : Measurable (fun z : ℂ => ENNReal.ofReal (factor z)) :=
      ENNReal.measurable_ofReal.comp hfac_m
    rw [← withDensity_mul _ hm_w hm_g, ← withDensity_mul _ hm_wg hm_fac]
    refine withDensity_congr_ae ((dirHDSpectralMeasure_ae_forward_cone hMB u₁).mono fun z hz => ?_)
    dsimp only [Pi.mul_apply, factor]
    have hphi : 1 ≤ ‖euclidLF normRadialDisk.fn z‖ := euclidLF_normRadialDisk_norm_ge_one hz
    have hphi2 : (0 : ℝ) < ‖euclidLF normRadialDisk.fn z‖ ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : Real.exp (4 * z.re) * Real.exp (-4 * z.re) = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (4 * z.re) / ‖euclidLF normRadialDisk.fn z‖ ^ 2 * ‖euclidLF g.fn z‖ ^ 2 *
        (Real.exp (-2 * c * z.re) * (Real.exp (-4 * z.re) * ‖euclidLF normRadialDisk.fn z‖ ^ 2)) =
        (Real.exp (4 * z.re) * Real.exp (-4 * z.re)) *
        (‖euclidLF normRadialDisk.fn z‖ ^ 2 / ‖euclidLF normRadialDisk.fn z‖ ^ 2) *
        (Real.exp (-2 * c * z.re) * ‖euclidLF g.fn z‖ ^ 2) := by ring
    rw [h1, hexp, div_self hphi2.ne', one_mul, one_mul]
  have hcone_g : ∀ᵐ z ∂((dirHDWightmanMeasure2 hm hlam).withDensity fun z => ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2)),
      |z.im| ≤ z.re :=
    (withDensity_absolutelyContinuous _ _).ae_le (dirHDWightmanMeasure2_ae_cone hm hlam)
  refine ae_withDensity_cancel_pos hfac_m
    ((dirHDSpectralMeasure_ae_forward_cone hMB _).mono fun z hz => by
      have hphi := euclidLF_normRadialDisk_norm_ge_one hz
      dsimp only [factor]; positivity)
    (hcone_g.mono fun z hz => by
      have hphi := euclidLF_normRadialDisk_norm_ge_one hz
      dsimp only [factor]; positivity)
    ?_
  rw [← hL_eq, hfact, ← hR_eq]

/-! ### 2. Unconditional Polynomial Temperedness (`ν_W({E ≤ Λ}) ≤ C Λ⁴`) -/

/-- **Unconditional Polynomial Growth Bound on `dirHDWightmanMeasure2`:**
there exists an explicit constant `C ≥ 0` (independent of `Λ`) such that for every `Λ ≥ 1`,
`dirHDWightmanMeasure2 hm hlam {z : ℂ | z.re ≤ Λ} ≤ ENNReal.ofReal (C * Λ ^ 4)`. -/
theorem dirHDWightmanMeasure2_Iic_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ →
      dirHDWightmanMeasure2 hm hlam {z : ℂ | z.re ≤ Λ} ≤ ENNReal.ofReal (C * Λ ^ 4) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let S2 : ℝ := dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 2)
  have hS2_nn : 0 ≤ S2 :=
    dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg 2 x
  let C₀ : ℝ := normRadialDisk.fn.supNorm ^ 2 * S2
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (sq_nonneg _) hS2_nn
  refine ⟨256 * Real.exp 1 * C₀, by positivity, fun {Λ} hΛ => ?_⟩
  let ε : ℝ := 1 / (4 * Λ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let g : PosTestFnR2 := (scaledRadialDisk ε hε).toPosTestFnR2 hε (by linarith : ε < 2 * ε)
  have hfact := dirHDDiagMeasure_posTestFn_eq hm hlam g
  have hlf_g (z : ℂ) : euclidLF g.fn z =
      Complex.exp (-(2 * ε : ℝ) * (z.re : ℂ)) * euclidLF (scaledRadialDisk ε hε).fn z := by
    unfold euclidLF
    rw [← (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (2 * ε, 0)).integral_comp'
      (f := MeasurableEquiv.addRight (2 * ε, 0)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : (x.1 + 2 * ε - 2 * ε, x.2 - 0) = x := by ext <;> ring
    simp only [g, DiskTestFnR2.toPosTestFnR2, MeasurableEquiv.coe_addRight, TestFnR2.translate_toFun,
      Prod.fst_add, Prod.snd_add, add_zero]
    rw [hx]; unfold coneExpKernel; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hnorm_g {z : ℂ} (hz : |z.im| ≤ z.re) : Real.exp (-4 * ε * z.re) ≤ ‖euclidLF g.fn z‖ ^ 2 := by
    rw [hlf_g z, norm_mul, mul_pow, Complex.norm_exp]
    have hre : (-(2 * ε : ℝ) * (z.re : ℂ)).re = -(2 * ε) * z.re := by simp
    rw [hre, ← Real.exp_nat_mul]
    have hphi : 1 ≤ ‖euclidLF (scaledRadialDisk ε hε).fn z‖ := by
      have hp := (euclidLF_radial_cone_props (scaledRadialDisk ε hε) (scaledRadialDisk_nonneg hε)
        (scaledRadialDisk_integral hε) (scaledRadialDisk_rotate hε)).2 hz
      exact hp.2.trans (Complex.re_le_norm _)
    have h1 : (1 : ℝ) ≤ ‖euclidLF (scaledRadialDisk ε hε).fn z‖ ^ 2 := by nlinarith
    have heq : Real.exp (-4 * ε * z.re) = Real.exp ((2 : ℕ) * (-(2 * ε) * z.re)) := by
      congr 1; push_cast; ring
    rw [heq]; nlinarith [Real.exp_pos ((2 : ℕ) * (-(2 * ε) * z.re))]
  have hms : MeasurableSet {z : ℂ | z.re ≤ Λ} :=
    measurableSet_le Complex.continuous_re.measurable measurable_const
  have hμ_univ : (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1))) Set.univ ≤
      ENNReal.ofReal (C₀ * ε ^ (-4 : ℤ)) := by
    have hnorm : (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1))) Set.univ =
        ENNReal.ofReal (‖dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1)‖ ^ 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def, dirHDDiagMeasure_univ_real]
    rw [hnorm]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold dirHDOSMkC; rw [LinearIsometry.norm_map, dirHDOSMk_norm_sq]
    have hpair : dirHDInfOSBilinFun m hm lam hlam (Finsupp.single [g] 1) (Finsupp.single [g] 1) =
        dirHDInfSchwinger m hm lam hlam 2 ![g.fn.reflect1, g.fn] := by
      simp only [dirHDInfOSBilinFun, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
      exact dirHDInfSchwinger_cast (by simp) m hm lam hlam _ _ fun i => by fin_cases i <;> rfl
    rw [hpair]
    have hsupp := scaledRadialDisk_toPos_supportedIn hε hε_half
    have habs := dirHDInfSchwinger_abs_le_prod_supNorm hMB (R := 2) ![g.fn.reflect1, g.fn]
      (fun i => by fin_cases i; exact hsupp.2; exact hsupp.1)
    rw [Fin.prod_univ_two] at habs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TestFnR2.supNorm_reflect1, ← sq] at habs
    have hsup_g : g.fn.supNorm = (ε ^ 2)⁻¹ * normRadialDisk.fn.supNorm := by
      change ((scaledRadialDisk ε hε).fn.translate (2 * ε, 0)).supNorm = _
      rw [TestFnR2.supNorm_translate, scaledRadialDisk_supNorm hε]
    rw [hsup_g] at habs
    refine (le_abs_self _).trans (habs.trans_eq ?_)
    dsimp only [C₀, S2]; rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, mul_pow, inv_pow]
    ring
  have hkey : ENNReal.ofReal (Real.exp (-1)) * dirHDWightmanMeasure2 hm hlam {z : ℂ | z.re ≤ Λ} ≤
      ENNReal.ofReal (C₀ * ε ^ (-4 : ℤ)) := by
    calc ENNReal.ofReal (Real.exp (-1)) * dirHDWightmanMeasure2 hm hlam {z : ℂ | z.re ≤ Λ}
        = ∫⁻ _z in {z : ℂ | z.re ≤ Λ}, ENNReal.ofReal (Real.exp (-1))
            ∂(dirHDWightmanMeasure2 hm hlam) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in {z : ℂ | z.re ≤ Λ}, ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2)
            ∂(dirHDWightmanMeasure2 hm hlam) := by
          refine setLIntegral_mono_ae' hms ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz hzΛ => ?_)
          refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans (hnorm_g hz))
          have h4ε : 4 * ε * Λ = 1 := by
            dsimp only [ε]; field_simp [(by linarith : (0 : ℝ) < Λ).ne']
          have hz_le : z.re ≤ Λ := hzΛ
          nlinarith
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖euclidLF g.fn z‖ ^ 2) ∂(dirHDWightmanMeasure2 hm hlam) :=
          setLIntegral_le_lintegral _ _
      _ = (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [g] 1))) Set.univ := by
          rw [hfact, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ENNReal.ofReal (C₀ * ε ^ (-4 : ℤ)) := hμ_univ
  have hexp_mul := mul_le_mul_of_nonneg_left hkey (zero_le (a := ENNReal.ofReal (Real.exp 1)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hexp_mul
  refine hexp_mul.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [ε]; rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, one_div, ← inv_pow, inv_inv, mul_pow]
  ring

/-- **Unconditional Polynomial Integrability (`∫ (1 + z.re)⁻⁶ ∂ν_W < ∞`):**
certifies that `dirHDWightmanMeasure2 hm hlam` is a polynomially tempered Radon measure of order
at most 6 on the forward light cone. -/
theorem dirHDWightmanMeasure2_integrable_inv_pow6 :
    Integrable (fun z : ℂ => (1 + z.re)⁻¹ ^ 6) (dirHDWightmanMeasure2 hm hlam) := by
  obtain ⟨C, hC, hbd⟩ := dirHDWightmanMeasure2_Iic_le hm hlam
  let ν := dirHDWightmanMeasure2 hm hlam
  have hmeas : AEStronglyMeasurable (fun z : ℂ => (1 + z.re)⁻¹ ^ 6) ν :=
    ((continuous_const.add Complex.continuous_re).measurable.inv.pow_const 6).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  let shell (n : ℕ) : Set ℂ := {z : ℂ | (n : ℝ) ≤ z.re ∧ z.re < (n : ℝ) + 1}
  have hcov : ∀ᵐ z ∂ν, z ∈ ⋃ n : ℕ, shell n := (dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => by
    have hnn : 0 ≤ z.re := (abs_nonneg _).trans hz
    exact Set.mem_iUnion.mpr ⟨Nat.floor z.re, Nat.floor_le hnn, Nat.lt_floor_add_one z.re⟩
  have hle_sum : ∫⁻ z, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν ≤
      ∑' n : ℕ, ∫⁻ z in shell n, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν := by
    calc ∫⁻ z, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν
        = ∫⁻ z in ⋃ n : ℕ, shell n, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν := by
          conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hcov]
      _ ≤ ∑' n : ℕ, ∫⁻ z in shell n, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν := lintegral_iUnion_le _ _
  have hterm (n : ℕ) : ∫⁻ z in shell n, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν ≤
      ENNReal.ofReal (16 * C * (((n : ℝ) + 1)⁻¹ ^ 2)) := by
    have hshell_m : MeasurableSet (shell n) :=
      (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
        (measurableSet_lt Complex.continuous_re.measurable measurable_const)
    have hsub : shell n ⊆ {z : ℂ | z.re ≤ (n : ℝ) + 1} := fun z hz => hz.2.le
    calc ∫⁻ z in shell n, ‖(1 + z.re)⁻¹ ^ 6‖ₑ ∂ν
        ≤ ∫⁻ _z in shell n, ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 6) ∂ν := by
          refine setLIntegral_mono_ae' hshell_m (ae_of_all _ fun z hz => ?_)
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1z : (n : ℝ) + 1 ≤ 1 + z.re := by linarith [hz.1]
          have h1z_pos : (0 : ℝ) < 1 + z.re := lt_of_lt_of_le hpos h1z
          rw [Real.enorm_eq_ofReal (by positivity)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos h1z) 6)
      _ = ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 6) * ν (shell n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 6) * ν {z : ℂ | z.re ≤ (n : ℝ) + 1} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 6) * ENNReal.ofReal (C * ((n : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (hbd (by linarith [Nat.cast_nonneg (α := ℝ) n])) zero_le
      _ = ENNReal.ofReal ((((n : ℝ) + 1)⁻¹ ^ 6) * (C * ((n : ℝ) + 1) ^ 4)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (16 * C * (((n : ℝ) + 1)⁻¹ ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have heq : (((n : ℝ) + 1)⁻¹ ^ 6) * (C * ((n : ℝ) + 1) ^ 4) =
              C * (((n : ℝ) + 1)⁻¹ ^ 2) := by field_simp [hpos.ne']
          rw [heq]; nlinarith [show (0 : ℝ) ≤ (((n : ℝ) + 1)⁻¹ ^ 2) by positivity]
  have hsum_fin : (∑' n : ℕ, ENNReal.ofReal (16 * C * (((n : ℝ) + 1)⁻¹ ^ 2))) < ⊤ := by
    have hsumm : Summable (fun n : ℕ => 16 * C * (((n : ℝ) + 1)⁻¹ ^ 2)) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simp [Real.summable_nat_pow_inv]
      have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr h2
      refine (hshift.mul_left (16 * C)).congr fun n => ?_
      push_cast; rw [inv_pow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (hle_sum.trans (ENNReal.tsum_le_tsum hterm)) hsum_fin

/-- **Unconditional Exponential Integrability (`∫ exp(-δ z.re) ∂ν_W < ∞` for every `δ > 0`).** -/
theorem dirHDWightmanMeasure2_integrable_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℂ => Real.exp (-δ * z.re)) (dirHDWightmanMeasure2 hm hlam) := by
  let M : ℝ := (1 + (6 : ℕ).factorial / δ ^ 6) * 2 ^ 6
  refine ((dirHDWightmanMeasure2_integrable_inv_pow6 hm hlam).const_mul M).mono'
    (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).aestronglyMeasurable
    ((dirHDWightmanMeasure2_ae_cone hm hlam).mono fun z hz => ?_)
  have hnn : 0 ≤ z.re := (abs_nonneg _).trans hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : (1 + z.re) ^ 6 ≤ 2 ^ 6 * (1 + z.re ^ 6) := by
    rcases le_total z.re 1 with h | h
    · have : (1 + z.re) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      linarith [show (0 : ℝ) ≤ 2 ^ 6 * z.re ^ 6 by positivity]
    · have : (1 + z.re) ^ 6 ≤ (2 * z.re) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ 2 ^ 6 by positivity]
  have h2 : (1 + z.re ^ 6) * Real.exp (-δ * z.re) ≤ 1 + (6 : ℕ).factorial / δ ^ 6 := by
    have hfac := Real.pow_div_factorial_le_exp (δ * z.re) (by positivity) 6
    have h6 : z.re ^ 6 * Real.exp (-δ * z.re) ≤ (6 : ℕ).factorial / δ ^ 6 := by
      have hle : z.re ^ 6 ≤ (6 : ℕ).factorial / δ ^ 6 * Real.exp (δ * z.re) := by
        calc z.re ^ 6 = (6 : ℕ).factorial / δ ^ 6 * ((δ * z.re) ^ 6 / (6 : ℕ).factorial) := by
              rw [mul_pow]; field_simp [hδ.ne', (Nat.cast_pos.mpr (Nat.factorial_pos 6)).ne']
          _ ≤ (6 : ℕ).factorial / δ ^ 6 * Real.exp (δ * z.re) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-δ * z.re)).le
      rw [mul_assoc, ← Real.exp_add, show δ * z.re + -δ * z.re = 0 by ring, Real.exp_zero, mul_one] at hmul
      exact hmul
    have he1 : Real.exp (-δ * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [add_mul, one_mul]; linarith
  have hpos : 0 < (1 + z.re) ^ 6 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc Real.exp (-δ * z.re) * (1 + z.re) ^ 6
      ≤ Real.exp (-δ * z.re) * (2 ^ 6 * (1 + z.re ^ 6)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 ^ 6 * ((1 + z.re ^ 6) * Real.exp (-δ * z.re)) := by ring
    _ ≤ 2 ^ 6 * (1 + (6 : ℕ).factorial / δ ^ 6) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M := by dsimp only [M]; ring

end WightmanMeasure2

end

end SymmetryPhysics.QFT2D.Phi42D
