/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalar01CPT4D

/-!
# Unconditional General-`n` BHW, Distributional Spectral CPT, and Non-Constant 4D Witnesses

Capstone assembly uniting `WightmanNPointDistributionalCPT`, `UnconditionalDynamicalCPT4DOp`, and
`FreeScalar01CPT4D` with four genuinely non-constant four-dimensional witnesses (for Wightman
functions represented by a polynomially-bounded real-`SL(2, ℂ)`-covariant density `f` against a
polynomially-tempered positive spectral measure `μ` supported on `(V̄₊)^m`, which is automatic for
2-point Källén–Lehmann and an explicit spectral-density hypothesis for `n ≥ 3`):

1. **4D Free Massive Scalar Field (`m > 0`) on `H_m⁺` (`freeScalarTwoPointW_unconditional_cpt_witness`):**
   Nonzero, non-constant, Lorentz-invariant mass-shell spectral transform (singular on the light
   cone, analytic at every real Jost point), proving global `ExtendedTube 1` BHW holomorphy,
   `PT = -I₄` invariance, Schwartz boundary values, and distributional CPT with Bose sign `η = +1`.
2. **Non-Constant `m = 2` (3-Point) Lebesgue-Cone Scalar (`twoPointConeW_unconditional_cpt_witness`):**
   Nonzero, non-constant spectral transform on `(V̄₊)²` with nontrivial coordinate reversal `z₀ ↔ z₁`,
   proving global `ExtendedTube 2` BHW holomorphy and distributional CPT with Bose sign `η = +1`.
3. **Non-Constant `m = 1` (2-Point) Chiral Weyl `(1/2, 0)` Spinor (`weylConeW_unconditional_cpt_witness`):**
   Nonzero, non-constant `SL(2, ℂ)`-covariant spinor spectral transform on `V̄₊`, proving global
   `ExtendedTube 1` spinor BHW holomorphy and distributional spinor CPT with Fermi sign `η = -1`.
4. **Non-Constant 0+1-Particle Massive Klein–Gordon Truncation Operator `Θ` Witness
   (`freeScalar01Field_unconditional_cpt_witness` from `FreeScalar01CPT4D`):** Instantiates
   `unconditional_cpt_operator_from_spectral_wlc` on `freeScalar01Field hm` (a non-constant
   0+1-particle truncation that satisfies all `WightmanField4D` axioms and distributional WLC,
   while not being spacelike-local on 1-particle states), including the exact field CPT law
   `Θ (φ(f) ψ) = φ†(cptTestFn f) (Θ ψ)` on Borchers words.
5. **Master Capstone Theorem (`unconditional_npt_bhw_and_cpt_4d_master`).**
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: 4D Free Massive Scalar Field Witness on the Mass Hyperboloid `H_m⁺` -/

/-- 1-point Lorentz-invariant mass-shell spectral measure on `H_m⁺ ⊂ V̄₊` (`m > 0`). -/
def freeScalarSpectralMeasure {m : ℝ} (hm : 0 < m) : Measure (Fin 1 → Momentum) :=
  (onShellMomentumMeasure hm).map (fun p _ => p)

/-- 4D free massive scalar 2-point Wightman function (`m > 0`) as a spectral Laplace transform on `H_m⁺`. -/
def freeScalarTwoPointW {m : ℝ} (hm : 0 < m) (z : Fin 1 → (Fin 4 → ℂ)) : ℂ :=
  nPointLaplaceWightman 1 (freeScalarSpectralMeasure hm) (fun _ => 1) z

private lemma freeScalarSpectralMeasure_polyTempered {m : ℝ} (hm : 0 < m) :
    IsPolyTemperedSpectral 1 (freeScalarSpectralMeasure hm) := by
  have hem : Continuous (fun p : Momentum => fun _ : Fin 1 => p) := continuous_pi fun _ => continuous_id
  refine ⟨?_, 6, ?_⟩
  · rw [freeScalarSpectralMeasure, Measure.map_apply hem.measurable (closedForwardConeConfig_measurable 1).compl,
      show (fun p : Momentum => fun _ : Fin 1 => p) ⁻¹' (ClosedForwardConeConfig 1)ᶜ =
        Spacetime.Wightman.ClosedForwardConeᶜ by ext p; simp [ClosedForwardConeConfig, closedForwardCone_eq]]
    exact onShellMomentumMeasure_support hm
  · have hcont : Continuous fun p : Fin 1 → Momentum => ((1 + ∑ k : Fin 1, ‖p k‖) ^ 6)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (pow_pos (by
        have h0 : 0 ≤ ∑ k : Fin 1, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _; linarith) 6).ne'
    rw [freeScalarSpectralMeasure, integrable_map_measure hcont.aestronglyMeasurable hem.measurable.aemeasurable]
    exact (integrable_inv_poly6_onShellMomentumMeasure hm).congr (ae_of_all _ fun p => by simp)

private lemma freeScalarSpectralMeasure_sl2_inv {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Measure.map (sl2ActConfig A) (freeScalarSpectralMeasure hm) = freeScalarSpectralMeasure hm := by
  have hem : Measurable (fun p : Momentum => fun _ : Fin 1 => p) := measurable_pi_lambda _ fun _ => measurable_id
  have hsl2 : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  rw [freeScalarSpectralMeasure, Measure.map_map (continuous_sl2ActConfig A).measurable hem,
    show sl2ActConfig A ∘ (fun p : Momentum => fun _ : Fin 1 => p) = (fun p : Momentum => fun _ : Fin 1 => p) ∘ sl2Act A from rfl,
    ← Measure.map_map hem hsl2, onShellMomentumMeasure_lorentz_inv hm A]

/-- **Witness 1 (4D Free Massive Scalar Field `m > 0` on `H_m⁺`):**
`freeScalarTwoPointW hm` is nonzero and non-constant on `ForwardTube 1`, genuinely Lorentz-invariant
and polynomially tempered (singular on the light cone, analytic at every real Jost point), extends
unconditionally to `ExtendedTube 1` with `PT = -I₄` invariance and Schwartz boundary values, and
satisfies all three sides of `unconditional_spectral_dynamical_cpt_scalar` with Bose sign `η = +1`. -/
theorem freeScalarTwoPointW_unconditional_cpt_witness {m : ℝ} (hm : 0 < m) :
    let W := freeScalarTwoPointW hm; let W_ext := bhwExtendScalar W
    W (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
    W (fun _ => ![I, 0, 0, 0]) ≠ W (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube 1) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, W_ext (-z) = W_ext z) ∧
    SatisfiesWLC 1 W_ext 1 ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, W_ext z = 1 * W_ext (revConfig z)) ∧
    (∀ φ : SchwartzMap (Fin 1 → Momentum) ℂ,
      nPointDistWightman 1 (freeScalarSpectralMeasure hm) (fun _ => 1) φ =
        1 * nPointDistWightman 1 (freeScalarSpectralMeasure hm) (fun _ => 1) (revSchwartz 1 φ)) := by
  have hμ := freeScalarSpectralMeasure_polyTempered hm
  have hf : IsPolyBoundedDensity (freeScalarSpectralMeasure hm) (fun _ => (1 : ℂ)) :=
    ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩
  obtain ⟨hdh, _, _, hpt, _, _, _⟩ := unconditional_spectral_bhw_scalar hμ hf (freeScalarSpectralMeasure_sl2_inv hm) (fun _ => ae_of_all _ fun _ => rfl)
  obtain ⟨heqv1, heqv2⟩ := unconditional_spectral_dynamical_cpt_scalar (η := 1) hμ hf (freeScalarSpectralMeasure_sl2_inv hm) (fun _ => ae_of_all _ fun _ => rfl)
  have hext : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1,
      bhwExtendScalar (freeScalarTwoPointW hm) z = 1 * bhwExtendScalar (freeScalarTwoPointW hm) (revConfig z) :=
    fun z _ => by rw [one_mul]; congr 1; funext k; fin_cases k; rfl
  have him_val (t : ℝ) (ht : 0 < t) :
      (freeScalarTwoPointW hm (fun _ => ![(t : ℂ) * I, 0, 0, 0])).re =
        ∫ q : Fin 3 → ℝ, Real.exp (-t * omegaMass m q) ∂(onShellMeasure m) := by
    have hz : (fun _ : Fin 1 => ![(t : ℂ) * I, 0, 0, 0]) ∈ Spacetime.WightmanTube.ForwardTube 1 :=
      fun _ => ⟨by simp [imVec, ht], by simp [imVec, minkowskiQuad]; positivity⟩
    have hint := integrable_nPointLaplaceWightman_integrand hμ.toLaplaceTempered hf hz
    unfold freeScalarTwoPointW nPointLaplaceWightman
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    have hre : (fun p : Fin 1 → Momentum => Complex.reCLM (1 * Complex.exp (I * ∑ k : Fin 1,
        minkowskiBilinC (ofRealVec (p k)) ![(t : ℂ) * I, 0, 0, 0]))) = fun p => Real.exp (-t * p 0 0) :=
      funext fun p => by
        rw [one_mul, show Complex.exp (I * ∑ k : Fin 1, minkowskiBilinC (ofRealVec (p k)) ![(t : ℂ) * I, 0, 0, 0]) =
          ((Real.exp (-t * p 0 0) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; congr 1; simp [minkowskiBilinC, ofRealVec]; linear_combination (t : ℂ) * (p 0 0 : ℂ) * Complex.I_sq]
        exact Complex.ofReal_re _
    have hc1 : Continuous fun p : Fin 1 → Momentum => Real.exp (-t * p 0 0) := by fun_prop
    have hc2 : Continuous fun p : Momentum => Real.exp (-t * p 0) := by fun_prop
    have hem : Measurable (fun p : Momentum => fun _ : Fin 1 => p) := measurable_pi_lambda _ fun _ => measurable_id
    rw [hre, freeScalarSpectralMeasure,
      integral_map hem.aemeasurable hc1.aestronglyMeasurable,
      onShellMomentumMeasure, integral_map (continuous_onShellFourMom_cpt hm).measurable.aemeasurable hc2.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun q => by simp [onShellFourMom_zero])
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioo (-1 : ℝ) 1
  have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hω_pos (q : Fin 3 → ℝ) : 0 < omegaMass m q := omegaMass_pos_cpt hm q
  have hω_le (q : Fin 3 → ℝ) (hq : q ∈ B) : omegaMass m q ≤ omegaMass m ![1, 1, 1] := Real.sqrt_le_sqrt (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := hq 0 trivial; have h1 := hq 1 trivial; have h2 := hq 2 trivial
    nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2])
  have hB_pos : 0 < (onShellMeasure m) B := by
    rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ hB_meas]
    have hvol_pos : 0 < (volume : Measure (Fin 3 → ℝ)) B := hB_open.measure_pos volume ⟨0, fun _ _ => by simp⟩
    have hlow : ∀ q ∈ B, ENNReal.ofReal (invEnergyDensity m ![1, 1, 1]) ≤ ENNReal.ofReal (invEnergyDensity m q) := fun q hq => by
      refine ENNReal.ofReal_le_ofReal ?_; unfold invEnergyDensity
      exact one_div_le_one_div_of_le (mul_pos two_pos (hω_pos q)) (by linarith [hω_le q hq])
    calc 0 < ENNReal.ofReal (invEnergyDensity m ![1, 1, 1]) * volume B :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm _)).ne' hvol_pos.ne'
      _ = ∫⁻ _ in B, ENNReal.ofReal (invEnergyDensity m ![1, 1, 1]) ∂volume := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hB_meas hlow
  have hB_lt_top : (onShellMeasure m) B < ⊤ := by
    have hsub : B ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := fun q hq => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_eq_abs, abs_le]; exact ⟨(hq i trivial).1.le, (hq i trivial).2.le⟩
    exact lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (lorentzInvMeasure_le_volume hm _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top))
  have hpos_int (c : ℝ) (hc : 0 < c) {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g (onShellMeasure m))
      (hnn : ∀ q, 0 ≤ g q) (hlow : ∀ q ∈ B, c ≤ g q) : 0 < ∫ q, g q ∂(onShellMeasure m) := by
    have hle : ∫ q, B.indicator (fun _ => c) q ∂(onShellMeasure m) ≤ ∫ q, g q ∂(onShellMeasure m) :=
      integral_mono_ae ((integrable_indicator_iff hB_meas).mpr (integrableOn_const hB_lt_top.ne)) hg
        (ae_of_all _ fun q => by by_cases hqb : q ∈ B <;> simp [Set.indicator, hqb, hlow, hnn])
    rw [integral_indicator_const c hB_meas, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne) hc) hle
  have hne0 : freeScalarTwoPointW hm (fun _ => ![I, 0, 0, 0]) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; have h1 := him_val 1 zero_lt_one
    simp only [Complex.ofReal_one, one_mul, Complex.zero_re] at h1 hre
    have hpos := hpos_int (Real.exp (-omegaMass m ![1, 1, 1])) (Real.exp_pos _)
      (integrable_exp_neg_mul_omegaMass hm zero_lt_one) (fun _ => (Real.exp_pos _).le)
      (fun q hq => Real.exp_le_exp.mpr (by linarith [hω_le q hq]))
    linarith
  have hnonconst : freeScalarTwoPointW hm (fun _ => ![I, 0, 0, 0]) ≠ freeScalarTwoPointW hm (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) := by
    intro hEq; have hre := congr_arg Complex.re hEq
    have h1 := him_val 1 zero_lt_one; have h2 := him_val 2 zero_lt_two
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h1 h2
    have hdiff : ∫ q, (Real.exp (-1 * omegaMass m q) - Real.exp (-2 * omegaMass m q)) ∂(onShellMeasure m) = 0 := by
      rw [integral_sub (integrable_exp_neg_mul_omegaMass hm zero_lt_one) (integrable_exp_neg_mul_omegaMass hm zero_lt_two)]; linarith
    have hm_le (q : Fin 3 → ℝ) : m ≤ omegaMass m q :=
      calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
        _ ≤ Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i)])
    have hpos := hpos_int (Real.exp (-omegaMass m ![1, 1, 1]) * (1 - Real.exp (-m)))
      (mul_pos (Real.exp_pos _) (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm)]))
      (g := fun q => Real.exp (-1 * omegaMass m q) - Real.exp (-2 * omegaMass m q))
      ((integrable_exp_neg_mul_omegaMass hm zero_lt_one).sub (integrable_exp_neg_mul_omegaMass hm zero_lt_two))
      (fun q => by linarith [Real.exp_le_exp.mpr (show -2 * omegaMass m q ≤ -1 * omegaMass m q by linarith [hω_pos q])])
      (fun q hq => by
        rw [show Real.exp (-1 * omegaMass m q) - Real.exp (-2 * omegaMass m q) =
          Real.exp (-omegaMass m q) * (1 - Real.exp (-omegaMass m q)) by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hω_le q hq]))
          (by linarith [Real.exp_le_exp.mpr (show -omegaMass m q ≤ -m by linarith [hm_le q])])
          (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm)]) (Real.exp_pos _).le)
    linarith
  exact ⟨hne0, hnonconst, hdh, hpt, heqv1.mpr hext, hext, heqv2.mp hext⟩

/-! ### Section 2: Non-Constant `m = 2` Lebesgue-Cone Scalar & `m = 1` Chiral Weyl Spinor Witnesses -/

/-- **Witness 2 (Non-Constant `m = 2` 3-Point Lebesgue-Cone Scalar BHW + Distributional CPT):**
`twoPointConeW` on `(V̄₊)²` is nonzero, non-constant, swaps `z₀ ↔ z₁` nontrivially under `revConfig`,
extends unconditionally to `ExtendedTube 2`, and satisfies all three sides of distributional CPT (`η = +1`). -/
theorem twoPointConeW_unconditional_cpt_witness :
    let W_ext := bhwExtendScalar twoPointConeW
    twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
    twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ twoPointConeW (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube 2) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2, W_ext (-z) = W_ext z) ∧
    SatisfiesWLC 2 W_ext 1 ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2, W_ext z = 1 * W_ext (revConfig z)) ∧
    (∀ φ : SchwartzMap (Fin 2 → Momentum) ℂ,
      nPointDistWightman 2 (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => 1) φ =
        1 * nPointDistWightman 2 (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => 1) (revSchwartz 2 φ)) := by
  have hw := twoPointConeW_witness
  have hμ := isPolyTemperedSpectral_volume_restrict 2
  have hf : IsPolyBoundedDensity (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => (1 : ℂ)) :=
    ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩
  obtain ⟨hdh, _, _, hpt, _, _, _⟩ := unconditional_spectral_bhw_scalar hμ hf
    (fun A => measure_map_sl2ActConfig_volume_restrict A) (fun _ => ae_of_all _ fun _ => rfl)
  obtain ⟨heqv1, heqv2⟩ := unconditional_spectral_dynamical_cpt_scalar (η := 1) hμ hf
    (fun A => measure_map_sl2ActConfig_volume_restrict A) (fun _ => ae_of_all _ fun _ => rfl)
  have hdist : ∀ φ : SchwartzMap (Fin 2 → Momentum) ℂ,
      nPointDistWightman 2 (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => 1) φ =
        1 * nPointDistWightman 2 (volume.restrict (ClosedForwardConeConfig 2)) (fun _ => 1) (revSchwartz 2 φ) := by
    intro φ; rw [one_mul]; unfold nPointDistWightman
    have hmp : MeasurePreserving (revRealConfig (m := 2)) (volume.restrict (ClosedForwardConeConfig 2))
        (volume.restrict (ClosedForwardConeConfig 2)) := by
      have hm : Measurable (revRealConfig (m := 2)) := (revRealConfigCLE 2).continuous.measurable
      refine ⟨hm, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
      have hpre : revRealConfig ⁻¹' s ∩ ClosedForwardConeConfig 2 = revRealConfig ⁻¹' (s ∩ ClosedForwardConeConfig 2) := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, ClosedForwardConeConfig]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun k => h2 (Fin.rev k)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun k => by simpa [revRealConfig, Fin.rev_rev] using h2 (Fin.rev k)⟩⟩
      rw [hpre, ← Measure.map_apply hm (hs.inter (closedForwardConeConfig_measurable 2)), (measurePreserving_revRealConfig 2).map_eq]
    have hemb : MeasurableEmbedding (revRealConfig (m := 2)) := (revRealConfigCLE 2).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hmp.integral_comp hemb]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [nPointMinkFourierPos_revSchwartz])
  have hext := heqv2.mpr hdist
  exact ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hdh, hpt, heqv1.mpr hext, hext, hdist⟩

/-- Non-constant `m = 1` chiral Weyl `(1/2, 0)` Lebesgue-cone spinor spectral transform on `V̄₊`. -/
def weylConeW (α : Fin 2 → Fin 2) (z : Fin 1 → (Fin 4 → ℂ)) : ℂ :=
  nPointLaplaceWightman 1 (volume.restrict (ClosedForwardConeConfig 1)) (fun _ => weylEps (α 0) (α 1)) z

private lemma weylEps_sl2_covariant (A : SL2C) (α : Fin 2 → Fin 2) :
    weylEps (α 0) (α 1) = ∑ β : Fin 2 → Fin 2,
      (∏ k : Fin 2, weylLeftSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) * weylEps (β 0) (β 1) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
  let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    ⟨fun f => (f 0, f 1), fun p => ![p.1, p.2], fun f => by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
  have hprod (β : Fin 2 → Fin 2) : (∏ k : Fin 2, weylLeftSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) =
      A.1 (α 0) (β 0) * A.1 (α 1) (β 1) := by rw [Fin.prod_univ_two]; rfl
  simp_rw [hprod]
  rw [Fintype.sum_equiv e2 (fun β : Fin 2 → Fin 2 => (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * weylEps (β 0) (β 1))
    (fun p : Fin 2 × Fin 2 => (A.1 (α 0) p.1 * A.1 (α 1) p.2) * weylEps p.1 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  generalize α 0 = i₀; generalize α 1 = i₁; fin_cases i₀ <;> fin_cases i₁ <;>
    simp [Fin.sum_univ_two, weylEps] <;> first | linear_combination -hdet | linear_combination hdet | ring

/-- **Witness 3 (Non-Constant `m = 1` Chiral Weyl `(1/2, 0)` Spinor BHW + Distributional CPT):**
`weylConeW` on `V̄₊` is nonzero and non-constant, real-`SL(2, ℂ)`-covariant in `weylLeftSpinorRep`,
extends unconditionally to `ExtendedTube 1`, and satisfies spinor distributional CPT with Fermi sign `η = -1`. -/
theorem weylConeW_unconditional_cpt_witness :
    let W_ext := bhwExtendSpinor weylLeftSpinorRep weylConeW
    weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
    weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ weylConeW ![0, 1] (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube 1)) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, ∀ α, W_ext α (-z) = spinorProdAction weylLeftSpinorRep (-1, 1) W_ext α z) ∧
    SatisfiesSpinorWLC W_ext (-1) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1,
      W_ext α z = (-1) * spinorProdAction weylLeftSpinorRep (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) := by
  let μ₁ := (volume : Measure (Fin 1 → Momentum)).restrict (ClosedForwardConeConfig 1)
  have hμ := isPolyTemperedSpectral_volume_restrict 1
  have hf (α : Fin 2 → Fin 2) : IsPolyBoundedDensity μ₁ (fun _ => weylEps (α 0) (α 1)) :=
    ⟨aestronglyMeasurable_const, ‖weylEps (α 0) (α 1)‖, norm_nonneg _, 0, ae_of_all _ fun _ => by simp⟩
  have hcov (A : SL2C) (α : Fin 2 → Fin 2) := ae_of_all μ₁ fun _ => weylEps_sl2_covariant A α
  obtain ⟨_, hdh, _, _, hpt, _, _, _⟩ := unconditional_spectral_bhw_spinor isHolomorphicSpinorRep_weylLeft_n hμ hf
    (fun A => measure_map_sl2ActConfig_volume_restrict A) hcov
  obtain ⟨heqv1, heqv2⟩ := unconditional_spectral_dynamical_cpt_spinor isHolomorphicSpinorRep_weylLeft_n (η := -1)
    hμ hf (fun A => measure_map_sl2ActConfig_volume_restrict A) hcov
  have hdist : ∀ (α : Fin 2 → Fin 2) (φ : SchwartzMap (Fin 1 → Momentum) ℂ),
      nPointDistWightman 1 μ₁ (fun _ => weylEps (α 0) (α 1)) φ =
        (-1) * ∑ β : Fin 2 → Fin 2, (∏ k : Fin 2, weylLeftSpinorRep.holoRep (-1, 1) (α (Fin.rev k)) (β k)) *
          nPointDistWightman 1 μ₁ (fun _ => weylEps (β 0) (β 1)) (revSchwartz 1 φ) := by
    intro α φ
    have hrev1 : revSchwartz 1 φ = φ := by ext x; rw [revSchwartz_apply]; congr 1; funext k; fin_cases k; rfl
    have hprod_neg (β : Fin 2 → Fin 2) :
        (∏ k : Fin 2, weylLeftSpinorRep.holoRep (-1, 1) (α (Fin.rev k)) (β k)) =
          if β = fun k => α (Fin.rev k) then 1 else 0 := by
      have hne1 : weylLeftSpinorRep.holoRep (-1, 1) = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      have h0 : Fin.rev (0 : Fin 2) = 1 := rfl; have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
      rw [hne1, Fin.prod_univ_two]
      by_cases hβ : β = fun k => α (Fin.rev k)
      · subst hβ; simp
      · rw [if_neg hβ]; have hex : ∃ k : Fin 2, β k ≠ α (Fin.rev k) := by by_contra hall; push Not at hall; exact hβ (funext hall)
        rcases hex with ⟨k, hk⟩; fin_cases k
        · have hk0 : α 1 ≠ β 0 := fun he => hk (by simpa [h0] using he.symm)
          simp [h0, Matrix.one_apply, hk0]
        · have hk1 : α 0 ≠ β 1 := fun he => hk (by simpa [h1] using he.symm)
          simp [h1, Matrix.one_apply, hk1]
    rw [hrev1]; simp_rw [hprod_neg, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
    unfold nPointDistWightman; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have heps : weylEps (α (Fin.rev 0)) (α (Fin.rev 1)) = -weylEps (α 0) (α 1) := by
      have h0 : Fin.rev (0 : Fin 2) = 1 := rfl; have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
      rw [h0, h1]; generalize α 0 = i₀; generalize α 1 = i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [weylEps]
    dsimp only; rw [heps]; ring
  have hext := heqv2.mpr hdist
  have hsplit_2 (z : Fin 1 → (Fin 4 → ℂ)) :
      twoPointConeW (fun _ => z 0) = (weylConeW ![0, 1] z) * (weylConeW ![0, 1] z) := by
    have hW01 : weylConeW ![0, 1] z = ∫ p : Fin 1 → Momentum, Complex.exp (I * minkowskiBilinC (ofRealVec (p 0)) (z 0)) ∂μ₁ := by
      unfold weylConeW nPointLaplaceWightman; simp [weylEps]; rfl
    have hprod2 : twoPointConeW (fun _ => z 0) =
        ∫ p : Fin 2 → Momentum, ∏ k : Fin 2, (Set.indicator Spacetime.WightmanTube.ClosedForwardCone
          (fun q => Complex.exp (I * minkowskiBilinC (ofRealVec q) (z 0))) (p k)) ∂volume := by
      unfold twoPointConeW nPointLaplaceWightman; rw [← integral_indicator (closedForwardConeConfig_measurable 2)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ ClosedForwardConeConfig 2
      · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (hp 0), Set.indicator_of_mem (hp 1),
          Fin.sum_univ_two, Fin.prod_univ_two, mul_add, Complex.exp_add]
      · have hex : ∃ k : Fin 2, p k ∉ Spacetime.WightmanTube.ClosedForwardCone := by by_contra hall; push Not at hall; exact hp hall
        rcases hex with ⟨k, hk⟩; fin_cases k <;> (dsimp at hk; simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hk, Fin.prod_univ_two])
    have h1D : weylConeW ![0, 1] z =
        ∫ q : Momentum, Set.indicator Spacetime.WightmanTube.ClosedForwardCone
          (fun q => Complex.exp (I * minkowskiBilinC (ofRealVec q) (z 0))) q ∂volume := by
      rw [hW01]; dsimp only [μ₁]; rw [← integral_indicator (closedForwardConeConfig_measurable 1)]
      have heq := (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
        (g := fun q : Momentum => Set.indicator Spacetime.WightmanTube.ClosedForwardCone
          (fun q => Complex.exp (I * minkowskiBilinC (ofRealVec q) (z 0))) q)
      rw [← heq]; refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p 0 ∈ Spacetime.WightmanTube.ClosedForwardCone
      · have hp1 : p ∈ ClosedForwardConeConfig 1 := fun k => by fin_cases k; exact hp
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp1]
      · have hp1 : p ∉ ClosedForwardConeConfig 1 := fun h => hp (h 0)
        simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp1]
    rw [hprod2, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod, Fin.prod_univ_two, ← h1D]
  have hw2 := twoPointConeW_witness
  have h1s : twoPointConeW (fun _ => ![I, 0, 0, 0]) = weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) * weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) :=
    hsplit_2 (fun _ => ![I, 0, 0, 0])
  have h2s : twoPointConeW (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) = weylConeW ![0, 1] (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) * weylConeW ![0, 1] (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) :=
    hsplit_2 (fun _ => ![(2 : ℂ) * I, 0, 0, 0])
  exact ⟨fun h0 => hw2.2.2.2.2.1 (by rw [h1s, h0, zero_mul]),
    fun hEq => hw2.2.2.2.2.2.1 (by rw [h1s, h2s, hEq]), hdh, hpt, heqv1.mpr hext, hext⟩

/-! ### Section 3: Master Capstone Theorem -/

/-- **Master Capstone Theorem (Unconditional General-`n` BHW, Distributional Spectral Dynamical CPT,
Constructive Antiunitary `Θ`, and Four Non-Constant 4D Witnesses):**
Bundles general-`n` spectral-to-extended-tube BHW + Schwartz boundary values, the three-way
distributional spectral dynamical CPT equivalence for all `m : ℕ` and all holomorphic spinor reps `ρ`,
and four non-constant 4D witnesses: the 4D free massive scalar field on `H_m⁺` (`m > 0`), the
`m = 2` Lebesgue-cone scalar `twoPointConeW`, the chiral Weyl `(1/2, 0)` spinor `weylConeW` (`η = -1`),
and the constructive antiunitary CPT operator `Θ` (including Poincaré and field CPT laws) on the
non-constant 0+1-particle massive Klein–Gordon truncation `FreeScalar01Hilbert hm` (non-local on
1-particle states). -/
theorem unconditional_npt_bhw_and_cpt_4d_master :
    (∀ {d m : ℕ} (ρ : SpinorRep d), IsHolomorphicSpinorRep ρ →
      ∀ (μ : Measure (Fin m → Momentum)) (f : (Fin (m + 1) → Fin d) → (Fin m → Momentum) → ℂ) (η : ℂ),
        IsPolyTemperedSpectral m μ → (∀ α, IsPolyBoundedDensity μ (f α)) →
        (∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ) →
        (∀ (A : SL2C) (α : Fin (m + 1) → Fin d), ∀ᵐ p ∂μ, f α (sl2ActConfig A p) =
          ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (realSL2CEmbed A) (α k) (β k)) * f β p) →
        let W_ext := bhwExtendSpinor ρ (fun α => nPointLaplaceWightman m μ (f α))
        (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
        (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
          ∀ α, W_ext α (-z) = spinorProdAction ρ (-1, 1) W_ext α z) ∧
        (SatisfiesSpinorWLC W_ext η ↔
          ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
            W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ∧
        ((∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
            W_ext α z = η * spinorProdAction ρ (-1, 1) W_ext (fun k => α (Fin.rev k)) (revConfig z)) ↔
          ∀ α (φ : SchwartzMap (Fin m → Momentum) ℂ),
            nPointDistWightman m μ (f α) φ =
              η * ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), ρ.holoRep (-1, 1) (α (Fin.rev k)) (β k)) *
                nPointDistWightman m μ (f β) (revSchwartz m φ))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      freeScalarTwoPointW hm (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
      freeScalarTwoPointW hm (fun _ => ![I, 0, 0, 0]) ≠ freeScalarTwoPointW hm (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
      SatisfiesWLC 1 (bhwExtendScalar (freeScalarTwoPointW hm)) 1 ∧
      (∀ φ : SchwartzMap (Fin 1 → Momentum) ℂ,
        nPointDistWightman 1 (freeScalarSpectralMeasure hm) (fun _ => 1) φ =
          1 * nPointDistWightman 1 (freeScalarSpectralMeasure hm) (fun _ => 1) (revSchwartz 1 φ))) ∧
    (twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
      twoPointConeW (fun _ => ![I, 0, 0, 0]) ≠ twoPointConeW (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
      SatisfiesWLC 2 (bhwExtendScalar twoPointConeW) 1) ∧
    (weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
      weylConeW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ weylConeW ![0, 1] (fun _ => ![(2 : ℂ) * I, 0, 0, 0]) ∧
      SatisfiesSpinorWLC (bhwExtendSpinor weylLeftSpinorRep weylConeW) (-1)) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      (∃ f₀ : TestFn4D, 0 < ‖((freeScalar01Field hm).field 0 f₀ ⟨(freeScalar01Field hm).Ω, trivial⟩ : FreeScalar01Hilbert hm)‖) ∧
      ∃ Θ : FreeScalar01Hilbert hm ≃ₗᵢ⋆[ℂ] FreeScalar01Hilbert hm,
        (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
        Θ (freeScalar01Field hm).Ω = (freeScalar01Field hm).Ω ∧
        (∀ (g : PoincareCover) (ψ : FreeScalar01Hilbert hm),
          Θ ((freeScalar01Field hm).U g ψ) = (freeScalar01Field hm).U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
        (∀ (f : TestFn4D) (w : BorchersWord 1),
          Θ ((freeScalar01Field hm).field 0 f (evalWord (freeScalar01Field hm) w) : FreeScalar01Hilbert hm) =
            ((freeScalar01Field hm).fieldAdj 0 (cptTestFn f)
              ⟨Θ (evalWord (freeScalar01Field hm) w : FreeScalar01Hilbert hm), trivial⟩ : FreeScalar01Hilbert hm))) := by
  have h2 := twoPointConeW_unconditional_cpt_witness
  have h3 := weylConeW_unconditional_cpt_witness
  refine ⟨fun ρ hρ μ f η hμ hf hμi hcov => ?_, fun hm => ?_, ⟨h2.1, h2.2.1, h2.2.2.2.2.1⟩,
    ⟨h3.1, h3.2.1, h3.2.2.2.2.1⟩, fun hm => freeScalar01Field_unconditional_cpt_witness hm⟩
  · obtain ⟨_, hdh, _, _, hpt, _, _, _⟩ := unconditional_spectral_bhw_spinor hρ hμ hf hμi hcov
    obtain ⟨heqv1, heqv2⟩ := unconditional_spectral_dynamical_cpt_spinor hρ (η := η) hμ hf hμi hcov
    exact ⟨hdh, hpt, heqv1, heqv2⟩
  · have h1 := freeScalarTwoPointW_unconditional_cpt_witness hm
    exact ⟨h1.1, h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2⟩

end
end SymmetryPhysics.Spacetime.Wightman
