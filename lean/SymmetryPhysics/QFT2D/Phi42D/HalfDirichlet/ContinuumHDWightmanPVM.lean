/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanPVMBase

/-!
# 2D Joint Energy–Momentum Borel PVM `dirHDJointPVM` on `DirHDOSHilbertC`

Upgrades the polarized self-adjoint contractions `dirHDSnagProj hMB s` (`ContinuumHDWightmanPVMBase`)
to the full 2D joint energy–momentum Borel projection-valued measure `dirHDJointPVM hMB` on `ℂ`
(identifying `z : ℂ` with `(E, p) = (z.re, z.im)`):

1. **Set-Integral Spectral Identity (`inner_spacetimeU_dirHDSnagProj_self`):**
   `⟪u, U(w) (E s u)⟫_ℂ = ∫ z in s, exp(i Re(conj w · z)) ∂μ_u`.
2. **Multiplicativity & Countable Additivity (`dirHDJointPVM`):**
   proves `E (s ∩ t) = E s ∘L E t` and strong countable additivity, constructing
   `dirHDJointPVM hMB : ComplexPVM (DirHDOSHilbertC ...)`.
3. **Spectral Measure & Commutation (`dirHDJointPVM_spectralMeasure_eq`,
   `dirHDJointPVM_comm_spacetime`, `dirHDJointPVM_comm_transfer`):**
   identifies `(dirHDJointPVM hMB).spectralMeasure u = dirHDDiagMeasure hMB u` and proves
   commutation with both `W(t, a)` and `T_σ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open SymmetryPhysics.Spacetime.Wigner
open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section JointPVM

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

private lemma measureReal_sub_eq_four_mul_setIntegral {μ ν₁ ν₂ : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {f : ℂ → ℝ} (hfc : Continuous f) (hfbd : ∀ z, |f z| ≤ 1)
    (hfour : ∀ b : ℂ,
      (∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂ν₁) -
      (∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂ν₂) =
      4 * ∫ z, ((f z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ)
    {s : Set ℂ} (hs : MeasurableSet s) :
    ν₁.real s - ν₂.real s = 4 * ∫ z in s, f z ∂μ := by
  let fp : ℂ → ℝ := fun z => max 0 (f z); let fn : ℂ → ℝ := fun z => max 0 (-f z)
  have hfp_c : Continuous fp := continuous_const.max hfc
  have hfn_c : Continuous fn := continuous_const.max hfc.neg
  have hfp_nn (z : ℂ) : 0 ≤ fp z := le_max_left _ _
  have hfn_nn (z : ℂ) : 0 ≤ fn z := le_max_left _ _
  have hfp_le (z : ℂ) : fp z ≤ 1 := max_le zero_le_one (abs_le.mp (hfbd z)).2
  have hfn_le (z : ℂ) : fn z ≤ 1 := max_le zero_le_one (by linarith [(abs_le.mp (hfbd z)).1])
  have hsplit (z : ℂ) : f z = fp z - fn z := by
    dsimp only [fp, fn]; rcases le_total 0 (f z) with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have hfin_wd {g : ℂ → ℝ} (hgc : Continuous g) (hgbd : ∀ z, g z ≤ 1) :
      IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (g z)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z => ENNReal.ofReal_le_one.mpr (hgbd z)).trans_lt (by simp [measure_lt_top])⟩
  have := hfin_wd hfp_c hfp_le; have := hfin_wd hfn_c hfn_le
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fp z))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fn z))) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hwd_four {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (b : ℂ) :
      ∫ z, Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂(μ.withDensity fun z => ENNReal.ofReal (g z)) =
      ∫ z, ((g z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [ENNReal.toReal_ofReal (hgnn z), Complex.real_smul])
  have hint_g {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hgc.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hgnn z)]; exact hgbd z)
  have hint_mul {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) (b : ℂ) :
      Integrable (fun z : ℂ => ((g z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by have := continuous_cexp_complex b; fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hgnn z)]
    exact hgbd z
  have hmeas_eq : ν₁ + (4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fn z)) =
      ν₂ + (4 : ℝ≥0∞) • (μ.withDensity fun z => ENNReal.ofReal (fp z)) := by
    refine measure_eq_of_complexFourier_eq fun b => ?_
    rw [integral_add_measure (integrable_cexp_complex b _) ((integrable_cexp_complex b _).smul_measure (by simp)),
      integral_add_measure (integrable_cexp_complex b _) ((integrable_cexp_complex b _).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [hwd_four hfn_c hfn_nn b, hwd_four hfp_c hfp_nn b]
    have hsp : ∫ z, ((f z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ =
        (∫ z, ((fp z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ) -
        (∫ z, ((fn z : ℝ) : ℂ) * Complex.exp (I * (((starRingEnd ℂ b * z).re : ℝ) : ℂ)) ∂μ) := by
      rw [← integral_sub (hint_mul hfp_c hfp_nn hfp_le b) (hint_mul hfn_c hfn_nn hfn_le b)]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [hsplit z, Complex.ofReal_sub]; ring)
    have hf' := hfour b; rw [hsp] at hf'; push_cast; linear_combination hf'
  have hwd_eval {g : ℂ → ℝ} (hgc : Continuous g) (hgnn : ∀ z, 0 ≤ g z) (hgbd : ∀ z, g z ≤ 1) :
      (μ.withDensity fun z => ENNReal.ofReal (g z)).real s = ∫ z in s, g z ∂μ := by
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal (hint_g hgc hgnn hgbd).integrableOn (ae_of_all _ fun z => hgnn z),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ => hgnn z)]
  have hm := congr_arg (fun ν : Measure ℂ => ν.real s) hmeas_eq
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
  have h1 := hwd_eval hfp_c hfp_nn hfp_le; have h2 := hwd_eval hfn_c hfn_nn hfn_le
  have hsub : ∫ z in s, f z ∂μ = (∫ z in s, fp z ∂μ) - (∫ z in s, fn z ∂μ) := by
    rw [← integral_sub (hint_g hfp_c hfp_nn hfp_le).integrableOn (hint_g hfn_c hfn_nn hfn_le).integrableOn]
    exact setIntegral_congr_fun hs fun z _ => hsplit z
  simp only [Measure.real] at h1 h2 ⊢; linarith

/-- Spectral set-integral identity for `dirHDSnagProj`. -/
theorem inner_spacetimeU_dirHDSnagProj_self (w : ℂ) {s : Set ℂ} (hs : MeasurableSet s)
    (u : DirHDOSHilbertC m hm lam hlam hMB) :
    ⟪u, dirHDSpacetimeU hMB w (dirHDSnagProj hMB s u)⟫_ℂ =
      ∫ z in s, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(dirHDDiagMeasure hMB u) := by
  let μ := dirHDDiagMeasure hMB u; let uw := dirHDSpacetimeU hMB (-w) u
  have hL : ⟪u, dirHDSpacetimeU hMB w (dirHDSnagProj hMB s u)⟫_ℂ = dirHDPolarForm hMB s uw u := by
    have h := (dirHDSpacetimeU hMB (-w)).inner_map_map u (dirHDSpacetimeU hMB w (dirHDSnagProj hMB s u))
    rw [← dirHDSpacetimeU_add, neg_add_cancel, dirHDSpacetimeU_zero] at h
    rw [← h, inner_dirHDSnagProj]
  rw [hL]
  have hshift (b : ℂ) : ⟪uw, dirHDSpacetimeU hMB b u⟫_ℂ = ⟪u, dirHDSpacetimeU hMB (w + b) u⟫_ℂ ∧
      ⟪u, dirHDSpacetimeU hMB b uw⟫_ℂ = ⟪u, dirHDSpacetimeU hMB (b - w) u⟫_ℂ :=
    ⟨by dsimp [uw]; simpa [sub_neg_eq_add, add_comm] using dirHDSpacetimeU_sub_inner hMB (-w) b u u,
     by dsimp [uw]; rw [← dirHDSpacetimeU_add, ← sub_eq_add_neg]⟩
  have hRe_s : (dirHDDiagMeasure hMB (uw + u)).real s - (dirHDDiagMeasure hMB (uw - u)).real s =
      4 * ∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral (by fun_prop) (fun z => Real.abs_cos_le_one _) (fun b => ?_) hs
    rw [← dirHDDiagMeasure_fourier hMB (uw + u) b, ← dirHDDiagMeasure_fourier hMB (uw - u) b]
    have h1 : ⟪uw + u, dirHDSpacetimeU hMB b (uw + u)⟫_ℂ - ⟪uw - u, dirHDSpacetimeU hMB b (uw - u)⟫_ℂ =
        2 * ⟪u, dirHDSpacetimeU hMB (w + b) u⟫_ℂ + 2 * ⟪u, dirHDSpacetimeU hMB (b - w) u⟫_ℂ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, dirHDDiagMeasure_fourier hMB u (w + b), dirHDDiagMeasure_fourier hMB u (b - w),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_complex (w + b) μ).const_mul 2) ((integrable_cexp_complex (b - w) μ).const_mul 2),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    have hab : (starRingEnd ℂ (w + b) * z).re = (starRingEnd ℂ w * z).re + (starRingEnd ℂ b * z).re := by
      rw [map_add, add_mul, Complex.add_re]
    have hba : (starRingEnd ℂ (b - w) * z).re = (starRingEnd ℂ b * z).re - (starRingEnd ℂ w * z).re := by
      rw [map_sub, sub_mul, Complex.sub_re]
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
      Complex.ofReal_cos, Complex.cos, mul_comm ((starRingEnd ℂ w * z).re : ℂ) I,
      mul_comm (-((starRingEnd ℂ w * z).re : ℂ)) I, mul_neg, Complex.exp_neg]
    have hne := Complex.exp_ne_zero (I * ((starRingEnd ℂ w * z).re : ℂ)); field_simp [hne]; ring
  have hIm_s : (dirHDDiagMeasure hMB (uw - I • u)).real s - (dirHDDiagMeasure hMB (uw + I • u)).real s =
      4 * ∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ := by
    refine measureReal_sub_eq_four_mul_setIntegral (by fun_prop) (fun z => Real.abs_sin_le_one _) (fun b => ?_) hs
    rw [← dirHDDiagMeasure_fourier hMB (uw - I • u) b, ← dirHDDiagMeasure_fourier hMB (uw + I • u) b]
    have h1 : ⟪uw - I • u, dirHDSpacetimeU hMB b (uw - I • u)⟫_ℂ - ⟪uw + I • u, dirHDSpacetimeU hMB b (uw + I • u)⟫_ℂ =
        (-2 * I) * ⟪u, dirHDSpacetimeU hMB (w + b) u⟫_ℂ + (2 * I) * ⟪u, dirHDSpacetimeU hMB (b - w) u⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      rw [(hshift b).1, (hshift b).2]; ring
    rw [h1, dirHDDiagMeasure_fourier hMB u (w + b), dirHDDiagMeasure_fourier hMB u (b - w),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_cexp_complex (w + b) μ).const_mul (-2 * I))
        ((integrable_cexp_complex (b - w) μ).const_mul (2 * I)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    have hab : (starRingEnd ℂ (w + b) * z).re = (starRingEnd ℂ w * z).re + (starRingEnd ℂ b * z).re := by
      rw [map_add, add_mul, Complex.add_re]
    have hba : (starRingEnd ℂ (b - w) * z).re = (starRingEnd ℂ b * z).re - (starRingEnd ℂ w * z).re := by
      rw [map_sub, sub_mul, Complex.sub_re]
    rw [hab, hba, Complex.ofReal_add, Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
      Complex.ofReal_sin, Complex.sin, mul_comm ((starRingEnd ℂ w * z).re : ℂ) I,
      mul_comm (-((starRingEnd ℂ w * z).re : ℂ)) I, mul_neg, Complex.exp_neg]
    have hne := Complex.exp_ne_zero (I * ((starRingEnd ℂ w * z).re : ℂ)); field_simp [hne, Complex.I_ne_zero]; ring
  have hexp_s : ∫ z in s, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ =
      ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) +
        I * ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by
    have hc : IntegrableOn (fun z : ℂ => Real.cos (starRingEnd ℂ w * z).re) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).integrableOn
    have hs' : IntegrableOn (fun z : ℂ => Real.sin (starRingEnd ℂ w * z).re) s μ :=
      ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).integrableOn
    have hc_eq : ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) =
        ∫ z in s, ((Real.cos (starRingEnd ℂ w * z).re : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hc).symm
    have hs_eq : ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) =
        ∫ z in s, ((Real.sin (starRingEnd ℂ w * z).re : ℝ) : ℂ) ∂μ :=
      (Complex.ofRealCLM.integral_comp_comm hs').symm
    have hcC : Integrable (fun z : ℂ => ((Real.cos (starRingEnd ℂ w * z).re : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hc
    have hsC : Integrable (fun z : ℂ => ((Real.sin (starRingEnd ℂ w * z).re : ℝ) : ℂ)) (μ.restrict s) :=
      Complex.ofRealCLM.integrable_comp hs'
    rw [hc_eq, hs_eq, ← integral_const_mul, ← integral_add hcC (hsC.const_mul I)]
    exact setIntegral_congr_fun hs fun z _ => by rw [mul_comm I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [hexp_s]; dsimp only [dirHDPolarForm]
  have hRc : (((dirHDDiagMeasure hMB (uw + u)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (uw - u)).real s : ℝ) : ℂ) =
      4 * ((∫ z in s, Real.cos (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by exact_mod_cast hRe_s
  have hIc : (((dirHDDiagMeasure hMB (uw - I • u)).real s : ℝ) : ℂ) - (((dirHDDiagMeasure hMB (uw + I • u)).real s : ℝ) : ℂ) =
      4 * ((∫ z in s, Real.sin (starRingEnd ℂ w * z).re ∂μ : ℝ) : ℂ) := by exact_mod_cast hIm_s
  linear_combination (1 / 4 : ℂ) * hRc + (I / 4 : ℂ) * hIc

private lemma dirHDSnagProj_inter {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dirHDSnagProj hMB (s ∩ t) = dirHDSnagProj hMB s ∘L dirHDSnagProj hMB t := by
  refine clm_eq_of_inner_self fun u => ?_; let φ := dirHDSnagProj hMB t u
  have hcomm (w : ℂ) : ⟪φ, dirHDSpacetimeU hMB w u⟫_ℂ = ⟪u, dirHDSpacetimeU hMB w φ⟫_ℂ := by
    dsimp only [φ]
    rw [← ContinuousLinearMap.adjoint_inner_right, dirHDSnagProj_selfAdj]
    have hc := congr_arg (fun L : _ →L[ℂ] _ => L u) (dirHDSnagProj_comm_spacetimeU hMB t w)
    exact congr_arg (fun v => ⟪u, v⟫_ℂ) hc
  have hI_eq : dirHDDiagMeasure hMB (u + I • φ) = dirHDDiagMeasure hMB (u - I • φ) :=
    measure_eq_of_complexFourier_eq fun w => by
      rw [← dirHDDiagMeasure_fourier hMB _ w, ← dirHDDiagMeasure_fourier hMB _ w]
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I, hcomm w]; ring
  have hR_eq : dirHDDiagMeasure hMB (u + φ) =
      dirHDDiagMeasure hMB (u - φ) + (4 : ℝ≥0∞) • (dirHDDiagMeasure hMB u).restrict t := by
    have : IsFiniteMeasure ((4 : ℝ≥0∞) • (dirHDDiagMeasure hMB u).restrict t) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    refine measure_eq_of_complexFourier_eq fun w => ?_
    rw [integral_add_measure (integrable_cexp_complex w _) ((integrable_cexp_complex w _).smul_measure (by simp)),
      integral_smul_measure]; simp only [ENNReal.toReal_ofNat, Complex.real_smul]
    rw [← dirHDDiagMeasure_fourier hMB (u + φ) w, ← dirHDDiagMeasure_fourier hMB (u - φ) w,
      ← inner_spacetimeU_dirHDSnagProj_self hMB w ht u]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hcomm w]
    change _ = _ + 4 * ⟪u, dirHDSpacetimeU hMB w φ⟫_ℂ; ring
  change ⟪u, dirHDSnagProj hMB (s ∩ t) u⟫_ℂ = ⟪u, dirHDSnagProj hMB s φ⟫_ℂ
  rw [inner_dirHDSnagProj, dirHDPolarForm_self, inner_dirHDSnagProj]
  dsimp only [dirHDPolarForm]; rw [hI_eq, sub_self, mul_zero, sub_zero, hR_eq]
  have h4ne : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmeas : (dirHDDiagMeasure hMB (u - φ) + (4 : ℝ≥0∞) • (dirHDDiagMeasure hMB u).restrict t).real s =
      (dirHDDiagMeasure hMB (u - φ)).real s + 4 * (dirHDDiagMeasure hMB u).real (s ∩ t) := by
    simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
      Measure.restrict_apply hs, ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top h4ne (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [hmeas]; push_cast; ring

/-- **2D Joint Energy–Momentum Borel PVM on `DirHDOSHilbertC`:**
projection-valued measure on `ℂ` (`z.re = E`, `z.im = p`) whose spectral measure for every `u` is
`dirHDDiagMeasure hMB u`, commuting with all spacetime translations `W(t, a)` and `T_σ`. -/
def dirHDJointPVM : ComplexPVM (DirHDOSHilbertC m hm lam hlam hMB) where
  E := dirHDSnagProj hMB
  idem := fun {s} hs => by rw [← dirHDSnagProj_inter hMB hs hs, Set.inter_self]
  selfAdj := fun {s} _ => dirHDSnagProj_selfAdj hMB s
  univ := clm_eq_of_inner_self fun u => by
    rw [inner_dirHDSnagProj, dirHDPolarForm_self, dirHDDiagMeasure_univ_real]
    change _ = ⟪u, u⟫_ℂ; rw [inner_self_eq_norm_sq_to_K]; norm_cast
  empty := clm_eq_of_inner_self fun u => by rw [inner_dirHDSnagProj, dirHDPolarForm_self]; simp
  inter := fun hs ht => dirHDSnagProj_inter hMB hs ht
  sUnion_hasSum := fun f hm hd u => by
    let μ := dirHDDiagMeasure hMB u
    have hnorm {s : Set ℂ} (hs : MeasurableSet s) : ‖dirHDSnagProj hMB s u‖ ^ 2 = μ.real s := by
      have hid : dirHDSnagProj hMB s u = dirHDSnagProj hMB s (dirHDSnagProj hMB s u) := by
        have h := dirHDSnagProj_inter hMB hs hs; rw [Set.inter_self] at h
        exact congr_arg (fun L : _ →L[ℂ] _ => L u) h
      have h1 : ⟪u, dirHDSnagProj hMB s u⟫_ℂ = ((‖dirHDSnagProj hMB s u‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hid]
        rw [← ContinuousLinearMap.adjoint_inner_left, dirHDSnagProj_selfAdj, inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : ⟪u, dirHDSnagProj hMB s u⟫_ℂ = ((μ.real s : ℝ) : ℂ) := by
        rw [inner_dirHDSnagProj, dirHDPolarForm_self]
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have horth {i j : ℕ} (hij : i ≠ j) : ⟪dirHDSnagProj hMB (f i) u, dirHDSnagProj hMB (f j) u⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, dirHDSnagProj_selfAdj, ← ContinuousLinearMap.comp_apply,
        ← dirHDSnagProj_inter hMB (hm i) (hm j), (hd hij).inter_eq]
      have he : dirHDSnagProj hMB ∅ = 0 := clm_eq_of_inner_self fun x => by
        rw [inner_dirHDSnagProj, dirHDPolarForm_self]; simp
      rw [he]; simp
    have hsub {S : Finset ℕ} :
        ‖dirHDSnagProj hMB (⋃ n, f n) u - ∑ n ∈ S, dirHDSnagProj hMB (f n) u‖ ^ 2 =
          μ.real ((⋃ n, f n) \ ⋃ n ∈ S, f n) := by
      let U := ⋃ n, f n; let A := ⋃ n ∈ S, f n
      have hU : MeasurableSet U := MeasurableSet.iUnion hm
      have hA : MeasurableSet A := Finset.measurableSet_biUnion S fun n _ => hm n
      have hsub_le : A ⊆ U := Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n
      have hS_orth : ∀ n ∈ S, ⟪dirHDSnagProj hMB (f n) u, dirHDSnagProj hMB U u⟫_ℂ =
          ((‖dirHDSnagProj hMB (f n) u‖ ^ 2 : ℝ) : ℂ) := fun n _ => by
        rw [← ContinuousLinearMap.adjoint_inner_right, dirHDSnagProj_selfAdj, ← ContinuousLinearMap.comp_apply,
          ← dirHDSnagProj_inter hMB (hm n) hU, Set.inter_eq_left.mpr (Set.subset_iUnion f n),
          inner_dirHDSnagProj, dirHDPolarForm_self, ← hnorm (hm n)]
      have hsum_norm : ‖∑ n ∈ S, dirHDSnagProj hMB (f n) u‖ ^ 2 = ∑ n ∈ S, μ.real (f n) := by
        have hc : ((‖∑ n ∈ S, dirHDSnagProj hMB (f n) u‖ ^ 2 : ℝ) : ℂ) =
            ∑ n ∈ S, ((μ.real (f n) : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, sum_inner]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [inner_sum, Finset.sum_eq_single n (fun k _ hkn => horth hkn.symm) (fun h => absurd hn h),
            inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hnorm (hm n)]
        have hre := congr_arg Complex.re hc
        simpa [← Complex.ofReal_pow, Complex.re_sum] using hre
      have hcross : ⟪∑ n ∈ S, dirHDSnagProj hMB (f n) u, dirHDSnagProj hMB U u⟫_ℂ =
          ∑ n ∈ S, ((μ.real (f n) : ℝ) : ℂ) := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun n hn => ?_
        rw [hS_orth n hn, hnorm (hm n)]
      have hsq : ‖dirHDSnagProj hMB U u - ∑ n ∈ S, dirHDSnagProj hMB (f n) u‖ ^ 2 =
          μ.real U - ∑ n ∈ S, μ.real (f n) := by
        rw [norm_sub_sq (𝕜 := ℂ), hnorm hU, hsum_norm, ← inner_conj_symm, hcross]
        simp only [map_sum, Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]; ring
      have hμA : μ.real A = ∑ n ∈ S, μ.real (f n) := by
        rw [Measure.real, measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun n _ => hm n),
          ENNReal.toReal_sum fun n _ => measure_ne_top μ (f n)]; rfl
      rw [hsq, ← hμA]; exact (measureReal_sdiff (μ := μ) hsub_le hA).symm
    rw [HasSum, Metric.tendsto_nhds]; intro ε hε
    have htsum : HasSum (fun n => μ.real (f n)) (μ.real (⋃ n, f n)) := by
      have h1 : μ (⋃ n, f n) = ∑' n, μ (f n) := measure_iUnion hd hm
      have hfin : (∑' n, μ (f n)) ≠ ⊤ := h1 ▸ measure_ne_top μ (⋃ n, f n)
      have hsum := ENNReal.hasSum_toReal (f := fun n => μ (f n)) hfin
      rw [← ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ (f n)), ← h1] at hsum
      exact hsum
    obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp htsum.tendsto_sum_nat) (ε ^ 2) (sq_pos_of_pos hε)
    change ∀ᶠ S : Finset ℕ in atTop, _
    rw [Filter.eventually_atTop]
    refine ⟨Finset.range S₀, fun S hS => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hsq_lt : ‖dirHDSnagProj hMB (⋃ n, f n) u - ∑ n ∈ S, dirHDSnagProj hMB (f n) u‖ ^ 2 < ε ^ 2 := by
      rw [hsub]
      have hdiff_le : μ.real ((⋃ n, f n) \ ⋃ n ∈ S, f n) ≤ μ.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range S₀, f n) :=
        measureReal_mono (Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left hS))
      have hR : μ.real ((⋃ n, f n) \ ⋃ n ∈ Finset.range S₀, f n) =
          μ.real (⋃ n, f n) - ∑ n ∈ Finset.range S₀, μ.real (f n) := by
        rw [measureReal_sdiff (μ := μ) (Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n)
          (Finset.measurableSet_biUnion _ fun n _ => hm n)]
        congr 1; rw [Measure.real, measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun n _ => hm n),
          ENNReal.toReal_sum fun n _ => measure_ne_top μ (f n)]; rfl
      have hlt := hS₀ S₀ le_rfl; rw [Real.dist_eq, abs_lt] at hlt; linarith
    nlinarith [norm_nonneg (dirHDSnagProj hMB (⋃ n, f n) u - ∑ n ∈ S, dirHDSnagProj hMB (f n) u)]

theorem dirHDJointPVM_spectralMeasure_eq (u : DirHDOSHilbertC m hm lam hlam hMB) :
    (dirHDJointPVM hMB).spectralMeasure u = dirHDDiagMeasure hMB u := by
  ext s hs
  rw [(dirHDJointPVM hMB).spectralMeasure_apply u hs]
  have h1 := (dirHDJointPVM hMB).inner_apply_self hs u
  have h2 : ⟪u, (dirHDJointPVM hMB).E s u⟫_ℂ = (((dirHDDiagMeasure hMB u).real s : ℝ) : ℂ) := by
    change ⟪u, dirHDSnagProj hMB s u⟫_ℂ = _; rw [inner_dirHDSnagProj, dirHDPolarForm_self]
  have hsq : ‖(dirHDJointPVM hMB).E s u‖ ^ 2 = (dirHDDiagMeasure hMB u).real s :=
    Complex.ofReal_injective (h1.symm.trans h2)
  rw [hsq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem dirHDJointPVM_comm_spacetime (s : Set ℂ) (w : ℂ) :
    (dirHDJointPVM hMB).E s ∘L (dirHDSpacetimeU hMB w).toLinearIsometry.toContinuousLinearMap =
      (dirHDSpacetimeU hMB w).toLinearIsometry.toContinuousLinearMap ∘L (dirHDJointPVM hMB).E s :=
  dirHDSnagProj_comm_spacetimeU hMB s w

theorem dirHDJointPVM_comm_transfer (s : Set ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (dirHDJointPVM hMB).E s ∘L (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht =
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht ∘L (dirHDJointPVM hMB).E s := by
  have hT_comm_U (w : ℂ) (u : DirHDOSHilbertC m hm lam hlam hMB) :
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht (dirHDSpacetimeU hMB w u) =
        dirHDSpacetimeU hMB w ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht u) := by
    simp only [dirHDSpacetimeU, dirHDSpacetimeUnitaryC, LinearIsometryEquiv.trans_apply]
    have hsp : (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht
        (dirHDSpaceUnitaryC m hm lam hlam hMB w.im u) =
        dirHDSpaceUnitaryC m hm lam hlam hMB w.im
          ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht u) := by
      ext <;> exact dirHDTransferCLM_comm_spaceUnitary hMB w.im ht _
    have hti (v : DirHDOSHilbertC m hm lam hlam hMB) :
        (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht
          (dirHDTimeUnitaryC m hm lam hlam hMB (-w.re) v) =
        dirHDTimeUnitaryC m hm lam hlam hMB (-w.re)
          ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht v) := by
      have hcomm := (dirHDTransferSemigroupC m hm lam hlam hMB).unitaryOp_comm
        (B := (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht)
        (fun s' hs' x => by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
            ← (dirHDTransferSemigroupC m hm lam hlam hMB).op_add hs' ht,
            ← (dirHDTransferSemigroupC m hm lam hlam hMB).op_add ht hs']
          exact congr_arg (fun L : _ →L[ℂ] _ => L x)
            ((dirHDTransferSemigroupC m hm lam hlam hMB).op_congr _ _ (add_comm s' t))) (-w.re) v
      exact hcomm.symm
    rw [hti, hsp]
  have hT_sa : ContinuousLinearMap.adjoint ((dirHDTransferSemigroupC m hm lam hlam hMB).op t ht) =
      (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht :=
    ((dirHDTransferSemigroupC m hm lam hlam hMB).op_selfAdjoint ht).adjoint_eq
  set T := (dirHDTransferSemigroupC m hm lam hlam hMB).op t ht
  have hmeas_comm (u v : DirHDOSHilbertC m hm lam hlam hMB) :
      dirHDDiagMeasure hMB (T u + v) + dirHDDiagMeasure hMB (u - T v) =
        dirHDDiagMeasure hMB (T u - v) + dirHDDiagMeasure hMB (u + T v) := by
    refine measure_eq_of_complexFourier_eq fun w => ?_
    have hi (x : DirHDOSHilbertC m hm lam hlam hMB) := integrable_cexp_complex w (dirHDDiagMeasure hMB x)
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    simp_rw [← dirHDDiagMeasure_fourier hMB _ w]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    have h1 : ⟪T u, dirHDSpacetimeU hMB w v⟫_ℂ = ⟪u, dirHDSpacetimeU hMB w (T v)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT_sa, hT_comm_U]
    have h2 : ⟪v, dirHDSpacetimeU hMB w (T u)⟫_ℂ = ⟪T v, dirHDSpacetimeU hMB w u⟫_ℂ := by
      rw [← hT_comm_U, ← ContinuousLinearMap.adjoint_inner_left, hT_sa]
    rw [h1, h2]; ring
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  simp only [ContinuousLinearMap.comp_apply]
  change ⟪u, dirHDSnagProj hMB s (T v)⟫_ℂ = ⟪u, T (dirHDSnagProj hMB s v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left T, hT_sa, inner_dirHDSnagProj, inner_dirHDSnagProj]
  have hre (a b : DirHDOSHilbertC m hm lam hlam hMB) :
      (dirHDDiagMeasure hMB (T a + b)).real s - (dirHDDiagMeasure hMB (T a - b)).real s =
        (dirHDDiagMeasure hMB (a + T b)).real s - (dirHDDiagMeasure hMB (a - T b)).real s := by
    have hm := congr_arg (fun ν : Measure ℂ => ν.real s) (hmeas_comm a b)
    simp only [Measure.real, Measure.coe_add, Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm
    simp only [Measure.real]; linarith
  have hR : (((dirHDDiagMeasure hMB (T u + v)).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (T u - v)).real s : ℝ) : ℂ) =
      (((dirHDDiagMeasure hMB (u + T v)).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (u - T v)).real s : ℝ) : ℂ) := by exact_mod_cast hre u v
  have hI : (((dirHDDiagMeasure hMB (T u + I • v)).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (T u - I • v)).real s : ℝ) : ℂ) =
      (((dirHDDiagMeasure hMB (u + I • T v)).real s : ℝ) : ℂ) -
      (((dirHDDiagMeasure hMB (u - I • T v)).real s : ℝ) : ℂ) := by
    rw [← map_smul T I v]; exact_mod_cast hre u (I • v)
  dsimp only [dirHDPolarForm]; rw [hR, hI]

end JointPVM

end

end SymmetryPhysics.QFT2D.Phi42D
