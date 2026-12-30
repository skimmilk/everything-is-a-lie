/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.WedgeGeometry4D
import Mathlib.Analysis.Fourier.LpSpace

/-!
# General `L²` Fourier Transform Intertwining Rules & Scaled-Measure `L²` Isometry

Provides reusable `L²` Plancherel and measure-scaling lemmas used in both the 1-particle and
`n`-particle rapidity-Fourier spectral diagonalizations:

1. **Scaled-Measure `L²` Unitary Equivalence (`lpSmulMeasureEquiv`):** For any `c > 0`,
   `Lp ℂ 2 (ENNReal.ofReal c • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` via multiplication by `√c`.
2. **Plancherel Integral Agreement (`lp_fourier_coeFn_of_integrable`):** On `L¹(E) ∩ L²(E)`,
   Mathlib's unitary `Lp.fourierTransformₗᵢ E ℂ` agrees almost everywhere with the Bochner Fourier
   integral `𝓕 f`.
3. **Intertwining Rules (`lp_fourier_translate`, `lp_fourier_linearIsometry`,
   `lp_fourier_conj_linearIsometry`):** Exact action of `Lp.fourierTransformₗᵢ` on spatial
   translations, orthogonal equivalences `A : E ≃ₗᵢ[ℝ] E`, and antiunitary conjugations
   `lpConj ∘ comp(A)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology FourierTransform RealInnerProductSpace
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal SchwartzMap

noncomputable section

/-! ### Section 1: Scaled-Measure `L²` Unitary Equivalence -/

lemma ae_of_smul_measure {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    {P : X → Prop} (h : ∀ᵐ x ∂(ENNReal.ofReal c • μ), P x) : ∀ᵐ x ∂μ, P x := by
  have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.mpr (h.resolve_left hne)

lemma ae_smul_measure_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    {P : X → Prop} : (∀ᵐ x ∂(ENNReal.ofReal c • μ), P x) ↔ (∀ᵐ x ∂μ, P x) :=
  ⟨ae_of_smul_measure hc, fun h => by
    rw [ae_iff, Measure.smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]⟩

private lemma eLpNorm_smul_scale {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    (f : X → ℂ) :
    eLpNorm (fun x => (Real.sqrt c : ℂ) * f x) 2 μ = eLpNorm f 2 (ENNReal.ofReal c • μ) := by
  have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hne,
    show (fun x => (Real.sqrt c : ℂ) * f x) = (Real.sqrt c : ℂ) • f from rfl,
    eLpNorm_const_smul, smul_eq_mul]
  congr 1
  rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ENNReal.ofReal_rpow_of_pos hc,
    ← Real.sqrt_eq_rpow, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg c)]

private lemma eLpNorm_inv_smul_scale {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    (g : X → ℂ) :
    eLpNorm (fun x => ((Real.sqrt c : ℂ)⁻¹) * g x) 2 (ENNReal.ofReal c • μ) = eLpNorm g 2 μ := by
  have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hne,
    show (fun x => ((Real.sqrt c : ℂ)⁻¹) * g x) = ((Real.sqrt c : ℂ)⁻¹) • g from rfl,
    eLpNorm_const_smul, smul_eq_mul, ← mul_assoc]
  have hfac : ENNReal.ofReal c ^ (1 / (2 : ℝ≥0∞)).toReal * ‖((Real.sqrt c : ℂ)⁻¹)‖ₑ = 1 := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ENNReal.ofReal_rpow_of_pos hc,
      ← Real.sqrt_eq_rpow, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg c),
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', ENNReal.ofReal_one]
  rw [hfac, one_mul]

private lemma memLp_scale_fwd {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    (f : Lp ℂ 2 (ENNReal.ofReal c • μ)) :
    MemLp (fun x => (Real.sqrt c : ℂ) * f x) 2 μ :=
  ⟨aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable f).mono_ac (Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left hne)),
    by rw [eLpNorm_smul_scale hc]; exact Lp.eLpNorm_lt_top f⟩

private lemma memLp_scale_inv {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 μ) :
    MemLp (fun x => ((Real.sqrt c : ℂ)⁻¹) * g x) 2 (ENNReal.ofReal c • μ) :=
  ⟨aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable g).mono_ac (Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    rw [Measure.smul_apply, smul_eq_mul, h0, mul_zero])),
    by rw [eLpNorm_inv_smul_scale hc]; exact Lp.eLpNorm_lt_top g⟩

/-- Unitary equivalence `Lp ℂ 2 (ENNReal.ofReal c • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` multiplying by `√c`. -/
def lpSmulMeasureEquiv {X : Type*} [MeasurableSpace X] (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Lp ℂ 2 (ENNReal.ofReal c • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_scale_fwd hc f).toLp _
  invFun g := (memLp_scale_inv hc g).toLp _
  map_add' f₁ f₂ := Lp.ext (by
    filter_upwards [(memLp_scale_fwd hc (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_scale_fwd hc f₁).toLp _) ((memLp_scale_fwd hc f₂).toLp _),
      (memLp_scale_fwd hc f₁).coeFn_toLp, (memLp_scale_fwd hc f₂).coeFn_toLp,
      ae_of_smul_measure hc (Lp.coeFn_add f₁ f₂)] with x h1 ha h2 h3 h4
    rw [h1, ha, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add])
  map_smul' a f := Lp.ext (by
    filter_upwards [(memLp_scale_fwd hc (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_scale_fwd hc f).toLp _), (memLp_scale_fwd hc f).coeFn_toLp,
      ae_of_smul_measure hc (Lp.coeFn_smul a f)] with x h1 hs h2 h3
    simp only [RingHom.id_apply]
    rw [h1, hs, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
  left_inv f := Lp.ext (by
    have hsqrt : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
    filter_upwards [(memLp_scale_inv hc ((memLp_scale_fwd hc f).toLp _)).coeFn_toLp,
      (ae_smul_measure_iff hc).mpr (memLp_scale_fwd hc f).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul])
  right_inv g := Lp.ext (by
    have hsqrt : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
    filter_upwards [(memLp_scale_fwd hc ((memLp_scale_inv hc g).toLp _)).coeFn_toLp,
      ae_of_smul_measure hc (memLp_scale_inv hc g).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul])
  norm_map' f := by
    change ‖(memLp_scale_fwd hc f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_smul_scale hc]

lemma lpSmulMeasureEquiv_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) {c : ℝ} (hc : 0 < c)
    (f : Lp ℂ 2 (ENNReal.ofReal c • μ)) :
    (lpSmulMeasureEquiv μ hc f : X → ℂ) =ᵐ[μ] fun x => (Real.sqrt c : ℂ) * f x :=
  (memLp_scale_fwd hc f).coeFn_toLp

lemma lpSmulMeasureEquiv_symm_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) {c : ℝ} (hc : 0 < c)
    (g : Lp ℂ 2 μ) :
    ((lpSmulMeasureEquiv μ hc).symm g : X → ℂ) =ᵐ[ENNReal.ofReal c • μ] fun x => ((Real.sqrt c : ℂ)⁻¹) * g x :=
  (memLp_scale_inv hc g).coeFn_toLp

/-! ### Section 2: General `L²` Fourier Transform Rules -/

section LpFourierRules
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lp_fourier_schwartz_coeFn (g : 𝓢(E, ℂ)) :
    (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume) : E → ℂ) =ᵐ[volume] fun ξ => (𝓕 g) ξ := by
  have h : Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume) = (𝓕 g).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq g
  rw [h]; exact (𝓕 g).coeFn_toLp 2 volume

/-- Agreement of the `L²` Plancherel transform with the pointwise Fourier integral on `L¹ ∩ L²`. -/
theorem lp_fourier_coeFn_of_integrable {f : E → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (Lp.fourierTransformₗᵢ E ℂ (hf2.toLp f) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  set h : Lp ℂ 2 (volume : Measure E) := Lp.fourierTransformₗᵢ E ℂ (hf2.toLp f)
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hpair : ∀ g : 𝓢(E, ℂ), ⟪h, g.toLp 2 volume⟫_ℂ = ∫ w : E, star (𝓕 f w) * g w := fun g => by
    have h1 : ⟪h, g.toLp 2 volume⟫_ℂ = ⟪hf2.toLp f, (Lp.fourierTransformₗᵢ E ℂ).symm (g.toLp 2 volume)⟫_ℂ :=
      ((Lp.fourierTransformₗᵢ E ℂ).symm.inner_map_map h (g.toLp 2 volume)).symm.trans
        (by rw [(Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply])
    have h2 : (Lp.fourierTransformₗᵢ E ℂ).symm (g.toLp 2 volume) = (𝓕⁻ g).toLp 2 volume :=
      SchwartzMap.toLp_fourierInv_eq g
    rw [h1, h2, L2.inner_def]
    have hlhs : ∫ v : E, ⟪hf2.toLp f v, ((𝓕⁻ g).toLp 2 volume) v⟫_ℂ =
        ∫ v : E, star (f v) * (𝓕⁻ (g : E → ℂ) v) := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, (𝓕⁻ g).coeFn_toLp 2 volume] with v hv1 hv2
      rw [hv1, hv2, RCLike.inner_apply, mul_comm, ← Complex.star_def, SchwartzMap.fourierInv_coe]
    rw [hlhs]
    have hprod_int : Integrable (fun p : E × E => star (f p.1) *
        (Complex.exp ((↑(2 * Real.pi * ⟪p.1, p.2⟫_ℝ) * I)) * g p.2)) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E × E => star (f p.1) *
          (Complex.exp ((↑(2 * Real.pi * ⟪p.1, p.2⟫_ℝ) * I)) * g p.2)) (volume.prod volume) :=
        (hf1.aestronglyMeasurable.star.comp_fst).mul
          (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_inner)).mul continuous_const)).aestronglyMeasurable).mul
            (g.continuous.aestronglyMeasurable.comp_snd))
      refine (hf1.norm.mul_prod (g.integrable (μ := volume)).norm).mono' hmeas (ae_of_all _ fun p => ?_)
      simp only [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
    have hlhs' : ∫ v : E, star (f v) * 𝓕⁻ (g : E → ℂ) v =
        ∫ v : E, ∫ w : E, star (f v) * (Complex.exp ((↑(2 * Real.pi * ⟪v, w⟫_ℝ) * I)) * g w) :=
      integral_congr_ae (ae_of_all _ fun v => by
        dsimp only; rw [Real.fourierInv_eq', ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w => by simp [smul_eq_mul, real_inner_comm w v]))
    rw [hlhs', integral_integral_swap hprod_int]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only
    rw [Real.fourier_eq', Complex.star_def, ← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => ?_); dsimp only
    rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.star_def]
    have hexp : (↑(-2 * Real.pi * ⟪v, w⟫_ℝ) : ℂ) * (-I) = ↑(2 * Real.pi * ⟪v, w⟫_ℝ) * I := by
      push_cast; ring
    rw [hexp]; ring
  have hball : ∀ n : ℕ, ∀ᵐ w ∂(volume : Measure E), w ∈ Metric.closedBall (0 : E) (n + 1 : ℝ) → h w = 𝓕 f w := fun n => by
    let b : ContDiffBump (0 : E) := ⟨(n + 1 : ℝ), (n + 2 : ℝ), by positivity, by linarith⟩
    let χ : E → ℂ := fun w => ((b w : ℝ) : ℂ)
    have hχ_comp : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hχ_bd : ∀ w : E, ‖χ w‖ ≤ 1 := fun w => by
      simp [χ, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' w), b.le_one]
    have hχh_mem : MemLp (fun w : E => χ w * h w) 2 volume :=
      ⟨hχ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h),
        (eLpNorm_mono_ae (ae_of_all _ fun w => by
          rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hχ_bd w) (norm_nonneg _)).trans (one_mul _).le)).trans_lt
          (Lp.eLpNorm_lt_top h)⟩
    have hχF_mem : MemLp (fun w : E => χ w * 𝓕 f w) 2 volume :=
      (hχ_cd.continuous.mul hFf_cont).memLp_of_hasCompactSupport (hχ_comp.mul_right)
    set δ : Lp ℂ 2 (volume : Measure E) := hχh_mem.toLp _ - hχF_mem.toLp _
    have hδ_orth : ∀ g : 𝓢(E, ℂ), ⟪δ, g.toLp 2 volume⟫_ℂ = 0 := fun g => by
      let χg : 𝓢(E, ℂ) := (hχ_comp.mul_right (f' := (g : E → ℂ))).toSchwartzMap (hχ_cd.mul (g.smooth ⊤))
      have h1 : ⟪hχh_mem.toLp _, g.toLp 2 volume⟫_ℂ = ⟪h, χg.toLp 2 volume⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hχh_mem.coeFn_toLp, g.coeFn_toLp 2 volume, χg.coeFn_toLp 2 volume] with w hw1 hw2 hw3
        rw [hw1, hw2, hw3, RCLike.inner_apply, RCLike.inner_apply]
        have hχr : (starRingEnd ℂ) (χ w) = χ w := Complex.conj_ofReal _
        change g w * (starRingEnd ℂ) (χ w * h w) = (χ w * g w) * (starRingEnd ℂ) (h w)
        rw [map_mul, hχr]; ring
      have h2 : ⟪hχF_mem.toLp _, g.toLp 2 volume⟫_ℂ = ∫ w : E, star (𝓕 f w) * χg w := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hχF_mem.coeFn_toLp, g.coeFn_toLp 2 volume] with w hw1 hw2
        rw [hw1, hw2, RCLike.inner_apply]
        have hχr : (starRingEnd ℂ) (χ w) = χ w := Complex.conj_ofReal _
        change g w * (starRingEnd ℂ) (χ w * 𝓕 f w) = star (𝓕 f w) * (χ w * g w)
        rw [map_mul, hχr, Complex.star_def]; ring
      change ⟪hχh_mem.toLp _ - hχF_mem.toLp _, g.toLp 2 volume⟫_ℂ = 0
      rw [inner_sub_left, h1, h2, hpair χg, sub_self]
    have hδ_zero : δ = 0 := by
      have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
      exact inner_self_eq_zero.mp (hd.induction_on (p := fun ψ => ⟪δ, ψ⟫_ℂ = 0) δ
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hδ_orth)
    filter_upwards [Lp.ext_iff.mp hδ_zero, Lp.coeFn_zero ℂ 2 (volume : Measure E),
      Lp.coeFn_sub (hχh_mem.toLp _) (hχF_mem.toLp _),
      hχh_mem.coeFn_toLp, hχF_mem.coeFn_toLp] with w hw0 hz0 hsub h1 h2 hmem
    have hbw : b w = 1 := b.one_of_mem_closedBall hmem
    have hsub0 : χ w * h w - χ w * 𝓕 f w = 0 := by
      have : δ w = 0 := hw0.trans hz0; rw [hsub, Pi.sub_apply, h1, h2] at this; exact this
    have hχ1 : χ w = 1 := by simp [χ, hbw]
    rw [hχ1, one_mul, one_mul, sub_eq_zero] at hsub0; exact hsub0
  filter_upwards [ae_all_iff.mpr hball] with w hw
  obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
  exact hw n (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))

/-- `L²` Fourier transform of a spatial translation `v ↦ ψ(v - a)` is multiplication by `e^{-2π i ⟪a, ξ⟫}`. -/
theorem lp_fourier_translate (a : E) (ψ : Lp ℂ 2 (volume : Measure E)) :
    (Lp.fourierTransformₗᵢ E ℂ
      (Lp.compMeasurePreservingₗᵢ ℂ (fun v : E => v - a) (measurePreserving_sub_right volume a) ψ) : E → ℂ)
      =ᵐ[volume]
      fun ξ => Complex.exp (↑(-2 * Real.pi * ⟪a, ξ⟫_ℝ) * I) * (Lp.fourierTransformₗᵢ E ℂ ψ) ξ := by
  let φ : E → ℂ := fun ξ => Complex.exp (↑(-2 * Real.pi * ⟪a, ξ⟫_ℝ) * I)
  have hφm : AEStronglyMeasurable φ volume :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).aestronglyMeasurable
  have hφ1 : ∀ ξ : E, ‖φ ξ‖ = 1 := fun ξ => Complex.norm_exp_ofReal_mul_I _
  let T₁ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun f => Lp.fourierTransformₗᵢ E ℂ
      (Lp.compMeasurePreservingₗᵢ ℂ (fun v : E => v - a) (measurePreserving_sub_right volume a) f)
  let T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun f => phaseMulOp φ hφm hφ1 (Lp.fourierTransformₗᵢ E ℂ f)
  have hT₁_cont : Continuous T₁ :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp
      (Lp.compMeasurePreservingₗᵢ ℂ (fun v : E => v - a) (measurePreserving_sub_right volume a)).continuous
  have hT₂_cont : Continuous T₂ :=
    (phaseMulOp φ hφm hφ1).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous
  have heq : T₁ ψ = T₂ ψ := by
    have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
    refine hd.induction_on ψ (isClosed_eq hT₁_cont hT₂_cont) fun g => ?_
    change T₁ (g.toLp 2 volume) = T₂ (g.toLp 2 volume)
    have hcomp : Lp.compMeasurePreservingₗᵢ ℂ (fun v : E => v - a) (measurePreserving_sub_right volume a)
        (g.toLp 2 volume) = ((g.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume a)).toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2 volume) (measurePreserving_sub_right volume a),
        (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume),
        ((g.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume a)).coeFn_toLp] with v h1 h2 h3
      exact (h1.trans h2).trans h3.symm
    have h1 := lp_fourier_coeFn_of_integrable ((g.integrable (μ := volume)).comp_sub_right a)
      ((g.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume a))
    apply Lp.ext
    filter_upwards [show (T₁ (g.toLp 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 (fun v : E => g (v - a)) by
        dsimp only [T₁]; rw [hcomp]; exact h1,
      (memLp_phase_mul hφm hφ1 (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume))).coeFn_toLp,
      lp_fourier_schwartz_coeFn g] with ξ hξ1 hξ2 hξ3
    rw [hξ1]; change _ = ((memLp_phase_mul hφm hφ1 (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume))).toLp _) ξ
    rw [hξ2, hξ3, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul,
      ← integral_add_left_eq_self _ a]
    refine integral_congr_ae (ae_of_all _ fun v => ?_); dsimp only [φ]
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner_add_left]
    congr 2; push_cast; ring
  filter_upwards [Lp.ext_iff.mp heq,
    (memLp_phase_mul hφm hφ1 (Lp.fourierTransformₗᵢ E ℂ ψ)).coeFn_toLp] with ξ h1 h2
  exact h1.trans h2

/-- `L²` Fourier transform commutes with orthogonal equivalences `A : E ≃ₗᵢ[ℝ] E`. -/
theorem lp_fourier_linearIsometry (A : E ≃ₗᵢ[ℝ] E) (ψ : Lp ℂ 2 (volume : Measure E)) :
    (Lp.fourierTransformₗᵢ E ℂ
      (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving ψ) : E → ℂ)
      =ᵐ[volume]
      fun ξ => (Lp.fourierTransformₗᵢ E ℂ ψ) (A ξ) := by
  let T₁ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun f => Lp.fourierTransformₗᵢ E ℂ (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving f)
  let T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun f => Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving (Lp.fourierTransformₗᵢ E ℂ f)
  have hT₁_cont : Continuous T₁ :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).continuous
  have hT₂_cont : Continuous T₂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous
  have heq : T₁ ψ = T₂ ψ := by
    have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
    refine hd.induction_on ψ (isClosed_eq hT₁_cont hT₂_cont) fun g => ?_
    change T₁ (g.toLp 2 volume) = T₂ (g.toLp 2 volume)
    have hmem : MemLp (fun v : E => g (A v)) 2 volume := (g.memLp 2 volume).comp_measurePreserving A.measurePreserving
    have hcg : Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving (g.toLp 2 volume) = hmem.toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2 volume) A.measurePreserving,
        A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume), hmem.coeFn_toLp] with v h1 h2 h3
      exact (h1.trans h2).trans h3.symm
    apply Lp.ext
    filter_upwards [show (T₁ (g.toLp 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 (fun v : E => g (A v)) by
        dsimp only [T₁]; rw [hcg]
        exact lp_fourier_coeFn_of_integrable
          ((A.measurePreserving.integrable_comp_emb A.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
            (g.integrable (μ := volume))) hmem,
      Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume)) A.measurePreserving,
      A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (lp_fourier_schwartz_coeFn g)] with ξ h1 h2 h3
    change (T₁ (g.toLp 2 volume)) ξ = (Lp.compMeasurePreserving A A.measurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume))) ξ
    rw [h1, h2, h3]; change 𝓕 (fun v : E => g (A v)) ξ = 𝓕 (g : E → ℂ) (A ξ)
    rw [Real.fourier_eq', Real.fourier_eq',
      ← A.measurePreserving.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun v : E => Complex.exp (↑(-2 * Real.pi * ⟪v, A ξ⟫_ℝ) * I) • g v)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_); dsimp only; rw [A.inner_map_map]
  filter_upwards [Lp.ext_iff.mp heq,
    Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E ℂ ψ) A.measurePreserving] with ξ h1 h2
  exact h1.trans h2

/-- `L²` Fourier transform of `lpConj ∘ comp(A)` for any linear isometry equivalence `A : E ≃ₗᵢ[ℝ] E`. -/
theorem lp_fourier_conj_linearIsometry (A : E ≃ₗᵢ[ℝ] E) (ψ : Lp ℂ 2 (volume : Measure E)) :
    (Lp.fourierTransformₗᵢ E ℂ
      (lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving ψ)) : E → ℂ)
      =ᵐ[volume]
      fun ξ => star ((Lp.fourierTransformₗᵢ E ℂ ψ) (-A ξ)) := by
  let B : E ≃ₗᵢ[ℝ] E := A.trans (LinearIsometryEquiv.neg ℝ)
  let T₁ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun φ => Lp.fourierTransformₗᵢ E ℂ (lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving φ))
  let T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) :=
    fun φ => lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ φ))
  have hT₁_cont : Continuous T₁ :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp
      ((lpConj volume).continuous.comp (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving).continuous)
  have hT₂_cont : Continuous T₂ :=
    (lpConj volume).continuous.comp
      ((Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving).continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  have heq : T₁ ψ = T₂ ψ := by
    have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top
    refine hd.induction_on ψ (isClosed_eq hT₁_cont hT₂_cont) fun g => ?_
    change T₁ (g.toLp 2 volume) = T₂ (g.toLp 2 volume)
    have hmem : MemLp (fun v : E => star (g (A v))) 2 volume :=
      ((g.memLp 2 volume).comp_measurePreserving A.measurePreserving).star
    have hint : Integrable (fun v : E => star (g (A v))) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((A.measurePreserving.integrable_comp_emb A.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
          (g.integrable (μ := volume)))
    have hcg : lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving (g.toLp 2 volume)) = hmem.toLp _ := by
      apply Lp.ext
      filter_upwards [lpConj_coeFn volume _,
        Lp.coeFn_compMeasurePreserving (g.toLp 2 volume) A.measurePreserving,
        A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume),
        hmem.coeFn_toLp] with v h1 h2 h3 h4
      simp only [Function.comp_apply] at h3
      have h2' : (Lp.compMeasurePreservingₗᵢ ℂ A A.measurePreserving (g.toLp 2 volume)) v = (g.toLp 2 volume) (A v) := h2
      rw [h1, h2', h3, h4]
    apply Lp.ext
    filter_upwards [show (T₁ (g.toLp 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 (fun v : E => star (g (A v))) by
        dsimp only [T₁]; rw [hcg]; exact lp_fourier_coeFn_of_integrable hint hmem,
      lpConj_coeFn volume (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume))),
      Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume)) B.measurePreserving,
      B.measurePreserving.quasiMeasurePreserving.ae_eq_comp (lp_fourier_schwartz_coeFn g)] with ξ h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    have h3' : (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume))) ξ =
        (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume)) (B ξ) := h3
    change (T₁ (g.toLp 2 volume)) ξ = (lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume)))) ξ
    rw [h1, h2, h3', h4]
    change 𝓕 (fun v : E => star (g (A v))) ξ = star (𝓕 (g : E → ℂ) (-A ξ))
    rw [Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj,
      ← A.measurePreserving.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun v : E => (starRingEnd ℂ) (Complex.exp (↑(-2 * Real.pi * ⟪v, -A ξ⟫_ℝ) * I) • g v))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_); dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.star_def, inner_neg_right, A.inner_map_map]
    congr 2; push_cast; ring
  filter_upwards [Lp.ext_iff.mp heq,
    lpConj_coeFn volume (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ ψ)),
    Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E ℂ ψ) B.measurePreserving] with ξ h1 h2 h3
  have h3' : (Lp.compMeasurePreservingₗᵢ ℂ B B.measurePreserving (Lp.fourierTransformₗᵢ E ℂ ψ)) ξ =
      (Lp.fourierTransformₗᵢ E ℂ ψ) (B ξ) := h3
  exact h1.trans (h2.trans (congr_arg star h3'))

end LpFourierRules

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
