/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CRieszKernel
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CIrreducibility
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Complementary-Series Hilbert Space `ℋ_σ` & Riesz-Kernel Embedding for `SL(2, ℂ)`

Constructs the Fourier-weighted Hilbert space `SL2CComplementaryHilb σ = L²(ℂ, c_σ |ξ|^{-2σ} dξ)`
for `0 < σ < 1`, proves its exact Riesz-kernel inner product via `rieszEmbed : 𝓢(ℂ, ℂ) →ₗ[ℂ] ℋ_σ`,
establishes the master `L¹ + L²` norm bound `rieszEmbed_norm_sq_le`, and proves density of smooth
compactly supported functions vanishing near any finite set of poles.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform
noncomputable section

/-- Fourier weight `c_σ |ξ|^{-2σ}` for the `SL(2, ℂ)` complementary series (`0 < σ < 1`). -/
def rieszFourierWeight (σ : ℝ) (ξ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (rieszConst σ * ‖ξ‖ ^ (-2 * σ))

/-- Weighted Fourier measure `c_σ |ξ|^{-2σ} dξ` on `ℂ`. -/
def rieszFourierMeasure (σ : ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (rieszFourierWeight σ)

/-- Hilbert space `ℋ_σ` carrying the `SL(2, ℂ)` complementary series (`0 < σ < 1`). -/
abbrev SL2CComplementaryHilb (σ : ℝ) := Lp ℂ 2 (rieszFourierMeasure σ)

lemma measurable_rieszFourierWeight (σ : ℝ) : Measurable (rieszFourierWeight σ) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_norm.measurable.pow_const (-2 * σ)))

lemma rieszFourierMeasure_ac_volume (σ : ℝ) : rieszFourierMeasure σ ≪ volume :=
  withDensity_absolutelyContinuous volume (rieszFourierWeight σ)

lemma volume_ac_rieszFourierMeasure {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (volume : Measure ℂ) ≪ rieszFourierMeasure σ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [rieszFourierMeasure, withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_rieszFourierWeight σ)] at h0
  have hae : ∀ᵐ ξ ∂(volume.restrict s), ξ = 0 := by
    filter_upwards [h0] with ξ hξ
    by_contra hne
    have hpos : 0 < rieszConst σ * ‖ξ‖ ^ (-2 * σ) :=
      mul_pos (rieszConst_pos hσ0 hσ1) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hξ
  have hsub : (volume : Measure ℂ) (s \ {0}) = 0 := by
    have h1 : (volume.restrict s) ({0}ᶜ : Set ℂ) = 0 := by
      rw [ae_iff] at hae; exact hae
    rwa [Measure.restrict_apply (measurableSet_singleton (0 : ℂ)).compl, Set.inter_comm, ← Set.sdiff_eq] at h1
  have hle : volume s ≤ 0 :=
    (measure_mono (show s ⊆ s \ {0} ∪ {0} from fun x hx => by by_cases h : x = 0 <;> simp [hx, h])).trans
      ((measure_union_le _ _).trans (by rw [hsub, measure_singleton, add_zero]))
  exact nonpos_iff_eq_zero.mp hle

lemma integrableOn_rpow_closedBall_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (fun ξ : ℂ => ‖ξ‖ ^ (-2 * σ)) (Metric.closedBall (0 : ℂ) 1) volume := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let hS : 𝓢(ℂ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hg := riesz_fourier_integrable hσ0 hσ1 (𝓕⁻ hS)
  refine hg.integrableOn.mono' (continuous_norm.measurable.pow_const (-2 * σ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hval : ((𝓕 (𝓕⁻ hS) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = 1 := by
    have hinv : 𝓕 (𝓕⁻ hS) = hS := by simp
    rw [hinv]; change ((b ξ : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall hξ, Complex.ofReal_one]
  rw [hval, norm_one, one_pow, mul_one]

lemma rieszFourierMeasure_closedBall_lt_top {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    rieszFourierMeasure σ (Metric.closedBall (0 : ℂ) R) < ∞ := by
  by_cases hR : R ≤ 0
  · refine lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_closedBall (hR.trans zero_le_one))) ?_
    rw [rieszFourierMeasure, withDensity_apply _ measurableSet_closedBall]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ =>
      mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _))).mp
      ((integrableOn_rpow_closedBall_one hσ0 hσ1).const_mul (rieszConst σ)).hasFiniteIntegral
  · push Not at hR
    have hRne : ((R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [rieszFourierMeasure, withDensity_apply _ measurableSet_closedBall]
    have hscale : ∫⁻ ξ in Metric.closedBall (0 : ℂ) R, rieszFourierWeight σ ξ ∂volume =
        ENNReal.ofReal (R ^ (2 - 2 * σ)) * ∫⁻ ξ in Metric.closedBall (0 : ℂ) 1, rieszFourierWeight σ ξ ∂volume := by
      have h1 := lintegral_complex_mul_left hRne
        ((Metric.closedBall (0 : ℂ) R).indicator (rieszFourierWeight σ))
      rw [lintegral_indicator measurableSet_closedBall] at h1
      have hind : (fun z : ℂ => (Metric.closedBall (0 : ℂ) R).indicator (rieszFourierWeight σ) (((R : ℝ) : ℂ) * z)) =
          fun z => ENNReal.ofReal (R ^ (-2 * σ)) * (Metric.closedBall (0 : ℂ) 1).indicator (rieszFourierWeight σ) z := by
        funext z
        have hmem : ((R : ℝ) : ℂ) * z ∈ Metric.closedBall (0 : ℂ) R ↔ z ∈ Metric.closedBall (0 : ℂ) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
        · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, rieszFourierWeight, rieszFourierWeight,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
          congr 1; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
            Real.mul_rpow hR.le (norm_nonneg z)]; ring
        · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz, mul_zero]
      rw [hind, lintegral_const_mul _ ((measurable_rieszFourierWeight σ).indicator measurableSet_closedBall),
        lintegral_indicator measurableSet_closedBall] at h1
      have hR2 : ENNReal.ofReal ((‖((R : ℝ) : ℂ)‖ ^ 2)⁻¹) = ENNReal.ofReal ((R ^ 2)⁻¹) := by
        simp [Real.norm_of_nonneg hR.le]
      rw [hR2] at h1
      calc ∫⁻ w in Metric.closedBall (0 : ℂ) R, rieszFourierWeight σ w ∂volume
          = ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal ((R ^ 2)⁻¹) *
              ∫⁻ w in Metric.closedBall (0 : ℂ) R, rieszFourierWeight σ w ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R), mul_inv_cancel₀ (sq_pos_of_pos hR).ne',
              ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal (R ^ (-2 * σ)) *
              ∫⁻ z in Metric.closedBall (0 : ℂ) 1, rieszFourierWeight σ z ∂volume) := by rw [← h1]
        _ = ENNReal.ofReal (R ^ (2 - 2 * σ)) *
              ∫⁻ z in Metric.closedBall (0 : ℂ) 1, rieszFourierWeight σ z ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R)]; congr 2
            rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; push_cast; ring_nf
    rw [hscale]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ =>
      mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _))).mp
      ((integrableOn_rpow_closedBall_one hσ0 hσ1).const_mul (rieszConst σ)).hasFiniteIntegral

lemma rieszFourierMeasure_isFiniteMeasureOnCompacts {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsFiniteMeasureOnCompacts (rieszFourierMeasure σ) := ⟨fun K hK => by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact lt_of_le_of_lt (measure_mono hR) (rieszFourierMeasure_closedBall_lt_top hσ0 hσ1 R)⟩

lemma rieszFourierMeasure_regular {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (rieszFourierMeasure σ).Regular := by
  have : IsFiniteMeasureOnCompacts (rieszFourierMeasure σ) :=
    rieszFourierMeasure_isFiniteMeasureOnCompacts hσ0 hσ1
  exact { lt_top_of_isCompact := fun _ hK => hK.measure_lt_top
          outerRegular := Measure.OuterRegular.outerRegular
          innerRegular := fun _ hU _ hr => Measure.InnerRegular.innerRegular hU.measurableSet _ hr }

lemma rieszEmbed_memLp {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : 𝓢(ℂ, ℂ)) :
    MemLp (fun ξ : ℂ => ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) 2 (rieszFourierMeasure σ) := by
  refine ⟨(𝓕 f).continuous.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  rw [rieszFourierMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_rieszFourierWeight σ)
    (((𝓕 f).continuous.enorm.measurable).pow_const (2 : ℝ))]
  change ∫⁻ ξ : ℂ, rieszFourierWeight σ ξ * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂volume < ∞
  have hcongr : (fun ξ : ℂ => rieszFourierWeight σ ξ * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ₑ ^ (2 : ℝ)) =
      fun ξ => ENNReal.ofReal (rieszConst σ * (‖ξ‖ ^ (-2 * σ) * ‖((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2)) := by
    funext ξ; rw [rieszFourierWeight, ← ofReal_norm, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul
        (mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _))]
    congr 1; ring
  rw [hcongr]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ =>
    mul_nonneg (rieszConst_pos hσ0 hσ1).le (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))).mp
    ((riesz_fourier_integrable hσ0 hσ1 f).const_mul (rieszConst σ)).hasFiniteIntegral

/-- Canonical `ℂ`-linear embedding `𝓢(ℂ, ℂ) →ₗ[ℂ] ℋ_σ` sending `f` to `𝓕 f ∈ L²(ℂ, c_σ |ξ|^{-2σ} dξ)`. -/
def rieszEmbed (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) : 𝓢(ℂ, ℂ) →ₗ[ℂ] SL2CComplementaryHilb σ where
  toFun f := (rieszEmbed_memLp hσ0 hσ1 f).toLp (fun ξ : ℂ => ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)
  map_add' f g := Lp.ext <| by
    filter_upwards [(rieszEmbed_memLp hσ0 hσ1 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((rieszEmbed_memLp hσ0 hσ1 f).toLp (fun ξ : ℂ => ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ))
        ((rieszEmbed_memLp hσ0 hσ1 g).toLp (fun ξ : ℂ => ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)),
      (rieszEmbed_memLp hσ0 hσ1 f).coeFn_toLp, (rieszEmbed_memLp hσ0 hσ1 g).coeFn_toLp] with ξ hfg ha hf hg
    rw [hfg, ha, Pi.add_apply, hf, hg]; simp
  map_smul' c f := Lp.ext <| by
    filter_upwards [(rieszEmbed_memLp hσ0 hσ1 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((rieszEmbed_memLp hσ0 hσ1 f).toLp (fun ξ : ℂ => ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)),
      (rieszEmbed_memLp hσ0 hσ1 f).coeFn_toLp] with ξ hcf hs hf
    simp only [RingHom.id_apply]; rw [hcf, hs, Pi.smul_apply, hf]; simp

lemma rieszEmbed_coeFn {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : 𝓢(ℂ, ℂ)) :
    (rieszEmbed σ hσ0 hσ1 f : ℂ → ℂ) =ᵐ[rieszFourierMeasure σ] (fun ξ : ℂ => ((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) :=
  (rieszEmbed_memLp hσ0 hσ1 f).coeFn_toLp

/-- **Exact Riesz-Kernel Inner Product on `ℋ_σ`:**
`⟪rieszEmbed f, rieszEmbed g⟫_{ℋ_σ} = ∬ |z - w|^{-2(1-σ)} f̄(z) g(w) dz dw`. -/
theorem rieszEmbed_inner {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (f g : 𝓢(ℂ, ℂ)) :
    ⟪rieszEmbed σ hσ0 hσ1 f, rieszEmbed σ hσ0 hσ1 g⟫_ℂ =
      ∫ z : ℂ, ∫ w : ℂ, ((‖z - w‖ ^ (-2 * (1 - σ)) : ℝ) : ℂ) * star (f z) * g w ∂volume ∂volume := by
  rw [riesz_kernel_fourier_identity hσ0 hσ1 f g, L2.inner_def]
  have hae : (fun ξ => ⟪(rieszEmbed σ hσ0 hσ1 f : ℂ → ℂ) ξ, (rieszEmbed σ hσ0 hσ1 g : ℂ → ℂ) ξ⟫_ℂ) =ᵐ[rieszFourierMeasure σ]
      fun ξ => star (((𝓕 f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
    filter_upwards [rieszEmbed_coeFn hσ0 hσ1 f, rieszEmbed_coeFn hσ0 hσ1 g] with ξ hf hg
    rw [hf, hg, RCLike.inner_apply, mul_comm]; rfl
  rw [integral_congr_ae hae, rieszFourierMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_rieszFourierWeight σ)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [rieszFourierWeight]
  rw [ENNReal.toReal_ofReal (mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _)),
    Complex.real_smul]
  push_cast; ring

lemma rieszEmbed_injective {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Function.Injective (rieszEmbed σ hσ0 hσ1) := by
  intro f g hfg
  have h0 : rieszEmbed σ hσ0 hσ1 (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  by_contra hne
  have hpos := (riesz_kernel_pos_def hσ0 hσ1 (f - g)).2 (sub_ne_zero.mpr hne)
  rw [← rieszEmbed_inner hσ0 hσ1 (f - g) (f - g), h0, inner_zero_left, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Master `L¹ + L²` norm estimate for `rieszEmbed`: controls `‖rieszEmbed h‖²` purely by `‖h‖_{L¹}²` and `‖h‖_{L²}²`. -/
theorem rieszEmbed_norm_sq_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (h : 𝓢(ℂ, ℂ)) :
    ‖rieszEmbed σ hσ0 hσ1 h‖ ^ 2 ≤
      rieszConst σ * ((∫ ξ in Metric.closedBall (0 : ℂ) 1, ‖ξ‖ ^ (-2 * σ) ∂volume) * (∫ z : ℂ, ‖h z‖ ∂volume) ^ 2 +
        ∫ z : ℂ, ‖h z‖ ^ 2 ∂volume) := by
  have hnorm_eq : ‖rieszEmbed σ hσ0 hσ1 h‖ ^ 2 =
      rieszConst σ * ∫ ξ : ℂ, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (rieszEmbed_inner hσ0 hσ1 h h)
    rw [inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
      riesz_kernel_fourier_identity hσ0 hσ1 h h] at hi
    rw [hi]
    have hrew (ξ : ℂ) : ((‖ξ‖ ^ (-2 * σ) : ℝ) : ℂ) * star (((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
        ((‖ξ‖ ^ (-2 * σ) * ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp_rw [hrew]
    have hof : ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * σ) * ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) ∂volume =
        ((∫ ξ : ℂ, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume : ℝ) : ℂ) := integral_ofReal
    rw [hof, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hnorm_eq]; refine mul_le_mul_of_nonneg_left ?_ (rieszConst_pos hσ0 hσ1).le
  have hint := riesz_fourier_integrable hσ0 hσ1 h
  rw [← integral_add_compl measurableSet_closedBall hint]
  refine add_le_add ?_ ?_
  · rw [← integral_mul_const]
    refine setIntegral_mono_on hint.integrableOn ((integrableOn_rpow_closedBall_one hσ0 hσ1).mul_const _)
      measurableSet_closedBall fun ξ _ => ?_
    gcongr
    have hft : ((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • h z ∂volume := rfl
    rw [hft]
    exact (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => by
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])))
  · have hplanch : ∫ ξ : ℂ, ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume = ∫ z : ℂ, ‖h z‖ ^ 2 ∂volume := by
      have h1 : ‖sl2cFourier (h.toLp 2 volume)‖ ^ 2 = ‖h.toLp 2 volume‖ ^ 2 := by rw [sl2cFourier.norm_map]
      have h2 (u : 𝓢(ℂ, ℂ)) : ‖u.toLp 2 volume‖ ^ 2 = ∫ z : ℂ, ‖u z‖ ^ 2 ∂volume := by
        have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (u.toLp 2 volume) (u.toLp 2 volume))
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
        rw [show ‖u.toLp 2 volume‖ ^ 2 = ∫ z, ‖(u.toLp 2 volume : ℂ → ℂ) z‖ ^ 2 ∂volume by
          simpa only [inner_self_eq_norm_sq] using hi]
        exact integral_congr_ae (by filter_upwards [u.coeFn_toLp 2 volume] with z hz; rw [hz])
      rw [← h2 h, ← h1, ← h2 (𝓕 h)]; congr 2
      exact (SchwartzMap.toLp_fourier_eq h).symm
    rw [← hplanch]
    have hf2_int : Integrable (fun ξ : ℂ => ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2) volume := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) ((𝓕 h).toLp 2 volume) ((𝓕 h).toLp 2 volume)).re.congr
          (by filter_upwards [(𝓕 h).coeFn_toLp 2 volume] with ξ hξ; simp [hξ, ← Complex.ofReal_pow])
    calc ∫ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ, ‖ξ‖ ^ (-2 * σ) * ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume
        ≤ ∫ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ, ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume :=
          setIntegral_mono_on hint.integrableOn hf2_int.integrableOn measurableSet_closedBall.compl fun ξ hξ => by
            have hgt : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
            exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith))
      _ ≤ ∫ ξ : ℂ, ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume :=
          setIntegral_le_integral hf2_int (ae_of_all _ fun _ => sq_nonneg _)

/-- Predicate: `f` vanishes on some open neighborhood of every point in `S`. -/
def VanishesNear (S : Set ℂ) (f : 𝓢(ℂ, ℂ)) : Prop :=
  ∀ p ∈ S, ∃ U ∈ 𝓝 p, Set.EqOn f 0 U

/-- Density of `rieszEmbed '' 𝓢(ℂ, ℂ)` in `SL2CComplementaryHilb σ`. -/
theorem rieszEmbed_dense_schwartz {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ψ : SL2CComplementaryHilb σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(ℂ, ℂ), ‖ψ - rieszEmbed σ hσ0 hσ1 f‖ < ε := by
  have : (rieszFourierMeasure σ).Regular := rieszFourierMeasure_regular hσ0 hσ1
  have : IsFiniteMeasureOnCompacts (rieszFourierMeasure σ) :=
    rieszFourierMeasure_isFiniteMeasureOnCompacts hσ0 hσ1
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  obtain ⟨g, hg_supp, hg_eLp, hg_cont, hg_memLp⟩ := (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε2).ne'
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R_pad : ℝ := max R 0 + 2
  have hK_fin : rieszFourierMeasure σ (Metric.closedBall (0 : ℂ) R_pad) < ∞ :=
    rieszFourierMeasure_closedBall_lt_top hσ0 hσ1 R_pad
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact inv_strictAnti₀ hn (by linarith)⟩
  let conv (n : ℕ) : ℂ → ℂ :=
    MeasureTheory.convolution ((φ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hconv_supp (n : ℕ) : HasCompactSupport (conv n) :=
    (φ n).hasCompactSupport_normed.convolution _ hg_supp
  have hconv_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (conv n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hg_cont.locallyIntegrable
  have hconv_ball (n : ℕ) : ∀ z ∉ Metric.closedBall (0 : ℂ) R_pad, conv n z = 0 ∧ g z = 0 := fun z hz => by
    have hz_gt : R_pad < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hgz : g z = 0 := by
      by_contra hne
      have : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport g hne)
      linarith [le_max_left R 0]
    refine ⟨?_, hgz⟩
    dsimp only [conv, MeasureTheory.convolution]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    dsimp only
    by_cases ht : t ∈ Metric.closedBall (0 : ℂ) 1
    · have hgt : z - t ∉ tsupport g := fun hmem => by
        have h1 : ‖z - t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have h2 : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        linarith [norm_sub_norm_le z t, le_max_left R 0]
      rw [image_eq_zero_of_notMem_tsupport hgt]; simp
    · have hφ0 : (φ n).normed volume t = 0 := by
        rw [ContDiffBump.normed_def]
        have hgt1 : 1 < dist t (0 : ℂ) := by simpa [Metric.mem_closedBall] using ht
        have hrout : (φ n).rOut ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [(φ n).zero_of_le_dist (hrout.trans hgt1.le), zero_div]
      rw [hφ0]; simp
  obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hconv_bd (n : ℕ) (z : ℂ) : ‖conv n z‖ ≤ M := by
    dsimp only [conv, MeasureTheory.convolution]
    calc ‖∫ t, (φ n).normed volume t • g (z - t) ∂volume‖
        ≤ ∫ t, ‖(φ n).normed volume t • g (z - t)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (φ n).normed volume t * M ∂volume := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((φ n).integrable_normed.mul_const M) (ae_of_all _ fun t => ?_)
          dsimp only; rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hM (z - t)) ((φ n).nonneg_normed t)
      _ = M := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
  have hconv_tend (z : ℂ) : Filter.Tendsto (fun n => conv n z) Filter.atTop (nhds (g z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (φ := φ)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) hg_cont z
  have hdiff_tend : Filter.Tendsto (fun n => ∫ z, ‖conv n z - g z‖ ^ 2 ∂(rieszFourierMeasure σ)) Filter.atTop (nhds 0) := by
    have hdom : Integrable ((Metric.closedBall (0 : ℂ) R_pad).indicator (fun _ => (2 * M) ^ 2)) (rieszFourierMeasure σ) :=
      (integrableOn_const (hs := hK_fin.ne)).integrable_indicator measurableSet_closedBall
    have hlim := tendsto_integral_of_dominated_convergence (μ := rieszFourierMeasure σ)
      (F := fun n z => ‖conv n z - g z‖ ^ 2) (f := fun _ => (0 : ℝ))
      ((Metric.closedBall (0 : ℂ) R_pad).indicator (fun _ => (2 * M) ^ 2))
      (fun n => (((hconv_smooth n).continuous.sub hg_cont).norm.pow 2).aestronglyMeasurable) hdom
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R_pad
        · rw [Set.indicator_of_mem hz]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hconv_bd n z, hM z])) 2
        · rcases hconv_ball n z hz with ⟨h1, h2⟩; rw [Set.indicator_of_notMem hz, h1, h2]; simp)
      (ae_of_all _ fun z => by
        have ht := (((hconv_tend z).sub (tendsto_const_nhds (x := g z))).norm).pow 2
        simpa using ht)
    simpa only [integral_zero] using hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff_tend ((ε / 2) ^ 2) (sq_pos_of_pos hε2))
  let hS : 𝓢(ℂ, ℂ) := (hconv_supp N).toSchwartzMap (hconv_smooth N)
  refine ⟨𝓕⁻ hS, ?_⟩
  have h1 : ‖ψ - hg_memLp.toLp g‖ ≤ ε / 2 := by
    have heq : eLpNorm (⇑ψ - g) 2 (rieszFourierMeasure σ) = eLpNorm (⇑(ψ - hg_memLp.toLp g)) 2 (rieszFourierMeasure σ) :=
      eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub ψ (hg_memLp.toLp g), hg_memLp.coeFn_toLp] with ξ hs hg'
        change ψ ξ - g ξ = ((ψ - hg_memLp.toLp g : SL2CComplementaryHilb σ) : ℂ → ℂ) ξ
        rw [hs, Pi.sub_apply, hg'])
    have hnorm : ‖ψ - hg_memLp.toLp g‖ = (eLpNorm (⇑(ψ - hg_memLp.toLp g)) 2 (rieszFourierMeasure σ)).toReal :=
      Lp.norm_def _
    rw [hnorm, ← heq]; exact ENNReal.toReal_le_of_le_ofReal hε2.le hg_eLp
  have h2 : ‖hg_memLp.toLp g - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)‖ < ε / 2 := by
    have hinv : 𝓕 (𝓕⁻ hS) = hS := by simp
    have hsq : ‖hg_memLp.toLp g - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)‖ ^ 2 < (ε / 2) ^ 2 := by
      let δ := hg_memLp.toLp g - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      have hsq_eq : ‖δ‖ ^ 2 = ∫ z, ‖conv N z - g z‖ ^ 2 ∂(rieszFourierMeasure σ) := by
        rw [show ‖δ‖ ^ 2 = ∫ z, ‖δ z‖ ^ 2 ∂(rieszFourierMeasure σ) by simpa only [inner_self_eq_norm_sq] using hi]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_sub (hg_memLp.toLp g) (rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)),
            hg_memLp.coeFn_toLp, rieszEmbed_coeFn hσ0 hσ1 (𝓕⁻ hS)] with z hs hg' hr'
          dsimp only [δ]; rw [hs, Pi.sub_apply, hg', hr', hinv]
          change ‖g z - conv N z‖ ^ 2 = ‖conv N z - g z‖ ^ 2; rw [norm_sub_rev])
      rw [hsq_eq]
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hN'
      exact hN'
    exact lt_of_pow_lt_pow_left₀ 2 hε2.le hsq
  calc ‖ψ - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)‖
      = ‖(ψ - hg_memLp.toLp g) + (hg_memLp.toLp g - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS))‖ := by abel_nf
    _ ≤ ‖ψ - hg_memLp.toLp g‖ + ‖hg_memLp.toLp g - rieszEmbed σ hσ0 hσ1 (𝓕⁻ hS)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := add_halves ε

/-- Density of smooth compactly supported functions vanishing near any finite set `S : Finset ℂ`. -/
theorem rieszEmbed_dense_compact_vanishing {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (S : Finset ℂ) (ψ : SL2CComplementaryHilb σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(ℂ, ℂ), HasCompactSupport f ∧ VanishesNear (S : Set ℂ) f ∧
      ‖ψ - rieszEmbed σ hσ0 hσ1 f‖ < ε := by
  obtain ⟨f₀, hf₀⟩ := rieszEmbed_dense_schwartz hσ0 hσ1 ψ (half_pos hε)
  let B (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let η (n : ℕ) (p : ℂ) : ContDiffBump p := ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity, by
    exact inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith)⟩
  let cut (n : ℕ) (z : ℂ) : ℝ := (B n z) * ∏ p ∈ S, (1 - (η n p z))
  have hcut_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cut n) := by
    refine (B n).contDiff.mul ?_
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℂ => (1 : ℝ))
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (contDiff_const.sub (η n a).contDiff).mul ih
  have hcut_supp (n : ℕ) : HasCompactSupport (cut n) :=
    (B n).hasCompactSupport.mul_right
  have hcut_bd (n : ℕ) (z : ℂ) : 0 ≤ cut n z ∧ cut n z ≤ 1 := by
    have hprod : 0 ≤ ∏ p ∈ S, (1 - η n p z) ∧ ∏ p ∈ S, (1 - η n p z) ≤ 1 :=
      ⟨Finset.prod_nonneg fun p _ => sub_nonneg.mpr (η n p).le_one,
       Finset.prod_le_one (fun p _ => sub_nonneg.mpr (η n p).le_one)
         (fun p _ => sub_le_self 1 (η n p).nonneg)⟩
    exact ⟨mul_nonneg (B n).nonneg hprod.1, mul_le_one₀ (B n).le_one hprod.1 hprod.2⟩
  let fn (n : ℕ) : 𝓢(ℂ, ℂ) :=
    (((hcut_supp n).comp_left Complex.ofReal_zero).mul_right (f' := (f₀ : ℂ → ℂ))).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp (hcut_smooth n)).mul f₀.smooth')
  have hfn_apply (n : ℕ) (z : ℂ) : fn n z = ((cut n z : ℝ) : ℂ) * f₀ z := rfl
  have hfn_supp (n : ℕ) : HasCompactSupport (fn n) := ((hcut_supp n).comp_left Complex.ofReal_zero).mul_right
  have hfn_van (n : ℕ) : VanishesNear (S : Set ℂ) (fn n) := fun p hp => by
    refine ⟨Metric.ball p (η n p).rIn, Metric.ball_mem_nhds p (η n p).rIn_pos, fun z hz => ?_⟩
    rw [hfn_apply]; dsimp only [cut]
    have h0 : ∏ q ∈ S, (1 - η n q z) = 0 := Finset.prod_eq_zero hp (by
      rw [(η n p).one_of_mem_closedBall (Metric.ball_subset_closedBall hz), sub_self])
    simp [h0]
  have hcut_tend (z : ℂ) (hz : z ∉ (S : Set ℂ)) : Filter.Tendsto (fun n => cut n z) Filter.atTop (nhds 1) := by
    have hB : Filter.Tendsto (fun n => B n z) Filter.atTop (nhds 1) := by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Nat.ceil ‖z‖, fun n hn => ?_⟩)
      symm; exact (B n).one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, B]
        linarith [Nat.le_ceil ‖z‖, show (Nat.ceil ‖z‖ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    have hP : Filter.Tendsto (fun n => ∏ p ∈ S, (1 - η n p z)) Filter.atTop (nhds 1) := by
      have hprod := tendsto_finsetProd S fun p hp => (show Filter.Tendsto (fun n => 1 - η n p z) Filter.atTop (nhds 1) by
        have hdist : 0 < dist z p := dist_pos.mpr fun h => hz (h ▸ hp)
        obtain ⟨N, hN⟩ := exists_nat_gt (dist z p)⁻¹
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hlt : ((n : ℝ) + 1)⁻¹ < dist z p := by
          rw [inv_lt_comm₀ (by positivity) hdist]
          linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        have h0 : η n p z = 0 := (η n p).zero_of_le_dist hlt.le
        dsimp only; rw [h0, sub_zero])
      simpa only [Finset.prod_const_one] using hprod
    simpa using hB.mul hP
  have hS_ae : ∀ᵐ z : ℂ ∂volume, z ∉ (S : Set ℂ) := by
    rw [ae_iff]; simp only [not_not]; exact S.finite_toSet.measure_zero volume
  have hL1 : Filter.Tendsto (fun n => ∫ z : ℂ, ‖(f₀ - fn n) z‖ ∂volume) Filter.atTop (nhds 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun n z => ‖(f₀ - fn n) z‖)
      (f := fun _ => (0 : ℝ)) (fun z => ‖f₀ z‖)
      (fun n => (f₀ - fn n).continuous.norm.aestronglyMeasurable) f₀.integrable.norm
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        change ‖f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z‖ ≤ ‖f₀ z‖
        rw [show f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z = (((1 - cut n z : ℝ) : ℂ)) * f₀ z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hcut_bd n z).2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hcut_bd n z).1]))
      (by filter_upwards [hS_ae] with z hz
          have ht : Filter.Tendsto (fun n => ‖f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z‖) Filter.atTop
              (nhds ‖f₀ z - ((1 : ℝ) : ℂ) * f₀ z‖) :=
            ((tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 1).comp (hcut_tend z hz) |>.mul_const _))).norm
          simpa [hfn_apply] using ht)
    simpa only [integral_zero] using h
  have hL2 : Filter.Tendsto (fun n => ∫ z : ℂ, ‖(f₀ - fn n) z‖ ^ 2 ∂volume) Filter.atTop (nhds 0) := by
    have hf0_2 : Integrable (fun z : ℂ => ‖f₀ z‖ ^ 2) volume := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) (f₀.toLp 2 volume) (f₀.toLp 2 volume)).re.congr
          (by filter_upwards [f₀.coeFn_toLp 2 volume] with z hz; simp [hz, ← Complex.ofReal_pow])
    have h := tendsto_integral_of_dominated_convergence (F := fun n z => ‖(f₀ - fn n) z‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun z => ‖f₀ z‖ ^ 2)
      (fun n => ((f₀ - fn n).continuous.norm.pow 2).aestronglyMeasurable) hf0_2
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z‖ ≤ ‖f₀ z‖
        rw [show f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z = (((1 - cut n z : ℝ) : ℂ)) * f₀ z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hcut_bd n z).2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hcut_bd n z).1]))
      (by filter_upwards [hS_ae] with z hz
          have ht : Filter.Tendsto (fun n => ‖f₀ z - ((cut n z : ℝ) : ℂ) * f₀ z‖ ^ 2) Filter.atTop
              (nhds (‖f₀ z - ((1 : ℝ) : ℂ) * f₀ z‖ ^ 2)) :=
            (((tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 1).comp (hcut_tend z hz) |>.mul_const _))).norm).pow 2
          simpa [hfn_apply] using ht)
    simpa only [integral_zero] using h
  have hrhs_tend : Filter.Tendsto (fun n => rieszConst σ *
      ((∫ ξ in Metric.closedBall (0 : ℂ) 1, ‖ξ‖ ^ (-2 * σ) ∂volume) * (∫ z : ℂ, ‖(f₀ - fn n) z‖ ∂volume) ^ 2 +
        ∫ z : ℂ, ‖(f₀ - fn n) z‖ ^ 2 ∂volume)) Filter.atTop (nhds 0) := by
    have := (((hL1.pow 2).const_mul (∫ ξ in Metric.closedBall (0 : ℂ) 1, ‖ξ‖ ^ (-2 * σ) ∂volume)).add hL2).const_mul (rieszConst σ)
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrhs_tend ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  refine ⟨fn N, hfn_supp N, hfn_van N, ?_⟩
  have hlt_sq : ‖rieszEmbed σ hσ0 hσ1 f₀ - rieszEmbed σ hσ0 hσ1 (fn N)‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [← map_sub]
    refine (rieszEmbed_norm_sq_le hσ0 hσ1 (f₀ - fn N)).trans_lt ?_
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (rieszConst_pos hσ0 hσ1).le
      (add_nonneg (mul_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)))] at hN'
    exact hN'
  have hlt : ‖rieszEmbed σ hσ0 hσ1 f₀ - rieszEmbed σ hσ0 hσ1 (fn N)‖ < ε / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le hlt_sq
  calc ‖ψ - rieszEmbed σ hσ0 hσ1 (fn N)‖
      = ‖(ψ - rieszEmbed σ hσ0 hσ1 f₀) + (rieszEmbed σ hσ0 hσ1 f₀ - rieszEmbed σ hσ0 hσ1 (fn N))‖ := by abel_nf
    _ ≤ ‖ψ - rieszEmbed σ hσ0 hσ1 f₀‖ + ‖rieszEmbed σ hσ0 hσ1 f₀ - rieszEmbed σ hσ0 hσ1 (fn N)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hf₀ hlt
    _ = ε := add_halves ε

end
end SymmetryPhysics.Spacetime.Wigner
