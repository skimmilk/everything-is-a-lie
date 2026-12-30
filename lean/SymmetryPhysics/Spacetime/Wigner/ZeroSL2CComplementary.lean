/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementaryRep

/-!
# Topological Irreducibility of the `SL(2, ℂ)` Complementary Series (`0 < σ < 1`)

Computes the exact Fourier-space actions of the Borel generators `upperUnipSL2 b` and
`diagSL2C a ha` on `SL2CComplementaryHilb σ` and deduces topological irreducibility of
`sl2cComplementarySeriesRep σ hσ0 hσ1` and `wignerZeroComplementarySeriesRep σ hσ0 hσ1`
from `borel_weighted_l2_irreducible`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform Classical
noncomputable section

lemma sl2cComplementary_upperUnip_eq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (b : ℂ) :
    sl2cComplementarySeriesRep σ hσ0 hσ1 (upperUnipSL2 b) =
      mulUnitaryLp (μ := rieszFourierMeasure σ) (fourierPhase2D b) (measurable_fourierPhase2D b)
        (ae_of_all _ (norm_fourierPhase2D b)) := by
  refine sl2cCompOp_eq_of_dense hσ0 hσ1 ∅ fun f hfs _ => ?_
  have hfv : VanishesNear (sl2cPoleSet (upperUnipSL2 b) : Set ℂ) f := fun p hp => by simp [sl2cPoleSet, upperUnipSL2] at hp
  change sl2cCompOp hσ0 hσ1 (upperUnipSL2 b) (rieszEmbed σ hσ0 hσ1 f) = _
  rw [sl2cCompOp_rieszEmbed hσ0 hσ1 (upperUnipSL2 b) hfs hfv]
  apply Lp.ext
  filter_upwards [rieszEmbed_coeFn hσ0 hσ1 (compActSchwartz σ (upperUnipSL2 b) f hfs hfv),
    mulUnitaryLp_coeFn (μ := rieszFourierMeasure σ) (fourierPhase2D b) (measurable_fourierPhase2D b)
      (ae_of_all _ (norm_fourierPhase2D b)) (rieszEmbed σ hσ0 hσ1 f),
    rieszEmbed_coeFn hσ0 hσ1 f] with ξ h1 h2 h3
  rw [h1, h2, h3]
  have hfn : (compActSchwartz σ (upperUnipSL2 b) f hfs hfv : ℂ → ℂ) = fun z => f (z - b) := by
    funext z; change compActFn σ (upperUnipSL2 b) f z = f (z - b)
    rw [compActFn, upperUnipSL2_inv]; simp [mobiusDom, mobiusDenom, mobiusAct, upperUnipSL2, sub_eq_add_neg]
  change ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • (compActSchwartz σ (upperUnipSL2 b) f hfs hfv) z ∂volume =
    fourierPhase2D b ξ * ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • f z ∂volume
  rw [hfn, ← integral_const_mul, ← integral_add_right_eq_self _ b]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel_right, Circle.smul_def, smul_eq_mul, fourierPhase2D, Real.fourierChar_apply,
    inner_add_left, neg_add, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Exact Fourier-space dilation action of `diagSL2C a ha` on `SL2CComplementaryHilb σ`. -/
lemma sl2cComplementary_diag_coeFn {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {a : ℂ} (ha : a ≠ 0)
    (ψ : SL2CComplementaryHilb σ) :
    (sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha) ψ : ℂ → ℂ) =ᵐ[rieszFourierMeasure σ]
      fun ξ => ((‖a‖ ^ (2 - 2 * σ) : ℝ) : ℂ) * (ψ : ℂ → ℂ) (star a ^ 2 * ξ) := by
  let c : ℂ := ((‖a‖ ^ (2 - 2 * σ) : ℝ) : ℂ)
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hstar_ne : star a ^ 2 ≠ 0 := pow_ne_zero 2 (star_ne_zero.mpr ha)
  have hm_st : Measurable (fun ξ : ℂ => star a ^ 2 * ξ) := (continuous_const.mul continuous_id).measurable
  have hqmp : Measure.QuasiMeasurePreserving (fun ξ : ℂ => star a ^ 2 * ξ) (rieszFourierMeasure σ) (rieszFourierMeasure σ) := by
    refine ⟨hm_st, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    have hvol0 : volume s = 0 := volume_ac_rieszFourierMeasure hσ0 hσ1 h0
    have hpre0 : volume ((fun ξ : ℂ => star a ^ 2 * ξ) ⁻¹' s) = 0 := by
      have h1 := Measure.map_apply hm_st hs (μ := (volume : Measure ℂ))
      rw [map_complex_mul_left hstar_ne, Measure.smul_apply, hvol0, smul_zero] at h1; exact h1.symm
    rw [Measure.map_apply hm_st hs]; exact rieszFourierMeasure_ac_volume σ hpre0
  have hnorm_D (χ : SL2CComplementaryHilb σ) :
      eLpNorm (fun ξ => c * χ (star a ^ 2 * ξ)) 2 (rieszFourierMeasure σ) = eLpNorm χ 2 (rieszFourierMeasure σ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    congr 1; simp only [ENNReal.toReal_ofNat]
    have hm1 : AEMeasurable (fun ξ : ℂ => ‖c * χ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ)) volume :=
      (((aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable χ).comp_quasiMeasurePreserving hqmp)).mono_ac
        (volume_ac_rieszFourierMeasure hσ0 hσ1)).enorm).pow_const (2 : ℝ)
    have hm2 : AEMeasurable (fun ξ : ℂ => ‖χ ξ‖ₑ ^ (2 : ℝ)) volume :=
      (((Lp.aestronglyMeasurable χ).mono_ac (volume_ac_rieszFourierMeasure hσ0 hσ1)).enorm).pow_const (2 : ℝ)
    change ∫⁻ ξ : ℂ, ‖c * χ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ) ∂(volume.withDensity (rieszFourierWeight σ)) =
      ∫⁻ ξ : ℂ, ‖χ ξ‖ₑ ^ (2 : ℝ) ∂(volume.withDensity (rieszFourierWeight σ))
    rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_rieszFourierWeight σ).aemeasurable hm1,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_rieszFourierWeight σ).aemeasurable hm2]
    have hpt (ξ : ℂ) : rieszFourierWeight σ ξ * ‖c * χ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖a‖ ^ 4) * (rieszFourierWeight σ (star a ^ 2 * ξ) * ‖χ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ)) := by
      have hnc : ‖c‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖a‖ ^ (4 - 4 * σ)) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hna.le _),
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg hna.le _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hna.le]
        congr 2; push_cast; ring
      have hw : rieszFourierWeight σ ξ * ENNReal.ofReal (‖a‖ ^ (4 - 4 * σ)) =
          ENNReal.ofReal (‖a‖ ^ 4) * rieszFourierWeight σ (star a ^ 2 * ξ) := by
        simp only [rieszFourierWeight, ← ENNReal.ofReal_mul (mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _)),
          ← ENNReal.ofReal_mul (pow_nonneg hna.le 4)]
        congr 1
        rw [norm_mul, norm_pow, norm_star, Real.mul_rpow (sq_nonneg ‖a‖) (norm_nonneg ξ),
          ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul hna.le, ← Real.rpow_natCast ‖a‖ 4]
        have hcomb : ‖a‖ ^ (4 : ℝ) * ‖a‖ ^ ((2 : ℝ) * (-2 * σ)) = ‖a‖ ^ (4 - 4 * σ) := by
          rw [← Real.rpow_add hna]; congr 1; ring
        calc rieszConst σ * ‖ξ‖ ^ (-2 * σ) * ‖a‖ ^ (4 - 4 * σ)
            = rieszConst σ * ‖ξ‖ ^ (-2 * σ) * (‖a‖ ^ (4 : ℝ) * ‖a‖ ^ ((2 : ℝ) * (-2 * σ))) := by rw [hcomb]
          _ = ‖a‖ ^ (4 : ℝ) * (rieszConst σ * (‖a‖ ^ ((2 : ℕ) * (-2 * σ)) * ‖ξ‖ ^ (-2 * σ))) := by push_cast; ring
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hnc, ← mul_assoc, hw, mul_assoc]
    change ∫⁻ ξ, rieszFourierWeight σ ξ * ‖c * χ (star a ^ 2 * ξ)‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ w, rieszFourierWeight σ w * ‖χ w‖ₑ ^ (2 : ℝ) ∂volume
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_complex_mul_left hstar_ne (fun w => rieszFourierWeight σ w * ‖χ w‖ₑ ^ (2 : ℝ)),
      ← mul_assoc, norm_pow, norm_star, ← pow_mul, ← ENNReal.ofReal_mul (pow_nonneg hna.le 4),
      mul_inv_cancel₀ (pow_pos hna 4).ne', ENNReal.ofReal_one, one_mul]
  have hmem_D (χ : SL2CComplementaryHilb σ) : MemLp (fun ξ => c * χ (star a ^ 2 * ξ)) 2 (rieszFourierMeasure σ) :=
    ⟨aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable χ).comp_quasiMeasurePreserving hqmp),
      by rw [hnorm_D]; exact Lp.eLpNorm_lt_top χ⟩
  let D : SL2CComplementaryHilb σ →ₗᵢ[ℂ] SL2CComplementaryHilb σ :=
    { toLinearMap :=
        { toFun := fun χ => (hmem_D χ).toLp _
          map_add' := fun χ₁ χ₂ => Lp.ext <| by
            filter_upwards [(hmem_D (χ₁ + χ₂)).coeFn_toLp, (hmem_D χ₁).coeFn_toLp, (hmem_D χ₂).coeFn_toLp,
              hqmp.ae_eq_comp (Lp.coeFn_add χ₁ χ₂), Lp.coeFn_add ((hmem_D χ₁).toLp _) ((hmem_D χ₂).toLp _)] with ξ h12 h1 h2 ha1 ha2
            simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2 ⊢
            change ((hmem_D (χ₁ + χ₂)).toLp _) ξ = _; rw [h12, ha2, ha1, h1, h2, mul_add]
          map_smul' := fun r χ => Lp.ext <| by
            filter_upwards [(hmem_D (r • χ)).coeFn_toLp, (hmem_D χ).coeFn_toLp,
              hqmp.ae_eq_comp (Lp.coeFn_smul r χ), Lp.coeFn_smul r ((hmem_D χ).toLp _)] with ξ h1 h2 hs1 hs2
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hs1 hs2 ⊢
            change ((hmem_D (r • χ)).toLp _) ξ = _; rw [h1, hs2, hs1, h2]; ring }
      norm_map' := fun χ => by change ‖(hmem_D χ).toLp _‖ = ‖χ‖; rw [Lp.norm_toLp, Lp.norm_def, hnorm_D] }
  have hrep_eq : sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha) = D := by
    refine sl2cCompOp_eq_of_dense hσ0 hσ1 ∅ fun f hfs _ => ?_
    have hfv : VanishesNear (sl2cPoleSet (diagSL2C a ha) : Set ℂ) f := fun p hp => by simp [sl2cPoleSet, diagSL2C] at hp
    change sl2cCompOp hσ0 hσ1 (diagSL2C a ha) (rieszEmbed σ hσ0 hσ1 f) = D (rieszEmbed σ hσ0 hσ1 f)
    rw [sl2cCompOp_rieszEmbed hσ0 hσ1 (diagSL2C a ha) hfs hfv]
    apply Lp.ext
    filter_upwards [rieszEmbed_coeFn hσ0 hσ1 (compActSchwartz σ (diagSL2C a ha) f hfs hfv),
      (hmem_D (rieszEmbed σ hσ0 hσ1 f)).coeFn_toLp,
      hqmp.ae_eq_comp (rieszEmbed_coeFn hσ0 hσ1 f)] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h3
    change ((rieszEmbed σ hσ0 hσ1 (compActSchwartz σ (diagSL2C a ha) f hfs hfv) : ℂ → ℂ) ξ) =
      ((hmem_D (rieszEmbed σ hσ0 hσ1 f)).toLp _ : ℂ → ℂ) ξ
    rw [h1, h2, h3]
    have hfn' : (compActSchwartz σ (diagSL2C a ha) f hfs hfv : ℂ → ℂ) =
        fun z => ((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f ((a ^ 2)⁻¹ * z) := by
      funext z; change compActFn σ (diagSL2C a ha) f z = _
      rw [compActFn, diagSL2C_inv]; simp only [mobiusDom, mobiusDenom, mobiusAct, diagSL2C,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, zero_add, add_zero, inv_inv, Set.mem_ofPred_eq]
      rw [if_pos ha]; congr 2; field_simp [ha]
    change ∫ z : ℂ, Real.fourierChar (-⟪z, ξ⟫_ℝ) • (compActSchwartz σ (diagSL2C a ha) f hfs hfv) z ∂volume =
      c * ∫ w : ℂ, Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) • f w ∂volume
    rw [hfn']
    have hchg := integral_complex_mul_left (c := (a ^ 2)⁻¹) (inv_ne_zero (pow_ne_zero 2 ha))
      (fun w : ℂ => Real.fourierChar (-⟪a ^ 2 * w, ξ⟫_ℝ) • (((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f w))
    have hsame : (fun z : ℂ => Real.fourierChar (-⟪z, ξ⟫_ℝ) • (((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f ((a ^ 2)⁻¹ * z))) =
        fun z => Real.fourierChar (-⟪a ^ 2 * ((a ^ 2)⁻¹ * z), ξ⟫_ℝ) • (((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f ((a ^ 2)⁻¹ * z)) := by
      funext z; rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ha)]
    rw [hsame, hchg, norm_inv, norm_pow, inv_pow, inv_inv, smul_eq_mul]
    have hinner (w : ℂ) : ⟪a ^ 2 * w, ξ⟫_ℝ = ⟪w, star a ^ 2 * ξ⟫_ℝ := by
      rw [real_inner_complex_mul_left, star_pow]
    simp_rw [hinner, Circle.smul_def, smul_eq_mul]
    rw [show (fun w : ℂ => (Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) : ℂ) * (((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f w)) =
        fun w => ((‖a‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * ((Real.fourierChar (-⟪w, star a ^ 2 * ξ⟫_ℝ) : ℂ) * f w) by
      funext w; ring, integral_const_mul, ← mul_assoc]
    congr 1; dsimp only [c]; rw [← Complex.ofReal_mul]; congr 1
    rw [← pow_mul, ← Real.rpow_natCast ‖a‖ 4, ← Real.rpow_add hna]; congr 1; push_cast; ring
  rw [hrep_eq]; exact (hmem_D ψ).coeFn_toLp

/-- **Topological Irreducibility of the `SL(2, ℂ)` Complementary Series** (`0 < σ < 1`). -/
theorem sl2cComplementarySeriesRep_isTopologicallyIrreducible {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsUnitaryIrreducible (sl2cComplementarySeriesRep σ hσ0 hσ1) := by
  have hNontriv : Nontrivial (SL2CComplementaryHilb σ) := by
    let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, by norm_num⟩
    let f₀ : 𝓢(ℂ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
    have hf₀_ne : f₀ ≠ 0 := fun h0 => by
      have := congr_fun (congr_arg DFunLike.coe h0) (0 : ℂ)
      have hb1 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
      change ((b 0 : ℝ) : ℂ) = 0 at this; rw [hb1] at this; norm_num at this
    exact ⟨⟨rieszEmbed σ hσ0 hσ1 f₀, 0, fun h => hf₀_ne (rieszEmbed_injective hσ0 hσ1 (by simpa using h))⟩⟩
  refine ⟨hNontriv, fun K hK_cl hK_inv => ?_⟩
  have hg0 : MemLp (fun ξ : ℂ => ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)) 2 (rieszFourierMeasure σ) := by
    refine ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    have hsplit : ∫⁻ ξ : ℂ, ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) ∂(rieszFourierMeasure σ) =
        (∫⁻ ξ in Metric.closedBall (0 : ℂ) 1, ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) ∂(rieszFourierMeasure σ)) +
        (∫⁻ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ, ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) ∂(rieszFourierMeasure σ)) :=
      (lintegral_add_compl _ measurableSet_closedBall).symm
    rw [hsplit]; refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · calc ∫⁻ ξ in Metric.closedBall (0 : ℂ) 1, ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) ∂(rieszFourierMeasure σ)
          ≤ ∫⁻ _ in Metric.closedBall (0 : ℂ) 1, (1 : ℝ≥0∞) ∂(rieszFourierMeasure σ) := by
            refine setLIntegral_mono' measurableSet_closedBall fun ξ _ => ?_
            rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by
              have h1 : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖ξ‖])
              nlinarith [Real.exp_pos (-Real.pi * ‖ξ‖ ^ 2)])
        _ = rieszFourierMeasure σ (Metric.closedBall (0 : ℂ) 1) := by simp
        _ < ∞ := rieszFourierMeasure_closedBall_lt_top hσ0 hσ1 1
    · have hm_g : Measurable (fun ξ : ℂ => ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2)))).enorm.measurable).pow_const (2 : ℝ)
      rw [rieszFourierMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_rieszFourierWeight σ)
        hm_g measurableSet_closedBall.compl]
      have hint : Integrable (fun ξ : ℂ => Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) volume := by
        have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
          (b := ((2 * Real.pi : ℝ) : ℂ)) (by simpa using (by positivity : 0 < 2 * Real.pi)) 0 0).re
        refine h1.congr (ae_of_all _ fun ξ => ?_)
        change (Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : ℂ), ξ⟫_ℝ : ℂ))).re =
          Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)
        rw [zero_mul, add_zero, show -((2 * Real.pi : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 =
            ((-2 * Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
      calc ∫⁻ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ,
              rieszFourierWeight σ ξ * ‖((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ ξ : ℂ, ENNReal.ofReal (rieszConst σ * Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) ∂volume := by
            refine (setLIntegral_mono' measurableSet_closedBall.compl fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
            have hgt : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
            rw [rieszFourierWeight, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
              ← ENNReal.ofReal_mul (mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.rpow_nonneg (norm_nonneg _) _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (2 : ℕ) * (-Real.pi * ‖ξ‖ ^ 2) = -2 * Real.pi * ‖ξ‖ ^ 2 by push_cast; ring, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
              (Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith))) (rieszConst_pos hσ0 hσ1).le
        _ < ∞ := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ =>
            mul_nonneg (rieszConst_pos hσ0 hσ1).le (Real.exp_pos _).le)).mp (hint.const_mul (rieszConst σ)).hasFiniteIntegral
  refine borel_weighted_l2_irreducible (volume_ac_rieszFourierMeasure hσ0 hσ1)
    (rieszFourierMeasure_ac_volume σ) (rieszFourierMeasure_regular hσ0 hσ1) hg0 K hK_cl ?_ ?_
  · intro b ψ hψ; rw [← sl2cComplementary_upperUnip_eq hσ0 hσ1 b]
    exact hK_inv (upperUnipSL2 b) ψ hψ
  · intro a ha
    let D : SL2CComplementaryHilb σ ≃ₗᵢ[ℂ] SL2CComplementaryHilb σ :=
      LinearIsometryEquiv.ofLinearIsometry (sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha))
        (sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha)⁻¹).toLinearMap
        (LinearMap.ext fun ψ => by
          change (sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha) *
            sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha)⁻¹) ψ = ψ
          rw [← map_mul, mul_inv_cancel, map_one]; rfl)
        (LinearMap.ext fun ψ => by
          change (sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha)⁻¹ *
            sl2cComplementarySeriesRep σ hσ0 hσ1 (diagSL2C a ha)) ψ = ψ
          rw [← map_mul, inv_mul_cancel, map_one]; rfl)
    exact ⟨D, ((‖a‖ ^ (2 - 2 * σ) : ℝ) : ℂ),
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _).ne',
      sl2cComplementary_diag_coeFn hσ0 hσ1 ha,
      fun ψ hψ => hK_inv (diagSL2C a ha) ψ hψ,
      fun ψ hψ => hK_inv (diagSL2C a ha)⁻¹ ψ hψ⟩

/-- **Topological Irreducibility of the Induced Zero-Momentum Complementary Series**
`wignerZeroComplementarySeriesRep σ hσ0 hσ1` on `PoincareCover` (`0 < σ < 1`). -/
theorem wignerZeroComplementarySeriesRep_isTopologicallyIrreducible {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsTopologicallyIrreducible (wignerZeroComplementarySeriesRep σ hσ0 hσ1) := by
  have hirr := sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1
  refine ⟨hirr.1, fun K hK_cl hK_inv => hirr.2 K hK_cl fun A ψ hψ => hK_inv (poincareRot A) ψ hψ⟩

end
end SymmetryPhysics.Spacetime.Wigner
