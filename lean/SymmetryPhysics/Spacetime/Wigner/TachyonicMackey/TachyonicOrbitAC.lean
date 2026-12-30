/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicPolarMeasure
import SymmetryPhysics.Spacetime.Wigner.TranslationSpectralMeasure

/-!
# Universal Lorentz Absolute Continuity & Orbit Ergodicity on the Tachyonic Hyperboloid (`T_μ`)

1. **Universal Lorentz Absolute Continuity (`pvm_spectralMeasure_ac_tachyonic`):** Every vector's
   spectral measure in a strongly continuous covariant system concentrated on `T_μ` (`μ > 0`) is
   absolutely continuous with respect to `Measure.map (tachyonVec μ) (lorentzTachyonicMeasure μ)`.
2. **Lorentz Orbit Ergodicity (`sl2_ergodic_tachyonic`):** Any measurable subset of `TachyonChart`
   invariant up to null sets under `boostTachyon μ A` for all `A : SL2C` is null or conull.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

lemma isOpenPosMeasure_sl2TachyonMeasure (μ : ℝ) (hμ : 0 < μ) :
    (sl2TachyonMeasure μ hμ).IsOpenPosMeasure := by
  have : (sl2TachyonMeasure μ hμ).IsMulLeftInvariant := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  let x₀ : TachyonChart := (true, ![μ + 1, 0, 1])
  have hx₀_ext : x₀.2 ∈ tachyonExt μ := by
    simp only [x₀, tachyonExt, Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; nlinarith
  have hx₀_q2 : x₀.2 2 ≠ 0 := by simp [x₀]
  let g₀ : SL2C := tachyonSection μ hμ x₀
  have hcont_at : ContinuousAt (tachyonPolar μ hμ) (x₀, (1 : SU11)) := by
    have h1 : ContinuousAt (fun p : TachyonChart × SU11 => tachyonSection μ hμ p.1) (x₀, (1 : SU11)) :=
      ContinuousAt.comp (g := tachyonSection μ hμ) (f := Prod.fst)
        (continuousAt_tachyonSection hμ hx₀_ext hx₀_q2) continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : TachyonChart × SU11 => (p.2 : SL2C)) (x₀, (1 : SU11)) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    exact h1.mul h2
  refine ⟨fun U hU ⟨A, hAU⟩ => ?_⟩
  let V : Set SL2C := (fun B : SL2C => (A * g₀⁻¹) * B) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (continuous_const_mul _)
  have hg₀_V : g₀ ∈ V := by simp [V, g₀, mul_assoc, hAU]
  have hpre_nhds : tachyonPolar μ hμ ⁻¹' V ∈ nhds (x₀, (1 : SU11)) :=
    hcont_at.preimage_mem_nhds (hV_open.mem_nhds (by simpa [tachyonPolar, g₀] using hg₀_V))
  rw [nhds_prod_eq] at hpre_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := Filter.mem_prod_iff.mp hpre_nhds
  obtain ⟨U₁, hU₁_sub, hU₁_open, hx₀_U₁⟩ := mem_nhds_iff.mp hW₁
  obtain ⟨U₂, hU₂_sub, hU₂_open, h1_U₂⟩ := mem_nhds_iff.mp hW₂
  have hpos1 : (0 : ℝ≥0∞) < lorentzTachyonicMeasure μ U₁ := by
    let Q₁ : Set (Fin 3 → ℝ) := (Prod.mk true ⁻¹' U₁) ∩ tachyonExt μ
    have hQ₁_open : IsOpen Q₁ := (hU₁_open.preimage (continuous_const.prodMk continuous_id)).inter (isOpen_tachyonExt μ)
    have hQ₁_pos : 0 < volume Q₁ := hQ₁_open.measure_pos volume ⟨x₀.2, hx₀_U₁, hx₀_ext⟩
    have hm1 : MeasurableSet (Prod.mk true ⁻¹' U₁) := measurable_prodMk_left hU₁_open.measurableSet
    have hsp_pos : 0 < tachyonSpatialMeasure μ (Prod.mk true ⁻¹' U₁) := by
      rw [tachyonSpatialMeasure, withDensity_apply _ hm1]
      refine (setLIntegral_pos_iff (show Measurable fun q => ENNReal.ofReal (invTachyonDensity μ q) from
        (Measurable.ite (isOpen_tachyonExt μ).measurableSet (measurable_const.div (measurable_const.mul (continuous_tachyonEnergy μ).measurable))
          measurable_const).ennreal_ofReal)).mpr ?_
      refine hQ₁_pos.trans_le (measure_mono fun q ⟨hq1, hqe⟩ => ⟨?_, hq1⟩)
      exact (ENNReal.ofReal_pos.mpr (by simp only [invTachyonDensity, show μ ^ 2 < _ from hqe, ↓reduceIte]; exact one_div_pos.mpr (mul_pos two_pos (tachyonEnergy_pos hqe)))).ne'
    rw [lorentzTachyonicMeasure, Measure.prod_apply hU₁_open.measurableSet]
    simp only [lintegral_count, tsum_fintype, Fintype.sum_bool]; exact lt_of_lt_of_le hsp_pos le_self_add
  have hpos2 : (0 : ℝ≥0∞) < su11HaarSub U₂ := hU₂_open.measure_pos su11HaarSub ⟨1, h1_U₂⟩
  have hV_pos : 0 < sl2TachyonMeasure μ hμ V := by
    rw [sl2TachyonMeasure, Measure.map_apply (measurable_tachyonPolar μ hμ) hV_open.measurableSet]
    exact (ENNReal.mul_pos hpos1.ne' hpos2.ne').trans_le
      (by rw [← Measure.prod_prod]; exact measure_mono ((Set.prod_mono hU₁_sub hU₂_sub).trans hsub))
  have hVU : sl2TachyonMeasure μ hμ V = sl2TachyonMeasure μ hμ U := measure_preimage_mul _ _ _
  exact (hVU ▸ hV_pos).ne'

/-- **Universal Lorentz Absolute Continuity (Tachyonic):** Every vector's spectral measure in a
strongly continuous covariant system concentrated on `T_μ` (`μ > 0`) is absolutely continuous with
respect to `Measure.map (tachyonVec μ) (lorentzTachyonicMeasure μ)`. -/
theorem pvm_spectralMeasure_ac_tachyonic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {μ : ℝ} (hμ : 0 < μ) (horb : P.E (momentumOrbit (tachyonicRep μ)) = 1) (ψ : H) :
    P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map (tachyonVec μ) (lorentzTachyonicMeasure μ) := by
  let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : NeZero μS := neZero_sl2TachyonMeasure μ hμ
  have : μS.IsMulLeftInvariant := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  have : μS.IsOpenPosMeasure := isOpenPosMeasure_sl2TachyonMeasure μ hμ
  intro S hS0
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS0
  refine measure_mono_null hST ?_
  have htvec_m : Measurable (tachyonVec μ) := (continuous_pi fun j => by
    fin_cases j
    · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
        ((continuous_tachyonEnergy μ).comp continuous_snd)
    · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (2 : Fin 3)).comp continuous_snd).measurable
  have hνT0 : lorentzTachyonicMeasure μ (tachyonVec μ ⁻¹' T) = 0 := by
    rwa [Measure.map_apply htvec_m hTm] at hT0
  have hbase_null : μS {B : SL2C | sl2Act B (tachyonicRep μ) ∈ T} = 0 := by
    have hmB : MeasurableSet {B : SL2C | sl2Act B (tachyonicRep μ) ∈ T} :=
      (continuous_sl2Act_const_tm (tachyonicRep μ)).measurable hTm
    dsimp only [μS]; rw [sl2TachyonMeasure, Measure.map_apply (measurable_tachyonPolar μ hμ) hmB]
    have hsub : tachyonPolar μ hμ ⁻¹' {B : SL2C | sl2Act B (tachyonicRep μ) ∈ T} ⊆
        (tachyonVec μ ⁻¹' T ∪ {x : TachyonChart | x.2 ∉ tachyonExt μ}) ×ˢ Set.univ := fun ⟨x, h⟩ hmem => by
      refine ⟨?_, trivial⟩
      by_cases hx : x.2 ∈ tachyonExt μ
      · left; change tachyonVec μ x ∈ T
        have hact : sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ) = tachyonVec μ x := by
          rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h.1).mpr h.2, tachyonSection_spec hμ hx]
        exact hact ▸ hmem
      · exact Or.inr hx
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, measure_union_null hνT0 (ae_iff.mp (ae_mem_tachyonExt μ)), zero_mul]
  have hslice_null {p : Momentum} (hp : p ∈ momentumOrbit (tachyonicRep μ)) :
      μS {A : SL2C | sl2Act A⁻¹ p ∈ T} = 0 := by
    obtain ⟨g₀, rfl⟩ := hp
    have hset : {A : SL2C | sl2Act A⁻¹ (sl2Act g₀ (tachyonicRep μ)) ∈ T} =
        (fun A : SL2C => A⁻¹ * g₀) ⁻¹' {B : SL2C | sl2Act B (tachyonicRep μ) ∈ T} :=
      Set.ext fun A => by simp [sl2Act_mul]
    rw [hset]
    exact ((quasiMeasurePreserving_mul_right μS g₀).comp (quasiMeasurePreserving_inv μS)).preimage_null hbase_null
  have horb_ae : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ), p ∈ momentumOrbit (tachyonicRep μ) := by
    rw [ae_iff]; change P.toMomentumPVM.spectralMeasure ψ (momentumOrbit (tachyonicRep μ))ᶜ = 0
    rw [P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_momentumOrbit _).compl,
      pvm_compl P (measurableSet_momentumOrbit _), horb, sub_self]; simp
  let f : SL2C → Momentum → ℝ≥0∞ := fun A p => T.indicator (1 : Momentum → ℝ≥0∞) (sl2Act A⁻¹ p)
  have hact_joint : Continuous fun p : SL2C × Momentum => sl2Act p.1⁻¹ p.2 := continuous_pi fun i => by
    have heq : (fun p : SL2C × Momentum => sl2Act p.1⁻¹ p.2 i) =
        fun p => ∑ j : Fin 4, lorentzMat p.1⁻¹ i j * p.2 j := funext fun p => by rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
    rw [heq]; exact continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp (continuous_lorentzMat.comp (continuous_inv.comp continuous_fst)))).mul
        ((continuous_apply j).comp continuous_snd))
  have hf_m : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hTm : Measurable (T.indicator (1 : Momentum → ℝ≥0∞))).comp hact_joint.measurable
  have hton := lintegral_lintegral_swap (μ := μS) (ν := P.toMomentumPVM.spectralMeasure ψ) hf_m.aemeasurable
  have hlhs (A : SL2C) : ∫⁻ p, f A p ∂(P.toMomentumPVM.spectralMeasure ψ) =
      ENNReal.ofReal (‖P.E T (U (poincareRot A⁻¹) ψ)‖ ^ 2) := by
    have hpre : (fun p => f A p) = (sl2Act A '' T).indicator (1 : Momentum → ℝ≥0∞) := funext fun p => by
      have hiff : sl2Act A⁻¹ p ∈ T ↔ p ∈ sl2Act A '' T := by rw [sl2Act_image_eq_preimage]; rfl
      by_cases hp : p ∈ sl2Act A '' T
      · simp only [f, Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp)]; rfl
      · simp only [f, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mp hp)]
    rw [hpre, lintegral_indicator_one (measurableSet_sl2Act_image A hTm),
      P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_sl2Act_image A hTm)]
    have hcov := congr_arg (fun L : H →L[ℂ] H => L ψ) (P.covariant A hTm)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcov
    rw [← hcov, (U (poincareRot A)).norm_map]
  have hrhs (p : Momentum) : ∫⁻ A, f A p ∂μS = μS {A : SL2C | sl2Act A⁻¹ p ∈ T} := by
    have hpre : (fun A => f A p) = ({A : SL2C | sl2Act A⁻¹ p ∈ T}).indicator (1 : SL2C → ℝ≥0∞) :=
      funext fun A => by by_cases hA : sl2Act A⁻¹ p ∈ T <;> simp [f, Set.indicator, hA]
    have hsm : MeasurableSet {A : SL2C | sl2Act A⁻¹ p ∈ T} :=
      (hact_joint.comp (continuous_id.prodMk continuous_const)).measurable hTm
    rw [hpre, lintegral_indicator_one hsm]
  simp_rw [hlhs, hrhs] at hton
  have hzero_int : ∫⁻ A, ENNReal.ofReal (‖P.E T (U (poincareRot A⁻¹) ψ)‖ ^ 2) ∂μS = 0 :=
    hton.trans ((lintegral_congr_ae (horb_ae.mono fun p hp => hslice_null hp)).trans lintegral_zero)
  have hcont_g : Continuous fun A : SL2C => ‖P.E T (U (poincareRot A⁻¹) ψ)‖ ^ 2 :=
    (((P.E T).continuous.comp ((hU_cont ψ).comp continuous_inv)).norm).pow 2
  have hae0 : ∀ᵐ A ∂μS, ‖P.E T (U (poincareRot A⁻¹) ψ)‖ ^ 2 = 0 :=
    ((lintegral_eq_zero_iff hcont_g.measurable.ennreal_ofReal).mp hzero_int).mono fun A hA =>
      le_antisymm (ENNReal.ofReal_eq_zero.mp hA) (sq_nonneg _)
  have hat1 : ‖P.E T (U (poincareRot (1 : SL2C)⁻¹) ψ)‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖P.E T (U (poincareRot (1 : SL2C)⁻¹) ψ)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    let Uopen : Set SL2C := {A | 0 < ‖P.E T (U (poincareRot A⁻¹) ψ)‖ ^ 2}
    have hU_pos : 0 < μS Uopen := (isOpen_lt continuous_const hcont_g).measure_pos μS ⟨1, hpos⟩
    exact hU_pos.ne' (measure_mono_null (fun A hA => ne_of_gt hA) (ae_iff.mp hae0))
  rw [inv_one, show poincareRot 1 = 1 from rfl, map_one] at hat1
  rw [P.toMomentumPVM.spectralMeasure_apply ψ hTm]
  change ENNReal.ofReal (‖P.E T ((1 : H →ₗᵢ[ℂ] H) ψ)‖ ^ 2) = 0; rw [hat1, ENNReal.ofReal_zero]

/-- **Ergodicity of `SL(2, ℂ)` on `(TachyonChart, lorentzTachyonicMeasure μ)`:** any measurable
subset invariant up to null sets under `boostTachyon μ A` for all `A : SL2C` is null or conull. -/
theorem sl2_ergodic_tachyonic {μ : ℝ} (hμ : 0 < μ) (E : Set TachyonChart) (hEm : MeasurableSet E)
    (hinv : ∀ A : SL2C, lorentzTachyonicMeasure μ (symmDiff E (boostTachyon μ A ⁻¹' E)) = 0) :
    lorentzTachyonicMeasure μ E = 0 ∨ lorentzTachyonicMeasure μ Eᶜ = 0 := by
  let ν := lorentzTachyonicMeasure μ; let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : NeZero μS := neZero_sl2TachyonMeasure μ hμ
  have : μS.IsMulLeftInvariant := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  let F : Set SL2C := tachyonChartOfSL2C μ ⁻¹' E
  have hFm : MeasurableSet F := (measurable_tachyonChartOfSL2C μ) hEm
  have hF_inv (A : SL2C) : ∀ᵐ C ∂μS, A * C ∈ F ↔ C ∈ F := by
    have hprod : ∀ᵐ p ∂(ν.prod su11HaarSub), A * tachyonPolar μ hμ p ∈ F ↔ tachyonPolar μ hμ p ∈ F := by
      have hae_E : ∀ᵐ x ∂ν, boostTachyon μ A x ∈ E ↔ x ∈ E := by
        have hsub : {x | ¬(boostTachyon μ A x ∈ E ↔ x ∈ E)} ⊆ symmDiff E (boostTachyon μ A ⁻¹' E) := fun x hx => by
          by_cases h1 : x ∈ E <;> by_cases h2 : boostTachyon μ A x ∈ E
          · exact absurd ⟨fun _ => h1, fun _ => h2⟩ hx
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact absurd ⟨fun h => absurd h h2, fun h => absurd h h1⟩ hx
        exact ae_iff.mpr (measure_mono_null hsub (hinv A))
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := su11HaarSub)).ae
        ((ae_boostTachyon_good μ A).and hae_E)] with ⟨x, h⟩ ⟨⟨hx, h0⟩, hiff⟩
      obtain ⟨hext', _, _⟩ := boostTachyon_good_spec hx h0
      have h1 : tachyonChartOfSL2C μ (tachyonPolar μ hμ (x, h)) = x := by
        have hact : sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ) = tachyonVec μ x := by
          rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h.1).mpr h.2, tachyonSection_spec hμ hx]
        have h0x : (sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ)) 0 ≠ 0 := by
          rw [hact]; exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
        simpa [tachyonPolarInv, dif_pos h0x] using congr_arg Prod.fst (tachyonPolarInv_tachyonPolar hμ hx h)
      have h2 : tachyonChartOfSL2C μ (A * tachyonPolar μ hμ (x, h)) = boostTachyon μ A x := by
        rw [tachyonPolar_mul_left hμ A hx h0 h]
        set y := boostTachyon μ A x; set h' := tachyonCocycle μ hμ A y * h
        have hact : sl2Act (tachyonPolar μ hμ (y, h')) (tachyonicRep μ) = tachyonVec μ y := by
          rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h'.1).mpr h'.2, tachyonSection_spec hμ hext']
        have h0x' : (sl2Act (tachyonPolar μ hμ (y, h')) (tachyonicRep μ)) 0 ≠ 0 := by
          rw [hact]; exact mul_ne_zero (tachyonSign_ne_zero y.1) (tachyonEnergy_pos hext').ne'
        simpa [tachyonPolarInv, dif_pos h0x'] using congr_arg Prod.fst (tachyonPolarInv_tachyonPolar hμ hext' h')
      change tachyonChartOfSL2C μ (A * tachyonPolar μ hμ (x, h)) ∈ E ↔ tachyonChartOfSL2C μ (tachyonPolar μ hμ (x, h)) ∈ E
      rw [h1, h2]; exact hiff
    filter_upwards [(measurePreserving_tachyonPolarInv μ hμ).quasiMeasurePreserving.ae hprod,
      ae_sl2TachyonMeasure_good μ hμ] with C hC ⟨h0, _⟩
    rwa [tachyonPolar_tachyonPolarInv hμ h0] at hC
  have hS_m : MeasurableSet {p : SL2C × SL2C | p.1 * p.2 ∈ F ↔ p.2 ∈ F} := by
    have hL : MeasurableSet ((fun p : SL2C × SL2C => p.1 * p.2) ⁻¹' F) := continuous_mul.measurable hFm
    have hR : MeasurableSet ((Prod.snd : SL2C × SL2C → SL2C) ⁻¹' F) := measurable_snd hFm
    rw [show {p : SL2C × SL2C | p.1 * p.2 ∈ F ↔ p.2 ∈ F} = ((fun p : SL2C × SL2C => p.1 * p.2) ⁻¹' F ∩ (Prod.snd ⁻¹' F)) ∪
        (((fun p : SL2C × SL2C => p.1 * p.2) ⁻¹' F)ᶜ ∩ (Prod.snd ⁻¹' F)ᶜ) by ext p; simp [iff_iff_and_or_not_and_not]]
    exact (hL.inter hR).union (hL.compl.inter hR.compl)
  obtain ⟨C₀, hC₀⟩ := ((Measure.ae_ae_comm (μ := μS) (ν := μS) hS_m).mp (ae_of_all _ hF_inv)).exists
  have hF_dich : μS F = 0 ∨ μS Fᶜ = 0 := by
    by_cases hC₀F : C₀ ∈ F
    · right
      have hpre : μS ((· * C₀) ⁻¹' Fᶜ) = 0 := ae_iff.mp (hC₀.mono fun A hA => hA.mpr hC₀F)
      have h1 : Fᶜ = (· * C₀⁻¹) ⁻¹' ((· * C₀) ⁻¹' Fᶜ) := Set.ext fun B => by simp [mul_assoc]
      rw [h1]; exact (quasiMeasurePreserving_mul_right μS C₀⁻¹).preimage_null hpre
    · left
      have hpre : μS ((· * C₀) ⁻¹' F) = 0 := by
        simpa only [Set.preimage, Set.mem_compl_iff, not_not] using ae_iff.mp (hC₀.mono fun A hA => mt hA.mp hC₀F)
      have h1 : F = (· * C₀⁻¹) ⁻¹' ((· * C₀) ⁻¹' F) := Set.ext fun B => by simp [mul_assoc]
      rw [h1]; exact (quasiMeasurePreserving_mul_right μS C₀⁻¹).preimage_null hpre
  have hsu_ne0 : su11HaarSub Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne su11HaarSub)
  have hF_eq (T : Set TachyonChart) (hTm : MeasurableSet T) :
      μS (tachyonChartOfSL2C μ ⁻¹' T) = ν T * su11HaarSub Set.univ := by
    dsimp only [μS]
    rw [sl2TachyonMeasure, Measure.map_apply (measurable_tachyonPolar μ hμ) ((measurable_tachyonChartOfSL2C μ) hTm),
      ← Measure.prod_prod]
    refine measure_congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := su11HaarSub)).ae (ae_mem_tachyonExt μ)] with ⟨x, h⟩ hx
    have hact : sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ) = tachyonVec μ x := by
      rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h.1).mpr h.2, tachyonSection_spec hμ hx]
    have h0x : (sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ)) 0 ≠ 0 := by
      rw [hact]; exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
    have h1 : tachyonChartOfSL2C μ (tachyonPolar μ hμ (x, h)) = x := by
      simpa [tachyonPolarInv, dif_pos h0x] using congr_arg Prod.fst (tachyonPolarInv_tachyonPolar hμ hx h)
    change (tachyonChartOfSL2C μ (tachyonPolar μ hμ (x, h)) ∈ T) = ((x, h) ∈ T ×ˢ (Set.univ : Set SU11))
    rw [h1]; exact propext (by simp)
  rcases hF_dich with h0 | hc0
  · left; rw [hF_eq E hEm] at h0; exact (mul_eq_zero.mp h0).resolve_right hsu_ne0
  · right; have hFc : Fᶜ = tachyonChartOfSL2C μ ⁻¹' Eᶜ := rfl
    rw [hFc, hF_eq Eᶜ hEm.compl] at hc0; exact (mul_eq_zero.mp hc0).resolve_right hsu_ne0

end TachyonicMackey

end
end SymmetryPhysics.Spacetime.Wigner
