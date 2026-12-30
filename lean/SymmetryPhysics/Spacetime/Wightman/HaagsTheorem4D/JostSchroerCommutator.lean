/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.JostSchroerOneParticle

/-!
# 4D Jost–Schroer Stage 3A: `c`-Number Commutator on the Vacuum

Proves that for any local Hermitian scalar `StandardWightmanField4D scalarSpinorRep H` with unique
translation-invariant vacuum whose 2-point Wightman distribution equals that of the 4D free massive
Klein–Gordon field (`m > 0`), the commutator of compactly supported smeared fields acts as a
`c`-number on the vacuum:

  `(F.field 0 f (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) -`
  `  (F.field 0 g (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩) : H) =`
  `  freeScalarCommConst hm f g • F.Ω`

(`jost_schroer_commutator_vacuum_compact`), proved via the open-set vanishing theorem
`temperedDist_eq_zero_of_open_vanishing` at `m = 1` combined with
`jost_schroer_negFreq_on_oneParticle`, `jost_schroer_kg_domain`, and `snag_integral_inner_eq_zero`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-- Free massive scalar `c`-number commutator scalar `W₂(f, g) - W₂(g, f)` for `m > 0`. -/
def freeScalarCommConst {m : ℝ} (hm : 0 < m) (f g : TestFn4D) : ℂ :=
  freeScalarW2 hm (conjTestFn f) g - freeScalarW2 hm (conjTestFn g) f

lemma freeScalarCommConst_negFreq_left {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    freeScalarCommConst hm (negFreqProj hm f) g = freeScalarW2 hm (conjTestFn f) g := by
  unfold freeScalarCommConst
  rw [freeScalarW2_negFreqProj_left hm f g, freeScalarW2_negFreqProj_right hm g f, sub_zero]

private lemma minkF1_modulate1 (f : TestFn4D) (a : Fin 1 → Momentum) :
    (nPointMinkFourierPosCLE 1).symm
        (modulateSchwartz (nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm f)) a) =
      schwartzCompCLE fin1MomEquiv.symm (poincareTestAct (poincareTrans (a 0)) f) := by
  apply (nPointMinkFourierPosCLE 1).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext p
  rw [modulateSchwartz_apply]
  have h1 (u : TestFn4D) :
      nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm u) p = minkF1 u (p 0) := by
    have hp : p = fin1MomEquiv (p 0) := by funext i; rw [Fin.eq_zero i]; rfl
    conv_lhs => rw [hp]
    rfl
  rw [h1 f, h1 (poincareTestAct (poincareTrans (a 0)) f), minkF1_poincareTrans]
  congr 1; congr 1
  change I * ∑ k : Fin 1, minkowskiBilinC (ofRealVec (p k)) (ofRealVec (a k)) = _
  rw [Fin.sum_univ_one]
  simp only [minkowskiBilinC, ofRealVec, minkDot]; push_cast; ring

/-- For compactly supported `f, g : TestFn4D`, `[φ(f), φ(g)] Ω = freeScalarCommConst hm f g • Ω`. -/
theorem jost_schroer_commutator_vacuum_compact {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F)
    {f g : TestFn4D} (hf_c : HasCompactSupport (⇑f)) (hg_c : HasCompactSupport (⇑g)) :
    (F.field 0 f (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) -
      (F.field 0 g (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩) : H) =
      freeScalarCommConst hm f g • F.Ω := by
  let w : H := (F.field 0 f (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) -
    (F.field 0 g (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩) : H)
  have hw_inner : ⟪F.Ω, w⟫_ℂ = freeScalarCommConst hm f g := by
    dsimp only [w, freeScalarCommConst]
    rw [inner_sub_right, jost_schroer_twoPoint_eq hm hW2 f g, jost_schroer_twoPoint_eq hm hW2 g f]
  have horth : ∀ ψ : F.domain, ⟪(ψ : H), F.Ω⟫_ℂ = 0 → ⟪(ψ : H), w⟫_ℂ = 0 := by
    intro ψ hψΩ
    let L : TestFn4D →L[ℂ] ℂ :=
      ⟨{ toFun := fun k => ⟪(ψ : H), (F.field 0 k (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ
         map_add' := fun k₁ k₂ => by rw [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
         map_smul' := fun c k => by rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]; rfl },
       F.field_weak_continuous 0 ψ (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩)⟩
    have hL_apply (k : TestFn4D) : L k = ⟪(ψ : H), (F.field 0 k (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := rfl
    let L1_hat : SchwartzConfig 1 →L[ℂ] ℂ :=
      L.comp ((schwartzCompCLE fin1MomEquiv).toContinuousLinearMap.comp
        (nPointMinkFourierPosCLE 1).symm.toContinuousLinearMap)
    let Af : SchwartzConfig 1 := nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm f)
    let AfPos : SchwartzConfig 1 := nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm (posFreqProj hm f))
    let G1 : (Fin 1 → Momentum) → ℂ := fun a => L (poincareTestAct (poincareTrans (a 0)) f)
    let G2 : (Fin 1 → Momentum) → ℂ := fun a =>
      ⟪(F.fieldAdj 0 (conjTestFn g) ψ : H), F.U (poincareTrans (a 0)) (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ
    let G : (Fin 1 → Momentum) → ℂ := fun a => G1 a - G2 a
    have hG1_mod (a : Fin 1 → Momentum) : G1 a = L1_hat (modulateSchwartz Af a) := by
      change L (poincareTestAct (poincareTrans (a 0)) f) =
        L (schwartzCompCLE fin1MomEquiv ((nPointMinkFourierPosCLE 1).symm (modulateSchwartz Af a)))
      rw [minkF1_modulate1 f a]; congr 1
    have hG1_pos (a : Fin 1 → Momentum) : G1 a = L1_hat (modulateSchwartz AfPos a) := by
      dsimp only [G1]; rw [hL_apply]
      rw [jost_schroer_freq_split hm hHerm hloc hW2 (poincareTestAct (poincareTrans (a 0)) f),
        Submodule.coe_add, inner_add_right,
        jost_schroer_negFreq_on_oneParticle hm hHerm hloc hW2 huniq, inner_smul_right, hψΩ,
        mul_zero, add_zero, posFreqProj_poincareTrans hm (a 0) f]
      change L (poincareTestAct (poincareTrans (a 0)) (posFreqProj hm f)) =
        L (schwartzCompCLE fin1MomEquiv ((nPointMinkFourierPosCLE 1).symm (modulateSchwartz AfPos a)))
      rw [minkF1_modulate1 (posFreqProj hm f) a]; congr 1
    have hG2_eq (a : Fin 1 → Momentum) :
        G2 a = ⟪(ψ : H), (F.field 0 g (F.field 0 (poincareTestAct (poincareTrans (a 0)) f)
          ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := by
      have hcov : F.U (poincareTrans (a 0)) (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H) =
          (F.field 0 (poincareTestAct (poincareTrans (a 0)) f) ⟨F.Ω, F.Ω_mem_domain⟩ : H) := by
        rw [F.poincare_covariant (poincareTrans (a 0)) 0 f]
        have hrot : scalarSpinorRep.toRealRep (poincareTrans (a 0)).rot⁻¹ 0 0 = 1 := rfl
        have hΩ : (⟨F.U (poincareTrans (a 0)) F.Ω,
            F.domain_poincare_inv (poincareTrans (a 0)) F.Ω_mem_domain⟩ : F.domain) =
            ⟨F.Ω, F.Ω_mem_domain⟩ := Subtype.ext (F.Ω_inv (poincareTrans (a 0)))
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrot, one_smul]
        rw [hΩ]
      dsimp only [G2]; rw [hcov, ← inner_conj_symm (ψ : H), F.field_adj_inner 0 g, inner_conj_symm]
    have hG1_cont : Continuous G1 := by
      rw [show G1 = fun a => L1_hat (modulateSchwartz Af a) from funext hG1_mod]
      exact continuous_apply_modulateSchwartz L1_hat Af
    have hG2_cont : Continuous G2 :=
      continuous_const.inner ((F.U_trans_cont _).comp (continuous_apply 0))
    have hG_cont : Continuous G := hG1_cont.sub hG2_cont
    obtain ⟨C1, N1, hC1_nn, hC1_bd⟩ := apply_modulate_poly_bound L1_hat Af
    let C2 : ℝ := ‖(F.fieldAdj 0 (conjTestFn g) ψ : H)‖ * ‖(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖
    have hG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ a : Fin 1 → Momentum, ‖G a‖ ≤ C * (1 + ‖a‖) ^ deg := by
      refine ⟨C1 + C2, by positivity, N1, fun a => ?_⟩
      have h2 : ‖G2 a‖ ≤ C2 :=
        (norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])
      have hpow1 : (1 : ℝ) ≤ (1 + ‖a‖) ^ N1 := one_le_pow₀ (by linarith [norm_nonneg a])
      calc ‖G a‖ ≤ ‖G1 a‖ + ‖G2 a‖ := norm_sub_le _ _
        _ ≤ C1 * (1 + ‖a‖) ^ N1 + C2 := add_le_add (by rw [hG1_mod a]; exact hC1_bd a) h2
        _ ≤ (C1 + C2) * (1 + ‖a‖) ^ N1 := by nlinarith [show (0 : ℝ) ≤ C2 by positivity]
    have hsupp : HasForwardConeFourierSupport 1 (integralTemperedDist G hG_cont hG_bd) := by
      refine hasForwardConeFourierSupport_of_coordConeVanishing fun k η hη => ?_
      rw [Fin.eq_zero k] at hη
      rw [integralTemperedDist_apply]
      set φ : SchwartzConfig 1 := (nPointMinkFourierPosCLE 1).symm η
      have hG1_int : Integrable (fun a : Fin 1 → Momentum => φ a * G1 a) volume := by
        have h1 : Integrable (fun a : Fin 1 → Momentum =>
            (C1 * (2 : ℝ) ^ N1) * (‖φ a‖ + ‖a‖ ^ N1 * ‖φ a‖)) volume :=
          ((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ N1)).const_mul _
        refine h1.mono' (φ.continuous.mul hG1_cont).aestronglyMeasurable (ae_of_all _ fun a => ?_)
        rw [norm_mul, hG1_mod a]
        have h2 : (1 + ‖a‖) ^ N1 ≤ (2 : ℝ) ^ N1 * (1 + ‖a‖ ^ N1) := by
          rcases le_total 1 ‖a‖ with h | h
          · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖a‖ ≤ 2 * ‖a‖) N1).trans_eq (mul_pow 2 _ N1)
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N1]
          · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖a‖ ≤ 2) N1
            nlinarith [pow_nonneg (norm_nonneg a) N1, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N1]
        calc ‖φ a‖ * ‖L1_hat (modulateSchwartz Af a)‖
            ≤ ‖φ a‖ * (C1 * (1 + ‖a‖) ^ N1) := mul_le_mul_of_nonneg_left (hC1_bd a) (norm_nonneg _)
          _ ≤ ‖φ a‖ * (C1 * ((2 : ℝ) ^ N1 * (1 + ‖a‖ ^ N1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC1_nn) (norm_nonneg _)
          _ = _ := by ring
      have hG2_int : Integrable (fun a : Fin 1 → Momentum => φ a * G2 a) volume :=
        ((schwartz_config_integrable φ).norm.mul_const C2).mono'
          (φ.continuous.mul hG2_cont).aestronglyMeasurable (ae_of_all _ fun a => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map]))
              (norm_nonneg _))
      have hsub_eq : (fun a : Fin 1 → Momentum => φ a * G a) =
          fun a => φ a * G1 a - φ a * G2 a := funext fun a => mul_sub _ _ _
      rw [hsub_eq, integral_sub hG1_int hG2_int]
      have hI2 : ∫ a : Fin 1 → Momentum, φ a * G2 a = 0 := by
        let h1 : TestFn4D := schwartzCompCLE fin1MomEquiv φ
        have hvan_h1 : ∀ p ∈ Spacetime.WightmanTube.ClosedForwardCone, minkFourierPos h1 p = 0 := fun p hp => by
          rw [minkFourierPos_eq_fourier4D, ← minkF1_apply]
          have h1eq : minkF1 h1 p = η (fin1MomEquiv p) := by
            change nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm (schwartzCompCLE fin1MomEquiv φ))
                (fin1MomEquiv p) = _
            have hcc : schwartzCompCLE fin1MomEquiv.symm (schwartzCompCLE fin1MomEquiv φ) = φ := by
              ext x; simp [schwartzCompCLE_apply]
            rw [hcc, ContinuousLinearEquiv.apply_symm_apply]
          rw [h1eq]; exact hη (fin1MomEquiv p) hp
        have hcomp : ∫ a : Fin 1 → Momentum, φ a * G2 a =
            ∫ u : Momentum, h1 u * ⟪(F.fieldAdj 0 (conjTestFn g) ψ : H),
              F.U (poincareTrans u) (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
          rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
            (g := fun u => h1 u * ⟪(F.fieldAdj 0 (conjTestFn g) ψ : H),
              F.U (poincareTrans u) (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ)]
          refine integral_congr_ae (ae_of_all _ fun a => ?_)
          change φ a * _ = φ (fin1MomEquiv ((MeasurableEquiv.funUnique (Fin 1) Momentum) a)) * _
          rw [show (MeasurableEquiv.funUnique (Fin 1) Momentum) a = a 0 from rfl,
            show fin1MomEquiv (a 0) = a by funext i; rw [Fin.eq_zero i]; rfl]
        rw [hcomp]
        exact snag_integral_inner_eq_zero F.U F.U_trans_cont F.spectral_condition _ _ hvan_h1
      have hI1 : ∫ a : Fin 1 → Momentum, φ a * G1 a = 0 := by
        simp_rw [hG1_pos]
        rw [integral_schwartz_mul_apply_modulateSchwartz L1_hat AfPos φ,
          ContinuousLinearEquiv.apply_symm_apply]
        let η1 : TestFn4D := schwartzCompCLE fin1MomEquiv η
        let M_η : TestFn4D →L[ℂ] TestFn4D :=
          (SchwartzMap.smulLeftCLM ℂ (⇑η1)).comp (SchwartzMap.smulLeftCLM ℂ (etaPos hm))
        have hL_eq : L1_hat (SchwartzMap.smulLeftCLM ℂ (⇑η) AfPos) = L (minkF1.symm (M_η (minkF1 f))) := by
          change L (schwartzCompCLE fin1MomEquiv ((nPointMinkFourierPosCLE 1).symm
            (SchwartzMap.smulLeftCLM ℂ (⇑η) AfPos))) = _
          congr 1; apply minkF1.injective; rw [ContinuousLinearEquiv.apply_symm_apply]; ext p
          have hcc : schwartzCompCLE fin1MomEquiv.symm (schwartzCompCLE fin1MomEquiv
              ((nPointMinkFourierPosCLE 1).symm (SchwartzMap.smulLeftCLM ℂ (⇑η) AfPos))) =
              (nPointMinkFourierPosCLE 1).symm (SchwartzMap.smulLeftCLM ℂ (⇑η) AfPos) := by
            ext x; simp [schwartzCompCLE_apply]
          change nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm _) (fin1MomEquiv p) = _
          rw [hcc, ContinuousLinearEquiv.apply_symm_apply,
            SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
          have hM : M_η (minkF1 f) p = η (fin1MomEquiv p) * (etaPos hm p * minkF1 f p) := by
            dsimp only [M_η]
            rw [ContinuousLinearMap.comp_apply,
              SchwartzMap.smulLeftCLM_apply_apply η1.hasTemperateGrowth,
              SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_etaPos hm), smul_eq_mul, smul_eq_mul]
            rfl
          rw [hM]; congr 1
          change minkF1 (posFreqProj hm f) p = _; exact minkF1_posFreqProj hm f p
        rw [hL_eq]
        have hcont : Continuous fun u : TestFn4D => L (minkF1.symm (M_η u)) :=
          L.continuous.comp (minkF1.symm.continuous.comp M_η.continuous)
        have hcomp_u : ∀ u : TestFn4D, HasCompactSupport (⇑u) → L (minkF1.symm (M_η u)) = 0 := by
          intro u hu
          let ζ : TestFn4D := M_η u
          have hζ_eq (p : Momentum) : ζ p = η (fin1MomEquiv p) * (etaPos hm p * u p) := by
            dsimp only [ζ, M_η]
            rw [ContinuousLinearMap.comp_apply,
              SchwartzMap.smulLeftCLM_apply_apply η1.hasTemperateGrowth,
              SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_etaPos hm), smul_eq_mul, smul_eq_mul]
            rfl
          have hζ_comp : HasCompactSupport (⇑ζ) :=
            HasCompactSupport.of_support_subset_isCompact hu.isCompact fun p hp =>
              subset_closure fun h0 => hp (by rw [hζ_eq p, h0, mul_zero, mul_zero])
          have hA_ne : ∀ p ∈ tsupport (⇑ζ), ((m ^ 2 - minkNormSq p : ℝ) : ℂ) ≠ 0 := by
            intro p hp
            have hp0 : m / 4 ≤ p 0 := by
              by_contra hlt; push Not at hlt
              have hev : ∀ q ∈ { q : Momentum | q 0 < m / 4 }, ζ q = 0 := fun q (hq : q 0 < m / 4) => by
                rw [hζ_eq q, etaPos_eq_zero hm hq.le]; simp
              exact (notMem_tsupport_iff_eventuallyEq.mpr
                (Filter.eventually_of_mem ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hlt) hev)) hp
            intro hzero
            have hsq : minkNormSq p = m ^ 2 := by
              have := Complex.ofReal_eq_zero.mp hzero; linarith
            have hopen_cone : IsOpen { q : Momentum | 0 < q 0 ∧ 0 < minkNormSq q } :=
              (isOpen_lt continuous_const (continuous_apply 0)).inter
                (isOpen_lt continuous_const contDiff_minkNormSq.continuous)
            have hp_in : p ∈ { q : Momentum | 0 < q 0 ∧ 0 < minkNormSq q } :=
              ⟨by linarith, by rw [hsq]; positivity⟩
            have hev : ∀ q ∈ { q : Momentum | 0 < q 0 ∧ 0 < minkNormSq q }, ζ q = 0 := fun q hq => by
              have hq_cone : q ∈ Spacetime.WightmanTube.ClosedForwardCone :=
                ⟨hq.1.le, by rw [minkowskiQuad, ← minkNormSq_eq]; exact hq.2.le⟩
              rw [hζ_eq q, hη (fin1MomEquiv q) hq_cone, zero_mul]
            exact (notMem_tsupport_iff_eventuallyEq.mpr
              (Filter.eventually_of_mem (hopen_cone.mem_nhds hp_in) hev)) hp
          have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => ((m ^ 2 - minkNormSq p : ℝ) : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_minkNormSq)
          let v_fn : TestFn4D := minkF1.symm (divCompactSchwartzOnSupport ζ hζ_comp _ hA_smooth hA_ne)
          have hkg_eq : minkF1.symm ζ = kgSchwartz m v_fn := by
            apply minkF1.injective; ext p
            rw [ContinuousLinearEquiv.apply_symm_apply, minkF1_kgSchwartz, ContinuousLinearEquiv.apply_symm_apply]
            exact (mul_divCompactSchwartzOnSupport ζ hζ_comp _ hA_smooth hA_ne p).symm
          change L (minkF1.symm ζ) = 0
          rw [hkg_eq, hL_apply, jost_schroer_kg_domain hm hHerm hloc hW2 v_fn]; simp
        exact congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hcont continuous_const hcomp_u)
          (minkF1 f)
      rw [hI1, hI2, sub_self]
    obtain ⟨Rf, hRf⟩ := hf_c.isCompact.isBounded.subset_closedBall (0 : Momentum)
    obtain ⟨Rg, hRg⟩ := hg_c.isCompact.isBounded.subset_closedBall (0 : Momentum)
    let R : ℝ := max (max Rf Rg) 0
    have hR_nn : 0 ≤ R := le_max_right _ _
    have hf_ball : Function.support (⇑f) ⊆ Metric.closedBall (0 : Momentum) R :=
      subset_closure.trans (hRf.trans (Metric.closedBall_subset_closedBall
        ((le_max_left Rf Rg).trans (le_max_left _ 0))))
    have hg_ball : Function.support (⇑g) ⊆ Metric.closedBall (0 : Momentum) R :=
      subset_closure.trans (hRg.trans (Metric.closedBall_subset_closedBall
        ((le_max_right Rf Rg).trans (le_max_left _ 0))))
    let U : Set (Fin 1 → Momentum) := { a | a 0 ∈ Metric.ball (![0, 4 * R + 3, 0, 0] : Momentum) 1 }
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_apply 0)
    have hU_ne : U.Nonempty := ⟨fun _ => ![0, 4 * R + 3, 0, 0], Metric.mem_ball_self one_pos⟩
    have hU_zero : ∀ a ∈ U, G a = 0 := by
      intro a ha
      change a 0 ∈ Metric.ball (![0, 4 * R + 3, 0, 0] : Momentum) 1 at ha
      have hsep : SpacelikeSeparated (poincareTestAct (poincareTrans (a 0)) f) g := by
        intro x y hx hy
        have hfx : ‖x - a 0‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hf_ball (by simpa [poincareTestAct_apply, poincareTrans, sl2Act_one] using hx)
        have hgy : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball hy
        rw [Metric.mem_ball, dist_eq_norm] at ha
        have hx0 : |x 0 - a 0 0| ≤ R := by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (x - a 0) 0).trans hfx
        have hx1 : |x 1 - a 0 1| ≤ R := by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (x - a 0) 1).trans hfx
        have hy0 : |y 0| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y 0).trans hgy
        have hy1 : |y 1| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y 1).trans hgy
        have ha0 : |a 0 0| < 1 := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (a 0 - ![0, 4 * R + 3, 0, 0]) 0).trans_lt ha
        have ha1 : |a 0 1 - (4 * R + 3)| < 1 := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (a 0 - ![0, 4 * R + 3, 0, 0]) 1).trans_lt ha
        rw [abs_le] at hx0 hx1 hy0 hy1; rw [abs_lt] at ha0 ha1
        have hdiff0 : |x 0 - y 0| < 2 * R + 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hdiff1 : 2 * R + 2 < x 1 - y 1 := by linarith
        have h0_lt : (x 0 - y 0) ^ 2 < (2 * R + 1) ^ 2 := by
          rw [← sq_abs (x 0 - y 0)]
          exact sq_lt_sq' (by linarith [abs_nonneg (x 0 - y 0)]) hdiff0
        have h1_gt : (2 * R + 2) ^ 2 < (x 1 - y 1) ^ 2 :=
          sq_lt_sq' (by linarith) hdiff1
        have hgap : (2 * R + 1) ^ 2 < (2 * R + 2) ^ 2 :=
          sq_lt_sq' (by linarith) (by linarith)
        change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
        linarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
      have hGa_eq : G a = ⟪(ψ : H), ((F.field 0 (poincareTestAct (poincareTrans (a 0)) f)
          (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) -
          F.field 0 g (F.field 0 (poincareTestAct (poincareTrans (a 0)) f) ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ := by
        change L (poincareTestAct (poincareTrans (a 0)) f) - G2 a = _
        rw [hL_apply, hG2_eq a, ← inner_sub_right]; rfl
      have hcomm : F.field 0 (poincareTestAct (poincareTrans (a 0)) f) (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) -
          F.field 0 g (F.field 0 (poincareTestAct (poincareTrans (a 0)) f) ⟨F.Ω, F.Ω_mem_domain⟩) = 0 :=
        hloc false false 0 0 (poincareTestAct (poincareTrans (a 0)) f) g hsep ⟨F.Ω, F.Ω_mem_domain⟩
      rw [hGa_eq, hcomm, ZeroMemClass.coe_zero, inner_zero_right]
    have hG0 : G 0 = 0 :=
      temperedDist_eq_zero_of_open_vanishing hG_cont hG_bd hsupp hU_open hU_ne hU_zero 0
    have h0_act : poincareTestAct (poincareTrans 0) f = f := by
      ext x; simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
    have hG0_eq : G 0 = ⟪(ψ : H), w⟫_ℂ := by
      change L (poincareTestAct (poincareTrans 0) f) - G2 0 = _
      rw [hL_apply, hG2_eq 0, Pi.zero_apply, h0_act, ← inner_sub_right]
    exact hG0_eq.symm.trans hG0
  refine sub_eq_zero.mp (eq_zero_of_inner_domain_eq_zero F fun ψ => ?_)
  let ψ_perp : F.domain := ψ - ⟪F.Ω, (ψ : H)⟫_ℂ • ⟨F.Ω, F.Ω_mem_domain⟩
  have hperp_Ω : ⟪(ψ_perp : H), F.Ω⟫_ℂ = 0 := by
    change ⟪(ψ : H) - ⟪F.Ω, (ψ : H)⟫_ℂ • F.Ω, F.Ω⟫_ℂ = 0
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, F.Ω_norm, inner_conj_symm]
    simp
  have h1 : ⟪(ψ : H), w - freeScalarCommConst hm f g • F.Ω⟫_ℂ = ⟪(ψ_perp : H), w⟫_ℂ := by
    change _ = ⟪(ψ : H) - ⟪F.Ω, (ψ : H)⟫_ℂ • F.Ω, w⟫_ℂ
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hw_inner,
      inner_conj_symm (ψ : H) F.Ω, mul_comm]
  rw [h1]; exact horth ψ_perp hperp_Ω

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
