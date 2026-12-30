/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellMoments
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellOS

/-!
# Zero-Mode Sign-Conditioned Double-Well Measures `μ_+`, `μ_-` and Exact Symmetries

Constructs the finite-volume continuum double-well `φ⁴₂` probability measures conditioned on the
sign of the spatial-average (zero-mode) field `ω (0, 0)`:
`dwMeasurePlus := 2 • (dwMeasure ...).restrict {ω | 0 < ω (0, 0)}` and
`dwMeasureMinus := 2 • (dwMeasure ...).restrict {ω | ω (0, 0) < 0}` (and their `doubleWellMeasure`
specializations `doubleWellMeasurePlus` / `doubleWellMeasureMinus`).
Note: these are explicitly defined as sign-conditioned measures on positive/negative average field
(and subsequential limits thereof in downstream modules); extremality (purity) as infinite-volume
Gibbs states is not claimed.

Proves:
1. `dwMeasure_zeroMode_eq_zero`: `dwMeasure ... {ω | ω (0, 0) = 0} = 0` (continuous Gaussian marginal).
2. `IsProbabilityMeasure`, `dwMeasurePlus ≤ 2 • dwMeasure`, `dwMeasure = ½ dwMeasurePlus + ½ dwMeasureMinus`,
   and exact `ℤ₂` flip duality `MeasurePreserving gffNeg dwMeasurePlus dwMeasureMinus`.
3. Exact Euclidean symmetries (`gffTranslate a` for ALL `a ∈ ℝ × ℝ`, `gffTimeReflect`, `gffSwap`)
   of both `dwMeasurePlus` and `dwMeasureMinus`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Zero-Mode Conditioning Sets and Sign-Conditioned Measures -/

def zeroModePosSet : Set GFFSample := {ω | 0 < ω (0, 0)}
def zeroModeNegSet : Set GFFSample := {ω | ω (0, 0) < 0}

theorem measurableSet_zeroModePosSet : MeasurableSet zeroModePosSet :=
  measurableSet_lt measurable_const (measurable_pi_apply (0, 0))

theorem measurableSet_zeroModeNegSet : MeasurableSet zeroModeNegSet :=
  measurableSet_lt (measurable_pi_apply (0, 0)) measurable_const

/-- Pure `+`-phase conditioned measure `2 • μ.restrict {ω | 0 < ω (0, 0)}`. -/
def dwMeasurePlus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (b c : ℝ) : Measure GFFSample :=
  (2 : ℝ≥0∞) • (dwMeasure m hm lam hlam b c).restrict zeroModePosSet

/-- Pure `-`-phase conditioned measure `2 • μ.restrict {ω | ω (0, 0) < 0}`. -/
def dwMeasureMinus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (b c : ℝ) : Measure GFFSample :=
  (2 : ℝ≥0∞) • (dwMeasure m hm lam hlam b c).restrict zeroModeNegSet

/-- Pure `+`-phase continuum double-well `φ⁴₂` measure on `T²_L`. -/
def doubleWellMeasurePlus (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) : Measure GFFSample :=
  dwMeasurePlus (torusMass L m) (torusMass_pos hL hm) (torusCoupling L lam)
    (by unfold torusCoupling; positivity)
    (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)

/-- Pure `-`-phase continuum double-well `φ⁴₂` measure on `T²_L`. -/
def doubleWellMeasureMinus (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) : Measure GFFSample :=
  dwMeasureMinus (torusMass L m) (torusMass_pos hL hm) (torusCoupling L lam)
    (by unfold torusCoupling; positivity)
    (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)

theorem gffTranslate_zeroMode (a : ℝ × ℝ) (ω : GFFSample) :
    gffTranslate a ω (0, 0) = ω (0, 0) := by
  have h0 : ¬ isPosMode2D (0, 0) := by simp [isPosMode2D]
  have hneg : -(0, 0) = ((0 : ℤ), (0 : ℤ)) := by simp
  simp [gffTranslate, h0, hneg]

theorem gffTimeReflect_zeroMode (ω : GFFSample) :
    gffTimeReflect ω (0, 0) = ω (0, 0) := by
  simp [gffTimeReflect, modeTimeSign, modeTimeFlip]

theorem gffSwap_zeroMode (ω : GFFSample) :
    gffSwap ω (0, 0) = ω (0, 0) := by
  simp [gffSwap, modeSwap, modeSwapSign, isPosMode2D]

theorem gffNeg_zeroMode (ω : GFFSample) :
    gffNeg ω (0, 0) = -ω (0, 0) := rfl

theorem dwMeasure_zeroMode_eq_zero {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    dwMeasure m hm lam hlam b c {ω | ω (0, 0) = 0} = 0 := by
  have hmap : (gffMeasure m hm).map (fun ω : GFFSample => ω (0, 0)) =
      gaussianReal 0 (gffModeVar m hm (0, 0)) := by
    simpa [gffMeasure] using Measure.infinitePi_map_eval (μ := fun k => gaussianReal 0 (gffModeVar m hm k)) (0, 0)
  have hvar_ne : gffModeVar m hm (0, 0) ≠ 0 := by
    intro h0
    have hpos : 0 < (gffEig m (0, 0))⁻¹ := inv_pos.mpr (gffEig_pos hm (0, 0))
    have hval : (gffEig m (0, 0))⁻¹ = 0 := congrArg NNReal.toReal h0
    linarith
  have hgff0 : gffMeasure m hm {ω | ω (0, 0) = 0} = 0 := by
    have h1 : gffMeasure m hm ((fun ω : GFFSample => ω (0, 0)) ⁻¹' {(0 : ℝ)}) =
        ((gffMeasure m hm).map (fun ω : GFFSample => ω (0, 0))) {(0 : ℝ)} :=
      (Measure.map_apply (measurable_pi_apply (0, 0)) (measurableSet_singleton 0)).symm
    have hset : {ω : GFFSample | ω (0, 0) = 0} = (fun ω : GFFSample => ω (0, 0)) ⁻¹' {(0 : ℝ)} := rfl
    rw [hset, h1, hmap, gaussianReal_of_var_ne_zero 0 hvar_ne, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hae : ∀ᵐ ω ∂gffMeasure m hm, ω (0, 0) ≠ 0 := by
    rwa [ae_iff, show {ω : GFFSample | ¬ ω (0, 0) ≠ 0} = {ω | ω (0, 0) = 0} by ext; simp]
  have hae_dw := ae_dw_of_ae_gff hm hlam (b := b) (c := c) hae
  rw [ae_iff, show {ω : GFFSample | ¬ ω (0, 0) ≠ 0} = {ω | ω (0, 0) = 0} by ext; simp] at hae_dw
  exact hae_dw

theorem dwMeasure_zeroModePosSet_eq_half {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    dwMeasure m hm lam hlam b c zeroModePosSet = 1 / 2 := by
  let μ := dwMeasure m hm lam hlam b c
  have hmp := measurePreserving_gffNeg_dw m hm hlam b c
  have hpre : gffNeg ⁻¹' zeroModePosSet = zeroModeNegSet := by
    ext ω; simp [zeroModePosSet, zeroModeNegSet, gffNeg]
  have heq : μ zeroModeNegSet = μ zeroModePosSet := by
    rw [← hpre, hmp.measure_preimage measurableSet_zeroModePosSet.nullMeasurableSet]
  have hunion : zeroModePosSet ∪ zeroModeNegSet ∪ {ω : GFFSample | ω (0, 0) = 0} = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy (ω (0, 0)) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint zeroModePosSet zeroModeNegSet := Set.disjoint_left.mpr fun ω h1 h2 => by
    change 0 < ω (0, 0) at h1; change ω (0, 0) < 0 at h2; linarith
  have hdisj2 : Disjoint (zeroModePosSet ∪ zeroModeNegSet) {ω : GFFSample | ω (0, 0) = 0} :=
    Set.disjoint_left.mpr fun ω h1 h2 => by
      change ω (0, 0) = 0 at h2
      rcases h1 with h | h
      · change 0 < ω (0, 0) at h; linarith
      · change ω (0, 0) < 0 at h; linarith
  have hsum : μ zeroModePosSet + μ zeroModeNegSet = 1 := by
    have h1 : μ (zeroModePosSet ∪ zeroModeNegSet ∪ {ω | ω (0, 0) = 0}) = 1 := by rw [hunion, measure_univ]
    rw [measure_union hdisj2 (measurableSet_eq_fun (measurable_pi_apply (0, 0)) measurable_const),
      measure_union hdisj1 measurableSet_zeroModeNegSet, dwMeasure_zeroMode_eq_zero hm hlam b c, add_zero] at h1
    exact h1
  rw [heq] at hsum
  have h2 : (2 : ℝ≥0∞) * μ zeroModePosSet = 1 := by rw [two_mul]; exact hsum
  calc μ zeroModePosSet = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * μ zeroModePosSet) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 1 / 2 := by rw [h2, mul_one, one_div]

theorem dwMeasure_zeroModeNegSet_eq_half {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    dwMeasure m hm lam hlam b c zeroModeNegSet = 1 / 2 := by
  have hmp := measurePreserving_gffNeg_dw m hm hlam b c
  have hpre : gffNeg ⁻¹' zeroModePosSet = zeroModeNegSet := by
    ext ω; simp [zeroModePosSet, zeroModeNegSet, gffNeg]
  rw [← hpre, hmp.measure_preimage measurableSet_zeroModePosSet.nullMeasurableSet]
  exact dwMeasure_zeroModePosSet_eq_half hm hlam b c

instance instIsProbabilityMeasure_dwMeasurePlus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    IsProbabilityMeasure (dwMeasurePlus m hm lam hlam b c) :=
  ⟨by unfold dwMeasurePlus; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        dwMeasure_zeroModePosSet_eq_half hm hlam b c, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

instance instIsProbabilityMeasure_dwMeasureMinus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    IsProbabilityMeasure (dwMeasureMinus m hm lam hlam b c) :=
  ⟨by unfold dwMeasureMinus; rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        dwMeasure_zeroModeNegSet_eq_half hm hlam b c, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

instance instIsProbabilityMeasure_doubleWellMeasurePlus (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) : IsProbabilityMeasure (doubleWellMeasurePlus L hL m hm lam hlam σ) := by
  unfold doubleWellMeasurePlus; infer_instance

instance instIsProbabilityMeasure_doubleWellMeasureMinus (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) : IsProbabilityMeasure (doubleWellMeasureMinus L hL m hm lam hlam σ) := by
  unfold doubleWellMeasureMinus; infer_instance

theorem dwMeasurePlus_le_two_smul {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    dwMeasurePlus m hm lam hlam b c ≤ (2 : ℝ≥0∞) • dwMeasure m hm lam hlam b c :=
  Measure.le_intro fun s _ _ => by
    unfold dwMeasurePlus; rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

theorem dwMeasureMinus_le_two_smul {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    dwMeasureMinus m hm lam hlam b c ≤ (2 : ℝ≥0∞) • dwMeasure m hm lam hlam b c :=
  Measure.le_intro fun s _ _ => by
    unfold dwMeasureMinus; rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

theorem doubleWellMeasurePlus_le_two_smul (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) :
    doubleWellMeasurePlus L hL m hm lam hlam σ ≤ (2 : ℝ≥0∞) • doubleWellMeasure L hL m hm lam hlam σ :=
  dwMeasurePlus_le_two_smul _ _ _ _

theorem doubleWellMeasureMinus_le_two_smul (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) :
    doubleWellMeasureMinus L hL m hm lam hlam σ ≤ (2 : ℝ≥0∞) • doubleWellMeasure L hL m hm lam hlam σ :=
  dwMeasureMinus_le_two_smul _ _ _ _

theorem integral_dwMeasure_eq_half_plus_minus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {F : GFFSample → ℝ} (hF : Integrable F (dwMeasure m hm lam hlam b c)) :
    ∫ ω, F ω ∂dwMeasure m hm lam hlam b c =
      (1 / 2 : ℝ) * ∫ ω, F ω ∂dwMeasurePlus m hm lam hlam b c +
      (1 / 2 : ℝ) * ∫ ω, F ω ∂dwMeasureMinus m hm lam hlam b c := by
  let μ := dwMeasure m hm lam hlam b c
  have h1 : ∫ ω, F ω ∂dwMeasurePlus m hm lam hlam b c = 2 * ∫ ω in zeroModePosSet, F ω ∂μ := by
    unfold dwMeasurePlus; rw [integral_smul_measure]; simp [μ]
  have h2 : ∫ ω, F ω ∂dwMeasureMinus m hm lam hlam b c = 2 * ∫ ω in zeroModeNegSet, F ω ∂μ := by
    unfold dwMeasureMinus; rw [integral_smul_measure]; simp [μ]
  rw [h1, h2]
  have hdisj : Disjoint zeroModePosSet zeroModeNegSet := Set.disjoint_left.mpr fun ω ha hb => by
    change 0 < ω (0, 0) at ha; change ω (0, 0) < 0 at hb; linarith
  have hun : (zeroModePosSet ∪ zeroModeNegSet : Set GFFSample) =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ]
    have hcomp : (zeroModePosSet ∪ zeroModeNegSet)ᶜ = {ω : GFFSample | ω (0, 0) = 0} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_union]
      constructor
      · intro h; push Not at h; change ¬ 0 < ω (0, 0) ∧ ¬ ω (0, 0) < 0 at h; change ω (0, 0) = 0; linarith
      · intro h; change ω (0, 0) = 0 at h; rintro (ha | hb)
        · change 0 < ω (0, 0) at ha; linarith
        · change ω (0, 0) < 0 at hb; linarith
    rw [hcomp]; exact dwMeasure_zeroMode_eq_zero hm hlam b c
  have hadd := setIntegral_union hdisj measurableSet_zeroModeNegSet hF.integrableOn hF.integrableOn
  rw [setIntegral_congr_set hun, setIntegral_univ] at hadd
  change ∫ ω, F ω ∂μ = _; linarith

/-! ### 2. Exact `ℤ₂` Flip Duality and Euclidean Symmetries of `dwMeasurePlus` / `dwMeasureMinus` -/

private lemma measurePreserving_restrict_smul {μ : Measure GFFSample} {T : GFFSample ≃ᵐ GFFSample}
    (hT : MeasurePreserving T μ μ) {S₁ S₂ : Set GFFSample} (hS₂ : MeasurableSet S₂)
    (hpre : T ⁻¹' S₂ = S₁) :
    MeasurePreserving T ((2 : ℝ≥0∞) • μ.restrict S₁) ((2 : ℝ≥0∞) • μ.restrict S₂) := by
  refine ⟨T.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply T.measurable hA, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hA.preimage T.measurable), Measure.restrict_apply hA, ← hpre,
    ← Set.preimage_inter, hT.measure_preimage (hA.inter hS₂).nullMeasurableSet]

theorem measurePreserving_gffNeg_dwPlus_dwMinus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffNeg (dwMeasurePlus m hm lam hlam b c) (dwMeasureMinus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffNegEquiv) (measurePreserving_gffNeg_dw m hm hlam b c)
    measurableSet_zeroModeNegSet
    (by ext ω; simp [gffNegEquiv, gffNeg, zeroModePosSet, zeroModeNegSet])

theorem measurePreserving_gffNeg_dwMinus_dwPlus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffNeg (dwMeasureMinus m hm lam hlam b c) (dwMeasurePlus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffNegEquiv) (measurePreserving_gffNeg_dw m hm hlam b c)
    measurableSet_zeroModePosSet
    (by ext ω; simp [gffNegEquiv, gffNeg, zeroModePosSet, zeroModeNegSet])

theorem measurePreserving_gffTranslate_dwPlus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) (a : ℝ × ℝ) :
    MeasurePreserving (gffTranslate a) (dwMeasurePlus m hm lam hlam b c) (dwMeasurePlus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffTranslateEquiv a) (measurePreserving_gffTranslate_dw m hm hlam b c a)
    measurableSet_zeroModePosSet
    (by ext ω; change 0 < gffTranslate a ω (0, 0) ↔ 0 < ω (0, 0); rw [gffTranslate_zeroMode])

theorem measurePreserving_gffTranslate_dwMinus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) (a : ℝ × ℝ) :
    MeasurePreserving (gffTranslate a) (dwMeasureMinus m hm lam hlam b c) (dwMeasureMinus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffTranslateEquiv a) (measurePreserving_gffTranslate_dw m hm hlam b c a)
    measurableSet_zeroModeNegSet
    (by ext ω; change gffTranslate a ω (0, 0) < 0 ↔ ω (0, 0) < 0; rw [gffTranslate_zeroMode])

theorem measurePreserving_gffTimeReflect_dwPlus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffTimeReflect (dwMeasurePlus m hm lam hlam b c) (dwMeasurePlus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffTimeReflectEquiv) (measurePreserving_gffTimeReflect_dw m hm hlam b c)
    measurableSet_zeroModePosSet
    (by ext ω; change 0 < gffTimeReflect ω (0, 0) ↔ 0 < ω (0, 0); rw [gffTimeReflect_zeroMode])

theorem measurePreserving_gffTimeReflect_dwMinus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffTimeReflect (dwMeasureMinus m hm lam hlam b c) (dwMeasureMinus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffTimeReflectEquiv) (measurePreserving_gffTimeReflect_dw m hm hlam b c)
    measurableSet_zeroModeNegSet
    (by ext ω; change gffTimeReflect ω (0, 0) < 0 ↔ ω (0, 0) < 0; rw [gffTimeReflect_zeroMode])

theorem measurePreserving_gffSwap_dwPlus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffSwap (dwMeasurePlus m hm lam hlam b c) (dwMeasurePlus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffSwapEquiv) (measurePreserving_gffSwap_dw m hm hlam b c)
    measurableSet_zeroModePosSet
    (by ext ω; change 0 < gffSwap ω (0, 0) ↔ 0 < ω (0, 0); rw [gffSwap_zeroMode])

theorem measurePreserving_gffSwap_dwMinus {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffSwap (dwMeasureMinus m hm lam hlam b c) (dwMeasureMinus m hm lam hlam b c) :=
  measurePreserving_restrict_smul (T := gffSwapEquiv) (measurePreserving_gffSwap_dw m hm hlam b c)
    measurableSet_zeroModeNegSet
    (by ext ω; change gffSwap ω (0, 0) < 0 ↔ ω (0, 0) < 0; rw [gffSwap_zeroMode])

lemma phiTorusFn_comp_gffNeg_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) :
    (fun ω => phiTorusFn k hm f (gffNeg ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => -phiTorusFn k hm f ω := by
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hbd_f : ∀ y ∈ unitSquare, |cL * torusEmbed (2 ^ k) f.toFun y| ≤ cL * f.supNorm := fun y _ => by
    rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL
  have hbd_neg : ∀ y ∈ unitSquare, |-1 * (cL * torusEmbed (2 ^ k) f.toFun y)| ≤ cL * f.supNorm := fun y hy => by
    rw [abs_mul, abs_neg, abs_one, one_mul]; exact hbd_f y hy
  have hcomp := wickSmearedLimit_comp_mp hLm le_rfl gffNegEquiv (measurePreserving_gffNeg _ hLm)
    ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL)
    (((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL).const_mul (-1))
    (mul_nonneg hcL f.supNorm_nonneg) (mul_nonneg hcL f.supNorm_nonneg) hbd_f hbd_neg
    (fun K ω => by
      change wickSmeared _ K 1 _ (gffNeg ω) = _
      rw [wickSmeared_neg_one]; unfold wickSmeared; rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by simp only [wickPoly_one]; ring)
  have hcm := wickSmearedLimit_const_mul hLm le_rfl (-1)
    ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg) hbd_f
  have hcm' : wickSmearedLimit _ hLm le_rfl (((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL).const_mul (-1))
      (mul_nonneg hcL f.supNorm_nonneg) hbd_neg = (-1 : ℝ) • wickSmearedLimit _ hLm le_rfl
        ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg) hbd_f := by
    simpa only [abs_neg, abs_one, one_mul] using hcm
  filter_upwards [(measurePreserving_gffNeg _ hLm).quasiMeasurePreserving.ae
      (phiSmeared_ae_eq _ hLm ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg) hbd_f),
    hcomp, phiSmeared_ae_eq _ hLm ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg) hbd_f,
    Lp.coeFn_smul (-1 : ℝ) (wickSmearedLimit _ hLm le_rfl ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL)
      (mul_nonneg hcL f.supNorm_nonneg) hbd_f)] with ω a1 a2 a3 a4
  unfold phiTorusFn phiTorus; rw [a1]
  have a2' : (wickSmearedLimit _ hLm le_rfl ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL)
      (mul_nonneg hcL f.supNorm_nonneg) hbd_f : GFFSample → ℝ) (gffNeg ω) =
      (wickSmearedLimit _ hLm le_rfl (((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL).const_mul (-1))
      (mul_nonneg hcL f.supNorm_nonneg) hbd_neg : GFFSample → ℝ) ω := a2
  rw [a2', hcm', a4, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← a3]

end

end SymmetryPhysics.QFT2D.Phi42D
