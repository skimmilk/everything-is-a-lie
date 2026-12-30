/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellAction

/-!
# Continuum Double-Well `φ⁴₂` Probability Measure and Exact `ℤ₂` / Torus Symmetries

Constructs the normalized continuum double-well `φ⁴₂` probability measures `dwMeasure` and
`doubleWellMeasure` on periodic tori `T²_L` (`V_σ(φ) = λ ∫_{T²_L} :(φ² - σ²)²: dx`), proves
UV-cutoff convergence `tendsto_integral_dwMeasureCutoff`, and establishes exact invariance under:

1. **Global `ℤ₂` spin flip `φ ↦ -φ` (`gffNeg`, `measurePreserving_gffNeg_dw`)**;
2. **Periodic translations (`measurePreserving_gffTranslate_dw`)**;
3. **Time reflection (`measurePreserving_gffTimeReflect_dw`)**;
4. **Coordinate swap (`measurePreserving_gffSwap_dw`)**.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Double-Well Partition Function, Probability Measure, and UV Convergence -/

/-- Double-well partition function `Z(m, lam, b, c) = ∫ exp (-dwAction) dμ_GFF`. -/
def dwPartition (m : ℝ) (hm : 0 < m) (lam b c : ℝ) : ℝ :=
  ∫ ω, Real.exp (-dwAction m hm lam b c ω) ∂gffMeasure m hm

/-- UV-cutoff double-well partition function `Z_N(m, lam, b, c) = ∫ exp (-dwActionCutoff N) dμ_GFF`. -/
def dwPartitionCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam b c : ℝ) : ℝ :=
  ∫ ω, Real.exp (-dwActionCutoff m N lam b c ω) ∂gffMeasure m hm

theorem dwPartition_pos (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    0 < dwPartition m hm lam b c := by
  have hint : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwAction m hm hlam b c zero_le_one).1
  rw [dwPartition, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsup : Function.support (fun ω => Real.exp (-dwAction m hm lam b c ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

theorem dwPartitionCutoff_pos (m : ℝ) (hm : 0 < m) (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    0 < dwPartitionCutoff m hm N lam b c := by
  have hint : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c zero_le_one).1
  rw [dwPartitionCutoff, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsup : Function.support (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

/-- Continuum double-well probability measure `dμ = Z⁻¹ exp (-dwAction) dμ_GFF`. -/
def dwMeasure (m : ℝ) (hm : 0 < m) (lam : ℝ) (_hlam : 0 < lam) (b c : ℝ) : Measure GFFSample :=
  (ENNReal.ofReal (dwPartition m hm lam b c)⁻¹) •
    (gffMeasure m hm).withDensity (fun ω => ENNReal.ofReal (Real.exp (-dwAction m hm lam b c ω)))

/-- UV-cutoff double-well probability measure `dμ_N = Z_N⁻¹ exp (-dwActionCutoff N) dμ_GFF`. -/
def dwMeasureCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam : ℝ) (_hlam : 0 < lam) (b c : ℝ) : Measure GFFSample :=
  (ENNReal.ofReal (dwPartitionCutoff m hm N lam b c)⁻¹) •
    (gffMeasure m hm).withDensity (fun ω => ENNReal.ofReal (Real.exp (-dwActionCutoff m N lam b c ω)))

instance instIsProbabilityMeasure_dwMeasure (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (b c : ℝ) :
    IsProbabilityMeasure (dwMeasure m hm lam hlam b c) := by
  constructor
  have hint : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwAction m hm hlam b c zero_le_one).1
  rw [dwMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := dwPartition_pos m hm hlam b c
  rw [← dwPartition, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

instance instIsProbabilityMeasure_dwMeasureCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (b c : ℝ) :
    IsProbabilityMeasure (dwMeasureCutoff m hm N lam hlam b c) := by
  constructor
  have hint : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c zero_le_one).1
  rw [dwMeasureCutoff, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := dwPartitionCutoff_pos m hm N hlam b c
  rw [← dwPartitionCutoff, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem ae_dw_of_ae_gff {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) {b c : ℝ}
    {p : GFFSample → Prop} (hp : ∀ᵐ ω ∂gffMeasure m hm, p ω) :
    ∀ᵐ ω ∂dwMeasure m hm lam hlam b c, p ω := by
  have hac : dwMeasure m hm lam hlam b c ≪ gffMeasure m hm := by
    unfold dwMeasure; exact (withDensity_absolutelyContinuous _ _).smul_left _
  exact Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac) hp

theorem integral_dwMeasure_eq (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂dwMeasure m hm lam hlam b c =
      (dwPartition m hm lam b c)⁻¹ *
        ∫ ω, Real.exp (-dwAction m hm lam b c ω) * F ω ∂gffMeasure m hm := by
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-dwAction m hm lam b c ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg)
  rw [dwMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (dwPartition_pos m hm hlam b c).le),
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])

theorem integral_dwMeasureCutoff_eq (m : ℝ) (hm : 0 < m) (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂dwMeasureCutoff m hm N lam hlam b c =
      (dwPartitionCutoff m hm N lam b c)⁻¹ *
        ∫ ω, Real.exp (-dwActionCutoff m N lam b c ω) * F ω ∂gffMeasure m hm := by
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-dwActionCutoff m N lam b c ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m N lam b c).neg)
  rw [dwMeasureCutoff, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (dwPartitionCutoff_pos m hm N hlam b c).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])

/-- Adding a deterministic constant `c` to the action does not change `dwMeasure`. -/
theorem dwMeasure_const_indep (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c₁ c₂ : ℝ) :
    dwMeasure m hm lam hlam b c₁ = dwMeasure m hm lam hlam b c₂ := by
  have hZ : dwPartition m hm lam b c₁ = Real.exp (c₂ - c₁) * dwPartition m hm lam b c₂ := by
    unfold dwPartition; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only [dwAction]; rw [← Real.exp_add]; congr 1; ring)
  ext s hs
  rw [dwMeasure, dwMeasure, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    smul_eq_mul, smul_eq_mul, hZ, mul_inv, mul_comm (Real.exp (c₂ - c₁))⁻¹,
    ENNReal.ofReal_mul (inv_nonneg.mpr (dwPartition_pos m hm hlam b c₂).le), mul_assoc]
  congr 1
  rw [← lintegral_const_mul (ENNReal.ofReal (Real.exp (c₂ - c₁))⁻¹)
    (f := fun ω => ENNReal.ofReal (Real.exp (-dwAction m hm lam b c₁ ω)))
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c₁).neg))]
  refine setLIntegral_congr_fun hs fun ω _ => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg, ← Real.exp_add]
  congr 2; dsimp only [dwAction]; ring

theorem tendsto_dwPartitionCutoff (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    Tendsto (fun N => dwPartitionCutoff m hm N lam b c) atTop (nhds (dwPartition m hm lam b c)) := by
  have hL1 := tendsto_integral_abs_exp_neg_dwAction_sub_pow m hm hlam b c 1 le_rfl
  simp_rw [pow_one] at hL1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1 ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  have hiN : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c zero_le_one).1
  have hiL : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω)) (gffMeasure m hm) := by
    simpa using (integrable_exp_neg_dwAction m hm hlam b c zero_le_one).1
  rw [Real.dist_eq, dwPartitionCutoff, dwPartition, ← integral_sub hiN hiL]
  exact abs_integral_le_integral_abs.trans_lt h1

theorem tendsto_integral_dwMeasureCutoff (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) {F : GFFSample → ℝ} (hF_meas : Measurable F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    Tendsto (fun N => ∫ ω, F ω ∂dwMeasureCutoff m hm N lam hlam b c) atTop
      (nhds (∫ ω, F ω ∂dwMeasure m hm lam hlam b c)) := by
  simp_rw [integral_dwMeasureCutoff_eq, integral_dwMeasure_eq]
  have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hnum : Tendsto (fun N => ∫ ω, Real.exp (-dwActionCutoff m N lam b c ω) * F ω ∂gffMeasure m hm) atTop
      (nhds (∫ ω, Real.exp (-dwAction m hm lam b c ω) * F ω ∂gffMeasure m hm)) := by
    have hL1 := tendsto_integral_abs_exp_neg_dwAction_sub_pow m hm hlam b c 1 le_rfl
    simp_rw [pow_one] at hL1
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1 (ε / (B + 1)) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    have hiN0 : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω)) (gffMeasure m hm) := by
      simpa using (integrable_exp_neg_dwActionCutoff_uniform m hm N hlam b c zero_le_one).1
    have hiL0 : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω)) (gffMeasure m hm) := by
      simpa using (integrable_exp_neg_dwAction m hm hlam b c zero_le_one).1
    have hiN : Integrable (fun ω => Real.exp (-dwActionCutoff m N lam b c ω) * F ω) (gffMeasure m hm) :=
      (hiN0.const_mul B).mono'
        ((Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m N lam b c).neg).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]; exact mul_le_mul_of_nonneg_left (hB ω) (Real.exp_pos _).le)
    have hiL : Integrable (fun ω => Real.exp (-dwAction m hm lam b c ω) * F ω) (gffMeasure m hm) :=
      (hiL0.const_mul B).mono'
        ((Real.continuous_exp.measurable.comp (measurable_dwAction m hm lam b c).neg).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]; exact mul_le_mul_of_nonneg_left (hB ω) (Real.exp_pos _).le)
    rw [Real.dist_eq, ← integral_sub hiN hiL]
    calc |∫ ω, (Real.exp (-dwActionCutoff m N lam b c ω) * F ω - Real.exp (-dwAction m hm lam b c ω) * F ω) ∂gffMeasure m hm|
        ≤ ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) * F ω - Real.exp (-dwAction m hm lam b c ω) * F ω| ∂gffMeasure m hm := abs_integral_le_integral_abs
      _ ≤ ∫ ω, B * |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ∂gffMeasure m hm :=
          integral_mono (hiN.sub hiL).abs ((hiN0.sub hiL0).abs.const_mul B) fun ω => by
            rw [← sub_mul, abs_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _)
      _ = B * ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ∂gffMeasure m hm := integral_const_mul _ _
      _ ≤ (B + 1) * ∫ ω, |Real.exp (-dwActionCutoff m N lam b c ω) - Real.exp (-dwAction m hm lam b c ω)| ∂gffMeasure m hm :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ((tendsto_dwPartitionCutoff m hm hlam b c).inv₀ (dwPartition_pos m hm hlam b c).ne').mul hnum

/-! ### 2. Physical Double-Well `φ⁴₂` Measure on `T²_L` and Exact `ℤ₂` / Torus Symmetries -/

/-- Physical double-well `φ⁴₂` partition function `Z_{L, σ}` for `V_σ(φ) = λ ∫_{T²_L} :(φ² - σ²)²: dx`. -/
def doubleWellPartition (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) (lam σ : ℝ) : ℝ :=
  dwPartition (torusMass L m) (torusMass_pos hL hm)
    (torusCoupling L lam) (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)

/-- Physical double-well `φ⁴₂` probability measure on `T²_L` for `V_σ(φ) = λ ∫_{T²_L} :(φ² - σ²)²: dx`. -/
def doubleWellMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) :
    Measure GFFSample :=
  dwMeasure (torusMass L m) (torusMass_pos hL hm)
    (torusCoupling L lam) (torusCoupling_pos hL hlam)
    (2 * σ ^ 2 * torusCoupling L lam) (σ ^ 4 * torusCoupling L lam)

instance instIsProbabilityMeasure_doubleWellMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (σ : ℝ) :
    IsProbabilityMeasure (doubleWellMeasure L hL m hm lam hlam σ) := by
  unfold doubleWellMeasure; infer_instance

/-- Global `ℤ₂` field sign flip `ω ↦ -ω` (`φ ↦ -φ`) on `GFFSample`. -/
def gffNeg (ω : GFFSample) : GFFSample := fun k => -ω k

theorem measurable_gffNeg : Measurable gffNeg :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply k).neg

def gffNegEquiv : GFFSample ≃ᵐ GFFSample where
  toFun := gffNeg; invFun := gffNeg
  left_inv := fun ω => funext fun k => neg_neg (ω k)
  right_inv := fun ω => funext fun k => neg_neg (ω k)
  measurable_toFun := measurable_gffNeg; measurable_invFun := measurable_gffNeg

theorem gffCutoff_neg (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) :
    gffCutoff N (gffNeg ω) x = -gffCutoff N ω x := by
  unfold gffCutoff gffNeg; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem wickSmeared_neg_even (m : ℝ) (N : ℕ) {d : ℕ} (hd : Even d) (f : ℝ × ℝ → ℝ) (ω : GFFSample) :
    wickSmeared m N d f (gffNeg ω) = wickSmeared m N d f ω := by
  have hwp : ∀ (n : ℕ) (v t : ℝ), wickPoly n v (-t) = (-1 : ℝ) ^ n * wickPoly n v t := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih => match n with
      | 0 => intro v t; simp [wickPoly]
      | 1 => intro v t; simp [wickPoly]
      | r + 2 =>
        intro v t; rw [wickPoly, wickPoly, ih (r + 1) (by omega), ih r (by omega), pow_succ, pow_succ]; ring
  unfold wickSmeared; refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  rw [gffCutoff_neg, hwp, hd.neg_one_pow, one_mul]

theorem wickSmeared_neg_one (m : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (ω : GFFSample) :
    wickSmeared m N 1 f (gffNeg ω) = -wickSmeared m N 1 f ω := by
  unfold wickSmeared; rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_unitSquare fun x _ => by
    rw [gffCutoff_neg, wickPoly_one, wickPoly_one]; ring

theorem measurePreserving_gffNeg (m : ℝ) (hm : 0 < m) :
    MeasurePreserving gffNeg (gffMeasure m hm) (gffMeasure m hm) := by
  refine ⟨measurable_gffNeg, ?_⟩
  let P : (ℤ × ℤ) → Measure ℝ := fun k => gaussianReal 0 (gffModeVar m hm k)
  have h1d : ∀ k : ℤ × ℤ, (P k).map (fun x : ℝ => -x) = P k := fun k => by
    have : IsProbabilityMeasure ((P k).map (fun x : ℝ => -x)) := Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := gffModeVar m hm k) (-t)
    rw [charFun_apply_real] at hcf
    rw [show (fun x : ℝ => Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I) from funext fun _ => by congr 1; push_cast; ring,
      hcf, charFun_gaussianReal]; simp
  refine Measure.eq_infinitePi (μ := P) (ν := (gffMeasure m hm).map gffNeg) fun I s hs => ?_
  rw [Measure.map_apply measurable_gffNeg (MeasurableSet.pi I.countable_toSet fun k _ => hs k)]
  have hpre : gffNeg ⁻¹' Set.pi (I : Set (ℤ × ℤ)) s = Set.pi (I : Set (ℤ × ℤ)) (fun k => (fun x : ℝ => -x) ⁻¹' s k) := by
    ext ω; simp [gffNeg]
  rw [hpre, gffMeasure, Measure.infinitePi_pi _ fun k _ => measurable_neg (hs k)]
  exact Finset.prod_congr rfl fun k _ => by rw [← Measure.map_apply measurable_neg (hs k), h1d k]

private lemma measurePreserving_dw_of_gff {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) (e : GFFSample ≃ᵐ GFFSample) (he : MeasurePreserving e (gffMeasure m hm) (gffMeasure m hm))
    (hV4 : ∀ N ω, wickAction m N 4 (e ω) = wickAction m N 4 ω)
    (hV2 : ∀ N ω, wickAction m N 2 (e ω) = wickAction m N 2 ω) :
    MeasurePreserving e (dwMeasure m hm lam hlam b c) (dwMeasure m hm lam hlam b c) := by
  have hae4 := wickSmearedLimit_comp_mp hm (by omega : 1 ≤ 4) e he measurable_const measurable_const
    zero_le_one zero_le_one (fun _ _ => by simp) (fun _ _ => by simp) (fun N ω => hV4 N ω)
  have hae2 := wickSmearedLimit_comp_mp hm (by omega : 1 ≤ 2) e he measurable_const measurable_const
    zero_le_one zero_le_one (fun _ _ => by simp) (fun _ _ => by simp) (fun N ω => hV2 N ω)
  have hae_act : (fun ω => dwAction m hm lam b c (e ω)) =ᵐ[gffMeasure m hm] dwAction m hm lam b c := by
    filter_upwards [he.quasiMeasurePreserving.ae (wickActionLimitRep_ae_eq m hm), hae4, wickActionLimitRep_ae_eq m hm,
      he.quasiMeasurePreserving.ae (wickQuadActionRep_ae_eq m hm), hae2, wickQuadActionRep_ae_eq m hm] with ω a1 a2 a3 b1 b2 b3
    change (wickActionLimit m hm (by omega : 1 ≤ 4) : GFFSample → ℝ) (e ω) =
      (wickActionLimit m hm (by omega : 1 ≤ 4) : GFFSample → ℝ) ω at a2
    change (wickSmearedLimit m hm (by omega : 1 ≤ 2) _ _ _ : GFFSample → ℝ) (e ω) = _ at b2
    dsimp only [dwAction]; rw [a1, a2, ← a3, b1, b2, ← b3]
  refine ⟨e.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply e.measurable hs, dwMeasure, Measure.smul_apply, Measure.smul_apply,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  congr 1
  rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun ω => ENNReal.ofReal (Real.exp (-dwAction m hm lam b c ω))) s]
  exact lintegral_congr_ae (ae_restrict_of_ae (hae_act.mono fun ω hω => by
    dsimp only at hω ⊢; rw [hω]))

/-- **Exact `ℤ₂` Spin-Flip Invariance (`φ ↦ -φ`) of `dwMeasure`.** -/
theorem measurePreserving_gffNeg_dw (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffNeg (dwMeasure m hm lam hlam b c) (dwMeasure m hm lam hlam b c) :=
  measurePreserving_dw_of_gff hm hlam b c gffNegEquiv (measurePreserving_gffNeg m hm)
    (fun N ω => wickSmeared_neg_even m N ⟨2, rfl⟩ (fun _ => 1) ω)
    (fun N ω => wickSmeared_neg_even m N ⟨1, rfl⟩ (fun _ => 1) ω)

/-- **Exact Periodic Translation Invariance of `dwMeasure`.** -/
theorem measurePreserving_gffTranslate_dw (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c : ℝ) (a : ℝ × ℝ) :
    MeasurePreserving (gffTranslate a) (dwMeasure m hm lam hlam b c) (dwMeasure m hm lam hlam b c) :=
  measurePreserving_dw_of_gff hm hlam b c (gffTranslateEquiv a) (measurePreserving_gffTranslate m hm a)
    (fun N ω => wickSmeared_translate m N 4 a measurable_const zero_le_one (fun _ _ => by simp) ω)
    (fun N ω => wickSmeared_translate m N 2 a measurable_const zero_le_one (fun _ _ => by simp) ω)

/-- **Exact Time-Reflection Invariance of `dwMeasure`.** -/
theorem measurePreserving_gffTimeReflect_dw (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffTimeReflect (dwMeasure m hm lam hlam b c) (dwMeasure m hm lam hlam b c) :=
  measurePreserving_dw_of_gff hm hlam b c gffTimeReflectEquiv (measurePreserving_gffTimeReflect m hm)
    (fun N ω => wickSmeared_timeReflect m N 4 measurable_const zero_le_one (fun _ _ => by simp) ω)
    (fun N ω => wickSmeared_timeReflect m N 2 measurable_const zero_le_one (fun _ _ => by simp) ω)

/-- **Exact Coordinate-Swap Invariance of `dwMeasure`.** -/
theorem measurePreserving_gffSwap_dw (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ) :
    MeasurePreserving gffSwap (dwMeasure m hm lam hlam b c) (dwMeasure m hm lam hlam b c) :=
  measurePreserving_dw_of_gff hm hlam b c gffSwapEquiv (measurePreserving_gffSwap m hm)
    (fun N ω => wickSmeared_swap m N 4 ω)
    (fun N ω => wickSmeared_swap m N 2 ω)

end

end SymmetryPhysics.QFT2D.Phi42D
