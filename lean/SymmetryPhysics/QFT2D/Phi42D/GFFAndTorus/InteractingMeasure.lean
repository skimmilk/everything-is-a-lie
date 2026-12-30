/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.InteractingOS
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Lebowitz
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Interacting 2D Euclidean `φ⁴₂` Measure, OS Hilbert Space, and Non-Gaussianity

Constructs the rigorous interacting 2D Euclidean `φ⁴₂` quantum field theory on `T² = [0, 1]²`
for every mass `m > 0` and coupling `lam ≥ 0`:

1. **Interacting `φ⁴₂` Probability Measure (`phi4Partition`, `phi4Measure`, `phi4MeasureCutoff`):**
   proves `0 < phi4Partition`, `IsProbabilityMeasure (phi4Measure m hm lam hlam)`, the
   expectation formula `integral_phi4Measure_eq`, and convergence of UV-cutoff expectations
   `tendsto_integral_phi4MeasureCutoff`.
2. **Normalized OS Reflection Positivity & Reconstructed Hilbert Space (`phi4_2d_os_reflection_positivity`,
   `Phi4OSHilbert`, `phi4OSVacuum`):** constructs the interacting OS bilinear form on bounded
   positive-time observables, passes to the Mathlib `InnerProductSpace ℝ` completion
   `Phi4OSHilbert`, and proves the vacuum `phi4OSVacuum` has unit norm (`‖Ω‖ = 1`, `Ω ≠ 0`).
3. **Non-Gaussianity Witnesses (`one_lt_phi4Partition`, `integral_wickActionLimitRep_phi4_neg`,
   `phi4Measure_ne_gffMeasure`, `phi4_zeroMode_lebowitz_neg`):** proves for every `m > 0` and
   `lam > 0` that the continuum interacting measure differs strictly from the free GFF
   (`1 < Z`, `E_{φ⁴}[V] < 0 = E_{GFF}[V]`, `phi4Measure ≠ gffMeasure`) and establishes the exact
   zero-mode (`N = 0`) Lebowitz inequality `E[ω₀⁴] - 3 E[ω₀²]² < 0`.
4. **Master Theorem (`phi4_2d_interacting_master`):** packages the complete construction.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Partition Function, Interacting `φ⁴₂` Measure, and UV-Cutoff Convergence -/

/-- Interacting `φ⁴₂` partition function `Z(m, lam) = ∫ exp (-lam * V) dμ_GFF`. -/
def phi4Partition (m : ℝ) (hm : 0 < m) (lam : ℝ) : ℝ :=
  ∫ ω, Real.exp (-lam * wickActionLimitRep m hm ω) ∂gffMeasure m hm

/-- UV-cutoff `φ⁴₂` partition function `Z_N(m, lam) = ∫ exp (-lam * V_N) dμ_GFF`. -/
def phi4PartitionCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam : ℝ) : ℝ :=
  ∫ ω, Real.exp (-lam * wickAction m N 4 ω) ∂gffMeasure m hm

theorem phi4Partition_pos (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < phi4Partition m hm lam := by
  have hint := (integrable_exp_neg_wickActionLimit m hm hlam).1
  rw [phi4Partition, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsup : Function.support (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

theorem phi4PartitionCutoff_pos (m : ℝ) (hm : 0 < m) (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < phi4PartitionCutoff m hm N lam := by
  have hint := (integrable_exp_neg_wickAction_uniform m hm N hlam).1
  rw [phi4PartitionCutoff, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsup : Function.support (fun ω => Real.exp (-lam * wickAction m N 4 ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

/-- Interacting 2D Euclidean `φ⁴₂` probability measure `dν = Z⁻¹ exp(-lam V) dμ_GFF`. -/
def phi4Measure (m : ℝ) (hm : 0 < m) (lam : ℝ) (_hlam : 0 ≤ lam) : Measure GFFSample :=
  (ENNReal.ofReal (phi4Partition m hm lam)⁻¹) •
    (gffMeasure m hm).withDensity (fun ω => ENNReal.ofReal (Real.exp (-lam * wickActionLimitRep m hm ω)))

/-- UV-cutoff interacting `φ⁴₂` probability measure `dν_N = Z_N⁻¹ exp(-lam V_N) dμ_GFF`. -/
def phi4MeasureCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam : ℝ) (_hlam : 0 ≤ lam) : Measure GFFSample :=
  (ENNReal.ofReal (phi4PartitionCutoff m hm N lam)⁻¹) •
    (gffMeasure m hm).withDensity (fun ω => ENNReal.ofReal (Real.exp (-lam * wickAction m N 4 ω)))

private lemma measurable_wickAction_four (m : ℝ) (N : ℕ) : Measurable (wickAction m N 4) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  rw [show wickAction m N 4 = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

instance instIsProbabilityMeasure_phi4Measure (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (phi4Measure m hm lam hlam) := by
  constructor
  rw [phi4Measure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_wickActionLimit m hm hlam).1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := phi4Partition_pos m hm hlam
  rw [← phi4Partition, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

instance instIsProbabilityMeasure_phi4MeasureCutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (phi4MeasureCutoff m hm N lam hlam) := by
  constructor
  rw [phi4MeasureCutoff, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_wickAction_uniform m hm N hlam).1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := phi4PartitionCutoff_pos m hm N hlam
  rw [← phi4PartitionCutoff, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem integral_phi4Measure_eq (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂phi4Measure m hm lam hlam =
      (phi4Partition m hm lam)⁻¹ *
        ∫ ω, Real.exp (-lam * wickActionLimitRep m hm ω) * F ω ∂gffMeasure m hm := by
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-lam * wickActionLimitRep m hm ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickActionLimitRep m hm)))
  rw [phi4Measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (phi4Partition_pos m hm hlam).le),
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem integral_phi4MeasureCutoff_eq (m : ℝ) (hm : 0 < m) (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂phi4MeasureCutoff m hm N lam hlam =
      (phi4PartitionCutoff m hm N lam)⁻¹ *
        ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * F ω ∂gffMeasure m hm := by
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-lam * wickAction m N 4 ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickAction_four m N)))
  rw [phi4MeasureCutoff, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (phi4PartitionCutoff_pos m hm N hlam).le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem tendsto_phi4PartitionCutoff (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun N => phi4PartitionCutoff m hm N lam) atTop (nhds (phi4Partition m hm lam)) := by
  have hL1 := tendsto_integral_abs_exp_sub_pow m hm hlam 1 le_rfl
  simp_rw [pow_one] at hL1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1 ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  rw [Real.dist_eq, phi4PartitionCutoff, phi4Partition,
    ← integral_sub (integrable_exp_neg_wickAction_uniform m hm N hlam).1 (integrable_exp_neg_wickActionLimit m hm hlam).1]
  exact abs_integral_le_integral_abs.trans_lt h1

/-- **Expectation convergence of UV-cutoff `φ⁴₂` measures:** for every bounded measurable `F`,
`∫ F dν_N → ∫ F dν` as `N → ∞`. -/
theorem tendsto_integral_phi4MeasureCutoff (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF_meas : Measurable F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    Tendsto (fun N => ∫ ω, F ω ∂phi4MeasureCutoff m hm N lam hlam) atTop
      (nhds (∫ ω, F ω ∂phi4Measure m hm lam hlam)) := by
  simp_rw [integral_phi4MeasureCutoff_eq, integral_phi4Measure_eq]
  have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hnum : Tendsto (fun N => ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * F ω ∂gffMeasure m hm) atTop
      (nhds (∫ ω, Real.exp (-lam * wickActionLimitRep m hm ω) * F ω ∂gffMeasure m hm)) := by
    have hL1 := tendsto_integral_abs_exp_sub_pow m hm hlam 1 le_rfl
    simp_rw [pow_one] at hL1
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1 (ε / (B + 1)) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    have hiN : Integrable (fun ω => Real.exp (-lam * wickAction m N 4 ω) * F ω) (gffMeasure m hm) :=
      ((integrable_exp_neg_wickAction_uniform m hm N hlam).1.const_mul B).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickAction_four m N))).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB ω) (Real.exp_pos _).le)
    have hiL : Integrable (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * F ω) (gffMeasure m hm) :=
      ((integrable_exp_neg_wickActionLimit m hm hlam).1.const_mul B).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickActionLimitRep m hm))).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB ω) (Real.exp_pos _).le)
    rw [Real.dist_eq, ← integral_sub hiN hiL]
    have hdiff_int : Integrable (fun ω => |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)|)
        (gffMeasure m hm) :=
      ((integrable_exp_neg_wickAction_uniform m hm N hlam).1.sub (integrable_exp_neg_wickActionLimit m hm hlam).1).abs
    calc |∫ ω, (Real.exp (-lam * wickAction m N 4 ω) * F ω - Real.exp (-lam * wickActionLimitRep m hm ω) * F ω) ∂gffMeasure m hm|
        ≤ ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) * F ω - Real.exp (-lam * wickActionLimitRep m hm ω) * F ω| ∂gffMeasure m hm :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, B * |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ∂gffMeasure m hm :=
          integral_mono (hiN.sub hiL).abs (hdiff_int.const_mul B) fun ω => by
            rw [← sub_mul, abs_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _)
      _ = B * ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ∂gffMeasure m hm :=
          integral_const_mul _ _
      _ ≤ (B + 1) * ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ∂gffMeasure m hm :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ((tendsto_phi4PartitionCutoff m hm hlam).inv₀ (phi4Partition_pos m hm hlam).ne').mul hnum

/-! ### 2. Normalized Interacting OS Reflection Positivity & Reconstructed Hilbert Space -/

/-- **Normalized Interacting `φ⁴₂` Osterwalder–Schrader Reflection Positivity:**
for every `m > 0`, `lam ≥ 0`, and bounded positive-time observable `F ∈ InPosTimeL2Closure`,
`0 ≤ ∫ ω, F (Θ ω) * F ω ∂phi4Measure m hm lam hlam`. -/
theorem phi4_2d_os_reflection_positivity (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω ∂phi4Measure m hm lam hlam := by
  rw [integral_phi4Measure_eq]
  have h1 := phi4_2d_os_reflection_positivity_unnorm m hm hlam hF hB
  rw [show (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * (F (gffTimeReflect ω) * F ω)) =
      fun ω => F (gffTimeReflect ω) * F ω * Real.exp (-lam * wickActionLimitRep m hm ω) from
      funext fun _ => mul_comm _ _]
  exact mul_nonneg (inv_nonneg.mpr (phi4Partition_pos m hm hlam).le) h1

/-- Real vector space (submodule of `GFFSample → ℝ`) of bounded positive-time observables. -/
def posTimeObsSubmodule (m : ℝ) (hm : 0 < m) : Submodule ℝ (GFFSample → ℝ) where
  carrier := {F | InPosTimeL2Closure m hm F ∧ ∃ B : ℝ, ∀ ω, |F ω| ≤ B}
  zero_mem' := ⟨inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 0), ⟨0, fun _ => by simp⟩⟩
  add_mem' := fun {F G} hF hG =>
    ⟨inPosTimeL2Closure_add m hm hF.1 hG.1, by
      obtain ⟨B₁, hB₁⟩ := hF.2; obtain ⟨B₂, hB₂⟩ := hG.2
      exact ⟨B₁ + B₂, fun ω => (abs_add_le _ _).trans (add_le_add (hB₁ ω) (hB₂ ω))⟩⟩
  smul_mem' := fun c {F} hF =>
    ⟨inPosTimeL2Closure_smul m hm c hF.1, by
      obtain ⟨B, hB⟩ := hF.2
      exact ⟨|c| * max B 0, fun ω => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hB ω).trans (le_max_left _ _)) (abs_nonneg _)⟩⟩

abbrev PosTimeObs (m : ℝ) (hm : 0 < m) := posTimeObsSubmodule m hm

private lemma integrable_exp_mul_obs (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (F G : PosTimeObs m hm) :
    Integrable (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * (F.1 (gffTimeReflect ω) * G.1 ω))
      (gffMeasure m hm) := by
  obtain ⟨B₁, hB₁⟩ := F.2.2; obtain ⟨B₂, hB₂⟩ := G.2.2
  have hB1 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hFG_asm : AEStronglyMeasurable (fun ω => F.1 (gffTimeReflect ω) * G.1 ω) (gffMeasure m hm) :=
    (F.2.1.1.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)).aestronglyMeasurable.mul
      G.2.1.1.aestronglyMeasurable
  refine ((integrable_exp_neg_wickActionLimit m hm hlam).1.const_mul (B₁ * B₂)).mono'
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickActionLimitRep m hm))).aestronglyMeasurable.mul hFG_asm)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (B₁ * B₂)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hB₁ _) (hB₂ _) (abs_nonneg _) hB1) (Real.exp_pos _).le

/-- **Interacting `φ⁴₂` OS Bilinear Form** `B(F, G) = ∫ F (Θ ω) * G ω dν` on `PosTimeObs m hm`. -/
def phi4OSBilinForm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    OSBilinearForm (PosTimeObs m hm) where
  toFun F G := ∫ ω, F.1 (gffTimeReflect ω) * G.1 ω ∂phi4Measure m hm lam hlam
  add_left F₁ F₂ G := by
    simp_rw [integral_phi4Measure_eq]
    have hrew : (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * ((F₁ + F₂).1 (gffTimeReflect ω) * G.1 ω)) =
        fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * (F₁.1 (gffTimeReflect ω) * G.1 ω) +
          Real.exp (-lam * wickActionLimitRep m hm ω) * (F₂.1 (gffTimeReflect ω) * G.1 ω) :=
      funext fun ω => by change _ * ((F₁.1 (gffTimeReflect ω) + F₂.1 (gffTimeReflect ω)) * G.1 ω) = _; ring
    rw [hrew, integral_add (integrable_exp_mul_obs m hm hlam F₁ G) (integrable_exp_mul_obs m hm hlam F₂ G), mul_add]
  smul_left c F G := by
    simp_rw [integral_phi4Measure_eq]
    have hrew : (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * ((c • F).1 (gffTimeReflect ω) * G.1 ω)) =
        fun ω => c * (Real.exp (-lam * wickActionLimitRep m hm ω) * (F.1 (gffTimeReflect ω) * G.1 ω)) :=
      funext fun _ => by change _ * ((c * _) * _) = _; ring
    rw [hrew, integral_const_mul]; ring
  symm F G := by
    simp_rw [integral_phi4Measure_eq]; congr 1
    rw [← integral_gffTimeReflect m hm (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * (G.1 (gffTimeReflect ω) * F.1 ω))]
    refine integral_congr_ae ?_
    have hV_tr : (fun ω => wickActionLimitRep m hm (gffTimeReflect ω)) =ᵐ[gffMeasure m hm] wickActionLimitRep m hm := by
      have h1 := wickActionLimitRep_ae_split m hm
      have h2 := (measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae_eq_comp h1
      filter_upwards [h1, h2] with ω hω1 hω2
      dsimp only [Function.comp_apply] at hω2
      rw [hω2, gffTimeReflect_involutive, hω1, add_comm]
    filter_upwards [hV_tr] with ω hω
    rw [hω, gffTimeReflect_involutive]; ring
  pos_semidef F := by
    obtain ⟨B, hB⟩ := F.2.2
    exact phi4_2d_os_reflection_positivity m hm hlam F.2.1 hB

/-- Reconstructed interacting `φ⁴₂` OS pre-Hilbert space. -/
abbrev Phi4OSPreHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :=
  OSPreHilbert (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_pos

/-- Reconstructed interacting `φ⁴₂` OS Hilbert space (completion of `Phi4OSPreHilbert`). -/
abbrev Phi4OSHilbert (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :=
  UniformSpace.Completion (Phi4OSPreHilbert m hm lam hlam)

/-- Constant unit observable `1 ∈ PosTimeObs m hm`. -/
def posTimeOne (m : ℝ) (hm : 0 < m) : PosTimeObs m hm :=
  ⟨fun _ => 1, inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1), ⟨1, fun _ => by norm_num⟩⟩

/-- Physical vacuum vector `Ω ∈ Phi4OSHilbert m hm lam hlam` (image of constant observable `1`). -/
def phi4OSVacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) : Phi4OSHilbert m hm lam hlam :=
  (osPreHilbertMk (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm
    (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
    (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_pos (posTimeOne m hm) : Phi4OSHilbert m hm lam hlam)

theorem phi4OSVacuum_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    ‖phi4OSVacuum m hm lam hlam‖ = 1 := by
  rw [phi4OSVacuum, UniformSpace.Completion.norm_coe, osPreHilbert_norm_mk]
  have h1 : (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm (posTimeOne m hm) (posTimeOne m hm) = 1 := by
    change ∫ _ : GFFSample, (1 : ℝ) * 1 ∂phi4Measure m hm lam hlam = 1
    simp
  rw [h1, Real.sqrt_one]

theorem phi4OSVacuum_ne_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    phi4OSVacuum m hm lam hlam ≠ 0 := by
  intro h0; have h1 := phi4OSVacuum_norm m hm lam hlam; rw [h0, norm_zero] at h1; norm_num at h1

/-! ### 3. Continuum Non-Gaussianity & Zero-Mode Lebowitz Inequality -/

theorem integral_wickActionLimitRep_gff_eq_zero (m : ℝ) (hm : 0 < m) :
    ∫ ω, wickActionLimitRep m hm ω ∂gffMeasure m hm = 0 := by
  have hN0 : ∀ N : ℕ, ∫ ω, wickAction m N 4 ω ∂gffMeasure m hm = 0 := fun N => by
    have hmul := integral_wickSmeared_mul m hm (le_refl N) 4 0 (f := fun _ => 1) (g := fun _ => 1)
      measurable_const measurable_const zero_le_one zero_le_one (fun _ _ => by simp) (fun _ _ => by simp)
    have h0 : ∀ ω, wickSmeared m N 0 (fun _ => 1) ω = 1 := fun ω => by
      unfold wickSmeared; simp [wickPoly_zero]
    have h4 : ∀ ω, wickSmeared m N 4 (fun _ => 1) ω = wickAction m N 4 ω := fun ω => by
      unfold wickAction wickSmeared; simp
    simpa [h0, h4] using hmul
  have hlim : Tendsto (fun N => ∫ ω, wickAction m N 4 ω ∂gffMeasure m hm) atTop
      (nhds (∫ ω, wickActionLimitRep m hm ω ∂gffMeasure m hm)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_wickActionLp m hm (by omega : 1 ≤ 4)) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN; rw [dist_eq_norm] at h1
    have hsub_eq : ∫ ω, wickAction m N 4 ω ∂gffMeasure m hm - ∫ ω, wickActionLimitRep m hm ω ∂gffMeasure m hm =
        ∫ ω, (wickActionLp m hm N 4 - wickActionLimit m hm (by omega : 1 ≤ 4) : Lp ℝ 2 (gffMeasure m hm)) ω ∂gffMeasure m hm := by
      have hiN : Integrable (wickAction m N 4) (gffMeasure m hm) :=
        memLp_one_iff_integrable.mp (memLp_wickSmeared m hm N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 1 (by simp))
      have hiL : Integrable (wickActionLimitRep m hm) (gffMeasure m hm) :=
        memLp_one_iff_integrable.mp (((Lp.memLp _).ae_eq (wickActionLimitRep_ae_eq m hm).symm).mono_exponent (by norm_num))
      rw [← integral_sub hiN hiL]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickActionLp m hm N 4) (wickActionLimit m hm (by omega : 1 ≤ 4)),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)),
        wickActionLimitRep_ae_eq m hm] with ω hsub ha hb
      rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp] at ha ⊢
      rw [ha, hb]; have : wickSmeared m N 4 (fun _ => 1) ω = wickAction m N 4 ω := by unfold wickAction wickSmeared; simp
      rw [this]
    rw [Real.dist_eq, hsub_eq]
    have h1m : MemLp (fun _ : GFFSample => (1 : ℝ)) 2 (gffMeasure m hm) := memLp_const 1
    let oneLp : Lp ℝ 2 (gffMeasure m hm) := h1m.toLp (fun _ => (1 : ℝ))
    have h1n : ‖oneLp‖ = 1 := by
      have hsq : ‖oneLp‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def,
          show ∫ ω, inner ℝ (oneLp ω) (oneLp ω) ∂gffMeasure m hm = ∫ _ : GFFSample, (1 : ℝ) ∂gffMeasure m hm from
            integral_congr_ae (h1m.coeFn_toLp.mono fun ω hω => by dsimp only [oneLp]; rw [hω, RCLike.inner_apply, conj_trivial, mul_one])]
        simp
      nlinarith [norm_nonneg oneLp]
    have hin : inner ℝ oneLp (wickActionLp m hm N 4 - wickActionLimit m hm (by omega : 1 ≤ 4)) =
        ∫ ω, ((wickActionLp m hm N 4 - wickActionLimit m hm (by omega : 1 ≤ 4) : Lp ℝ 2 (gffMeasure m hm)) ω) ∂gffMeasure m hm := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1m.coeFn_toLp] with ω hω
      dsimp only [oneLp]; rw [hω, RCLike.inner_apply, conj_trivial, mul_one]
    have hcs := abs_real_inner_le_norm oneLp (wickActionLp m hm N 4 - wickActionLimit m hm (by omega : 1 ≤ 4))
    rw [hin, h1n, one_mul] at hcs
    exact hcs.trans_lt h1
  exact tendsto_nhds_unique hlim (by simpa only [hN0] using tendsto_const_nhds)

theorem integral_wickActionLimitRep_sq_gff_pos (m : ℝ) (hm : 0 < m) :
    0 < ∫ ω, (wickActionLimitRep m hm ω) ^ 2 ∂gffMeasure m hm := by
  have hlim : Tendsto (fun N => ‖wickActionLp m hm N 4‖ ^ 2) atTop
      (nhds (‖wickActionLimit m hm (by omega : 1 ≤ 4)‖ ^ 2)) :=
    ((tendsto_wickActionLp m hm (by omega : 1 ≤ 4)).norm).pow 2
  have hge : ∀ N : ℕ, 24 / m ^ 8 ≤ ‖wickActionLp m hm N 4‖ ^ 2 := fun N => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ ω, inner ℝ (wickActionLp m hm N 4 ω) (wickActionLp m hm N 4 ω) ∂gffMeasure m hm =
        ∫ ω, (wickSmeared m N 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure m hm := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp))] with ω hω
      dsimp only [wickActionLp, wickSmearedLp] at hω ⊢; rw [hω, RCLike.inner_apply, conj_trivial, sq]
    rw [heq]
    have hm4 := integral_wickSmeared_mul m hm (le_refl N) 4 4 (f := fun _ => 1) (g := fun _ => 1)
      measurable_const measurable_const zero_le_one zero_le_one (fun _ _ => by simp) (fun _ _ => by simp)
    rw [if_pos rfl] at hm4; simp_rw [sq]; rw [hm4, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num,
      integral_gffCov_pow_mul_eq_convSum m N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)]
    have h0mem : (fun _ : Fin 4 => ((0 : ℤ), (0 : ℤ))) ∈ Fintype.piFinset (fun _ : Fin 4 => box2D N) :=
      Fintype.mem_piFinset.mpr fun _ => by simp [box2D]
    have hterm := Finset.single_le_sum (f := fun g : Fin 4 → ℤ × ℤ => (∏ i : Fin 4, (gffEig m (g i))⁻¹) * ‖fHat (fun _ => 1) (∑ i, g i)‖ ^ 2)
      (fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le) (sq_nonneg _)) h0mem
    have hf0 : fHat (fun _ => 1) (0, 0) = 1 := by unfold fHat; simp
    have he0 : gffEig m (0, 0) = m ^ 2 := by unfold gffEig; simp
    have hval : (∏ _i : Fin 4, (gffEig m (0, 0))⁻¹) * ‖fHat (fun _ => 1) (∑ _i : Fin 4, ((0 : ℤ), (0 : ℤ)))‖ ^ 2 = (m ^ 8)⁻¹ := by
      rw [show (∑ _i : Fin 4, ((0 : ℤ), (0 : ℤ))) = (0, 0) by simp, hf0, norm_one, one_pow, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, he0, inv_pow, ← pow_mul]
    rw [hval] at hterm; rw [div_eq_mul_inv]; linarith
  have hnorm_eq : ∫ ω, (wickActionLimitRep m hm ω) ^ 2 ∂gffMeasure m hm = ‖wickActionLimit m hm (by omega : 1 ≤ 4)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [wickActionLimitRep_ae_eq m hm] with ω hω; rw [hω, RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm_eq]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 24 / m ^ 8) (ge_of_tendsto hlim (Eventually.of_forall hge))

private lemma measure_wickActionLimitRep_ne_zero_pos (m : ℝ) (hm : 0 < m) :
    0 < gffMeasure m hm {ω | wickActionLimitRep m hm ω ≠ 0} := by
  by_contra h0; push Not at h0
  have hae : wickActionLimitRep m hm =ᵐ[gffMeasure m hm] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_iff]; exact nonpos_iff_eq_zero.mp h0
  have hsq0 : ∫ ω, (wickActionLimitRep m hm ω) ^ 2 ∂gffMeasure m hm = 0 := by
    have heq : ∫ ω, (wickActionLimitRep m hm ω) ^ 2 ∂gffMeasure m hm = ∫ _ : GFFSample, (0 : ℝ) ∂gffMeasure m hm :=
      integral_congr_ae (hae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]; norm_num)
    rw [heq, integral_zero]
  exact (integral_wickActionLimitRep_sq_gff_pos m hm).ne' hsq0

/-- **Strict partition-function inequality (`1 < phi4Partition`):** for every `m > 0, lam > 0`,
Jensen's inequality is strict because `V` has non-zero variance. -/
theorem one_lt_phi4Partition (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    1 < phi4Partition m hm lam := by
  have hiV : Integrable (wickActionLimitRep m hm) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (((Lp.memLp _).ae_eq (wickActionLimitRep_ae_eq m hm).symm).mono_exponent (by norm_num))
  have hiE := (integrable_exp_neg_wickActionLimit m hm hlam.le).1
  have hi1 : Integrable (fun ω => 1 - lam * wickActionLimitRep m hm ω) (gffMeasure m hm) :=
    (integrable_const 1).sub (hiV.const_mul lam)
  have hiD : Integrable (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) - (1 - lam * wickActionLimitRep m hm ω)) (gffMeasure m hm) :=
    hiE.sub hi1
  have hpos : 0 < ∫ ω, (Real.exp (-lam * wickActionLimitRep m hm ω) - (1 - lam * wickActionLimitRep m hm ω)) ∂gffMeasure m hm := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => by change (0 : ℝ) ≤ _; linarith [Real.add_one_le_exp (-lam * wickActionLimitRep m hm ω)]) hiD]
    have hsub : {ω | wickActionLimitRep m hm ω ≠ 0} ⊆
        Function.support (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) - (1 - lam * wickActionLimitRep m hm ω)) := fun ω hω => by
      have hne : -lam * wickActionLimitRep m hm ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam.ne') hω
      exact ne_of_gt (by linarith [Real.add_one_lt_exp hne])
    exact (measure_wickActionLimitRep_ne_zero_pos m hm).trans_le (measure_mono hsub)
  have hsplit : ∫ ω, (Real.exp (-lam * wickActionLimitRep m hm ω) - (1 - lam * wickActionLimitRep m hm ω)) ∂gffMeasure m hm =
      phi4Partition m hm lam - 1 := by
    rw [integral_sub hiE hi1, integral_sub (integrable_const 1) (hiV.const_mul lam), integral_const_mul,
      integral_wickActionLimitRep_gff_eq_zero, mul_zero, sub_zero, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; rfl
  linarith

/-- **Strict negative interaction expectation (`E_{φ⁴}[V] < 0`):** for every `m > 0, lam > 0`,
`∫ V ∂phi4Measure < 0 = ∫ V ∂gffMeasure`. -/
theorem integral_wickActionLimitRep_phi4_neg (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, wickActionLimitRep m hm ω ∂phi4Measure m hm lam hlam.le < 0 := by
  rw [integral_phi4Measure_eq]
  have hV2 : MemLp (wickActionLimitRep m hm) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (wickActionLimitRep_ae_eq m hm).symm
  have hE_asm : AEStronglyMeasurable (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω)) (gffMeasure m hm) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickActionLimitRep m hm))).aestronglyMeasurable
  have hE2 : MemLp (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω)) 2 (gffMeasure m hm) := by
    rw [memLp_two_iff_integrable_sq hE_asm]
    refine (integrable_exp_neg_wickActionLimit m hm (by linarith : 0 ≤ 2 * lam)).1.congr (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hiVE : Integrable (fun ω => Real.exp (-lam * wickActionLimitRep m hm ω) * wickActionLimitRep m hm ω) (gffMeasure m hm) :=
    hE2.integrable_mul hV2
  have hiV : Integrable (wickActionLimitRep m hm) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (hV2.mono_exponent (by norm_num))
  have hnn : ∀ ω, 0 ≤ wickActionLimitRep m hm ω - Real.exp (-lam * wickActionLimitRep m hm ω) * wickActionLimitRep m hm ω := fun ω => by
    rcases le_total 0 (wickActionLimitRep m hm ω) with h | h
    · nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -lam * wickActionLimitRep m hm ω ≤ 0)]
    · nlinarith [Real.one_le_exp (by nlinarith : 0 ≤ -lam * wickActionLimitRep m hm ω)]
  have hpos : 0 < ∫ ω, (wickActionLimitRep m hm ω - Real.exp (-lam * wickActionLimitRep m hm ω) * wickActionLimitRep m hm ω) ∂gffMeasure m hm := by
    rw [integral_pos_iff_support_of_nonneg hnn (hiV.sub hiVE)]
    have hsub : {ω | wickActionLimitRep m hm ω ≠ 0} ⊆
        Function.support (fun ω => wickActionLimitRep m hm ω - Real.exp (-lam * wickActionLimitRep m hm ω) * wickActionLimitRep m hm ω) := fun ω hω => by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · exact ne_of_gt (by nlinarith [Real.one_lt_exp_iff.mpr (by nlinarith : 0 < -lam * wickActionLimitRep m hm ω)])
      · exact ne_of_gt (by nlinarith [Real.exp_lt_one_iff.mpr (by nlinarith : -lam * wickActionLimitRep m hm ω < 0)])
    exact (measure_wickActionLimitRep_ne_zero_pos m hm).trans_le (measure_mono hsub)
  rw [integral_sub hiV hiVE, integral_wickActionLimitRep_gff_eq_zero, zero_sub] at hpos
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (phi4Partition_pos m hm hlam.le)) (by linarith)

/-- **Continuum Non-Gaussianity (`phi4Measure ≠ gffMeasure`):** for every `m > 0, lam > 0`,
the interacting `φ⁴₂` measure is strictly distinct from the free massive GFF measure. -/
theorem phi4Measure_ne_gffMeasure (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    phi4Measure m hm lam hlam.le ≠ gffMeasure m hm := by
  intro heq
  have hneg := integral_wickActionLimitRep_phi4_neg m hm hlam
  rw [heq, integral_wickActionLimitRep_gff_eq_zero] at hneg
  exact lt_irrefl 0 hneg

/-- **Exact Zero-Mode (`N = 0`) Lebowitz Inequality (`κ₄ < 0`):**
for every mass `m > 0` and coupling `lam > 0`, the connected 4-point cumulant of the zero mode
`ω (0, 0)` under `phi4MeasureCutoff m hm 0 lam hlam.le` is strictly negative:
`E[(ω (0, 0))⁴] - 3 (E[(ω (0, 0))²])² < 0`. -/
theorem phi4_zeroMode_lebowitz_neg (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    (∫ ω, (ω (0, 0)) ^ 4 ∂phi4MeasureCutoff m hm 0 lam hlam.le) -
      3 * (∫ ω, (ω (0, 0)) ^ 2 ∂phi4MeasureCutoff m hm 0 lam hlam.le) ^ 2 < 0 := by
  let b : ℝ := 6 * lam * (m ^ 2)⁻¹ - m ^ 2 / 2
  let ρ : ℝ → ℝ := fun t => Real.exp (-lam * t ^ 4 + b * t ^ 2)
  have hZρ_pos : 0 < ∫ t : ℝ, ρ t := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (by simpa using integrable_pow_mul_exp_quartic hlam b 0)]
    have hsup : Function.support ρ = Set.univ := Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [hsup, Real.volume_univ]; exact ENNReal.zero_lt_top
  have hV0 : ∀ ω : GFFSample, wickAction m 0 4 ω = (ω (0, 0)) ^ 4 - 6 * (m ^ 2)⁻¹ * (ω (0, 0)) ^ 2 + 3 * ((m ^ 2)⁻¹) ^ 2 := fun ω => by
    unfold wickAction wickSmeared gffCutoff gffVar
    have hbox : box2D 0 = {(0, 0)} := by ext ⟨a, c⟩; simp [box2D]
    have hfb : ∀ x, fourierBasis2D (0, 0) x = 1 := fun x => by unfold fourierBasis2D isPosMode2D; simp
    have he0 : gffEig m (0, 0) = m ^ 2 := by unfold gffEig; simp
    simp only [hbox, Finset.sum_singleton, hfb, mul_one, he0, wickPoly_four, setIntegral_const,
      Measure.real, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have h1D : ∀ (k : ℕ), ∫ ω, (ω (0, 0)) ^ k ∂phi4MeasureCutoff m hm 0 lam hlam.le =
      (∫ t : ℝ, t ^ k * ρ t) / (∫ t : ℝ, ρ t) := fun k => by
    rw [integral_phi4MeasureCutoff_eq, phi4PartitionCutoff, div_eq_inv_mul]
    have hmap : ∀ (h : ℝ → ℝ), Measurable h →
        ∫ ω, Real.exp (-lam * wickAction m 0 4 ω) * h (ω (0, 0)) ∂gffMeasure m hm =
        (Real.exp (-3 * lam * ((m ^ 2)⁻¹) ^ 2) * (Real.sqrt (2 * Real.pi * (m ^ 2)⁻¹))⁻¹) *
          ∫ t : ℝ, h t * ρ t := fun h hh => by
      let g : ℝ → ℝ := fun t => Real.exp (-lam * (t ^ 4 - 6 * (m ^ 2)⁻¹ * t ^ 2 + 3 * ((m ^ 2)⁻¹) ^ 2)) * h t
      have heq1 : (fun ω => Real.exp (-lam * wickAction m 0 4 ω) * h (ω (0, 0))) = fun ω => g (ω (0, 0)) :=
        funext fun ω => by dsimp only [g]; rw [hV0]
      have hmeas_g : Measurable g := (Real.continuous_exp.measurable.comp (by fun_prop : Continuous _).measurable).mul hh
      rw [heq1, ← integral_map (measurable_pi_apply (0, 0)).aemeasurable hmeas_g.aestronglyMeasurable,
        gffMeasure_map_eval, gaussianReal_of_var_ne_zero 0 (gffModeVar_pos hm (0, 0)).ne',
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _) (Eventually.of_forall fun _ => gaussianPDF_lt_top),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [g]
      rw [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
      have hv : (gffModeVar m hm (0, 0) : ℝ) = (m ^ 2)⁻¹ := by change (gffEig m (0, 0))⁻¹ = (m ^ 2)⁻¹; unfold gffEig; simp
      rw [hv]; dsimp only
      rw [sub_zero, show -(t ^ 2) / (2 * (m ^ 2)⁻¹) = -(t ^ 2 * (m ^ 2 / 2)) by field_simp [hm.ne']]
      have he_eq : Real.exp (-(t ^ 2 * (m ^ 2 / 2))) *
          Real.exp (-lam * (t ^ 4 - 6 * (m ^ 2)⁻¹ * t ^ 2 + 3 * ((m ^ 2)⁻¹) ^ 2)) =
          Real.exp (-3 * lam * ((m ^ 2)⁻¹) ^ 2) * ρ t := by
        dsimp only [ρ, b]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (Real.sqrt (2 * Real.pi * (m ^ 2)⁻¹))⁻¹ * h t * he_eq
    have hnum := hmap (fun t => t ^ k) (measurable_id.pow_const k)
    have hden := hmap (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at hden
    rw [hnum, hden]
    have hc_ne : Real.exp (-3 * lam * ((m ^ 2)⁻¹) ^ 2) * (Real.sqrt (2 * Real.pi * (m ^ 2)⁻¹))⁻¹ ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    field_simp [hc_ne, hZρ_pos.ne']
  rw [h1D 4, h1D 2]
  exact lebowitz_quartic_neg hlam b

/-! ### 4. Master Theorem for Interacting 2D Euclidean `φ⁴₂` Quantum Field Theory -/

/-- **Interacting 2D Euclidean `φ⁴₂` Quantum Field Theory on `T²` (Glimm–Jaffe / Nelson 1966):**
for every mass `m > 0` and every coupling `lam > 0`:
1. **Nelson's Exponential Integrability:** `exp (-p * lam * V) ∈ L¹(gffMeasure m hm)` for every `p ≥ 0`.
2. **Interacting Probability Measure:** `1 < phi4Partition m hm lam` and `IsProbabilityMeasure (phi4Measure m hm lam hlam.le)`.
3. **UV-Cutoff Convergence:** `e^{-lam V_N} → e^{-lam V}` in `L^p(gffMeasure m hm)` for every `p ≥ 1`,
   and `∫ F dν_N → ∫ F dν` for every bounded measurable `F`.
4. **Exact Osterwalder–Schrader Reflection Positivity:** `0 ≤ ∫ F(Θ ω) F(ω) dν` for every bounded
   positive-time observable `F ∈ InPosTimeL2Closure m hm`, reconstructing the nontrivial OS Hilbert
   space `Phi4OSHilbert` with unit-norm vacuum `‖phi4OSVacuum‖ = 1`.
5. **Non-Gaussianity:** `E_{φ⁴}[V] < 0 = E_{GFF}[V]`, `phi4Measure ≠ gffMeasure`, and the exact
   zero-mode (`N = 0`) Lebowitz inequality `E[ω₀⁴] - 3 E[ω₀²]² < 0`. -/
theorem phi4_2d_interacting_master (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    (∀ p : ℝ, 0 ≤ p → Integrable (fun ω => Real.exp (-p * lam * wickActionLimitRep m hm ω)) (gffMeasure m hm)) ∧
    1 < phi4Partition m hm lam ∧
    IsProbabilityMeasure (phi4Measure m hm lam hlam.le) ∧
    (∀ p : ℕ, 1 ≤ p → Tendsto (fun N => ∫ ω, |Real.exp (-lam * wickAction m N 4 ω) - Real.exp (-lam * wickActionLimitRep m hm ω)| ^ p ∂gffMeasure m hm) atTop (nhds 0)) ∧
    (∀ (F : GFFSample → ℝ) (B : ℝ), Measurable F → (∀ ω, |F ω| ≤ B) →
      Tendsto (fun N => ∫ ω, F ω ∂phi4MeasureCutoff m hm N lam hlam.le) atTop (nhds (∫ ω, F ω ∂phi4Measure m hm lam hlam.le))) ∧
    (∀ (F : GFFSample → ℝ) (B : ℝ), InPosTimeL2Closure m hm F → (∀ ω, |F ω| ≤ B) →
      0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω ∂phi4Measure m hm lam hlam.le) ∧
    (‖phi4OSVacuum m hm lam hlam.le‖ = 1 ∧ phi4OSVacuum m hm lam hlam.le ≠ 0) ∧
    (∫ ω, wickActionLimitRep m hm ω ∂phi4Measure m hm lam hlam.le < 0 ∧
      phi4Measure m hm lam hlam.le ≠ gffMeasure m hm) ∧
    ((∫ ω, (ω (0, 0)) ^ 4 ∂phi4MeasureCutoff m hm 0 lam hlam.le) -
      3 * (∫ ω, (ω (0, 0)) ^ 2 ∂phi4MeasureCutoff m hm 0 lam hlam.le) ^ 2 < 0) :=
  ⟨fun p hp => by
      simpa only [neg_mul] using (integrable_exp_neg_wickActionLimit m hm (mul_nonneg hp hlam.le)).1,
   one_lt_phi4Partition m hm hlam,
   instIsProbabilityMeasure_phi4Measure m hm lam hlam.le,
   fun p hp => tendsto_integral_abs_exp_sub_pow m hm hlam.le p hp,
   fun _ _ hF hB => tendsto_integral_phi4MeasureCutoff m hm hlam.le hF hB,
   fun _ _ hF hB => phi4_2d_os_reflection_positivity m hm hlam.le hF hB,
   ⟨phi4OSVacuum_norm m hm lam hlam.le, phi4OSVacuum_ne_zero m hm lam hlam.le⟩,
   ⟨integral_wickActionLimitRep_phi4_neg m hm hlam, phi4Measure_ne_gffMeasure m hm hlam⟩,
   phi4_zeroMode_lebowitz_neg m hm hlam⟩

end

end SymmetryPhysics.QFT2D.Phi42D
