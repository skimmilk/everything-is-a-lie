/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.UnifiedOccamCompiler
import EverythingIsALie.Foundations.RGAndLikelihood.ElectroweakSirlinForwardMap

/-!
# Lie-vs-Structureless Multi-Domain Benchmark Suite (`α = 0.05` Pre-Registered & Dual-Run)

Scores Lie-group symmetries against `StructurelessBaseline` under a single pre-registered `α = 0.05`
(`chi2CritOfDof`) pipeline, active look-elsewhere / MDL volume bounds, and the direct-readings-only
vs full dual-run split (`runWithDirectOnlySplit`):

1. **B1 (`rawDirect` — Electric-Charge Neutrality, `SM + ν_R` Dirac vs Majorana, & Oscillations):**
   - Classifies all 3 rays of 5-charge SM anomaly cancellation (`sm_one_gen_anomaly_branches`),
     rejecting Branch 2 (`(-1, 0, 1)`).
   - Classifies the 6-charge `SM + ν_R` anomaly + Dirac Yukawa system (`sm_plus_nuR_anomaly_branches`)
     as `Y = t • Y_SM + ε • Y_{B-L}`: **Dirac `SM + ν_R`** (`paramsOn = 1`, `127` bits) sweeps
     `{(u, 0, -u) | u ≠ 1}`, fits neutrality (`u = 0`) and oscillations (`Δm² > 0`), but has unit-box
     chance-fit fraction `≥ 8 × 10⁻³⁴ > 0.05 · 2⁻¹²⁷` (Stage-1 PASS, fails Stage-2 MDL);
     **Majorana `SM + ν_R`** (`ν_R ν_R` ⇒ `2 Y_ν = 0 ⇒ ε = 0`, `smPlusNuR_majorana_kills_BmL`)
     restores `{0}` (`paramsOn = 0`, `1.087 × 10⁻⁵³ ≪ 0.05 · 2⁻¹²⁷`) while remaining compatible with
     direct neutrino oscillations (`Δm²₂₁ > 0`, which rejects `Lie_SM_NoNuR`).
2. **B2 (`modelInferred` — CKM First-Row Unitarity):** fails PDG 2024 / FLAG 2024 (`χ² ≈ 5.12 > 3.84`).
3. **B3 (`rawDirect` — GMO Baryon Octet):** sole pre-registered decuplet-calibrated verdict
   (`gmoPreregisteredVerdict`) fails at `α = 0.05` (`χ² ≈ 4.04 > 3.84`); isospin-spread sensitivity
   check (`χ² ≈ 3.07`) quarantined separately.
4. **B4 (`modelInferred` — Electroweak `M_W`):** 1-loop + `O(α_s)` QCD Sirlin fails at `σ_2loop = 6 MeV`
   (`ElectroweakSirlinForwardMap.lean`); the `computed / encoded` 2-loop Awramik et al. (2004) map
   (`AwramikTwoLoopMW.lean`, `σ_th = 4 MeV`) passes PDG 2024 (`χ² ≈ 0.94 ≤ 3.84`) in the full run.
5. **Dual-Run Master Theorem (`lie_vs_structureless_master_benchmark`):** `runWithDirectOnlySplit`
   keeps ONLY `ChargeNeutrality_Hypercharge` and `GMO_BaryonOctet` in the direct-readings-only run.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## B1 (Lead, `rawDirect`): Charge Neutrality, `SM + ν_R` (Dirac vs Majorana) & Oscillations -/
/-- Exact 1-generation 5-charge SM gauge + mixed gravitational anomaly cancellation system. -/
def satisfiesOneGenSMAnomalies (Y : Fin 5 → ℝ) : Prop :=
  2 * Y 0 + Y 1 + Y 2 = 0 ∧ 3 * Y 0 + Y 3 = 0 ∧
  6 * Y 0 + 3 * Y 1 + 3 * Y 2 + 2 * Y 3 + Y 4 = 0 ∧
  6 * Y 0 ^ 3 + 3 * Y 1 ^ 3 + 3 * Y 2 ^ 3 + 2 * Y 3 ^ 3 + Y 4 ^ 3 = 0
/-- Complete algebraic classification of 5-charge 1-generation SM hypercharge anomaly solutions. -/
theorem sm_one_gen_anomaly_branches (Y : Fin 5 → ℝ) :
    satisfiesOneGenSMAnomalies Y ↔
      (∃ t : ℝ, Y = ![t / 6, -(2 * t / 3), t / 3, -(t / 2), t]) ∨
      (∃ t : ℝ, Y = ![t / 6, t / 3, -(2 * t / 3), -(t / 2), t]) ∨
      (∃ s : ℝ, Y = ![0, s, -s, 0, 0]) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hY2 : Y 2 = -2 * Y 0 - Y 1 := (by linarith); have hY3 : Y 3 = -3 * Y 0 := (by linarith); have hY4 : Y 4 = 6 * Y 0 := (by linarith)
    have hfac : (-18 : ℝ) * Y 0 * (Y 1 + 4 * Y 0) * (Y 1 - 2 * Y 0) = 0 := by have hsub := h4; rw [hY2, hY3, hY4] at hsub; linarith
    rcases mul_eq_zero.mp hfac with h01 | h1b
    · rcases mul_eq_zero.mp h01 with h0 | h1a
      · have hY0 : Y 0 = 0 := (by linarith); exact Or.inr (Or.inr ⟨Y 1, funext fun i => by fin_cases i <;> simp <;> linarith⟩)
      · exact Or.inl ⟨6 * Y 0, funext fun i => by fin_cases i <;> simp <;> linarith⟩
    · exact Or.inr (Or.inl ⟨6 * Y 0, funext fun i => by fin_cases i <;> simp <;> linarith⟩)
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨s, rfl⟩) <;> exact ⟨by simp; try ring, by simp; try ring, by simp; try ring, by simp; try ring⟩

/-- Exact 6-charge `SM + ν_R` anomaly + gauge-invariant Dirac Yukawa system with Higgs `Y_H`. -/
def satisfiesSMPlusNuRDirac (Y : Fin 6 → ℝ) : Prop :=
  2 * Y 0 + Y 1 + Y 2 = 0 ∧ 3 * Y 0 + Y 3 = 0 ∧
  6 * Y 0 + 3 * Y 1 + 3 * Y 2 + 2 * Y 3 + Y 4 + Y 5 = 0 ∧
  6 * Y 0 ^ 3 + 3 * Y 1 ^ 3 + 3 * Y 2 ^ 3 + 2 * Y 3 ^ 3 + Y 4 ^ 3 + Y 5 ^ 3 = 0 ∧
  ∃ Y_H : ℝ, -Y 0 - Y 1 = Y_H ∧ Y 0 + Y 2 = Y_H ∧ Y 3 + Y 4 = Y_H ∧ -Y 3 - Y 5 = Y_H

/-- **Exact 6-Charge `SM + ν_R` Anomaly + Dirac Yukawa Classification:**
solution space is the 2-parameter family `Y = t • Y_SM + ε • Y_{B-L}` with `Y_H = t / 2`. -/
theorem sm_plus_nuR_anomaly_branches (Y : Fin 6 → ℝ) :
    satisfiesSMPlusNuRDirac Y ↔
      ∃ t ε : ℝ, Y = ![t / 6 + ε / 3, -(2 * t / 3) - ε / 3, t / 3 - ε / 3, -(t / 2) - ε, t + ε, ε] := by
  constructor
  · rintro ⟨_, hSU2, _, _, Y_H, hYu, hYd, hYe, hYν⟩
    exact ⟨2 * Y_H, Y 5, funext fun i => by fin_cases i <;> simp <;> linarith⟩
  · rintro ⟨t, ε, rfl⟩
    exact ⟨by simp; ring, by simp; ring, by simp; ring, by simp; ring,
      t / 2, by simp; ring, by simp; ring, by simp; ring, by simp⟩

noncomputable def qElectronL (Y : Fin 5 → ℝ) : ℝ := -(1 / 2) + Y 3
def qElectronR (Y : Fin 5 → ℝ) : ℝ := -Y 4
noncomputable def qNeutron (Y : Fin 5 → ℝ) : ℝ := -(1 / 2) + 3 * Y 0
def qHydrogen (Y : Fin 5 → ℝ) : ℝ := 3 * Y 0 + Y 3
noncomputable def qNeutrino (Y : Fin 5 → ℝ) : ℝ := 1 / 2 + Y 3

noncomputable def chargeRatioMap (Y : Fin 5 → ℝ) : Obs 3 :=
  ![qNeutron Y / (-qElectronL Y), qHydrogen Y / (-qElectronL Y), qNeutrino Y / (-qElectronL Y)]
noncomputable def chargeRatioMap6 (Y : Fin 6 → ℝ) : Obs 3 :=
  ![(-(1 / 2) + 3 * Y 0) / -(-(1 / 2) + Y 3), (3 * Y 0 + Y 3) / -(-(1 / 2) + Y 3), (1 / 2 + Y 3) / -(-(1 / 2) + Y 3)]
def chargeRatioMap_smPlusNuR_dirac (ε : ℝ) : Obs 3 := ![ε, 0, -ε]

/-- Real measured laboratory electric-charge neutrality dataset (`Obs 3`, 100% `rawDirect`, zero
stellar-model assumptions): published PDG 2024 `q_n = (-0.4 ± 1.1) × 10⁻²¹ e` (Baumann et al. 1988),
`q_p + q_e = (-0.1 ± 1.1) × 10⁻²¹ e` (Bressi et al. 2011), and GEMMA reactor `|q_ν| ≤ 1.5 × 10⁻¹² e`. -/
def chargeNeutralityDataset : TaggedMeasurement 3 where
  base := { mean := ![-(4 / (10 ^ 22 : ℚ)), -(1 / (10 ^ 22 : ℚ)), 0],
            sigma := ![11 / (10 ^ 22 : ℚ), 11 / (10 ^ 22 : ℚ), 15 / (10 ^ 13 : ℚ)],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := fun _ => 0; sigmaTh_nonneg := fun _ => le_rfl; tags := ![.neutronCharge, .hydrogenAtomCharge, .neutrinoCharge]
  provenance := ![.rawDirect "Baumann et al. 1988, Phys. Rev. D 37, 3107; PDG 2024",
    .rawDirect "Bressi et al. 2011, Phys. Rev. A 83, 052101; PDG 2024",
    .rawDirect "PDG 2024 / GEMMA reactor nu_e-e scattering (Beda et al. 2013, Studenikin 2014)"]
  limits := [neutrinoChargeLimit]

/-- Direct neutrino-oscillation mass-splitting bound `Δm²₂₁ ≥ 6.92 × 10⁻⁵ eV²` (Super-K / SNO / KamLAND / NuFIT 6.0, `rawDirect`). -/
def neutrinoOscillationDm2Limit : OneSidedLimit :=
  ⟨"Direct neutrino oscillation Delta m^2_21 > 0", .custom "delta_m2_21_eV2", .lower, 692 / 10000000, "3σ",
   .rawDirect "Super-K / SNO / KamLAND / NuFIT 6.0 (arXiv:2410.05380)"⟩

/-- Charge-neutrality + direct neutrino-oscillation dataset (100% `rawDirect`). -/
def chargeNeutralityOscDataset : TaggedMeasurement 3 :=
  { chargeNeutralityDataset with limits := chargeNeutralityDataset.limits ++ [neutrinoOscillationDm2Limit] }

def branch2ChargeSet : Set (Obs 3) := {y | ∃ s : ℝ, y = chargeRatioMap ![0, s, -s, 0, 0]}
def chiralAnomalyChargeSet : Set (Obs 3) := {y | ∃ Y, satisfiesOneGenSMAnomalies Y ∧ qElectronL Y ≠ 0 ∧ y = chargeRatioMap Y}
def smVectorlikeChargeSet : Set (Obs 3) := {y | ∃ Y, satisfiesOneGenSMAnomalies Y ∧ qElectronL Y = qElectronR Y ∧ y = chargeRatioMap Y}
def smPlusNuRDiracChargeSet : Set (Obs 3) := {y | ∃ Y, satisfiesSMPlusNuRDirac Y ∧ -(1 / 2) + Y 3 = -Y 4 ∧ -(1 / 2) + Y 3 ≠ 0 ∧ y = chargeRatioMap6 Y}
def smPlusNuRMajoranaChargeSet : Set (Obs 3) := {y | ∃ Y, satisfiesSMPlusNuRDirac Y ∧ -(1 / 2) + Y 3 = -Y 4 ∧ 2 * Y 5 = 0 ∧ y = chargeRatioMap6 Y}

private lemma lineChargeSet_params_one (S : Set (Obs 3))
    (hsub : S ⊆ Set.range (fun u : Fin 1 → ℝ => ![u 0, 0, -u 0]))
    (hopen : ∀ u ∈ Set.Ioo (-(1 : ℝ)) 1, (![u, 0, -u] : Obs 3) ∈ S) :
    paramsOn id S = 1 ∧ testedPredictionsOn 3 0 id S = 2 ∧ volume S = 0 := by
  let lineMap : (Fin 1 → ℝ) → Obs 3 := fun u => ![u 0, 0, -u 0]
  have hdiff : Differentiable ℝ lineMap := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_apply 0
    · exact differentiable_const 0
    · exact (differentiable_apply 0).neg
  have hup : paramsOn id S ≤ 1 := (paramDim_mono (by simpa using hsub)).trans (by simpa [paramsOn, params] using params_le_input_dim lineMap hdiff)
  let π0 : Obs 3 → Obs 1 := fun y _ => y 0
  have hπ0 : Differentiable ℝ π0 := by rw [differentiable_pi]; intro _; exact differentiable_apply 0
  have hnhds : π0 '' S ∈ 𝓝 (0 : Obs 1) :=
    Filter.mem_of_superset ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage (continuous_apply 0) |>.mem_nhds
      (by simp : (0 : Obs 1) ∈ (fun z : Obs 1 => z 0) ⁻¹' Set.Ioo (-1 : ℝ) 1)) fun z hz =>
      ⟨![z 0, 0, -z 0], hopen (z 0) hz, funext fun i => by fin_cases i; rfl⟩
  have hlow : 1 ≤ paramsOn id S := (paramDim_eq_of_mem_nhds hnhds).symm.trans_le (by simpa [paramsOn] using paramDim_image_le _ hπ0)
  have hp : paramsOn id S = 1 := by omega
  have ht : testedParamsOn 3 0 id S = 1 := by rw [testedParams_zero_eq]; exact hp
  exact ⟨hp, (futurePredictionsOn_eq_of_exact hp ht).1, volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id S < 3 by omega))⟩

private lemma chargeNeutrality_sigma_eq (i : Fin 3) :
    chargeNeutralityDataset.toMeasurementWithTh.sigma i = ((chargeNeutralityDataset.base.sigma i : ℚ) : ℝ) := by
  have hsq := Measurement.sigma_withTheoryError_sq chargeNeutralityDataset.base.toMeasurement
    (fun j => (chargeNeutralityDataset.sigmaTh j : ℝ)) (fun j => by exact_mod_cast chargeNeutralityDataset.sigmaTh_nonneg j) i
  have h0 : (chargeNeutralityDataset.sigmaTh i : ℝ) = 0 := by simp [chargeNeutralityDataset]
  have hpos := chargeNeutralityDataset.toMeasurementWithTh.sigma_pos i
  have hb : (0 : ℝ) < (chargeNeutralityDataset.base.sigma i : ℚ) := by exact_mod_cast chargeNeutralityDataset.base.sigma_pos i
  change chargeNeutralityDataset.toMeasurementWithTh.sigma i ^ 2 = ((chargeNeutralityDataset.base.sigma i : ℚ) : ℝ) ^ 2 + (chargeNeutralityDataset.sigmaTh i : ℝ) ^ 2 at hsq
  rw [h0] at hsq; nlinarith only [hsq, hpos, hb]

private lemma zero_mem_chargeNeutrality_confBox :
    (0 : Obs 3) ∈ confBox chargeNeutralityDataset.toMeasurementWithTh 1 := by
  intro i; dsimp only; rw [chargeNeutrality_sigma_eq i]
  fin_cases i <;> (simp [TaggedMeasurement.toMeasurementWithTh, Measurement.withTheoryError, RatMeasurement.toMeasurement, chargeNeutralityDataset]; norm_num)

/-- **5-Charge Anomaly Branch Behavior & Rejection of Branch 2.** -/
theorem anomaly_charge_branches_classification :
    branch2ChargeSet = {![(-1 : ℝ), 0, 1]} ∧
    Disjoint branch2ChargeSet (confBox chargeNeutralityDataset.toMeasurementWithTh 1) ∧
    (∀ s : ℝ, qElectronL ![0, s, -s, 0, 0] ≠ qElectronR ![0, s, -s, 0, 0]) ∧
    (paramsOn id chiralAnomalyChargeSet = 1 ∧
      testedPredictionsOn 3 0 id chiralAnomalyChargeSet = 2 ∧ volume chiralAnomalyChargeSet = 0) ∧
    smVectorlikeChargeSet = {0} ∧
    (paramsOn id smVectorlikeChargeSet = 0 ∧
      testedPredictionsOn 3 0 id smVectorlikeChargeSet = 3 ∧ volume smVectorlikeChargeSet = 0) := by
  have hb2_eval : ∀ s : ℝ, chargeRatioMap ![0, s, -s, 0, 0] = ![(-1 : ℝ), 0, 1] := fun s =>
    funext fun i => by fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL]
  have hb2_eq : branch2ChargeSet = {![(-1 : ℝ), 0, 1]} := by
    ext y; simp only [branch2ChargeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨s, hs⟩ => hs.trans (hb2_eval s), fun hy => ⟨0, hy.trans (hb2_eval 0).symm⟩⟩
  have hb2_disj : Disjoint branch2ChargeSet (confBox chargeNeutralityDataset.toMeasurementWithTh 1) := by
    rw [hb2_eq, Set.disjoint_singleton_left]; intro hmem
    have h0 := hmem 0; dsimp only at h0; rw [chargeNeutrality_sigma_eq 0] at h0
    simp [TaggedMeasurement.toMeasurementWithTh, Measurement.withTheoryError, RatMeasurement.toMeasurement, chargeNeutralityDataset] at h0; norm_num at h0
  have hb2_noDirac : ∀ s : ℝ, qElectronL ![0, s, -s, 0, 0] ≠ qElectronR ![0, s, -s, 0, 0] := fun s => by simp [qElectronL, qElectronR]
  have hch := lineChargeSet_params_one chiralAnomalyChargeSet
    (by rintro _ ⟨Y, hAnom, _, rfl⟩
        exact ⟨![qNeutron Y / (-qElectronL Y)], funext fun i => by
          fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL]
          · rw [hAnom.2.1, zero_div]
          · rw [show -(2⁻¹ : ℝ) + 3 * Y 0 = -(2⁻¹ + Y 3) by linarith [hAnom.2.1]]; ring⟩)
    (fun u hu => by
      set t : ℝ := (1 + u) / (1 - u); have h1u : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      refine ⟨![t / 6, -(2 * t / 3), t / 3, -(t / 2), t], (sm_one_gen_anomaly_branches _).mpr (Or.inl ⟨t, rfl⟩), ?_, ?_⟩
      · simp only [qElectronL, Matrix.cons_val]
        rw [show -(1 / 2 : ℝ) + -(t / 2) = -1 / (1 - u) by dsimp [t]; field_simp [h1u]; ring]; exact div_ne_zero (by norm_num) h1u
      · funext i; fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL] <;> (dsimp [t]; field_simp [h1u]; ring))
  have hsm_eq : smVectorlikeChargeSet = {0} := by
    ext y; simp only [smVectorlikeChargeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, hAnom, hvec, rfl⟩
      rcases (sm_one_gen_anomaly_branches Y).mp hAnom with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨s, rfl⟩
      · have ht : t = 1 := by simp [qElectronL, qElectronR] at hvec; linarith
        subst ht; funext i; fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL] <;> norm_num
      · have ht : t = 1 := by simp [qElectronL, qElectronR] at hvec; linarith
        subst ht; funext i; fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL] <;> norm_num
      · exact absurd hvec (hb2_noDirac s)
    · rintro rfl
      exact ⟨![1 / 6, -(2 / 3), 1 / 3, -(1 / 2), 1], (sm_one_gen_anomaly_branches _).mpr (Or.inl ⟨1, by funext i; fin_cases i <;> simp⟩),
        by simp [qElectronL, qElectronR]; norm_num,
        funext fun i => by fin_cases i <;> simp [chargeRatioMap, qNeutron, qHydrogen, qNeutrino, qElectronL] <;> norm_num⟩
  have hsm_p : paramsOn id smVectorlikeChargeSet = 0 := by rw [hsm_eq]; unfold paramsOn; rw [Set.image_id]; exact paramDim_singleton 0
  have hsm_t : testedParamsOn 3 0 id smVectorlikeChargeSet = 0 := by rw [testedParams_zero_eq]; exact hsm_p
  exact ⟨hb2_eq, hb2_disj, hb2_noDirac, hch, hsm_eq, ⟨hsm_p, (futurePredictionsOn_eq_of_exact hsm_p hsm_t).1,
    volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id _ < 3 by omega))⟩⟩

/-- **Dirac `SM + ν_R` Output Dimension (`paramsOn = 1 < 3`, `2` Tested Predictions, `volume = 0`):**
without a Majorana mass term `ν_R ν_R`, the `B - L` shift `ε` sweeps `{(u, 0, -u)}`. -/
theorem smPlusNuR_dirac_params_and_volume :
    smPlusNuRDiracChargeSet ⊆ Set.range chargeRatioMap_smPlusNuR_dirac ∧
      paramsOn id smPlusNuRDiracChargeSet = 1 ∧
      testedPredictionsOn 3 0 id smPlusNuRDiracChargeSet = 2 ∧
      volume smPlusNuRDiracChargeSet = 0 := by
  have hsub : smPlusNuRDiracChargeSet ⊆ Set.range chargeRatioMap_smPlusNuR_dirac := by
    rintro _ ⟨Y, hAnom, _, _, rfl⟩
    exact ⟨(-(1 / 2) + 3 * Y 0) / -(-(1 / 2) + Y 3), funext fun i => by
      fin_cases i <;> simp [chargeRatioMap_smPlusNuR_dirac, chargeRatioMap6]
      · rw [hAnom.2.1, zero_div]
      · rw [show -(2⁻¹ : ℝ) + 3 * Y 0 = -(2⁻¹ + Y 3) by linarith [hAnom.2.1]]; ring⟩
  exact ⟨hsub, lineChargeSet_params_one smPlusNuRDiracChargeSet
    (fun y hy => let ⟨u, hu⟩ := hsub hy; ⟨![u], hu⟩)
    (fun u hu => by
      set ε : ℝ := u / (1 - u); have h1u : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
      refine ⟨![1 / 6 + ε / 3, -(2 / 3) - ε / 3, 1 / 3 - ε / 3, -(1 / 2) - ε, 1 + ε, ε],
        (sm_plus_nuR_anomaly_branches _).mpr ⟨1, ε, by funext i; fin_cases i <;> simp⟩, by simp; ring, ?_, ?_⟩
      · simp only [Matrix.cons_val]
        rw [show -(1 / 2 : ℝ) + (-(1 / 2) - ε) = -1 / (1 - u) by dsimp [ε]; field_simp [h1u]; ring]
        exact div_ne_zero (by norm_num) h1u
      · funext i; fin_cases i <;> simp [chargeRatioMap6] <;> (dsimp [ε]; field_simp [h1u]; ring))⟩

/-- Unit-cube thickening of the 1D Dirac `SM + ν_R` line `{(u, 0, -u)}` by the laboratory neutrality box. -/
def diracUnitBoxThickening : Set (Obs 3) :=
  {y | (∀ i, |y i| ≤ 1) ∧ ∃ u : ℝ, |y 0 - u| ≤ 11 / 10 ^ 22 ∧ |y 1| ≤ 11 / 10 ^ 22 ∧ |y 2 + u| ≤ 15 / 10 ^ 13}

/-- **Dirac `SM + ν_R` Fits Neutrality (Stage-1 PASS) Without Clearing Its 127-Bit MDL Bar:**
`0 ∈ smPlusNuRDiracChargeSet`, and its unit-box thickening fraction is `≥ 8 × 10⁻³⁴ > 0.05 · 2⁻¹²⁷`. -/
theorem smPlusNuR_dirac_fits_neutrality :
    (0 : Obs 3) ∈ smPlusNuRDiracChargeSet ∧
    (smPlusNuRDiracChargeSet ∩ confBox chargeNeutralityDataset.toMeasurementWithTh 1).Nonempty ∧
    ENNReal.ofReal ((8 / 10 ^ 34 : ℚ) : ℝ) ≤
      volume diracUnitBoxThickening / volume (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) ∧
    ((1 / 20 : ℚ) * (1 / 2 ^ 127) < 8 / 10 ^ 34) := by
  have h0 : (0 : Obs 3) ∈ smPlusNuRDiracChargeSet :=
    ⟨![1 / 6, -(2 / 3), 1 / 3, -(1 / 2), 1, 0],
      (sm_plus_nuR_anomaly_branches _).mpr ⟨1, 0, by funext i; fin_cases i <;> simp⟩,
      by simp; norm_num, by simp,
      funext fun i => by fin_cases i <;> simp [chargeRatioMap6] <;> norm_num⟩
  have hvol : ENNReal.ofReal ((8 / 10 ^ 34 : ℚ) : ℝ) ≤
      volume diracUnitBoxThickening / volume (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]]
    let T : Obs 3 →ₗ[ℝ] Obs 3 := Matrix.toLin' M
    let B : Set (Obs 3) := Set.pi Set.univ ![Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Set.Icc (-(11 / 10 ^ 22 : ℝ)) (11 / 10 ^ 22), Set.Icc (-(15 / 10 ^ 13 : ℝ)) (15 / 10 ^ 13)]
    have hsub : T '' B ⊆ diracUnitBoxThickening := by
      rintro _ ⟨w, hw, rfl⟩
      have hw0 := hw 0 (Set.mem_univ _); have hw1 := hw 1 (Set.mem_univ _); have hw2 := hw 2 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc] at hw0 hw1 hw2
      have hT : ∀ i, T w i = ![w 0, w 1, -w 0 + w 2] i := fun i => by
        dsimp only [T]; rw [Matrix.toLin'_apply]
        fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      refine ⟨fun i => by rw [hT i]; fin_cases i <;> (simp [abs_le]; constructor <;> linarith), w 0, ?_, ?_, ?_⟩
      · rw [hT 0]; simp; norm_num
      · rw [hT 1]; simp only [Matrix.cons_val_one, abs_le]; exact hw1
      · rw [hT 2]; simp only [Matrix.cons_val, show -w 0 + w 2 + w 0 = w 2 by ring, abs_le]; exact hw2
    have hdet : LinearMap.det T = 1 := by rw [LinearMap.det_toLin', Matrix.det_fin_three]; simp [M]
    have hvolB : volume (T '' B) = ENNReal.ofReal (66 / 10 ^ 34 : ℝ) := by
      rw [Measure.addHaar_image_linearMap, hdet]; simp only [abs_one, ENNReal.ofReal_one, one_mul]
      rw [volume_pi_pi, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
    have hvolU : volume (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 8 := by
      rw [volume_pi_pi, Fin.prod_univ_three]; simp only [Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
    rw [hvolU, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofReal_ne_top)]
    calc ENNReal.ofReal ((8 / 10 ^ 34 : ℚ) : ℝ) * ENNReal.ofReal 8
        ≤ ENNReal.ofReal (66 / 10 ^ 34 : ℝ) := by rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = volume (T '' B) := hvolB.symm
      _ ≤ volume diracUnitBoxThickening := measure_mono hsub
  exact ⟨h0, ⟨0, h0, zero_mem_chargeNeutrality_confBox⟩, hvol, by norm_num⟩

/-- **Majorana `ν_R ν_R` Quantization Theorem (`smPlusNuR_majorana_kills_BmL`):**
requiring `ν_R ν_R` imposes `2 Y_ν = 0 ⇒ ε = 0`, restoring `{0}` (`paramsOn = 0 < 3`, `3` tested
predictions, `volume = 0`, `α = 0.05` lab chance-fit `1.087 × 10⁻⁵³ ≪ 0.05 · 2⁻¹²⁷`). -/
theorem smPlusNuR_majorana_kills_BmL :
    (∀ Y, satisfiesSMPlusNuRDirac Y → 2 * Y 5 = 0 →
      ∃ t : ℝ, Y = ![t / 6, -(2 * t / 3), t / 3, -(t / 2), t, 0]) ∧
    smPlusNuRMajoranaChargeSet = {0} ∧ paramsOn id smPlusNuRMajoranaChargeSet = 0 ∧
    testedPredictionsOn 3 0 id smPlusNuRMajoranaChargeSet = 3 ∧ volume smPlusNuRMajoranaChargeSet = 0 ∧
    ((599 / 100 : ℚ) * (11 / 10 ^ 22) * (11 / 10 ^ 22) * (15 / 10 ^ 13) < (1 / 20 : ℚ) * (1 / 2 ^ 127)) := by
  have hkill : ∀ Y, satisfiesSMPlusNuRDirac Y → 2 * Y 5 = 0 →
      ∃ t : ℝ, Y = ![t / 6, -(2 * t / 3), t / 3, -(t / 2), t, 0] := by
    intro Y hAnom hMaj; obtain ⟨t, ε, rfl⟩ := (sm_plus_nuR_anomaly_branches Y).mp hAnom
    have hε : ε = 0 := by simp at hMaj; linarith
    subst hε; exact ⟨t, funext fun i => by fin_cases i <;> simp⟩
  have hmaj_eq : smPlusNuRMajoranaChargeSet = {0} := by
    ext y; simp only [smPlusNuRMajoranaChargeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, hAnom, hvec, hMaj, rfl⟩; obtain ⟨t, rfl⟩ := hkill Y hAnom hMaj
      have ht : t = 1 := by simp at hvec; linarith
      subst ht; funext i; fin_cases i <;> simp [chargeRatioMap6] <;> norm_num
    · rintro rfl
      exact ⟨![1 / 6, -(2 / 3), 1 / 3, -(1 / 2), 1, 0],
        (sm_plus_nuR_anomaly_branches _).mpr ⟨1, 0, by funext i; fin_cases i <;> simp⟩,
        by simp; norm_num, by simp, funext fun i => by fin_cases i <;> simp [chargeRatioMap6] <;> norm_num⟩
  have hp : paramsOn id smPlusNuRMajoranaChargeSet = 0 := by rw [hmaj_eq]; unfold paramsOn; rw [Set.image_id]; exact paramDim_singleton 0
  have ht : testedParamsOn 3 0 id smPlusNuRMajoranaChargeSet = 0 := by rw [testedParams_zero_eq]; exact hp
  exact ⟨hkill, hmaj_eq, hp, (futurePredictionsOn_eq_of_exact hp ht).1,
    volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id _ < 3 by omega)), by norm_num⟩

def chargeNeutralityLookElsewhereSpec : LookElsewhereSpec := ⟨3, 0, 0, 1, 10 ^ 16, 1⟩

private lemma neutralityLimits_ok (f : OneSidedLimit → ℝ)
    (h0 : f neutrinoChargeLimit = 0) :
    ∀ L ∈ chargeNeutralityDataset.limits, L.satisfiedBy (f L) := by
  intro L hL; simp only [chargeNeutralityDataset, List.mem_singleton] at hL
  subst hL; rw [h0]; simp [neutrinoChargeLimit, OneSidedLimit.satisfiedBy]; norm_num

private noncomputable def mkChargePool (D : TaggedMeasurement 3) (hMean : D.toMeasurementWithTh = chargeNeutralityDataset.toMeasurementWithTh)
    (noNuROk : Bool) (hNoNuR : noNuROk = true ↔ ∀ L ∈ D.limits, L.satisfiedBy 0)
    (hMajLim : ∀ L ∈ D.limits, L.satisfiedBy (if L.tag == .custom "delta_m2_21_eV2" then 749 / 10000000 else 0))
    (hB2Lim : ¬ ∀ L ∈ D.limits, L.satisfiedBy (if L.tag == .hydrogenAtomCharge then 0 else 1)) :
    List (CertifiedUnifiedCandidate 3 0 D D.toMeasurementWithTh .alpha005) :=
  let hcov : canScoreModel D.measuredTags D.measuredTags = true := (canScoreModel_eq_true_iff _ _).mpr fun _ h => h
  let h0box : (0 : Obs 3) ∈ confBox D.toMeasurementWithTh 1 := hMean ▸ zero_mem_chargeNeutrality_confBox
  [mkStructurelessCandidate 3 0 D D.toMeasurementWithTh .alpha005 false,
   ⟨⟨"Lie_SM_NoNuR", true, 3, 0, 0, 0, true, true, noNuROk, true, none, none⟩, D.measuredTags, smVectorlikeChargeSet,
    fun _ => 0, false, ⟨rfl, rfl⟩, anomaly_charge_branches_classification.2.2.2.2.2.1,
    by rw [testedParams_zero_eq]; exact anomaly_charge_branches_classification.2.2.2.2.2.1, hcov.symm, hNoNuR,
    by simp only [Bool.false_eq_true, ↓reduceIte, true_iff, testedProj_zero_id, Set.image_id, anomaly_charge_branches_classification.2.2.2.2.1]
       exact ⟨0, Set.mem_singleton 0, h0box⟩, fun _ h => by cases h⟩,
   ⟨⟨"Lie_SM_PlusNuR_Majorana", true, 3, 0, 0, 0, true, true, true, true, none, none⟩, D.measuredTags, smPlusNuRMajoranaChargeSet,
    fun L => if L.tag == .custom "delta_m2_21_eV2" then 749 / 10000000 else 0, false, ⟨rfl, rfl⟩,
    smPlusNuR_majorana_kills_BmL.2.2.1, by rw [testedParams_zero_eq]; exact smPlusNuR_majorana_kills_BmL.2.2.1,
    hcov.symm, by simp only [true_iff]; exact hMajLim,
    by simp only [Bool.false_eq_true, ↓reduceIte, true_iff, testedProj_zero_id, Set.image_id, smPlusNuR_majorana_kills_BmL.2.1]
       exact ⟨0, Set.mem_singleton 0, h0box⟩, fun _ h => by cases h⟩,
   ⟨⟨"Lie_SM_PlusNuR_Dirac", true, 3, 0, 1, 1, true, true, true, true, none, none⟩, D.measuredTags, smPlusNuRDiracChargeSet,
    fun L => if L.tag == .custom "delta_m2_21_eV2" then 749 / 10000000 else 0, false, ⟨rfl, rfl⟩,
    smPlusNuR_dirac_params_and_volume.2.1, by rw [testedParams_zero_eq]; exact smPlusNuR_dirac_params_and_volume.2.1,
    hcov.symm, by simp only [true_iff]; exact hMajLim,
    by simp only [Bool.false_eq_true, ↓reduceIte, true_iff, testedProj_zero_id, Set.image_id, hMean]
       exact smPlusNuR_dirac_fits_neutrality.2.1, fun _ h => by cases h⟩,
   ⟨⟨"Lie_AnomalyFree_Branch2_NeutralLepton", true, 3, 0, 0, 0, true, true, false, false, none, none⟩, D.measuredTags, branch2ChargeSet,
    fun L => if L.tag == .hydrogenAtomCharge then 0 else 1, false, ⟨rfl, rfl⟩,
    by rw [anomaly_charge_branches_classification.1]; unfold paramsOn; rw [Set.image_id]; exact paramDim_singleton _,
    by rw [testedParams_zero_eq, anomaly_charge_branches_classification.1]; unfold paramsOn; rw [Set.image_id]; exact paramDim_singleton _,
    hcov.symm, by simp only [Bool.false_eq_true, false_iff]; exact hB2Lim,
    by simp only [Bool.false_eq_true, ↓reduceIte, false_iff, testedProj_zero_id, Set.image_id, hMean]
       have h := anomaly_charge_branches_classification.2.1; rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at h; exact h,
    fun _ h => by cases h⟩]

/-- Certified 5-candidate pool on charge neutrality alone (`Lie_SM_NoNuR` & `Lie_SM_PlusNuR_Majorana`
tie at `0` dials; `Lie_SM_PlusNuR_Dirac` survives at `1` dial; Branch 2 is rejected). -/
noncomputable def chargeNeutralityPool :
    List (CertifiedUnifiedCandidate 3 0 chargeNeutralityDataset chargeNeutralityDataset.toMeasurementWithTh .alpha005) :=
  mkChargePool chargeNeutralityDataset rfl true
    (by simp only [true_iff]; exact neutralityLimits_ok _ rfl)
    (neutralityLimits_ok _ (by simp [neutrinoChargeLimit]))
    (fun h => by have hn := h neutrinoChargeLimit (by simp [chargeNeutralityDataset]); simp [neutrinoChargeLimit, OneSidedLimit.satisfiedBy] at hn; norm_num at hn)

/-- Certified 5-candidate pool on charge neutrality + direct neutrino oscillations (`Δm²₂₁ > 0`,
100% `rawDirect`): `Lie_SM_NoNuR` is rejected, leaving `Lie_SM_PlusNuR_Majorana` (`0` dials) as
sole minimum-`paramsOn` winner while `Lie_SM_PlusNuR_Dirac` (`1` dial) survives Stage 1. -/
noncomputable def chargeNeutralityOscPool :
    List (CertifiedUnifiedCandidate 3 0 chargeNeutralityOscDataset chargeNeutralityOscDataset.toMeasurementWithTh .alpha005) :=
  mkChargePool chargeNeutralityOscDataset rfl false
    (by simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨neutrinoOscillationDm2Limit, by simp [chargeNeutralityOscDataset], by simp [neutrinoOscillationDm2Limit, OneSidedLimit.satisfiedBy]⟩)
    (fun L hL => by
      have h3 := neutralityLimits_ok (fun L => if L.tag == .custom "delta_m2_21_eV2" then 749 / 10000000 else 0)
        (by simp [neutrinoChargeLimit])
      simp only [chargeNeutralityOscDataset, List.mem_append, List.mem_singleton] at hL
      rcases hL with hL | rfl
      · exact h3 L hL
      · simp [neutrinoOscillationDm2Limit, OneSidedLimit.satisfiedBy]; norm_num)
    (fun h => by have hn := h neutrinoChargeLimit (by simp [chargeNeutralityOscDataset, chargeNeutralityDataset]); simp [neutrinoChargeLimit, OneSidedLimit.satisfiedBy] at hn; norm_num at hn)

/-! ## B2 (`modelInferred`): CKM Unitarity & B3 (`rawDirect`): GMO Baryon Octet -/

def ckmTaggedDataset : TaggedMeasurement 3 where
  base := { mean := ![94803 / 100000, 5031 / 100000, 15 / 1000000], sigma := ![62 / 100000, 38 / 100000, 2 / 1000000],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := fun _ => 0; sigmaTh_nonneg := fun _ => le_rfl; tags := ![.ckmVudSq, .ckmVusSq, .ckmVubSq]
  provenance := fun _ => .modelInferred "nuclear superallowed β-decay + lattice QCD (FLAG 2024) + SM" "PDG 2024"
  limits := []

def ckmUnitarityMap (x : Fin 2 → ℝ) : Obs 3 := ![x 0, x 1, 1 - x 0 - x 1]

private lemma graphParams_eq {r : ℕ} (F : (Fin r → ℝ) → Obs (r + 1)) (hdiff : Differentiable ℝ F)
    (hcoord : ∀ x (i : Fin r), F x (Fin.castAdd 1 i) = x i) :
    paramsOn id (Set.range F) = r ∧ volume (Set.range F) = 0 := by
  have hup : paramsOn id (Set.range F) ≤ r := by simpa [paramsOn, params] using params_le_input_dim F hdiff
  have hsurj : testedProj r 1 '' Set.range F = Set.univ := Set.eq_univ_of_forall fun z => ⟨F z, ⟨z, rfl⟩, funext fun i => hcoord z i⟩
  have hlow : r ≤ paramsOn id (Set.range F) :=
    (paramDim_univ (n := r)).symm.trans_le (by rw [← hsurj]; simpa [paramsOn] using paramDim_image_le _ (testedProj_differentiable r 1))
  have hp : paramsOn id (Set.range F) = r := by omega
  exact ⟨hp, volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id _ < r + 1 by omega))⟩

/-- Exact pre-registered `α = 0.05` failure of 3-generation CKM unitarity (`χ²_min ≈ 5.12 > 3.84`). -/
theorem ckmUnitarity_params_and_fails_alpha005 :
    paramsOn id (Set.range ckmUnitarityMap) = 2 ∧ volume (Set.range ckmUnitarityMap) = 0 ∧
      Disjoint (Set.range ckmUnitarityMap)
        (chi2Ellipsoid ckmTaggedDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) := by
  have hdiff : Differentiable ℝ ckmUnitarityMap := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_apply 0
    · exact differentiable_apply 1
    · exact ((differentiable_const 1).sub (differentiable_apply 0)).sub (differentiable_apply 1)
  have ⟨hp, hvol⟩ := graphParams_eq ckmUnitarityMap hdiff (fun x i => by fin_cases i <;> rfl)
  refine ⟨hp, hvol, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨_, ⟨x, rfl⟩, hchi⟩; rw [mem_chi2Ellipsoid_thresholdRadius_iff] at hchi
  have hcs := chi2_tagged_ge_of_linear_constraint ckmTaggedDataset (fun _ => 1) 1 (y := ckmUnitarityMap x) (by simp [Fin.sum_univ_three, ckmUnitarityMap])
  set ch : ℝ := chi2 ckmTaggedDataset.toMeasurementWithTh (ckmUnitarityMap x)
  simp only [Fin.sum_univ_three, ckmTaggedDataset, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hcs
  norm_num [chi2CritOfDof] at hchi hcs; nlinarith

noncomputable def ckmPool :
    List (CertifiedUnifiedCandidate 3 0 ckmTaggedDataset ckmTaggedDataset.toMeasurementWithTh .alpha005) :=
  [mkStructurelessCandidate 3 0 _ _ .alpha005 true,
   ⟨⟨"Lie_CKM_3gen_Unitarity", true, 3, 0, 2, 2, true, true, true, false, none, none⟩, ckmTaggedDataset.measuredTags,
    Set.range ckmUnitarityMap, fun L => (L.bound : ℝ), true, ⟨rfl, rfl⟩, ckmUnitarity_params_and_fails_alpha005.1,
    by rw [testedParams_zero_eq]; exact ckmUnitarity_params_and_fails_alpha005.1, by decide, by simp [ckmTaggedDataset],
    by simp only [↓reduceIte, Bool.false_eq_true, false_iff, testedProj_zero_id, Set.image_id]
       have h := ckmUnitarity_params_and_fails_alpha005.2.2; rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at h; exact h,
    fun _ h => by cases h⟩]

def decupletR1 : ℚ := (13846 / 10 - 1232) - (15334 / 10 - 13846 / 10)
def decupletR2 : ℚ := (15334 / 10 - 13846 / 10) - (167245 / 100 - 15334 / 10)
def decupletSigmaMultSq : ℚ := (decupletR1 ^ 2 + decupletR2 ^ 2) / 12

def gmoRawDataset : TaggedMeasurement 4 where
  base := { mean := ![93892 / 100, 111568 / 100, 119315 / 100, 131829 / 100], sigma := ![1 / 100, 1 / 100, 5 / 100, 2 / 10],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := fun _ => 0; sigmaTh_nonneg := fun _ => le_rfl
  tags := ![.baryonMassN, .baryonMassLambda, .baryonMassSigma, .baryonMassXi]
  provenance := fun _ => .rawDirect "PDG 2024 isospin-averaged baryon-octet masses"
  limits := []

noncomputable def gmoDecupletCalibratedMeas : Measurement 4 :=
  gmoRawDataset.base.toMeasurement.withTheoryVar (fun _ => (decupletSigmaMultSq : ℝ)) (fun _ => by unfold decupletSigmaMultSq decupletR1 decupletR2; norm_num)

noncomputable def gmoBaryonMap (x : Fin 3 → ℝ) : Obs 4 := ![x 0, x 1, x 2, (3 / 2) * x 1 + (1 / 2) * x 2 - x 0]
def gmoCoeffs : Fin 4 → ℝ := ![2, -3, -1, 2]
noncomputable def gmoQuarterCoeffs : Fin 4 → ℝ := ![1 / 2, -(3 / 4), -(1 / 4), 1 / 2]

/-- **SOLE Pre-Registered Gell-Mann–Okubo Verdict (`α = 0.05`):** fails both without theory error
(`χ² ≈ 4054`) and under decuplet calibration (`σ_mult² = 43801/4800 MeV²`, `χ² ≈ 4.04 > 3.84`). -/
theorem gmoPreregisteredVerdict :
    decupletSigmaMultSq = 43801 / 4800 ∧
      (∀ (M : Measurement 4),
        (0 - ∑ i, gmoCoeffs i * M.mean i) ^ 2 / (∑ i, gmoCoeffs i ^ 2 * M.sigma i ^ 2) =
        (0 - ∑ i, gmoQuarterCoeffs i * M.mean i) ^ 2 / (∑ i, gmoQuarterCoeffs i ^ 2 * M.sigma i ^ 2)) ∧
      paramsOn id (Set.range gmoBaryonMap) = 3 ∧ volume (Set.range gmoBaryonMap) = 0 ∧
      Disjoint (Set.range gmoBaryonMap) (chi2Ellipsoid gmoRawDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) ∧
      Disjoint (Set.range gmoBaryonMap) (chi2Ellipsoid gmoDecupletCalibratedMeas (chi2ThresholdRadius 1 .alpha005)) := by
  have hmult : decupletSigmaMultSq = 43801 / 4800 := by unfold decupletSigmaMultSq decupletR1 decupletR2; norm_num
  have hnorm : ∀ (M : Measurement 4),
      (0 - ∑ i, gmoCoeffs i * M.mean i) ^ 2 / (∑ i, gmoCoeffs i ^ 2 * M.sigma i ^ 2) =
      (0 - ∑ i, gmoQuarterCoeffs i * M.mean i) ^ 2 / (∑ i, gmoQuarterCoeffs i ^ 2 * M.sigma i ^ 2) := fun M => by
    have hc : gmoCoeffs = fun i => (4 : ℝ) * gmoQuarterCoeffs i := funext fun i => by fin_cases i <;> simp [gmoCoeffs, gmoQuarterCoeffs] <;> norm_num
    rw [hc]; simpa using chi2_hyperplane_scale_invariant M gmoQuarterCoeffs 0 4 (by norm_num)
  have hdiff : Differentiable ℝ gmoBaryonMap := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_apply 0
    · exact differentiable_apply 1
    · exact differentiable_apply 2
    · exact (((differentiable_const (3 / 2 : ℝ)).mul (differentiable_apply 1)).add ((differentiable_const (1 / 2 : ℝ)).mul (differentiable_apply 2))).sub (differentiable_apply 0)
  have ⟨hp, hvol⟩ := graphParams_eq gmoBaryonMap hdiff (fun x i => by fin_cases i <;> rfl)
  have hgmoSum : ∀ x, ∑ i : Fin 4, gmoCoeffs i * gmoBaryonMap x i = 0 := fun x => by simp [Fin.sum_univ_four, gmoCoeffs, gmoBaryonMap]; ring
  have hfailRaw : Disjoint (Set.range gmoBaryonMap) (chi2Ellipsoid gmoRawDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, ⟨x, rfl⟩, hchi⟩; rw [mem_chi2Ellipsoid_thresholdRadius_iff] at hchi
    have hcs := chi2_tagged_ge_of_linear_constraint gmoRawDataset gmoCoeffs 0 (hgmoSum x)
    set ch : ℝ := chi2 gmoRawDataset.toMeasurementWithTh (gmoBaryonMap x)
    simp only [Fin.sum_univ_four, gmoRawDataset, gmoCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcs
    norm_num [chi2CritOfDof] at hchi hcs; nlinarith
  have hfailDec : Disjoint (Set.range gmoBaryonMap) (chi2Ellipsoid gmoDecupletCalibratedMeas (chi2ThresholdRadius 1 .alpha005)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, ⟨x, rfl⟩, hchi⟩; rw [mem_chi2Ellipsoid_thresholdRadius_iff] at hchi
    have hcs := chi2_ge_of_linear_constraint gmoDecupletCalibratedMeas gmoCoeffs 0 (hgmoSum x)
    have hsig : ∀ i, gmoDecupletCalibratedMeas.sigma i ^ 2 = (gmoRawDataset.base.sigma i : ℝ) ^ 2 + (decupletSigmaMultSq : ℝ) :=
      fun i => Measurement.sigma_withTheoryVar_sq _ _ _ i
    simp_rw [hsig] at hcs; set ch : ℝ := chi2 gmoDecupletCalibratedMeas (gmoBaryonMap x)
    simp only [Fin.sum_univ_four, gmoDecupletCalibratedMeas, Measurement.withTheoryVar, Measurement.withTheoryError,
      RatMeasurement.toMeasurement, gmoRawDataset, gmoCoeffs, hmult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcs
    norm_num [chi2CritOfDof] at hchi hcs; nlinarith
  exact ⟨hmult, hnorm, hp, hvol, hfailRaw, hfailDec⟩

noncomputable def gmoPool :
    List (CertifiedUnifiedCandidate 4 0 gmoRawDataset gmoDecupletCalibratedMeas .alpha005) :=
  [mkStructurelessCandidate 4 0 _ _ .alpha005 true,
   ⟨⟨"Lie_GMO_BaryonOctet", true, 4, 0, 3, 3, true, true, true, false, none, none⟩, gmoRawDataset.measuredTags,
    Set.range gmoBaryonMap, fun L => (L.bound : ℝ), true, ⟨rfl, rfl⟩, gmoPreregisteredVerdict.2.2.1,
    by rw [testedParams_zero_eq]; exact gmoPreregisteredVerdict.2.2.1, by decide, by simp [gmoRawDataset],
    by simp only [↓reduceIte, Bool.false_eq_true, false_iff, testedProj_zero_id, Set.image_id]
       have h := gmoPreregisteredVerdict.2.2.2.2.2; rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at h; exact h,
    fun _ h => by cases h⟩]

/-- **NON-PREREGISTERED Sensitivity Check ONLY (GMO Isospin-Multiplet Spread):**
adding intra-multiplet isospin spread `(0.65, 0.01, 2.0, 3.4)` MeV lowers `χ²_min` to `≈ 3.07 ≤ 3.84`. -/
theorem gmo_posthoc_isospin_sensitivity_check :
    let measIso : Measurement 4 :=
      ({ mean := ![93892 / 100, 111568 / 100, 119315 / 100, 131829 / 100], sigma := ![65 / 100, 1 / 100, 2, 34 / 10],
         sigma_pos := by intro i; fin_cases i <;> norm_num } : RatMeasurement 4).toMeasurement.withTheoryVar
        (fun _ => (decupletSigmaMultSq : ℝ)) (fun _ => by unfold decupletSigmaMultSq decupletR1 decupletR2; norm_num)
    (Set.range gmoBaryonMap ∩ chi2Ellipsoid measIso (chi2ThresholdRadius 1 .alpha005)).Nonempty := by
  dsimp only
  set measIso : Measurement 4 :=
    ({ mean := ![93892 / 100, 111568 / 100, 119315 / 100, 131829 / 100], sigma := ![65 / 100, 1 / 100, 2, 34 / 10],
       sigma_pos := by intro i; fin_cases i <;> norm_num } : RatMeasurement 4).toMeasurement.withTheoryVar
      (fun _ => (decupletSigmaMultSq : ℝ)) (fun _ => by unfold decupletSigmaMultSq decupletR1 decupletR2; norm_num)
  have hmult : decupletSigmaMultSq = 43801 / 4800 := gmoPreregisteredVerdict.1
  have hsig : ∀ i, measIso.sigma i ^ 2 = ((![65 / 100, 1 / 100, 2, 34 / 10] : Fin 4 → ℚ) i : ℝ) ^ 2 + (decupletSigmaMultSq : ℝ) :=
    fun i => Measurement.sigma_withTheoryVar_sq _ _ _ i
  have hV : 0 < ∑ i : Fin 4, gmoCoeffs i ^ 2 * measIso.sigma i ^ 2 := by simp_rw [hsig]; simp [Fin.sum_univ_four, gmoCoeffs, hmult]; norm_num
  obtain ⟨y, hy0, hychi⟩ := exists_linear_constraint_chi2_eq measIso gmoCoeffs 0 hV
  refine ⟨y, ⟨![y 0, y 1, y 2], funext fun i => by fin_cases i <;> simp [gmoBaryonMap]; simp [Fin.sum_univ_four, gmoCoeffs] at hy0; linarith⟩, ?_⟩
  rw [mem_chi2Ellipsoid_thresholdRadius_iff, hychi]; simp_rw [hsig]
  simp only [Fin.sum_univ_four, measIso, Measurement.withTheoryVar, Measurement.withTheoryError,
    RatMeasurement.toMeasurement, gmoCoeffs, hmult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [chi2CritOfDof]

/-! ## Dual-Run Multi-Domain Suite & Master Benchmark Theorem -/

/-- Full 5-domain benchmark suite: ONLY `ChargeNeutrality_Hypercharge` and `GMO_BaryonOctet` are
100% `rawDirect`; `Electroweak_Awramik_MW` (`m_t, Δα_had, α_s`), `CKM_FirstRow_Unitarity`, and
`GaugeCoupling_Unification` live in the full run under strict zero-model provenance. -/
noncomputable def fullBenchmarkSuite : List DomainBenchmarkReport :=
  [⟨"ChargeNeutrality_Hypercharge", runUnifiedOccamSelection (chargeNeutralityOscPool.map (·.summary)) .alpha005
      (hasModelInferredInput chargeNeutralityOscDataset) (inferredAssumptions chargeNeutralityOscDataset) chargeNeutralityLookElsewhereSpec⟩,
   ⟨"Electroweak_Awramik_MW", runUnifiedOccamSelection (awramikElectroweakPool.map (·.summary)) .alpha005
      (hasModelInferredInput awramikPDG2024Dataset) (inferredAssumptions awramikPDG2024Dataset) ⟨6, 5, 1, 1, 1, 1⟩⟩,
   ⟨"GMO_BaryonOctet", runUnifiedOccamSelection (gmoPool.map (·.summary)) .alpha005
      (hasModelInferredInput gmoRawDataset) (inferredAssumptions gmoRawDataset) ⟨4, 3, 1, 1, 1, 1⟩⟩,
   ⟨"CKM_FirstRow_Unitarity", runUnifiedOccamSelection (ckmPool.map (·.summary)) .alpha005
      (hasModelInferredInput ckmTaggedDataset) (inferredAssumptions ckmTaggedDataset) ⟨3, 2, 1, 1, 1, 1⟩⟩,
   ⟨"GaugeCoupling_Unification", runUnifiedOccamSelection (gaugeOnlyPool.map (·.summary)) .alpha3sigma
      (hasModelInferredInput pdg2024GaugeTaggedDataset) (inferredAssumptions pdg2024GaugeTaggedDataset) ⟨3, 3, 1, 1, 1, 1⟩⟩]

/-- Master dual-run benchmark (`α = 0.05` pre-registered): certifies the direct-readings-only vs
full split, 5-candidate neutrality & oscillation rankings (`SM + ν_R` Majorana sole `0`-dial
winner, Dirac `1`-dial Stage-1 survivor, `SM_NoNuR` rejected by `Δm² > 0`), 1-loop+QCD Sirlin
failure at `6 MeV`, passing 2-loop Awramik `M_W` full-run verdict, and GMO/CKM/gauge negatives. -/
theorem lie_vs_structureless_master_benchmark :
    let dual := runWithDirectOnlySplit fullBenchmarkSuite
    let repChargeOnly := runUnifiedOccamSelection (chargeNeutralityPool.map (·.summary)) .alpha005 (hasModelInferredInput chargeNeutralityDataset) (inferredAssumptions chargeNeutralityDataset) chargeNeutralityLookElsewhereSpec
    let repChargeOsc := runUnifiedOccamSelection (chargeNeutralityOscPool.map (·.summary)) .alpha005 (hasModelInferredInput chargeNeutralityOscDataset) (inferredAssumptions chargeNeutralityOscDataset) chargeNeutralityLookElsewhereSpec
    let repSirlin1Loop := runUnifiedOccamSelection (sirlinElectroweakPool.map (·.summary)) .alpha005 (hasModelInferredInput sirlinPDG2024Dataset) (inferredAssumptions sirlinPDG2024Dataset) ⟨7, 6, 1, 1, 1, 1⟩
    let repAwramik := runUnifiedOccamSelection (awramikElectroweakPool.map (·.summary)) .alpha005 (hasModelInferredInput awramikPDG2024Dataset) (inferredAssumptions awramikPDG2024Dataset) ⟨6, 5, 1, 1, 1, 1⟩
    let repGMO := runUnifiedOccamSelection (gmoPool.map (·.summary)) .alpha005 (hasModelInferredInput gmoRawDataset) (inferredAssumptions gmoRawDataset) ⟨4, 3, 1, 1, 1, 1⟩
    let repCKM := runUnifiedOccamSelection (ckmPool.map (·.summary)) .alpha005 (hasModelInferredInput ckmTaggedDataset) (inferredAssumptions ckmTaggedDataset) ⟨3, 2, 1, 1, 1, 1⟩
    let repGauge := runUnifiedOccamSelection (gaugeOnlyPool.map (·.summary)) .alpha3sigma (hasModelInferredInput pdg2024GaugeTaggedDataset) (inferredAssumptions pdg2024GaugeTaggedDataset) ⟨3, 3, 1, 1, 1, 1⟩
    dual.directOnlyDomains.map (·.domainName) = ["ChargeNeutrality_Hypercharge", "GMO_BaryonOctet"] ∧
      dual.droppedInferredDomains.map (·.domainName) = ["Electroweak_Awramik_MW", "CKM_FirstRow_Unitarity", "GaugeCoupling_Unification"] ∧
      dual.directOnlyWinners = ["ChargeNeutrality_Hypercharge"] ∧
      dual.fullRunWinners = ["ChargeNeutrality_Hypercharge", "Electroweak_Awramik_MW"] ∧
      (∀ d ∈ dual.directOnlyDomains, d.report.hasModelInferredInput = false) ∧
      canScoreModel [.cmbNs, .sumNuMassEv] gaugeSupportedTags = false ∧
      repChargeOnly.tiedMinParamWinners.map (·.name) = ["Lie_SM_NoNuR", "Lie_SM_PlusNuR_Majorana"] ∧
      repChargeOnly.survivors.map (·.name) = ["StructurelessBaseline", "Lie_SM_NoNuR", "Lie_SM_PlusNuR_Majorana", "Lie_SM_PlusNuR_Dirac"] ∧
      repChargeOsc.beatsStructureless = true ∧
      repChargeOsc.tiedMinParamWinners.map (·.name) = ["Lie_SM_PlusNuR_Majorana"] ∧
      repChargeOsc.survivors.map (·.name) = ["StructurelessBaseline", "Lie_SM_PlusNuR_Majorana", "Lie_SM_PlusNuR_Dirac"] ∧
      repChargeOsc.lookElsewhereFractionBound < PreRegisteredAlpha.alpha005.val ∧
      repSirlin1Loop.hasModelInferredInput = true ∧ repSirlin1Loop.beatsStructureless = false ∧
      repAwramik.hasModelInferredInput = true ∧ repAwramik.beatsStructureless = true ∧
      repAwramik.tiedMinParamWinners.map (·.name) = ["Lie_EW_Awramik_2Loop_SM_Computed"] ∧
      repGMO.beatsStructureless = false ∧ repCKM.beatsStructureless = false ∧ repGauge.beatsStructureless = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    (direct_readings_only_excludes_model_inferred fullBenchmarkSuite).2.1, gauge_model_refused_on_cosmology_dataset,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end EverythingIsALie.Foundations.Occam