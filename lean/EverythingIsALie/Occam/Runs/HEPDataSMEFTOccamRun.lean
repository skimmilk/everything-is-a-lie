/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.HEPDataSMEFTForwardMaps
import EverythingIsALie.Occam.Core.OccamTheorySelector

/-!
# HEPData SMEFT Occam Compiler Run

Unifies the dimension-6 Warsaw-basis parameter count (`SMEFTWarsawParameterCount`, `2499` BNC
operators at `N_f = 3`, `9` CP-even bosonic), UV-to-IR tree-level matching (`SMEFTUVMatchingCollapse`),
real-observable `Obs 9` SMEFT forward maps (`HEPDataSMEFTForwardMaps`), exact rational `L D Lᵀ`
published collider and flavor datasets (`HEPDataColliderDatasets`), and lexicographic Occam
selection (`OccamTheorySelector`):

1. **Pure-Data Scoring Contract (`HEPDataSMEFTEntry`, `scoreHEPDataSMEFT`):**
   - Evaluates exact rational `L D Lᵀ` joint `χ²` over the **9 independent published continuous
     observables** (`5 × 5` ATLAS Run-2 LHC Higgs production signal strengths `lhcRun2HiggsCouplingCov`,
     PDG 2024 `M_W` `pdg2024WMass`, and HFLAV/PDG 2024 rare-flavor bundle `hflavRareFlavor2024`:
     `BR(B_s⁰ → μ⁺μ⁻)`, `BR(B → X_s γ)`, `ΔM_{B_s}`), tested against the `dof = 9`, `α = 0.05`
     standard 5% quantile `chi2Crit9 = 1692 / 100 = 16.92` (PDG 2024
     Table 40.2 / Abramowitz & Stegun `χ²_{0.05}(9) = 16.919`, strictly tighter than the fallback
     `chi2CritOfDof 9 .alpha005 = 18`).
   - Keeps the `5 × 5` LEP/SLD `Z`-pole covariance (`lepSldEWPrecision2006`) as an explicit
     **separate** electroweak consistency diagnostic (`chi2CritOfDof 5 .alpha005 = 11.07`) with
     `m_Z = 91.1875 GeV` held strictly fixed as input, so `m_Z` is never double-counted as an
     independent prediction.
   - Enforces `.numericalComputed` provenance with non-empty citations on every model entry and
     `.modelInferred` provenance (zero `.rawDirect` mislabeling) on every collider/flavor dataset.
2. **Nine-Model UV Benchmark-Point Suite (`hepdataSMEFTSuite`):**
   - Evaluates `SM` and 8 single fixed benchmark parameter points (`Singlet_Weak`, `Singlet_Strong`,
     `Triplet_Small`, `Triplet_Large`, `ZPrime_Heavy`, `ZPrime_Light`, `LeptoquarkS3_Safe`,
     `LeptoquarkS3_Flavor`) directly through the exact tree-level rational Warsaw matching and
     linearized `{α, G_F, m_Z}`-scheme forward maps of `HEPDataSMEFTForwardMaps`.
   - Note on scope: each BSM entry tests a **single fixed benchmark parameter point** (so a
     failing verdict excludes that specific benchmark point, not the entire 1-parameter UV family;
     while `paramsOn = 1` counts the output-side dimension of the continuous 1-parameter family).
   - Note on Occam ranking: `occamRank` / `occamSelect` orders surviving models lexicographically
     by **output-side parameter count `paramsOn` first** and uses `χ²` only to break ties among
     equal-parameter models; hence the 0-parameter `SM` wins whenever it passes the `χ²` cutoff,
     even when a 1-parameter benchmark point (`Triplet_Small`, `ZPrime_Heavy`) achieves a slightly
     lower `χ²`.
3. **Master Theorem (`hepdata_smeft_occam_run_master`):**
   Bundles `smeftDim6BNC_total 3 = 2499`, the `Obs 9` real-observable `paramsOn` / `predictionsOn`
   collapse theorems (including `leptoquarkS1_tree_level_bsmumu_vanishes` and `leptoquarkS3_obs9_paramsOn`),
   exact rational `χ²` verdicts, provenance audit, and `occamRank` / `occamSelect`.

All SMEFT tree-level matching formulas and linearized observable sensitivities are encoded from
primary literature (`arXiv:1711.10391`, `arXiv:1706.08945`, `arXiv:1808.08179`, PDG 2024, ATLAS
Nature 2022, ALEPH/DELPHI/L3/OPAL/SLD 2006, Beneke–Bobeth–Szafron 2019, Di Luzio et al. 2019). -/

open MeasureTheory Set Filter Topology Matrix
open scoped Matrix

namespace EverythingIsALie.Occam
open EverythingIsALie.Parameters
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Standard 5% Quantile Cutoffs, Pure-Data `HEPDataSMEFTEntry`, and Exact Rational `χ²` -/

/-- Standard 5% upper-tail `χ²` quantile for `dof = 9`:
`1692 / 100 = 16.92` (PDG 2024 Table 40.2 / Abramowitz & Stegun `χ²_{0.05}(9) = 16.919`),
strictly tighter than the linear fallback `chi2CritOfDof 9 .alpha005 = 18`. -/
def chi2Crit9 : ℚ := 1692 / 100

/-- Standard 5% `χ²` quantile for `dof = 5` (`1107 / 100 = 11.07`) for the separate `5 × 5`
LEP/SLD `Z`-pole covariance diagnostic. -/
def chi2CritZPole5 : ℚ := chi2CritOfDof 5 .alpha005

private lemma chi2CritOfDof_9_eq : chi2CritOfDof 9 .alpha005 = 18 := by
  unfold chi2CritOfDof; norm_num

theorem chi2Crit9_lt_fallback :
    chi2Crit9 = 1692 / 100 ∧ chi2Crit9 < chi2CritOfDof 9 .alpha005 ∧
      chi2CritZPole5 = 1107 / 100 := by
  refine ⟨rfl, ?_, rfl⟩
  rw [chi2CritOfDof_9_eq]; unfold chi2Crit9; norm_num

/-- Pure-data HEPData SMEFT benchmark entry (zero `Prop` fields) storing exact rational
predictions on the 9 independent observables (`obs9Pred`) and on the separate `5 × 5` LEP/SLD
`Z`-pole diagnostic (`zPolePred`), with `.numericalComputed` provenance and output-side BSM dials. -/
structure HEPDataSMEFTEntry where
  modelName : String
  evalLayer : EvalLayer
  obs9Pred : Fin 9 → ℚ
  zPolePred : Fin 5 → ℚ
  freeDials : ℕ
  testedDials : ℕ

def HEPDataSMEFTEntry.hasValidProvenance (e : HEPDataSMEFTEntry) : Bool :=
  e.evalLayer.isNumericalComputed && e.evalLayer.hasValidProvenance

def HEPDataSMEFTEntry.higgsPred (e : HEPDataSMEFTEntry) : Fin 5 → ℚ :=
  ![e.obs9Pred 0, e.obs9Pred 1, e.obs9Pred 2, e.obs9Pred 3, e.obs9Pred 4]

/-- Exact rational sector and joint `χ²` evaluators over the **9 independent observables**
plus the separate `5 × 5` LEP/SLD `Z`-pole covariance diagnostic (`m_Z` held fixed as input). -/
def higgsChi2 (e : HEPDataSMEFTEntry) : ℚ := lhcRun2HiggsCouplingCov.ratChi2Cov e.higgsPred
def wMassChi2 (e : HEPDataSMEFTEntry) : ℚ := pdg2024WMass.chi2WithTheory (e.obs9Pred 5)
def rareFlavorChi2 (e : HEPDataSMEFTEntry) : ℚ :=
  hflavRareFlavor2024.totalChi2WithTheory (e.obs9Pred 6) (e.obs9Pred 7) (e.obs9Pred 8)
def jointObs9Chi2 (e : HEPDataSMEFTEntry) : ℚ := higgsChi2 e + wMassChi2 e + rareFlavorChi2 e
def zPoleDiagChi2 (e : HEPDataSMEFTEntry) : ℚ := lepSldEWPrecision2006.ratChi2Cov e.zPolePred

private lemma rareDataset_chi2_nonneg (D : RareRadiativeDataset) (x : ℚ) :
    0 ≤ D.chi2WithTheory x := by
  unfold RareRadiativeDataset.chi2WithTheory
  have h1 := D.expSigma_pos; have h2 := D.smTheorySigma_pos
  exact div_nonneg (sq_nonneg _) (by positivity)

theorem jointObs9Chi2_nonneg (e : HEPDataSMEFTEntry) :
    0 ≤ higgsChi2 e ∧ 0 ≤ wMassChi2 e ∧ 0 ≤ rareFlavorChi2 e ∧
      0 ≤ jointObs9Chi2 e ∧ 0 ≤ zPoleDiagChi2 e := by
  have hH : 0 ≤ higgsChi2 e := lhcRun2HiggsCouplingCov.ratChi2Cov_nonneg _
  have hW : 0 ≤ wMassChi2 e := rareDataset_chi2_nonneg pdg2024WMass _
  have hF : 0 ≤ rareFlavorChi2 e :=
    add_nonneg (add_nonneg (rareDataset_chi2_nonneg _ _) (rareDataset_chi2_nonneg _ _))
      (rareDataset_chi2_nonneg _ _)
  have hZ : 0 ≤ zPoleDiagChi2 e := lepSldEWPrecision2006.ratChi2Cov_nonneg _
  exact ⟨hH, hW, hF, add_nonneg (add_nonneg hH hW) hF, hZ⟩

/-- Combined pass/fail gate: 9-dof independent `χ² ≤ 16.92` and separate `Z`-pole `χ² ≤ 11.07`. -/
def passesHEPDataSMEFT (e : HEPDataSMEFTEntry) : Bool :=
  decide (jointObs9Chi2 e ≤ chi2Crit9) && decide (zPoleDiagChi2 e ≤ chi2CritZPole5)

/-- Project a `HEPDataSMEFTEntry` into a pure-data `OccamCandidateSummary` (`9` tested obs). -/
def scoreHEPDataSMEFT (e : HEPDataSMEFTEntry) : OccamCandidateSummary :=
  { name := e.modelName, testedObs := 9, futureObs := 0, dials := e.freeDials,
    testedDials := e.testedDials,
    consistent := decide (zPoleDiagChi2 e ≤ chi2CritZPole5) && e.hasValidProvenance,
    fitsData := decide (jointObs9Chi2 e ≤ chi2Crit9), chi2Bound := jointObs9Chi2 e }

theorem scoreHEPDataSMEFT_survives_eq (e : HEPDataSMEFTEntry)
    (hprov : e.hasValidProvenance = true) :
    ((scoreHEPDataSMEFT e).consistent && (scoreHEPDataSMEFT e).fitsData) =
      passesHEPDataSMEFT e := by
  simp only [scoreHEPDataSMEFT, passesHEPDataSMEFT, hprov, Bool.and_true]
  cases decide (jointObs9Chi2 e ≤ chi2Crit9) <;> cases decide (zPoleDiagChi2 e ≤ chi2CritZPole5) <;>
    rfl

/-! ## 2. Nine-Model Benchmark-Point Suite (Single Fixed Points via Exact Tree-Level Maps) -/

def smEntry : HEPDataSMEFTEntry :=
  ⟨"SM", .numericalComputed "SM baseline (ATLAS Nature 2022, PDG 2024 M_W, Beneke/Misiak/Di Luzio flavor)"
      "Published SM theory uncertainties (lhcRun2HiggsSMTheoryErr, PDG 2024, HFLAV 2024)",
    smObs9BaselineQ, smZPoleBaselineQ, 0, 0⟩
def singletWeakEntry : HEPDataSMEFTEntry :=
  ⟨"Singlet_Weak", .numericalComputed "Tree-level dim-6 SMEFT matchSingletMin (arXiv:1711.10391) at k_S=200 GeV, M_S=2 TeV"
      "Linearized O(v^2/M_S^2) tree-level SMEFT truncation tolerance",
    singletMinObs9PredQ 200 2000, smZPoleBaselineQ, 1, 1⟩
def singletStrongEntry : HEPDataSMEFTEntry :=
  ⟨"Singlet_Strong", .numericalComputed "Tree-level dim-6 SMEFT matchSingletMin (arXiv:1711.10391) at k_S=600 GeV, M_S=500 GeV"
      "Linearized O(v^2/M_S^2) tree-level SMEFT truncation tolerance",
    singletMinObs9PredQ 600 500, smZPoleBaselineQ, 1, 1⟩
def tripletSmallEntry : HEPDataSMEFTEntry :=
  ⟨"Triplet_Small", .numericalComputed "Tree-level dim-6 SMEFT matchTriplet (arXiv:1711.10391, {alpha,G_F,m_Z}) at k_Xi=50 GeV, M_Xi=1 TeV"
      "Linearized {alpha, G_F, m_Z}-scheme custodial delta M_W and 1-loop triplet matching tolerance",
    tripletObs9PredQ (129 / 1000) 50 1000, tripletZPolePredQ 50 1000, 1, 1⟩
def tripletLargeEntry : HEPDataSMEFTEntry :=
  ⟨"Triplet_Large", .numericalComputed "Tree-level dim-6 SMEFT matchTriplet (arXiv:1711.10391, {alpha,G_F,m_Z}) at k_Xi=250 GeV, M_Xi=1 TeV"
      "Linearized {alpha, G_F, m_Z}-scheme custodial delta M_W and 1-loop triplet matching tolerance",
    tripletObs9PredQ (129 / 1000) 250 1000, tripletZPolePredQ 250 1000, 1, 1⟩
def zPrimeHeavyEntry : HEPDataSMEFTEntry :=
  ⟨"ZPrime_Heavy", .numericalComputed "Tree-level dim-6 SMEFT matchZPrime (arXiv:1711.10391, {alpha,G_F,m_Z}) at g_Z'=1/3, M_Z'=5 TeV"
      "Linearized {alpha, G_F, m_Z}-scheme EW/Z-pole SMEFT matching tolerance",
    zPrimeObs9PredQ (1 / 3) 5000, zPrimeZPolePredQ (1 / 3) 5000, 1, 1⟩
def zPrimeLightEntry : HEPDataSMEFTEntry :=
  ⟨"ZPrime_Light", .numericalComputed "Tree-level dim-6 SMEFT matchZPrime (arXiv:1711.10391, {alpha,G_F,m_Z}) at g_Z'=1/2, M_Z'=1 TeV"
      "Linearized {alpha, G_F, m_Z}-scheme EW/Z-pole SMEFT matching tolerance",
    zPrimeObs9PredQ (1 / 2) 1000, zPrimeZPolePredQ (1 / 2) 1000, 1, 1⟩
def leptoquarkS3SafeEntry : HEPDataSMEFTEntry :=
  ⟨"LeptoquarkS3_Safe", .numericalComputed "Tree-level dim-6 SMEFT matchLeptoquarkS3 (arXiv:1711.10391, arXiv:1808.08179 Eq.15) at y_bmu*y_smu*=-1e-3, M_S3=3 TeV"
      "Tree-level C_10 matching and SM B_s -> mu+ mu- theory tolerance",
    leptoquarkS3Obs9PredQ (-(1 / 1000)) 3000, smZPoleBaselineQ, 1, 1⟩
def leptoquarkS3FlavorEntry : HEPDataSMEFTEntry :=
  ⟨"LeptoquarkS3_Flavor", .numericalComputed "Tree-level dim-6 SMEFT matchLeptoquarkS3 (arXiv:1711.10391, arXiv:1808.08179 Eq.15) at y_bmu*y_smu*=-1/400, M_S3=1 TeV"
      "Tree-level C_10 matching and SM B_s -> mu+ mu- theory tolerance",
    leptoquarkS3Obs9PredQ (-(1 / 400)) 1000, smZPoleBaselineQ, 1, 1⟩

/-- Complete 9-entry benchmark-point suite (`SM` + 8 single fixed BSM benchmark points). -/
def hepdataSMEFTSuite : List HEPDataSMEFTEntry :=
  [smEntry, singletWeakEntry, singletStrongEntry, tripletSmallEntry, tripletLargeEntry,
   zPrimeHeavyEntry, zPrimeLightEntry, leptoquarkS3SafeEntry, leptoquarkS3FlavorEntry]

/-! ## 3. Exact Rational `χ²` Bounds and Sector-Specific Exclusion Certificates -/

private lemma sm_higgs_chi2_bounds : (152 / 100 : ℚ) < higgsChi2 smEntry ∧ higgsChi2 smEntry < 154 / 100 := by
  unfold higgsChi2 HEPDataSMEFTEntry.higgsPred smEntry smObs9BaselineQ
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num
private lemma sm_wMass_chi2_bounds : (123 / 100 : ℚ) < wMassChi2 smEntry ∧ wMassChi2 smEntry < 124 / 100 := by
  unfold wMassChi2 smEntry smObs9BaselineQ pdg2024WMass RareRadiativeDataset.chi2WithTheory; simp; norm_num
private lemma sm_flavor_chi2_bounds : (157 / 100 : ℚ) < rareFlavorChi2 smEntry ∧ rareFlavorChi2 smEntry < 158 / 100 := by
  unfold rareFlavorChi2 smEntry smObs9BaselineQ hflavRareFlavor2024 RareFlavorBundle.totalChi2WithTheory
    pdg2024BsToMuMu hflav2024BToXsGamma pdg2024DeltaMBs RareRadiativeDataset.chi2WithTheory; simp; norm_num
private lemma sm_joint_chi2_bounds : (432 / 100 : ℚ) < jointObs9Chi2 smEntry ∧ jointObs9Chi2 smEntry < 436 / 100 := by
  unfold jointObs9Chi2
  exact ⟨by linarith [sm_higgs_chi2_bounds.1, sm_wMass_chi2_bounds.1, sm_flavor_chi2_bounds.1],
    by linarith [sm_higgs_chi2_bounds.2, sm_wMass_chi2_bounds.2, sm_flavor_chi2_bounds.2]⟩

private lemma ewZPoleObs5MapQ_eval (c : Fin 8 → ℚ) :
    ewZPoleObs5MapQ c =
      ![smZPoleBaselineQ 0,
        smZPoleBaselineQ 1 + smZPoleBaselineQ 1 * smeftVevSqQ *
          ((-674 / 1000) * c 0 + (-190 / 1000) * c 2 + (-190 / 1000) * c 3 +
            (474 / 1000) * c 4 + (253 / 1000) * c 5 + (-190 / 1000) * c 6),
        smZPoleBaselineQ 2 + smZPoleBaselineQ 2 * smeftVevSqQ *
          ((12 / 1000) * c 0 + (2518 / 1000) * c 2 + (-1459 / 1000) * c 3 +
            (-262 / 1000) * c 4 + (-140 / 1000) * c 5 + (105 / 1000) * c 6),
        smZPoleBaselineQ 3 + smZPoleBaselineQ 3 * smeftVevSqQ *
          ((-138 / 1000) * c 0 + (-2138 / 1000) * c 2 + (1839 / 1000) * c 3 +
            (686 / 1000) * c 4 + (366 / 1000) * c 5 + (-275 / 1000) * c 6),
        smZPoleBaselineQ 4 + smeftVevSqQ *
          ((-292 / 1000) * c 0 + (408 / 1000) * c 2 + (474 / 1000) * c 3)] := by
  funext i; fin_cases i <;>
    (simp [ewZPoleObs5MapQ, ewZPoleObs5MatrixQ, ewZPoleRelMatrixQ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try ring)

private lemma passes_true_of_bounds {e : HEPDataSMEFTEntry}
    (h9 : jointObs9Chi2 e ≤ chi2Crit9) (hZ : zPoleDiagChi2 e ≤ chi2CritZPole5) :
    passesHEPDataSMEFT e = true := by simp [passesHEPDataSMEFT, decide_eq_true h9, decide_eq_true hZ]
private lemma passes_false_of_chi2 {e : HEPDataSMEFTEntry} (h9 : chi2Crit9 < jointObs9Chi2 e) :
    passesHEPDataSMEFT e = false := by simp [passesHEPDataSMEFT, decide_eq_false (not_le.mpr h9)]

/-- **Benchmark 1 (`SM`):** passes both the 9-dof independent `χ²` (`4.32 < χ² < 4.36 < 16.92`)
and the separate `5 × 5` LEP/SLD `Z`-pole covariance diagnostic (`≤ 11.07`). -/
theorem sm_hepdata_verified :
    jointObs9Chi2 smEntry < chi2Crit9 ∧
      zPoleDiagChi2 smEntry ≤ chi2CritZPole5 ∧
      passesHEPDataSMEFT smEntry = true := by
  have h9 : jointObs9Chi2 smEntry < chi2Crit9 := by
    unfold chi2Crit9; linarith [sm_joint_chi2_bounds.2]
  exact ⟨h9, sm_passes_lepSld_ew_2006, passes_true_of_bounds h9.le sm_passes_lepSld_ew_2006⟩

/-- **Benchmarks 2 & 3 (Real Scalar Singlet `S`):** `Singlet_Weak` (`M_S = 2 TeV`) passes 9-dof
`χ² < 16.92`, while `Singlet_Strong` (`δμ_i ≈ -0.35`) is excluded by `5 × 5` ATLAS Run-2 Higgs
(`50 < higgsChi2`, `18 < jointObs9Chi2`). -/
theorem singlet_hepdata_verified :
    ((433 / 100 : ℚ) < jointObs9Chi2 singletWeakEntry ∧
      jointObs9Chi2 singletWeakEntry < 436 / 100 ∧
      jointObs9Chi2 singletWeakEntry < chi2Crit9 ∧
      passesHEPDataSMEFT singletWeakEntry = true) ∧
    ((-(36 / 100) : ℚ) < singletStrongEntry.obs9Pred 0 - 1 ∧
      singletStrongEntry.obs9Pred 0 - 1 < -(34 / 100) ∧
      50 < higgsChi2 singletStrongEntry ∧
      chi2CritOfDof 9 .alpha005 < jointObs9Chi2 singletStrongEntry ∧
      passesHEPDataSMEFT singletStrongEntry = false) := by
  have hWeakH : (153 / 100 : ℚ) < higgsChi2 singletWeakEntry ∧ higgsChi2 singletWeakEntry < 154 / 100 := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred singletWeakEntry singletMinObs9PredQ
      bosonicObs9MapQ bosonicObs9MatrixQ matchSingletMinQ smObs9BaselineQ smeftVevSqQ ewVevGeV
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  have hWeakW : wMassChi2 singletWeakEntry = wMassChi2 smEntry := by
    unfold wMassChi2 singletWeakEntry smEntry singletMinObs9PredQ bosonicObs9MapQ bosonicObs9MatrixQ
      matchSingletMinQ; simp
  have hWeakF : rareFlavorChi2 singletWeakEntry = rareFlavorChi2 smEntry := by
    unfold rareFlavorChi2 singletWeakEntry smEntry singletMinObs9PredQ bosonicObs9MapQ
      bosonicObs9MatrixQ matchSingletMinQ; simp
  have hWeakLo : (433 / 100 : ℚ) < jointObs9Chi2 singletWeakEntry := by
    unfold jointObs9Chi2; rw [hWeakW, hWeakF]
    linarith [hWeakH.1, sm_wMass_chi2_bounds.1, sm_flavor_chi2_bounds.1]
  have hWeakHi : jointObs9Chi2 singletWeakEntry < 436 / 100 := by
    unfold jointObs9Chi2; rw [hWeakW, hWeakF]
    linarith [hWeakH.2, sm_wMass_chi2_bounds.2, sm_flavor_chi2_bounds.2]
  have hWeakLt : jointObs9Chi2 singletWeakEntry < chi2Crit9 := by unfold chi2Crit9; linarith
  have hStrShift : (-(36 / 100) : ℚ) < singletStrongEntry.obs9Pred 0 - 1 ∧
      singletStrongEntry.obs9Pred 0 - 1 < -(34 / 100) := by
    unfold singletStrongEntry singletMinObs9PredQ bosonicObs9MapQ bosonicObs9MatrixQ
      matchSingletMinQ smObs9BaselineQ smeftVevSqQ ewVevGeV; simp; norm_num
  have hStrH : 50 < higgsChi2 singletStrongEntry := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred singletStrongEntry singletMinObs9PredQ
      bosonicObs9MapQ bosonicObs9MatrixQ matchSingletMinQ smObs9BaselineQ smeftVevSqQ ewVevGeV
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  have hStr9 : chi2CritOfDof 9 .alpha005 < jointObs9Chi2 singletStrongEntry := by
    have hnn := jointObs9Chi2_nonneg singletStrongEntry
    rw [chi2CritOfDof_9_eq]; unfold jointObs9Chi2; linarith
  exact ⟨⟨hWeakLo, hWeakHi, hWeakLt, passes_true_of_bounds hWeakLt.le sm_passes_lepSld_ew_2006⟩,
    ⟨hStrShift.1, hStrShift.2, hStrH, hStr9, passes_false_of_chi2 (chi2Crit9_lt_fallback.2.1.trans hStr9)⟩⟩

/-- **Benchmarks 4 & 5 (Real Scalar Triplet `Ξ ~ (1, 3)_0`, `Y = 0`, single fixed points):**
`Triplet_Small` (`κ_Ξ = 50 GeV, M_Ξ = 1 TeV`) passes 9-dof `χ² < 3.5` (strictly lower than SM
`> 4.32`) and `Z`-pole diagnostic, while `Triplet_Large` (`κ_Ξ = 250 GeV, M_Ξ = 1 TeV`) is
excluded by `{α, G_F, m_Z}`-scheme PDG 2024 `M_W` (`150 < wMassChi2`, `18 < jointObs9Chi2`). -/
theorem triplet_hepdata_verified :
    (jointObs9Chi2 tripletSmallEntry < 35 / 10 ∧
      jointObs9Chi2 tripletSmallEntry < jointObs9Chi2 smEntry ∧
      jointObs9Chi2 tripletSmallEntry < chi2Crit9 ∧
      zPoleDiagChi2 tripletSmallEntry ≤ chi2CritZPole5 ∧
      passesHEPDataSMEFT tripletSmallEntry = true) ∧
    (150 < wMassChi2 tripletLargeEntry ∧
      chi2CritOfDof 9 .alpha005 < jointObs9Chi2 tripletLargeEntry ∧
      passesHEPDataSMEFT tripletLargeEntry = false) := by
  have hSmH : higgsChi2 tripletSmallEntry < 16 / 10 := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred tripletSmallEntry tripletObs9PredQ
      bosonicObs9MapQ bosonicObs9MatrixQ matchTripletQ smObs9BaselineQ smeftVevSqQ ewVevGeV
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  have hSmW : wMassChi2 tripletSmallEntry < 3 / 10 := by
    unfold wMassChi2 tripletSmallEntry tripletObs9PredQ bosonicObs9MapQ bosonicObs9MatrixQ
      matchTripletQ smObs9BaselineQ smeftVevSqQ smeftMWSchemeFactorQ smeftSin2ThetaWQ ewVevGeV
      pdg2024WMass RareRadiativeDataset.chi2WithTheory; simp; norm_num
  have hSmF : rareFlavorChi2 tripletSmallEntry = rareFlavorChi2 smEntry := by
    unfold rareFlavorChi2 tripletSmallEntry smEntry tripletObs9PredQ bosonicObs9MapQ
      bosonicObs9MatrixQ matchTripletQ; simp
  have hSm9 : jointObs9Chi2 tripletSmallEntry < 35 / 10 := by
    unfold jointObs9Chi2; rw [hSmF]; linarith [sm_flavor_chi2_bounds.2]
  have hSmZ : zPoleDiagChi2 tripletSmallEntry ≤ chi2CritZPole5 := by
    unfold zPoleDiagChi2 tripletSmallEntry tripletZPolePredQ chi2CritZPole5 chi2CritOfDof
    rw [ewZPoleObs5MapQ_eval, RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [tripletToEW8Q, matchTripletQ, smZPoleBaselineQ, smeftVevSqQ, ewVevGeV,
      lepSldEWPrecision2006, lepSldEWSMBenchmark2006, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num
  have hSmLt9 : jointObs9Chi2 tripletSmallEntry < chi2Crit9 := by unfold chi2Crit9; linarith
  have hLgW : 150 < wMassChi2 tripletLargeEntry := by
    unfold wMassChi2 tripletLargeEntry tripletObs9PredQ bosonicObs9MapQ bosonicObs9MatrixQ
      matchTripletQ smObs9BaselineQ smeftVevSqQ smeftMWSchemeFactorQ smeftSin2ThetaWQ ewVevGeV
      pdg2024WMass RareRadiativeDataset.chi2WithTheory; simp; norm_num
  have hLg9 : chi2CritOfDof 9 .alpha005 < jointObs9Chi2 tripletLargeEntry := by
    have hnn := jointObs9Chi2_nonneg tripletLargeEntry
    rw [chi2CritOfDof_9_eq]; unfold jointObs9Chi2; linarith
  exact ⟨⟨hSm9, by linarith [sm_joint_chi2_bounds.1], hSmLt9, hSmZ,
      passes_true_of_bounds hSmLt9.le hSmZ⟩,
    ⟨hLgW, hLg9, passes_false_of_chi2 (chi2Crit9_lt_fallback.2.1.trans hLg9)⟩⟩

/-- **Benchmarks 6 & 7 (Heavy Hypercharge `Z'`, `B₁ ~ (1, 1)_0`, single fixed points):**
`ZPrime_Heavy` (`5 TeV`) passes 9-dof `χ²` (`3.7 < χ² < 3.9`) and `Z`-pole diagnostic, while
`ZPrime_Light` (`1 TeV`) is strongly excluded by both the `5 × 5` LEP/SLD `Z`-pole covariance
(`50 < zPoleDiagChi2 > 11.07`) and `{α, G_F, m_Z}`-scheme `M_W` (`150 < wMassChi2`). -/
theorem zprime_hepdata_verified :
    ((37 / 10 : ℚ) < jointObs9Chi2 zPrimeHeavyEntry ∧
      jointObs9Chi2 zPrimeHeavyEntry < 39 / 10 ∧
      jointObs9Chi2 zPrimeHeavyEntry < chi2Crit9 ∧
      zPoleDiagChi2 zPrimeHeavyEntry ≤ chi2CritZPole5 ∧
      passesHEPDataSMEFT zPrimeHeavyEntry = true) ∧
    (50 < zPoleDiagChi2 zPrimeLightEntry ∧
      chi2CritZPole5 < zPoleDiagChi2 zPrimeLightEntry ∧
      chi2CritOfDof 9 .alpha005 < jointObs9Chi2 zPrimeLightEntry ∧
      passesHEPDataSMEFT zPrimeLightEntry = false) := by
  have hHvH : (152 / 100 : ℚ) < higgsChi2 zPrimeHeavyEntry ∧ higgsChi2 zPrimeHeavyEntry < 154 / 100 := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred zPrimeHeavyEntry zPrimeObs9PredQ
      ewZPrimeObs9MapQ ewZPrimeObs9MatrixQ matchZPrimeQ smObs9BaselineQ smeftVevSqQ ewVevGeV
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  have hHvW : (70 / 100 : ℚ) < wMassChi2 zPrimeHeavyEntry ∧ wMassChi2 zPrimeHeavyEntry < 73 / 100 := by
    unfold wMassChi2 zPrimeHeavyEntry zPrimeObs9PredQ ewZPrimeObs9MapQ ewZPrimeObs9MatrixQ
      matchZPrimeQ smObs9BaselineQ smeftVevSqQ smeftMWSchemeFactorQ smeftSin2ThetaWQ ewVevGeV
      pdg2024WMass RareRadiativeDataset.chi2WithTheory; simp; norm_num
  have hHvF : rareFlavorChi2 zPrimeHeavyEntry = rareFlavorChi2 smEntry := by
    unfold rareFlavorChi2 zPrimeHeavyEntry smEntry zPrimeObs9PredQ ewZPrimeObs9MapQ
      ewZPrimeObs9MatrixQ matchZPrimeQ; simp
  have hHvLo : (37 / 10 : ℚ) < jointObs9Chi2 zPrimeHeavyEntry := by
    unfold jointObs9Chi2; rw [hHvF]; linarith [hHvH.1, hHvW.1, sm_flavor_chi2_bounds.1]
  have hHvHi : jointObs9Chi2 zPrimeHeavyEntry < 39 / 10 := by
    unfold jointObs9Chi2; rw [hHvF]; linarith [hHvH.2, hHvW.2, sm_flavor_chi2_bounds.2]
  have hHvLt9 : jointObs9Chi2 zPrimeHeavyEntry < chi2Crit9 := by unfold chi2Crit9; linarith
  have hHvZ : zPoleDiagChi2 zPrimeHeavyEntry ≤ chi2CritZPole5 := by
    unfold zPoleDiagChi2 zPrimeHeavyEntry zPrimeZPolePredQ chi2CritZPole5 chi2CritOfDof
    rw [ewZPoleObs5MapQ_eval, RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [matchZPrimeQ, smZPoleBaselineQ, smeftVevSqQ, ewVevGeV,
      lepSldEWPrecision2006, lepSldEWSMBenchmark2006, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num
  have hLtZ : 50 < zPoleDiagChi2 zPrimeLightEntry := by
    unfold zPoleDiagChi2 zPrimeLightEntry zPrimeZPolePredQ
    rw [ewZPoleObs5MapQ_eval, RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [matchZPrimeQ, smZPoleBaselineQ, smeftVevSqQ, ewVevGeV,
      lepSldEWPrecision2006, lepSldEWSMBenchmark2006, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num
  have hLtW : 150 < wMassChi2 zPrimeLightEntry := by
    unfold wMassChi2 zPrimeLightEntry zPrimeObs9PredQ ewZPrimeObs9MapQ ewZPrimeObs9MatrixQ
      matchZPrimeQ smObs9BaselineQ smeftVevSqQ smeftMWSchemeFactorQ smeftSin2ThetaWQ ewVevGeV
      pdg2024WMass RareRadiativeDataset.chi2WithTheory; simp; norm_num
  have hLt9 : chi2CritOfDof 9 .alpha005 < jointObs9Chi2 zPrimeLightEntry := by
    have hnn := jointObs9Chi2_nonneg zPrimeLightEntry
    rw [chi2CritOfDof_9_eq]; unfold jointObs9Chi2; linarith
  exact ⟨⟨hHvLo, hHvHi, hHvLt9, hHvZ, passes_true_of_bounds hHvLt9.le hHvZ⟩,
    ⟨hLtZ, by rw [chi2Crit9_lt_fallback.2.2]; linarith, hLt9,
      passes_false_of_chi2 (chi2Crit9_lt_fallback.2.1.trans hLt9)⟩⟩

/-- **Benchmarks 8 & 9 (Scalar Triplet Leptoquark `S₃ ~ (3̄, 3)_{1/3}`, single fixed points):**
`LeptoquarkS3_Safe` (`y_{bμ} y_{sμ}^* = -10⁻³, M_{S₃} = 3 TeV`) passes 9-dof `χ² < 16.92`,
while `LeptoquarkS3_Flavor` (`y_{bμ} y_{sμ}^* = -1/400, M_{S₃} = 1 TeV`) is strongly excluded
by PDG 2024 `BR(B_s⁰ → μ⁺μ⁻)` at exact tree level (`90 < chi2`, `18 < jointObs9Chi2`). -/
theorem leptoquarkS3_hepdata_verified :
    ((52 / 10 : ℚ) < jointObs9Chi2 leptoquarkS3SafeEntry ∧
      jointObs9Chi2 leptoquarkS3SafeEntry < 54 / 10 ∧
      jointObs9Chi2 leptoquarkS3SafeEntry < chi2Crit9 ∧
      passesHEPDataSMEFT leptoquarkS3SafeEntry = true) ∧
    (90 < hflavRareFlavor2024.bsToMuMu.chi2WithTheory (leptoquarkS3FlavorEntry.obs9Pred 6) ∧
      chi2CritOfDof 9 .alpha005 < jointObs9Chi2 leptoquarkS3FlavorEntry ∧
      passesHEPDataSMEFT leptoquarkS3FlavorEntry = false) := by
  have hSfH : higgsChi2 leptoquarkS3SafeEntry = higgsChi2 smEntry := by
    unfold higgsChi2 HEPDataSMEFTEntry.higgsPred leptoquarkS3SafeEntry smEntry
      leptoquarkS3Obs9PredQ leptoquarkObs9MapQ leptoquarkObs9MatrixQ matchLeptoquarkS3Q
    congr 1; funext i; fin_cases i <;> simp
  have hSfW : wMassChi2 leptoquarkS3SafeEntry = wMassChi2 smEntry := by
    unfold wMassChi2 leptoquarkS3SafeEntry smEntry leptoquarkS3Obs9PredQ leptoquarkObs9MapQ
      leptoquarkObs9MatrixQ matchLeptoquarkS3Q; simp
  have hSfF : (248 / 100 : ℚ) < rareFlavorChi2 leptoquarkS3SafeEntry ∧
      rareFlavorChi2 leptoquarkS3SafeEntry < 256 / 100 := by
    unfold rareFlavorChi2 leptoquarkS3SafeEntry leptoquarkS3Obs9PredQ leptoquarkObs9MapQ
      leptoquarkObs9MatrixQ matchLeptoquarkS3Q smObs9BaselineQ smeftVevSqQ smeftBsMuMuFactorQ
      alphaMZInvPDG ewVevGeV hflavRareFlavor2024 RareFlavorBundle.totalChi2WithTheory
      pdg2024BsToMuMu hflav2024BToXsGamma pdg2024DeltaMBs RareRadiativeDataset.chi2WithTheory
    simp; norm_num
  have hSfLo : (52 / 10 : ℚ) < jointObs9Chi2 leptoquarkS3SafeEntry := by
    unfold jointObs9Chi2; rw [hSfH, hSfW]
    linarith [sm_higgs_chi2_bounds.1, sm_wMass_chi2_bounds.1, hSfF.1]
  have hSfHi : jointObs9Chi2 leptoquarkS3SafeEntry < 54 / 10 := by
    unfold jointObs9Chi2; rw [hSfH, hSfW]
    linarith [sm_higgs_chi2_bounds.2, sm_wMass_chi2_bounds.2, hSfF.2]
  have hSfLt9 : jointObs9Chi2 leptoquarkS3SafeEntry < chi2Crit9 := by unfold chi2Crit9; linarith
  have hFlBs : 90 < hflavRareFlavor2024.bsToMuMu.chi2WithTheory (leptoquarkS3FlavorEntry.obs9Pred 6) := by
    unfold leptoquarkS3FlavorEntry leptoquarkS3Obs9PredQ leptoquarkObs9MapQ leptoquarkObs9MatrixQ
      matchLeptoquarkS3Q smObs9BaselineQ smeftVevSqQ smeftBsMuMuFactorQ alphaMZInvPDG ewVevGeV
      hflavRareFlavor2024 pdg2024BsToMuMu RareRadiativeDataset.chi2WithTheory; simp; norm_num
  have hFl9 : chi2CritOfDof 9 .alpha005 < jointObs9Chi2 leptoquarkS3FlavorEntry := by
    have hnn := jointObs9Chi2_nonneg leptoquarkS3FlavorEntry
    have hF1 := rareDataset_chi2_nonneg hflavRareFlavor2024.bToXsGamma (leptoquarkS3FlavorEntry.obs9Pred 7)
    have hF2 := rareDataset_chi2_nonneg hflavRareFlavor2024.deltaMBs (leptoquarkS3FlavorEntry.obs9Pred 8)
    rw [chi2CritOfDof_9_eq]; unfold jointObs9Chi2 rareFlavorChi2 RareFlavorBundle.totalChi2WithTheory
    linarith
  exact ⟨⟨hSfLo, hSfHi, hSfLt9, passes_true_of_bounds hSfLt9.le sm_passes_lepSld_ew_2006⟩,
    ⟨hFlBs, hFl9, passes_false_of_chi2 (chi2Crit9_lt_fallback.2.1.trans hFl9)⟩⟩

/-! ## 4. Provenance Audit, Occam Ranking, and Master Capstone Theorem -/

/-- **Provenance & Fixed-`m_Z` Input Audit:** all 9 entries carry valid `.numericalComputed`
provenance and hold `m_Z = 91.1875 GeV` fixed as EW input; all collider/flavor datasets are
tagged `.modelInferred` with zero `.rawDirect` mislabeling. -/
theorem hepdata_smeft_provenance_audit :
    hepdataSMEFTSuite.all (·.hasValidProvenance) = true ∧
      hepdataSMEFTSuite.all (fun e => decide (e.zPolePred 0 = lepSldEWSMBenchmark2006 0)) = true ∧
      (∀ i : Fin 5, (lhcRun2HiggsCouplingCov.provenance i).isModelInferred = true) ∧
      pdg2024WMass.expProvenance.isModelInferred = true ∧
      (hflavRareFlavor2024.bsToMuMu.expProvenance.isModelInferred = true ∧
        hflavRareFlavor2024.bToXsGamma.expProvenance.isModelInferred = true ∧
        hflavRareFlavor2024.deltaMBs.expProvenance.isModelInferred = true) ∧
      (∀ i : Fin 5, (lepSldEWPrecision2006.provenance i).isModelInferred = true) := by
  have hp := hepdata_provenance_audit
  refine ⟨by decide, ?_, fun i => (hp.2.2.1 i).1, hp.2.1.1,
    ⟨hp.2.2.2.1.1, hp.2.2.2.2.1.1, hp.2.2.2.2.2.1⟩, fun i => (hp.1 i).1⟩
  have hTri : ∀ kXi mXi : ℚ, tripletZPolePredQ kXi mXi 0 = lepSldEWSMBenchmark2006 0 :=
    fun kXi mXi => (ewZPoleObs5_fixes_mZ (tripletToEW8Q kXi mXi) 0).1
  have hZp : ∀ gZ mZ : ℚ, zPrimeZPolePredQ gZ mZ 0 = lepSldEWSMBenchmark2006 0 :=
    fun gZ mZ => (ewZPoleObs5_fixes_mZ (matchZPrimeQ gZ mZ) 0).1
  simp [hepdataSMEFTSuite, smEntry, singletWeakEntry, singletStrongEntry, tripletSmallEntry,
    tripletLargeEntry, zPrimeHeavyEntry, zPrimeLightEntry, leptoquarkS3SafeEntry,
    leptoquarkS3FlavorEntry, smZPoleBaselineQ, hTri, hZp]

private lemma occamBetter_of_same_1dial {a b : HEPDataSMEFTEntry}
    (ha : a.freeDials = 1 ∧ a.testedDials = 1) (hb : b.freeDials = 1 ∧ b.testedDials = 1)
    (hchi : jointObs9Chi2 a < jointObs9Chi2 b) :
    occamBetter (scoreHEPDataSMEFT a) (scoreHEPDataSMEFT b) = true := by
  rw [occamBetter_eq_true_iff]; right; right; right
  simp [scoreHEPDataSMEFT, OccamCandidateSummary.testedPredictions,
    OccamCandidateSummary.futurePredictions, ha.1, ha.2, hb.1, hb.2, hchi]

/-- **Lexicographic Occam Ranking on the 9-Entry Benchmark-Point Suite:** filters out the 4
excluded benchmark points and orders the 5 surviving benchmark points by output-side parameter
count `paramsOn` first (`0 < 1`) and `χ²` only as tie-breaker:
`SM ≺ Triplet_Small ≺ ZPrime_Heavy ≺ Singlet_Weak ≺ LeptoquarkS3_Safe` (so the 0-parameter SM
wins whenever it passes the `χ²` cutoff, even where `Triplet_Small` and `ZPrime_Heavy` achieve
slightly lower `χ²`). -/
theorem hepdata_smeft_occam_ranking :
    let scored := hepdataSMEFTSuite.map scoreHEPDataSMEFT
    occamRank scored =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletSmallEntry,
       scoreHEPDataSMEFT zPrimeHeavyEntry, scoreHEPDataSMEFT singletWeakEntry,
       scoreHEPDataSMEFT leptoquarkS3SafeEntry] ∧
    occamSelect scored = some (scoreHEPDataSMEFT smEntry) ∧
    occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT tripletSmallEntry) = true ∧
    occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT zPrimeHeavyEntry) = true ∧
    occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT singletWeakEntry) = true ∧
    occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT leptoquarkS3SafeEntry) = true := by
  have hprov := hepdata_smeft_provenance_audit.1
  simp only [hepdataSMEFTSuite, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hprov
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := hprov
  have hsurv : occamSurvivors (hepdataSMEFTSuite.map scoreHEPDataSMEFT) =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT singletWeakEntry,
       scoreHEPDataSMEFT tripletSmallEntry, scoreHEPDataSMEFT zPrimeHeavyEntry,
       scoreHEPDataSMEFT leptoquarkS3SafeEntry] := by
    simp only [occamSurvivors, hepdataSMEFTSuite, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil,
      scoreHEPDataSMEFT_survives_eq _ hp1, scoreHEPDataSMEFT_survives_eq _ hp2,
      scoreHEPDataSMEFT_survives_eq _ hp3, scoreHEPDataSMEFT_survives_eq _ hp4,
      scoreHEPDataSMEFT_survives_eq _ hp5, scoreHEPDataSMEFT_survives_eq _ hp6,
      scoreHEPDataSMEFT_survives_eq _ hp7, scoreHEPDataSMEFT_survives_eq _ hp8,
      scoreHEPDataSMEFT_survives_eq _ hp9,
      sm_hepdata_verified.2.2, singlet_hepdata_verified.1.2.2.2,
      singlet_hepdata_verified.2.2.2.2.2, triplet_hepdata_verified.1.2.2.2.2,
      triplet_hepdata_verified.2.2.2, zprime_hepdata_verified.1.2.2.2.2,
      zprime_hepdata_verified.2.2.2.2, leptoquarkS3_hepdata_verified.1.2.2.2,
      leptoquarkS3_hepdata_verified.2.2.2, ↓reduceIte, Bool.false_eq_true]
  have hSM_Tr : occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT tripletSmallEntry) = true := by
    simp [occamBetter, scoreHEPDataSMEFT, smEntry, tripletSmallEntry]
  have hSM_Zp : occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT zPrimeHeavyEntry) = true := by
    simp [occamBetter, scoreHEPDataSMEFT, smEntry, zPrimeHeavyEntry]
  have hSM_Sw : occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT singletWeakEntry) = true := by
    simp [occamBetter, scoreHEPDataSMEFT, smEntry, singletWeakEntry]
  have hSM_Lq : occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT leptoquarkS3SafeEntry) = true := by
    simp [occamBetter, scoreHEPDataSMEFT, smEntry, leptoquarkS3SafeEntry]
  have hTr_Zp := occamBetter_of_same_1dial (a := tripletSmallEntry) (b := zPrimeHeavyEntry)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith [triplet_hepdata_verified.1.1, zprime_hepdata_verified.1.1])
  have hZp_Sw := occamBetter_of_same_1dial (a := zPrimeHeavyEntry) (b := singletWeakEntry)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith [zprime_hepdata_verified.1.2.1, singlet_hepdata_verified.1.1])
  have hSw_Lq := occamBetter_of_same_1dial (a := singletWeakEntry) (b := leptoquarkS3SafeEntry)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith [singlet_hepdata_verified.1.2.1, leptoquarkS3_hepdata_verified.1.1])
  have hTr_Sw := occamBetter_of_same_1dial (a := tripletSmallEntry) (b := singletWeakEntry)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith [triplet_hepdata_verified.1.1, singlet_hepdata_verified.1.1])
  have hZp_Lq := occamBetter_of_same_1dial (a := zPrimeHeavyEntry) (b := leptoquarkS3SafeEntry)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by linarith [zprime_hepdata_verified.1.2.1, leptoquarkS3_hepdata_verified.1.1])
  have hrank : occamRank (hepdataSMEFTSuite.map scoreHEPDataSMEFT) =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletSmallEntry,
       scoreHEPDataSMEFT zPrimeHeavyEntry, scoreHEPDataSMEFT singletWeakEntry,
       scoreHEPDataSMEFT leptoquarkS3SafeEntry] := by
    unfold occamRank; rw [hsurv]
    simp [occamInsert, occamBetter_asymm hSM_Tr, occamBetter_asymm hTr_Zp,
      occamBetter_asymm hZp_Lq, occamBetter_asymm hSw_Lq, hTr_Sw, hZp_Sw]
  exact ⟨hrank, by simp [occamSelect, hrank], hSM_Tr, hSM_Zp, hSM_Sw, hSM_Lq⟩

/-- **Master HEPData SMEFT Occam Compiler Run Theorem:** unites `smeftDim6BNC_total 3 = 2499`,
direct `Obs 9` output-side `paramsOn` / `predictionsOn` / `volume = 0` collapse theorems for SM
and the 4 tree-level UV families (`S`, `Ξ`, `Z'`, `S₃`, plus exact tree-level `B_s → μμ`
decoupling of `S₁`), exact rational `L D Lᵀ` pass/fail verdicts across the 9 single fixed
benchmark points (with separate `5 × 5` LEP/SLD `Z`-pole diagnostic holding `m_Z` fixed),
provenance audit, and lexicographic `paramsOn`-first `occamRank` / `occamSelect`. -/
theorem hepdata_smeft_occam_run_master :
    (smeftDim6BNC_total 3 = 2499 ∧ smeftDim6BNC_cpEven 0 = 9) ∧
    (paramsOn smObs9Map Set.univ = 0 ∧ predictionsOn smObs9Map Set.univ = 9 ∧
      paramsOn (bosonicObs9Map ∘ matchSingletMin) couplingMassDomain = 1 ∧
      predictionsOn (bosonicObs9Map ∘ matchSingletMin) couplingMassDomain = 8 ∧
      volume ((bosonicObs9Map ∘ matchSingletMin) '' couplingMassDomain) = 0 ∧
      paramsOn (bosonicObs9Map ∘ matchSinglet) singletDomain = 1 ∧
      predictionsOn (bosonicObs9Map ∘ matchSinglet) singletDomain = 8 ∧
      paramsOn (bosonicObs9Map ∘ matchTriplet (129 / 1000)) couplingMassDomain = 1 ∧
      predictionsOn (bosonicObs9Map ∘ matchTriplet (129 / 1000)) couplingMassDomain = 8 ∧
      volume ((bosonicObs9Map ∘ matchTriplet (129 / 1000)) '' couplingMassDomain) = 0 ∧
      paramsOn (ewZPrimeObs9Map ∘ matchZPrime) couplingMassDomain = 1 ∧
      predictionsOn (ewZPrimeObs9Map ∘ matchZPrime) couplingMassDomain = 8 ∧
      volume ((ewZPrimeObs9Map ∘ matchZPrime) '' couplingMassDomain) = 0 ∧
      (∀ x : Fin 2 → ℝ, leptoquarkObs9Map (matchLeptoquarkS1 x) = smObs9Baseline) ∧
      paramsOn (leptoquarkObs9Map ∘ matchLeptoquarkS3) couplingMassDomain = 1 ∧
      predictionsOn (leptoquarkObs9Map ∘ matchLeptoquarkS3) couplingMassDomain = 8 ∧
      volume ((leptoquarkObs9Map ∘ matchLeptoquarkS3) '' couplingMassDomain) = 0) ∧
    (hepdataSMEFTSuite.length = 9 ∧
      passesHEPDataSMEFT smEntry = true ∧ passesHEPDataSMEFT singletWeakEntry = true ∧
      passesHEPDataSMEFT singletStrongEntry = false ∧ passesHEPDataSMEFT tripletSmallEntry = true ∧
      passesHEPDataSMEFT tripletLargeEntry = false ∧ passesHEPDataSMEFT zPrimeHeavyEntry = true ∧
      passesHEPDataSMEFT zPrimeLightEntry = false ∧ passesHEPDataSMEFT leptoquarkS3SafeEntry = true ∧
      passesHEPDataSMEFT leptoquarkS3FlavorEntry = false ∧
      50 < higgsChi2 singletStrongEntry ∧ 150 < wMassChi2 tripletLargeEntry ∧
      50 < zPoleDiagChi2 zPrimeLightEntry ∧
      90 < hflavRareFlavor2024.bsToMuMu.chi2WithTheory (leptoquarkS3FlavorEntry.obs9Pred 6)) ∧
    (hepdataSMEFTSuite.all (·.hasValidProvenance) = true ∧
      hepdataSMEFTSuite.all (fun e => decide (e.zPolePred 0 = lepSldEWSMBenchmark2006 0)) = true ∧
      (∀ i : Fin 5, (lhcRun2HiggsCouplingCov.provenance i).isModelInferred = true) ∧
      (∀ i : Fin 5, (lepSldEWPrecision2006.provenance i).isModelInferred = true)) ∧
    (occamRank (hepdataSMEFTSuite.map scoreHEPDataSMEFT) =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletSmallEntry,
       scoreHEPDataSMEFT zPrimeHeavyEntry, scoreHEPDataSMEFT singletWeakEntry,
       scoreHEPDataSMEFT leptoquarkS3SafeEntry] ∧
      occamSelect (hepdataSMEFTSuite.map scoreHEPDataSMEFT) = some (scoreHEPDataSMEFT smEntry) ∧
      occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT tripletSmallEntry) = true ∧
      occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT zPrimeHeavyEntry) = true ∧
      occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT singletWeakEntry) = true ∧
      occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT leptoquarkS3SafeEntry) = true) :=
  ⟨⟨smeftDim6_generation_table.2.2.2.2.2.1, smeftDim6_generation_table.1.1⟩,
   ⟨smObs9_paramsOn_zero.1, smObs9_paramsOn_zero.2.1,
    singlet_obs9_paramsOn.2.1, singlet_obs9_paramsOn.2.2.1, singlet_obs9_paramsOn.2.2.2.1,
    singlet_obs9_paramsOn.2.2.2.2.1, singlet_obs9_paramsOn.2.2.2.2.2.1,
    (triplet_obs9_paramsOn (129 / 1000)).2.1, (triplet_obs9_paramsOn (129 / 1000)).2.2.1,
    (triplet_obs9_paramsOn (129 / 1000)).2.2.2,
    zprime_obs9_paramsOn.2.2.1, zprime_obs9_paramsOn.2.2.2.1, zprime_obs9_paramsOn.2.2.2.2,
    leptoquarkS1_tree_level_bsmumu_vanishes,
    leptoquarkS3_obs9_paramsOn.2.1, leptoquarkS3_obs9_paramsOn.2.2.1,
    leptoquarkS3_obs9_paramsOn.2.2.2⟩,
   ⟨rfl, sm_hepdata_verified.2.2, singlet_hepdata_verified.1.2.2.2,
    singlet_hepdata_verified.2.2.2.2.2, triplet_hepdata_verified.1.2.2.2.2,
    triplet_hepdata_verified.2.2.2, zprime_hepdata_verified.1.2.2.2.2,
    zprime_hepdata_verified.2.2.2.2, leptoquarkS3_hepdata_verified.1.2.2.2,
    leptoquarkS3_hepdata_verified.2.2.2, singlet_hepdata_verified.2.2.2.1,
    triplet_hepdata_verified.2.1, zprime_hepdata_verified.2.1,
    leptoquarkS3_hepdata_verified.2.1⟩,
   ⟨hepdata_smeft_provenance_audit.1, hepdata_smeft_provenance_audit.2.1,
    hepdata_smeft_provenance_audit.2.2.1, hepdata_smeft_provenance_audit.2.2.2.2.2⟩,
   ⟨hepdata_smeft_occam_ranking.1, hepdata_smeft_occam_ranking.2.1,
    hepdata_smeft_occam_ranking.2.2.1, hepdata_smeft_occam_ranking.2.2.2.1,
    hepdata_smeft_occam_ranking.2.2.2.2.1, hepdata_smeft_occam_ranking.2.2.2.2.2⟩⟩

end EverythingIsALie.Occam
