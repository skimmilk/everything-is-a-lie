/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.PublishedResponseMatrixData
import EverythingIsALie.Occam.Runs.DetectorLevelOccamRun

/-!
# Published HEPData Detector-Response Forward Folding and Binned Collider Occam Selection

Connects the published ATLAS Run-2 detector-response and migration matrices of
`PublishedResponseMatrixData` (`10.17182/hepdata.82224.v1` and `10.17182/hepdata.144247.v1`) to
`DetectorResponseModel`, exact Baker–Cousins Poisson deviance (`poissonDeviance`), exact
forward-folded `4 × 4` correlated `χ²`, output-side `paramsOn` invariance, explicit pre-registered
`α = 0.05` significance-budget accounting, and lexicographic `occamSelect`:

1. **Real Published Detector-Model Bridge & `paramsOn` Invariance:** lifts
   `atlasZZ4lJets60Response` (`10.17182/hepdata.82224.v1/t77`, `36.1 fb⁻¹`, backgrounds `t75`) and
   `atlasHiggsWWPtHMigration` (`10.17182/hepdata.144247.v1/t30`, `139 fb⁻¹`, conditional migration
   given event selection with column sums `1`, so `atlasHiggsWWPtHDetectorModel` outputs migrated
   fiducial cross-section × luminosity rather than raw detector event counts) into
   `DetectorResponseModel 4 4`, proving `det ≠ 0` and exact `paramsOn`/`predictionsOn` invariance
   (witnessed by `paramsOn = 1, predictionsOn = 3` for universal Higgs scaling `c · σ_SM`).
2. **Non-Diagonal Migration Closure & Sensitivity Witnesses (not independent new data tests):**
   - **ATLAS `ZZ → 4ℓ` `N_jets (p_T > 60 GeV)` (`10.17182/hepdata.82224.v1/t74–t77`):** internal
     closure check (Table 74 was unfolded from the same `1017` events): full `R` folding matches
     raw counts `![860, 113, 34, 10]` to Baker–Cousins deviance `D < 0.012`, whereas naive
     `diag(R)` loses `> 22` events in bin 1 and jumps deviance by `> 500×` (`D > 6`).
   - **ATLAS `ggF H → WW* → eνμν` `p_T^H` (`10.17182/hepdata.144247.v1/t1,t30,t44`):** full `M`
     folding of `Powheg+Pythia8` SM gives `χ² < 0.93` (`p = 93%`, identical to the unfolded `χ²`
     by `atlasHiggsWWPtH_folded_chi2_eq`), whereas naive `diag(M)` shifts bin 0 by `> 7.4 fb`
     (`> 20%`) and bin 1 by `> 4.9 fb` (`> 43%`) and jumps `χ²` by `> 4×` (`χ² > 3.83`).
3. **Seven-Entry Collider Occam Benchmark (`PublishedColliderScore`):** evaluates five concrete
   physics hypotheses (`SM_3`, `NoHiggsNull`, `Chiral4Gen` with `κ_g = 3`, `SingletLargeMix` with
   `cos²α = 0.5`, `SingletSmallMix` with `cos²α = 0.96`) plus two illustrative spectral-shape
   deformations (`IllustrativeHighPtShape` scaling the highest `p_T^H` bin by `5×`, and
   `IllustrativeTailExcess` adding `2, 4, 6` events to the upper three `p_T^{lead Z}` bins; not
   predictions derived from a specific coupling formula) on the forward-folded `4`-bin `H → WW*`
   covariance + raw `4`-bin `ZZ → 4ℓ` `p_T^{lead Z}` counts (`arXiv:1709.07703` Table 6) at fixed
   `α = 0.05` (`chi2Crit8 = 15.51`, split budget `α_HWW = 0.01`, `α_ZZ = 0.01`, leftover `0.03`),
   proving `occamSurvivors = [SM_3, SingletSmallMix]` and `occamSelect = some SM_3`. Note: the
   `ZZ` deviance cut uses asymptotic `χ²` quantiles even though bins 2 and 3 expect small counts
   (`2.50` and `1.18`), and omits Table 6's systematic uncertainties from the Poisson-only score.
-/

open Finset Matrix Set EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Occam
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-! ## 1. Real Published Detector Models, Invertibility, and `paramsOn` Invariance -/

private lemma atlasZZ4lJets60Background_nonneg (i : Fin 4) :
    0 ≤ atlasZZ4lJets60Background i :=
  (atlasZZ4lJets60_counts_and_bkg_sanity.2.2.1 i).le

/-- Real-valued `DetectorResponseModel 4 4` lifted from the published ATLAS Run-2 `ZZ → 4ℓ`
`N_jets (p_T > 60 GeV)` response matrix (`10.17182/hepdata.82224.v1/t77`, `36.1 fb⁻¹`) and
published detector-level backgrounds (`t75`). -/
def atlasZZ4lJets60DetectorModel : DetectorResponseModel 4 4 :=
  atlasZZ4lJets60Response.toDetectorResponseModel
    atlasZZ4lJets60Background atlasZZ4lJets60Background_nonneg

/-- Real-valued `DetectorResponseModel 4 4` lifted from the published ATLAS Run-2
`ggF H → WW* → eνμν` `p_T^H` conditional migration matrix (`10.17182/hepdata.144247.v1/t30`,
given event selection, column sums `1`). Because no overall selection efficiency is applied,
`foldCounts` outputs migrated fiducial cross-section scaled by `139 fb⁻¹`, not raw detector event
counts. -/
def atlasHiggsWWPtHDetectorModel : DetectorResponseModel 4 4 :=
  atlasHiggsWWPtHMigration.toDetectorResponseModel (fun _ => 0) (fun _ => le_refl 0)

/-- The published ATLAS Run-2 `ZZ → 4ℓ` detector-response matrix has nonzero real determinant
(by strict row diagonal dominance). -/
theorem atlasZZ4lJets60DetectorModel_det_ne_zero :
    atlasZZ4lJets60DetectorModel.response.det ≠ 0 :=
  det_ne_zero_of_strictlyDiagDominant _ fun i => by
    simpa [atlasZZ4lJets60DetectorModel, RatResponseMatrix.toDetectorResponseModel,
      Matrix.of_apply] using
      (Rat.cast_lt (K := ℝ)).mpr (atlasZZ4lJets60Response_strictlyDiagDominant_and_nondiag.1 i)

/-- The published ATLAS Run-2 `ggF H → WW* → eνμν` `p_T^H` migration matrix has nonzero real
determinant (from its certified exact rational inverse). -/
theorem atlasHiggsWWPtHDetectorModel_det_ne_zero :
    atlasHiggsWWPtHDetectorModel.response.det ≠ 0 := by
  have hmat : atlasHiggsWWPtHDetectorModel.response =
      atlasHiggsWWPtHMigrationMatrix.map (Rat.cast : ℚ → ℝ) := by
    ext i j; rfl
  rw [hmat]
  exact atlasHiggsWWPtHMigration_properties.2.1

/-- Forward folding through either published ATLAS Run-2 detector matrix preserves both output-side
`paramsOn` and `predictionsOn` identically. -/
theorem published_atlas_detectors_preserve_paramsOn {α : Type*} (σ : α → Obs 4) (S : Set α) :
    paramsOn (atlasZZ4lJets60DetectorModel.foldCounts ∘ σ) S = paramsOn σ S ∧
      predictionsOn (atlasZZ4lJets60DetectorModel.foldCounts ∘ σ) S = predictionsOn σ S ∧
      paramsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ σ) S = paramsOn σ S ∧
      predictionsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ σ) S = predictionsOn σ S :=
  ⟨atlasZZ4lJets60DetectorModel.paramsOn_foldCounts_eq atlasZZ4lJets60DetectorModel_det_ne_zero σ S,
   atlasZZ4lJets60DetectorModel.predictionsOn_foldCounts_eq atlasZZ4lJets60DetectorModel_det_ne_zero σ S,
   atlasHiggsWWPtHDetectorModel.paramsOn_foldCounts_eq atlasHiggsWWPtHDetectorModel_det_ne_zero σ S,
   atlasHiggsWWPtHDetectorModel.predictionsOn_foldCounts_eq atlasHiggsWWPtHDetectorModel_det_ne_zero σ S⟩

/-! ## 2. Non-Diagonal Migration Witnesses (Full Folding vs. Naive Diagonal Scaling) -/

/-- Full forward-folded expected detector-level `ZZ → 4ℓ` counts
`36.1 · R · σ_unfold + b_bkg` (`10.17182/hepdata.82224.v1/t74,t75,t77`). -/
def atlasZZ4lJets60FullFolded : Fin 4 → ℚ :=
  fun i => atlasZZ4lJets60Response.apply atlasZZ4lJets60UnfoldedXS i + atlasZZ4lJets60Background i

/-- Naive diagonal-only `ZZ → 4ℓ` counts `36.1 · diag(R) · σ_unfold + b_bkg` ignoring all
off-diagonal jet-multiplicity migrations. -/
def atlasZZ4lJets60DiagFolded : Fin 4 → ℚ :=
  fun i => atlasZZ4lJets60Response.lumi *
    (atlasZZ4lJets60Response.entry i i * atlasZZ4lJets60UnfoldedXS i) +
    atlasZZ4lJets60Background i

private lemma atlasZZ4lJets60FullFolded_pos (i : Fin 4) : 0 < atlasZZ4lJets60FullFolded i := by
  fin_cases i <;>
    (simp [atlasZZ4lJets60FullFolded, RatResponseMatrix.apply, atlasZZ4lJets60Response,
      atlasZZ4lJets60ResponseMatrix, atlasZZ4lJets60UnfoldedXS, atlasZZ4lJets60Background,
      Fin.sum_univ_four]; norm_num)

private lemma atlasZZ4lJets60DiagFolded_pos (i : Fin 4) : 0 < atlasZZ4lJets60DiagFolded i := by
  fin_cases i <;>
    (simp [atlasZZ4lJets60DiagFolded, atlasZZ4lJets60Response, atlasZZ4lJets60ResponseMatrix,
      atlasZZ4lJets60UnfoldedXS, atlasZZ4lJets60Background]; norm_num)

/-- **Published ATLAS `ZZ → 4ℓ` Non-Diagonal Forward-Folding Witness:**
folding through the full published `4 × 4` response matrix (`10.17182/hepdata.82224.v1/t77`)
reproduces the raw integer counts `![860, 113, 34, 10]` (`t76`) to exact Baker–Cousins Poisson
deviance `D < 0.012`, whereas naive diagonal scaling loses `> 22` events in bin 1 alone and jumps
the Baker–Cousins deviance by more than `500×` (`D > 6`). -/
theorem atlasZZ4lJets60_nondiagonal_folding_witness :
    poissonDeviance (fun i => (atlasZZ4lJets60RawCounts i : ℝ))
        (fun i => (atlasZZ4lJets60FullFolded i : ℝ)) < (12 / 1000 : ℝ) ∧
      (6 : ℝ) < poissonDeviance (fun i => (atlasZZ4lJets60RawCounts i : ℝ))
        (fun i => (atlasZZ4lJets60DiagFolded i : ℝ)) ∧
      (22 : ℚ) < atlasZZ4lJets60FullFolded 1 - atlasZZ4lJets60DiagFolded 1 := by
  have hsFull := ratPoissonDev_sandwich (n := atlasZZ4lJets60RawCounts)
    (ν := atlasZZ4lJets60FullFolded) atlasZZ4lJets60_counts_and_bkg_sanity.2.1
    atlasZZ4lJets60FullFolded_pos
  have hsDiag := ratPoissonDev_sandwich (n := atlasZZ4lJets60RawCounts)
    (ν := atlasZZ4lJets60DiagFolded) atlasZZ4lJets60_counts_and_bkg_sanity.2.1
    atlasZZ4lJets60DiagFolded_pos
  have hFullHi : ratPoissonDevUpper atlasZZ4lJets60RawCounts atlasZZ4lJets60FullFolded < 12 / 1000 := by
    unfold ratPoissonDevUpper ratPoissonTermUpper atlasZZ4lJets60FullFolded
      RatResponseMatrix.apply atlasZZ4lJets60RawCounts atlasZZ4lJets60Response
      atlasZZ4lJets60ResponseMatrix atlasZZ4lJets60UnfoldedXS atlasZZ4lJets60Background
    simp [Fin.sum_univ_four]; norm_num
  have hDiagLo : (6 : ℚ) <
      ratPoissonDevLower atlasZZ4lJets60RawCounts atlasZZ4lJets60DiagFolded := by
    unfold ratPoissonDevLower ratPoissonTermLower atlasZZ4lJets60DiagFolded
      atlasZZ4lJets60RawCounts atlasZZ4lJets60Response atlasZZ4lJets60ResponseMatrix
      atlasZZ4lJets60UnfoldedXS atlasZZ4lJets60Background
    simp [Fin.sum_univ_four]; norm_num
  have hDiff1 : (22 : ℚ) < atlasZZ4lJets60FullFolded 1 - atlasZZ4lJets60DiagFolded 1 := by
    unfold atlasZZ4lJets60FullFolded atlasZZ4lJets60DiagFolded RatResponseMatrix.apply
      atlasZZ4lJets60Response atlasZZ4lJets60ResponseMatrix atlasZZ4lJets60UnfoldedXS
      atlasZZ4lJets60Background
    simp [Fin.sum_univ_four]; norm_num
  have hFullHiR : (ratPoissonDevUpper atlasZZ4lJets60RawCounts atlasZZ4lJets60FullFolded : ℝ) <
      (12 / 1000 : ℝ) := by
    have h : ((ratPoissonDevUpper atlasZZ4lJets60RawCounts atlasZZ4lJets60FullFolded : ℚ) : ℝ) <
        ((12 / 1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hFullHi
    norm_num at h; linarith
  have hDiagLoR : (6 : ℝ) <
      (ratPoissonDevLower atlasZZ4lJets60RawCounts atlasZZ4lJets60DiagFolded : ℝ) := by
    exact_mod_cast hDiagLo
  exact ⟨lt_of_le_of_lt hsFull.2 hFullHiR, lt_of_lt_of_le hDiagLoR hsDiag.1, hDiff1⟩

/-- Full forward-folded ATLAS `ggF H → WW*` `p_T^H` prediction `M *ᵥ μ_truth`. -/
def foldHiggsWWPtH (μ : Fin 4 → ℚ) : Fin 4 → ℚ := atlasHiggsWWPtHMigrationMatrix *ᵥ μ
/-- Naive diagonal-only ATLAS `ggF H → WW*` `p_T^H` prediction `diag(M) *ᵥ μ_truth`. -/
def diagFoldHiggsWWPtH (μ : Fin 4 → ℚ) : Fin 4 → ℚ := fun i => atlasHiggsWWPtHMigrationMatrix i i * μ i

/-- **Published ATLAS `ggF H → WW*` `p_T^H` Non-Diagonal Migration Witness:**
folding the published `Powheg+Pythia8` SM prediction through the full published `4 × 4` migration
matrix (`10.17182/hepdata.144247.v1/t30`) yields detector-level correlated `0.92 < χ² < 0.93`
(identical to the unfolded `χ²` by `atlasHiggsWWPtH_folded_chi2_eq`), whereas naive diagonal
scaling shifts bin 0 by `> 7.4 fb` (`> 20%`) and bin 1 by `> 4.9 fb` (`> 43%`) and increases
detector-level correlated `χ²` by more than `4×` (`χ² > 3.83`). -/
theorem atlasHiggsWWPtH_nondiagonal_migration_witness :
    (92 / 100 : ℚ) < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH atlasHiggsWWPtHSMTruth) ∧
      atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH atlasHiggsWWPtHSMTruth) < 93 / 100 ∧
      (383 / 100 : ℚ) < atlasHiggsWWPtHFoldedCov.ratChi2Cov (diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth) ∧
      (74 / 10 : ℚ) < foldHiggsWWPtH atlasHiggsWWPtHSMTruth 0 - diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth 0 ∧
      (49 / 10 : ℚ) < foldHiggsWWPtH atlasHiggsWWPtHSMTruth 1 - diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth 1 := by
  have hFull : (92 / 100 : ℚ) < atlasHiggsWWPtHUnfoldedCov.ratChi2Cov atlasHiggsWWPtHSMTruth ∧
      atlasHiggsWWPtHUnfoldedCov.ratChi2Cov atlasHiggsWWPtHSMTruth < 93 / 100 := by
    rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [atlasHiggsWWPtHUnfoldedCov, atlasHiggsWWPtHSMTruth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    constructor <;> norm_num
  have hDiag : (383 / 100 : ℚ) < atlasHiggsWWPtHFoldedCov.ratChi2Cov (diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth) := by
    have hrewrite : diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth =
        atlasHiggsWWPtHMigrationMatrix *ᵥ (atlasHiggsWWPtHMigrationInv *ᵥ diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth) := by
      rw [Matrix.mulVec_mulVec, atlasHiggsWWPtHMigration_inv_right, Matrix.one_mulVec]
    rw [hrewrite, atlasHiggsWWPtH_folded_chi2_eq, RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [atlasHiggsWWPtHUnfoldedCov, atlasHiggsWWPtHMigrationInv, diagFoldHiggsWWPtH,
      atlasHiggsWWPtHMigrationMatrix, atlasHiggsWWPtHSMTruth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hShift0 : (74 / 10 : ℚ) < foldHiggsWWPtH atlasHiggsWWPtHSMTruth 0 - diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth 0 := by
    simp [foldHiggsWWPtH, diagFoldHiggsWWPtH, atlasHiggsWWPtHMigrationMatrix, atlasHiggsWWPtHSMTruth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hShift1 : (49 / 10 : ℚ) < foldHiggsWWPtH atlasHiggsWWPtHSMTruth 1 - diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth 1 := by
    simp [foldHiggsWWPtH, diagFoldHiggsWWPtH, atlasHiggsWWPtHMigrationMatrix, atlasHiggsWWPtHSMTruth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  rw [foldHiggsWWPtH, atlasHiggsWWPtH_folded_chi2_eq]; exact ⟨hFull.1, hFull.2, hDiag, hShift0, hShift1⟩

/-! ## 3. Pre-Registered `α = 0.05` Thresholds, Explicit Leftover `α` Budget, and 7-Entry Suite -/

/-- Standard 5% upper-tail `χ²` quantile for `dof = 8`: `1551 / 100 = 15.51` (PDG 2024
Table 40.2 `χ²_{0.05}(8) = 15.507`, strictly tighter than the fallback `chi2CritOfDof 8 .alpha005 = 16`). -/
def chi2Crit8 : ℚ := 1551 / 100

/-- Pre-registered significance-level budget allocation at fixed `α_total = 0.05 = 1 / 20` across
the two independent ATLAS channels (`α_HWW = 0.01`, `α_ZZ = 0.01`), leaving an explicit positive
leftover `α` budget `α_leftover = 0.03 = 3 / 100 > 0` for future collider channels. -/
structure ColliderAlphaBudget where
  alphaTotal : PreRegisteredAlpha
  alphaHWW : PreRegisteredAlpha
  alphaZZ : PreRegisteredAlpha

def publishedColliderAlphaBudget : ColliderAlphaBudget := ⟨.alpha005, .alpha001, .alpha001⟩
def ColliderAlphaBudget.leftover (B : ColliderAlphaBudget) : ℚ := B.alphaTotal.val - (B.alphaHWW.val + B.alphaZZ.val)

theorem publishedColliderAlphaBudget_valid :
    publishedColliderAlphaBudget.alphaTotal.val = 1 / 20 ∧ publishedColliderAlphaBudget.leftover = 3 / 100 ∧
      0 < publishedColliderAlphaBudget.leftover ∧ chi2Crit8 < chi2CritOfDof 8 .alpha005 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp [publishedColliderAlphaBudget, ColliderAlphaBudget.leftover, PreRegisteredAlpha.val, chi2Crit8, chi2CritOfDof] <;> norm_num

/-- Pure-data published-response collider score (zero `Prop` fields) combining forward-folded
`4 × 4` correlated `χ²` on ATLAS `ggF H → WW*` `p_T^H` (`10.17182/hepdata.144247.v1`,
`.modelInferred`) with rational Baker–Cousins Poisson deviance bounds on raw detector-level
ATLAS `ZZ → 4ℓ` `p_T^{lead Z}` counts (`arXiv:1709.07703` Table 6, `.rawDirect`). -/
structure PublishedColliderScore where
  name : String
  freeDials : ℕ
  testedDials : ℕ
  hwwFoldedChi2 : ℚ
  zzDevLower : ℚ
  zzDevUpper : ℚ
  hwwProvenance : DataProvenance
  zzProvenance : DataProvenance
  passesHWW005 : Bool
  passesZZ005 : Bool
  passesJoint005 : Bool
  passesBudgetSplit : Bool
  deriving DecidableEq, Repr

def PublishedColliderScore.jointStatUpper (s : PublishedColliderScore) : ℚ :=
  s.hwwFoldedChi2 + s.zzDevUpper

def PublishedColliderScore.jointStatLower (s : PublishedColliderScore) : ℚ :=
  s.hwwFoldedChi2 + s.zzDevLower

def PublishedColliderScore.provenanceClean (s : PublishedColliderScore) : Bool :=
  s.zzProvenance.isDirectReading && s.hwwProvenance.isModelInferred

def PublishedColliderScore.toOccamSummary (s : PublishedColliderScore) : OccamCandidateSummary :=
  ⟨s.name, 8, 0, s.freeDials, s.testedDials, s.provenanceClean, s.passesJoint005, s.jointStatUpper⟩

/-- Score a model by forward-folding its `4`-bin `ggF H → WW*` `p_T^H` truth cross section
through `atlasHiggsWWPtHMigrationMatrix` and evaluating rational Baker–Cousins Poisson deviance
sandwich bounds on raw `4`-bin ATLAS `ZZ → 4ℓ` leading-`Z` `p_T` counts (Table 6). -/
def scorePublishedColliderModel (name : String) (freeDials testedDials : ℕ)
    (hwwTruth : Fin 4 → ℚ) (zzRecoPred : Fin 4 → ℚ) : PublishedColliderScore :=
  let hww := atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH hwwTruth)
  let zzLo := ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed zzRecoPred
  let zzHi := ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed zzRecoPred
  ⟨name, freeDials, testedDials, hww, zzLo, zzHi,
   atlasHiggsWWPtHFoldedCov.provenance 0, atlasZZ4lLeadZPtRawCounts.provenance,
   decide (hww ≤ chi2CritOfDof 4 .alpha005), decide (zzHi ≤ chi2CritOfDof 4 .alpha005),
   decide (hww + zzHi ≤ chi2Crit8),
   decide (hww ≤ chi2CritOfDof 4 publishedColliderAlphaBudget.alphaHWW) &&
     decide (zzHi ≤ chi2CritOfDof 4 publishedColliderAlphaBudget.alphaZZ)⟩

/-! ### Seven-Entry Forward-Folded Collider Benchmark Suite -/

def smZZLeadZPtPred : Fin 4 → ℚ := atlasZZ4lLeadZPtRawCounts.noSignalExpected
/-- Illustrative high-`p_T^{lead Z}` tail-excess shape (SM + `2, 4, 6` events in bins `1, 2, 3`;
not computed from a specific anomalous-coupling formula). -/
def illustrativeTailZZLeadZPtPred : Fin 4 → ℚ := ![950, 126 / 10, 650 / 100, 718 / 100]
/-- Illustrative high-`p_T^H` spectral shape (`5×` SM in the `p_T^H > 120 GeV` bin; not computed
from a specific SMEFT Wilson-coefficient formula). -/
def illustrativeHighPtHiggsWWTruth : Fin 4 → ℚ :=
  ![atlasHiggsWWPtHSMTruth 0, atlasHiggsWWPtHSMTruth 1,
    atlasHiggsWWPtHSMTruth 2, 5 * atlasHiggsWWPtHSMTruth 3]

def pubScoreSM3 : PublishedColliderScore :=
  scorePublishedColliderModel "SM_3" 0 0 atlasHiggsWWPtHSMTruth smZZLeadZPtPred
def pubScoreNoHiggs : PublishedColliderScore :=
  scorePublishedColliderModel "NoHiggsNull" 0 0 (fun _ => 0) smZZLeadZPtPred
def pubScoreChiral4Gen : PublishedColliderScore :=
  scorePublishedColliderModel "Chiral4Gen" 0 0 (fun i => 9 * atlasHiggsWWPtHSMTruth i) smZZLeadZPtPred
def pubScoreSingletLarge : PublishedColliderScore :=
  scorePublishedColliderModel "SingletLargeMix" 1 1 (fun i => (1 / 2) * atlasHiggsWWPtHSMTruth i) smZZLeadZPtPred
def pubScoreIllustrativeHighPtShape : PublishedColliderScore :=
  scorePublishedColliderModel "IllustrativeHighPtShape" 1 1 illustrativeHighPtHiggsWWTruth smZZLeadZPtPred
def pubScoreIllustrativeTailExcess : PublishedColliderScore :=
  scorePublishedColliderModel "IllustrativeTailExcess" 1 1 atlasHiggsWWPtHSMTruth illustrativeTailZZLeadZPtPred
def pubScoreSingletSmall : PublishedColliderScore :=
  scorePublishedColliderModel "SingletSmallMix" 1 1 (fun i => (96 / 100) * atlasHiggsWWPtHSMTruth i) smZZLeadZPtPred

def publishedColliderPool : List PublishedColliderScore :=
  [pubScoreSM3, pubScoreNoHiggs, pubScoreChiral4Gen, pubScoreSingletLarge,
   pubScoreIllustrativeHighPtShape, pubScoreIllustrativeTailExcess, pubScoreSingletSmall]

/-! ## 4. Exact Rational Verdicts, Baker–Cousins Certifications, and Lexicographic Occam Selection -/

private lemma smZZLeadZPtPred_pos (i : Fin 4) : 0 < smZZLeadZPtPred i :=
  atlasZZ4lLeadZPtRawCounts.noSignalExpected_pos i

private lemma illustrativeTailZZLeadZPtPred_pos (i : Fin 4) : 0 < illustrativeTailZZLeadZPtPred i := by
  fin_cases i <;> simp [illustrativeTailZZLeadZPtPred]

/-- Exact Baker–Cousins Poisson deviance bounds on the raw `4`-bin ATLAS `ZZ → 4ℓ` leading-`Z`
`p_T` counts (`arXiv:1709.07703` Table 6, Poisson-only score omitting Table 6 systematics, with
asymptotic `χ²` thresholds noted as approximate on small expected counts `2.50` and `1.18`): SM
satisfies `6.57 < D < 7.64 < 9.49`, while the illustrative tail-excess shape
`IllustrativeTailExcess` gives `19.27 < D`. -/
theorem atlasZZ4lLeadZPt_poissonDeviance_verdicts :
    (657 / 100 : ℚ) < ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred ∧
      ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred < 764 / 100 ∧
      poissonDeviance (fun i => (atlasZZ4lLeadZPtRawCounts.observed i : ℝ))
        (fun i => (smZZLeadZPtPred i : ℝ)) < (764 / 100 : ℝ) ∧
      (1927 / 100 : ℚ) < ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred ∧
      (1927 / 100 : ℝ) < poissonDeviance (fun i => (atlasZZ4lLeadZPtRawCounts.observed i : ℝ))
        (fun i => (illustrativeTailZZLeadZPtPred i : ℝ)) := by
  have hsSM := ratPoissonDev_sandwich (n := atlasZZ4lLeadZPtRawCounts.observed)
    (ν := smZZLeadZPtPred) atlasZZ4lLeadZPtRawCounts.observed_nonneg smZZLeadZPtPred_pos
  have hsTail := ratPoissonDev_sandwich (n := atlasZZ4lLeadZPtRawCounts.observed)
    (ν := illustrativeTailZZLeadZPtPred) atlasZZ4lLeadZPtRawCounts.observed_nonneg illustrativeTailZZLeadZPtPred_pos
  have hSMLo : (657 / 100 : ℚ) <
      ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred := by
    unfold ratPoissonDevLower ratPoissonTermLower smZZLeadZPtPred atlasZZ4lLeadZPtRawCounts
    simp [Fin.sum_univ_four]; norm_num
  have hSMHi : ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred < 764 / 100 := by
    unfold ratPoissonDevUpper ratPoissonTermUpper smZZLeadZPtPred atlasZZ4lLeadZPtRawCounts
    simp [Fin.sum_univ_four]; norm_num
  have hTailLo : (1927 / 100 : ℚ) <
      ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred := by
    unfold ratPoissonDevLower ratPoissonTermLower illustrativeTailZZLeadZPtPred atlasZZ4lLeadZPtRawCounts
    simp [Fin.sum_univ_four]; norm_num
  have hSMHiR : (ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred : ℝ) <
      (764 / 100 : ℝ) := by
    have h : ((ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred : ℚ) : ℝ) <
        ((764 / 100 : ℚ) : ℝ) := Rat.cast_lt.mpr hSMHi
    norm_num at h; linarith
  have hTailLoR : (1927 / 100 : ℝ) <
      (ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred : ℝ) := by
    have h : ((1927 / 100 : ℚ) : ℝ) <
        ((ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hTailLo
    norm_num at h; linarith
  exact ⟨hSMLo, hSMHi, lt_of_le_of_lt hsSM.2 hSMHiR, hTailLo, lt_of_lt_of_le hTailLoR hsTail.1⟩

private lemma zzDevLower_le_upper_sm :
    ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred ≤
      ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred := by
  have hs := ratPoissonDev_sandwich (n := atlasZZ4lLeadZPtRawCounts.observed)
    (ν := smZZLeadZPtPred) atlasZZ4lLeadZPtRawCounts.observed_nonneg smZZLeadZPtPred_pos
  exact_mod_cast le_trans hs.1 hs.2

private lemma zzDevLower_le_upper_tail :
    ratPoissonDevLower atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred ≤
      ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred := by
  have hs := ratPoissonDev_sandwich (n := atlasZZ4lLeadZPtRawCounts.observed)
    (ν := illustrativeTailZZLeadZPtPred) atlasZZ4lLeadZPtRawCounts.observed_nonneg illustrativeTailZZLeadZPtPred_pos
  exact_mod_cast le_trans hs.1 hs.2

private lemma hww_chi2_eval_bounds :
    (44 < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH (fun _ => 0))) ∧
      (2600 < atlasHiggsWWPtHFoldedCov.ratChi2Cov
        (foldHiggsWWPtH (fun i => 9 * atlasHiggsWWPtHSMTruth i))) ∧
      ((1234 / 100 : ℚ) < atlasHiggsWWPtHFoldedCov.ratChi2Cov
        (foldHiggsWWPtH (fun i => (1 / 2) * atlasHiggsWWPtHSMTruth i))) ∧
      ((1331 / 100 : ℚ) < atlasHiggsWWPtHFoldedCov.ratChi2Cov
        (foldHiggsWWPtH illustrativeHighPtHiggsWWTruth)) ∧
      (atlasHiggsWWPtHFoldedCov.ratChi2Cov
        (foldHiggsWWPtH (fun i => (96 / 100) * atlasHiggsWWPtHSMTruth i)) < 109 / 100) := by
  simp only [foldHiggsWWPtH, atlasHiggsWWPtH_folded_chi2_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [RatCovDataset.ratChi2Cov_eq_sum_invL];
     simp [atlasHiggsWWPtHUnfoldedCov, atlasHiggsWWPtHSMTruth, illustrativeHighPtHiggsWWTruth,
       Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num)

private lemma score_pass_verdict (name : String) (fd td : ℕ) (hww : Fin 4 → ℚ) (zz : Fin 4 → ℚ)
    (hhww : atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH hww) ≤ 949 / 100)
    (hzz : ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed zz ≤ 949 / 100)
    (hjoint : atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH hww) +
      ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed zz ≤ 1551 / 100) :
    let s := scorePublishedColliderModel name fd td hww zz
    s.passesHWW005 = true ∧ s.passesZZ005 = true ∧ s.passesJoint005 = true ∧
      s.passesBudgetSplit = true := by
  have hc4_05 : chi2CritOfDof 4 .alpha005 = 949 / 100 := rfl
  have hc4_01 : chi2CritOfDof 4 publishedColliderAlphaBudget.alphaHWW = 1328 / 100 := rfl
  have hc4_01z : chi2CritOfDof 4 publishedColliderAlphaBudget.alphaZZ = 1328 / 100 := rfl
  have hc8 : chi2Crit8 = 1551 / 100 := rfl
  refine ⟨decide_eq_true (by linarith), decide_eq_true (by linarith), decide_eq_true (by linarith), ?_⟩
  change (decide _ && decide _) = true
  rw [decide_eq_true (by linarith), decide_eq_true (by linarith)]; rfl

private lemma score_fail_hww (name : String) (fd td : ℕ) (hww : Fin 4 → ℚ) (zz : Fin 4 → ℚ)
    (hhww : 1328 / 100 < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH hww))
    (hzz : 657 / 100 < ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed zz) :
    let s := scorePublishedColliderModel name fd td hww zz
    s.passesHWW005 = false ∧ s.passesJoint005 = false ∧ s.passesBudgetSplit = false := by
  have hc4_05 : chi2CritOfDof 4 .alpha005 = 949 / 100 := rfl
  have hc4_01 : chi2CritOfDof 4 publishedColliderAlphaBudget.alphaHWW = 1328 / 100 := rfl
  have hc8 : chi2Crit8 = 1551 / 100 := rfl
  refine ⟨decide_eq_false (not_le.mpr (by linarith)), decide_eq_false (not_le.mpr (by linarith)), ?_⟩
  change (decide _ && decide _) = false
  rw [decide_eq_false (not_le.mpr (by linarith))]; rfl

/-- Exact pass/fail verdicts across all seven entries in `publishedColliderPool` (five concrete
physics models plus two illustrative spectral shapes `IllustrativeHighPtShape` and
`IllustrativeTailExcess`). -/
theorem publishedColliderPool_verdicts :
    (pubScoreSM3.passesHWW005 = true ∧ pubScoreSM3.passesZZ005 = true ∧
      pubScoreSM3.passesJoint005 = true ∧ pubScoreSM3.passesBudgetSplit = true) ∧
    (pubScoreNoHiggs.passesHWW005 = false ∧ pubScoreNoHiggs.passesJoint005 = false ∧
      pubScoreNoHiggs.passesBudgetSplit = false) ∧
    (pubScoreChiral4Gen.passesHWW005 = false ∧ pubScoreChiral4Gen.passesJoint005 = false ∧
      pubScoreChiral4Gen.passesBudgetSplit = false) ∧
    (pubScoreSingletLarge.passesHWW005 = false ∧ pubScoreSingletLarge.passesJoint005 = false) ∧
    (pubScoreIllustrativeHighPtShape.passesHWW005 = false ∧ pubScoreIllustrativeHighPtShape.passesJoint005 = false ∧
      pubScoreIllustrativeHighPtShape.passesBudgetSplit = false) ∧
    (pubScoreIllustrativeTailExcess.passesZZ005 = false ∧ pubScoreIllustrativeTailExcess.passesJoint005 = false ∧
      pubScoreIllustrativeTailExcess.passesBudgetSplit = false) ∧
    (pubScoreSingletSmall.passesHWW005 = true ∧ pubScoreSingletSmall.passesZZ005 = true ∧
      pubScoreSingletSmall.passesJoint005 = true ∧ pubScoreSingletSmall.passesBudgetSplit = true) := by
  have hSMHWW := atlasHiggsWWPtH_nondiagonal_migration_witness
  have hZZ := atlasZZ4lLeadZPt_poissonDeviance_verdicts
  have hBSM := hww_chi2_eval_bounds
  have hSMle := zzDevLower_le_upper_sm
  have hTailLe := zzDevLower_le_upper_tail
  have hSMZZgt : (657 / 100 : ℚ) < ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred :=
    by linarith [hZZ.1, hSMle]
  have hc4_05 : chi2CritOfDof 4 .alpha005 = 949 / 100 := rfl
  have hc4_01z : chi2CritOfDof 4 publishedColliderAlphaBudget.alphaZZ = 1328 / 100 := rfl
  have hc8 : chi2Crit8 = 1551 / 100 := rfl
  refine ⟨score_pass_verdict _ _ _ _ _ (by linarith [hSMHWW.2.1]) (by linarith [hZZ.2.1])
      (by linarith [hSMHWW.2.1, hZZ.2.1]),
    score_fail_hww _ _ _ _ _ (by linarith [hBSM.1]) hSMZZgt,
    score_fail_hww _ _ _ _ _ (by linarith [hBSM.2.1]) hSMZZgt,
    ⟨decide_eq_false (not_le.mpr (show chi2CritOfDof 4 .alpha005 < pubScoreSingletLarge.hwwFoldedChi2 by
        change _ < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH (fun i => (1 / 2) * atlasHiggsWWPtHSMTruth i)); linarith [hBSM.2.2.1])),
     decide_eq_false (not_le.mpr (show chi2Crit8 < pubScoreSingletLarge.hwwFoldedChi2 + pubScoreSingletLarge.zzDevUpper by
        change _ < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH (fun i => (1 / 2) * atlasHiggsWWPtHSMTruth i)) +
          ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed smZZLeadZPtPred; linarith [hBSM.2.2.1, hSMZZgt]))⟩,
    score_fail_hww _ _ _ _ _ (by linarith [hBSM.2.2.2.1]) hSMZZgt,
    ⟨decide_eq_false (not_le.mpr (show chi2CritOfDof 4 .alpha005 < pubScoreIllustrativeTailExcess.zzDevUpper by
        change _ < ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred; linarith [hZZ.2.2.2.1, hTailLe])),
     decide_eq_false (not_le.mpr (show chi2Crit8 < pubScoreIllustrativeTailExcess.hwwFoldedChi2 + pubScoreIllustrativeTailExcess.zzDevUpper by
        change _ < atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH atlasHiggsWWPtHSMTruth) +
          ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred; linarith [hSMHWW.1, hZZ.2.2.2.1, hTailLe])),
     by
       change (decide _ && decide _) = false
       have hz : decide (ratPoissonDevUpper atlasZZ4lLeadZPtRawCounts.observed illustrativeTailZZLeadZPtPred ≤
           chi2CritOfDof 4 publishedColliderAlphaBudget.alphaZZ) = false :=
         decide_eq_false (not_le.mpr (by linarith [hZZ.2.2.2.1, hTailLe, hc4_01z]))
       rw [hz, Bool.and_false]⟩,
    score_pass_verdict _ _ _ _ _ (by linarith [hBSM.2.2.2.2]) (by linarith [hZZ.2.1])
      (by linarith [hBSM.2.2.2.2, hZZ.2.1])⟩

theorem publishedColliderPool_provenance_clean :
    ∀ s ∈ publishedColliderPool, s.provenanceClean = true := by
  intro s hs
  simp only [publishedColliderPool, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Lexicographic Occam Selection on Published Forward-Folded Collider Data:**
only `SM_3` (`0` BSM dials) and `SingletSmallMix` (`1` BSM dial) survive the joint `α = 0.05`
cut, `SM_3` strictly beats `SingletSmallMix`, and `occamSelect` returns `some SM_3` regardless of
pool ordering. -/
theorem publishedCollider_occam_select :
    occamSurvivors (publishedColliderPool.map (·.toOccamSummary)) =
        [pubScoreSM3.toOccamSummary, pubScoreSingletSmall.toOccamSummary] ∧
      occamBetter pubScoreSM3.toOccamSummary pubScoreSingletSmall.toOccamSummary = true ∧
      occamRank (publishedColliderPool.map (·.toOccamSummary)) =
        [pubScoreSM3.toOccamSummary, pubScoreSingletSmall.toOccamSummary] ∧
      occamSelect (publishedColliderPool.map (·.toOccamSummary)) =
        some pubScoreSM3.toOccamSummary ∧
      occamSelect (publishedColliderPool.reverse.map (·.toOccamSummary)) =
        some pubScoreSM3.toOccamSummary := by
  have hv := publishedColliderPool_verdicts
  have hp : ∀ s ∈ publishedColliderPool, s.provenanceClean = true := publishedColliderPool_provenance_clean
  have hsurv : occamSurvivors (publishedColliderPool.map (·.toOccamSummary)) =
      [pubScoreSM3.toOccamSummary, pubScoreSingletSmall.toOccamSummary] := by
    simp [occamSurvivors, publishedColliderPool, PublishedColliderScore.toOccamSummary,
      hp pubScoreSM3 (by simp [publishedColliderPool]), hp pubScoreNoHiggs (by simp [publishedColliderPool]),
      hp pubScoreChiral4Gen (by simp [publishedColliderPool]), hp pubScoreSingletLarge (by simp [publishedColliderPool]),
      hp pubScoreIllustrativeHighPtShape (by simp [publishedColliderPool]), hp pubScoreIllustrativeTailExcess (by simp [publishedColliderPool]),
      hp pubScoreSingletSmall (by simp [publishedColliderPool]),
      hv.1.2.2.1, hv.2.1.2.1, hv.2.2.1.2.1, hv.2.2.2.1.2, hv.2.2.2.2.1.2.1,
      hv.2.2.2.2.2.1.2.1, hv.2.2.2.2.2.2.2.2.1]
  have hrevSurv : occamSurvivors (publishedColliderPool.reverse.map (·.toOccamSummary)) =
      [pubScoreSingletSmall.toOccamSummary, pubScoreSM3.toOccamSummary] := by
    simp [occamSurvivors, publishedColliderPool, PublishedColliderScore.toOccamSummary,
      hp pubScoreSM3 (by simp [publishedColliderPool]), hp pubScoreNoHiggs (by simp [publishedColliderPool]),
      hp pubScoreChiral4Gen (by simp [publishedColliderPool]), hp pubScoreSingletLarge (by simp [publishedColliderPool]),
      hp pubScoreIllustrativeHighPtShape (by simp [publishedColliderPool]), hp pubScoreIllustrativeTailExcess (by simp [publishedColliderPool]),
      hp pubScoreSingletSmall (by simp [publishedColliderPool]),
      hv.1.2.2.1, hv.2.1.2.1, hv.2.2.1.2.1, hv.2.2.2.1.2, hv.2.2.2.2.1.2.1,
      hv.2.2.2.2.2.1.2.1, hv.2.2.2.2.2.2.2.2.1]
  have hbetter : occamBetter pubScoreSM3.toOccamSummary pubScoreSingletSmall.toOccamSummary = true :=
    (occamBetter_eq_true_iff _ _).mpr (Or.inl (by decide))
  have hnotbetter := occamBetter_asymm hbetter
  have hrank : occamRank (publishedColliderPool.map (·.toOccamSummary)) =
      [pubScoreSM3.toOccamSummary, pubScoreSingletSmall.toOccamSummary] := by
    unfold occamRank; rw [hsurv]; simp [occamInsert, hnotbetter]
  have hrevSel : occamSelect (publishedColliderPool.reverse.map (·.toOccamSummary)) =
      some pubScoreSM3.toOccamSummary := by
    unfold occamSelect occamRank; rw [hrevSurv]; simp [occamInsert, hbetter]
  exact ⟨hsurv, hbetter, hrank, by simp [occamSelect, hrank], hrevSel⟩

/-! ## 5. Concrete Non-Vacuous `paramsOn` Witness and Master Theorem -/

/-- One-parameter truth-level ATLAS `ggF H → WW* → eνμν` universal Higgs scaling family
`c ↦ c · σ_SM^{H→WW*}` on `Obs 4`. -/
def atlasHiggsWWUniversalScalingMap (c : Fin 1 → ℝ) : Obs 4 :=
  fun i => c 0 * (atlasHiggsWWPtHSMTruth i : ℝ)

/-- Non-vacuous `paramsOn` witness: `atlasHiggsWWUniversalScalingMap` has exact `paramsOn = 1`
and `predictionsOn = 3` on `Obs 4`, preserved identically after forward-folding through the
published ATLAS `4 × 4` `p_T^H` migration matrix `atlasHiggsWWPtHDetectorModel`. -/
theorem sanity_atlasHiggsWW_folded_paramsOn_eq_one :
    paramsOn atlasHiggsWWUniversalScalingMap Set.univ = 1 ∧
      predictionsOn atlasHiggsWWUniversalScalingMap Set.univ = 3 ∧
      paramsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ atlasHiggsWWUniversalScalingMap) Set.univ = 1 ∧
      predictionsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ atlasHiggsWWUniversalScalingMap) Set.univ = 3 := by
  let J : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => (atlasHiggsWWPtHSMTruth i : ℝ)
  have hlin : atlasHiggsWWUniversalScalingMap =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) :=
    funext fun c => funext fun i => by
      simp [atlasHiggsWWUniversalScalingMap, J, Matrix.mulVec, dotProduct, mul_comm]
  have hf : HasStrictFDerivAt atlasHiggsWWUniversalScalingMap
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) 0 := by
    rw [hlin]; exact (LinearMap.toContinuousLinearMap _).hasStrictFDerivAt
  have hle : paramsOn atlasHiggsWWUniversalScalingMap Set.univ ≤ 1 := by
    have hdiff : DifferentiableOn ℝ atlasHiggsWWUniversalScalingMap Set.univ := by
      rw [hlin]; exact (LinearMap.toContinuousLinearMap _).differentiable.differentiableOn
    simpa using paramsOn_le_of_factorOn atlasHiggsWWUniversalScalingMap hdiff id (Set.mapsTo_id _)
  have hge : 1 ≤ paramsOn atlasHiggsWWUniversalScalingMap Set.univ := by
    have hrank_pos : 0 < Matrix.rank J := by
      rw [matrix_rank_eq_finrank_range_mulVecLin]
      refine Module.finrank_pos_iff.mpr ⟨⟨Matrix.mulVecLin J (fun _ => 1), ⟨fun _ => 1, rfl⟩⟩, 0, ?_⟩
      intro heq
      have h0 := congrFun (congrArg Subtype.val heq) 0
      simp [J, Matrix.mulVec, dotProduct, atlasHiggsWWPtHSMTruth] at h0
    exact (Nat.succ_le_of_lt hrank_pos).trans (matrix_rank_le_paramsOn hf Filter.univ_mem)
  have hpar : paramsOn atlasHiggsWWUniversalScalingMap Set.univ = 1 := by omega
  have hpred : predictionsOn atlasHiggsWWUniversalScalingMap Set.univ = 3 := by
    unfold predictionsOn; omega
  have hinv := published_atlas_detectors_preserve_paramsOn atlasHiggsWWUniversalScalingMap Set.univ
  exact ⟨hpar, hpred, hinv.2.2.1.trans hpar, hinv.2.2.2.trans hpred⟩

/-- **Master Theorem for Published HEPData Detector-Response Forward Folding and Occam Selection.** -/
theorem published_response_occam_run_master :
    atlasZZ4lJets60DetectorModel.response.det ≠ 0 ∧
      atlasHiggsWWPtHDetectorModel.response.det ≠ 0 ∧
      (poissonDeviance (fun i => (atlasZZ4lJets60RawCounts i : ℝ))
          (fun i => (atlasZZ4lJets60FullFolded i : ℝ)) < (12 / 1000 : ℝ)) ∧
      ((6 : ℝ) < poissonDeviance (fun i => (atlasZZ4lJets60RawCounts i : ℝ))
          (fun i => (atlasZZ4lJets60DiagFolded i : ℝ))) ∧
      (atlasHiggsWWPtHFoldedCov.ratChi2Cov (foldHiggsWWPtH atlasHiggsWWPtHSMTruth) < 93 / 100) ∧
      ((383 / 100 : ℚ) <
          atlasHiggsWWPtHFoldedCov.ratChi2Cov (diagFoldHiggsWWPtH atlasHiggsWWPtHSMTruth)) ∧
      (publishedColliderAlphaBudget.leftover = 3 / 100 ∧ 0 < publishedColliderAlphaBudget.leftover) ∧
      (∀ s ∈ publishedColliderPool, s.provenanceClean = true) ∧
      (occamSurvivors (publishedColliderPool.map (·.toOccamSummary)) =
          [pubScoreSM3.toOccamSummary, pubScoreSingletSmall.toOccamSummary]) ∧
      (occamSelect (publishedColliderPool.map (·.toOccamSummary)) =
          some pubScoreSM3.toOccamSummary) ∧
      (occamSelect (publishedColliderPool.reverse.map (·.toOccamSummary)) =
          some pubScoreSM3.toOccamSummary) ∧
      (paramsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ atlasHiggsWWUniversalScalingMap) Set.univ = 1 ∧
        predictionsOn (atlasHiggsWWPtHDetectorModel.foldCounts ∘ atlasHiggsWWUniversalScalingMap) Set.univ = 3) := by
  exact ⟨atlasZZ4lJets60DetectorModel_det_ne_zero,
    atlasHiggsWWPtHDetectorModel_det_ne_zero,
    atlasZZ4lJets60_nondiagonal_folding_witness.1,
    atlasZZ4lJets60_nondiagonal_folding_witness.2.1,
    atlasHiggsWWPtH_nondiagonal_migration_witness.2.1,
    atlasHiggsWWPtH_nondiagonal_migration_witness.2.2.1,
    ⟨publishedColliderAlphaBudget_valid.2.1, publishedColliderAlphaBudget_valid.2.2.1⟩,
    publishedColliderPool_provenance_clean,
    publishedCollider_occam_select.1,
    publishedCollider_occam_select.2.2.2.1,
    publishedCollider_occam_select.2.2.2.2,
    ⟨sanity_atlasHiggsWW_folded_paramsOn_eq_one.2.2.1,
      sanity_atlasHiggsWW_folded_paramsOn_eq_one.2.2.2⟩⟩

end EverythingIsALie.Occam
