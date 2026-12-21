/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Occam.MultiGroupOccamMenu
import EverythingIsALie.Foundations.Translators.SSBAndVacuumCompiler
import EverythingIsALie.Foundations.Translators.GeneralModelTranslator
import EverythingIsALie.Foundations.Occam.AutomatedMultiGroupOccamRun
import EverythingIsALie.Foundations.Translators.YukawaCoupledTwoLoopRG
import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Foundations.RGAndLikelihood.NumericalLayerCertificates
import EverythingIsALie.Foundations.Occam.CorrelatedNumericalOccamLayer
import EverythingIsALie.Foundations.RGAndLikelihood.DetectorBinnedLikelihood
import EverythingIsALie.Data.DetectorBinnedDatasets
import EverythingIsALie.Foundations.Occam.DetectorLevelOccamRun
import EverythingIsALie.Foundations.Occam.SMOneGenStructuralOccamRun
import EverythingIsALie.Foundations.Occam.ThreeGenOccamBenchmark
import EverythingIsALie.Foundations.Occam.CosmologyOccamRun

/-!
# Full Multi-Layer Occam Predictivity Compiler Master Module

Integrates the four provenance-separated layers of the Occam predictivity compiler:
1. **Menu & Bordism Filter (`MultiGroupOccamMenu`, `SMOneGenStructuralOccamRun`):** `546` 1-gen SM
   structural-box models and `360` multi-group (`SM3`, `SU(5)`, `SO(10)`, Pati–Salam, `U(1)_X`)
   perturbatively and Witten-globally anomaly-free models (`221` `Spin-ℤ₄`-safe), both with strict
   `kraftSum < 1`, `remainingAlpha > 0`, and infinite-tail family-wise chance-fit bounds `< 0.05`.
2. **SSB, Vacuum Stability, & General Tree-Level Translator (`SSBAndVacuumCompiler`,
   `GeneralModelTranslator`, `AutomatedMultiGroupOccamRun`, `ThreeGenOccamBenchmark`,
   `CosmologyOccamRun`):** `180 / 360` viable SM-preserving vacua (`168` custodial + `12`
   non-custodial triplet), `180` scored (`+12` Pati–Salam coverage gain), `115` beating the
   `rawDirect` baseline, `21` clean-pheno survivors (`15` `Spin-ℤ₄`-clean), Li (1974) `SU(5)`
   `24_H` minimization (`V_321 < V_41 ↔ b > 0`), 2HDM copositivity, CCB obstructions, and
   algorithmic 3-gen SM `18` non-`θ` continuous physical parameters.
3. **Correlated Covariance, Numerical Certificates, & Yukawa-Coupled 2-Loop RG
   (`YukawaCoupledTwoLoopRG`, `CorrelatedCovarianceData`, `NumericalLayerCertificates`,
   `CorrelatedNumericalOccamLayer`):** tagged `.numericalComputed` / `.modelInferred`; `8`-model
   correlated `(S, T)` + ATLAS `(κ_V, κ_F)` + rare-decay + 2-loop RG suite (`occamSelect = some
   SM_3`, `5` excluded, SM Higgs metastability crossing `t ∈ (16, 20)`), preserving `paramsOn`
   under correlated whitening and fixed tolerances.
4. **Binned Event-Count & Cross-Section Likelihood (`DetectorBinnedLikelihood`,
   `DetectorBinnedDatasets`, `DetectorLevelOccamRun`):** `rawDirect` Daya Bay 6-AD raw IBD counts
   (`90,792` candidates with Table II no-oscillation expectations; Baker–Cousins Poisson deviance
   `D ≈ 34.71 > 34` no-osc vs. `D ≈ 4.96 < 5` osc, and Pearson `χ² ≈ 34.22` vs. `4.95` in the
   binned scorer; plus `5,546,118` 3158-day counts) and `rawDirect` OPAL/LEP 7-point `Z`-lineshape
   (`N_ν = 3` vs. `2, 4`), paired with `modelInferred` particle-level unfolded LHC Run-2 6-bin
   `H → γγ` fiducial cross-sections (ATLAS 2022 Table 4 + CMS 2023), illustrative invertible
   `6 × 6` and `5 × 5` response matrices preserving `paramsOn`, and `6`-model provenance-separated
   binned Occam ranking (`occamSelect = some SM_3` in both views).
-/

open MeasureTheory Set Filter _root_.Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Foundations
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open scoped Matrix

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Gauge.RG
open EverythingIsALie.Gauge.Predictivity

/-! ## 1. Cross-Layer Provenance & Scope Separation Record (`CompilerLayerSummary`) -/

/-- Pure-data summary of the exact counts, selections, and provenance tags across all four
layers of the Occam predictivity compiler (zero `Prop` fields). -/
structure CompilerLayerSummary where
  oneGenBoxModels          : ℕ
  multiGroupModels         : ℕ
  multiGroupWittenSafe     : ℕ
  multiGroupSpinZ4Safe     : ℕ
  layer1EvalTag            : EvalLayer
  viableVacuumCount        : ℕ
  custodialViableCount     : ℕ
  nonCustodialTripletCount : ℕ
  directScoreableCount     : ℕ
  beatsDirectBaselineCount : ℕ
  cleanPhenoSurvivorCount  : ℕ
  spinZ4CleanSurvivorCount : ℕ
  sm3NonThetaParams        : ℕ
  layer2EvalTag            : EvalLayer
  correlatedSuiteCount     : ℕ
  correlatedSurvivorCount  : ℕ
  correlatedExcludedCount  : ℕ
  layer3ModelEvalTag       : EvalLayer
  layer3DatasetProvenance  : DataProvenance
  layer3SelectedModel      : Option String
  dayaBayTotalIBDCounts    : ℚ
  dayaBay6ADCounts         : ℚ
  lepScanBins              : ℕ
  lhcHiggsFiducialBins     : ℕ
  detectorPoolCount        : ℕ
  detectorSurvivorCount    : ℕ
  layer4DirectProvenance   : DataProvenance
  layer4UnfoldedProvenance : DataProvenance
  layer4DirectSelected     : Option String
  layer4SelectedModel      : Option String
  deriving DecidableEq, Repr

/-- Canonical compiler summary computed directly from the four verified layers. -/
def fullCompilerLayerSummary : CompilerLayerSummary :=
  let ov := automatedMultiGroupReport.overall
  let corrScored := correlatedNumericalSuite.map scoreCorrelatedNumerical
  let corrRanked := occamRank corrScored
  let detDirectScored := detectorBenchmarkPool.map (·.toDirectOccamSummary)
  let detScored := detectorBenchmarkPool.map (·.toOccamSummary)
  let detRanked := occamRank detScored
  { oneGenBoxModels          := smStructuralDualReport.totalConsistentModels
    multiGroupModels         := ov.totalModels
    multiGroupWittenSafe     := ov.wittenSafeCount
    multiGroupSpinZ4Safe     := ov.spinZ4SafeCount
    layer1EvalTag            := .provedGroupTheory
    viableVacuumCount        := ov.viableVacuumCount
    custodialViableCount     := ov.viableSMVacuumCount
    nonCustodialTripletCount := ov.nonCustodialTripletCount
    directScoreableCount     := ov.directScoreableCount
    beatsDirectBaselineCount := ov.beatsDirectBaselineCount
    cleanPhenoSurvivorCount  := ov.cleanPhenoSurvivorCount
    spinZ4CleanSurvivorCount := ov.spinZ4CleanSurvivorCount
    sm3NonThetaParams        := (compileLagrangianBudget sm3GenTranslatorModel).totalNonThetaParams
    layer2EvalTag            := .provedTreeLevel
    correlatedSuiteCount     := correlatedNumericalSuite.length
    correlatedSurvivorCount  := corrRanked.length
    correlatedExcludedCount  := correlatedNumericalSuite.length - corrRanked.length
    layer3ModelEvalTag       := sm3Entry.evalLayer
    layer3DatasetProvenance  := pdg2024ObliqueST.provenance 0
    layer3SelectedModel      := (occamSelect corrScored).map (·.name)
    dayaBayTotalIBDCounts    := ∑ i, dayaBayHallCounts2023.observed i
    dayaBay6ADCounts         := ∑ i, dayaBay6ADCounts2012.observed i
    lepScanBins              := 7
    lhcHiggsFiducialBins     := 6
    detectorPoolCount        := detectorBenchmarkPool.length
    detectorSurvivorCount    := detRanked.length
    layer4DirectProvenance   := dayaBay6ADCounts2012.provenance
    layer4UnfoldedProvenance := lhcHiggsFiducialDataset.provenance
    layer4DirectSelected     := (occamSelect detDirectScored).map (·.name)
    layer4SelectedModel      := (occamSelect detScored).map (·.name) }

private lemma smStructuralBoxMenu_kraftSum_lt_one :
    (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 := by
  have hpos := smStructuralBoxMenu_kraft_remainder_bounds.1
  unfold remainingAlpha remainingAlphaOf preRegisteredAlpha at hpos
  change (1 / 20 : ℚ) * (1 - (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum) > 0 at hpos
  linarith

/-- **Cross-Layer Provenance & Scope Certification Theorem:** certifies all four layers in
`fullCompilerLayerSummary` alongside strict Kraft bounds `< 1` and `remainingAlpha > 0`, Li (1974)
`SU(5)` minimization, 2HDM copositivity, CCB obstructions, SM Higgs metastability crossing
`t ∈ (16, 20)`, and Daya Bay / LEP / LHC binned likelihood discrimination. -/
theorem fullCompilerLayerSummary_certified :
    let s := fullCompilerLayerSummary
    (s.oneGenBoxModels = 546 ∧ s.multiGroupModels = 360 ∧ s.multiGroupWittenSafe = 360 ∧
      s.multiGroupSpinZ4Safe = 221 ∧ s.layer1EvalTag = .provedGroupTheory ∧
      (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
      0 < remainingAlpha preRegisteredAlpha smStructuralBoxMenu.models ∧
      (multiGroupStructuralMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
      0 < remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models) ∧
    (s.viableVacuumCount = 180 ∧ s.custodialViableCount = 168 ∧ s.nonCustodialTripletCount = 12 ∧
      s.directScoreableCount = 180 ∧ s.beatsDirectBaselineCount = 115 ∧
      s.cleanPhenoSurvivorCount = 21 ∧ s.spinZ4CleanSurvivorCount = 15 ∧
      s.sm3NonThetaParams = 18 ∧ s.layer2EvalTag = .provedTreeLevel ∧
      (∀ {μSq a b : ℝ}, 0 < μSq → 0 < 15 * a + 7 * b → 0 < 10 * a + 13 * b →
        (su5MinEnergy321 μSq a b < su5MinEnergy41 μSq a b ↔ 0 < b)) ∧
      (∀ lam1 lam2 lam3 : ℝ,
        (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≠ 0 ∨ y ≠ 0) →
          0 < lam1 * x ^ 2 + lam2 * y ^ 2 + 2 * lam3 * x * y) ↔
        (0 < lam1 ∧ 0 < lam2 ∧ 0 < lam3 + Real.sqrt (lam1 * lam2))) ∧
      (∀ {g gp : ℝ}, g ≠ 0 → gp ≠ 0 → ∀ T3 Y v : ℝ, v ≠ 0 → T3 + Y ≠ 0 →
        0 < (![gp, g] ⬝ᵥ (neutralSectorMassSq g gp [(T3, Y, v)] *ᵥ ![gp, g])) / (g ^ 2 + gp ^ 2)) ∧
      (∀ v : Fin 3 → ℂ, v ≠ 0 → su3H1 *ᵥ v ≠ 0 ∨ su3H2 *ᵥ v ≠ 0)) ∧
    (s.correlatedSuiteCount = 8 ∧ s.correlatedSurvivorCount = 3 ∧ s.correlatedExcludedCount = 5 ∧
      s.layer3ModelEvalTag.isNumericalComputed = true ∧
      s.layer3DatasetProvenance.isModelInferred = true ∧
      s.layer3SelectedModel = some "SM_3" ∧
      0 < (fromLoopState (smRunLoop 16 1)).lam ∧ (fromLoopState (smRunLoop 20 1)).lam < 0) ∧
    (s.dayaBayTotalIBDCounts = 5546118 ∧ s.dayaBay6ADCounts = 90792 ∧
      s.lepScanBins = 7 ∧ s.lhcHiggsFiducialBins = 6 ∧
      s.detectorPoolCount = 6 ∧ s.detectorSurvivorCount = 2 ∧
      s.layer4DirectProvenance.isDirectReading = true ∧
      s.layer4UnfoldedProvenance.isModelInferred = true ∧
      s.layer4DirectSelected = some "SM_3" ∧
      s.layer4SelectedModel = some "SM_3" ∧
      34 < poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR 0) ∧
      poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR (851 / 10000)) < 5 ∧
      ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 3 (lepZLineshapeDataset.binCenter i)) < 7 ∧
      1000 < ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 2 (lepZLineshapeDataset.binCenter i)) ∧
      1000 < ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 4 (lepZLineshapeDataset.binCenter i)) ∧
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred < chi2CritOfDof 6 .alpha005) := by
  have h1g := step4_structural_box_sm_run_certified
  have h360 := automated_multi_group_360_certified
  have hkr := multiGroupStructuralMenu_kraft_and_remainingAlpha
  have hcorr := correlated_suite_occam_ranking
  have hdetDir := detectorBenchmark_directView_occam_select
  have hdet := detectorBenchmark_occam_rank_and_select
  dsimp only [fullCompilerLayerSummary]
  rw [h360.1, hcorr.1, hcorr.2.1, hdetDir.2, hdet.2.2.1, hdet.2.2.2]
  refine ⟨⟨h1g.1.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl, smStructuralBoxMenu_kraftSum_lt_one,
      smStructuralBoxMenu_kraft_remainder_bounds.1, hkr.1, hkr.2.1⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, generalModelTranslator_benchmark_suite.1.2.2.2.2.2.2.2.2.2.2.1,
      rfl, fun hμ h1 h2 => (su5_adjoint_minimization_li1974 hμ h1 h2).2.2.2.2.2.2,
      twoHDM_copositivity_iff, fun hg hgp => (charge_breaking_obstruction hg hgp).1,
      su3_color_breaking_obstruction.2.1⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, sm_higgs_instability_certificate.2.1,
      sm_higgs_instability_certificate.2.2.1⟩,
    ⟨dayaBay_total_candidates_2023, dayaBay_total_candidates_2012, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, dayaBay6AD_poissonDeviance_noOsc_gt_34, dayaBay6AD_poissonDeviance_osc_lt_5,
      lep_nNu3_chi2_lt_seven, lep_nNu2_chi2_gt_1000, lep_nNu4_chi2_gt_1000,
      lhcHiggs_sm_chi2_lt_crit.2⟩⟩

/-! ## 2. Output-Side `Foundations.Parameters.paramsOn` Preservation Across All Compiler Layers -/

/-- **Cross-Layer `Foundations.Parameters.paramsOn` Preservation Theorem:** output-side `Foundations.Parameters.paramsOn` is
bounded by Santamaria flavor-orbit quotients (`≤ 18` for 3-gen SM, `≤ 15` for 3-gen minimal
`SU(5)`) and strictly preserved under correlated covariance whitening + fixed numerical tolerance
attachment as well as invertible `6 × 6` Daya Bay and LHC Run-2 `H → γγ` forward folding. -/
theorem compiler_paramsOn_preserved_across_all_layers :
    (∀ (V G : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
        (d_ops d_flav d_stab obsDim : ℕ) (act : G → V → V)
        (Φ : V → Obs obsDim) (_ : ∀ g v, Φ (act g v) = Φ v)
        (Ω : Set V) (_ : ∀ g v, v ∈ Ω → act g v ∈ Ω) (_ : DifferentiableOn ℝ Φ Ω)
        (D : Set V) (_ : D ⊆ Ω) (ι : Type) [Countable ι]
        (s : ι → Set (Fin (d_ops - (d_flav - d_stab)) → ℝ))
        (chart : ι → (Fin (d_ops - (d_flav - d_stab)) → ℝ) → V)
        (_ : ∀ idx, DifferentiableOn ℝ (chart idx) (s idx))
        (_ : ∀ v ∈ D, ∃ idx x, x ∈ s idx ∧ ∃ g : G, act g v = chart idx x),
      paramsOn Φ D ≤ d_ops - (d_flav - d_stab)) ∧
    (∀ (obsDim : ℕ)
        (Φ : (Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs → Obs obsDim)
        (_ : ∀ g p, Φ (fullLagrangianAct (fun (_ : PUnit.{1}) v => v) g p) = Φ p)
        (Ω : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs))
        (_ : ∀ g p, p ∈ Ω → fullLagrangianAct (fun (_ : PUnit.{1}) v => v) g p ∈ Ω)
        (_ : DifferentiableOn ℝ Φ Ω)
        (D : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs))
        (_ : ∀ p ∈ D, p.2.2 ∈ SM3YukawaCanonicalChart) (_ : D ⊆ Ω),
      paramsOn Φ D ≤ 18) ∧
    (∀ (obsDim : ℕ)
        (Φ : (Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs → Obs obsDim)
        (_ : ∀ g p, Φ (fullLagrangianAct (fun (_ : PUnit.{1}) v => v) g p) = Φ p)
        (Ω : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs))
        (_ : ∀ g p, p ∈ Ω → fullLagrangianAct (fun (_ : PUnit.{1}) v => v) g p ∈ Ω)
        (_ : DifferentiableOn ℝ Φ Ω)
        (D : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs))
        (_ : ∀ p ∈ D, p.2.2 ∈ SU5CanonicalChart 3) (_ : D ⊆ Ω),
      paramsOn Φ D ≤ 15) ∧
    (∀ (α : Type*) (n k : ℕ) (D : RatCovDataset n) (f : α → Obs n) (S : Set α) (tol : Fin k → ℝ),
      paramsOn (attachFixedTolerances tol ∘ D.toCovMeasurement.whiten ∘ f) S = paramsOn f S ∧
      predictionsOn (D.toCovMeasurement.whiten ∘ f) S = predictionsOn f S) ∧
    (∀ (α : Type*) (k : ℕ) (f : α → Obs 4) (S : Set α) (tol : Fin k → ℝ),
      paramsOn (attachFixedTolerances tol ∘ jointSTHiggsCovMeas.whiten ∘ f) S = paramsOn f S) ∧
    (∀ (α : Type*) (n k : ℕ) (f : α → Obs n) (D : Set α) (tol : Fin k → ℝ)
        (M : Measurement n) (sigmaTh : Fin n → ℝ) (hth : ∀ i, 0 ≤ sigmaTh i),
      paramsOn (attachFixedTolerances tol ∘ f) D = paramsOn f D ∧
      paramsOn (whiten (M.withTheoryError sigmaTh hth) ∘ f) D = paramsOn f D) ∧
    (∀ (α : Type*) (bkgDB : Fin 6 → ℚ) (bkgATLAS : Fin 5 → ℚ)
        (hbkgDB : ∀ i, 0 ≤ bkgDB i) (hbkgATLAS : ∀ i, 0 ≤ bkgATLAS i)
        (σ6 : α → Obs 6) (σ5 : α → Obs 5) (S : Set α),
      paramsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).foldCounts ∘ σ6) S =
        paramsOn σ6 S ∧
      predictionsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).foldCounts ∘ σ6) S =
        predictionsOn σ6 S ∧
      paramsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).foldCounts ∘ σ5) S =
        paramsOn σ5 S ∧
      predictionsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).foldCounts ∘ σ5) S =
        predictionsOn σ5 S) ∧
    (paramsOn (atlasRun2HiggsKappaVF.toCovMeasurement.whiten ∘ singletPortalKappaVFMap) singletPortalDomain = 1 ∧
      paramsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel (fun _ => 0) (fun _ => le_refl 0)).foldCounts ∘
        atlasSingletScalingMap) Set.univ = 1) :=
  ⟨fun _ _ _ _ _ _ _ _ act _ hInv _ hΩInv hDiff _ hDΩ _ _ s chart hChartDiff hCov =>
      (santamaria_orbit_paramsOn_le act hInv hΩInv hDiff hDΩ s chart hChartDiff hCov).1,
   fun _ _ hInv _ hΩInv hDiff _ hD hDΩ => (sm3Gen_santamaria_paramsOn_le hInv hΩInv hDiff hD hDΩ).1,
   fun _ _ hInv _ hΩInv hDiff _ hD hDΩ => (su5_3gen_santamaria_paramsOn_le hInv hΩInv hDiff hD hDΩ).1,
   fun _ _ _ D f S tol => correlated_numerical_layer_preserves_paramsOn D f S tol,
   fun _ _ f S tol => (jointSTHiggsCovMeas_chi2_and_paramsOn ![0, 0] ![1, 1] f S tol).2,
   fun _ _ _ f D tol M sigmaTh hth => numerical_cert_preserves_paramsOn f D tol M sigmaTh hth,
   fun _ bkgDB bkgATLAS hbkgDB hbkgATLAS σ6 σ5 S =>
     ⟨(illustrativeDayaBayResponseMatrix_paramsOn_predictionsOn_eq bkgDB hbkgDB σ6 S).1,
      (illustrativeDayaBayResponseMatrix_paramsOn_predictionsOn_eq bkgDB hbkgDB σ6 S).2,
      (illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq bkgATLAS hbkgATLAS σ5 S).1,
      (illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq bkgATLAS hbkgATLAS σ5 S).2⟩,
   ⟨singletPortal_kappaVF_paramsOn.2.2.2, sanity_atlas_singlet_folded_paramsOn_eq_one.2.2.1⟩⟩

/-! ## 3. Cross-Layer `SM_3` Consistency and Multi-Layer Exclusions -/

/-- **Cross-Layer Consistency of 3-Generation SM (+ `3 ν_R`):** simultaneously clears
(a) perturbative + Witten `ℤ₂` + `Spin-ℤ₄` consistency and `viableSMVacuum` (`147` bits,
`cleanPhenoSurvivor = true`, `18` SM non-`θ` continuous parameters, CKM + KATRIN + DESI NO);
(b) correlated `(S, T)`, `(S, T, U)`, ATLAS `(κ_V, κ_F)`, HFLAV `B → X_s γ`, and numerical Occam
selection (`occamSelect = some SM_3`), with 2-loop Higgs metastability crossing `t ∈ (16, 20)`;
(c) binned Daya Bay 6-AD raw counts (`D < 5`), LEP `Z`-lineshape (`N_ν = 3`, `χ² < 7`), and
unfolded LHC Run-2 `H → γγ` (`χ² < χ²_crit(6)`), with `occamSelect = some SM_3` in both the
`rawDirect`-only and full views. -/
theorem sm3_consistent_across_all_compiler_layers :
    (sm3Gen3NuRModel ∈ multiGroupSpinZ4Submenu.models ∧
      IsReductiveAnomalyFree sm3Gen3NuRModel.gauge sm3Gen3NuRModel.fermions ∧
      passesGlobalAnomalyFilter sm3Gen3NuRModel = true ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).vacuumReport.status = .viableSMVacuum ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).passesWitten = true ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).passesSpinZ4 = true ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).beatsDirectBaseline = true ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).cleanPhenoSurvivor = true ∧
      (evaluateAutomatedModel sm3Gen3NuRModel).descBits = 147 ∧
      (compileLagrangianBudget sm3GenTranslatorModel).totalNonThetaParams = 18 ∧
      rep3GenSM3NuR.fullWithCKMBeatsBaseline = true ∧
      cosmoRep3GenSM3NuR.noRegionAllowedLCDM = true ∧
      cosmoRep3GenSM3NuR.lcdmAllPredWithCKMBeats = true) ∧
    (pdg2024ObliqueST.ratChi2Cov ![0, 0] ≤ chi2CritOfDof 2 .alpha005 ∧
      pdg2024ObliqueSTU.ratChi2Cov ![0, 0, 0] ≤ chi2CritOfDof 3 .alpha005 ∧
      atlasRun2HiggsKappaVF.ratChi2Cov ![1, 1] ≤ chi2CritOfDof 2 .alpha005 ∧
      rareProcessLimits2024.bToXsGamma.chi2WithTheory
        rareProcessLimits2024.bToXsGamma.smTheoryMean < chi2CritOfDof 1 .alpha005 ∧
      passesCorrelatedNumerical sm3Entry = true ∧
      occamSelect (correlatedNumericalSuite.map scoreCorrelatedNumerical) =
        some (scoreCorrelatedNumerical sm3Entry) ∧
      0 < (fromLoopState (smRunLoop 16 1)).lam ∧ (fromLoopState (smRunLoop 20 1)).lam < 0) ∧
    (poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR (851 / 10000)) < 5 ∧
      scoreSM3.directViewIsRawDirect = true ∧ scoreSM3.lhcTaggedModelInferred = true ∧
      scoreSM3.passesDayaBay = true ∧ scoreSM3.passesLEP = true ∧
      scoreSM3.passesDirectJoint = true ∧ scoreSM3.passesLHC = some true ∧
      scoreSM3.passesFullJoint = true ∧
      scoreSM3.dayaBayChi2 < 5 ∧ scoreSM3.lepChi2 < 7 ∧
      scoreSM3.lhcChi2.getD 0 < chi2CritOfDof 6 .alpha005 ∧
      occamSelect (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
        some scoreSM3.toDirectOccamSummary ∧
      occamSelect (detectorBenchmarkPool.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary) := by
  have hbm := automated_multi_group_benchmark_witnesses.1
  have hmem := multiGroupMenu_benchmarks_and_decoys_verified
  have h3g := threeGen_occam_headline_certified.2.2.1.1
  have hcosSM3 := cosmology_occam_run_certified.2.2.1.2.2.2.2.2.2.2.2.2.1
  simp only [Prod.mk.injEq] at hcosSM3
  have hdet := scoreSM3_verdict
  exact ⟨⟨hmem.2.2.1.2.2.1, threeGen_models_anomalyFree.2.2.2.1,
      multiGroupStructuralMenu_allGlobalAnomalyFree _ hmem.1.2.1,
      hbm.1, hbm.2.1, hbm.2.2.1, hbm.2.2.2.2.1, hbm.2.2.2.2.2.1, hbm.2.2.2.2.2.2,
      generalModelTranslator_benchmark_suite.1.2.2.2.2.2.2.2.2.2.2.1,
      h3g.2.2.2.2.2.2.2.2.2.1, hcosSM3.2.2.2.2.2.2.1, hcosSM3.2.2.2.2.2.2.2⟩,
    ⟨sm_passes_pdg2024_oblique_ST, sm_passes_pdg2024_oblique_STU, sm_passes_atlas_run2_higgs,
      rare_process_limits_sanity.2.2.2.2.2.2.1, sm3_benchmark_verified.2.1,
      correlated_suite_occam_ranking.2.1, sm_higgs_instability_certificate.2.1,
      sm_higgs_instability_certificate.2.2.1⟩,
    ⟨dayaBay6AD_poissonDeviance_osc_lt_5, hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2.1,
      hdet.2.2.2.2.1, hdet.2.2.2.2.2.1, hdet.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2.1,
      hdet.2.2.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2.2.2,
      detectorBenchmark_directView_occam_select.2,
      detectorBenchmark_occam_rank_and_select.2.2.2⟩⟩

/-- **Multi-Layer Exclusions of Minimal `SU(5)` and Chiral 4th Generation:**
minimal `SU(5)` fails across vacuum/SSB, `Spin-ℤ₄`, Yukawa-coupled 2-loop gauge running (`t = 32`),
and dimension-6 Super-K proton decay (`0 ≤ M_X ≤ 2 × 10¹⁵ GeV`); for a chiral 4th generation,
correlated `(S, T)` excludes the mass-degenerate point `(0.21, 0)` (mass splitting `ΔT ≈ 0.29`
relieves `(S, T)` down to `χ² ≈ 6.26`), `rawDirect` LEP `Z`-lineshape (`N_ν = 4`) excludes only
the light-`ν_4` variant (`m(ν_4) < M_Z / 2`), and heavy-quark LHC gluon fusion `κ_g = 3` (`χ² >
150`) excludes the generic mass-split heavy-`ν_4` chiral 4th generation (`H → γγ` is left unscored
in the binned benchmark). -/
theorem minimal_su5_and_chiral4gen_multi_layer_exclusions :
    ((evaluateAutomatedModel su5MinimalModel).vacuumReport.status = .unbrokenGUT ∧
      (evaluateAutomatedModel su5MinimalModel).hasViableVacuum = false ∧
      su5Broken3Gen ∉ multiGroupSpinZ4Submenu.models ∧
      rep3GenSU5Broken.directStage1Passes = false ∧
      rep3GenSU5_3NuR.thresholdSuperKHardPasses = false ∧
      rep3GenSU5_3NuR.noCKMThresholdStage1Passes = false ∧
      (evaluateAutomatedModel su5Broken3NuR3Gen).cleanPhenoSurvivor = false ∧
      8 < alphaInvOfLoop (smRunLoop 32 1).g2sq - alphaInvOfLoop (smRunLoop 32 1).g1sq ∧
      7 < alphaInvOfLoop (smRunLoop 32 1).g3sq - alphaInvOfLoop (smRunLoop 32 1).g1sq ∧
      (∀ M_X : ℝ, 0 ≤ M_X → M_X ≤ 2 * 10 ^ 15 →
        2 * protonLifetimeYr M_X (1 / 40) < (superKProtonLimit.bound : ℝ) ∧
        ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr M_X (1 / 40))) ∧
      passesCorrelatedNumerical minimalSU5Entry = false) ∧
    ((1 / 5 : ℝ) < deltaS_4gen ∧
      15 < pdg2024ObliqueST.ratChi2Cov chiral4GenEntry.stPred ∧
      passesCorrelatedNumerical chiral4GenEntry = false ∧
      kappaG_4gen = 3 ∧ sigmaGGH_ratio_4gen = 9 ∧
      (150 : ℝ) < ((kappaG_4gen : ℝ) - 101 / 100) ^ 2 / ((6 / 100 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) ∧
      1000 < scoreSM4Gen.lepChi2 ∧ scoreSM4Gen.passesLEP = false ∧
      scoreSM4Gen.passesDirectJoint = false ∧ scoreSM4Gen.passesFullJoint = false) := by
  have hbm := automated_multi_group_benchmark_witnesses
  have h3g1 := threeGen_occam_headline_certified.1
  have h3g2 := threeGen_occam_headline_certified.2.1
  have h4c := chiral4Gen_benchmark_excluded
  have h4d := scoreSM4Gen_verdict
  exact ⟨⟨hbm.2.2.1.1, hbm.2.2.1.2.1, multiGroupMenu_benchmarks_and_decoys_verified.2.2.1.2.1,
      h3g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h3g2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h3g2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hbm.2.2.2.1.2.2.2.2.2,
      sm_coupled_vs_gauge_only_t32.2.2.2.1, sm_coupled_vs_gauge_only_t32.2.2.2.2,
      protonDecay_scaling_and_superK_bound.2.2.1, minimalSU5_benchmark_excluded.1⟩,
    ⟨h4c.2.2.2.1, h4c.1, h4c.2.2.1, h4c.2.2.2.2.1, h4c.2.2.2.2.2.1, h4c.2.2.2.2.2.2,
      h4d.2.2.2.2.2.2, h4d.2.2.2.1, h4d.2.2.2.2.1, h4d.2.2.2.2.2.1⟩⟩

/-! ## 4. Unified Master Theorem & Non-Vacuity Sanity Checks -/

/-- **Unified Master Theorem for the Full Multi-Layer Occam Predictivity Compiler:**
combines menu & bordism enumeration, SSB/vacuum & general tree-level translation, Yukawa-coupled
2-loop RG & correlated covariance numerical certificates, detector-level binned event-count and
cross-section likelihoods, cross-layer `SM_3` consistency, minimal `SU(5)` & chiral 4th-gen
exclusions, and provenance-separated 3-generation neutrino/cosmology bounds. -/
theorem full_occam_predictivity_compiler_master :
    (smStructuralDualReport.totalConsistentModels = 546 ∧
      multiGroupStructuralMenu.models.length = 360 ∧
      automatedMultiGroupReport.overall.spinZ4SafeCount = 221 ∧
      (smStructuralBoxMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
      (multiGroupStructuralMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
      (let winners := multiGroupStructuralMenu.models.filter fun m => (evaluateAutomatedModel m).beatsDirectBaseline
       volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, automatedDirectTube m) / volume chargeNeutralityUnitBox <
         ENNReal.ofReal (preRegisteredAlpha : ℝ))) ∧
    ((∀ m : LieModelSpec,
        (compileVacuumSSB m).goldstoneCount + (compileVacuumSSB m).dimUnbroken =
          dimReductiveGroup m.gauge) ∧
      automatedMultiGroupReport.overall =
        ⟨"All 360 Multi-Group Models", 360, 360, 221, 168, 12, 180, 34, 146, 0, 174, 168, 180, 115, 70, 21, 15, some 96⟩ ∧
      automatedMultiGroupReport.psStats.oldTranslatorScoredCount = 0 ∧
      automatedMultiGroupReport.psStats.directScoreableCount = 12 ∧
      (compileLagrangianBudget sm3GenTranslatorModel).totalNonThetaParams = 18 ∧
      (∀ {μSq a b : ℝ}, 0 < μSq → 0 < 15 * a + 7 * b → 0 < 10 * a + 13 * b →
        (su5MinEnergy321 μSq a b < su5MinEnergy41 μSq a b ↔ 0 < b))) ∧
    (pdg2024ObliqueST.covReal.PosDef ∧ pdg2024ObliqueSTU.covReal.PosDef ∧
      atlasRun2HiggsKappaVF.covReal.PosDef ∧
      CoupledSMState.maxAbsDiff (fromLoopState (smRunLoop 35 1)) (fromLoopState (smRunLoop 70 (1 / 2))) < 1 / 100000 ∧
      0 < (fromLoopState (smRunLoop 16 1)).lam ∧ (fromLoopState (smRunLoop 20 1)).lam < 0 ∧
      correlatedNumericalSuite.length = 8 ∧
      occamSelect (correlatedNumericalSuite.map scoreCorrelatedNumerical) =
        some (scoreCorrelatedNumerical sm3Entry) ∧
      (∀ (e : CorrelatedNumericalEntry),
        let covThST : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => (e.stSigmaTh i : ℝ) ^ 2
        let covThH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => (e.higgsSigmaTh i : ℝ) ^ 2
        let dST : Obs 2 := (fun i => (e.stPred i : ℝ)) - pdg2024ObliqueST.toCovMeasurement.mean
        let dH : Obs 2 := (fun i => (e.higgsKappaPred i : ℝ)) - atlasRun2HiggsKappaVF.toCovMeasurement.mean
        dST ⬝ᵥ ((pdg2024ObliqueST.covReal + covThST)⁻¹ *ᵥ dST) +
          dH ⬝ᵥ ((atlasRun2HiggsKappaVF.covReal + covThH)⁻¹ *ᵥ dH) ≤ (jointCorrelatedChi2 e : ℝ))) ∧
    ((∑ i, dayaBayHallCounts2023.observed i = 5546118) ∧
      (∑ i, dayaBay6ADCounts2012.observed i = 90792) ∧
      34 < poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR 0) ∧
      poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR (851 / 10000)) < 5 ∧
      (volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi ∩
          {n : Obs 6 | binnedPearsonChi2 n (dayaBay6ADExpectedR (851 / 10000)) ≤ (3 : ℝ) ^ 2}) /
          volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi) ≤
          ENNReal.ofReal (1 / 1000000000)) ∧
      (∀ (bkgDB : Fin 6 → ℚ) (bkgATLAS : Fin 5 → ℚ)
          (hbkgDB : ∀ i, 0 ≤ bkgDB i) (hbkgATLAS : ∀ i, 0 ≤ bkgATLAS i),
        (illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).response.det ≠ 0 ∧
        (illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).response.det ≠ 0) ∧
      (∀ s ∈ detectorBenchmarkPool,
        s.directViewIsRawDirect = true ∧ s.lhcTaggedModelInferred = true) ∧
      occamSelect (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
        some scoreSM3.toDirectOccamSummary ∧
      occamSelect (detectorBenchmarkPool.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary) ∧
    ((evaluateAutomatedModel sm3Gen3NuRModel).cleanPhenoSurvivor = true ∧
      passesCorrelatedNumerical sm3Entry = true ∧ scoreSM3.passesFullJoint = true ∧
      passesCorrelatedNumerical minimalSU5Entry = false ∧
      passesCorrelatedNumerical chiral4GenEntry = false ∧ scoreSM4Gen.passesDirectJoint = false ∧
      katrin2025Limit.provenance.isDirectReading = true ∧
      desiDR2NuSumLimit.provenance.isModelInferred = true ∧
      lcdmFewestDialSurvivors = ["SM_3 + 2 nu_R + H"]) := by
  have h1g := step4_structural_box_sm_run_certified
  have h360 := automated_multi_group_360_certified
  have ham := automated_multi_group_occam_run_master
  have hsm := sm3_consistent_across_all_compiler_layers
  have hex := minimal_su5_and_chiral4gen_multi_layer_exclusions
  have hcos := cosmology_occam_run_certified
  refine ⟨⟨h1g.1.2.2.2.2.2.2.1, multiGroupStructuralMenu_family_counts.2.2.2.2.2,
      by rw [h360.1], smStructuralBoxMenu_kraftSum_lt_one,
      multiGroupStructuralMenu_kraft_and_remainingAlpha.1, ham.2.2.1.1⟩,
    ⟨fun m => (ham.1 m).2, h360.1, h360.2.2.2.2.2.2.2.2.1, h360.2.2.2.2.2.2.2.2.2.1,
      generalModelTranslator_benchmark_suite.1.2.2.2.2.2.2.2.2.2.2.1,
      fun hμ h1 h2 => (su5_adjoint_minimization_li1974 hμ h1 h2).2.2.2.2.2.2⟩,
    ⟨pdg2024ObliqueST.covReal_posDef, pdg2024ObliqueSTU.covReal_posDef,
      atlasRun2HiggsKappaVF.covReal_posDef, rk4_step_doubling_convergence,
      sm_higgs_instability_certificate.2.1, sm_higgs_instability_certificate.2.2.1, rfl,
      correlated_suite_occam_ranking.2.1,
      fun e => (jointCorrelatedChi2_add_entry_tol_le e).2.2⟩,
    ⟨dayaBay_total_candidates_2023, dayaBay_total_candidates_2012,
      dayaBay6AD_poissonDeviance_noOsc_gt_34, dayaBay6AD_poissonDeviance_osc_lt_5,
      dayaBay6AD_binned_chance_fit_fraction_le,
      fun bkgDB bkgATLAS hbkgDB hbkgATLAS =>
        ⟨illustrativeDayaBayResponseMatrix_det_ne_zero bkgDB hbkgDB,
         illustrativeAtlas5BinResponseMatrix_det_ne_zero bkgATLAS hbkgATLAS⟩,
      detectorBenchmarkPool_provenance_clean,
      detectorBenchmark_directView_occam_select.2,
      detectorBenchmark_occam_rank_and_select.2.2.2⟩,
    ⟨hsm.1.2.2.2.2.2.2.2.1, hsm.2.1.2.2.2.2.1, hsm.2.2.2.2.2.2.2.2.2.1,
      hex.1.2.2.2.2.2.2.2.2.2.2, hex.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.1,
      hcos.1.1, hcos.2.2.1.1, hcos.2.2.1.2.2.2.2.2.2.2.1⟩⟩

/-- **Cross-Layer Non-Vacuity Sanity Checks:** anomalous decoys excluded from the multi-group
menu; off-diagonal `(S, T)` diagonal-passer excluded by correlated covariance; zero-Yukawa
counterfactual keeps `λ(t) > 0.12`; `v_T = 0.5 GeV` vs. `8 GeV` triplet contrast; single-`ν_R`
rank-1 seesaw no-go; and `TBM_A4` parsimony / pool-order invariance on detector scoring. -/
theorem full_occam_compiler_sanity_checks :
    (anomalousSU5FiveBarDecoy ∉ multiGroupStructuralMenu.models ∧
      anomalousSU2WittenDecoy ∉ multiGroupStructuralMenu.models ∧
      anomalousSp4WittenDecoy ∉ multiGroupStructuralMenu.models ∧
      anomalousSMNoLeptonDecoy ∉ multiGroupStructuralMenu.models) ∧
    (jointDiagChi2 offDiagSTProbeEntry < 8 ∧ 65 < jointCorrelatedChi2 offDiagSTProbeEntry ∧
      passesCorrelatedNumerical offDiagSTProbeEntry = false) ∧
    (12 / 100 < (fromLoopState (smZeroYRunLoop 35 1)).lam ∧
      12 / 100 < (fromLoopState (smZeroYRunLoop 39 1)).lam) ∧
    (passesCorrelatedNumerical complexTripletHalfGeVEntry = true ∧
      passesCorrelatedNumerical complexTriplet8GeVEntry = false) ∧
    (∀ (y : Fin 3 → ℝ) (invM : ℝ) (v : Fin 3 → (Fin 3 → ℝ)) (m : Fin 3 → ℝ),
      LinearIndependent ℝ v →
      (∀ k : Fin 3, (seesawRank1Matrix y invM).mulVec (v k) = m k • v k) →
      ¬ (m 0 ^ 2 ≠ m 1 ^ 2 ∧ m 1 ^ 2 ≠ m 2 ^ 2 ∧ m 0 ^ 2 ≠ m 2 ^ 2)) ∧
    (occamBetter scoreTBMA4.toOccamSummary scoreSM3.toOccamSummary = true ∧
      occamSelect (detectorBenchmarkPool.reverse.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary) :=
  ⟨⟨multiGroupMenu_benchmarks_and_decoys_verified.2.1.1,
    multiGroupMenu_benchmarks_and_decoys_verified.2.1.2.1,
    multiGroupMenu_benchmarks_and_decoys_verified.2.1.2.2.1,
    multiGroupMenu_benchmarks_and_decoys_verified.2.1.2.2.2.1⟩,
   ⟨off_diagonal_st_changes_model_verdict.1, off_diagonal_st_changes_model_verdict.2.2.1,
    off_diagonal_st_changes_model_verdict.2.2.2.1⟩,
   ⟨zero_yukawa_higgs_stays_positive.2.2.2.2.2.1, zero_yukawa_higgs_stays_positive.2.2.2.2.2.2⟩,
   ⟨complexTriplet_benchmarks_verified.2.2.2.2.2, complexTriplet_benchmarks_verified.2.2.1⟩,
   fun y invM v m hli heig => (seesaw_one_nuR_cannot_give_two_splittings y invM v m hli heig).2,
   sanity_detector_occam_nonvacuity⟩

end EverythingIsALie.Foundations.Occam