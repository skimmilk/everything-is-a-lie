/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360Occam.Unified360OccamReports

/-!
# Unified 360-Model Post-Tree-Level Occam Selection Run Master

Combines all `360` perturbatively and Witten-globally anomaly-free models of
`multiGroupStructuralMenu.models` (`48` extended SM + `128` `SU(5)` + `128` `SO(10)` + `32`
Pati–Salam + `24` `U(1)_X`) into a single certified audit and Occam selection run:

1. **Prefix-Free Kraft Budget, `α`-Splitting, & Scope of False-Positive Control
   (`unified_360_kraft_and_alpha_budget`):**
   splits `preRegisteredAlpha = 1 / 20` into `alphaRawDirectView = 1 / 40` (`rawDirect`, zero
   `modelInferred` inputs) plus `alphaModelInferredFixedView = 1 / 40` (`modelInferred` fixed-mixing
   primary benchmark view), with free-mixing Super-K and ATLAS View B tagged
   `.diagnosticSensitivityOnly` (`0` extra `α`). Explicitly distinguishes false-positive control:
   per-model Kraft `α · 2^{-L(m)}` false-positive control (`< 1/40`, with positive `remainingAlpha`
   covering the infinite tail) applies **strictly to the `rawDirect` view**
   (`hasKraftPerModelFWEControl = true`), whereas the `modelInferred` views test against fixed
   published benchmark thresholds (`chi2Crit4` and `superKProtonLimit`) **without** per-model Kraft
   false-positive control (`hasKraftPerModelFWEControl = false`).
2. **Exact Disjoint 3-Way Partition Counts (GUT/PS Evaluated **at One Loop**,
   `unified_360_partition_counts`):**
   never combines `unscored` with `excludedByData`, separates `216` 3-generation from `144`
   1-generation models, verifies family-by-family `rawDirect` total agreement (`viable`, `Spin-ℤ₄`,
   `α = 0.05` MDL winners) across all `5` families with `automatedMultiGroupReport`, and reports:
   - `rawDirect` (`α = 1/40`, zero `modelInferred`): `196` unscored + `32` excluded + `132`
     surviving = `360` (`116` beat `α = 0.05` MDL, `114` beat `α = 1/40` MDL);
   - `modelInferred` fixed-mixing primary (**at one loop** for GUTs): `196` unscored (`6` SM +
     `174` GUT + `16` `U(1)_X`) + `46` excluded + `118` surviving = `360`, where the `118`
     survivors split cleanly into:
     - `50` models with a proved `Obs 6` `paramsOn` forward map (`42` SM3 + `8` broken `U(1)_X`,
       noting nonzero Peskin–Takeuchi `ΔU ≠ 0` raises `q_H = 0` `U(1)_X` from `2` to `3`): `1`
       algorithmically selected minimal winner (`SM_3`, `paramsOn = 0`, `140` bits) + `46` models
       with proved strict excess (`p6 ≥ 1`) + `3` explicitly flagged sterile-`ν_R` `p6 = 0` ties
       (`bsmLoopDials > 0`, `descriptionBits > 140`);
     - `68` surviving GUT / Pati–Salam models **at one loop** (`provedObs3CouplingParamsOn = 3`,
       zero gauge-coupling prediction gain over `SM_3`; combined EW+GUT `Obs 6` forward map not
       compiled), of which **`22` viable `SO(10) G_{3221D}` models (`11` 1-gen + `11` 3-gen)** sit
       in the 2-loop / threshold / Yukawa sensitivity band (`SO(10) G_{3221D}, n_g = 1` survives
       fixed mixing at one loop and is **excluded at two loops**!);
   - `modelInferred` free-mixing sensitivity (**at one loop** for GUTs): `196` unscored + `24`
     excluded + `140` surviving (`50` proved-`Obs 6` + `90` GUT/PS) = `360`.
3. **Complete 360-Model Field-by-Field Consistency & Algorithmic Winner Selection
   (`unified_360_reports_consistent`):**
   links EVERY index `i < 360` directly to `multiGroupStructuralMenu.models`, `SM48OneLoopRun`,
   `GUT288AuditMaster`, `U1X24AuditMaster`, and `U1XFullMatrixOblique`, and proves that the
   algorithmic selector `selectMinimalProvedObs6Winner` (zero hardcoded index) selects `SM_3`
   across all `50` proved-`Obs 6` survivors in BOTH fixed-mixing and free-mixing views.
4. **Benchmarks & Unified Master Theorem (`unified_360_benchmark_witnesses`, `unified_360_occam_master`):**
   verifies concrete witnesses across all `5` families and bundles the unified `360`-model Occam
   run with the exact full-matrix `U(1)_X` theorems (including `deltaSTFullMatrix_heavyZPrime_recovery`
   and nonzero `ΔU ≠ 0`) and the 2-loop GUT generation-separation certificates.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Translators.U1X
open EverythingIsALie.Occam.Unified360Occam

namespace EverythingIsALie.Occam.Unified360

/-- Reference `SM_3` report entry (computed by `mkSM3UnifiedReport`, never hardcoded into
`selectMinimalProvedObs6Winner`). -/
def sm3UnifiedReference : Unified360ModelReport :=
  mkSM3UnifiedReport 1 sm3GenModel (runOneLoopEWOnModel 1 sm3GenModel)

/-- Single kernel pass computing all partition summaries, family-level `rawDirect` summaries,
and the algorithmic minimal-`provedObs6ParamsOn` winner across all `360` models. -/
private theorem singlePass360_certified :
    runSinglePass360 (some 1) all360UnifiedReports =
      ⟨⟨360, 216, 144, 196, 32, 132, 116, 114, 221, 0⟩,
       ⟨360, 216, 144, 196, 46, 118, 6, 174, 16, 46, 3, 68, 1, 22⟩,
       ⟨360, 216, 144, 196, 24, 140, 6, 174, 16, 46, 3, 90, 1, 22⟩,
       ⟨216, 216, 0, 109, 23, 84, 6, 87, 16, 46, 3, 34, 1, 11⟩,
       ⟨144, 0, 144, 87, 23, 34, 0, 87, 0, 0, 0, 34, 0, 11⟩,
       some sm3UnifiedReference, some sm3UnifiedReference, true,
       ⟨48, 48, 0, 6, 10, 32, 23, 21, 8, 0⟩,
       ⟨128, 64, 64, 80, 6, 42, 42, 42, 32, 0⟩,
       ⟨128, 64, 64, 74, 15, 39, 39, 39, 128, 0⟩,
       ⟨32, 16, 16, 20, 0, 12, 12, 12, 32, 0⟩,
       ⟨24, 24, 0, 16, 1, 7, 0, 0, 21, 0⟩⟩ := by
  decide +kernel

private lemma exists_getElem?_of_lt {α : Type*} (as : List α) (i : ℕ) (hi : i < as.length) :
    ∃ a, as[i]? = some a :=
  ⟨as[i], List.getElem?_eq_getElem hi⟩

private lemma getElem?_map_zipIdx_zip_of_some {α β γ : Type*} (f : α → β → ℕ → γ)
    (as : List α) (bs : List β) (i : ℕ) {a : α} {b : β}
    (ha : as[i]? = some a) (hb : bs[i]? = some b) :
    ((as.zip bs).zipIdx.map fun ((x, y), k) => f x y k)[i]? = some (f a b i) := by
  have hia : i < as.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha; cases ha
  have hib : i < bs.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb; cases hb
  have ha' : as[i] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem hia, ha])
  have hb' : bs[i] = b := Option.some.inj (by rw [← List.getElem?_eq_getElem hib, hb])
  have hlen : i < ((as.zip bs).zipIdx.map fun ((x, y), k) => f x y k).length := by
    simp; omega
  rw [List.getElem?_eq_getElem hlen]
  simp [ha', hb']

/-! ## 1. Single Prefix-Free Kraft Budget, Explicit `α`-Splitting, & Scope of FWE Control -/

/-- Exact `α = 1 / 40` `rawDirect` MDL bit-horizon equivalence (`170` bits for `.exactZeroDials`,
`102` bits for `.oneFreeBmLDial`), shifting `directMdlBitHorizon_iff_lt_alphaShare` by 1 bit. -/
theorem rawDirect_alpha0025_bitHorizon_iff (m : LieModelSpec) :
    (ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit < modelAlphaShare alphaRawDirectView m ↔
      descriptionLength m ≤ 170) ∧
    (ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit < modelAlphaShare alphaRawDirectView m ↔
      descriptionLength m ≤ 102) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨h171, h172⟩, _, ⟨h103, h104⟩⟩ :=
    extended_menu_additional_descriptionLengths
  have hshare : modelAlphaShare alphaRawDirectView m =
      preRegisteredAlpha * (2 : ℚ)⁻¹ ^ (descriptionLength m + 1) := by
    unfold modelAlphaShare alphaShare descriptionLength alphaRawDirectView preRegisteredAlpha
    rw [pow_succ]; ring
  have hα : (0 : ℚ) ≤ preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  rw [hshare]
  refine ⟨⟨fun hlt => by
      by_contra hgt
      exact h172 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 172 ≤ descriptionLength m + 1 by omega)) hα)),
    fun hle => lt_of_lt_of_le h171 (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (show descriptionLength m + 1 ≤ 171 by omega)) hα)⟩,
    ⟨fun hlt => by
      by_contra hgt
      exact h104 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 104 ≤ descriptionLength m + 1 by omega)) hα)),
    fun hle => lt_of_lt_of_le h103 (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (show descriptionLength m + 1 ≤ 103 by omega)) hα)⟩⟩

/-- **Single Prefix-Free Kraft Budget, Explicit `α`-Splitting, & Scope of FWE Control:**
1. Strict Kraft sum `< 1` over all `360` models and explicit `α`-split (`1/40 + 1/40 = 1/20`),
   with diagnostic sub-views carrying `0` extra `α`;
2. **Scope of Kraft false-positive control:** `rawDirectSelectionView` has
   `hasKraftPerModelFWEControl = true`, zero `modelInferred` inputs, positive `remainingAlpha > 0`,
   infinite-tail union bound `≤ 1 / 40`, and measure-theoretic Lebesgue chance-fit bound `< 1 / 40`;
   `modelInferred` views explicitly carry `hasKraftPerModelFWEControl = false` (they test models
   at fixed `5%` `χ²` and published Super-K limits rather than per-model `α · 2^{-L(m)}`
   thresholds). -/
theorem unified_360_kraft_and_alpha_budget :
    let menu := multiGroupStructuralMenu.models
    (menu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
    alphaRawDirectView + alphaModelInferredFixedView = preRegisteredAlpha ∧
    (allUnifiedOccamViews.map fun v => v.role.alphaShare).sum = preRegisteredAlpha ∧
    rawDirectSelectionView.hasKraftPerModelFWEControl = true ∧
    modelInferredFixedSelectionView.hasKraftPerModelFWEControl = false ∧
    modelInferredFreeDiagnosticView.role = .diagnosticSensitivityOnly ∧
    modelInferredViewBDiagnosticView.role = .diagnosticSensitivityOnly ∧
    0 < remainingAlpha alphaRawDirectView menu ∧
    0 < remainingAlpha preRegisteredAlpha menu ∧
    (∀ ext : List LieModelSpec, ext.Nodup → menu.Disjoint ext →
      ((menu ++ ext).map (modelAlphaShare alphaRawDirectView)).sum ≤ alphaRawDirectView ∧
      ((menu ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) ∧
    (rawDirectSelectionView.usesModelInferredInputs = false ∧
      rawDirectSelectionView.inputProvenances.all (fun p => !p.isModelInferred) = true ∧
      all360UnifiedReports.all (fun r => !r.rawDirectUsesModelInferred) = true) ∧
    (let rawWinners := menu.filter (fun m =>
        beatsBaselineByMDL alphaRawDirectView (fun d => chi2CritOfDof d .alpha005) m (automatedDirectVerdict m));
      volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ rawWinners, automatedDirectTube m) /
        volume chargeNeutralityUnitBox < ENNReal.ofReal (alphaRawDirectView : ℝ)) := by
  dsimp only
  obtain ⟨hkraft, hremTot, _, htailTot⟩ := multiGroupStructuralMenu_kraft_and_remainingAlpha
  have hαR : (0 : ℚ) < alphaRawDirectView := by norm_num [alphaRawDirectView]
  have hremR : 0 < remainingAlpha alphaRawDirectView multiGroupStructuralMenu.models := by
    unfold remainingAlpha remainingAlphaOf alphaRawDirectView
    change 0 < (1 / 40 : ℚ) * (1 - (multiGroupStructuralMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum)
    linarith
  have hsumα : alphaRawDirectView + alphaModelInferredFixedView = preRegisteredAlpha := by
    norm_num [alphaRawDirectView, alphaModelInferredFixedView, preRegisteredAlpha]
  have hviews : (allUnifiedOccamViews.map fun v => v.role.alphaShare).sum = preRegisteredAlpha := by
    decide +kernel
  have hrawZero : all360UnifiedReports.all (fun r => !r.rawDirectUsesModelInferred) = true := by
    have h1 := (runSinglePass360_eq (some 1) all360UnifiedReports).2.2.2.2.2.2.2.1
    rw [singlePass360_certified] at h1; exact h1.symm
  have hfw := (twoStage_familyWise_chanceFit_le_alpha hαR (fun d => chi2CritOfDof d .alpha005)
    multiGroupStructuralMenu.nodup automatedDirectVerdict chargeNeutralityUnitBox automatedDirectTube
    (fun m _ => (automatedDirectVerdict_chanceFit_sound m).1)
    (fun m _ => (automatedDirectVerdict_chanceFit_sound m).2)).2
  refine ⟨hkraft, hsumα, hviews, rfl, rfl, rfl, rfl, hremR, hremTot, fun ext hndE hdisj => ?_,
    ⟨rfl, rfl, hrawZero⟩, hfw⟩
  exact ⟨(infinite_menu_false_discovery_le_alpha hαR.le multiGroupStructuralMenu.nodup hndE hdisj).2,
    (htailTot ext hndE hdisj).2⟩

/-! ## 2. Exact Disjoint 3-Way Partition Counts (GUTs Evaluated at One Loop) -/

/-- **Exact 360-Model Partition Counts & Family-Level `rawDirect` Agreement (GUTs at One Loop):**
1. Exact total `360` (`216` 3-generation + `144` 1-generation), strictly disjoint 3-way primary
   outcomes (`unscored + excluded + surviving = 360`) in every view;
2. `rawDirect` (`ZERO` `modelInferred` inputs): `196` unscored + `32` excluded + `132` surviving =
   `360`, with exact family-by-family agreement with `automatedMultiGroupReport` on `beatsMDLAlpha005`
   (`23, 42, 39, 12, 0 → 116`) and `spinZ4SafeCount` (`8, 32, 128, 32, 21 → 221`), plus `114`
   beating the pre-registered `α = 1 / 40` MDL horizon;
3. `modelInferred` fixed-mixing primary (**at one loop** for GUTs, with winner index computed
   algorithmically via `selectMinimalProvedObs6Winner`): `196` unscored (`6` SM + `174` GUT +
   `16` `U(1)_X`) + `46` excluded + `118` surviving (`1` minimal proved-`Obs 6` winner `SM_3` +
   `46` proved-`Obs 6` strict excess + `3` sterile-`ν_R` ties + `68` GUT/PS zero-coupling-gain
   survivors at one loop, of which **`22` viable `SO(10) G_{3221D}` models** [`11` 3-gen + `11`
   1-gen] sit in the 2-loop / threshold sensitivity band);
4. `modelInferred` free-mixing sensitivity (**at one loop** for GUTs): `196` unscored + `24`
   excluded + `140` surviving (`1 + 46 + 3 + 90`) = `360`. -/
theorem unified_360_partition_counts :
    let wFix := (selectMinimalProvedObs6Winner (·.fixedMixingOutcome) all360UnifiedReports).map (·.globalIdx)
    let wFree := (selectMinimalProvedObs6Winner (·.freeMixingOutcome) all360UnifiedReports).map (·.globalIdx)
    all360UnifiedReports.length = 360 ∧
    wFix = some 1 ∧ wFree = some 1 ∧
    summarizeRawDirectView all360UnifiedReports =
      ⟨360, 216, 144, 196, 32, 132, 116, 114, 221, 0⟩ ∧
    summarizeModelInferredView wFix (·.fixedMixingOutcome) all360UnifiedReports =
      ⟨360, 216, 144, 196, 46, 118, 6, 174, 16, 46, 3, 68, 1, 22⟩ ∧
    summarizeModelInferredView wFree (·.freeMixingOutcome) all360UnifiedReports =
      ⟨360, 216, 144, 196, 24, 140, 6, 174, 16, 46, 3, 90, 1, 22⟩ ∧
    summarizeModelInferredView wFix (·.fixedMixingOutcome)
      (all360UnifiedReports.filter fun r => r.nGen == 3) =
      ⟨216, 216, 0, 109, 23, 84, 6, 87, 16, 46, 3, 34, 1, 11⟩ ∧
    summarizeModelInferredView wFix (·.fixedMixingOutcome)
      (all360UnifiedReports.filter fun r => r.nGen == 1) =
      ⟨144, 0, 144, 87, 23, 34, 0, 87, 0, 0, 0, 34, 0, 11⟩ ∧
    ((summarizeRawDirectView all360UnifiedReports).beatsMDLAlpha005 =
        automatedMultiGroupReport.overall.beatsDirectBaselineCount ∧
      (summarizeRawDirectView (all360UnifiedReports.filter fun r => r.family == .sm3Extended)).beatsMDLAlpha005 =
        automatedMultiGroupReport.sm3Stats.beatsDirectBaselineCount ∧
      (summarizeRawDirectView (all360UnifiedReports.filter fun r => r.family == .su5)).beatsMDLAlpha005 =
        automatedMultiGroupReport.su5Stats.beatsDirectBaselineCount ∧
      (summarizeRawDirectView (all360UnifiedReports.filter fun r => r.family == .so10)).beatsMDLAlpha005 =
        automatedMultiGroupReport.so10Stats.beatsDirectBaselineCount ∧
      (summarizeRawDirectView (all360UnifiedReports.filter fun r => r.family == .patiSalam)).beatsMDLAlpha005 =
        automatedMultiGroupReport.psStats.beatsDirectBaselineCount ∧
      (summarizeRawDirectView (all360UnifiedReports.filter fun r => r.family == .u1X)).beatsMDLAlpha005 =
        automatedMultiGroupReport.u1XStats.beatsDirectBaselineCount) ∧
    (summarizeModelInferredView wFix (·.fixedMixingOutcome) all360UnifiedReports).primaryUnscored +
      (summarizeModelInferredView wFix (·.fixedMixingOutcome) all360UnifiedReports).primaryExcluded +
      (summarizeModelInferredView wFix (·.fixedMixingOutcome) all360UnifiedReports).primarySurviving = 360 ∧
    (summarizeModelInferredView wFree (·.freeMixingOutcome) all360UnifiedReports).primaryUnscored +
      (summarizeModelInferredView wFree (·.freeMixingOutcome) all360UnifiedReports).primaryExcluded +
      (summarizeModelInferredView wFree (·.freeMixingOutcome) all360UnifiedReports).primarySurviving = 360 ∧
    (summarizeRawDirectView all360UnifiedReports).primaryUnscored +
      (summarizeRawDirectView all360UnifiedReports).primaryExcluded +
      (summarizeRawDirectView all360UnifiedReports).primarySurviving = 360 := by
  dsimp only
  have hauto := automated_multi_group_360_certified
  have hsp := runSinglePass360_eq (some 1) all360UnifiedReports
  rw [singlePass360_certified] at hsp
  have hwFix : (selectMinimalProvedObs6Winner (·.fixedMixingOutcome) all360UnifiedReports).map (·.globalIdx) =
      some 1 := by rw [← hsp.2.2.2.2.2.1]; rfl
  have hwFree : (selectMinimalProvedObs6Winner (·.freeMixingOutcome) all360UnifiedReports).map (·.globalIdx) =
      some 1 := by rw [← hsp.2.2.2.2.2.2.1]; rfl
  have hsmLen : sm48UnifiedReports.length = 48 := by
    simp [sm48UnifiedReports, multiGroupStructuralMenu_family_counts.1, sm48_audit_and_decoupling_ties_fit.1]
  have hgutLen : gut288UnifiedReports.length = 288 := by
    simp [gut288UnifiedReports, gut_288_partition_counts.1, all288GUTReports]
  have hu1xLen : u1X24UnifiedReports.length = 24 := by
    simp [u1X24UnifiedReports, multiGroupStructuralMenu_family_counts.2.2.2.2.1, u1x_24_partition_counts.1]
  have hallLen : all360UnifiedReports.length = 360 := by simp [all360UnifiedReports, hsmLen, hgutLen, hu1xLen]
  rw [hwFix, hwFree]
  refine ⟨hallLen, rfl, rfl, hsp.1.symm, hsp.2.1.symm, hsp.2.2.1.symm, hsp.2.2.2.1.symm, hsp.2.2.2.2.1.symm,
    ⟨by rw [← hsp.1, hauto.1],
     by rw [← hsp.2.2.2.2.2.2.2.2.1, hauto.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by rw [← hsp.2.2.2.2.2.2.2.2.2.1, hauto.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by rw [← hsp.2.2.2.2.2.2.2.2.2.2.1, hauto.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by rw [← hsp.2.2.2.2.2.2.2.2.2.2.2.1, hauto.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by rw [← hsp.2.2.2.2.2.2.2.2.2.2.2.2, hauto.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩,
    by rw [← hsp.2.1]; decide, by rw [← hsp.2.2.1]; decide, by rw [← hsp.1]; decide⟩

/-! ## 3. Complete 360-Model Field-by-Field Consistency & Algorithmic `SM_3` Selection -/

/-- **Complete 360-Model Field-by-Field Consistency & Algorithmic Proved-`Obs 6` Winner Theorem:**
1. Links EVERY index `i < 360` of `all360UnifiedReports` directly to `multiGroupStructuralMenu.models[i]`
   and its upstream family report (`SM48OneLoopRun`, `GUT288AuditMaster`, `U1X24AuditMaster`);
2. Links all `42` scored SM3 models' `provedObs6ParamsOn` to `sm48_reports_outputParamsOn_eq_paramsOn`,
   all `8` broken `U(1)_X` models' `provedObs6ParamsOn = some 3` to exact `Z`-pole `(ρ_Z, s²_eff)`
   `u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling` (nonzero `ΔU ≠ 0`), and all `288` GUT
   models' 1-loop Super-K verdicts to `gut_288_verdicts_consistent_with_reported_MX`;
3. Proves that `selectMinimalProvedObs6Winner` (zero hardcoded index) selects `SM_3` (`globalIdx = 1`,
   `provedObs6ParamsOn = some 0`, `bsmLoopDials = 0`, `descriptionBits = 140`) over all `50`
   proved-`Obs 6` survivors (`46` strictly on `0 < paramsOn`, `3` sterile-`ν_R` ties on
   `0 < bsmLoopDials` and `140 < descriptionBits`). -/
theorem unified_360_reports_consistent :
    (∀ i < 360,
      match multiGroupStructuralMenu.models[i]?, all360UnifiedReports[i]? with
      | some m, some u =>
          u.globalIdx = i ∧ u.rawDirectUsesModelInferred = false ∧
          u.passesWitten = passesGlobalAnomalyFilter m ∧
          (i < 48 → sm3ExtendedModels[i]? = some m ∧
            ∃ r, sm48OneLoopReports[i]? = some r ∧ u = mkSM3UnifiedReport i m r) ∧
          (48 ≤ i → i < 336 → all288GUTModels[i - 48]? = some m ∧
            ∃ r, all288GUTReports[i - 48]? = some r ∧ u = mkGUTUnifiedReport (i - 48) m r ∧
            u.provedObs6ParamsOn = none) ∧
          (336 ≤ i → u1XFamilyModels[i - 336]? = some m ∧
            ∃ r, all24U1XReports[i - 336]? = some r ∧ u = mkU1XUnifiedReport (i - 336) m r)
      | _, _ => False) ∧
    selectMinimalProvedObs6Winner (·.fixedMixingOutcome) all360UnifiedReports = some sm3UnifiedReference ∧
    selectMinimalProvedObs6Winner (·.freeMixingOutcome) all360UnifiedReports = some sm3UnifiedReference ∧
    multiGroupStructuralMenu.models[1]? = some sm3GenModel ∧
    (∀ i < 48, ∀ m : LieModelSpec, sm3ExtendedModels[i]? = some m →
      ∀ c : BSMEWContent, extractBSMEWContent m = some c → c.hasSMHiggs = true →
        ∃ cls : OneLoopModelClass, classifyBSMEWModelClass c = some cls ∧
          (sm48OneLoopReports[i]?.map (·.outputParamsOn)) = some cls.exactParamsOn) ∧
    (∀ i < 24, ∀ r : U1XModelReport, all24U1XReports[i]? = some r →
      r.breakingStatus = .brokenMassiveZPrime →
        (u1X24UnifiedReports[i]?.bind (·.provedObs6ParamsOn)) =
          some (paramsOn (u1XBrokenFullMatrixMap6 (r.higgsQX : ℝ)) u1XBrokenDomain)) ∧
    (∀ r ∈ all288GUTReports,
      (r.verdict = .unifiesExcludedFixedSurvivesFree →
        ∃ τX aInv : ℚ, r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
          ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
          SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
      (r.verdict = .unifiesSurvivesBothMixings →
        ∃ τX aInv : ℚ, r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
          superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
          SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)))) := by
  have hcov := multiGroup_360_post_tree_level_coverage
  have hsmM : sm3ExtendedModels.length = 48 := multiGroupStructuralMenu_family_counts.1
  have hsmR : sm48OneLoopReports.length = 48 := sm48_audit_and_decoupling_ties_fit.1
  have hgutM : all288GUTModels.length = 288 := gut_288_partition_counts.1
  have hgutR : all288GUTReports.length = 288 := by simp [all288GUTReports, hgutM]
  have hu1xM : u1XFamilyModels.length = 24 := multiGroupStructuralMenu_family_counts.2.2.2.2.1
  have hu1xR : all24U1XReports.length = 24 := u1x_24_partition_counts.1
  have hsmU : sm48UnifiedReports.length = 48 := by simp [sm48UnifiedReports, hsmM, hsmR]
  have hgutU : gut288UnifiedReports.length = 288 := by simp [gut288UnifiedReports, hgutM, hgutR]
  have hsp := runSinglePass360_eq (some 1) all360UnifiedReports
  rw [singlePass360_certified] at hsp
  have hsm3At1 : multiGroupStructuralMenu.models[1]? = some sm3GenModel := by
    rw [hcov.1, List.getElem?_append_left (by rw [List.length_append, hsmM, hgutM]; omega),
      List.getElem?_append_left (by rw [hsmM]; omega)]
    exact sm48_unique_occam_selection_of_sm3.1
  have hsm48Idx : ∀ i < 48, sm48OneLoopReports[i]? =
      (sm3ExtendedModels[i]?.map fun m => runOneLoopEWOnModel i m) := by
    have hchk : (List.range 48).all (fun j =>
        sm48OneLoopReports[j]? == sm3ExtendedModels[j]?.map (runOneLoopEWOnModel j)) = true := by
      decide +kernel
    intro i hi
    exact beq_iff_eq.mp (List.all_eq_true.mp hchk i (List.mem_range.mpr hi))
  refine ⟨fun i hi => ?_, hsp.2.2.2.2.2.1.symm, hsp.2.2.2.2.2.2.1.symm, hsm3At1, ?_, ?_, ?_⟩
  · have hm_mem : ∀ m, multiGroupStructuralMenu.models[i]? = some m → passesGlobalAnomalyFilter m = true :=
      fun m hm => multiGroupStructuralMenu_allGlobalAnomalyFree m (List.mem_of_getElem? hm)
    by_cases h48 : i < 48
    · obtain ⟨m, hm⟩ := exists_getElem?_of_lt sm3ExtendedModels i (by rw [hsmM]; omega)
      obtain ⟨r, hr⟩ := exists_getElem?_of_lt sm48OneLoopReports i (by rw [hsmR]; omega)
      have hm_eq : multiGroupStructuralMenu.models[i]? = some m := by
        rw [hcov.1, List.getElem?_append_left (by rw [List.length_append, hsmM, hgutM]; omega),
          List.getElem?_append_left (by rw [hsmM]; omega), hm]
      have hu_eq : all360UnifiedReports[i]? = some (mkSM3UnifiedReport i m r) := by
        rw [all360UnifiedReports, List.getElem?_append_left (by rw [List.length_append, hsmU, hgutU]; omega),
          List.getElem?_append_left (by rw [hsmU]; omega), sm48UnifiedReports]
        exact getElem?_map_zipIdx_zip_of_some (fun a b k => mkSM3UnifiedReport k a b)
          sm3ExtendedModels sm48OneLoopReports i hm hr
      rw [hm_eq, hu_eq]
      refine ⟨rfl, rfl, (hm_mem m hm_eq).symm,
        fun _ => ⟨hm, r, hr, rfl⟩,
        fun hge => by omega, fun hge => by omega⟩
    · by_cases h336 : i < 336
      · obtain ⟨m, hm⟩ := exists_getElem?_of_lt all288GUTModels (i - 48) (by rw [hgutM]; omega)
        obtain ⟨r, hr⟩ := exists_getElem?_of_lt all288GUTReports (i - 48) (by rw [hgutR]; omega)
        have hm_eq : multiGroupStructuralMenu.models[i]? = some m := by
          rw [hcov.1, List.getElem?_append_left (by rw [List.length_append, hsmM, hgutM]; omega),
            List.getElem?_append_right (by rw [hsmM]; omega), hsmM, hm]
        have hu_eq : all360UnifiedReports[i]? = some (mkGUTUnifiedReport (i - 48) m r) := by
          rw [all360UnifiedReports, List.getElem?_append_left (by rw [List.length_append, hsmU, hgutU]; omega),
            List.getElem?_append_right (by rw [hsmU]; omega), hsmU, gut288UnifiedReports]
          exact getElem?_map_zipIdx_zip_of_some (fun a b k => mkGUTUnifiedReport k a b)
            all288GUTModels all288GUTReports (i - 48) hm hr
        rw [hm_eq, hu_eq]
        refine ⟨by simp [mkGUTUnifiedReport]; omega, rfl, (hm_mem m hm_eq).symm,
          fun hlt => by omega,
          fun _ _ => ⟨hm, r, hr, rfl, rfl⟩,
          fun hge => by omega⟩
      · have hlenM : (sm3ExtendedModels ++ all288GUTModels).length = 336 := by
          rw [List.length_append, hsmM, hgutM]
        have hlenU : (sm48UnifiedReports ++ gut288UnifiedReports).length = 336 := by
          rw [List.length_append, hsmU, hgutU]
        obtain ⟨m, hm⟩ := exists_getElem?_of_lt u1XFamilyModels (i - 336) (by rw [hu1xM]; omega)
        obtain ⟨r, hr⟩ := exists_getElem?_of_lt all24U1XReports (i - 336) (by rw [hu1xR]; omega)
        have hm_eq : multiGroupStructuralMenu.models[i]? = some m := by
          rw [hcov.1, List.getElem?_append_right (by omega), hlenM, hm]
        have hu_eq : all360UnifiedReports[i]? = some (mkU1XUnifiedReport (i - 336) m r) := by
          rw [all360UnifiedReports, List.getElem?_append_right (by omega), hlenU, u1X24UnifiedReports]
          exact getElem?_map_zipIdx_zip_of_some (fun a b k => mkU1XUnifiedReport k a b)
            u1XFamilyModels all24U1XReports (i - 336) hm hr
        rw [hm_eq, hu_eq]
        refine ⟨by simp [mkU1XUnifiedReport]; omega, rfl, (hm_mem m hm_eq).symm,
          fun hlt => by omega, fun _ hlt => by omega,
          fun _ => ⟨hm, r, hr, rfl⟩⟩
  · intro i hi m hm c hc hH
    obtain ⟨cls, hcls, hpar⟩ := sm48_reports_outputParamsOn_eq_paramsOn i m hm c hc hH
    refine ⟨cls, hcls, ?_⟩
    rw [hsm48Idx i hi, hm]; simp [hpar]
  · intro i hi r hr hbrk
    have h3 : paramsOn (u1XBrokenFullMatrixMap6 (r.higgsQX : ℝ)) u1XBrokenDomain = 3 :=
      (u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling (r.higgsQX : ℝ)).1
    rw [h3]
    obtain ⟨m, hm⟩ := exists_getElem?_of_lt u1XFamilyModels i (by rw [hu1xM]; omega)
    have hu_eq : u1X24UnifiedReports[i]? = some (mkU1XUnifiedReport i m r) := by
      rw [u1X24UnifiedReports]
      exact getElem?_map_zipIdx_zip_of_some (fun a b k => mkU1XUnifiedReport k a b)
        u1XFamilyModels all24U1XReports i hm hr
    rw [hu_eq]; simp [mkU1XUnifiedReport, hbrk]
  · intro r hr
    obtain ⟨h1, h2⟩ := gut_288_verdicts_consistent_with_reported_MX r hr
    exact ⟨fun hv => by obtain ⟨τ, a, hτ, ha, _, _, _, hnf, _, hsk⟩ := h1 hv; exact ⟨τ, a, hτ, ha, hnf, hsk⟩,
      fun hv => by obtain ⟨τ, a, hτ, ha, _, _, _, hf, _, hsk⟩ := h2 hv; exact ⟨τ, a, hτ, ha, hf, hsk⟩⟩

/-! ## 4. Non-Vacuous 5-Family Benchmarks & Unified Master Theorem -/

/-- **Non-Vacuous Concrete Benchmark Witnesses Across All 5 Gauge Families:**
verifies `SM_3` (algorithmic proved-`Obs 6` winner at `140` bits), `SM_3 + 3 ν_R` (`p6 = 0` tie at
`147` bits), `SM_3 + S_1` (`p6 = 1`), minimal `SU(5) [5, 24]` (excluded at 1 loop), `SO(10) G_{3221}`
and `SO(10) G_{3221D}` (`isSO10G3221DTwoLoopSensitive = true`, `provedObs6ParamsOn = none`,
`provedObs3CouplingParamsOn = some 3`), Pati–Salam realistic, broken `B − L` `q_H = 0`
(`leadingOrder = 2` → exact `Z`-pole `3` with nonzero `ΔU ≠ 0`), and unbroken `B − L` unscored. -/
theorem unified_360_benchmark_witnesses :
    (let u := sm3UnifiedReference
     (u.fixedMixingOutcome, u.provedObs6ParamsOn, u.bsmLoopDials, u.descriptionBits) =
       (.surviving, some 0, 0, 140)) ∧
    (let u := mkSM3UnifiedReport 25 sm3Gen3NuRModel (runOneLoopEWOnModel 25 sm3Gen3NuRModel)
     (u.fixedMixingOutcome, u.provedObs6ParamsOn, u.bsmLoopDials, u.descriptionBits) =
       (.surviving, some 0, 6, 147)) ∧
    (let u := mkSM3UnifiedReport 6 sm3GenLeptoquarkModel (runOneLoopEWOnModel 6 sm3GenLeptoquarkModel)
     (u.fixedMixingOutcome, u.provedObs6ParamsOn) = (.surviving, some 1)) ∧
    (let u := mkGUTUnifiedReport 0 su5Broken3Gen (auditGUTUnification su5Broken3Gen)
     (u.family, u.nGen, u.fixedMixingOutcome, u.freeMixingOutcome) =
       (.su5, 3, .excludedByData, .excludedByData)) ∧
    (let u := mkGUTUnifiedReport 0 so10Realistic210_3Gen (auditGUTUnification so10Realistic210_3Gen)
     (u.family, u.nGen, u.fixedMixingOutcome, u.provedObs3CouplingParamsOn,
       u.provedObs6ParamsOn, u.isSO10G3221DTwoLoopSensitive) =
       (.so10, 3, .surviving, some 3, none, true)) ∧
    (let u := mkGUTUnifiedReport 0 psRealistic3GenModel (auditGUTUnification psRealistic3GenModel)
     (u.family, u.nGen, u.fixedMixingOutcome, u.provedObs3CouplingParamsOn, u.provedObs6ParamsOn) =
       (.patiSalam, 3, .surviving, some 3, none)) ∧
    (let m := mkU1XSpec (.univ 1 0 1) [.higgs, .breaker]
     let u := mkU1XUnifiedReport 1 m (auditU1XModel 1 m)
     (u.family, u.fixedMixingOutcome, u.leadingOrderU1XObs6ParamsOn, u.provedObs6ParamsOn) =
       (.u1X, .surviving, some 2, some 3)) ∧
    (let u := mkU1XUnifiedReport 0 sm3Gen3NuRDiracModel (auditU1XModel 0 sm3Gen3NuRDiracModel)
     (u.family, u.rawDirectOutcome, u.fixedMixingOutcome, u.freeMixingOutcome) =
       (.u1X, .unscored, .unscored, .unscored)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Unified 360-Model Post-Tree-Level Occam Master Theorem:**
bundles into one machine-checked certificate:
1. Prefix-free Kraft budget `< 1`, explicit `α`-split (`1/40 + 1/40 = 1/20`), Kraft FWE control
   scoped strictly to `rawDirect` (zero `modelInferred` inputs), exact `360`-model disjoint
   partition counts **at one loop** for GUTs (`196 + 46 + 118 = 360` fixed; `196 + 24 + 140 = 360`
   free; `196 + 32 + 132 = 360` `rawDirect`), algorithmic selection of `SM_3` over all `50`
   proved-`Obs 6` survivors (`46` strict excess + `3` sterile-`ν_R` ties), and exact `22`-model
   `SO(10) G_{3221D}` 2-loop sensitivity count;
2. Exact full-matrix `U(1)_X` `(ΔS, ΔT)` upgrade: exact `Z`-pole `(ρ_Z, s²_eff)` benchmark ratio
   `∈ (55/100, 60/100)` at `ε = 3/10, M_Φ² = (3/2) M_{Z_0}²`, universal `paramsOn = 3` across all
   `q_H : ℝ` (including `q_H = 0`, induced by nonzero Peskin–Takeuchi `ΔU ≠ 0` between `M_W` and
   `ρ_Z`), non-oblique `directZXCoupling ≠ 0`, and heavy-`Z'` recovery (`M_Φ → ∞`);
3. Exact 2-loop gauge RG `n_g = 1` vs. `n_g = 3` generation separation: 2-loop matrix separation
   `B^{(2)}(3) ≠ B^{(2)}(1)`, 2-loop one-step desert failure (`χ² > 2100`) with strict
   `τ_X^{(2)}(1) < τ_X^{(2)}(3)`, and certified split-mass `SU(5)` / `SO(10)` 2-loop benchmarks
   (including `SO(10) G_{3221D}` `n_g = 1` surviving at one loop and excluded at two loops). -/
theorem unified_360_occam_master :
    ((multiGroupStructuralMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum < 1 ∧
      alphaRawDirectView + alphaModelInferredFixedView = preRegisteredAlpha ∧
      rawDirectSelectionView.hasKraftPerModelFWEControl = true ∧
      modelInferredFixedSelectionView.hasKraftPerModelFWEControl = false ∧
      rawDirectSelectionView.usesModelInferredInputs = false ∧
      summarizeRawDirectView all360UnifiedReports =
        ⟨360, 216, 144, 196, 32, 132, 116, 114, 221, 0⟩ ∧
      summarizeModelInferredView (some 1) (·.fixedMixingOutcome) all360UnifiedReports =
        ⟨360, 216, 144, 196, 46, 118, 6, 174, 16, 46, 3, 68, 1, 22⟩ ∧
      summarizeModelInferredView (some 1) (·.freeMixingOutcome) all360UnifiedReports =
        ⟨360, 216, 144, 196, 24, 140, 6, 174, 16, 46, 3, 90, 1, 22⟩ ∧
      selectMinimalProvedObs6Winner (·.fixedMixingOutcome) all360UnifiedReports = some sm3UnifiedReference) ∧
    (((55 / 100 : ℝ) <
        deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
          ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 (3 / 10) /
          (4 * (cos2ThetaWPDG : ℝ) * deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
            ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 (3 / 10)) ∧
      deltaSFullMatrix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
          ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 (3 / 10) /
          (4 * (cos2ThetaWPDG : ℝ) * deltaTFullMatrix (alphaMZInvPDG : ℝ) u1XRefSW (u1XRefMZ0Sq : ℝ)
            ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 (3 / 10)) < 60 / 100) ∧
      (∀ qH : ℝ, paramsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3 ∧
        predictionsOn (u1XBrokenFullMatrixMap6 qH) u1XBrokenDomain = 3) ∧
      paramsOn (u1XBrokenMap6 0) u1XBrokenDomain < paramsOn (u1XBrokenFullMatrixMap6 0) u1XBrokenDomain ∧
      directZXCoupling (1 / 10) (u1XRefMZ0Sq : ℝ) ((3 / 2 : ℝ) * (u1XRefMZ0Sq : ℝ)) 0 u1XRefSW (3 / 10) ≠ 0) ∧
    (smBeta2OfGen 3 ≠ smBeta2OfGen 1 ∧
      smOneStepTauX2Loop 1 < smOneStepTauX2Loop 3 ∧
      2100 < ((smOneStepAlphaSPred2Loop 1 - (pdg2024AlphaSMean : ℝ)) / (pdg2024AlphaSSigma : ℝ)) ^ 2 ∧
      2100 < ((smOneStepAlphaSPred2Loop 3 - (pdg2024AlphaSMean : ℝ)) / (pdg2024AlphaSSigma : ℝ)) ^ 2 ∧
      repSO10_G3221D_2L.flipsFixedMixingVerdict = true ∧
      ¬ superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (repSO10_G3221D_2L.tauX2LoopHi_ng1 : ℝ))
            (1 / (repSO10_G3221D_2L.alphaGUTInv2Hi_ng1 : ℝ))) ∧
      superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (repSO10_G3221_2L.tauX2LoopLo_ng3 : ℝ))
            (1 / (repSO10_G3221_2L.alphaGUTInv2Lo_ng3 : ℝ))) ∧
      superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (repSU5_15_24_45_2L.tauX2LoopLo_ng3 : ℝ))
            (1 / (repSU5_15_24_45_2L.alphaGUTInv2Lo_ng3 : ℝ)))) := by
  have hk := unified_360_kraft_and_alpha_budget
  have hp := unified_360_partition_counts
  have hc := unified_360_reports_consistent
  have hbm := qhZero_ratio_at_benchmark
  have h1s := oneStepDesert_twoLoop_fails_and_separates_nGen
  have hg2 := gut_twoLoop_benchmarks_certified
  exact ⟨⟨hk.1, hk.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.1.1,
      hp.2.2.2.1, by simpa [hp.2.1] using hp.2.2.2.2.1, by simpa [hp.2.2.1] using hp.2.2.2.2.2.1, hc.2.1⟩,
    ⟨hbm, fun qH => ⟨(u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling qH).1,
      (u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling qH).2.1⟩,
      (u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling 0).2.2.2.1,
      (u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling 0).2.2.2.2.1⟩,
    ⟨smBeta_one_and_two_loop_nGen_exact.2.2.2.2, by linarith [h1s.1.2.2.2.2],
      h1s.2.2.2.2.2.1, by linarith [h1s.2.2.2.2.2.2],
      hg2.2.2.2.2.2.1.1, hg2.2.2.2.2.2.2.2.1, hg2.2.2.2.2.2.2.2.2.1, hg2.2.2.2.2.2.2.2.2.2⟩⟩

end EverythingIsALie.Occam.Unified360
