/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.DetectorBinnedLikelihood
import EverythingIsALie.Data.DetectorBinnedDatasets
import EverythingIsALie.Foundations.Occam.OccamTheorySelector

/-!
# End-to-End Binned Event-Count and Cross-Section Occam Scoring Run

Unites `DetectorBinnedLikelihood`, `DetectorBinnedDatasets`, and `OccamTheorySelector` with strict
separation between `rawDirect` binned counts/scan cross-sections and `modelInferred` unfolded
fiducial cross-sections:

1. **Illustrative Response-Matrix Bridge (`RatResponseMatrix.toDetectorResponseModel`):** lifts any
   `RatResponseMatrix nTrue nReco` with nonnegative background into `DetectorResponseModel`,
   proves exact folding agreement (`toDetectorResponseModel_foldCounts_eq`), proves strict diagonal
   dominance implies `det ≠ 0` (`det_ne_zero_of_strictlyDiagDominant`), and deduces nonzero
   determinant and exact `paramsOn`/`predictionsOn` invariance for the synthetic illustrative
   matrices `illustrativeDayaBayResponseMatrix` (`6 × 6`) and `illustrativeAtlas5BinResponseMatrix`
   (`5 × 5`, ATLAS-only).
2. **Independent Baker–Cousins Poisson Deviance on Daya Bay 6-AD Counts (`dayaBay6ADCounts2012`):**
   using the published Table II reactor-flux + detector-simulation no-oscillation expectations with
   profiled overall flux normalization (`5` relative-rate dof), certifies via `ratPoissonDev_sandwich`
   that no-oscillation (`θ₁₃ = 0`) has Baker–Cousins deviance `D ≈ 34.71 > 34` (`> χ²_crit(5, 0.05) =
   11.07`; `4.7σ` on `5` dof, `ΔD ≈ 30.0` / `5.5σ` vs. best fit) while 3-flavor oscillation
   (`sin² 2θ₁₃ = 0.0851`) has deviance `D ≈ 4.96 < 5`, plus an explicit binned MDL chance-fit upper
   bound (`≤ 10⁻⁹`) on a pre-registered 6-AD count box.
3. **Provenance-Separated Six-Model Binned Occam Benchmark (`DetectorModelScore`):** pure-data
   scoring structure (zero `Prop` fields) evaluating `SM_3`, `SM_2Gen`, `SM_4Gen`, `TBM_A4`,
   `SingletLargeMix`, and `SingletSmallMix` using `ratPearsonChi2` on Daya Bay 6-AD counts and
   `ratBinnedChi2` / `ratBinnedChi2WithTh` on LEP and LHC in two distinct views:
   - **`rawDirect`-only view (`13` bins):** Daya Bay 2012 6-AD raw IBD counts + OPAL/LEP 7-point
     `Z`-lineshape scan (`SM_2Gen`, `SM_4Gen` with a light fourth neutrino `m(ν_4) < M_Z / 2`, and
     `TBM_A4` all excluded on `rawDirect` data alone; `occamSelect = some SM_3`). Note that the
     standard heavy-`ν_4` chiral fourth generation (`m(ν_4) > M_Z / 2`) leaves the `Z`-lineshape
     unchanged and is unscored on `H → γγ`, so it is excluded only by the `κ_g = 3` gluon-fusion
     leg in `CorrelatedNumericalOccamLayer` rather than by binned data here.
   - **Full binned view (`19` bins where `H → γγ` is computed):** adds the `6` `modelInferred`
     particle-level unfolded LHC Run-2 `H → γγ` fiducial cross-sections (ATLAS 2022 Table 4 + CMS
     2023), leaving `SM_4Gen` unscored on `H → γγ` while excluding `SingletLargeMix` beyond `5σ`
     (`χ² > 37`), leaving only `SM_3` and `SingletSmallMix` with `occamSelect = some SM_3`.
4. **Master Theorem and Non-Vacuity Sanity Checks:** `detector_level_occam_run_master`, exact
   folded 1-parameter ATLAS 5-bin singlet scaling (`paramsOn = 1`, `predictionsOn = 4`), and
   pool-order / falsification non-vacuity checks.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Exact Bridge from `RatResponseMatrix` to `DetectorResponseModel` -/

/-- Lift a rational detector response matrix `RatResponseMatrix nTrue nReco` and nonnegative
background vector `bkg` into a real `DetectorResponseModel nTrue nReco`. -/
def _root_.EverythingIsALie.Data.RatResponseMatrix.toDetectorResponseModel {nTrue nReco : ℕ}
    (R : RatResponseMatrix nTrue nReco) (bkg : Fin nReco → ℚ) (hbkg : ∀ i, 0 ≤ bkg i) :
    DetectorResponseModel nTrue nReco where
  response := Matrix.of fun i j => (R.entry i j : ℝ)
  response_nonneg := fun i j => Rat.cast_nonneg.mpr (R.entry_nonneg i j)
  col_eff_le_one := fun j => by
    change ∑ i : Fin nReco, (R.entry i j : ℝ) ≤ 1
    have hsum : (∑ i : Fin nReco, (R.entry i j : ℝ)) = ((∑ i : Fin nReco, R.entry i j : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hsum]; exact_mod_cast R.colSum_le_one j
  lumi := (R.lumi : ℝ)
  lumi_pos := Rat.cast_pos.mpr R.lumi_pos
  bkg := fun i => (bkg i : ℝ)
  bkg_nonneg := fun i => Rat.cast_nonneg.mpr (hbkg i)

/-- Exact folding agreement between `DetectorResponseModel.foldCounts` and
`RatResponseMatrix.apply` plus background. -/
theorem toDetectorResponseModel_foldCounts_eq {nTrue nReco : ℕ}
    (R : RatResponseMatrix nTrue nReco) (bkg : Fin nReco → ℚ) (hbkg : ∀ i, 0 ≤ bkg i)
    (trueRate : Fin nTrue → ℚ) (i : Fin nReco) :
    (R.toDetectorResponseModel bkg hbkg).foldCounts (fun j => (trueRate j : ℝ)) i =
      ((R.apply trueRate i + bkg i : ℚ) : ℝ) := by
  simp [DetectorResponseModel.foldCounts, RatResponseMatrix.toDetectorResponseModel,
    RatResponseMatrix.apply]

/-- Levy–Desplanques theorem: any strictly row-diagonally-dominant real square matrix has
nonzero determinant. -/
theorem det_ne_zero_of_strictlyDiagDominant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne; funext i; exact False.elim (by simpa [hempty] using Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  have hv_pos : 0 < |v i₀| := by
    by_contra hle
    have hzero : |v i₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne; funext i
    exact abs_eq_zero.mp (le_antisymm (hzero ▸ hi₀_max i (Finset.mem_univ i)) (abs_nonneg _))
  have hrow : M i₀ i₀ * v i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using
      congrFun hMv i₀
  have heq : M i₀ i₀ * v i₀ = -(∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j) :=
    eq_neg_of_add_eq_zero_left hrow
  have hle_sum : |M i₀ i₀| * |v i₀| ≤ (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |v i₀| := by
    calc |M i₀ i₀| * |v i₀| = |M i₀ i₀ * v i₀| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j| := by rw [heq, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |v i₀| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |v i₀| := (Finset.sum_mul _ _ _).symm
  linarith [mul_lt_mul_of_pos_right (hdom i₀) hv_pos]

private lemma det_ne_zero_of_rat_strictlyDiagDominant {n : ℕ}
    (R : RatResponseMatrix n n) (bkg : Fin n → ℚ) (hbkg : ∀ i, 0 ≤ bkg i)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R.entry i j| < |R.entry i i|) :
    (R.toDetectorResponseModel bkg hbkg).response.det ≠ 0 :=
  det_ne_zero_of_strictlyDiagDominant _ fun i => by
    simpa [RatResponseMatrix.toDetectorResponseModel, Matrix.of_apply] using
      (Rat.cast_lt (K := ℝ)).mpr (hdom i)

/-- The illustrative 6×6 Daya Bay prompt-energy resolution matrix is strictly diagonally dominant
(`82/100 > 14/100`) and therefore invertible (`det ≠ 0`). -/
theorem illustrativeDayaBayResponseMatrix_det_ne_zero (bkg : Fin 6 → ℚ) (hbkg : ∀ i, 0 ≤ bkg i) :
    (illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkg hbkg).response.det ≠ 0 :=
  det_ne_zero_of_rat_strictlyDiagDominant illustrativeDayaBayResponseMatrix bkg hbkg fun i => by
    fin_cases i <;>
      simp [illustrativeDayaBayResponseMatrix, Finset.sum_erase_eq_sub, Fin.sum_univ_six] <;>
      norm_num

/-- The illustrative 5×5 ATLAS-only diphoton category-migration matrix is strictly diagonally
dominant (`74/100 > 6/100`) and therefore invertible (`det ≠ 0`). -/
theorem illustrativeAtlas5BinResponseMatrix_det_ne_zero (bkg : Fin 5 → ℚ) (hbkg : ∀ i, 0 ≤ bkg i) :
    (illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkg hbkg).response.det ≠ 0 :=
  det_ne_zero_of_rat_strictlyDiagDominant illustrativeAtlas5BinResponseMatrix bkg hbkg fun i => by
    fin_cases i <;>
      simp [illustrativeAtlas5BinResponseMatrix, Finset.sum_erase_eq_sub, Fin.sum_univ_five] <;>
      norm_num

/-- Folding through the illustrative 6×6 Daya Bay response matrix preserves `paramsOn` and
`predictionsOn`. -/
theorem illustrativeDayaBayResponseMatrix_paramsOn_predictionsOn_eq {α : Type*}
    (bkg : Fin 6 → ℚ) (hbkg : ∀ i, 0 ≤ bkg i) (σ : α → Obs 6) (S : Set α) :
    paramsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkg hbkg).foldCounts ∘ σ) S =
        paramsOn σ S ∧
      predictionsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkg hbkg).foldCounts ∘ σ) S =
        predictionsOn σ S :=
  ⟨(illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkg hbkg).paramsOn_foldCounts_eq
      (illustrativeDayaBayResponseMatrix_det_ne_zero bkg hbkg) σ S,
   (illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkg hbkg).predictionsOn_foldCounts_eq
      (illustrativeDayaBayResponseMatrix_det_ne_zero bkg hbkg) σ S⟩

/-- Folding through the illustrative 5×5 ATLAS-only `H → γγ` response matrix preserves `paramsOn`
and `predictionsOn`. -/
theorem illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq {α : Type*}
    (bkg : Fin 5 → ℚ) (hbkg : ∀ i, 0 ≤ bkg i) (σ : α → Obs 5) (S : Set α) :
    paramsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkg hbkg).foldCounts ∘ σ) S =
        paramsOn σ S ∧
      predictionsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkg hbkg).foldCounts ∘ σ) S =
        predictionsOn σ S :=
  ⟨(illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkg hbkg).paramsOn_foldCounts_eq
      (illustrativeAtlas5BinResponseMatrix_det_ne_zero bkg hbkg) σ S,
   (illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkg hbkg).predictionsOn_foldCounts_eq
      (illustrativeAtlas5BinResponseMatrix_det_ne_zero bkg hbkg) σ S⟩

/-! ## 2. Independent Baker–Cousins Poisson Deviance and Binned MDL on Daya Bay 6-AD Counts -/

/-- Real-valued observed and profiled-normalization expected 6-AD Daya Bay 2012 counts
(`AD1`–`AD6`, PRL 108, 171803 Table II). -/
def dayaBay6ADObsR : Fin 6 → ℝ := fun i => (dayaBay6ADCounts2012.observed i : ℝ)
def dayaBay6ADExpectedR (sin2TwoTheta13 : ℚ) : Fin 6 → ℝ :=
  fun i => (dayaBay6ADExpected sin2TwoTheta13 i : ℝ)

private lemma dayaBay6ADExpected_zero_pos (i : Fin 6) : 0 < dayaBay6ADExpected 0 i := by
  fin_cases i <;>
    (simp [dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
      dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num)

private lemma dayaBay6ADExpected_00851_pos (i : Fin 6) :
    0 < dayaBay6ADExpected (851 / 10000) i := by
  fin_cases i <;>
    (simp [dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
      dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num)

/-- Independent Baker–Cousins Poisson deviance exclusion of no-oscillation (`θ₁₃ = 0`) on the
published 55-day Daya Bay 6-AD raw IBD counts (`dayaBay6ADCounts2012`, PRL 108 Table II) with
profiled overall flux normalization (`D ≈ 34.71 > 34 > χ²_crit(5, 0.05) = 11.07`; `p ≈ 2.2 × 10⁻⁶`,
`4.7σ` on `5` dof, `ΔD ≈ 30.0` / `5.5σ` vs. best fit), certified via `ratPoissonDev_sandwich`. -/
theorem dayaBay6AD_poissonDeviance_noOsc_gt_34 :
    34 < poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR 0) := by
  have hs := ratPoissonDev_sandwich (n := dayaBay6ADCounts2012.observed)
    (ν := dayaBay6ADExpected 0) dayaBay6ADCounts2012.observed_nonneg dayaBay6ADExpected_zero_pos
  have hlo : (34 : ℚ) < ratPoissonDevLower dayaBay6ADCounts2012.observed (dayaBay6ADExpected 0) := by
    unfold ratPoissonDevLower ratPoissonTermLower dayaBay6ADExpected dayaBay6ADTotalObsSig
      dayaBay6ADCounts2012 dayaBay6ADNoOscSig2012 dayaBay6ADOscFactor
    simp [Fin.sum_univ_six]; norm_num
  exact lt_of_lt_of_le (by exact_mod_cast hlo) hs.1

/-- Independent Baker–Cousins Poisson deviance fit for 3-flavor oscillation (`sin² 2θ₁₃ = 0.0851`)
on the published 55-day Daya Bay 6-AD raw IBD counts with profiled overall flux normalization
(`D ≈ 4.96 < 5 < χ²_crit(5, 0.05) = 11.07`), certified via `ratPoissonDev_sandwich`. -/
theorem dayaBay6AD_poissonDeviance_osc_lt_5 :
    poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR (851 / 10000)) < 5 := by
  have hs := ratPoissonDev_sandwich (n := dayaBay6ADCounts2012.observed)
    (ν := dayaBay6ADExpected (851 / 10000)) dayaBay6ADCounts2012.observed_nonneg
    dayaBay6ADExpected_00851_pos
  have hhi : ratPoissonDevUpper dayaBay6ADCounts2012.observed
      (dayaBay6ADExpected (851 / 10000)) < 5 := by
    unfold ratPoissonDevUpper ratPoissonTermUpper dayaBay6ADExpected dayaBay6ADTotalObsSig
      dayaBay6ADCounts2012 dayaBay6ADNoOscSig2012 dayaBay6ADOscFactor
    simp [Fin.sum_univ_six]; norm_num
  exact lt_of_le_of_lt hs.2 (by exact_mod_cast hhi)

/-- Pre-registered 6-AD Daya Bay 2012 count box `[0, 60000]³ × [0, 10000]³`. -/
def dayaBay6ADCountBoxLo : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
def dayaBay6ADCountBoxHi : Fin 6 → ℝ := ![60000, 60000, 60000, 10000, 10000, 10000]

theorem dayaBay6AD_obs_mem_countBox :
    dayaBay6ADObsR ∈ countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi := by
  intro i _
  fin_cases i <;>
    simp [dayaBay6ADObsR, dayaBay6ADCounts2012, dayaBay6ADCountBoxLo, dayaBay6ADCountBoxHi] <;>
    norm_num

/-- **Binned MDL chance-fit upper bound on the Daya Bay 6-AD count box:** volume fraction of
6-detector counts matching the `sin² 2θ₁₃ = 0.0851` prediction within `χ²_Pearson ≤ 3²` is at
most `10⁻⁹`. -/
theorem dayaBay6AD_binned_chance_fit_fraction_le :
    volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi ∩
        {n : Obs 6 | binnedPearsonChi2 n (dayaBay6ADExpectedR (851 / 10000)) ≤ (3 : ℝ) ^ 2}) /
        volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi) ≤
      ENNReal.ofReal (1 / 1000000000) := by
  have hlt : ∀ i : Fin 6, dayaBay6ADCountBoxLo i < dayaBay6ADCountBoxHi i := fun i => by
    fin_cases i <;> simp [dayaBay6ADCountBoxLo, dayaBay6ADCountBoxHi]
  have hν : ∀ i : Fin 6, 0 < dayaBay6ADExpectedR (851 / 10000) i := fun i =>
    Rat.cast_pos.mpr (dayaBay6ADExpected_00851_pos i)
  refine (binnedPearson_chance_fit_fraction_le hlt hν (τ := 3) (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hs0 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 0) ≤ 175 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have hs1 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 1) ≤ 175 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have hs2 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 2) ≤ 155 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have hs3 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 3) ≤ 60 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have hs4 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 4) ≤ 60 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have hs5 : Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 5) ≤ 60 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simp [dayaBay6ADExpectedR, dayaBay6ADExpected, dayaBay6ADTotalObsSig, dayaBay6ADCounts2012,
        dayaBay6ADNoOscSig2012, dayaBay6ADOscFactor, Fin.sum_univ_six]; norm_num⟩
  have h0 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 0) /
      (dayaBay6ADCountBoxHi 0 - dayaBay6ADCountBoxLo 0) ≤ 175 / 10000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have h1 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 1) /
      (dayaBay6ADCountBoxHi 1 - dayaBay6ADCountBoxLo 1) ≤ 175 / 10000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have h2 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 2) /
      (dayaBay6ADCountBoxHi 2 - dayaBay6ADCountBoxLo 2) ≤ 155 / 10000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have h3 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 3) /
      (dayaBay6ADCountBoxHi 3 - dayaBay6ADCountBoxLo 3) ≤ 36 / 1000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have h4 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 4) /
      (dayaBay6ADCountBoxHi 4 - dayaBay6ADCountBoxLo 4) ≤ 36 / 1000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have h5 : 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) 5) /
      (dayaBay6ADCountBoxHi 5 - dayaBay6ADCountBoxLo 5) ≤ 36 / 1000 := by
    simp [dayaBay6ADCountBoxHi, dayaBay6ADCountBoxLo]; linarith
  have hnn : ∀ i : Fin 6, 0 ≤ 2 * (3 : ℝ) * Real.sqrt (dayaBay6ADExpectedR (851 / 10000) i) /
      (dayaBay6ADCountBoxHi i - dayaBay6ADCountBoxLo i) := fun i =>
    div_nonneg (by positivity) (sub_pos.mpr (hlt i)).le
  rw [Fin.prod_univ_six]
  have p01 := mul_le_mul h0 h1 (hnn 1) (by norm_num)
  have p012 := mul_le_mul p01 h2 (hnn 2) (by norm_num)
  have p0123 := mul_le_mul p012 h3 (hnn 3) (by norm_num)
  have p01234 := mul_le_mul p0123 h4 (hnn 4) (by norm_num)
  exact (mul_le_mul p01234 h5 (hnn 5) (by norm_num)).trans (by norm_num)

/-! ## 3. Provenance-Separated Multi-Experiment Binned Discrimination (`DetectorModelScore`) -/

/-- Pure-data binned multi-experiment score keeping `rawDirect` readings (Daya Bay 2012 6-AD raw
IBD candidate counts + OPAL 1991 7-point `Z`-lineshape scan = `13` direct bins) explicitly
separated from optional `modelInferred` particle-level unfolded LHC Run-2 `H → γγ` fiducial
cross-sections (`6` bins), with zero `Prop` fields. -/
structure DetectorModelScore where
  name : String
  freeDials : ℕ
  directTestedDials : ℕ
  fullTestedDials : ℕ
  dayaBayChi2 : ℚ
  lepChi2 : ℚ
  lhcChi2 : Option ℚ
  dayaBayProvenance : DataProvenance
  lepProvenance : DataProvenance
  lhcProvenance : Option DataProvenance
  passesDayaBay : Bool
  passesLEP : Bool
  passesDirectJoint : Bool
  passesLHC : Option Bool
  passesFullJoint : Bool
  deriving DecidableEq, Repr

/-- Total `χ²` across the `13` `rawDirect` bins (`6` Daya Bay 6-AD raw counts + `7` LEP scan bins). -/
def DetectorModelScore.directTotalChi2 (s : DetectorModelScore) : ℚ :=
  s.dayaBayChi2 + s.lepChi2

/-- Total `χ²` across all evaluated bins (`rawDirect` plus `modelInferred` LHC `H → γγ` when scored). -/
def DetectorModelScore.fullTotalChi2 (s : DetectorModelScore) : ℚ :=
  s.directTotalChi2 + s.lhcChi2.getD 0

/-- Whether the `rawDirect` view uses exclusively direct experimental readings. -/
def DetectorModelScore.directViewIsRawDirect (s : DetectorModelScore) : Bool :=
  s.dayaBayProvenance.isDirectReading && s.lepProvenance.isDirectReading

/-- Whether any evaluated LHC `H → γγ` dataset is explicitly tagged `.modelInferred`. -/
def DetectorModelScore.lhcTaggedModelInferred (s : DetectorModelScore) : Bool :=
  match s.lhcProvenance with
  | none => true
  | some p => p.isModelInferred

/-- Whether the model passes every individual experiment evaluated for it. -/
def DetectorModelScore.passesAllEvaluated (s : DetectorModelScore) : Bool :=
  s.passesDayaBay && s.passesLEP && s.passesLHC.getD true

/-- Convert `DetectorModelScore` into an `OccamCandidateSummary` on the **`rawDirect`-only view**
(`13` bins: `6` Daya Bay 2012 raw IBD count detectors + `7` OPAL/LEP `Z`-lineshape scan points). -/
def DetectorModelScore.toDirectOccamSummary (s : DetectorModelScore) : OccamCandidateSummary where
  name := s.name
  testedObs := 13
  futureObs := 0
  dials := s.freeDials
  testedDials := s.directTestedDials
  consistent := s.directViewIsRawDirect
  fitsData := s.passesDirectJoint
  chi2Bound := s.directTotalChi2

/-- Convert `DetectorModelScore` into an `OccamCandidateSummary` on the **full binned view**
(`19` bins when `modelInferred` LHC `H → γγ` is evaluated; `13` bins otherwise). -/
def DetectorModelScore.toOccamSummary (s : DetectorModelScore) : OccamCandidateSummary where
  name := s.name
  testedObs := if s.lhcChi2.isSome then 19 else 13
  futureObs := 0
  dials := s.freeDials
  testedDials := s.fullTestedDials
  consistent := s.directViewIsRawDirect && s.lhcTaggedModelInferred
  fitsData := s.passesFullJoint
  chi2Bound := s.fullTotalChi2

/-- Computable multi-experiment binned scorer evaluating a model on `rawDirect` Daya Bay 6-AD
counts (`dayaBay6ADCounts2012`, `5` relative-rate dof after profiling overall flux normalization)
and `rawDirect` OPAL/LEP `Z`-lineshape (`lepZLineshapeDataset`, `7` dof), plus optional
`modelInferred` LHC Run-2 `H → γγ` fiducial cross-sections (`lhcHiggsFiducialDataset`, `6` dof)
using pre-registered `α = 0.05` `χ²` thresholds. -/
def scoreDetectorModel (name : String) (freeDials directTestedDials fullTestedDials : ℕ)
    (sin2TwoTheta13 : ℚ) (nNu : ℕ) (lhcPred : Option (Fin 6 → ℚ)) : DetectorModelScore :=
  let db := ratPearsonChi2 dayaBay6ADCounts2012.observed (dayaBay6ADExpected sin2TwoTheta13)
  let lep := ratBinnedChi2 lepZLineshapeDataset
    (fun i => lepHadronicSigma nNu (lepZLineshapeDataset.binCenter i))
  let directPass := decide (db + lep < chi2CritOfDof (12 - directTestedDials) .alpha005)
  match lhcPred with
  | none =>
      { name := name, freeDials := freeDials
        directTestedDials := directTestedDials, fullTestedDials := fullTestedDials
        dayaBayChi2 := db, lepChi2 := lep, lhcChi2 := none
        dayaBayProvenance := dayaBay6ADCounts2012.provenance
        lepProvenance := lepZLineshapeDataset.provenance
        lhcProvenance := none
        passesDayaBay := decide (db < chi2CritOfDof 5 .alpha005)
        passesLEP := decide (lep < chi2CritOfDof 7 .alpha005)
        passesDirectJoint := directPass
        passesLHC := none
        passesFullJoint := directPass }
  | some pred =>
      let lhc := ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr pred
      { name := name, freeDials := freeDials
        directTestedDials := directTestedDials, fullTestedDials := fullTestedDials
        dayaBayChi2 := db, lepChi2 := lep, lhcChi2 := some lhc
        dayaBayProvenance := dayaBay6ADCounts2012.provenance
        lepProvenance := lepZLineshapeDataset.provenance
        lhcProvenance := some lhcHiggsFiducialDataset.provenance
        passesDayaBay := decide (db < chi2CritOfDof 5 .alpha005)
        passesLEP := decide (lep < chi2CritOfDof 7 .alpha005)
        passesDirectJoint := directPass
        passesLHC := some (decide (lhc < chi2CritOfDof 6 .alpha005))
        passesFullJoint := decide (db + lep + lhc < chi2CritOfDof (18 - fullTestedDials) .alpha005) }

private lemma ratBinnedChi2WithTh_nonneg {k : ℕ} (D : BinnedSpectrumDataset k)
    (sigmaTh pred : Fin k → ℚ) : 0 ≤ ratBinnedChi2WithTh D sigmaTh pred :=
  Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (add_pos_of_pos_of_nonneg (D.totalVar_pos i) (sq_nonneg _)).le

private lemma decide_lt_false_of_gt {a b : ℚ} (h : b < a) : decide (a < b) = false :=
  decide_eq_false (not_lt.mpr h.le)

/-- Small-mixing scalar singlet (`cos²α = 0.96`) fits all 6 LHC Run-2 `H → γγ` fiducial bins
cleanly (`χ²_tot ≈ 1.94 < 12.59 = χ²_crit(6, α = 0.05)`). -/
theorem lhcHiggs_singlet_096_chi2_lt_crit :
    ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
      (lhcHiggsSingletPred (96 / 100)) < chi2CritOfDof 6 .alpha005 := by
  unfold ratBinnedChi2WithTh BinnedSpectrumDataset.totalVar lhcHiggsFiducialDataset
    lhcHiggsSMTheoryErr lhcHiggsSingletPred lhcHiggsSMPred chi2CritOfDof
  simp [Fin.sum_univ_six]; norm_num

/-! ### Six-Model Binned Benchmark Pool -/

def scoreSM3 : DetectorModelScore :=
  scoreDetectorModel "SM_3" 1 1 1 (851 / 10000) 3 (some lhcHiggsSMPred)

def scoreSM2Gen : DetectorModelScore :=
  scoreDetectorModel "SM_2Gen" 1 1 1 (851 / 10000) 2 (some lhcHiggsSMPred)

/-- Chiral fourth generation with a light fourth active neutrino (`N_ν = 4`): evaluated on
`rawDirect` Daya Bay + LEP `Z`-lineshape only (`lhcPred = none`), because `H → γγ` in SM4
depends on heavy-fermion/W-loop destructive interference and NLO EW corrections rather than
naive `9×` gluon-fusion scaling. -/
def scoreSM4Gen : DetectorModelScore :=
  scoreDetectorModel "SM_4Gen" 1 1 1 (851 / 10000) 4 none

def scoreTBMA4 : DetectorModelScore :=
  scoreDetectorModel "TBM_A4" 0 0 0 0 3 (some lhcHiggsSMPred)

def scoreSingletLargeMix : DetectorModelScore :=
  scoreDetectorModel "SingletLargeMix" 2 1 2 (851 / 10000) 3 (some (lhcHiggsSingletPred (1 / 2)))

def scoreSingletSmallMix : DetectorModelScore :=
  scoreDetectorModel "SingletSmallMix" 2 1 2 (851 / 10000) 3 (some (lhcHiggsSingletPred (96 / 100)))

/-- Full 6-model binned benchmark pool. -/
def detectorBenchmarkPool : List DetectorModelScore :=
  [scoreSM3, scoreSM2Gen, scoreSM4Gen, scoreTBMA4, scoreSingletLargeMix, scoreSingletSmallMix]

theorem scoreSM3_verdict :
    scoreSM3.directViewIsRawDirect = true ∧ scoreSM3.lhcTaggedModelInferred = true ∧
      scoreSM3.passesDayaBay = true ∧ scoreSM3.passesLEP = true ∧
      scoreSM3.passesDirectJoint = true ∧ scoreSM3.passesLHC = some true ∧
      scoreSM3.passesFullJoint = true ∧
      scoreSM3.dayaBayChi2 < 5 ∧ scoreSM3.lepChi2 < 7 ∧
      scoreSM3.lhcChi2.getD 0 < chi2CritOfDof 6 .alpha005 := by
  have hdb : scoreSM3.dayaBayChi2 < 5 := dayaBay6AD_osc_00851_pearson_lt_5
  have hlep : scoreSM3.lepChi2 < 7 := lep_nNu3_chi2_lt_seven
  have hlhc : ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred <
      chi2CritOfDof 6 .alpha005 := lhcHiggs_sm_chi2_lt_crit.2
  have hc5 : chi2CritOfDof 5 .alpha005 = 1107 / 100 := rfl
  have hc6 : chi2CritOfDof 6 .alpha005 = 1259 / 100 := rfl
  have hc7 : chi2CritOfDof 7 .alpha005 = 14 := by norm_num [chi2CritOfDof]
  have hc11 : chi2CritOfDof 11 .alpha005 = 22 := by norm_num [chi2CritOfDof]
  have hc17 : chi2CritOfDof 17 .alpha005 = 34 := by norm_num [chi2CritOfDof]
  exact ⟨rfl, rfl,
    decide_eq_true (show scoreSM3.dayaBayChi2 < chi2CritOfDof 5 .alpha005 by linarith),
    decide_eq_true (show scoreSM3.lepChi2 < chi2CritOfDof 7 .alpha005 by linarith),
    decide_eq_true (show scoreSM3.dayaBayChi2 + scoreSM3.lepChi2 < chi2CritOfDof 11 .alpha005 by linarith),
    congrArg some (decide_eq_true hlhc),
    decide_eq_true (show scoreSM3.dayaBayChi2 + scoreSM3.lepChi2 +
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred <
      chi2CritOfDof 17 .alpha005 by linarith), hdb, hlep, hlhc⟩

theorem scoreSM2Gen_verdict :
    scoreSM2Gen.directViewIsRawDirect = true ∧ scoreSM2Gen.lhcTaggedModelInferred = true ∧
      scoreSM2Gen.passesLEP = false ∧ scoreSM2Gen.passesDirectJoint = false ∧
      scoreSM2Gen.passesFullJoint = false ∧ 1000 < scoreSM2Gen.lepChi2 := by
  have hlep : 1000 < scoreSM2Gen.lepChi2 := lep_nNu2_chi2_gt_1000
  have hdb0 : 0 ≤ scoreSM2Gen.dayaBayChi2 := ratPearsonChi2_nonneg dayaBay6ADExpected_00851_pos
  have hlhc0 : 0 ≤ ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred :=
    ratBinnedChi2WithTh_nonneg _ _ _
  have hc7 : chi2CritOfDof 7 .alpha005 = 14 := by norm_num [chi2CritOfDof]
  have hc11 : chi2CritOfDof 11 .alpha005 = 22 := by norm_num [chi2CritOfDof]
  have hc17 : chi2CritOfDof 17 .alpha005 = 34 := by norm_num [chi2CritOfDof]
  exact ⟨rfl, rfl,
    decide_lt_false_of_gt (show chi2CritOfDof 7 .alpha005 < scoreSM2Gen.lepChi2 by linarith),
    decide_lt_false_of_gt (show chi2CritOfDof 11 .alpha005 < scoreSM2Gen.dayaBayChi2 + scoreSM2Gen.lepChi2 by linarith),
    decide_lt_false_of_gt (show chi2CritOfDof 17 .alpha005 <
      scoreSM2Gen.dayaBayChi2 + scoreSM2Gen.lepChi2 +
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred by linarith),
    hlep⟩

theorem scoreSM4Gen_verdict :
    scoreSM4Gen.directViewIsRawDirect = true ∧ scoreSM4Gen.lhcTaggedModelInferred = true ∧
      scoreSM4Gen.lhcChi2 = none ∧ scoreSM4Gen.passesLEP = false ∧
      scoreSM4Gen.passesDirectJoint = false ∧ scoreSM4Gen.passesFullJoint = false ∧
      1000 < scoreSM4Gen.lepChi2 := by
  have hlep : 1000 < scoreSM4Gen.lepChi2 := lep_nNu4_chi2_gt_1000
  have hdb0 : 0 ≤ scoreSM4Gen.dayaBayChi2 := ratPearsonChi2_nonneg dayaBay6ADExpected_00851_pos
  have hc7 : chi2CritOfDof 7 .alpha005 = 14 := by norm_num [chi2CritOfDof]
  have hc11 : chi2CritOfDof 11 .alpha005 = 22 := by norm_num [chi2CritOfDof]
  have hdj : decide (scoreSM4Gen.dayaBayChi2 + scoreSM4Gen.lepChi2 < chi2CritOfDof 11 .alpha005) = false :=
    decide_lt_false_of_gt (by linarith)
  exact ⟨rfl, rfl, rfl,
    decide_lt_false_of_gt (show chi2CritOfDof 7 .alpha005 < scoreSM4Gen.lepChi2 by linarith),
    hdj, hdj, hlep⟩

theorem scoreTBMA4_verdict :
    scoreTBMA4.directViewIsRawDirect = true ∧ scoreTBMA4.lhcTaggedModelInferred = true ∧
      scoreTBMA4.passesDayaBay = false ∧ scoreTBMA4.passesDirectJoint = false ∧
      scoreTBMA4.passesFullJoint = false ∧ 34 < scoreTBMA4.dayaBayChi2 := by
  have hdb : 34 < scoreTBMA4.dayaBayChi2 := dayaBay6AD_noOsc_pearson_gt_34
  have hlep : scoreTBMA4.lepChi2 < 7 := lep_nNu3_chi2_lt_seven
  have hlep0 : 0 ≤ scoreTBMA4.lepChi2 := ratBinnedChi2_nonneg _ _
  have hlhc0 : 0 ≤ ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred :=
    ratBinnedChi2WithTh_nonneg _ _ _
  have hlep_gt_4 : 4 < scoreTBMA4.lepChi2 := lep_nNu3_chi2_gt_four
  have hc5 : chi2CritOfDof 5 .alpha005 = 1107 / 100 := rfl
  have hc12 : chi2CritOfDof 12 .alpha005 = 24 := by norm_num [chi2CritOfDof]
  have hc18 : chi2CritOfDof 18 .alpha005 = 36 := by norm_num [chi2CritOfDof]
  exact ⟨rfl, rfl,
    decide_lt_false_of_gt (show chi2CritOfDof 5 .alpha005 < scoreTBMA4.dayaBayChi2 by linarith),
    decide_lt_false_of_gt (show chi2CritOfDof 12 .alpha005 < scoreTBMA4.dayaBayChi2 + scoreTBMA4.lepChi2 by linarith),
    decide_lt_false_of_gt (show chi2CritOfDof 18 .alpha005 <
      scoreTBMA4.dayaBayChi2 + scoreTBMA4.lepChi2 +
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred by linarith),
    hdb⟩

theorem scoreSingletLargeMix_verdict :
    scoreSingletLargeMix.directViewIsRawDirect = true ∧ scoreSingletLargeMix.lhcTaggedModelInferred = true ∧
      scoreSingletLargeMix.passesDirectJoint = true ∧ scoreSingletLargeMix.passesLHC = some false ∧
      scoreSingletLargeMix.passesFullJoint = false ∧
      37 < scoreSingletLargeMix.lhcChi2.getD 0 := by
  have hdb : scoreSingletLargeMix.dayaBayChi2 < 5 := dayaBay6AD_osc_00851_pearson_lt_5
  have hlep : scoreSingletLargeMix.lepChi2 < 7 := lep_nNu3_chi2_lt_seven
  have hdb0 : 0 ≤ scoreSingletLargeMix.dayaBayChi2 := ratPearsonChi2_nonneg dayaBay6ADExpected_00851_pos
  have hlep0 : 0 ≤ scoreSingletLargeMix.lepChi2 := ratBinnedChi2_nonneg _ _
  have hlhc : 37 < ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
      (lhcHiggsSingletPred (1 / 2)) := lhcHiggs_singlet_half_excluded_5sigma.1
  have hc6 : chi2CritOfDof 6 .alpha005 = 1259 / 100 := rfl
  have hc11 : chi2CritOfDof 11 .alpha005 = 22 := by norm_num [chi2CritOfDof]
  have hc16 : chi2CritOfDof 16 .alpha005 = 32 := by norm_num [chi2CritOfDof]
  exact ⟨rfl, rfl,
    decide_eq_true (show scoreSingletLargeMix.dayaBayChi2 + scoreSingletLargeMix.lepChi2 <
      chi2CritOfDof 11 .alpha005 by linarith),
    congrArg some (decide_lt_false_of_gt (by linarith)),
    decide_lt_false_of_gt (show chi2CritOfDof 16 .alpha005 <
      scoreSingletLargeMix.dayaBayChi2 + scoreSingletLargeMix.lepChi2 +
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
        (lhcHiggsSingletPred (1 / 2)) by linarith),
    hlhc⟩

theorem scoreSingletSmallMix_verdict :
    scoreSingletSmallMix.directViewIsRawDirect = true ∧ scoreSingletSmallMix.lhcTaggedModelInferred = true ∧
      scoreSingletSmallMix.passesDayaBay = true ∧ scoreSingletSmallMix.passesLEP = true ∧
      scoreSingletSmallMix.passesDirectJoint = true ∧ scoreSingletSmallMix.passesLHC = some true ∧
      scoreSingletSmallMix.passesFullJoint = true ∧
      scoreSingletSmallMix.lhcChi2.getD 0 < chi2CritOfDof 6 .alpha005 := by
  have hdb : scoreSingletSmallMix.dayaBayChi2 < 5 := dayaBay6AD_osc_00851_pearson_lt_5
  have hlep : scoreSingletSmallMix.lepChi2 < 7 := lep_nNu3_chi2_lt_seven
  have hlhc : ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
      (lhcHiggsSingletPred (96 / 100)) < chi2CritOfDof 6 .alpha005 := lhcHiggs_singlet_096_chi2_lt_crit
  have hc5 : chi2CritOfDof 5 .alpha005 = 1107 / 100 := rfl
  have hc6 : chi2CritOfDof 6 .alpha005 = 1259 / 100 := rfl
  have hc7 : chi2CritOfDof 7 .alpha005 = 14 := by norm_num [chi2CritOfDof]
  have hc11 : chi2CritOfDof 11 .alpha005 = 22 := by norm_num [chi2CritOfDof]
  have hc16 : chi2CritOfDof 16 .alpha005 = 32 := by norm_num [chi2CritOfDof]
  exact ⟨rfl, rfl,
    decide_eq_true (show scoreSingletSmallMix.dayaBayChi2 < chi2CritOfDof 5 .alpha005 by linarith),
    decide_eq_true (show scoreSingletSmallMix.lepChi2 < chi2CritOfDof 7 .alpha005 by linarith),
    decide_eq_true (show scoreSingletSmallMix.dayaBayChi2 + scoreSingletSmallMix.lepChi2 <
      chi2CritOfDof 11 .alpha005 by linarith),
    congrArg some (decide_eq_true hlhc),
    decide_eq_true (show scoreSingletSmallMix.dayaBayChi2 + scoreSingletSmallMix.lepChi2 +
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
        (lhcHiggsSingletPred (96 / 100)) < chi2CritOfDof 16 .alpha005 by linarith),
    hlhc⟩

/-- Provenance audit: every model's direct view uses exclusively `rawDirect` readings (Daya Bay
6-AD raw counts + OPAL/LEP 7-point `Z`-lineshape), and every evaluated LHC `H → γγ` dataset is
explicitly tagged `.modelInferred`. -/
theorem detectorBenchmarkPool_provenance_clean :
    ∀ s ∈ detectorBenchmarkPool,
      s.directViewIsRawDirect = true ∧ s.lhcTaggedModelInferred = true := by
  intro s hs
  simp only [detectorBenchmarkPool, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **`rawDirect`-only view (`13` bins):** `SM_2Gen`, `SM_4Gen`, and `TBM_A4` are all excluded on
`rawDirect` data alone; `SM_3`, `SingletLargeMix`, and `SingletSmallMix` survive, and `occamSelect`
strictly selects `SM_3`. -/
theorem detectorBenchmark_directView_occam_select :
    occamSurvivors (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
        [scoreSM3.toDirectOccamSummary, scoreSingletLargeMix.toDirectOccamSummary,
         scoreSingletSmallMix.toDirectOccamSummary] ∧
      occamSelect (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
        some scoreSM3.toDirectOccamSummary := by
  have h1 := scoreSM3_verdict; have h2 := scoreSM2Gen_verdict; have h3 := scoreSM4Gen_verdict
  have h4 := scoreTBMA4_verdict; have h5 := scoreSingletLargeMix_verdict; have h6 := scoreSingletSmallMix_verdict
  have hsurv : occamSurvivors (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
      [scoreSM3.toDirectOccamSummary, scoreSingletLargeMix.toDirectOccamSummary,
       scoreSingletSmallMix.toDirectOccamSummary] := by
    simp [occamSurvivors, detectorBenchmarkPool, DetectorModelScore.toDirectOccamSummary,
      h1.1, h1.2.2.2.2.1, h2.1, h2.2.2.2.1, h3.1, h3.2.2.2.2.1, h4.1, h4.2.2.2.1,
      h5.1, h5.2.2.1, h6.1, h6.2.2.2.2.1]
  have hb15 : occamBetter scoreSM3.toDirectOccamSummary scoreSingletLargeMix.toDirectOccamSummary = true :=
    (occamBetter_eq_true_iff _ _).mpr (Or.inl (by decide))
  have hb16 : occamBetter scoreSM3.toDirectOccamSummary scoreSingletSmallMix.toDirectOccamSummary = true :=
    (occamBetter_eq_true_iff _ _).mpr (Or.inl (by decide))
  have hnb51 := occamBetter_asymm hb15
  have hnb61 := occamBetter_asymm hb16
  have hnb65 : occamBetter scoreSingletSmallMix.toDirectOccamSummary
      scoreSingletLargeMix.toDirectOccamSummary = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [occamBetter_eq_true_iff] at h
    rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact lt_irrefl _ h
  have hrank : occamRank (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
      [scoreSM3.toDirectOccamSummary, scoreSingletLargeMix.toDirectOccamSummary,
       scoreSingletSmallMix.toDirectOccamSummary] := by
    unfold occamRank; rw [hsurv]
    simp [occamInsert, hnb65, hnb51]
  exact ⟨hsurv, by simp [occamSelect, hrank]⟩

/-- **Full binned view (adding `modelInferred` LHC Run-2 `H → γγ`):** ONLY `SM_3` and
`SingletSmallMix` survive (both under the joint `χ²` criterion and under per-experiment tests). -/
theorem detectorBenchmark_survivors_eq :
    occamSurvivors (detectorBenchmarkPool.map (·.toOccamSummary)) =
        [scoreSM3.toOccamSummary, scoreSingletSmallMix.toOccamSummary] ∧
      detectorBenchmarkPool.filter (·.passesAllEvaluated) =
        [scoreSM3, scoreSingletSmallMix] := by
  have h1 := scoreSM3_verdict; have h2 := scoreSM2Gen_verdict; have h3 := scoreSM4Gen_verdict
  have h4 := scoreTBMA4_verdict; have h5 := scoreSingletLargeMix_verdict; have h6 := scoreSingletSmallMix_verdict
  constructor
  · simp [occamSurvivors, detectorBenchmarkPool, DetectorModelScore.toOccamSummary,
      h1.1, h1.2.1, h1.2.2.2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.1, h3.1, h3.2.1, h3.2.2.2.2.2.1,
      h4.1, h4.2.1, h4.2.2.2.2.1, h5.1, h5.2.1, h5.2.2.2.2.1, h6.1, h6.2.1, h6.2.2.2.2.2.2.1]
  · simp [detectorBenchmarkPool, DetectorModelScore.passesAllEvaluated,
      h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1, h2.2.2.1, h3.2.2.2.1, h4.2.2.1, h5.2.2.2.1,
      h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.2.1]

/-- Strict Occam preference in the full binned view: `SM_3` (`1` free dial) strictly beats
`SingletSmallMix` (`2` free dials), and `occamRank` / `occamSelect` select `SM_3`. -/
theorem detectorBenchmark_occam_rank_and_select :
    occamBetter scoreSM3.toOccamSummary scoreSingletSmallMix.toOccamSummary = true ∧
      occamBetter scoreSingletSmallMix.toOccamSummary scoreSM3.toOccamSummary = false ∧
      occamRank (detectorBenchmarkPool.map (·.toOccamSummary)) =
        [scoreSM3.toOccamSummary, scoreSingletSmallMix.toOccamSummary] ∧
      occamSelect (detectorBenchmarkPool.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary := by
  have hbetter : occamBetter scoreSM3.toOccamSummary scoreSingletSmallMix.toOccamSummary = true :=
    (occamBetter_eq_true_iff _ _).mpr (Or.inl (by decide))
  have hnotbetter := occamBetter_asymm hbetter
  have hrank : occamRank (detectorBenchmarkPool.map (·.toOccamSummary)) =
      [scoreSM3.toOccamSummary, scoreSingletSmallMix.toOccamSummary] := by
    unfold occamRank; rw [detectorBenchmark_survivors_eq.1]; simp [occamInsert, hnotbetter]
  exact ⟨hbetter, hnotbetter, hrank, by simp [occamSelect, hrank]⟩

/-! ## 4. Master Theorem and Non-Vacuity Sanity Checks -/

/-- **Master theorem for the provenance-separated binned Occam scoring run.** -/
theorem detector_level_occam_run_master {α : Type*}
    (bkgDB : Fin 6 → ℚ) (bkgATLAS : Fin 5 → ℚ)
    (hbkgDB : ∀ i, 0 ≤ bkgDB i) (hbkgATLAS : ∀ i, 0 ≤ bkgATLAS i)
    (σ6 : α → Obs 6) (σ5 : α → Obs 5) (S : Set α) (trueRate : Fin 6 → ℚ) :
    (∀ i, (illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).foldCounts
        (fun j => (trueRate j : ℝ)) i =
        ((illustrativeDayaBayResponseMatrix.apply trueRate i + bkgDB i : ℚ) : ℝ)) ∧
      (illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).response.det ≠ 0 ∧
      (illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).response.det ≠ 0 ∧
      paramsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).foldCounts ∘ σ6) S =
        paramsOn σ6 S ∧
      predictionsOn ((illustrativeDayaBayResponseMatrix.toDetectorResponseModel bkgDB hbkgDB).foldCounts ∘ σ6) S =
        predictionsOn σ6 S ∧
      paramsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).foldCounts ∘ σ5) S =
        paramsOn σ5 S ∧
      predictionsOn ((illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel bkgATLAS hbkgATLAS).foldCounts ∘ σ5) S =
        predictionsOn σ5 S ∧
      (34 < poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR 0)) ∧
      (poissonDeviance dayaBay6ADObsR (dayaBay6ADExpectedR (851 / 10000)) < 5) ∧
      (volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi ∩
          {n : Obs 6 | binnedPearsonChi2 n (dayaBay6ADExpectedR (851 / 10000)) ≤ (3 : ℝ) ^ 2}) /
          volume (countBox dayaBay6ADCountBoxLo dayaBay6ADCountBoxHi) ≤
          ENNReal.ofReal (1 / 1000000000)) ∧
      (∀ s ∈ detectorBenchmarkPool,
        s.directViewIsRawDirect = true ∧ s.lhcTaggedModelInferred = true) ∧
      (occamSelect (detectorBenchmarkPool.map (·.toDirectOccamSummary)) =
        some scoreSM3.toDirectOccamSummary) ∧
      (occamSurvivors (detectorBenchmarkPool.map (·.toOccamSummary)) =
        [scoreSM3.toOccamSummary, scoreSingletSmallMix.toOccamSummary]) ∧
      (occamBetter scoreSM3.toOccamSummary scoreSingletSmallMix.toOccamSummary = true) ∧
      (occamSelect (detectorBenchmarkPool.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary) :=
  ⟨fun i => toDetectorResponseModel_foldCounts_eq illustrativeDayaBayResponseMatrix bkgDB hbkgDB trueRate i,
   illustrativeDayaBayResponseMatrix_det_ne_zero bkgDB hbkgDB,
   illustrativeAtlas5BinResponseMatrix_det_ne_zero bkgATLAS hbkgATLAS,
   (illustrativeDayaBayResponseMatrix_paramsOn_predictionsOn_eq bkgDB hbkgDB σ6 S).1,
   (illustrativeDayaBayResponseMatrix_paramsOn_predictionsOn_eq bkgDB hbkgDB σ6 S).2,
   (illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq bkgATLAS hbkgATLAS σ5 S).1,
   (illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq bkgATLAS hbkgATLAS σ5 S).2,
   dayaBay6AD_poissonDeviance_noOsc_gt_34,
   dayaBay6AD_poissonDeviance_osc_lt_5,
   dayaBay6AD_binned_chance_fit_fraction_le,
   detectorBenchmarkPool_provenance_clean,
   detectorBenchmark_directView_occam_select.2,
   detectorBenchmark_survivors_eq.1,
   detectorBenchmark_occam_rank_and_select.1,
   detectorBenchmark_occam_rank_and_select.2.2.2⟩

/-- One-parameter truth-level ATLAS 5-bin `H → γγ` universal singlet-scaling cross-section family
`c ↦ c · σ_SM^{ATLAS}` on `Obs 5`. -/
def atlasSingletScalingMap (c : Fin 1 → ℝ) : Obs 5 :=
  fun i => c 0 * (atlasHiggs5BinSMPred i : ℝ)

/-- Non-vacuity sanity check: `atlasSingletScalingMap` has exact output-side `paramsOn = 1` and
`predictionsOn = 4` on `Obs 5`, preserved identically after folding through the illustrative
`5 × 5` ATLAS-only response matrix `illustrativeAtlas5BinResponseMatrix`. -/
theorem sanity_atlas_singlet_folded_paramsOn_eq_one :
    let D := illustrativeAtlas5BinResponseMatrix.toDetectorResponseModel (fun _ => 0) (fun _ => le_refl 0)
    paramsOn atlasSingletScalingMap Set.univ = 1 ∧ predictionsOn atlasSingletScalingMap Set.univ = 4 ∧
      paramsOn (D.foldCounts ∘ atlasSingletScalingMap) Set.univ = 1 ∧
      predictionsOn (D.foldCounts ∘ atlasSingletScalingMap) Set.univ = 4 := by
  intro D
  let J : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun i _ => (atlasHiggs5BinSMPred i : ℝ)
  have hlin : atlasSingletScalingMap = LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) :=
    funext fun c => funext fun i => by simp [atlasSingletScalingMap, J, Matrix.mulVec, dotProduct, mul_comm]
  have hf : HasStrictFDerivAt atlasSingletScalingMap
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) 0 := by
    rw [hlin]; exact (LinearMap.toContinuousLinearMap _).hasStrictFDerivAt
  have hle : paramsOn atlasSingletScalingMap Set.univ ≤ 1 := by
    have hdiff : DifferentiableOn ℝ atlasSingletScalingMap Set.univ := by
      rw [hlin]; exact (LinearMap.toContinuousLinearMap _).differentiable.differentiableOn
    simpa using paramsOn_le_of_factorOn atlasSingletScalingMap hdiff id (Set.mapsTo_id _)
  have hge : 1 ≤ paramsOn atlasSingletScalingMap Set.univ := by
    have hrank_pos : 0 < Matrix.rank J := by
      rw [matrix_rank_eq_finrank_range_mulVecLin]
      refine Module.finrank_pos_iff.mpr ⟨⟨Matrix.mulVecLin J (fun _ => 1), ⟨fun _ => 1, rfl⟩⟩, 0, ?_⟩
      intro heq
      have h0 := congrFun (congrArg Subtype.val heq) 0
      simp [J, Matrix.mulVec, dotProduct, atlasHiggs5BinSMPred] at h0
    exact (Nat.succ_le_of_lt hrank_pos).trans (matrix_rank_le_paramsOn hf Filter.univ_mem)
  have hpar : paramsOn atlasSingletScalingMap Set.univ = 1 := by omega
  have hpred : predictionsOn atlasSingletScalingMap Set.univ = 4 := by unfold predictionsOn; omega
  have hinv := illustrativeAtlas5BinResponseMatrix_paramsOn_predictionsOn_eq (fun _ => 0)
    (fun _ => le_refl 0) atlasSingletScalingMap Set.univ
  exact ⟨hpar, hpred, hinv.1.trans hpar, hinv.2.trans hpred⟩

/-- Non-vacuity sanity check: `TBM_A4` (`0` dials) strictly beats `SM_3` (`1` dial) on parsimony
alone (proving Daya Bay 6-AD falsification is essential), and reversing pool order still selects
`SM_3`. -/
theorem sanity_detector_occam_nonvacuity :
    occamBetter scoreTBMA4.toOccamSummary scoreSM3.toOccamSummary = true ∧
      occamSelect (detectorBenchmarkPool.reverse.map (·.toOccamSummary)) =
        some scoreSM3.toOccamSummary := by
  have htbm : occamBetter scoreTBMA4.toOccamSummary scoreSM3.toOccamSummary = true :=
    (occamBetter_eq_true_iff _ _).mpr (Or.inl (by decide))
  have h1 := scoreSM3_verdict; have h2 := scoreSM2Gen_verdict; have h3 := scoreSM4Gen_verdict
  have h4 := scoreTBMA4_verdict; have h5 := scoreSingletLargeMix_verdict; have h6 := scoreSingletSmallMix_verdict
  have hrev_surv : occamSurvivors (detectorBenchmarkPool.reverse.map (·.toOccamSummary)) =
      [scoreSingletSmallMix.toOccamSummary, scoreSM3.toOccamSummary] := by
    simp [occamSurvivors, detectorBenchmarkPool, DetectorModelScore.toOccamSummary,
      h1.1, h1.2.1, h1.2.2.2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.1, h3.1, h3.2.1, h3.2.2.2.2.2.1,
      h4.1, h4.2.1, h4.2.2.2.2.1, h5.1, h5.2.1, h5.2.2.2.2.1, h6.1, h6.2.1, h6.2.2.2.2.2.2.1]
  have hrev_sel : occamSelect (detectorBenchmarkPool.reverse.map (·.toOccamSummary)) =
      some scoreSM3.toOccamSummary := by
    unfold occamSelect occamRank; rw [hrev_surv]
    simp [occamInsert, detectorBenchmark_occam_rank_and_select.1]
  exact ⟨htbm, hrev_sel⟩

end EverythingIsALie.Foundations.Occam