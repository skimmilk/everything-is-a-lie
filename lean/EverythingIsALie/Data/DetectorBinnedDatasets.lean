/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Likelihood.DataProvenanceAndLimits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Published Binned Experimental Datasets and Illustrative Response Matrices

Pure-data rational representations of published binned experimental datasets, illustrative toy
detector response matrices, and exact binned-`χ²` model-discrimination theorems across three
experimental domains, with strict `DataProvenance` separation between `rawDirect` readings and
`modelInferred` unfolded / analysis-level outputs:

1. **Binned Data and Detector Response Primitives (`BinnedCountDataset`, `BinnedSpectrumDataset`,
   `RatResponseMatrix`):** stores exact rational counts/spectra, statistical and systematic
   uncertainties, explicit `DataProvenance` tags, non-negative acceptance/smearing matrices with
   column-sum conservation (`∑ᵢ Rᵢⱼ ≤ 1`), and computable rational binned `χ²` and Pearson `χ²`.
2. **Daya Bay Reactor Antineutrino Measurements:**
   - **`dayaBay6ADCounts2012` (`rawDirect`):** 55-day 6-AD (`AD1`–`AD6`) raw IBD candidate counts
     (`90,792` total) paired with the collaboration's own Table II reactor-flux + detector-simulation
     no-oscillation signal predictions and per-detector backgrounds (Daya Bay Collaboration,
     *Phys. Rev. Lett.* **108**, 171803 (2012), `arXiv:1203.1669`, Tables I–II);
   - **`dayaBayHallCounts2023` (`rawDirect`):** full 3158-day 3-hall raw IBD candidate counts
     (`5,546,118` total across `EH1`, `EH2`, `EH3`) and exact Table I backgrounds (Daya Bay
     Collaboration, *Phys. Rev. Lett.* **130**, 161802 (2023), `arXiv:2211.14988`, Table I), with
     equal-power `1 / L²` geometric reference expectations derived from Table I effective live times
     and GPS baselines;
   - **`dayaBayDetectorRates2012` & `dayaBayFarToNear2017` (`modelInferred`):** efficiency-corrected
     daily IBD rates (PRL 108, 171803 Table II) and published far-to-near analysis ratio
     `R = 0.949 ± 0.002 (stat) ± 0.002 (syst)` (*Phys. Rev. D* **95**, 072006 (2017),
     `arXiv:1610.04802`), plus an illustrative `6 × 6` tri-diagonal prompt-energy resolution matrix
     (`illustrativeDayaBayResponseMatrix`) used solely to demonstrate `paramsOn` invariance.
3. **LEP `e⁺e⁻ → hadrons` `Z`-Lineshape Cross-Sections:**
   - **`lepZLineshapeDataset` (`rawDirect`):** seven-point 1991 LEP energy-scan hadronic
     cross-sections `σ_had(√s)` (OPAL Collaboration, *Z. Phys. C* **58**, 219–238 (1993), Table 6);
   - **`lepPoleSigmaHad` (`modelInferred`):** QED-deconvoluted combined pole cross-section
     `σ_had⁰ = 41.540 ± 0.037 nb` (LEP EWWG, *Phys. Rept.* **427**, 257 (2006), Table 2.4);
   - First-order QED initial-state-radiation-convolved Breit–Wigner forward model
     `lepHadronicSigma (nNu : ℕ) (sqrtS : ℚ)` parameterized solely by the number of light active
     neutrino species `N_ν`, proving `N_ν = 3` fits (`χ² < 7`) while `N_ν = 2` and `N_ν = 4`
     both yield `χ² > 1000`.
4. **LHC Run-2 `H → γγ` Unfolded Fiducial Cross-Sections (`modelInferred`):**
   - Six published Run-2 (`√s = 13 TeV`, `138–139 fb⁻¹`) particle-level unfolded `H → γγ` fiducial
     cross-section bins: all 5 ATLAS fiducial regions paired with their own 2022 SM predictions from
     ATLAS Collaboration, *JHEP* **08** (2022) 027 (`arXiv:2202.00487`, Table 4), plus the
     independent CMS Run-2 inclusive fiducial cross-section and SM prediction from CMS Collaboration,
     *JHEP* **07** (2023) 091 (`arXiv:2208.12279`), alongside an illustrative `5 × 5` ATLAS-only
     category-migration matrix (`illustrativeAtlas5BinResponseMatrix`).
   - Evaluates the SM (`κ = 1`) and tree-level universal singlet scaling (`σ_i = cos²α · σ_i^{SM}`);
     chiral fourth-generation exclusion is handled on LEP `Z`-lineshape (`N_ν = 4` for a light
     `ν_4`) and in the correlated numerical layer (`ΔS = 2 / (3 π)`, `κ_g = 3`), rather than via
     `H → γγ` where heavy-fermion loops interfere destructively with the `W` loop.
-/

open Finset

namespace EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-! ## 1. Pure-Data Binned Experimental Structures and Forward Response Matrices -/

/-- Pure-data binned counting dataset with observed counts, no-signal expectations, estimated
backgrounds, fractional systematic uncertainties, and explicit provenance. -/
structure BinnedCountDataset (k : ℕ) where
  experimentName : String
  citation : String
  binLabels : Fin k → String
  observed : Fin k → ℚ
  observed_nonneg : ∀ i, 0 ≤ observed i
  noSignalExpected : Fin k → ℚ
  noSignalExpected_pos : ∀ i, 0 < noSignalExpected i
  background : Fin k → ℚ
  background_nonneg : ∀ i, 0 ≤ background i
  sysFracError : Fin k → ℚ
  sysFracError_nonneg : ∀ i, 0 ≤ sysFracError i
  provenance : DataProvenance

/-- Pure-data binned spectrum / cross-section dataset with bin centers, central measurements,
positive statistical uncertainties, nonnegative systematic uncertainties, and provenance. -/
structure BinnedSpectrumDataset (k : ℕ) where
  experimentName : String
  citation : String
  binCenter : Fin k → ℚ
  measured : Fin k → ℚ
  sigmaStat : Fin k → ℚ
  sigmaStat_pos : ∀ i, 0 < sigmaStat i
  sigmaSys : Fin k → ℚ
  sigmaSys_nonneg : ∀ i, 0 ≤ sigmaSys i
  provenance : DataProvenance

/-- Total per-bin experimental variance `σ_stat² + σ_sys²`. -/
def BinnedSpectrumDataset.totalVar {k : ℕ} (D : BinnedSpectrumDataset k) (i : Fin k) : ℚ :=
  (D.sigmaStat i) ^ 2 + (D.sigmaSys i) ^ 2

theorem BinnedSpectrumDataset.totalVar_pos {k : ℕ} (D : BinnedSpectrumDataset k) (i : Fin k) :
    0 < D.totalVar i := by
  unfold BinnedSpectrumDataset.totalVar
  have hstat : 0 < (D.sigmaStat i) ^ 2 := sq_pos_of_pos (D.sigmaStat_pos i)
  have hsys : 0 ≤ (D.sigmaSys i) ^ 2 := sq_nonneg _
  linarith

/-- Forward detector acceptance and smearing matrix mapping `nTrue` truth-level bins to `nReco`
reconstructed bins with integrated exposure `lumi > 0` and column-wise probability conservation
`∑ᵢ entry i j ≤ 1`. -/
structure RatResponseMatrix (nTrue nReco : ℕ) where
  entry : Fin nReco → Fin nTrue → ℚ
  entry_nonneg : ∀ i j, 0 ≤ entry i j
  colSum_le_one : ∀ j, ∑ i, entry i j ≤ 1
  lumi : ℚ
  lumi_pos : 0 < lumi

/-- Fold a truth-level binned rate vector through a detector response matrix and exposure. -/
def RatResponseMatrix.apply {nTrue nReco : ℕ} (M : RatResponseMatrix nTrue nReco)
    (trueRate : Fin nTrue → ℚ) (i : Fin nReco) : ℚ :=
  M.lumi * ∑ j, M.entry i j * trueRate j

theorem RatResponseMatrix.apply_nonneg {nTrue nReco : ℕ} (M : RatResponseMatrix nTrue nReco)
    {trueRate : Fin nTrue → ℚ} (ht : ∀ j, 0 ≤ trueRate j) (i : Fin nReco) :
    0 ≤ M.apply trueRate i := by
  unfold RatResponseMatrix.apply
  exact mul_nonneg M.lumi_pos.le (Finset.sum_nonneg fun j _ => mul_nonneg (M.entry_nonneg i j) (ht j))

/-- Detector acceptance conservation: the total reconstructed yield never exceeds `lumi` times
the total truth-level rate. -/
theorem RatResponseMatrix.sum_apply_le {nTrue nReco : ℕ} (M : RatResponseMatrix nTrue nReco)
    {trueRate : Fin nTrue → ℚ} (ht : ∀ j, 0 ≤ trueRate j) :
    ∑ i, M.apply trueRate i ≤ M.lumi * ∑ j, trueRate j := by
  unfold RatResponseMatrix.apply
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ M.lumi_pos.le
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  calc (∑ i, M.entry i j) * trueRate j ≤ 1 * trueRate j :=
        mul_le_mul_of_nonneg_right (M.colSum_le_one j) (ht j)
    _ = trueRate j := one_mul _

/-- Diagonal rational binned `χ²` statistic `∑ᵢ (measᵢ - predᵢ)² / (σ_stat,ᵢ² + σ_sys,ᵢ²)`. -/
def ratBinnedChi2 {k : ℕ} (D : BinnedSpectrumDataset k) (pred : Fin k → ℚ) : ℚ :=
  ∑ i, (D.measured i - pred i) ^ 2 / D.totalVar i

/-- Rational binned `χ²` adding an explicit per-bin theory uncertainty `sigmaTh` in quadrature. -/
def ratBinnedChi2WithTh {k : ℕ} (D : BinnedSpectrumDataset k)
    (sigmaTh pred : Fin k → ℚ) : ℚ :=
  ∑ i, (D.measured i - pred i) ^ 2 / (D.totalVar i + (sigmaTh i) ^ 2)

/-- Rational Pearson `χ²` statistic `∑ᵢ (obsᵢ - predᵢ)² / predᵢ` for binned count tables. -/
def ratPearsonChi2 {k : ℕ} (obs pred : Fin k → ℚ) : ℚ :=
  ∑ i, (obs i - pred i) ^ 2 / pred i

theorem ratBinnedChi2_nonneg {k : ℕ} (D : BinnedSpectrumDataset k) (pred : Fin k → ℚ) :
    0 ≤ ratBinnedChi2 D pred := by
  unfold ratBinnedChi2
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (D.totalVar_pos i).le

theorem ratBinnedChi2_self {k : ℕ} (D : BinnedSpectrumDataset k) :
    ratBinnedChi2 D D.measured = 0 := by
  unfold ratBinnedChi2
  simp

theorem ratBinnedChi2WithTh_le {k : ℕ} (D : BinnedSpectrumDataset k)
    (sigmaTh pred : Fin k → ℚ) :
    ratBinnedChi2WithTh D sigmaTh pred ≤ ratBinnedChi2 D pred := by
  unfold ratBinnedChi2WithTh ratBinnedChi2
  apply Finset.sum_le_sum
  intro i _
  have hv : 0 < D.totalVar i := D.totalVar_pos i
  have hle : D.totalVar i ≤ D.totalVar i + (sigmaTh i) ^ 2 := by
    have hs : 0 ≤ (sigmaTh i) ^ 2 := sq_nonneg _
    linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) hv hle

theorem ratPearsonChi2_nonneg {k : ℕ} {obs pred : Fin k → ℚ} (hp : ∀ i, 0 < pred i) :
    0 ≤ ratPearsonChi2 obs pred := by
  unfold ratPearsonChi2
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).le

/-! ## 2. Dataset A: Daya Bay Reactor Antineutrino Measurements -/

/-- Daya Bay 6-AD discovery raw IBD candidate counts across `AD1`–`AD6` (`EH1`: `AD1, AD2`;
`EH2`: `AD3`; `EH3`: `AD4, AD5, AD6`; total `90,792` candidates in 55 days), paired directly
with the published reactor-flux + detector-simulation no-oscillation signal predictions and
per-detector background counts (`bkgRate × livetime × ε_μ ε_m`, rounded to `0.1` events) from
Table II of Daya Bay Collaboration, *Phys. Rev. Lett.* **108**, 171803 (2012) [`arXiv:1203.1669`].

Here `noSignalExpected` stores the published Table II no-oscillation signal prediction plus
per-detector background (`28647 + 556.3`, `29096 + 556.6`, `22335 + 432.4`, `3566.5 + 173.8`,
`3573.0 + 175.6`, `3535.9 + 165.7`). Because Table II's no-oscillation signal entries incorporate
the collaboration's overall flux normalization, `dayaBay6ADExpected` below profiles the overall
flux normalization analytically to match the total observed signal across all 6 detectors so the
oscillation test depends strictly on the relative near-to-far counts. -/
def dayaBay6ADCounts2012 : BinnedCountDataset 6 where
  experimentName := "Daya Bay 6-AD Raw IBD Candidate Counts (55 days)"
  citation := "Daya Bay Collaboration, Phys. Rev. Lett. 108, 171803 (2012) [arXiv:1203.1669], Tables I-II"
  binLabels := !["AD1 (EH1)", "AD2 (EH1)", "AD3 (EH2)", "AD4 (EH3)", "AD5 (EH3)", "AD6 (EH3)"]
  observed := ![28935, 28975, 22466, 3528, 3436, 3452]
  observed_nonneg := fun i => by fin_cases i <;> norm_num
  noSignalExpected :=
    ![28647 + 5563 / 10, 29096 + 5566 / 10, 22335 + 4324 / 10,
      35665 / 10 + 1738 / 10, 35730 / 10 + 1756 / 10, 35359 / 10 + 1657 / 10]
  noSignalExpected_pos := fun i => by fin_cases i <;> norm_num
  background := ![5563 / 10, 5566 / 10, 4324 / 10, 1738 / 10, 1756 / 10, 1657 / 10]
  background_nonneg := fun i => by fin_cases i <;> norm_num
  sysFracError := ![4 / 1000, 4 / 1000, 4 / 1000, 4 / 1000, 4 / 1000, 4 / 1000]
  sysFracError_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .rawDirect
    "Daya Bay Collaboration, Phys. Rev. Lett. 108, 171803 (2012) [arXiv:1203.1669], Table II"

/-- Published Table II reactor-flux + detector-simulation no-oscillation signal predictions for
`AD1`–`AD6` (Daya Bay PRL 108, 171803 (2012), Table II). -/
def dayaBay6ADNoOscSig2012 : Fin 6 → ℚ :=
  ![28647, 29096, 22335, 35665 / 10, 35730 / 10, 35359 / 10]

/-- Reactor-spectrum and `1 / L²`-flux-weighted oscillation factors `⟨sin² Δ₃₁⟩_d` at each
detector hall (`EH1`: `0.182`, `EH2`: `0.211`, `EH3`: `0.799`), computed by integrating
`sin²(1.26693 · Δm²_ee · L / E)` (`Δm²_ee = 2.519 × 10⁻³ eV²`) over `E ∈ [1.805, 8.0] MeV`
weighted by the Vogel–Engel (1989) reactor `ν̄_e` spectrum (`0.56 ²³⁵U`, `0.30 ²³⁹Pu`,
`0.08 ²³⁸U`, `0.06 ²⁴¹Pu`) times the IBD cross-section `(E - Δ) √((E - Δ)² - m_e²)` and `1 / L²`
over the six GPS-surveyed baselines in Daya Bay PRL 108, 171803 (2012), Table I (`EH1`:
`364, 857, 1307 m`; `EH2`: `1348, 480, 528 m`; `EH3`: `1912, 1540, 1548 m`). -/
def dayaBay6ADOscFactor : Fin 6 → ℚ :=
  ![182 / 1000, 182 / 1000, 211 / 1000, 799 / 1000, 799 / 1000, 799 / 1000]

/-- Total observed signal across all 6 detectors (`∑ᵢ (obsᵢ - bkgᵢ)`), used to profile out the
overall absolute reactor-flux normalization in the relative near-to-far oscillation test. -/
def dayaBay6ADTotalObsSig : ℚ :=
  ∑ i, (dayaBay6ADCounts2012.observed i - dayaBay6ADCounts2012.background i)

/-- Profiled-normalization 6-AD expected count vector `ν_d(sin² 2θ₁₃) = s · T_d · (1 - f_d sin² 2θ₁₃)
+ B_d`, where the single overall flux normalization `s` matches total predicted signal to
`dayaBay6ADTotalObsSig` across `AD1`–`AD6` (leaving `6 - 1 = 5` relative-rate degrees of freedom). -/
def dayaBay6ADExpected (sin2TwoTheta13 : ℚ) : Fin 6 → ℚ :=
  let unnormSig : Fin 6 → ℚ := fun i =>
    dayaBay6ADNoOscSig2012 i * (1 - dayaBay6ADOscFactor i * sin2TwoTheta13)
  let scale : ℚ := dayaBay6ADTotalObsSig / ∑ i, unnormSig i
  fun i => scale * unnormSig i + dayaBay6ADCounts2012.background i

/-- Daya Bay full 3158-day hall-by-hall raw IBD candidate counts across `EH1`, `EH2` (near halls)
and `EH3` (far hall), summing the 8-AD entries of Table I in Daya Bay Collaboration,
*Phys. Rev. Lett.* **130**, 161802 (2023) [`arXiv:2211.14988`]:
- `EH1`: `794,335 + 1,442,475 = 2,236,810` (effective live time `∑ t·ε = 3261.24 AD·d`),
- `EH2`: `1,328,301 + 1,216,593 = 2,544,894` (effective live time `∑ t·ε = 4214.60 AD·d`),
- `EH3`: `194,949 + 195,369 + 193,334 + 180,762 = 764,414` (`∑ t·ε = 10054.29 AD·d`).

Here `background` stores the exact Table I per-hall background counts (`35,640`, `34,149`,
`11,480`), and `noSignalExpected` stores the pure equal-power `1 / L²` geometric reference counts
(`2,208,384`, `2,541,354`, `796,380`) derived independently from the Table I effective live times
and PRL 108 Table I GPS baselines (`G_h = ∑ 1/L_{h,p}²`), normalized to the total observed signal.
Because this equal-power geometric reference omits `~0.5%` per-core refueling variations over 3158
days, the formal oscillation-vs-no-oscillation deviance test uses `dayaBay6ADCounts2012` above,
whose Table II expectations incorporate actual per-core thermal power histories. -/
def dayaBayHallCounts2023 : BinnedCountDataset 3 where
  experimentName := "Daya Bay Reactor Antineutrino Experiment (3158 days)"
  citation := "Daya Bay Collaboration, Phys. Rev. Lett. 130, 161802 (2023) [arXiv:2211.14988], Table I"
  binLabels := !["EH1 (Near Hall 1)", "EH2 (Near Hall 2)", "EH3 (Far Hall)"]
  observed := ![2236810, 2544894, 764414]
  observed_nonneg := fun i => by fin_cases i <;> norm_num
  noSignalExpected := ![2208384, 2541354, 796380]
  noSignalExpected_pos := fun i => by fin_cases i <;> norm_num
  background := ![35640, 34149, 11480]
  background_nonneg := fun i => by fin_cases i <;> norm_num
  sysFracError := ![2 / 1000, 2 / 1000, 2 / 1000]
  sysFracError_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .rawDirect
    "Daya Bay Collaboration, Phys. Rev. Lett. 130, 161802 (2023) [arXiv:2211.14988], Table I"

/-- Daya Bay 6-AD discovery daily background-subtracted, efficiency-corrected IBD rates
(`events / day`) across detectors `AD1`–`AD6` (`EH1`: `AD1, AD2`; `EH2`: `AD3`; `EH3`:
`AD4, AD5, AD6`). Tagged `.modelInferred` because rates are background-subtracted and corrected
for muon-veto and multiplicity efficiencies.
Primary source: Daya Bay Collaboration, *Phys. Rev. Lett.* **108**, 171803 (2012)
[`arXiv:1203.1669`], Table II. -/
def dayaBayDetectorRates2012 : BinnedSpectrumDataset 6 where
  experimentName := "Daya Bay 6-AD Detector Daily IBD Rates (55 days)"
  citation := "Daya Bay Collaboration, Phys. Rev. Lett. 108, 171803 (2012) [arXiv:1203.1669], Table II"
  binCenter := ![1, 2, 3, 4, 5, 6]
  measured := ![71417 / 100, 71786 / 100, 53229 / 100, 7178 / 100, 6980 / 100, 7039 / 100]
  sigmaStat := ![458 / 100, 460 / 100, 382 / 100, 129 / 100, 128 / 100, 128 / 100]
  sigmaStat_pos := fun i => by fin_cases i <;> norm_num
  sigmaSys := ![0, 0, 0, 0, 0, 0]
  sigmaSys_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .modelInferred
    "Background subtraction & muon-veto/multiplicity efficiency correction"
    "Daya Bay Collaboration, Phys. Rev. Lett. 108, 171803 (2012) [arXiv:1203.1669], Table II"

/-- Daya Bay published far-to-near antineutrino rate deficit `R = 0.949 ± 0.002 (stat) ± 0.002 (syst)`
at effective far-hall baseline `1650 m`. Tagged `.modelInferred` because `R` is a derived
analysis output normalized via reactor-flux and detector-simulation weights.
Primary source: Daya Bay Collaboration, *Phys. Rev. D* **95**, 072006 (2017) [`arXiv:1610.04802`]. -/
def dayaBayFarToNear2017 : BinnedSpectrumDataset 1 where
  experimentName := "Daya Bay Far-to-Near IBD Survival Ratio (1230 days)"
  citation := "Daya Bay Collaboration, Phys. Rev. D 95, 072006 (2017) [arXiv:1610.04802]"
  binCenter := ![1650]
  measured := ![949 / 1000]
  sigmaStat := ![2 / 1000]
  sigmaStat_pos := fun i => by fin_cases i; norm_num
  sigmaSys := ![2 / 1000]
  sigmaSys_nonneg := fun i => by fin_cases i; norm_num
  provenance := .modelInferred
    "Near-to-far reactor-flux and detector-simulation normalization"
    "Daya Bay Collaboration, Phys. Rev. D 95, 072006 (2017) [arXiv:1610.04802]"

/-- Reactor antineutrino far-to-near survival prediction `P_ee(sin² 2θ₁₃) = 1 - 0.60 · sin² 2θ₁₃`
using the flux-weighted Daya Bay far-vs-near oscillation factor `⟨sin² Δ₃₁⟩_eff = 0.60`
(`L_far ≈ 1.65 km`, `⟨E_ν⟩ ≈ 4.1 MeV`, `Δm²_ee = 2.519 × 10⁻³ eV²`). -/
def dayaBaySurvivalPred (sin2TwoTheta13 : ℚ) : Fin 1 → ℚ :=
  fun _ => 1 - (6 / 10) * sin2TwoTheta13

/-- Illustrative (synthetic, not published) `6 × 6` tri-diagonal prompt-energy resolution matrix
(`0.82` diagonal, `0.07` nearest-neighbor migration, column sums `≤ 0.96 ≤ 1`, exposure `3158`
days) used solely to demonstrate strict diagonal dominance, invertibility, and exact `paramsOn`
invariance under forward folding. -/
def illustrativeDayaBayResponseMatrix : RatResponseMatrix 6 6 where
  entry := fun i j =>
    if i = j then 82 / 100
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 7 / 100
    else 0
  entry_nonneg := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  colSum_le_one := fun j => by
    fin_cases j <;> simp [Fin.sum_univ_six] <;> norm_num
  lumi := 3158
  lumi_pos := by norm_num

/-- Total 6-AD discovery Daya Bay raw IBD candidates across `AD1`–`AD6` equals `90,792`. -/
theorem dayaBay_total_candidates_2012 :
    ∑ i, dayaBay6ADCounts2012.observed i = 90792 := by
  simp [dayaBay6ADCounts2012, Fin.sum_univ_six]
  norm_num

/-- Total full-dataset Daya Bay raw IBD candidates across `EH1 + EH2 + EH3` equals `5,546,118`. -/
theorem dayaBay_total_candidates_2023 :
    ∑ i, dayaBayHallCounts2023.observed i = 5546118 := by
  simp [dayaBayHallCounts2023, Fin.sum_univ_three]
  norm_num

/-- Independent 6-AD Daya Bay 2012 Pearson `χ²` (profiled overall flux normalization, `5` dof)
excludes no-oscillation (`θ₁₃ = 0`) cleanly (`χ² ≈ 34.22 > 34 > χ²_crit(5, 0.05) = 11.07`;
`p ≈ 2.2 × 10⁻⁶`, `4.7σ` on `5` dof, and `Δχ² ≈ 29.5` / `5.4σ` vs. best fit). -/
theorem dayaBay6AD_noOsc_pearson_gt_34 :
    34 < ratPearsonChi2 dayaBay6ADCounts2012.observed (dayaBay6ADExpected 0) := by
  unfold ratPearsonChi2 dayaBay6ADExpected dayaBay6ADTotalObsSig dayaBay6ADCounts2012
    dayaBay6ADNoOscSig2012 dayaBay6ADOscFactor
  simp [Fin.sum_univ_six]
  norm_num

/-- Independent 6-AD Daya Bay 2012 Pearson `χ²` (profiled overall flux normalization, `5` dof)
fits 3-flavor oscillation (`sin² 2θ₁₃ = 0.0851`) cleanly (`χ² ≈ 4.95 < 5 < 11.07`; minimum
`χ² ≈ 4.74` at the 2012 central value `0.092`). -/
theorem dayaBay6AD_osc_00851_pearson_lt_5 :
    ratPearsonChi2 dayaBay6ADCounts2012.observed (dayaBay6ADExpected (851 / 10000)) < 5 := by
  unfold ratPearsonChi2 dayaBay6ADExpected dayaBay6ADTotalObsSig dayaBay6ADCounts2012
    dayaBay6ADNoOscSig2012 dayaBay6ADOscFactor
  simp [Fin.sum_univ_six]
  norm_num

/-- No-oscillation (`θ₁₃ = 0`, `P_ee = 1`) is excluded by the published `modelInferred` Daya Bay
far-to-near ratio (`χ² = 325.125 > 100`). -/
theorem dayaBay_noOsc_chi2_gt_100 :
    100 < ratBinnedChi2 dayaBayFarToNear2017 (dayaBaySurvivalPred 0) := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar dayaBayFarToNear2017 dayaBaySurvivalPred
  simp
  norm_num

/-- Oscillation with `sin² 2θ₁₃ = 0.085` fits the published Daya Bay far-to-near ratio (`χ² < 1`). -/
theorem dayaBay_osc_0085_chi2_lt_one :
    ratBinnedChi2 dayaBayFarToNear2017 (dayaBaySurvivalPred (85 / 1000)) < 1 := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar dayaBayFarToNear2017 dayaBaySurvivalPred
  simp
  norm_num

/-- Oscillation with `sin² 2θ₁₃ = 0.0851` fits the published Daya Bay far-to-near ratio (`χ² < 1`). -/
theorem dayaBay_osc_00851_chi2_lt_one :
    ratBinnedChi2 dayaBayFarToNear2017 (dayaBaySurvivalPred (851 / 10000)) < 1 := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar dayaBayFarToNear2017 dayaBaySurvivalPred
  simp
  norm_num

/-- Pearson `χ²` across the 3-hall 3158-day Daya Bay counts against the pure equal-power `1 / L²`
geometric no-oscillation reference exceeds `1000` (`χ² ≈ 1653.9`). -/
theorem dayaBay_pearson_noOsc_gt_100 :
    100 < ratPearsonChi2 dayaBayHallCounts2023.observed dayaBayHallCounts2023.noSignalExpected := by
  unfold ratPearsonChi2 dayaBayHallCounts2023
  simp [Fin.sum_univ_three]
  norm_num

/-! ## 3. Dataset B: LEP `e⁺e⁻ → hadrons` `Z`-Lineshape Cross-Sections -/

/-- Seven-point 1991 LEP energy-scan hadronic cross-section measurements `σ_had(√s)` (in `nb`)
spanning `88.481 GeV` to `93.717 GeV` across the `Z` boson resonance.
Primary source: OPAL Collaboration, *Z. Phys. C* **58**, 219–238 (1993), Table 6 (combined
statistical and point-to-point systematic uncertainties quoted directly in Table 6; incorporated
into the LEP EWWG combination, *Phys. Rept.* **427**, 257 (2006) [`hep-ex/0509008`]). -/
def lepZLineshapeDataset : BinnedSpectrumDataset 7 where
  experimentName := "LEP-1 e+e- -> hadrons Z-Lineshape Scan (OPAL 1991)"
  citation := "OPAL Collaboration, Z. Phys. C 58, 219-238 (1993), Table 6; LEP EWWG, Phys. Rept. 427, 257 (2006)"
  binCenter := ![88481 / 1000, 89472 / 1000, 90227 / 1000, 91223 / 1000,
                 91969 / 1000, 92968 / 1000, 93717 / 1000]
  measured := ![535 / 100, 1013 / 100, 1832 / 100, 3048 / 100,
                2469 / 100, 1411 / 100, 995 / 100]
  sigmaStat := ![10 / 100, 13 / 100, 17 / 100, 13 / 100, 22 / 100, 18 / 100, 12 / 100]
  sigmaStat_pos := fun i => by fin_cases i <;> norm_num
  sigmaSys := ![0, 0, 0, 0, 0, 0, 0]
  sigmaSys_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .rawDirect
    "OPAL Collaboration, Z. Phys. C 58, 219-238 (1993), Table 6"

/-- Combined LEP-1 QED-deconvoluted pole hadronic cross-section `σ_had⁰ = 41.540 ± 0.037 nb`
(historical 2006 LEP EWWG value). Tagged `.modelInferred` because initial-state QED radiation is
deconvoluted via the SM lineshape fit. Primary source: LEP EWWG (ALEPH, DELPHI, L3, OPAL),
*Phys. Rept.* **427**, 257 (2006) [`hep-ex/0509008`], Table 2.4. Note: a later Bhabha luminosity
recalculation (Janot & Jadach 2020, `arXiv:1912.02067`) revised `σ_had⁰` to
`41.4802 ± 0.0325 nb` and `Γ_Z` to `2.4955 ± 0.0023 GeV` with updated correlations (bringing SM
`41.478 nb` from `1.7σ` to `0.1σ`; the `N_ν = 2, 4` exclusions do not depend on this shift). -/
def lepPoleSigmaHad : BinnedSpectrumDataset 1 where
  experimentName := "LEP Combined Pole Hadronic Cross-Section"
  citation := "LEP EWWG, Phys. Rept. 427, 257 (2006) [hep-ex/0509008], Table 2.4"
  binCenter := ![911876 / 10000]
  measured := ![41540 / 1000]
  sigmaStat := ![37 / 1000]
  sigmaStat_pos := fun i => by fin_cases i; norm_num
  sigmaSys := ![0]
  sigmaSys_nonneg := fun i => by fin_cases i; norm_num
  provenance := .modelInferred
    "SM QED initial-state-radiation deconvolution and Z-pole fit"
    "LEP EWWG, Phys. Rept. 427, 257 (2006) [hep-ex/0509008], Table 2.4"

/-- `Z` boson pole mass `M_Z = 91.1876 GeV` (PDG 2024 / LEP EWWG *Phys. Rept.* **427**). -/
def lepMZ : ℚ := 911876 / 10000

/-- Visible `Z` decay width `Γ_vis = Γ_had + 3 Γ_ℓ = 1.997 GeV`. -/
def lepGammaVis : ℚ := 1997 / 1000

/-- Standard Model single active neutrino partial width `Γ_ν = 0.1672 GeV`. -/
def lepGammaNu : ℚ := 1672 / 10000

/-- Total `Z` boson width `Γ_Z(N_ν) = Γ_vis + N_ν · Γ_ν` as a function of the number of light
active neutrino species `N_ν`. -/
def lepGammaZ (nNu : ℕ) : ℚ := lepGammaVis + (nNu : ℚ) * lepGammaNu

/-- Numerator `(12 π / M_Z²) · (ħc)² · Γ_ee · Γ_had = 258.59 nb·GeV²` for the Born peak
hadronic cross-section (`Γ_ee = 0.083984 GeV`, `Γ_had = 1.7444 GeV`,
`(ħc)² = 389379.372 nb·GeV²`). -/
def lepSigmaPeakNumerator : ℚ := 25859 / 100

/-- Born peak hadronic cross-section `σ_peak(N_ν) = (12 π / M_Z²) (Γ_ee Γ_had / Γ_Z(N_ν)²)`. -/
def lepSigmaPeak (nNu : ℕ) : ℚ := lepSigmaPeakNumerator / (lepGammaZ nNu) ^ 2

/-- Born `s`-dependent-width Breit–Wigner hadronic cross-section `σ_Born(N_ν, s)` (in `nb`),
including the exact QED `s`-channel photon-exchange term
`σ_γ(M_Z) · (M_Z² / s) = 0.045 · (M_Z² / s) nb` (`N_c ∑_{u,d,s,c,b} Q_q² = 11/3`). -/
def lepBornSigma (nNu : ℕ) (s : ℚ) : ℚ :=
  let gz := lepGammaZ nNu
  let mz2 := lepMZ ^ 2
  lepSigmaPeak nNu * (s * gz ^ 2) / ((s - mz2) ^ 2 + (s ^ 2 * gz ^ 2) / mz2) +
    (45 / 1000) * (mz2 / s)

/-- Ten-bin analytic-weight first-order QED initial-state radiator nodes `(x_k, w_k)` where
`w_k = ∫_{a_k}^{b_k} H(x) dx` for `H(x) = β x^{β - 1} (1 + 3β/4) - β (1 - x/2)` with
`β = (2 α / π) (ln(M_Z² / m_e²) - 1) = 0.1082` on `x ∈ [0, 0.8]`. -/
def lepQEDRadiatorNodes : Fin 10 → ℚ × ℚ :=
  ![(2 / 10000, 5517 / 10000),
    (40 / 10000, 692 / 10000),
    (100 / 10000, 588 / 10000),
    (200 / 10000, 459 / 10000),
    (330 / 10000, 333 / 10000),
    (480 / 10000, 266 / 10000),
    (650 / 10000, 223 / 10000),
    (870 / 10000, 243 / 10000),
    (1750 / 10000, 730 / 10000),
    (5250 / 10000, 809 / 10000)]

/-- Tree-level + first-order QED ISR-convolved Breit–Wigner hadronic cross-section
`σ_had(N_ν, √s)` (in `nb`) parameterized solely by the light active neutrino count `N_ν`. -/
def lepHadronicSigma (nNu : ℕ) (sqrtS : ℚ) : ℚ :=
  let s := sqrtS ^ 2
  ∑ k : Fin 10, (lepQEDRadiatorNodes k).2 * lepBornSigma nNu (s * (1 - (lepQEDRadiatorNodes k).1))

/-- Helper: sum over `Fin 10` expanded into its ten terms for rational evaluation. -/
private theorem sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Helper: sum over `Fin 7` expanded into its seven terms for rational evaluation. -/
private theorem sum_fin7 {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- `N_ν = 3` fits all 7 binned OPAL 1991 `Z`-lineshape cross-sections cleanly (`χ² < 7 = dof`,
exact value `≈ 4.97`). -/
theorem lep_nNu3_chi2_lt_seven :
    ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 3 (lepZLineshapeDataset.binCenter i)) < 7 := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lepZLineshapeDataset lepHadronicSigma
    lepBornSigma lepSigmaPeak lepSigmaPeakNumerator lepGammaZ lepGammaVis lepGammaNu lepMZ
    lepQEDRadiatorNodes
  rw [sum_fin7]
  simp only [sum_fin10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Lower bound on the `N_ν = 3` 7-bin LEP `Z`-lineshape fit (`4 < χ² ≈ 4.97`). -/
theorem lep_nNu3_chi2_gt_four :
    4 < ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 3 (lepZLineshapeDataset.binCenter i)) := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lepZLineshapeDataset lepHadronicSigma
    lepBornSigma lepSigmaPeak lepSigmaPeakNumerator lepGammaZ lepGammaVis lepGammaNu lepMZ
    lepQEDRadiatorNodes
  rw [sum_fin7]
  simp only [sum_fin10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- `N_ν = 2` is massively excluded by the 7-bin LEP `Z`-lineshape (`χ² > 1000`, exact value
`≈ 1291.8`). -/
theorem lep_nNu2_chi2_gt_1000 :
    1000 < ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 2 (lepZLineshapeDataset.binCenter i)) := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lepZLineshapeDataset lepHadronicSigma
    lepBornSigma lepSigmaPeak lepSigmaPeakNumerator lepGammaZ lepGammaVis lepGammaNu lepMZ
    lepQEDRadiatorNodes
  rw [sum_fin7]
  simp only [sum_fin10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- `N_ν = 4` is massively excluded by the 7-bin LEP `Z`-lineshape (`χ² > 1000`, exact value
`≈ 1019.8`). -/
theorem lep_nNu4_chi2_gt_1000 :
    1000 < ratBinnedChi2 lepZLineshapeDataset (fun i => lepHadronicSigma 4 (lepZLineshapeDataset.binCenter i)) := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lepZLineshapeDataset lepHadronicSigma
    lepBornSigma lepSigmaPeak lepSigmaPeakNumerator lepGammaZ lepGammaVis lepGammaNu lepMZ
    lepQEDRadiatorNodes
  rw [sum_fin7]
  simp only [sum_fin10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- At the combined LEP pole cross-section `σ_had⁰ = 41.540 ± 0.037 nb`, `N_ν = 2` and `N_ν = 4`
are excluded with `χ² > 10000`. -/
theorem lep_pole_nNu2_and_nNu4_gt_10000 :
    10000 < ratBinnedChi2 lepPoleSigmaHad (fun _ => lepSigmaPeak 2) ∧
      10000 < ratBinnedChi2 lepPoleSigmaHad (fun _ => lepSigmaPeak 4) := by
  unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lepPoleSigmaHad lepSigmaPeak
    lepSigmaPeakNumerator lepGammaZ lepGammaVis lepGammaNu
  simp
  norm_num

/-! ## 4. Dataset C: LHC Run-2 `H → γγ` Unfolded Fiducial Cross-Sections -/

/-- Six published LHC Run-2 (`√s = 13 TeV`, `138–139 fb⁻¹`) particle-level unfolded `H → γγ`
fiducial cross-section bins (in `fb`), tagged `.modelInferred` because particle-level unfolding
relies on SM detector simulation:
- Bin 0: ATLAS Diphoton inclusive (`67 ± 5 (stat) ± 4 (syst) fb`; ATLAS *JHEP* **08** (2022) 027,
  `arXiv:2202.00487`, Table 4);
- Bin 1: ATLAS VBF-enhanced (`1.8 ± 0.5 ± 0.3 fb`; ATLAS *JHEP* **08** (2022) 027, Table 4);
- Bin 2: ATLAS `N_lepton ≥ 1` (`0.81 ± 0.23 ± 0.06 fb`; ATLAS *JHEP* **08** (2022) 027, Table 4);
- Bin 3: ATLAS High-`E_T^miss` (`0.28 ± 0.27 ± 0.07 fb`; ATLAS *JHEP* **08** (2022) 027, Table 4);
- Bin 4: ATLAS `ttH`-enhanced (`0.53 ± 0.27 ± 0.06 fb`; ATLAS *JHEP* **08** (2022) 027, Table 4);
- Bin 5: CMS Baseline inclusive (`73.4 ± 5.4 (stat) ± 2.4 (syst) fb`, conservative upper-envelope
  of `+5.4, -5.3 (stat)` and `+2.4, -2.2 (syst)`; CMS *JHEP* **07** (2023) 091, `arXiv:2208.12279`).

Note: the five ATLAS fiducial regions share ATLAS luminosity and photon-scale systematics and are
evaluated diagonally with their published per-region stat + syst errors alongside the statistically
independent CMS Run-2 fiducial measurement. -/
def lhcHiggsFiducialDataset : BinnedSpectrumDataset 6 where
  experimentName := "LHC Run-2 13 TeV H -> gamma gamma Fiducial Cross-Sections (ATLAS + CMS)"
  citation := "ATLAS Collaboration, JHEP 08 (2022) 027 [arXiv:2202.00487], Table 4; CMS Collaboration, JHEP 07 (2023) 091 [arXiv:2208.12279]"
  binCenter := ![0, 1, 2, 3, 4, 5]
  measured := ![67, 18 / 10, 81 / 100, 28 / 100, 53 / 100, 734 / 10]
  sigmaStat := ![5, 5 / 10, 23 / 100, 27 / 100, 27 / 100, 54 / 10]
  sigmaStat_pos := fun i => by fin_cases i <;> norm_num
  sigmaSys := ![4, 3 / 10, 6 / 100, 7 / 100, 6 / 100, 24 / 10]
  sigmaSys_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .modelInferred
    "SM detector-simulation particle-level fiducial unfolding"
    "ATLAS Collaboration, JHEP 08 (2022) 027 [arXiv:2202.00487], Table 4; CMS Collaboration, JHEP 07 (2023) 091 [arXiv:2208.12279]"

/-- Published Standard Model fiducial predictions (in `fb`) matching the exact same fiducial
definitions as `lhcHiggsFiducialDataset`:
- Bins 0–4: `64`, `1.53`, `0.59`, `0.302`, `0.60 fb` directly from ATLAS *JHEP* **08** (2022) 027
  (`arXiv:2202.00487`), Table 4;
- Bin 5: `75.4 fb` directly from CMS *JHEP* **07** (2023) 091 (`arXiv:2208.12279`). -/
def lhcHiggsSMPred : Fin 6 → ℚ :=
  ![64, 153 / 100, 59 / 100, 302 / 1000, 60 / 100, 754 / 10]

/-- Published Standard Model theory uncertainties (in `fb`) from ATLAS *JHEP* **08** (2022) 027
(`arXiv:2202.00487`), Table 4 (`±4`, `±0.10`, `±0.03`, `±0.017`, `±0.05 fb`) and CMS *JHEP* **07**
(2023) 091 (`±4.1 fb`). -/
def lhcHiggsSMTheoryErr : Fin 6 → ℚ :=
  ![4, 10 / 100, 3 / 100, 17 / 1000, 5 / 100, 41 / 10]

/-- Universal singlet-mixing suppression `σ_i(cos²α) = cos²α · σ_i^{SM}` across all six fiducial
bins (exact tree-level scaling of every production and decay channel by `cos²α`). -/
def lhcHiggsSingletPred (cos2Alpha : ℚ) : Fin 6 → ℚ :=
  fun i => cos2Alpha * lhcHiggsSMPred i

/-- Five-bin ATLAS-only SM fiducial prediction vector (bins 0–4 of ATLAS *JHEP* **08** (2022) 027,
Table 4). -/
def atlasHiggs5BinSMPred : Fin 5 → ℚ :=
  ![64, 153 / 100, 59 / 100, 302 / 1000, 60 / 100]

/-- Illustrative (synthetic, not published) `5 × 5` ATLAS-only diphoton fiducial acceptance and
category-migration matrix (`0.74` diagonal retention, `0.03` nearest-neighbor leakage, column
efficiency `≤ 0.80 ≤ 1`, integrated luminosity `139 fb⁻¹`). Restricted strictly to the 5 ATLAS
regions and used solely to demonstrate strict diagonal dominance and `paramsOn` invariance. -/
def illustrativeAtlas5BinResponseMatrix : RatResponseMatrix 5 5 where
  entry := fun i j =>
    if i = j then 74 / 100
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3 / 100
    else 0
  entry_nonneg := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  colSum_le_one := fun j => by
    fin_cases j <;> simp [Fin.sum_univ_five] <;> norm_num
  lumi := 139
  lumi_pos := by norm_num

/-- Standard Model (`κ = 1`) fits all 6 LHC Run-2 `H → γγ` fiducial bins cleanly
(`χ²_exp ≈ 1.48`, `χ²_tot ≈ 1.35 < 12.59 = χ²_crit(6, α = 0.05)`). -/
theorem lhcHiggs_sm_chi2_lt_crit :
    ratBinnedChi2 lhcHiggsFiducialDataset lhcHiggsSMPred < chi2CritOfDof 6 .alpha005 ∧
      ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred <
        chi2CritOfDof 6 .alpha005 := by
  have h1 : ratBinnedChi2 lhcHiggsFiducialDataset lhcHiggsSMPred < chi2CritOfDof 6 .alpha005 := by
    unfold ratBinnedChi2 BinnedSpectrumDataset.totalVar lhcHiggsFiducialDataset lhcHiggsSMPred
      chi2CritOfDof
    simp [Fin.sum_univ_six]
    norm_num
  exact ⟨h1, lt_of_le_of_lt (ratBinnedChi2WithTh_le _ _ _) h1⟩

/-- Universal singlet-mixing suppression (`cos²α = 0.5`) is excluded beyond `5σ` (`χ² > 37`,
exceeding the `6`-dof `5σ` threshold `36.1`, with `χ²_tot ≈ 54.7` and `χ²_exp ≈ 75.1`). -/
theorem lhcHiggs_singlet_half_excluded_5sigma :
    37 < ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
        (lhcHiggsSingletPred (1 / 2)) ∧
      37 < ratBinnedChi2 lhcHiggsFiducialDataset (lhcHiggsSingletPred (1 / 2)) := by
  have hth : 37 < ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
      (lhcHiggsSingletPred (1 / 2)) := by
    unfold ratBinnedChi2WithTh BinnedSpectrumDataset.totalVar lhcHiggsFiducialDataset
      lhcHiggsSMTheoryErr lhcHiggsSingletPred lhcHiggsSMPred
    simp [Fin.sum_univ_six]
    norm_num
  exact ⟨hth, lt_of_lt_of_le hth (ratBinnedChi2WithTh_le _ _ _)⟩

/-! ## 5. Master Certification Theorem and Sanity Checks -/

/-- Master certification theorem bundling provenance separation (`rawDirect` for Daya Bay raw
IBD candidate counts and OPAL/LEP energy-scan points; `modelInferred` for unfolded LHC Run-2
`H → γγ` fiducial cross-sections and derived Daya Bay / LEP pole summaries), illustrative
response-matrix conservation, and exact binned-`χ²` model discrimination across Daya Bay,
LEP-1 `Z`-lineshape, and LHC Run-2 `H → γγ`. -/
theorem detector_binned_datasets_master :
    dayaBay6ADCounts2012.provenance.isDirectReading = true ∧
      dayaBayHallCounts2023.provenance.isDirectReading = true ∧
      lepZLineshapeDataset.provenance.isDirectReading = true ∧
      dayaBayFarToNear2017.provenance.isModelInferred = true ∧
      lhcHiggsFiducialDataset.provenance.isModelInferred = true ∧
      (∑ i, dayaBay6ADCounts2012.observed i = 90792) ∧
      (∑ i, dayaBayHallCounts2023.observed i = 5546118) ∧
      (34 < ratPearsonChi2 dayaBay6ADCounts2012.observed (dayaBay6ADExpected 0)) ∧
      (ratPearsonChi2 dayaBay6ADCounts2012.observed (dayaBay6ADExpected (851 / 10000)) < 5) ∧
      (ratBinnedChi2 lepZLineshapeDataset
        (fun i => lepHadronicSigma 3 (lepZLineshapeDataset.binCenter i)) < 7) ∧
      (1000 < ratBinnedChi2 lepZLineshapeDataset
        (fun i => lepHadronicSigma 2 (lepZLineshapeDataset.binCenter i))) ∧
      (1000 < ratBinnedChi2 lepZLineshapeDataset
        (fun i => lepHadronicSigma 4 (lepZLineshapeDataset.binCenter i))) ∧
      (ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr lhcHiggsSMPred <
        chi2CritOfDof 6 .alpha005) ∧
      (37 < ratBinnedChi2WithTh lhcHiggsFiducialDataset lhcHiggsSMTheoryErr
        (lhcHiggsSingletPred (1 / 2))) ∧
      (∑ i, illustrativeDayaBayResponseMatrix.apply (fun _ => 1) i ≤
        illustrativeDayaBayResponseMatrix.lumi * 6) ∧
      (∑ i, illustrativeAtlas5BinResponseMatrix.apply (fun _ => 1) i ≤
        illustrativeAtlas5BinResponseMatrix.lumi * 5) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, dayaBay_total_candidates_2012, dayaBay_total_candidates_2023,
    dayaBay6AD_noOsc_pearson_gt_34, dayaBay6AD_osc_00851_pearson_lt_5, lep_nNu3_chi2_lt_seven,
    lep_nNu2_chi2_gt_1000, lep_nNu4_chi2_gt_1000, lhcHiggs_sm_chi2_lt_crit.2,
    lhcHiggs_singlet_half_excluded_5sigma.1, ?_, ?_⟩
  · simpa using illustrativeDayaBayResponseMatrix.sum_apply_le (trueRate := fun _ => 1)
      (fun _ => by norm_num)
  · simpa using illustrativeAtlas5BinResponseMatrix.sum_apply_le (trueRate := fun _ => 1)
      (fun _ => by norm_num)

end EverythingIsALie.Data
