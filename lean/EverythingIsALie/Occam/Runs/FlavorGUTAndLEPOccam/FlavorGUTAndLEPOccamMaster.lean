/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.ThreeGenYukawaRunning
import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.GeorgiJarlskogOccamAudit
import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.SO10FlavorYukawaParams
import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.LEPZPoleOccamBenchmark
import EverythingIsALie.Occam.Runs.Unified360OccamV2.Unified360OccamV2Master

/-!
# Three-Generation Flavor GUT Audit and LEP/SLD `Z`-Pole Covariance Benchmark Master

Transitively imports every module in `FlavorGUTAndLEPOccam/` (`ThreeGenYukawaRunning`,
`GeorgiJarlskogMatrixExact`, `GeorgiJarlskogOccamAudit`, `SO10JetCert`,
`SO10FlavorYukawaParams`, `LEPZPoleOccamBenchmark`)
and unifies Parts A and B alongside the `360`-model V2 `Obs 9` Occam table:

1. **Part A — 3-Generation 2-Loop Running & Georgi–Jarlskog `SU(5)` / `SO(10)` Audit:**
   - Evolves PDG 2024 `MS̄` masses (`m_d(2 GeV) = 4.70 MeV`, `m_s(2 GeV) = 93.5 MeV`,
     `m_b(m_b) = 4.183 GeV`) via 2-loop QCD (`n_f = 4, 5`) + 1-loop QED and converts PDG 2024
     charged-lepton pole masses (`m_e, m_μ, m_τ`) via 1-loop QED matching & running to `M_t`
     (`m_μ/m_e` enhanced from `206.77` to `210.66`), then integrates all 7 Yukawas via full
     2-loop Machacek–Vaughn RK4 to `1.4 × 10^{16} GeV` (step-doubling `< 10⁻⁶ ≪ 10⁻⁴`).
   - Certifies across `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV`:
     `y_b / y_τ ∈ (0.60, 0.67)` (3rd family, already excluded in `BTauUnificationAudit.lean`,
     NOT double-counted), `y_μ / y_s ∈ (4.16, 4.54)` (exceeding both leading-order `3` and exact
     texture upper bound `≤ 2.895` by `> +38%` / `> +43%`), `y_e / y_d ∈ (0.393, 0.429)`
     (exceeding `1/3` by `+18%..+29%`), pure 1st+2nd family determinant invariant
     `(y_s y_d) / (y_μ y_e) ∈ (0.51, 0.61)` vs exact `1` (genuinely independent of `y_b / y_τ`),
     `det Y_d / det Y_e ∈ (0.31, 0.41)`, and the RG-invariant double ratio
     `(y_μ / y_e) / (y_s / y_d) ∈ (10.58, 10.60)` vs exact GJ bound `≤ 8.38` (`≤ 8.37` pole)
     and leading-order `9`, reported honestly under BOTH `m_s / m_d` error assignments
     (PDG 2024 `10.58 ± 0.11` vs older/broader `10.4^{+1.1}_{-0.8}`).
   - Proves exact output-side `Parameters.params` (`Parameters/Parameter.lean`):
     - `SU(5)` on `Obs 6`: minimal `5_H` (`3` params, `3` tested predictions, excluded), general
       `5_H + 45_H` (`6` params, `0` predictions, plus exact `3 × 3` matrix bijection
       `su5_5H_45H_matrix_bijection`), **exact Georgi–Jarlskog texture** (`Y_d^{(12)} = !![0, a; a', b]`,
       `Y_e^{(12)} = !![0, a; a', -3 b]`, `y_b = y_τ`, `su5GJExactTexture6Map`: **`4` params, `2`
       predictions** `y_d y_s = y_e y_μ` and `y_b = y_τ`), **symmetric Georgi–Jarlskog texture**
       (`su5GJSymmetricTexture6Map`: drops to **`3` params, `3` predictions** only under the extra
       assumption `|a| = |a'|`), and the leading-order formula (`su5GJLeadingOrder6Map`: `3` params,
       `3` predictions) — every reduction below `6` arises from extra texture assumptions costing
       additional description length beyond `SU(5)` gauge symmetry;
     - `SO(10)` on `Obs 9` & `Obs 13`: diagonal `10_H + 126̄_H` (`8` params, `1` determinantal
       prediction on `Obs 9`), single complex `10_H` (`4` params, `9` predictions on `Obs 13`),
       real / CP-conserving `10_H + 126̄_H` (`≤ 11` params, `≥ 2` predictions), spontaneous-CP
       (`≤ 12` params, `≥ 1` prediction), and general complex `10_H + 126̄_H` (`params = 13`,
       `predictions = 0` on charged fermions + CKM alone, certified via exact `13 × 13` rational
       Jacobian right-inversion).
2. **Part B — Published LEP/SLD `Z`-Pole Covariance Benchmark (Janot & Jadach 2020) & `SM_3` Survivor:**
   - Encodes the luminosity-recalibrated `5 × 5` Janot & Jadach (2020) `arXiv:1912.02067`
     dataset (`lepJanotJadach2020`, exact rational `L D Lᵀ`, `.modelInferred` on all 5
     pseudo-observables) and compares against `lepSldEWPrecision2006` (reused from
     `Data/HEPDataColliderDatasets.lean`, zero duplication): SM `χ²_cov` drops from `5.11` to
     `2.82 < 9.49` at `dof = 4` (`m_Z` fixed as input).
   - Excludes `N_ν = 2, 4` (`χ² > 25000`), chiral/split 4th gen, custodial violation,
     anti-correlated oblique `(S, T)`, and large `U(1)_X` mixing (`χ² > 23` / `> 232`), plus
     an off-diagonal correlation witness (`χ²_diag = 9 < 9.49 < 14.6 < χ²_cov`).
   - Proves non-ranking for all SM-reducing decoupling models at the `Z` pole, strict output-side
     parameter hierarchy `0 < 1 < 2` on `Obs 4`, and stability of `SM_3` (`globalIdx = 1`,
     `paramsOn = 3`, `predictionsOn = 6`, `140` bits) as the unique algorithmic minimal-parameter
     survivor across all `360` models in `Unified360OccamV2`.
-/

open MeasureTheory Set Matrix
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam.Unified360V2

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-- **Top-Level Master Certificate for Flavor GUT Yukawa Audits & LEP/SLD `Z`-Pole Covariance Benchmark:**
bundles every certified numerical, algebraic, statistical, and output-side `Parameters.params`
headline theorem from Parts A and B with the `360`-model V2 `Obs 9` survivor ranking. -/
theorem flavor_gut_and_lep_occam_master :
    -- Part A.1: Low-energy QCD/QED running & 3-generation 2-loop Machacek–Vaughn RK4 certification
    (ThreeGenSMState.maxAbsDiff (fromLoopThreeGen (tgRun2Loop 32 1))
        (fromLoopThreeGen (tgRun2Loop 64 (1 / 2))) < 1 / 1000000 ∧
     523 / 10000 < msMSbarAtMt ∧ msMSbarAtMt < 524 / 10000 ∧
     263 / 100000 < mdMSbarAtMt ∧ mdMSbarAtMt < 264 / 100000 ∧
     2106 / 10 < mmuMSbarAtMt / meMSbarAtMt ∧ mmuMSbarAtMt / meMSbarAtMt < 2107 / 10) ∧
    -- Part A.2: Exact GJ diagonalization bounds, honest 2-loop audit, and SU(5) / SO(10) output-side params
    ((66 / 100 : ℝ) < sqrtRatReal (ratioBTauSq (tgRun2Loop 25 1)) ∧
     sqrtRatReal (ratioBTauSq (tgRun2Loop 32 1)) < 61 / 100 ∧
     (416 / 100 : ℝ) < sqrtRatReal (ratioMuSSq (tgRun2Loop 25 1)) ∧
     sqrtRatReal (ratioMuSSq (tgRun2Loop 32 1)) < 454 / 100 ∧
     (130 / 100 : ℝ) * (2895 / 1000) < sqrtRatReal (ratioMuSSq (tgRun2Loop 25 1)) ∧
     (393 / 1000 : ℝ) < sqrtRatReal (ratioEDSq (tgRun2Loop 25 1)) ∧
     sqrtRatReal (ratioEDSq (tgRun2Loop 32 1)) < 429 / 1000 ∧
     sqrtRatReal (ratioGen12DetSq (tgRun2Loop 25 1)) < 61 / 100 ∧
     (1058 / 100 : ℝ) < sqrtRatReal (ratioDoubleGJSq (tgRun2Loop 25 1)) ∧
     sqrtRatReal (ratioDoubleGJSq (tgRun2Loop 32 1)) < 1060 / 100 ∧
     (126 / 100 : ℝ) * (838 / 100) < sqrtRatReal (ratioDoubleGJSq (tgRun2Loop 25 1))) ∧
    (params su5Minimal5H6Map = 3 ∧ predictions su5Minimal5H6Map = 3 ∧
     params su5General5H45H6Map = 6 ∧ predictions su5General5H45H6Map = 0 ∧
     params su5GJExactTexture6Map = 4 ∧ predictions su5GJExactTexture6Map = 2 ∧
     params su5GJSymmetricTexture6Map = 3 ∧ predictions su5GJSymmetricTexture6Map = 3 ∧
     params su5GJLeadingOrder6Map = 3 ∧ predictions su5GJLeadingOrder6Map = 3 ∧
     params so10Diag10And126Obs9 = 8 ∧ predictions so10Diag10And126Obs9 = 1 ∧
     params so10Single10Obs13 = 4 ∧ predictions so10Single10Obs13 = 9 ∧
     params so10Real10And126Obs13 ≤ 11 ∧ params so10SpontCP10And126Obs13 ≤ 12 ∧
     params so10Complex10And126Obs13 = 13 ∧ predictions so10Complex10And126Obs13 = 0) ∧
    -- Part B: Janot–Jadach 2020 5×5 PosDef covariance, dof=4 correlated χ² benchmark, non-ranking, & SM_3 winner
    (lepJanotJadach2020.covReal.PosDef ∧
     (∀ i : Fin 5, (lepJanotJadach2020.provenance i).isModelInferred = true) ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 < chi2CritOfDof zPoleFixedMZDof .alpha005 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 < lepSldEWPrecision2006.ratChi2Cov sm3ZPolePDG2024 ∧
     37000 < lepJanotJadach2020.ratChi2Cov (zPolePredOfNnu 2) ∧
     25000 < lepJanotJadach2020.ratChi2Cov (zPolePredOfNnu 4) ∧
     47 < lepJanotJadach2020.ratChi2Cov (zPolePredOfObliqueST (2 / 3) 0) ∧
     23 < lepJanotJadach2020.ratChi2Cov zPolePredU1XKinMix035 ∧
     232 < lepJanotJadach2020.ratChi2Cov zPolePredU1XHiggsMix ∧
     lepJanotJadach2020.ratChi2Diag zPoleCorrDiscWitness < chi2CritOfDof zPoleFixedMZDof .alpha005 ∧
     chi2CritOfDof zPoleFixedMZDof .alpha005 < lepJanotJadach2020.ratChi2Cov zPoleCorrDiscWitness ∧
     params zPoleObs4SM3 = 0 ∧ params zPoleObs4ObliqueST = 2) ∧
    -- 360-model V2 Occam winner stability: SM_3 remains the unique minimal-parameter survivor
    (selectMinimalObs9WinnerV2 (·.fixedMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 (·.freeMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 gaugeOnly2LoopFixedOutcome all360ReportsV2 = some sm3V2Reference ∧
     sm3V2Reference.globalIdx = 1 ∧ sm3V2Reference.provedObs9ParamsOn = some 3 ∧
     sm3V2Reference.provedObs9PredictionsOn = some 6 ∧ sm3V2Reference.descriptionBits = 140) := by
  have hQ := pdg2024_light_quark_qcd_qed_running_certified
  have hL := pdg2024_lepton_qed_msbar_running_certified
  have hR := threeGen_yukawa_rk4_running_certified
  have hGJ := georgi_jarlskog_two_loop_honest_audit
  have hSU5 := su5_flavor_yukawa_params_audit
  have hSO10D := so10_diagonal_10_126_obs9_params
  have hSO10 := so10_obs13_yukawa_params_hierarchy
  have hPos := lepJanotJadach2020_certified_posDef_and_provenance
  have hLEP := lep_zpole_correlated_chi2_benchmark_certified
  have hZP := zpole_obs4_params_strict_hierarchy
  have hW := unified_360_v2_summary_and_winner
  exact ⟨⟨hR.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hGJ.1.1, hGJ.1.2.2.2, hGJ.2.1.1, hGJ.2.1.2.1, hGJ.2.1.2.2.2, hGJ.2.2.1.1, hGJ.2.2.1.2.1,
     hGJ.2.2.2.1.2.1, hGJ.2.2.2.2.2.1.1, hGJ.2.2.2.2.2.1.2.2.2.2.2.1, hGJ.2.2.2.2.2.1.2.2.2.2.2.2.2.2⟩,
    ⟨hSU5.1.1, hSU5.1.2.1, hSU5.2.1.1, hSU5.2.1.2, hSU5.2.2.1.1, hSU5.2.2.1.2.1,
     hSU5.2.2.2.1.1, hSU5.2.2.2.1.2.1, hSU5.2.2.2.2.1.1, hSU5.2.2.2.2.1.2.1,
     hSO10D.1, hSO10D.2.1, hSO10.1.1, hSO10.1.2.1, hSO10.2.1.1, hSO10.2.2.1.1,
     hSO10.2.2.2.1, hSO10.2.2.2.2⟩,
    ⟨hPos.2.2.1, fun i => (hPos.2.2.2 i).1, hLEP.2.1.2.2.2.2.1, hLEP.2.1.2.2.2.2.2.1,
     hLEP.2.2.1.1, hLEP.2.2.1.2, hLEP.2.2.2.1.1, hLEP.2.2.2.2.1.2.1, hLEP.2.2.2.2.1.2.2,
     hLEP.2.2.2.2.2.2.1, hLEP.2.2.2.2.2.2.2.2, hZP.1.1, hZP.2.2.1.1⟩,
    ⟨hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1,
     hW.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2.1⟩⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
