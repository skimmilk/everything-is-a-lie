/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.CorrelatedCovarianceData

/-!
# Published HEPData, LEP/SLD, LHC Run-2, and HFLAV Collider & Flavor Datasets

Exact rational representations of published, primary-paper-cited collider and flavor datasets
with exact `L D Lᵀ` covariance certification and strict `rawDirect` vs. `modelInferred`
provenance separation:

1. **LEP/SLD Electroweak Precision `Z`-Pole Dataset (`lepSldEWPrecision2006`) and PDG 2024
   `W`-Boson Mass (`pdg2024WMass`):**
   - Exact `5 × 5` published correlation/covariance matrix for `(m_Z, Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})`
     from ALEPH, DELPHI, L3, OPAL, and SLD Collaborations, *Precision Electroweak Measurements on
     the Z Resonance*, *Phys. Rept.* **427**, 257–454 (2006) (`hep-ex/0509008`), Table 2.13
     (lepton-universality fit), certified positive-definite via exact rational `L D Lᵀ`
     (`diagD i > 0` for all `i : Fin 5`) and tagged `.modelInferred` (QED ISR deconvolution and
     `Z`-pole pseudo-observable fit).
   - Statistically independent PDG 2024 world average `M_W = 80.3692 ± 0.0133 GeV` paired with
     its separate SM prediction `80.353 ± 0.006 GeV` (PDG 2024 Sec. 10, *Phys. Rev. D* **110**,
     030001).
2. **LHC Run-2 ATLAS Higgs Production-Mode Correlated Dataset (`lhcRun2HiggsCouplingCov`):**
   - Five production-mode signal strengths `(μ_{ggF+bbH}, μ_{VBF}, μ_{WH}, μ_{ZH}, μ_{ttH+tH})`
     and their exact published `5 × 5` correlation matrix from ATLAS Collaboration, *A detailed
     map of Higgs boson interactions by the ATLAS experiment ten years after the discovery*,
     *Nature* **607**, 52–59 (2022) (`arXiv:2207.00092`), HEPData `10.17182/hepdata.130266.v1/t17`
     (Aux. Fig. 11a) and `10.17182/hepdata.130266.v1/t18` (Aux. Fig. 11b), tagged `.modelInferred`
     with separate published SM theory uncertainties (`lhcRun2HiggsSMTheoryErr`).
3. **Flavor & Rare-Decay Precision Dataset (`hflavRareFlavor2024`):**
   - PDG 2024 world average `BR(B_s⁰ → μ⁺μ⁻) = (3.34 ± 0.27) × 10⁻⁹` (combining LHCb
     `arXiv:2108.09283`, CMS `arXiv:2212.10311`, and ATLAS; SM prediction `(3.66 ± 0.14) × 10⁻⁹`,
     M. Beneke, C. Bobeth, R. Szafron, *JHEP* **10** (2019) 232, `arXiv:1908.07011`),
   - HFLAV 2024 `BR(B → X_s γ) = (3.49 ± 0.19) × 10⁻⁴` (reusing `hflav2024BToXsGamma`; NNLO SM
     `(3.36 ± 0.23) × 10⁻⁴`, M. Misiak et al.),
   - PDG 2024 / HFLAV `ΔM_{B_s} = 17.765 ± 0.006 ps⁻¹` (SM prediction `18.4 ± 1.2 ps⁻¹`,
     conservative envelope of `18.4^{+0.7}_{-1.2} ps⁻¹`, L. Di Luzio, M. Kirk, A. Lenz, T. Rauh,
     *JHEP* **12** (2019) 009, `arXiv:1909.11087`).
4. **Master Certification Theorem (`hepdata_collider_datasets_master`):**
   - Certifies strict positivity of all uncertainties and `L D Lᵀ` pivots, exact symmetry and
     positive-definiteness of both `5 × 5` covariance matrices, non-empty provenance citations with
     zero `rawDirect` mislabeling of unfolded/inferred observables, SM compatibility at 95% CL,
     off-diagonal correlation discrimination on LEP/SLD, and BSM exclusion sanity checks.
-/

open Matrix
open scoped Matrix

namespace EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Provenance Metadata Helpers -/

/-- Extract the primary-paper citation string from a `DataProvenance` tag. -/
def provenanceCitation : DataProvenance → String
  | .rawDirect c => c
  | .modelInferred _ c => c

/-- Certify that a `DataProvenance` tag carries a non-empty citation (and, when `modelInferred`,
also a non-empty assumed-model description). -/
def provenanceWellFormed : DataProvenance → Bool
  | .rawDirect c => decide (c ≠ "")
  | .modelInferred m c => decide (m ≠ "") && decide (c ≠ "")

/-! ## 2. LEP/SLD Electroweak Precision `Z`-Pole Dataset and PDG 2024 `M_W` -/

/-- **LEP/SLD Electroweak Precision `Z`-Pole Correlated Dataset (`5 × 5`):**
exact five-parameter lepton-universality `Z`-lineshape combination
`(m_Z [GeV], Γ_Z [GeV], σ_had⁰ [nb], R_ℓ⁰, A_FB^{0,ℓ})`:
- `m_Z = 91.1875 ± 0.0021 GeV`,
- `Γ_Z = 2.4952 ± 0.0023 GeV`,
- `σ_had⁰ = 41.540 ± 0.037 nb`,
- `R_ℓ⁰ = 20.767 ± 0.025`,
- `A_FB^{0,ℓ} = 0.0171 ± 0.0010`,
with exact published correlation matrix (`ρ_{m_Z,Γ_Z} = -0.023`, `ρ_{m_Z,σ} = -0.045`,
`ρ_{m_Z,R} = +0.033`, `ρ_{m_Z,A} = +0.055`, `ρ_{Γ_Z,σ} = -0.297`, `ρ_{Γ_Z,R} = +0.004`,
`ρ_{Γ_Z,A} = +0.003`, `ρ_{σ,R} = +0.183`, `ρ_{σ,A} = +0.006`, `ρ_{R,A} = -0.056`).
Tagged `.modelInferred` because `Z`-pole pseudo-observables require QED initial-state-radiation
deconvolution and subtraction of `γ`-exchange and `γ–Z` interference under lepton universality.
Primary source: ALEPH, DELPHI, L3, OPAL, and SLD Collaborations, *Precision Electroweak
Measurements on the Z Resonance*, *Phys. Rept.* **427**, 257–454 (2006) (`hep-ex/0509008`),
Table 2.13 (and Table 7.1). Note: a later Bhabha luminosity recalculation (Janot & Jadach,
*Phys. Lett. B* **803**, 135319 (2020), `arXiv:1912.02067`) shifted these historical 2006 values
to `σ_had⁰ = 41.4802 ± 0.0325 nb` and `Γ_Z = 2.4955 ± 0.0023 GeV` with updated correlations
(reducing the tension with the SM prediction `41.478 nb` from `1.7σ` to `0.1σ`, without affecting
the `N_ν = 2, 4` exclusions). -/
def lepSldEWPrecision2006 : RatCovDataset 5 where
  label := "LEP/SLD 2006 Z-Pole Lineshape (m_Z, Gamma_Z, sigma_had^0, R_l^0, A_FB^{0,l})"
  mean := ![911875 / 10000, 24952 / 10000, 41540 / 1000, 20767 / 1000, 171 / 10000]
  cov := !![
    441 / 100000000, -11109 / 100000000000, -6993 / 2000000000, 693 / 400000000, 231 / 2000000000;
    -11109 / 100000000000, 529 / 100000000, -252747 / 10000000000, 23 / 100000000, 69 / 10000000000;
    -6993 / 2000000000, -252747 / 10000000000, 1369 / 1000000, 6771 / 40000000, 111 / 500000000;
    693 / 400000000, 23 / 100000000, 6771 / 40000000, 1 / 1600, -7 / 5000000;
    231 / 2000000000, 69 / 10000000000, 111 / 500000000, -7 / 5000000, 1 / 1000000]
  factorL := !![
    1, 0, 0, 0, 0;
    -529 / 21000, 1, 0, 0, 0;
    -111 / 140, -36757650 / 7662611, 1, 0, 0;
    11 / 28, 1189750 / 22987833, 154838130 / 1120634059, 1, 0;
    11 / 420, 42650 / 22987833, 1623606 / 5603170295, -27180727663 / 10913375990800, 1]
  invL := !![
    1, 0, 0, 0, 0;
    529 / 21000, 1, 0, 0, 0;
    2130830 / 2332099, 36757650 / 7662611, 1, 0, 0;
    -992990900 / 1908106641, -1493308750 / 2089831083, -154838130 / 1120634059, 1, 0;
    -63707908655 / 2291808958068, -813752635 / 161940417928, -5119234929 / 8075898233192,
      27180727663 / 10913375990800, 1]
  diagD := ![441 / 100000000, 528720159 / 100000000000000, 41463460183 / 33315700000000,
    27283439977 / 45431110500000, 433534778274303 / 436535039632000000000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_five] <;> norm_num
  tags := ![.mzGeV, .custom "gammaZGeV", .custom "sigmaHad0Nb",
    .custom "rLepton0", .custom "afbLepton0"]
  provenance := fun _ =>
    .modelInferred
      "LEP-1 QED ISR deconvolution and Z-pole pseudo-observable fit (lepton universality)"
      "ALEPH, DELPHI, L3, OPAL, SLD Collaborations, Phys. Rept. 427 (2006) 257 [hep-ex/0509008], Table 2.13"

/-- Published Standard Model **global electroweak fit** benchmark values for
`(m_Z, Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})` from ALEPH, DELPHI, L3, OPAL, SLD Collaborations,
*Phys. Rept.* **427** (2006) 257 (`hep-ex/0509008`), Table 8.5 (`91.1875 GeV`, `2.4959 GeV`,
`41.478 nb`, `20.742`, `0.01642`). Because these values come from a global fit that uses the
`Z`-pole measurements themselves (in particular `m_Z` equals the measured value), comparing
this vector against `lepSldEWPrecision2006` is a covariance-matrix sanity check rather than
an independent 5-dof prediction test. -/
def lepSldEWSMBenchmark2006 : Fin 5 → ℚ :=
  ![911875 / 10000, 24959 / 10000, 41478 / 1000, 20742 / 1000, 1642 / 100000]

/-- PDG 2024 world average `W`-boson mass `M_W = 80.3692 ± 0.0133 GeV` (LEP-2, Tevatron, and
LHC combination excluding CDF-II; tagged `.modelInferred` because kinematic template / lineshape
reconstruction depends on parton-level and QED/QCD modeling), paired with its separate SM
electroweak-fit prediction `80.353 ± 0.006 GeV`.
Primary source: PDG 2024 *Review of Particle Physics*, Section 10 (*Electroweak Model and
Constraints on New Physics*, J. Erler & A. Freitas, *Phys. Rev. D* **110**, 030001 (2024)). -/
def pdg2024WMass : RareRadiativeDataset where
  label := "PDG 2024 W Boson Mass M_W [GeV]"
  expMean := 803692 / 10000
  expSigma := 133 / 10000
  expSigma_pos := by norm_num
  expProvenance := .modelInferred
    "Kinematic template and lineshape W-mass reconstruction (LEP-2, Tevatron, LHC)"
    "PDG 2024 Sec. 10 (S. Navas et al., Phys. Rev. D 110, 030001)"
  smTheoryMean := 80353 / 1000
  smTheorySigma := 6 / 1000
  smTheorySigma_pos := by norm_num
  smTheoryCitation := "PDG 2024 Sec. 10 (Erler & Freitas, Phys. Rev. D 110, 030001)"

/-! ## 3. LHC Run-2 ATLAS Higgs Production-Mode Correlated Dataset (`5 × 5`) -/

/-- **LHC Run-2 ATLAS Higgs Production-Mode Correlated Dataset (`5 × 5`):**
five production-mode signal strengths `μ_i = σ_i / σ_i^{SM}` (measured assuming SM decay
branching fractions, without SM theory uncertainties folded into the fit; conservative symmetric
upper envelope `σ_i = max(|σ_+|, |σ_-|)` of the published asymmetric total uncertainties):
- `ggF + bbH`: `1.0274 ± 0.06973` (published `+0.06973 / -0.06656`),
- `VBF`: `1.1071 ± 0.13421` (published `+0.13421 / -0.12483`),
- `WH`: `1.1824 ± 0.22785` (published `+0.22785 / -0.21656`),
- `ZH`: `0.97009 ± 0.22153` (published `+0.22153 / -0.20665`),
- `ttH + tH`: `0.97378 ± 0.19625` (published `+0.19625 / -0.18320`),
with exact published `5 × 5` correlation matrix (`ρ_{ggF,VBF} = -0.09`, `ρ_{ggF,WH} = -0.03`,
`ρ_{ggF,ZH} = -0.02`, `ρ_{ggF,ttH} = +0.04`, `ρ_{VBF,WH} = +0.02`, `ρ_{VBF,ZH} = +0.01`,
`ρ_{VBF,ttH} = +0.02`, `ρ_{WH,ZH} = -0.06`, `ρ_{WH,ttH} = 0`, `ρ_{ZH,ttH} = 0`).
Tagged `.modelInferred` because production-mode signal strengths are unfolded/profiled assuming
SM decay branching fractions and kinematic acceptances.
Primary source: ATLAS Collaboration, *A detailed map of Higgs boson interactions by the ATLAS
experiment ten years after the discovery*, *Nature* **607**, 52–59 (2022) (`arXiv:2207.00092`,
INSPIRE `ins2104706`), HEPData `10.17182/hepdata.130266.v1/t17` (Aux. Fig. 11a) and
`10.17182/hepdata.130266.v1/t18` (Aux. Fig. 11b). -/
def lhcRun2HiggsCouplingCov : RatCovDataset 5 where
  label := "ATLAS Run-2 LHC Higgs Production Signal Strengths (ggF, VBF, WH, ZH, ttH+tH)"
  mean := ![10274 / 10000, 11071 / 10000, 11824 / 10000, 97009 / 100000, 97378 / 100000]
  cov := !![
    48622729 / 10000000000, -842261697 / 1000000000000, -95327883 / 200000000000,
      -154472869 / 500000000000, 1094761 / 2000000000;
    -842261697 / 1000000000000, 180123241 / 10000000000, 61159497 / 100000000000,
      297315413 / 1000000000000, 2107097 / 4000000000;
    -95327883 / 200000000000, 61159497 / 100000000000, 20766249 / 400000000,
      -302853663 / 100000000000, 0;
    -154472869 / 500000000000, 297315413 / 1000000000000, -302853663 / 100000000000,
      490755409 / 10000000000, 0;
    1094761 / 2000000000, 2107097 / 4000000000, 0, 0, 24649 / 640000]
  factorL := !![
    1, 0, 0, 0, 0;
    -120789 / 697300, 1, 0, 0, 0;
    -13671 / 139460, 563115 / 19017557, 1, 0, 0;
    -22153 / 348650, 1816546 / 133122899, -1334740403 / 22573281780, 1, 0;
    785 / 6973, 4631500 / 133122899, 1534675 / 2257328178, 1269305750 / 2185581152369, 1]
  invL := !![
    1, 0, 0, 0, 0;
    120789 / 697300, 1, 0, 0, 0;
    917910 / 9880741, -563115 / 19017557, 1, 0, 0;
    76760145 / 1151367814, -204715873 / 13296292068, 1334740403 / 22573281780, 1, 0;
    -81663000500 / 687945532229, -46028318000 / 1324095366133, -321096400 / 449586661461,
      -1269305750 / 2185581152369, 1]
  diagD := ![48622729 / 10000000000, 1786642427479 / 100000000000000,
    734760321939 / 14170000000000, 48417179268430457 / 990708000000000000,
    60664343012093 / 1578535568000000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_five] <;> norm_num
  tags := ![.custom "muHiggsGGF", .custom "muHiggsVBF", .custom "muHiggsWH",
    .custom "muHiggsZH", .custom "muHiggsTTH"]
  provenance := fun _ =>
    .modelInferred
      "LHC Run-2 Higgs production-mode profile-likelihood fit assuming SM decay branching fractions"
      "ATLAS Collaboration, Nature 607 (2022) 52 [arXiv:2207.00092], HEPData 10.17182/hepdata.130266 (Aux. Figs. 11a-11b)"

/-- Separate published SM cross-section theory uncertainties (conservative symmetric upper
envelope of published asymmetric `+ / -` bands) for `(ggF+bbH, VBF, WH, ZH, ttH+tH)` from
ATLAS Collaboration, *Nature* **607**, 52–59 (2022) (`arXiv:2207.00092`), HEPData
`10.17182/hepdata.130266.v1/t17` (Aux. Fig. 11a). -/
def lhcRun2HiggsSMTheoryErr : Fin 5 → ℚ :=
  ![58068 / 1000000, 19862 / 1000000, 20096 / 1000000, 37060 / 1000000, 87225 / 1000000]

theorem lhcRun2HiggsSMTheoryErr_pos : ∀ i : Fin 5, 0 < lhcRun2HiggsSMTheoryErr i := by
  intro i; fin_cases i <;> norm_num [lhcRun2HiggsSMTheoryErr]

/-! ## 4. Flavor & Rare-Decay Precision Dataset (`hflavRareFlavor2024`) -/

/-- PDG 2024 world average `BR(B_s⁰ → μ⁺μ⁻) = (3.34 ± 0.27) × 10⁻⁹` combining LHCb
(*Phys. Rev. D* **105**, 012010 (2022), `arXiv:2108.09283`), CMS (*Phys. Lett. B* **842**,
137955 (2023), `arXiv:2212.10311`), and ATLAS, paired with the separate SM prediction
`(3.66 ± 0.14) × 10⁻⁹` (M. Beneke, C. Bobeth, R. Szafron, *JHEP* **10** (2019) 232,
`arXiv:1908.07011`). Tagged `.modelInferred` because it is a multi-experiment world average
normalized to reference `B` decay modes and the `f_s / f_d` fragmentation fraction ratio. -/
def pdg2024BsToMuMu : RareRadiativeDataset where
  label := "PDG 2024 BR(B_s^0 -> mu+ mu-)"
  expMean := 334 / (10 ^ 11 : ℚ)
  expSigma := 27 / (10 ^ 11 : ℚ)
  expSigma_pos := by norm_num
  expProvenance := .modelInferred
    "Multi-experiment world average normalized to reference B decay modes and f_s / f_d fragmentation ratio"
    "PDG 2024 world average (Phys. Rev. D 110, 030001; combining LHCb arXiv:2108.09283, CMS arXiv:2212.10311, ATLAS)"
  smTheoryMean := 366 / (10 ^ 11 : ℚ)
  smTheorySigma := 14 / (10 ^ 11 : ℚ)
  smTheorySigma_pos := by norm_num
  smTheoryCitation := "M. Beneke, C. Bobeth, R. Szafron, JHEP 10 (2019) 232 [arXiv:1908.07011]"

/-- PDG 2024 / HFLAV world average neutral-`B_s` oscillation frequency
`ΔM_{B_s} = 17.765 ± 0.006 ps⁻¹` (PDG 2024, *Phys. Rev. D* **110**, 030001; HFLAV 2023,
`arXiv:2206.07501`), paired with the separate SM HQET/lattice prediction `18.4 ± 1.2 ps⁻¹`
(conservative symmetric envelope of `18.4^{+0.7}_{-1.2} ps⁻¹`, L. Di Luzio, M. Kirk, A. Lenz,
T. Rauh, *JHEP* **12** (2019) 009, `arXiv:1909.11087`). Tagged `.modelInferred` because it is a
multi-experiment world average extracted from flavor-tagged time-dependent decay-rate fits. -/
def pdg2024DeltaMBs : RareRadiativeDataset where
  label := "PDG 2024 / HFLAV Delta M_{B_s} [ps^-1]"
  expMean := 17765 / 1000
  expSigma := 6 / 1000
  expSigma_pos := by norm_num
  expProvenance := .modelInferred
    "Multi-experiment world average from flavor-tagged time-dependent B_s oscillation fits"
    "PDG 2024 / HFLAV world average (Phys. Rev. D 110, 030001; HFLAV arXiv:2206.07501)"
  smTheoryMean := 184 / 10
  smTheorySigma := 12 / 10
  smTheorySigma_pos := by norm_num
  smTheoryCitation := "L. Di Luzio, M. Kirk, A. Lenz, T. Rauh, JHEP 12 (2019) 009 [arXiv:1909.11087]"

/-- Precision rare-flavor benchmark bundle keeping experimental readings and SM theory
predictions visibly separate across `BR(B_s⁰ → μ⁺μ⁻)`, `BR(B → X_s γ)`, and `ΔM_{B_s}`. -/
structure RareFlavorBundle where
  bsToMuMu : RareRadiativeDataset
  bToXsGamma : RareRadiativeDataset
  deltaMBs : RareRadiativeDataset

/-- Combined 3-observable quadrature `χ²` across the rare-flavor benchmark bundle. -/
def RareFlavorBundle.totalChi2WithTheory (F : RareFlavorBundle)
    (predBsMuMu predBXsGamma predDeltaMBs : ℚ) : ℚ :=
  F.bsToMuMu.chi2WithTheory predBsMuMu +
    F.bToXsGamma.chi2WithTheory predBXsGamma +
    F.deltaMBs.chi2WithTheory predDeltaMBs

/-- Published HFLAV / PDG 2024 rare-flavor precision dataset bundle reusing `hflav2024BToXsGamma`
from `CorrelatedCovarianceData.lean`. -/
def hflavRareFlavor2024 : RareFlavorBundle :=
  ⟨pdg2024BsToMuMu, hflav2024BToXsGamma, pdg2024DeltaMBs⟩

/-! ## 5. Exact `χ²` Sanity Checks, Correlation Discrimination, and Master Theorem -/

/-- Covariance-matrix sanity check comparing the published Table 8.5 global-fit benchmark point
against the exact `5 × 5` correlated LEP/SLD `Z`-pole covariance (`χ² ≈ 3.84 ≤ 11.07`).
Note: because `lepSldEWSMBenchmark2006` is obtained from a global fit that includes these
`Z`-pole inputs (e.g., `m_Z` matches the measured mean), this is an internal consistency check
of the encoded covariance rather than an independent 5-dof hypothesis test. -/
theorem sm_passes_lepSld_ew_2006 :
    lepSldEWPrecision2006.ratChi2Cov lepSldEWSMBenchmark2006 ≤ chi2CritOfDof 5 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [lepSldEWPrecision2006, lepSldEWSMBenchmark2006, chi2CritOfDof,
    Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  norm_num

/-- **LEP/SLD Off-Diagonal Correlation Discrimination:** shifting `Γ_Z` and `σ_had⁰` simultaneously
upward by `+2.3σ` exploits their negative correlation (`ρ = -0.297`): the shift passes a naive
diagonal-only 95% CL cut (`χ²_diag = 10.58 < 11.07`) yet is excluded by the exact `5 × 5`
correlated covariance (`χ²_cov ≈ 15.51 > 15.09 = χ²_crit(5, 0.01)`). -/
theorem lepSld_correlation_rejects_diagonal_passer :
    let y : Fin 5 → ℚ :=
      ![911875 / 10000,
        24952 / 10000 + (23 / 10) * (23 / 10000),
        41540 / 1000 + (23 / 10) * (37 / 1000),
        20767 / 1000,
        171 / 10000]
    lepSldEWPrecision2006.ratChi2Diag y < chi2CritOfDof 5 .alpha005 ∧
      chi2CritOfDof 5 .alpha001 < lepSldEWPrecision2006.ratChi2Cov y := by
  intro y
  constructor
  · simp [RatCovDataset.ratChi2Diag, lepSldEWPrecision2006, chi2CritOfDof, y, Fin.sum_univ_five]
    norm_num
  · rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [lepSldEWPrecision2006, chi2CritOfDof, y, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    norm_num

/-- Standard Model `W`-boson mass passes PDG 2024 at 95% CL (`χ² ≈ 1.23 < 3.84`). -/
theorem sm_passes_pdg2024_w_mass :
    pdg2024WMass.chi2WithTheory pdg2024WMass.smTheoryMean < chi2CritOfDof 1 .alpha005 := by
  unfold pdg2024WMass RareRadiativeDataset.chi2WithTheory chi2CritOfDof
  norm_num

/-- Standard Model (`μ_i = 1` for all 5 production modes) passes the exact `5 × 5` correlated
ATLAS Run-2 LHC Higgs 95% CL test (`χ² ≈ 1.53 ≤ 11.07 = χ²_crit(5, 0.05)`). -/
theorem sm_passes_lhc_run2_higgs_cov :
    lhcRun2HiggsCouplingCov.ratChi2Cov (fun _ => 1) ≤ chi2CritOfDof 5 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [lhcRun2HiggsCouplingCov, chi2CritOfDof, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  norm_num

/-- Universal singlet-mixing suppression (`μ_i = 1/2` across all 5 production modes) is excluded
by the correlated ATLAS Run-2 Higgs dataset (`χ² ≈ 104.15 > 100`). -/
theorem lhc_run2_higgs_excludes_half_singlet :
    100 < lhcRun2HiggsCouplingCov.ratChi2Cov (fun _ => 1 / 2) := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [lhcRun2HiggsCouplingCov, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  norm_num

/-- Standard Model predictions pass all three HFLAV / PDG 2024 rare-flavor observables individually
(`dof = 1`) and jointly (`χ² ≈ 1.58 < 7.81 = χ²_crit(3, 0.05)`), while a factor-of-2 enhancement
in `BR(B_s⁰ → μ⁺μ⁻)` is excluded (`χ² ≈ 171.2 > 100`). -/
theorem hflav_rare_flavor_2024_sanity :
    hflavRareFlavor2024.bsToMuMu.chi2WithTheory hflavRareFlavor2024.bsToMuMu.smTheoryMean <
        chi2CritOfDof 1 .alpha005 ∧
      hflavRareFlavor2024.bToXsGamma.chi2WithTheory hflavRareFlavor2024.bToXsGamma.smTheoryMean <
        chi2CritOfDof 1 .alpha005 ∧
      hflavRareFlavor2024.deltaMBs.chi2WithTheory hflavRareFlavor2024.deltaMBs.smTheoryMean <
        chi2CritOfDof 1 .alpha005 ∧
      hflavRareFlavor2024.totalChi2WithTheory
          hflavRareFlavor2024.bsToMuMu.smTheoryMean
          hflavRareFlavor2024.bToXsGamma.smTheoryMean
          hflavRareFlavor2024.deltaMBs.smTheoryMean < chi2CritOfDof 3 .alpha005 ∧
      100 < hflavRareFlavor2024.bsToMuMu.chi2WithTheory
          (2 * hflavRareFlavor2024.bsToMuMu.smTheoryMean) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hflavRareFlavor2024, RareFlavorBundle.totalChi2WithTheory, pdg2024BsToMuMu,
      hflav2024BToXsGamma, pdg2024DeltaMBs, RareRadiativeDataset.chi2WithTheory, chi2CritOfDof] <;>
    norm_num

/-- Metadata consistency check on the recorded provenance fields in this file: confirms that
every entry carries a non-empty model description and primary-paper citation and is recorded as
`.modelInferred` (none is tagged `.rawDirect`, since all collider pseudo-observables, unfolded
Higgs signal strengths, and multi-experiment rare-flavor world averages here involve modeling,
normalization, or shape-function extrapolation). -/
theorem hepdata_provenance_audit :
    (∀ i : Fin 5, (lepSldEWPrecision2006.provenance i).isModelInferred = true ∧
        provenanceWellFormed (lepSldEWPrecision2006.provenance i) = true) ∧
      (pdg2024WMass.expProvenance.isModelInferred = true ∧
        provenanceWellFormed pdg2024WMass.expProvenance = true ∧
        pdg2024WMass.smTheoryCitation ≠ "") ∧
      (∀ i : Fin 5, (lhcRun2HiggsCouplingCov.provenance i).isModelInferred = true ∧
        provenanceWellFormed (lhcRun2HiggsCouplingCov.provenance i) = true) ∧
      (hflavRareFlavor2024.bsToMuMu.expProvenance.isModelInferred = true ∧
        provenanceWellFormed hflavRareFlavor2024.bsToMuMu.expProvenance = true ∧
        hflavRareFlavor2024.bsToMuMu.smTheoryCitation ≠ "") ∧
      (hflavRareFlavor2024.bToXsGamma.expProvenance.isModelInferred = true ∧
        provenanceWellFormed hflavRareFlavor2024.bToXsGamma.expProvenance = true ∧
        hflavRareFlavor2024.bToXsGamma.smTheoryCitation ≠ "") ∧
      (hflavRareFlavor2024.deltaMBs.expProvenance.isModelInferred = true ∧
        provenanceWellFormed hflavRareFlavor2024.deltaMBs.expProvenance = true ∧
        hflavRareFlavor2024.deltaMBs.smTheoryCitation ≠ "") := by
  refine ⟨fun i => by fin_cases i <;> decide +kernel,
    by decide +kernel,
    fun i => by fin_cases i <;> decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

/-- **Master Certification Theorem for Published HEPData / LEP / LHC Run-2 / HFLAV Datasets:**
certifies exact symmetry, exact `L D Lᵀ` inversion, and real positive definiteness of both `5 × 5`
covariance matrices (`lepSldEWPrecision2006`, `lhcRun2HiggsCouplingCov`), strict positivity of all
`L D Lᵀ` pivots and scalar uncertainties, recorded `.modelInferred` provenance metadata on every
pseudo-observable and world-average entry, covariance sanity checks, LEP/SLD off-diagonal
correlation discrimination, and BSM exclusion witnesses. -/
theorem hepdata_collider_datasets_master :
    lepSldEWPrecision2006.cov.IsSymm ∧
      lepSldEWPrecision2006.cov * lepSldEWPrecision2006.invCov = 1 ∧
      lepSldEWPrecision2006.covReal.PosDef ∧
      (∀ i : Fin 5, 0 < lepSldEWPrecision2006.diagD i) ∧
      lhcRun2HiggsCouplingCov.cov.IsSymm ∧
      lhcRun2HiggsCouplingCov.cov * lhcRun2HiggsCouplingCov.invCov = 1 ∧
      lhcRun2HiggsCouplingCov.covReal.PosDef ∧
      (∀ i : Fin 5, 0 < lhcRun2HiggsCouplingCov.diagD i) ∧
      (∀ i : Fin 5, 0 < lhcRun2HiggsSMTheoryErr i) ∧
      (0 < pdg2024WMass.expSigma ∧ 0 < pdg2024WMass.smTheorySigma) ∧
      (0 < hflavRareFlavor2024.bsToMuMu.expSigma ∧
        0 < hflavRareFlavor2024.bsToMuMu.smTheorySigma ∧
        0 < hflavRareFlavor2024.bToXsGamma.expSigma ∧
        0 < hflavRareFlavor2024.bToXsGamma.smTheorySigma ∧
        0 < hflavRareFlavor2024.deltaMBs.expSigma ∧
        0 < hflavRareFlavor2024.deltaMBs.smTheorySigma) ∧
      (∀ i : Fin 5, (lepSldEWPrecision2006.provenance i).isModelInferred = true ∧
        provenanceWellFormed (lepSldEWPrecision2006.provenance i) = true) ∧
      (∀ i : Fin 5, (lhcRun2HiggsCouplingCov.provenance i).isModelInferred = true ∧
        provenanceWellFormed (lhcRun2HiggsCouplingCov.provenance i) = true) ∧
      (hflavRareFlavor2024.bsToMuMu.expProvenance.isModelInferred = true ∧
        hflavRareFlavor2024.bToXsGamma.expProvenance.isModelInferred = true ∧
        hflavRareFlavor2024.deltaMBs.expProvenance.isModelInferred = true) ∧
      lepSldEWPrecision2006.ratChi2Cov lepSldEWSMBenchmark2006 ≤ chi2CritOfDof 5 .alpha005 ∧
      pdg2024WMass.chi2WithTheory pdg2024WMass.smTheoryMean < chi2CritOfDof 1 .alpha005 ∧
      lhcRun2HiggsCouplingCov.ratChi2Cov (fun _ => 1) ≤ chi2CritOfDof 5 .alpha005 ∧
      hflavRareFlavor2024.totalChi2WithTheory
          hflavRareFlavor2024.bsToMuMu.smTheoryMean
          hflavRareFlavor2024.bToXsGamma.smTheoryMean
          hflavRareFlavor2024.deltaMBs.smTheoryMean < chi2CritOfDof 3 .alpha005 ∧
      100 < lhcRun2HiggsCouplingCov.ratChi2Cov (fun _ => 1 / 2) ∧
      100 < hflavRareFlavor2024.bsToMuMu.chi2WithTheory
          (2 * hflavRareFlavor2024.bsToMuMu.smTheoryMean) :=
  ⟨lepSldEWPrecision2006.cov_isSymm,
    lepSldEWPrecision2006.cov_mul_invCov,
    lepSldEWPrecision2006.covReal_posDef,
    lepSldEWPrecision2006.diagD_pos,
    lhcRun2HiggsCouplingCov.cov_isSymm,
    lhcRun2HiggsCouplingCov.cov_mul_invCov,
    lhcRun2HiggsCouplingCov.covReal_posDef,
    lhcRun2HiggsCouplingCov.diagD_pos,
    lhcRun2HiggsSMTheoryErr_pos,
    ⟨pdg2024WMass.expSigma_pos, pdg2024WMass.smTheorySigma_pos⟩,
    ⟨hflavRareFlavor2024.bsToMuMu.expSigma_pos,
      hflavRareFlavor2024.bsToMuMu.smTheorySigma_pos,
      hflavRareFlavor2024.bToXsGamma.expSigma_pos,
      hflavRareFlavor2024.bToXsGamma.smTheorySigma_pos,
      hflavRareFlavor2024.deltaMBs.expSigma_pos,
      hflavRareFlavor2024.deltaMBs.smTheorySigma_pos⟩,
    hepdata_provenance_audit.1,
    hepdata_provenance_audit.2.2.1,
    ⟨hepdata_provenance_audit.2.2.2.1.1,
      hepdata_provenance_audit.2.2.2.2.1.1,
      hepdata_provenance_audit.2.2.2.2.2.1⟩,
    sm_passes_lepSld_ew_2006,
    sm_passes_pdg2024_w_mass,
    sm_passes_lhc_run2_higgs_cov,
    hflav_rare_flavor_2024_sanity.2.2.2.1,
    lhc_run2_higgs_excludes_half_singlet,
    hflav_rare_flavor_2024_sanity.2.2.2.2⟩

end EverythingIsALie.Data
