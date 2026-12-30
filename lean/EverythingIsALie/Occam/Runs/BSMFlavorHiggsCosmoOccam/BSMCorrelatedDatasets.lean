/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Data.HEPDataColliderDatasets
import EverythingIsALie.Data.ExperimentalBenchmarks

/-!
# Published Correlated Higgs, Independent `B_s` Flavor, Cosmology Datasets, and One-Sided Limits

Certified rational `L D Lᵀ` correlated datasets, independent rare-flavor datasets, scalar
cosmological measurements, and hard one-sided experimental limits supporting the unified BSM
Occam audit, enforcing two strict statistical rules uniformly across every model:

1. **Strict Observable vs. Limit Discipline:** every one-sided exclusion bound (`|d_n|`,
   `|θ̄|`, KATRIN `m_β`, MEG II `BR(μ → eγ)`, LEP `m_{H⁺}`, BK18/PR4 `r`) stays strictly
   outside `χ²` and outside continuous `Obs N` tested-prediction counts (`0` tested predictions
   from satisfying a one-sided limit).
2. **Strict `.rawDirect` vs. `.modelInferred` Provenance Separation:**
   - **`.modelInferred` correlated & independent datasets:**
     - **ATLAS Run-2 5-Coupling LHC Higgs Fit `(κ_Z, κ_W, κ_b, κ_t, κ_τ)`** (`atlasRun2HiggsKappa5`):
       exact published central values, conservative symmetric upper-envelope uncertainties
       `σ_i = max(|σ_+|, |σ_-|)`, and exact published `5 × 5` correlation matrix from ATLAS
       Collaboration, *Nature* **607**, 52–59 (2022) (`arXiv:2207.00092`, INSPIRE `ins2104706`,
       HEPData `10.17182/hepdata.130266.v1/t5` "Figure 5 without `κ_c`" and `Aux Figure 17`).
     - **PDG 2024 / HFLAV `B_s⁰ → μ⁺μ⁻` and `ΔM_{B_s}`** (reusing `pdg2024BsToMuMu` and
       `pdg2024DeltaMBs` from `HEPDataColliderDatasets.lean`, combined explicitly as
       statistically independent measurements with quadrature SM theory errors, without any
       unsourced off-diagonal correlation).
     - Planck 2018 dark-matter relic density `Ω_DM h² = 0.1200 ± 0.0012` (`arXiv:1807.06209`,
       inferred under flat `ΛCDM`).
     - 2025 `P-ACT-LB` / ACT DR6 scalar tilt `n_s = 0.9743 ± 0.0034` (`arXiv:2503.14452`,
       inferred under flat `ΛCDM`).
   - **`.rawDirect` hard one-sided limits:**
     - Neutron EDM `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm` (90% CL, Abel et al., *Phys. Rev. Lett.* **124**,
       081803 (2020)).
     - KATRIN 2025 kinematic neutrino mass `m_β ≤ 0.45 eV` (90% CL, *Science* **388**, 180
       (2025), `arXiv:2406.13516`).
     - MEG II 2024 `BR(μ⁺ → e⁺γ) ≤ 3.1 × 10⁻¹³` (90% CL, *Eur. Phys. J. C* **84**, 216 (2024)).
     - LEP direct charged-Higgs mass bound `m_{H⁺} ≥ 80 GeV` (95% CL, ALEPH/DELPHI/L3/OPAL,
       *Eur. Phys. J. C* **73**, 2463 (2013)).
   - **`.modelInferred` hard one-sided limits:**
     - Strong-CP angle `|θ̄| ≤ 1.8 × 10⁻¹⁰` (matching `|d_n| / 10⁻¹⁶ = 1.8 × 10⁻²⁶ / 10⁻¹⁶`
       via the lattice/chiral QCD matrix element `|d_n| ≈ 10⁻¹⁶ |θ̄| e·cm`).
     - BICEP/Keck 2018 `r_{0.05} ≤ 0.036` (`arXiv:2110.00483`, `ΛCDM + r`) and BK18/PR4
       `r_{0.05} ≤ 0.032` (`arXiv:2112.07961`, `ΛCDM + r`).
-/

open Matrix
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam

/-! ## 1. Certified Exact `5 × 5` Published ATLAS Run-2 HEPData Higgs Dataset (`.modelInferred`) -/

/-- **ATLAS Run-2 Correlated 5-Coupling LHC Higgs Dataset `(κ_Z, κ_W, κ_b, κ_t, κ_τ)`:**
Exact published values from ATLAS Collaboration, *A detailed map of Higgs boson interactions by
the ATLAS experiment ten years after the discovery*, *Nature* **607**, 52–59 (2022)
(`arXiv:2207.00092`, INSPIRE `ins2104706`), HEPData `10.17182/hepdata.130266.v1/t5`
("Figure 5 without `κ_c`") and `Aux Figure 17` observed correlation matrix, using conservative
symmetric upper-envelope uncertainties `σ_i = max(|σ_+|, |σ_-|)`:
- `κ_Z = 0.99000 ± 0.06136` (published `+0.06136 / -0.05214`),
- `κ_W = 1.02060 ± 0.05172` (published `+0.05172 / -0.05087`),
- `κ_b = 0.89723 ± 0.11291` (published `+0.11291 / -0.10722`),
- `κ_t = 0.94819 ± 0.06915` (published `+0.06915 / -0.06506`),
- `κ_τ = 0.93606 ± 0.07386` (published `+0.07386 / -0.07079`),
with published correlations:
`ρ(Z, W) = +0.48`, `ρ(Z, b) = +0.41`, `ρ(Z, t) = -0.03`, `ρ(Z, τ) = +0.27`,
`ρ(W, b) = +0.66`, `ρ(W, t) = +0.21`, `ρ(W, τ) = +0.42`,
`ρ(b, t) = +0.55`, `ρ(b, τ) = +0.42`, `ρ(t, τ) = +0.16`. -/
def atlasRun2HiggsKappa5 : RatCovDataset 5 where
  label := "ATLAS Run-2 HEPData LHC Higgs Couplings (kappa_Z, kappa_W, kappa_b, kappa_t, kappa_tau)"
  mean := ![99000 / 100000, 102060 / 100000, 89723 / 100000, 94819 / 100000, 93606 / 100000]
  cov := !![
    588289 / 156250000, 2975193 / 1953125000, 355068077 / 125000000000,
      -3182283 / 25000000000, 76478337 / 62500000000;
    2975193 / 1953125000, 1671849 / 625000000, 481775679 / 125000000000,
      37552599 / 50000000000, 100276029 / 62500000000;
    355068077 / 125000000000, 481775679 / 125000000000, 127486681 / 10000000000,
      171769983 / 40000000000, 875650923 / 250000000000;
    -3182283 / 25000000000, 37552599 / 50000000000, 171769983 / 40000000000,
      1912689 / 400000000, 5107419 / 6250000000;
    76478337 / 62500000000, 100276029 / 62500000000, 875650923 / 250000000000,
      5107419 / 6250000000, 13638249 / 2500000000]
  factorL := !![
    1, 0, 0, 0, 0;
    7758 / 19175, 1, 0, 0, 0;
    462931 / 613600, 2179163 / 1658488, 1, 0, 0;
    -4149 / 122720, 1293105 / 3316976, 27067615 / 57217949, 1, 0;
    99711 / 306800, 446853 / 829244, 63719022 / 400525643, -2146253424 / 59229835505, 1]
  invL := !![
    1, 0, 0, 0, 0;
    -7758 / 19175, 1, 0, 0, 0;
    -2630803 / 11805664, -2179163 / 1658488, 1, 0, 0;
    129271315 / 435324656, 56686865 / 244621808, -27067615 / 57217949, 1, 0;
    -1197735918 / 19709016847, -7119886113 / 22150159742, -51130818462 / 290136257131,
      2146253424 / 59229835505, 1]
  diagD := ![588289 / 156250000, 804159369 / 390625000000,
    13567005105339 / 1924000000000000, 16382972500683 / 5675680000000000,
    3434916341335707 / 803007531250000000]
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
  tags := ![.custom "higgsKappaZ", .custom "higgsKappaW", .custom "higgsKappaB",
            .custom "higgsKappaT", .custom "higgsKappaTau"]
  provenance := fun _ =>
    .modelInferred
      "LHC Run-2 kappa-framework fit without kappa_c (no BSM Higgs decays, SM tensor structure)"
      "ATLAS Collaboration, Nature 607, 52-59 (2022) [arXiv:2207.00092, ins2104706], HEPData 10.17182/hepdata.130266.v1/t5 & Aux. Fig. 17"

/-! ## 2. Independent `B_s` Rare-Flavor `χ²` (Reusing `HEPDataColliderDatasets.lean`) -/

/-- Real-valued single-observable quadrature `χ²` for a `RareRadiativeDataset` (combining
experimental and SM theory uncertainties in quadrature). -/
noncomputable def rareDatasetChi2Real (R : RareRadiativeDataset) (pred : ℝ) : ℝ :=
  (pred - (R.expMean : ℝ)) ^ 2 / ((R.expSigma : ℝ) ^ 2 + (R.smTheorySigma : ℝ) ^ 2)

/-- Combined 2-dof `χ²` for `BR(B_s⁰ → μ⁺μ⁻)` and `ΔM_{B_s}` evaluated as **statistically
independent** published measurements (`pdg2024BsToMuMu` and `pdg2024DeltaMBs` from
`HEPDataColliderDatasets.lean`, both tagged `.modelInferred`), scaling the SM theory central
values by `(ratioBsMuMu, ratioDeltaMs)`. No unsourced off-diagonal correlation is assumed. -/
noncomputable def bsFlavorIndepChi2Real (ratioBsMuMu ratioDeltaMs : ℝ) : ℝ :=
  rareDatasetChi2Real pdg2024BsToMuMu (ratioBsMuMu * (pdg2024BsToMuMu.smTheoryMean : ℝ)) +
    rareDatasetChi2Real pdg2024DeltaMBs (ratioDeltaMs * (pdg2024DeltaMBs.smTheoryMean : ℝ))

/-! ## 3. Scalar Cosmological Measurements (`.modelInferred`) -/

/-- Exact rational scalar measurement with explicit provenance tag. -/
structure TaggedScalarDatum where
  label : String
  tag : ObservableTag
  mean : ℚ
  sigma : ℚ
  sigma_pos : 0 < sigma
  provenance : DataProvenance

/-- Exact rational 1-dof `χ²` for a scalar reading. -/
def TaggedScalarDatum.chi2 (D : TaggedScalarDatum) (pred : ℚ) : ℚ :=
  (pred - D.mean) ^ 2 / D.sigma ^ 2

/-- Planck 2018 dark-matter relic density `Ω_DM h² = 0.1200 ± 0.0012` (`.modelInferred` under
flat `ΛCDM`, Planck Collaboration VI, *Astron. Astrophys.* **641**, A6 (2020),
`arXiv:1807.06209`). -/
def planck2018RelicDensity : TaggedScalarDatum where
  label := "Planck 2018 Dark Matter Relic Density Omega_DM h^2"
  tag := .custom "omegaDMh2"
  mean := 1200 / 10000
  sigma := 12 / 10000
  sigma_pos := by norm_num
  provenance := .modelInferred "flat ΛCDM cosmological fit"
    "Planck Collaboration VI, A&A 641, A6 (2020), arXiv:1807.06209"

/-- 2025 `P-ACT-LB` / ACT DR6 scalar spectral index `n_s = 0.9743 ± 0.0034` (`.modelInferred`
under flat `ΛCDM`, ACT Collaboration, `arXiv:2503.14452`). -/
def actDR6SpectralIndex : TaggedScalarDatum where
  label := "2025 P-ACT-LB (ACT DR6 + Planck + DESI BAO) Scalar Tilt n_s"
  tag := .cmbNs
  mean := 9743 / 10000
  sigma := 34 / 10000
  sigma_pos := by norm_num
  provenance := .modelInferred "flat ΛCDM cosmological fit"
    "ACT Collaboration (P-ACT-LB), arXiv:2503.14452"

/-- Planck 2018 scalar spectral index `n_s = 0.9649 ± 0.0042` (`.modelInferred` under flat
`ΛCDM`, Planck Collaboration VI, `arXiv:1807.06209`). -/
def planck2018SpectralIndex : TaggedScalarDatum where
  label := "Planck 2018 Scalar Tilt n_s"
  tag := .cmbNs
  mean := 9649 / 10000
  sigma := 42 / 10000
  sigma_pos := by norm_num
  provenance := .modelInferred "flat ΛCDM cosmological fit"
    "Planck Collaboration VI, A&A 641, A6 (2020), arXiv:1807.06209"

/-! ## 4. Hard One-Sided Limits (`.rawDirect` vs. `.modelInferred`, strictly outside `χ²`) -/

/-- Direct neutron electric dipole moment 90% CL upper bound `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm`
(Abel et al., *Phys. Rev. Lett.* **124**, 081803 (2020), `.rawDirect`). -/
def nedm2020Limit : OneSidedLimit where
  label := "PSI nEDM 2020 |d_n| (e cm)"
  tag := .custom "neutronEDM_ecm"
  dir := .upper
  bound := 18 / (10 ^ 27 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .rawDirect "Abel et al. (nEDM Collaboration), Phys. Rev. Lett. 124 (2020) 081803"

/-- Strong-CP angle bound `|θ̄| ≤ 1.8 × 10⁻¹⁰` inferred from `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm` via the
chiral/lattice QCD matrix element `|d_n| ≈ 10⁻¹⁶ |θ̄| e·cm` (`1.8 × 10⁻²⁶ / 10⁻¹⁶ = 1.8 × 10⁻¹⁰`,
`.modelInferred`, one-sided limit outside `χ²`). -/
def strongCPThetaLimit : OneSidedLimit where
  label := "Strong-CP |theta_bar| upper limit (from |d_n| <= 1.8e-26 e cm / 1e-16 e cm)"
  tag := .custom "strongCPThetaBar"
  dir := .upper
  bound := 18 / (10 ^ 11 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .modelInferred "lattice/chiral QCD neutron EDM matrix element d_n(theta_bar) ~ 1e-16 theta_bar e cm"
    "Abel et al., Phys. Rev. Lett. 124 (2020) 081803; Dragos et al., Phys. Rev. C 103 (2021) 015202"

/-- KATRIN 2025 direct kinematic neutrino-mass 90% CL upper bound `m_β ≤ 0.45 eV`
(KATRIN Collaboration, *Science* **388**, 180 (2025), `arXiv:2406.13516`, `.rawDirect`). -/
def katrin2025NuMassLimit : OneSidedLimit where
  label := "KATRIN 2025 direct kinematic m_beta (eV)"
  tag := .custom "katrinMbetaEv"
  dir := .upper
  bound := 45 / 100
  confidenceLevel := "90% CL"
  provenance := .rawDirect "KATRIN Collaboration, Science 388 (2025) 180, arXiv:2406.13516"

/-- LEP combined direct charged-Higgs 95% CL lower bound `m_{H⁺} ≥ 80 GeV`
(ALEPH, DELPHI, L3, OPAL Collaborations, *Eur. Phys. J. C* **73**, 2463 (2013), `.rawDirect`). -/
def lepChargedHiggsLimit : OneSidedLimit where
  label := "LEP direct charged Higgs mass m_{H+} (GeV)"
  tag := .custom "chargedHiggsMassGeV"
  dir := .lower
  bound := 80
  confidenceLevel := "95% CL"
  provenance := .rawDirect "ALEPH, DELPHI, L3, OPAL, Eur. Phys. J. C 73 (2013) 2463"

/-- BICEP/Keck 2018 95% CL tensor-to-scalar upper limit `r_{0.05} ≤ 0.036` under `ΛCDM + r`
(BICEP/Keck Collaboration, *Phys. Rev. Lett.* **127**, 151301 (2021), `arXiv:2110.00483`,
`.modelInferred`). -/
def bk18TensorLimit : OneSidedLimit where
  label := "BICEP/Keck 2018 tensor-to-scalar ratio r_{0.05}"
  tag := .cmbR
  dir := .upper
  bound := 36 / 1000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "ΛCDM + r" "BICEP/Keck Collaboration, arXiv:2110.00483"

/-- Explicit list of `.rawDirect` hard one-sided limits enforced outside `χ²`. -/
def bsmRawDirectLimits : List OneSidedLimit :=
  [nedm2020Limit, katrin2025NuMassLimit, megII2024MuEGammaLimit, lepChargedHiggsLimit]

/-- Explicit list of `.modelInferred` hard one-sided limits enforced outside `χ²`. -/
def bsmModelInferredLimits : List OneSidedLimit :=
  [strongCPThetaLimit, bk18TensorLimit, bk18PR4TensorLimit]

/-! ## 5. Certification, SM Compatibility, Correlation Discrimination, and Provenance Checks -/

/-- Standard Model `(κ_Z, κ_W, κ_b, κ_t, κ_τ) = (1, 1, 1, 1, 1)` passes the exact published
`5 × 5` correlated ATLAS Run-2 HEPData 95% CL `χ²` test (`χ² ≈ 3.31 ≤ 11.07`). -/
theorem sm_passes_atlas_run2_higgs5 :
    atlasRun2HiggsKappa5.ratChi2Cov ![1, 1, 1, 1, 1] ≤ chi2CritOfDof 5 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [atlasRun2HiggsKappa5, chi2CritOfDof, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  norm_num

/-- Standard Model `(R_{B_s → μ⁺μ⁻} = 1, R_{ΔM_s} = 1)` passes the statistically independent
2-dof PDG 2024 / HFLAV `B_s` flavor 95% CL `χ²` test (`χ² ≈ 1.39 ≤ 5.99`). -/
theorem sm_passes_pdg2024_bs_flavor_indep :
    bsFlavorIndepChi2Real 1 1 ≤ (chi2CritOfDof 2 .alpha005 : ℝ) := by
  unfold bsFlavorIndepChi2Real rareDatasetChi2Real pdg2024BsToMuMu pdg2024DeltaMBs chi2CritOfDof
  norm_num

/-- **5×5 Published ATLAS Run-2 Off-Diagonal Correlation Discrimination:** shifting `κ_W` up
by `+0.11` and `κ_b` down by `-0.25` exploits the strong published correlation `ρ(W, b) = +0.66`:
the shifted point passes a naive diagonal-only 95% CL cut (`χ²_diag ≈ 9.43 < 11.07`), yet is
excluded well beyond `3σ` by the exact published `5 × 5` correlated covariance
(`χ²_cov ≈ 35.13 > 18.21`). -/
theorem atlas_higgs5_correlation_rejects_diagonal_passer :
    let y : Fin 5 → ℚ :=
      ![99000 / 100000, 102060 / 100000 + 11 / 100, 89723 / 100000 - 25 / 100,
        94819 / 100000, 93606 / 100000]
    atlasRun2HiggsKappa5.ratChi2Diag y < chi2CritOfDof 5 .alpha005 ∧
      chi2CritOfDof 5 .alpha3sigma < atlasRun2HiggsKappa5.ratChi2Cov y ∧
      (atlasRun2HiggsKappa5.ratChi2Cov y : ℝ) =
        atlasRun2HiggsKappa5.toCovMeasurement.chi2Cov (fun i => (y i : ℝ)) := by
  intro y
  refine ⟨?_, ?_, atlasRun2HiggsKappa5.ratChi2Cov_cast_eq_chi2Cov y⟩
  · simp [RatCovDataset.ratChi2Diag, atlasRun2HiggsKappa5, chi2CritOfDof, y, Fin.sum_univ_five]
    norm_num
  · rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [atlasRun2HiggsKappa5, chi2CritOfDof, y, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    norm_num

/-- **Strict Provenance & Certification Theorem for BSM Datasets and Limits:**
Verifies positive definiteness and exact inverse of the published `5 × 5` ATLAS Run-2 HEPData
covariance, SM 95% CL compatibility on both `atlasRun2HiggsKappa5` and independent PDG 2024
`B_s` flavor observables, strict `.rawDirect` vs. `.modelInferred` separation, and exact
`1.8 × 10⁻¹⁰ = 1.8 × 10⁻²⁶ / 10⁻¹⁶` consistency of `strongCPThetaLimit`. -/
theorem bsm_correlated_datasets_and_provenance_certified :
    atlasRun2HiggsKappa5.covReal.PosDef ∧
    atlasRun2HiggsKappa5.cov * atlasRun2HiggsKappa5.invCov = 1 ∧
    atlasRun2HiggsKappa5.ratChi2Cov ![1, 1, 1, 1, 1] ≤ chi2CritOfDof 5 .alpha005 ∧
    bsFlavorIndepChi2Real 1 1 ≤ (chi2CritOfDof 2 .alpha005 : ℝ) ∧
    (∀ i : Fin 5, (atlasRun2HiggsKappa5.provenance i).isModelInferred = true) ∧
    pdg2024BsToMuMu.expProvenance.isModelInferred = true ∧
    pdg2024DeltaMBs.expProvenance.isModelInferred = true ∧
    planck2018RelicDensity.provenance.isModelInferred = true ∧
    actDR6SpectralIndex.provenance.isModelInferred = true ∧
    planck2018SpectralIndex.provenance.isModelInferred = true ∧
    bsmRawDirectLimits.all (fun L => L.provenance.isDirectReading) = true ∧
    bsmModelInferredLimits.all (fun L => L.provenance.isModelInferred) = true ∧
    strongCPThetaLimit.bound = nedm2020Limit.bound * (10 ^ 16 : ℚ) ∧
    (nedm2020Limit.satisfiedByRat 0 = true ∧
      strongCPThetaLimit.satisfiedByRat 0 = true ∧
      katrin2025NuMassLimit.satisfiedByRat (1 / 100) = true ∧
      megII2024MuEGammaLimit.satisfiedByRat 0 = true ∧
      lepChargedHiggsLimit.satisfiedByRat 100 = true ∧
      lepChargedHiggsLimit.satisfiedByRat 70 = false ∧
      bk18TensorLimit.satisfiedByRat (12 / 3025) = true ∧
      bk18TensorLimit.satisfiedByRat (1 / 10) = false) := by
  refine ⟨atlasRun2HiggsKappa5.covReal_posDef, atlasRun2HiggsKappa5.cov_mul_invCov,
    sm_passes_atlas_run2_higgs5, sm_passes_pdg2024_bs_flavor_indep,
    fun i => by fin_cases i <;> decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by unfold strongCPThetaLimit nedm2020Limit; norm_num,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
