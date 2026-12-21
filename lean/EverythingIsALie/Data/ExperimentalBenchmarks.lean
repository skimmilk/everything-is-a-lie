/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Experimental & Projected Cosmological and Particle-Physics Benchmarks

Versioned experimental measurements (published 2018–2025 baselines) and prospective
2026–2045 sensitivity projections encoded as explicit rational inputs, kept separate
from mathematical theorems.

## Published Baselines
- **Planck 2018 + BK18:** Planck Collaboration VI (`arXiv:1807.06209`,
  `n_s = 0.9649 ± 0.0042`, `A_s = 2.1 × 10⁻⁹`) and BICEP/Keck 2018
  (`arXiv:2110.00483`, `r_{0.05} < 0.036` at 95% CL).
- **2025 `P-ACT-LB` + BK18/PR4 & ACT DR6:** ACT Collaboration (`arXiv:2503.14452`,
  `n_s = 0.9743 ± 0.0034`, `2σ` window `n_s ∈ [0.9675, 0.9811]`)
  and Tristram et al. (`arXiv:2112.07961`, `r_{0.05} < 0.032` at 95% CL).
- **Baryon Asymmetry & Cosmological Neutrino Mass Sum:** Planck 2018 VI
  (`arXiv:1807.06209`, conservative `η_B ≥ 5.8 × 10⁻¹⁰`, `Σm_ν < 0.120 eV`),
  DESI DR1 + CMB (`arXiv:2404.03002`, `Σm_ν < 0.072 eV`; conservative `≤ 0.082 eV`),
  and DESI DR2 + CMB (`arXiv:2503.14744`, `Σm_ν < 0.0642 eV` at 95% CL under flat ΛCDM).
- **Super-Kamiokande & PDG 2024 Electroweak Precision:**
  `τ(p → e⁺ π⁰) ≥ 2.4 × 10³⁴ yr` (Super-K, `arXiv:2010.16098`) and conservative
  oblique ceilings `|S|, |T| ≤ 0.25`, `|S - T| ≤ 0.20` (PDG 2024).

## Prospective Projections (2026–2045)
- **LiteBIRD (`arXiv:2202.02773`):** `r < 0.002` (95% CL).
- **CMB-S4 (`arXiv:1610.02743`, `arXiv:2008.12619`):** `r < 0.001` (95% CL).
- **Combined 2045 Cosmological Mass-Sum Benchmark:** `Σm_ν ≤ 0.064 eV`.
- **Hyper-Kamiokande (`arXiv:1805.04163`):** `τ_p ≥ 7.8 × 10³⁴ yr` (10 yr) and
  `1.3 × 10³⁵ yr` (20 yr).
- **FCC-ee (`arXiv:2505.00272`):** `|S|, |T| ≤ 0.02`, `|S - T| ≤ 0.015`.
-/

namespace EverythingIsALie.Data

noncomputable section

/-- Published or projected CMB scalar spectral index (`nsCentral ± nsSigma`),
95% CL tensor-to-scalar upper limit `rMax95`, and scalar amplitude `AsCentral`. -/
structure CMBDataset where
  label     : String
  nsCentral : ℝ
  nsSigma   : ℝ
  rMax95    : ℝ
  AsCentral : ℝ

/-- Planck 2018 (`arXiv:1807.06209`) + BICEP/Keck 2018 (`arXiv:2110.00483`). -/
def planck2018 : CMBDataset where
  label     := "Planck 2018 + BK18"
  nsCentral := 9649 / 10000
  nsSigma   := 42 / 10000
  rMax95    := 36 / 1000
  AsCentral := 21 / (10 ^ 10 : ℝ)

/-- 2025 Planck + ACT DR6 + Lensing + DESI BAO (`arXiv:2503.14452`) +
BK18/PR4 (`arXiv:2112.07961`). -/
def pactlb2025 : CMBDataset where
  label     := "2025 P-ACT-LB + BK18/PR4"
  nsCentral := 9743 / 10000
  nsSigma   := 34 / 10000
  rMax95    := 32 / 1000
  AsCentral := 21 / (10 ^ 10 : ℝ)

/-- LiteBIRD (`arXiv:2202.02773`) null B-mode projection (`r < 0.002`). -/
def litebirdCMB : CMBDataset :=
  { pactlb2025 with
    label  := "LiteBIRD Null Projection (r < 0.002)"
    rMax95 := 2 / 1000 }

/-- CMB-S4 (`arXiv:1610.02743`, `arXiv:2008.12619`) null B-mode projection (`r < 0.001`). -/
def cmbs4CMB : CMBDataset :=
  { pactlb2025 with
    label   := "CMB-S4 Null Projection (r < 0.001)"
    nsSigma := 20 / 10000
    rMax95  := 1 / 1000 }

/-- Planck 2018 scalar tilt box `n_s ∈ [0.955, 0.975]`, `A_s > 0`, and BICEP/Keck `r < 0.036`
on `(A_s, n_s, r) : Fin (2 + 1) → ℝ`. -/
def InPlanck2018Box (y : Fin (2 + 1) → ℝ) : Prop :=
  0 < y 0 ∧ (955 / 1000 : ℝ) ≤ y 1 ∧ y 1 ≤ 975 / 1000 ∧ y 2 < 36 / 1000

/-- `P-ACT-LB` (`arXiv:2503.14452`) `2σ` window `n_s ∈ [0.9675, 0.9811]`
(`0.9743 ± 0.0034` at `1σ`) on `(A_s, n_s, r) : Fin (2 + 1) → ℝ`. -/
def InACTDR6SpectralBox (y : Fin (2 + 1) → ℝ) : Prop :=
  (9675 / 10000 : ℝ) ≤ y 1 ∧ y 1 ≤ 9811 / 10000

/-- Cosmological baryon-asymmetry floor and neutrino mass-sum ceiling. -/
structure CosmicBudgetBenchmark where
  label          : String
  etaB_lo        : ℝ
  sumNuMassEv_hi : ℝ

/-- Published 2025 cosmic budget baseline (`η_B ≥ 5.8 × 10⁻¹⁰`, `Σm_ν ≤ 0.082 eV`). -/
def observedBudget2025 : CosmicBudgetBenchmark where
  label          := "2025 Observed Cosmic Budget"
  etaB_lo        := 58 / (10 ^ 11 : ℝ)
  sumNuMassEv_hi := 82 / 1000

/-- Prospective 2045 null cosmic-budget neutrino mass-sum benchmark (`Σm_ν ≤ 0.064 eV`). -/
def budget2045Null : CosmicBudgetBenchmark :=
  { observedBudget2025 with
    label          := "Combined 2045 Null Budget (Σm_ν ≤ 0.064 eV)"
    sumNuMassEv_hi := 64 / 1000 }

/-- Published 2025 **DESI DR2 + CMB** (`arXiv:2503.14744`) 95% CL upper bound `Σm_ν < 0.0642 eV`
under flat ΛCDM (cosmological-model dependent). -/
def desiDR2MassSumBoundEv : ℝ := 642 / 10000

/-- Proton-decay lifetime floor and electroweak oblique-parameter ceilings. -/
structure ParticlePrecisionBounds where
  label               : String
  protonLifetimeMinYr : ℝ
  obliqueSMax         : ℝ
  obliqueTMax         : ℝ
  obliqueSTDiffMax    : ℝ

/-- Published 2025 Super-Kamiokande (`arXiv:2010.16098`) and PDG 2024 EW precision bounds. -/
def particlePrecision2025 : ParticlePrecisionBounds where
  label               := "2025 Super-K + PDG 2024 Precision Bounds"
  protonLifetimeMinYr := 24 * (10 ^ 33 : ℝ)
  obliqueSMax         := 25 / 100
  obliqueTMax         := 25 / 100
  obliqueSTDiffMax    := 20 / 100

/-- Hyper-Kamiokande 10-year 90% CL projection (`arXiv:1805.04163`, `τ_p ≥ 7.8 × 10³⁴ yr`). -/
def hyperK10yrParticle : ParticlePrecisionBounds :=
  { particlePrecision2025 with
    label               := "Hyper-Kamiokande 10-yr Projection (τ_p ≥ 7.8 × 10³⁴ yr)"
    protonLifetimeMinYr := 78 * (10 ^ 33 : ℝ) }

/-- Hyper-Kamiokande 20-year 90% CL projection (`arXiv:1805.04163`, `τ_p ≥ 1.3 × 10³⁵ yr`). -/
def hyperK20yrParticle : ParticlePrecisionBounds :=
  { particlePrecision2025 with
    label               := "Hyper-Kamiokande 20-yr Projection (τ_p ≥ 1.3 × 10³⁵ yr)"
    protonLifetimeMinYr := 13 * (10 ^ 34 : ℝ) }

/-- FCC-ee Tera-Z & ZH precision projection (`arXiv:2505.00272`, `|S|,|T| ≤ 0.02`,
`|S - T| ≤ 0.015`). -/
def fccEeParticle : ParticlePrecisionBounds :=
  { particlePrecision2025 with
    label            := "FCC-ee Precision EW Projection (|S|,|T| ≤ 0.02)"
    obliqueSMax      := 2 / 100
    obliqueTMax      := 2 / 100
    obliqueSTDiffMax := 15 / 1000 }

/-- Sanity check on positivity and strict tightening of prospective benchmarks
relative to published 2018–2025 baselines. -/
theorem experimental_benchmarks_positivity_and_ordering :
    0 < cmbs4CMB.rMax95 ∧
    cmbs4CMB.rMax95 < litebirdCMB.rMax95 ∧
    litebirdCMB.rMax95 < pactlb2025.rMax95 ∧
    pactlb2025.rMax95 < planck2018.rMax95 ∧
    0 < observedBudget2025.etaB_lo ∧
    0 < budget2045Null.sumNuMassEv_hi ∧
    budget2045Null.sumNuMassEv_hi < desiDR2MassSumBoundEv ∧
    desiDR2MassSumBoundEv < observedBudget2025.sumNuMassEv_hi ∧
    0 < particlePrecision2025.protonLifetimeMinYr ∧
    particlePrecision2025.protonLifetimeMinYr < hyperK10yrParticle.protonLifetimeMinYr ∧
    hyperK10yrParticle.protonLifetimeMinYr < hyperK20yrParticle.protonLifetimeMinYr ∧
    0 < fccEeParticle.obliqueSMax ∧
    fccEeParticle.obliqueSMax < particlePrecision2025.obliqueSMax := by
  unfold cmbs4CMB litebirdCMB pactlb2025 planck2018 observedBudget2025 budget2045Null
    desiDR2MassSumBoundEv particlePrecision2025 hyperK10yrParticle hyperK20yrParticle fccEeParticle
  norm_num

end
end EverythingIsALie.Data
