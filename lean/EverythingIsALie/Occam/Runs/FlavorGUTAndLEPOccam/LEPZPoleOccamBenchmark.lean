/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.HEPDataColliderDatasets
import EverythingIsALie.Occam.Runs.Unified360Occam.U1XFullMatrixOblique

/-!
# Published LEP/SLD `Z`-Pole Correlated Covariance Benchmark (Janot & Jadach 2020)

Encodes the luminosity-recalibrated `5 × 5` LEP `Z`-pole lineshape and leptonic asymmetry
dataset from P. Janot & S. Jadach, *Improved Bhabha cross section at LEP and the number of light
neutrino species*, *Phys. Lett. B* **803** (2020) 135319 (`arXiv:1912.02067`, Appendix B,
lepton-universality combination) and compares it directly against the historical 2006 dataset
already formalized in `Data/HEPDataColliderDatasets.lean` (`lepSldEWPrecision2006`, reused
without duplication):

1. **Exact Rational `L D Lᵀ` Positive-Definiteness & Honest Provenance (`lepJanotJadach2020`):**
   - `m_Z = 91.1875 ± 0.0021 GeV`, `Γ_Z = 2.4955 ± 0.0023 GeV`,
     `σ_had⁰ = 41.4802 ± 0.0325 nb`, `R_ℓ⁰ = 20.7666 ± 0.0247`, `A_FB^{0,ℓ} = 0.0171 ± 0.0010`,
     with exact published `5 × 5` correlation matrix (`ρ_{Γ_Z,σ} = -0.3248`, `ρ_{σ,R} = +0.1960`).
   - All five coordinates are tagged `.modelInferred` (QED ISR deconvolution, Bhabha luminosity
     recalibration, and `Z`-pole pseudo-observable extraction under lepton universality).
2. **Honest `dof = 4` Accounting & Historical 2006 Comparison:**
   - When `m_Z = 91.1875 GeV` is fixed as an input, `(y - μ)₀ = 0`, so the full `5 × 5` quadratic
     form evaluates the exact conditional `4`-dof test on `(Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ}) | m_Z`
     (`χ²_crit(4, α = 0.05) = 9.49`, NOT `5` dof; and when SM parameters come from a global fit
     containing these data, the check is a consistency benchmark rather than an independent 5-dof
     test).
   - Recalibration drops SM PDG 2024 `χ²_cov` from `5.11` (`σ_had⁰` pull `-1.57σ` on 2006
     `lepSldEWPrecision2006`) to `2.82` (`σ_had⁰` pull `+0.06σ` on `lepJanotJadach2020`, `≪ 9.49`).
3. **Single Joint Correlated `χ²` Test (`α = 0.05`, `dof = 4`, `χ²_crit = 9.49`) & Non-Ranking:**
   - `SM_3` (`N_ν = 3`) passes cleanly (`χ²_cov ≈ 2.82 < 9.49`, `2.71` for Janot–Jadach SM fit).
   - Excludes `N_ν = 2` (`χ²_cov > 37000`), `N_ν = 4` (`χ²_cov > 25000`), chiral/split 4th
     generation (`(S, T) = (2/3, 0)` `χ² > 47`; `(2/3, 1/2)` `χ² > 20`), custodial violation
     (`(0, 1/2)` `χ² > 30`), anti-correlated `(1/4, -1/4)` (`χ² > 40`), and large `U(1)_X`
     `Z–Z'` mixing (`q_H = 0, M_Φ = 300 GeV, ε = 0.35`: `χ² > 23`; `q_H = 1/2, g_X = 0.4,
     M_Φ = 500 GeV`: `χ² > 232`).
   - Off-diagonal correlation witness: passes `χ²_diag = 9 < 9.49` yet fails `χ²_cov > 14.6 > 9.49`.
   - **Non-ranking:** every model reducing to the SM at the `Z` pole receives identical `χ²_cov`,
     so the `Z`-pole test does NOT rank decoupling survivors against `SM_3`; output-side
     `Parameters.params` (`0 < 1 < 2` on `Obs 4` at fixed EW inputs, and `3 < 4..8` on `Obs 9`)
     separates them.
-/

open Matrix MeasureTheory Set
open scoped Matrix Topology
open EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters
open EverythingIsALie.Translators.U1X

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-! ## 1. Corrected Janot & Jadach (2020) `5 × 5` LEP `Z`-Pole Dataset (`arXiv:1912.02067`) -/

/-- **Janot & Jadach (2020) Luminosity-Recalibrated LEP `Z`-Pole Dataset (`5 × 5`):**
exact five-observable lepton-universality combination `(m_Z [GeV], Γ_Z [GeV], σ_had⁰ [nb],
R_ℓ⁰, A_FB^{0,ℓ})` from P. Janot & S. Jadach, *Phys. Lett. B* **803** (2020) 135319
(`arXiv:1912.02067`, Appendix B, LEP Combination assuming lepton universality):
- `m_Z = 91.1875 ± 0.0021 GeV`,
- `Γ_Z = 2.4955 ± 0.0023 GeV`,
- `σ_had⁰ = 41.4802 ± 0.0325 nb`,
- `R_ℓ⁰ = 20.7666 ± 0.0247`,
- `A_FB^{0,ℓ} = 0.0171 ± 0.0010`,
with exact published `5 × 5` correlations (`ρ_{01} = -0.0228`, `ρ_{02} = -0.0521`,
`ρ_{03} = +0.0332`, `ρ_{04} = +0.0549`, `ρ_{12} = -0.3248`, `ρ_{13} = +0.0037`,
`ρ_{14} = +0.0033`, `ρ_{23} = +0.1960`, `ρ_{24} = +0.0069`, `ρ_{34} = -0.0560`).
All five observables are tagged `.modelInferred`. -/
def lepJanotJadach2020 : RatCovDataset 5 where
  label := "Janot & Jadach (2020) LEP Z-Pole Lineshape (m_Z, Gamma_Z, sigma_had^0, R_l^0, A_FB^{0,l})"
  mean := ![911875 / 10000, 24955 / 10000, 414802 / 10000, 207666 / 10000, 171 / 10000]
  cov := !![
    441 / 100000000, -27531 / 250000000000, -142233 / 40000000000, 430521 / 250000000000, 11529 / 100000000000;
    -27531 / 250000000000, 529 / 100000000, -60697 / 2500000000, 210197 / 1000000000000, 759 / 100000000000;
    -142233 / 40000000000, -60697 / 2500000000, 169 / 160000, 157339 / 1000000000, 897 / 4000000000;
    430521 / 250000000000, 210197 / 1000000000000, 157339 / 1000000000, 61009 / 100000000, -1729 / 1250000000;
    11529 / 100000000000, 759 / 100000000000, 897 / 4000000000, -1729 / 1250000000, 1 / 1000000]
  factorL := !![
    1, 0, 0, 0, 0;
    -437 / 17500, 1, 0, 0, 0;
    -6773 / 8400, -2648651525 / 574701092, 1, 0, 0;
    20501 / 52500, 6880432 / 143675273, 945629273839 / 5565619144700, 1, 0;
    183 / 7000, 568965 / 287350546, 2809755441 / 7235304888110, -5374774363376950 / 2099120662336295247, 1]
  invL := !![
    1, 0, 0, 0, 0;
    437 / 17500, 1, 0, 0, 0;
    120870425 / 131181771, 2648651525 / 574701092, 1, 0, 0;
    -213591205087 / 389593340129, -17018881492093 / 20481478452496, -945629273839 / 5565619144700, 1, 0;
    -1662955469723690 / 59489249539895007, -1152735197955080 / 195464677059655023,
      -454835627722894 / 552400174299025065, 5374774363376950 / 2099120662336295247, 1]
  diagD := ![441 / 100000000, 3304531279 / 625000000000000, 9405896354543 / 9994801600000000,
    518482803597064926009 / 890499063152000000000000, 1687805404286554349 / 1699692843997000200000000]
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
      "LEP-1 QED ISR deconvolution, Bhabha luminosity recalibration, and Z-pole pseudo-observable fit (lepton universality)"
      "P. Janot & S. Jadach, Phys. Lett. B 803 (2020) 135319 [arXiv:1912.02067], Appendix B"

/-- Certifies exact symmetry, exact inversion, real positive definiteness, and honest
`.modelInferred` provenance across all 5 coordinates of `lepJanotJadach2020`. -/
theorem lepJanotJadach2020_certified_posDef_and_provenance :
    lepJanotJadach2020.cov.IsSymm ∧
    lepJanotJadach2020.cov * lepJanotJadach2020.invCov = 1 ∧
    lepJanotJadach2020.covReal.PosDef ∧
    (∀ i : Fin 5, (lepJanotJadach2020.provenance i).isModelInferred = true ∧
      (lepJanotJadach2020.provenance i).isDirectReading = false ∧
      provenanceWellFormed (lepJanotJadach2020.provenance i) = true) :=
  ⟨lepJanotJadach2020.cov_isSymm, lepJanotJadach2020.cov_mul_invCov,
   lepJanotJadach2020.covReal_posDef,
   fun i => by fin_cases i <;> decide +kernel⟩

/-! ## 2. Exact `dof = 4` Accounting, `SM_3` vs. `N_ν`, Oblique `(S, T)`, and `U(1)_X` Mixing -/

/-- Degrees of freedom for the conditional `Z`-pole test `(Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ}) | m_Z`
when `m_Z = 91.1875 GeV` is fixed as an input parameter (`4`, NOT `5`, with `α = 0.05` critical
threshold `chi2CritOfDof 4 .alpha005 = 9.49`). -/
def zPoleFixedMZDof : ℕ := 4

/-- Standard Model `Z`-pole predictions with `m_Z = 91.1875 GeV` fixed as input:
- `sm3ZPolePDG2024`: PDG 2024 Sec. 10 (Table 10.5) SM fit values `(2.4941 GeV, 41.482 nb, 20.736, 0.01622)`;
- `sm3ZPoleJJ2020`: Janot–Jadach (2020) reference SM values `(2.4943 GeV, 41.478 nb, 20.736, 0.01622)`.
Note: because these SM predictions come from global electroweak fits that incorporate LEP/SLD
data, comparing them to `lepJanotJadach2020` at `dof = 4` is a precision consistency benchmark
rather than an out-of-sample 5-dof test. -/
def sm3ZPolePDG2024 : Fin 5 → ℚ :=
  ![911875 / 10000, 24941 / 10000, 41482 / 1000, 20736 / 1000, 1622 / 100000]

def sm3ZPoleJJ2020 : Fin 5 → ℚ :=
  ![911875 / 10000, 24943 / 10000, 41478 / 1000, 20736 / 1000, 1622 / 100000]

/-- SM partial width per light active neutrino species `Γ_ν = 0.16717 GeV` (PDG 2024 Sec. 10 /
`hep-ex/0509008`). -/
def smGammaNuGeV : ℚ := 16717 / 100000

/-- Exact `Z`-pole prediction as a function of the number of light active neutrino species `N_ν`
(leaving `m_Z`, `R_ℓ⁰`, `A_FB^{0,ℓ}` unchanged, shifting `Γ_Z → Γ_Z + (N_ν - 3) Γ_ν`, and
rescaling `σ_had⁰ → σ_had⁰ · (Γ_Z^{SM} / Γ_Z(N_ν))²`). -/
def zPolePredOfNnu (nNu : ℚ) : Fin 5 → ℚ :=
  let gZ := sm3ZPolePDG2024 1 + (nNu - 3) * smGammaNuGeV
  let sigHad := sm3ZPolePDG2024 2 * (sm3ZPolePDG2024 1 / gZ) ^ 2
  ![sm3ZPolePDG2024 0, gZ, sigHad, sm3ZPolePDG2024 3, sm3ZPolePDG2024 4]

/-- Linearized Peskin–Takeuchi / Burgess et al. (1994) oblique `(S, T)` shifts on
`(m_Z, Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})` at fixed `(α_em, G_F, m_Z)` derived from
`δρ = α T` and `δs²_W = (α / (c²_W - s²_W)) (S / 4 - s²_W c²_W T)`:
`δΓ_Z = (-0.0096 S + 0.0263 T) GeV`, `δσ_had⁰ = (+0.015 S - 0.011 T) nb`,
`δR_ℓ⁰ = -0.064 S + 0.045 T`, `δA_FB^{0,ℓ} = -0.0063 S + 0.0045 T`. -/
def zPolePredOfObliqueST (S T : ℚ) : Fin 5 → ℚ :=
  ![sm3ZPolePDG2024 0,
    sm3ZPolePDG2024 1 - (96 / 10000) * S + (263 / 10000) * T,
    sm3ZPolePDG2024 2 + (15 / 1000) * S - (11 / 1000) * T,
    sm3ZPolePDG2024 3 - (64 / 1000) * S + (45 / 1000) * T,
    sm3ZPolePDG2024 4 - (63 / 10000) * S + (45 / 10000) * T]

theorem zPolePred_reduces_to_sm3 :
    zPolePredOfNnu 3 = sm3ZPolePDG2024 ∧ zPolePredOfObliqueST 0 0 = sm3ZPolePDG2024 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [zPolePredOfNnu, zPolePredOfObliqueST, sm3ZPolePDG2024]

/-- Rational oblique `(ΔS, ΔT)` benchmarks extracted from the exact full-matrix `U(1)_X`
formulas (`deltaSFullMatrix`, `deltaTFullMatrix` in `U1XFullMatrixOblique.lean`):
1. Decoupled / zero-mixing limit (`q_H = 0, M_Φ = 300 GeV, ε = 0`): `(0, 0)`;
2. Large kinetic mixing (`q_H = 0, M_Φ = 300 GeV, ε = 0.35`): `(-1.146, -0.396)`;
3. Higgs-charged tree-level `Z–Z'` mass mixing (`q_H = 1/2, g_X = 0.4, M_Φ = 500 GeV, ε = 0`):
   `(-0.032, +1.248)`. -/
def zPolePredU1XDecoupled : Fin 5 → ℚ := zPolePredOfObliqueST 0 0
def zPolePredU1XKinMix035 : Fin 5 → ℚ := zPolePredOfObliqueST (-1146 / 1000) (-396 / 1000)
def zPolePredU1XHiggsMix : Fin 5 → ℚ := zPolePredOfObliqueST (-32 / 1000) (1248 / 1000)

/-- Off-diagonal correlation discrimination witness on `lepJanotJadach2020`:
shifts `Γ_Z` by `+2σ`, `σ_had⁰` by `+2σ`, and `R_ℓ⁰` by `-1σ` (same-sign shift on the
negatively correlated pair `(Γ_Z, σ_had⁰)` with `ρ = -0.3248` and opposite sign on
`(σ_had⁰, R_ℓ⁰)` with `ρ = +0.1960`). -/
def zPoleCorrDiscWitness : Fin 5 → ℚ :=
  ![911875 / 10000,
    24955 / 10000 + 2 * (23 / 10000),
    414802 / 10000 + 2 * (325 / 10000),
    207666 / 10000 - (247 / 10000),
    171 / 10000]

/-- Exact rational whitened `χ²` evaluator `∑_k D_k⁻¹ (L⁻¹ (y - μ))_k²` matching
`RatCovDataset.ratChi2Cov` identically for fast kernel verification. -/
def fastChi2Cov (D : RatCovDataset 5) (y : Fin 5 → ℚ) : ℚ :=
  ∑ k : Fin 5, (D.diagD k)⁻¹ * (D.invL.mulVec (y - D.mean) k) ^ 2

theorem fastChi2Cov_eq_ratChi2Cov (D : RatCovDataset 5) (y : Fin 5 → ℚ) :
    fastChi2Cov D y = D.ratChi2Cov y :=
  (D.ratChi2Cov_eq_sum_invL y).symm

/-- **Joint Correlated LEP/SLD `Z`-Pole `χ²` Benchmark Theorem (`α = 0.05`, `dof = 4`, `χ²_crit = 9.49`):**
1. **Janot–Jadach (2020) Luminosity Improvement vs. Historical 2006 (`lepSldEWPrecision2006`):**
   `SM_3` (PDG 2024) drops from `χ²_cov ∈ (5.10, 5.12)` (`σ_had⁰` pull `-1.57σ`) on 2006
   `lepSldEWPrecision2006` to `χ²_cov ∈ (2.82, 2.83) < 9.49` (`σ_had⁰` pull `+0.06σ`) on
   `lepJanotJadach2020`; Janot–Jadach SM reference gives `χ²_cov ∈ (2.71, 2.72) < 9.49`.
2. **Sharp Exclusion of Non-SM Neutrino Species (`N_ν ≠ 3`):**
   `N_ν = 2` gives `χ²_cov > 37000 ≫ 9.49`; `N_ν = 4` gives `χ²_cov > 25000 ≫ 9.49`.
3. **Sharp Exclusion of Large Oblique `(S, T)` & Non-Decoupled `U(1)_X` `Z–Z'` Mixing:**
   chiral 4th gen `(2/3, 0)` gives `χ²_cov > 47 > 9.49`; split 4th gen `(2/3, 1/2)` gives
   `χ²_cov > 20 > 9.49`; custodial violation `(0, 1/2)` gives `χ²_cov > 30 > 9.49`;
   anti-correlated `(1/4, -1/4)` gives `χ²_cov > 40 > 9.49`; large `U(1)_X` kinetic mixing
   (`ε = 0.35, M_Φ = 300 GeV`) gives `χ²_cov > 23 > 9.49`; Higgs-charged `U(1)_X` mixing
   gives `χ²_cov > 232 > 9.49`; while decoupled `U(1)_X` (`ε = 0`) reproduces `SM_3` identically.
4. **Off-Diagonal Correlation Discrimination:** `zPoleCorrDiscWitness` passes diagonal-only
   `χ²_diag = 9 < 9.49`, yet is excluded by the true correlated covariance `χ²_cov > 14.6 > 9.49`. -/
theorem lep_zpole_correlated_chi2_benchmark_certified :
    let crit4 := chi2CritOfDof zPoleFixedMZDof .alpha005
    crit4 = 949 / 100 ∧
    (510 / 100 < lepSldEWPrecision2006.ratChi2Cov sm3ZPolePDG2024 ∧
     lepSldEWPrecision2006.ratChi2Cov sm3ZPolePDG2024 < 512 / 100 ∧
     282 / 100 < lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 < 283 / 100 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 < crit4 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 < lepSldEWPrecision2006.ratChi2Cov sm3ZPolePDG2024 ∧
     271 / 100 < lepJanotJadach2020.ratChi2Cov sm3ZPoleJJ2020 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPoleJJ2020 < 272 / 100 ∧
     lepJanotJadach2020.ratChi2Cov sm3ZPoleJJ2020 < crit4) ∧
    (37000 < lepJanotJadach2020.ratChi2Cov (zPolePredOfNnu 2) ∧
     25000 < lepJanotJadach2020.ratChi2Cov (zPolePredOfNnu 4)) ∧
    (47 < lepJanotJadach2020.ratChi2Cov (zPolePredOfObliqueST (2 / 3) 0) ∧
     20 < lepJanotJadach2020.ratChi2Cov (zPolePredOfObliqueST (2 / 3) (1 / 2)) ∧
     30 < lepJanotJadach2020.ratChi2Cov (zPolePredOfObliqueST 0 (1 / 2)) ∧
     40 < lepJanotJadach2020.ratChi2Cov (zPolePredOfObliqueST (1 / 4) (-(1 / 4)))) ∧
    (lepJanotJadach2020.ratChi2Cov zPolePredU1XDecoupled =
       lepJanotJadach2020.ratChi2Cov sm3ZPolePDG2024 ∧
     23 < lepJanotJadach2020.ratChi2Cov zPolePredU1XKinMix035 ∧
     232 < lepJanotJadach2020.ratChi2Cov zPolePredU1XHiggsMix) ∧
    (lepJanotJadach2020.ratChi2Diag zPoleCorrDiscWitness = 9 ∧
     lepJanotJadach2020.ratChi2Diag zPoleCorrDiscWitness < crit4 ∧
     146 / 10 < lepJanotJadach2020.ratChi2Cov zPoleCorrDiscWitness ∧
     crit4 < lepJanotJadach2020.ratChi2Cov zPoleCorrDiscWitness) := by
  dsimp only
  simp only [← fastChi2Cov_eq_ratChi2Cov]
  refine ⟨by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by rw [zPolePredU1XDecoupled, zPolePred_reduces_to_sm3.2], by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-! ## 3. Non-Ranking of Decoupling Models & Output-Side `Parameters.params` on `Obs 4` -/

/-- **Non-Ranking Theorem for SM-Reducing Models at the `Z` Pole:**
any candidate model whose `Z`-pole prediction equals `sm3ZPolePDG2024` (for instance `SM_3`,
heavy-decoupled `SU(5)` / `SO(10)` / Pati–Salam, or `ε = 0` `U(1)_X`) receives the EXACT same
correlated `χ²` (`< 2.83 < 9.49`) on `lepJanotJadach2020`. Consequently, the `Z`-pole dataset
excludes non-decoupled BSM models (`N_ν ≠ 3`, large oblique `(S, T)`, large `Z–Z'` mixing)
but CANNOT rank decoupling survivors against `SM_3` by `χ²` alone. -/
theorem zpole_non_ranking_for_sm_reducing_models (y₁ y₂ : Fin 5 → ℚ)
    (h₁ : y₁ = sm3ZPolePDG2024) (h₂ : y₂ = sm3ZPolePDG2024) :
    lepJanotJadach2020.ratChi2Cov y₁ = lepJanotJadach2020.ratChi2Cov y₂ ∧
    lepJanotJadach2020.ratChi2Cov y₁ < chi2CritOfDof zPoleFixedMZDof .alpha005 := by
  subst h₁; subst h₂
  exact ⟨rfl, lep_zpole_correlated_chi2_benchmark_certified.2.1.2.2.2.2.1⟩

/-- Fixed-EW-input `SM_3` map on `Obs 4 = (Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})` (zero free BSM dials). -/
def zPoleObs4SM3 (_ : Fin 0 → ℝ) : Obs 4 :=
  ![(sm3ZPolePDG2024 1 : ℝ), (sm3ZPolePDG2024 2 : ℝ),
    (sm3ZPolePDG2024 3 : ℝ), (sm3ZPolePDG2024 4 : ℝ)]

/-- One-parameter `N_ν` extension on `Obs 4` (domain `N_ν > 0`). -/
noncomputable def zPoleObs4Nnu (θ : Fin 1 → ℝ) : Obs 4 :=
  let gZ := (sm3ZPolePDG2024 1 : ℝ) + (θ 0 - 3) * (smGammaNuGeV : ℝ)
  ![gZ, (sm3ZPolePDG2024 2 : ℝ) * ((sm3ZPolePDG2024 1 : ℝ) / gZ) ^ 2,
    (sm3ZPolePDG2024 3 : ℝ), (sm3ZPolePDG2024 4 : ℝ)]

/-- Two-parameter oblique `(S, T)` extension on `Obs 4`. -/
noncomputable def zPoleObs4ObliqueST (θ : Fin 2 → ℝ) : Obs 4 :=
  ![(sm3ZPolePDG2024 1 : ℝ) - (96 / 10000 : ℝ) * θ 0 + (263 / 10000 : ℝ) * θ 1,
    (sm3ZPolePDG2024 2 : ℝ) + (15 / 1000 : ℝ) * θ 0 - (11 / 1000 : ℝ) * θ 1,
    (sm3ZPolePDG2024 3 : ℝ) - (64 / 1000 : ℝ) * θ 0 + (45 / 1000 : ℝ) * θ 1,
    (sm3ZPolePDG2024 4 : ℝ) - (63 / 10000 : ℝ) * θ 0 + (45 / 10000 : ℝ) * θ 1]

/-- **Output-Side `Parameters.params` Comparison on `Obs 4 = (Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})`:**
at fixed `(m_Z, α_em, G_F, m_t, m_H, α_s)`, `SM_3` has `params = 0, predictions = 4`, adding free
`N_ν` gives `paramsOn = 1, predictionsOn = 3`, and adding oblique `(S, T)` gives
`params = 2, predictions = 2` (`0 < 1 < 2`, all three Lebesgue-null). -/
theorem zpole_obs4_params_strict_hierarchy :
    let D_Nnu : Set (Fin 1 → ℝ) := {θ | 0 < θ 0}
    (params zPoleObs4SM3 = 0 ∧ predictions zPoleObs4SM3 = 4 ∧
      volume (range zPoleObs4SM3) = 0) ∧
    (paramsOn zPoleObs4Nnu D_Nnu = 1 ∧ predictionsOn zPoleObs4Nnu D_Nnu = 3 ∧
      volume (zPoleObs4Nnu '' D_Nnu) = 0) ∧
    (params zPoleObs4ObliqueST = 2 ∧ predictions zPoleObs4ObliqueST = 2 ∧
      volume (range zPoleObs4ObliqueST) = 0) ∧
    params zPoleObs4SM3 < paramsOn zPoleObs4Nnu D_Nnu ∧
    paramsOn zPoleObs4Nnu D_Nnu < params zPoleObs4ObliqueST := by
  dsimp only
  have hSM : params zPoleObs4SM3 = 0 :=
    Nat.eq_zero_of_le_zero (params_le_input_dim _ (differentiable_const _))
  have hNnuDiff : DifferentiableOn ℝ zPoleObs4Nnu {θ : Fin 1 → ℝ | 0 < θ 0} := by
    intro θ hθ
    have hgPos : 0 < (sm3ZPolePDG2024 1 : ℝ) + (θ 0 - 3) * (smGammaNuGeV : ℝ) := by
      have h0 : (0 : ℝ) < θ 0 := hθ
      simp only [sm3ZPolePDG2024, smGammaNuGeV, Matrix.cons_val_one]
      norm_num at h0 ⊢; linarith
    have hgDiff : DifferentiableAt ℝ
        (fun x : Fin 1 → ℝ => (sm3ZPolePDG2024 1 : ℝ) + (x 0 - 3) * (smGammaNuGeV : ℝ)) θ :=
      (differentiableAt_const _).add (((differentiable_apply (0 : Fin 1) θ).sub
        (differentiableAt_const _)).mul_const _)
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hgDiff
    · have hinv : DifferentiableAt ℝ
          (fun x : Fin 1 → ℝ => ((sm3ZPolePDG2024 1 : ℝ) + (x 0 - 3) * (smGammaNuGeV : ℝ))⁻¹) θ :=
        (differentiableAt_inv hgPos.ne').comp θ hgDiff
      have hdiv : DifferentiableAt ℝ
          (fun x : Fin 1 → ℝ => (sm3ZPolePDG2024 1 : ℝ) /
            ((sm3ZPolePDG2024 1 : ℝ) + (x 0 - 3) * (smGammaNuGeV : ℝ))) θ := by
        simpa only [div_eq_mul_inv] using hinv.const_mul (sm3ZPolePDG2024 1 : ℝ)
      exact (differentiableAt_const _).mul (hdiv.pow 2)
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hNnu : paramsOn zPoleObs4Nnu {θ : Fin 1 → ℝ | 0 < θ 0} = 1 := by
    refine le_antisymm (paramsOn_le_of_factorOn _ hNnuDiff id fun _ hx => hx) ?_
    let π1 : Obs 4 → Obs 1 := fun y => ![y 0]
    have hπ1 : Differentiable ℝ π1 := differentiable_pi.mpr fun i => by fin_cases i; exact differentiable_apply 0
    have hopen : IsOpen ({z : Obs 1 | (sm3ZPolePDG2024 1 : ℝ) - 3 * (smGammaNuGeV : ℝ) < z 0}) :=
      isOpen_lt continuous_const (continuous_apply 0)
    have hsub : {z : Obs 1 | (sm3ZPolePDG2024 1 : ℝ) - 3 * (smGammaNuGeV : ℝ) < z 0} ⊆
        π1 '' (zPoleObs4Nnu '' {θ : Fin 1 → ℝ | 0 < θ 0}) := by
      intro z hz
      have hz' : (sm3ZPolePDG2024 1 : ℝ) - 3 * (smGammaNuGeV : ℝ) < z 0 := hz
      have hgPos : (0 : ℝ) < (smGammaNuGeV : ℝ) := by unfold smGammaNuGeV; norm_num
      let n0 : ℝ := 3 + (z 0 - (sm3ZPolePDG2024 1 : ℝ)) / (smGammaNuGeV : ℝ)
      have hn0 : 0 < n0 := by
        dsimp only [n0]
        have hlt : -(3 * (smGammaNuGeV : ℝ)) < z 0 - (sm3ZPolePDG2024 1 : ℝ) := by linarith
        have hdiv : -3 < (z 0 - (sm3ZPolePDG2024 1 : ℝ)) / (smGammaNuGeV : ℝ) := by
          rw [lt_div_iff₀ hgPos]; linarith
        linarith
      refine ⟨zPoleObs4Nnu ![n0], ⟨![n0], hn0, rfl⟩, ?_⟩
      funext i; fin_cases i
      change (sm3ZPolePDG2024 1 : ℝ) + (n0 - 3) * (smGammaNuGeV : ℝ) = z 0
      dsimp only [n0]; field_simp [hgPos.ne']; ring
    have hnhds : π1 '' (zPoleObs4Nnu '' {θ : Fin 1 → ℝ | 0 < θ 0}) ∈
        𝓝 (![(sm3ZPolePDG2024 1 : ℝ)] : Obs 1) :=
      Filter.mem_of_superset (hopen.mem_nhds (by
        change (sm3ZPolePDG2024 1 : ℝ) - 3 * (smGammaNuGeV : ℝ) < (sm3ZPolePDG2024 1 : ℝ)
        unfold smGammaNuGeV; norm_num)) hsub
    calc 1 = paramDim (π1 '' (zPoleObs4Nnu '' {θ : Fin 1 → ℝ | 0 < θ 0})) :=
          (paramDim_eq_of_mem_nhds hnhds).symm
      _ ≤ paramDim (zPoleObs4Nnu '' {θ : Fin 1 → ℝ | 0 < θ 0}) := paramDim_image_le _ hπ1
  have hST : params zPoleObs4ObliqueST = 2 := by
    have hDiff : Differentiable ℝ zPoleObs4ObliqueST := differentiable_pi.mpr fun i => by
      fin_cases i
      · exact (((differentiable_const _).sub ((differentiable_apply (0 : Fin 2)).const_mul _)).add
          ((differentiable_apply (1 : Fin 2)).const_mul _))
      · exact (((differentiable_const _).add ((differentiable_apply (0 : Fin 2)).const_mul _)).sub
          ((differentiable_apply (1 : Fin 2)).const_mul _))
      · exact (((differentiable_const _).sub ((differentiable_apply (0 : Fin 2)).const_mul _)).add
          ((differentiable_apply (1 : Fin 2)).const_mul _))
      · exact (((differentiable_const _).sub ((differentiable_apply (0 : Fin 2)).const_mul _)).add
          ((differentiable_apply (1 : Fin 2)).const_mul _))
    refine le_antisymm (params_le_input_dim _ hDiff) ?_
    let π2 : Obs 4 → Obs 2 := fun y => ![y 0, y 2]
    have hπ2 : Differentiable ℝ π2 := differentiable_pi.mpr fun i => by
      fin_cases i <;> exact differentiable_apply _
    have hsurj : π2 '' range zPoleObs4ObliqueST = univ := by
      refine eq_univ_of_forall fun a => ?_
      let d0 : ℝ := a 0 - (sm3ZPolePDG2024 1 : ℝ)
      let d2 : ℝ := a 1 - (sm3ZPolePDG2024 3 : ℝ)
      let det : ℝ := (-(96 / 10000 : ℝ)) * (45 / 1000) - (263 / 10000) * (-(64 / 1000))
      have hdet : det ≠ 0 := by unfold det; norm_num
      let s0 : ℝ := ((45 / 1000 : ℝ) * d0 - (263 / 10000) * d2) / det
      let t0 : ℝ := ((64 / 1000 : ℝ) * d0 - (96 / 10000) * d2) / det
      refine ⟨zPoleObs4ObliqueST ![s0, t0], ⟨![s0, t0], rfl⟩, ?_⟩
      funext i; fin_cases i
      · change (sm3ZPolePDG2024 1 : ℝ) - (96 / 10000 : ℝ) * s0 + (263 / 10000 : ℝ) * t0 = a 0
        dsimp only [s0, t0, d0, d2]; field_simp [hdet]; unfold det; ring
      · change (sm3ZPolePDG2024 3 : ℝ) - (64 / 1000 : ℝ) * s0 + (45 / 1000 : ℝ) * t0 = a 1
        dsimp only [s0, t0, d0, d2]; field_simp [hdet]; unfold det; ring
    calc 2 = paramDim (π2 '' range zPoleObs4ObliqueST) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range zPoleObs4ObliqueST) := paramDim_image_le _ hπ2
  have hpSM : predictions zPoleObs4SM3 = 4 := by unfold predictions; rw [hSM]
  have hpNnu : predictionsOn zPoleObs4Nnu {θ : Fin 1 → ℝ | 0 < θ 0} = 3 := by
    unfold predictionsOn; rw [hNnu]
  have hpST : predictions zPoleObs4ObliqueST = 2 := by unfold predictions; rw [hST]
  exact ⟨⟨hSM, hpSM, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    ⟨hNnu, hpNnu, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩,
    ⟨hST, hpST, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    by omega, by omega⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
