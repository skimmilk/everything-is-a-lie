/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Parameters.SMEFTWarsawParameterCount
import EverythingIsALie.Translators.Models.SMEFTUVMatchingCollapse
import EverythingIsALie.Data.HEPDataColliderDatasets
import EverythingIsALie.Likelihood.NumericalLayerCertificates

/-!
# Real-Observable SMEFT Forward Maps on Published HEPData, PDG 2024, and HFLAV Observables

Constructs linearized SMEFT forward maps from dimension-6 Warsaw-basis Wilson coefficients
(matched from UV completions via `SMEFTUVMatchingCollapse.lean`, following de Blas, Criado,
Pérez-Victoria, and Santiago, `arXiv:1711.10391`) directly onto:

1. **Nine Independent Published Continuous Observables (`Obs 9`):**
   - `0..4`: ATLAS Run-2 LHC Higgs production signal strengths
     `(μ_{ggF+bbH}, μ_{VBF}, μ_{WH}, μ_{ZH}, μ_{ttH+tH})` (`Nature` **607**, 52 (2022),
     `arXiv:2207.00092`, HEPData `10.17182/hepdata.130266.v1/t17-t18`),
   - `5`: PDG 2024 `W`-boson mass `M_W` [GeV] (*Phys. Rev. D* **110**, 030001, Sec. 10),
   - `6..8`: PDG 2024 / HFLAV rare-flavor bundle `BR(B_s⁰ → μ⁺μ⁻)`, `BR(B → X_s γ)`, and
     `ΔM_{B_s}` (`arXiv:1908.07011`, `arXiv:1909.11087`).
2. **Separate `5 × 5` LEP/SLD `Z`-Pole Covariance Diagnostic (`Obs 5`):**
   - `(m_Z, Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})` (`Phys. Rept.` **427**, 257 (2006),
     `hep-ex/0509008`, Tables 2.13 & 8.5), with `m_Z` held strictly fixed as an electroweak
     input parameter so `m_Z` is never double-counted as an independent prediction.
3. **Output-Side `paramsOn` / `predictionsOn` Collapse Directly on `Obs 9`:**
   - Standard Model baseline: `paramsOn = 0`, `predictionsOn = 9`, `volume = 0`.
   - Real scalar singlet `S ~ (1, 1)_0` (both minimal `λ_S = 0` and full 3-input `(κ_S, λ_S, M_S)`,
     since `c_H` decouples from tree-level single-Higgs production `μ_i`): `paramsOn = 1`,
     `predictionsOn = 8`, `volume = 0`, with universal suppression `δμ_i = 2 v² c_{H□} < 0`.
   - Real scalar triplet `Ξ ~ (1, 3)_0` (`Y = 0`): `paramsOn = 1`, `predictionsOn = 8`,
     `volume = 0`, with positive `{α, G_F, m_Z}`-scheme custodial shift
     `δM_W = -(M_W / 4) (c_W² / (c_W² - s_W²)) v² c_{HD} > 0` and exact `δμ_{ZH} = 0`.
   - Heavy hypercharge-coupled `Z'` (`B₁ ~ (1, 1)_0`): `paramsOn = 1`, `predictionsOn = 8`,
     `volume = 0`, with the same `{α, G_F, m_Z}`-scheme `δM_W` and `m_Z` fixed in `Obs 5`.
   - Scalar triplet leptoquark `S₃ ~ (3̄, 3)_{1/3}` (`arXiv:1711.10391` Table 2): `paramsOn = 1`,
     `predictionsOn = 8`, `volume = 0`, shifting `BR(B_s⁰ → μ⁺μ⁻)` at **exact tree level** via
     `c_{ℓq}^{(1)} + c_{ℓq}^{(3)} = y_{bμ} y_{sμ}^* / M_{S₃}²` (`arXiv:1808.08179`, Eq. (15));
     contrasted with `leptoquarkS1_tree_level_bsmumu_vanishes`, which proves that the singlet
     leptoquark `S₁ ~ (3̄, 1)_{1/3}` (`c_{ℓq}^{(1)} + c_{ℓq}^{(3)} = 0`) decouples identically
     from `BR(B_s⁰ → μ⁺μ⁻)` at tree level (entering only at 1-loop, `arXiv:1511.01900` Eq. (15)).

All tree-level SMEFT matching formulas and linearized observable sensitivities are encoded
from primary literature (`arXiv:1711.10391`, `arXiv:1706.08945`, `arXiv:1808.08179`, PDG 2024,
ATLAS Nature 2022). -/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Occam
open EverythingIsALie.Parameters
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Electroweak Scale, SM Baselines (`Obs 9` and `Obs 5`), and SM `paramsOn = 0` -/

/-- Electroweak VEV squared `v² = (246.22 GeV)²`, PDG 2024 `s_W² = 0.2312`, and the exact
`{α, G_F, m_Z}`-scheme custodial `M_W` factor `c_W² / (c_W² - s_W²) = 961 / 672`
(Brivio & Trott `arXiv:1706.08945` Eq. (5.20), consistent with `ewZPoleRelMatrixQ`). -/
def smeftVevSqQ : ℚ := ewVevGeV ^ 2
noncomputable def smeftVevSq : ℝ := (smeftVevSqQ : ℝ)
def smeftSin2ThetaWQ : ℚ := 2312 / 10000
def smeftMWSchemeFactorQ : ℚ := (1 - smeftSin2ThetaWQ) / (1 - 2 * smeftSin2ThetaWQ)
noncomputable def smeftMWSchemeFactor : ℝ := (smeftMWSchemeFactorQ : ℝ)

/-- Exact tree-level `b → s μ⁺μ⁻` weak-Hamiltonian conversion factor
`2 π / (α |V_{tb} V_{ts}^*| |C_{10}^{SM}|)` using PDG 2024 `α(M_Z)⁻¹ = 127.93`,
`|V_{tb} V_{ts}^*| = 0.041`, `|C_{10}^{SM}| = 4.19` (Beneke–Bobeth–Szafron `arXiv:1908.07011`,
Angelescu et al. `arXiv:1808.08179`, Eq. (15)), and `π ≈ 355/113`. -/
def smeftBsMuMuFactorQ : ℚ :=
  2 * (355 / 113) * alphaMZInvPDG / ((41 / 1000) * (419 / 100))
noncomputable def smeftBsMuMuFactor : ℝ := (smeftBsMuMuFactorQ : ℝ)

theorem smeftVevSqQ_pos : 0 < smeftVevSqQ := by unfold smeftVevSqQ ewVevGeV; norm_num
theorem smeftVevSq_pos : 0 < smeftVevSq := by unfold smeftVevSq; exact_mod_cast smeftVevSqQ_pos
theorem smeftMWSchemeFactor_pos : 0 < smeftMWSchemeFactor := by
  unfold smeftMWSchemeFactor smeftMWSchemeFactorQ smeftSin2ThetaWQ; norm_num
theorem smeftBsMuMuFactor_pos : 0 < smeftBsMuMuFactor := by
  unfold smeftBsMuMuFactor smeftBsMuMuFactorQ alphaMZInvPDG; norm_num

/-- Exact rational & real SM baseline vectors on the **9 independent published observables**
`(μ_{ggF}, μ_{VBF}, μ_{WH}, μ_{ZH}, μ_{ttH}, M_W [GeV], BR(B_s→μμ), BR(B→X_s γ), ΔM_{B_s})`
and on the separate `5 × 5` LEP/SLD `Z`-pole diagnostic `(m_Z, Γ_Z, σ_had⁰, R_ℓ⁰, A_FB^{0,ℓ})`. -/
def smObs9BaselineQ : Fin 9 → ℚ :=
  ![1, 1, 1, 1, 1, pdg2024WMass.smTheoryMean, hflavRareFlavor2024.bsToMuMu.smTheoryMean,
    hflavRareFlavor2024.bToXsGamma.smTheoryMean, hflavRareFlavor2024.deltaMBs.smTheoryMean]
noncomputable def smObs9Baseline : Obs 9 := fun i => (smObs9BaselineQ i : ℝ)
def smZPoleBaselineQ : Fin 5 → ℚ := lepSldEWSMBenchmark2006
noncomputable def smZPoleBaseline : Obs 5 := fun i => (smZPoleBaselineQ i : ℝ)
noncomputable def smObs9Map : (Fin 0 → ℝ) → Obs 9 := fun _ => smObs9Baseline

/-- **Standard Model Baseline on `Obs 9`:** `paramsOn = 0` BSM parameters, `predictionsOn = 9`,
and Lebesgue measure zero in `Obs 9`. -/
theorem smObs9_paramsOn_zero :
    paramsOn smObs9Map Set.univ = 0 ∧
      predictionsOn smObs9Map Set.univ = 9 ∧
      volume (smObs9Map '' Set.univ) = 0 := by
  have hle : paramsOn smObs9Map Set.univ ≤ 0 :=
    paramsOn_le_of_factorOn smObs9Map (differentiable_const smObs9Baseline).differentiableOn
      id (mapsTo_univ _ _)
  have hpar : paramsOn smObs9Map Set.univ = 0 := Nat.le_zero.mp hle
  have hpred : predictionsOn smObs9Map Set.univ = 9 := by unfold predictionsOn; rw [hpar]
  exact ⟨hpar, hpred, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-! ## 2. Linearized Warsaw-to-`Obs 9` and Separate `Z`-Pole (`Obs 5`) Forward Maps -/

/-- Exact rational `9 × 9` linearized response of the 9 independent observables to the 9
CP-even bosonic Warsaw coefficients `(c_G, c_W, c_H, c_{H□}, c_{HD}, c_{HG}, c_{HW}, c_{HB}, c_{HWB})`
(in `GeV⁻²`) within the Higgs-kinetic and custodial sector `(c_{H□}, c_{HD})` populated at tree
level by scalar singlets, real triplets, and hypercharge `Z'` bosons (Brivio & Trott,
*Phys. Rept.* **793**, 1 (2019), `arXiv:1706.08945`):
- Higgs kinetic normalization shifts `δκ_{kin} = v² (c_{H□} - (1/4) c_{HD})`, giving
  `δμ_{ggF, WH, ttH} = 2 v² (c_{H□} - (1/4) c_{HD})`, `δμ_{VBF} = 2 v² (c_{H□} - (1/8) c_{HD})`,
  and `δμ_{ZH} = 2 v² (c_{H□} + (1/4) c_{HD})` (which reduces universally to `δμ_i = 2 v² c_{H□}`
  whenever `c_{HD} = 0`, as for a real singlet `S`).
- Exact `{α, G_F, m_Z}`-scheme tree-level custodial shift
  `δM_W = -(M_W / 4) (c_W² / (c_W² - s_W²)) v² c_{HD}` at PDG `s_W² = 0.2312`
  (`c_W² / (c_W² - s_W²) = 961 / 672`), matching the input scheme of `pdg2024WMass` and
  `ewZPoleRelMatrixQ` (Brivio & Trott `arXiv:1706.08945` Eq. (5.20)). -/
def bosonicObs9MatrixQ : Matrix (Fin 9) (Fin 9) ℚ :=
  let v2 := smeftVevSqQ
  let mW := pdg2024WMass.smTheoryMean
  let fW := smeftMWSchemeFactorQ
  !![0, 0, 0, 2 * v2, -(1 / 2) * v2, 0, 0, 0, 0;
     0, 0, 0, 2 * v2, -(1 / 4) * v2, 0, 0, 0, 0;
     0, 0, 0, 2 * v2, -(1 / 2) * v2, 0, 0, 0, 0;
     0, 0, 0, 2 * v2, (1 / 2) * v2, 0, 0, 0, 0;
     0, 0, 0, 2 * v2, -(1 / 2) * v2, 0, 0, 0, 0;
     0, 0, 0, 0, -(mW / 4) * fW * v2, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0]

noncomputable def bosonicObs9Matrix : Matrix (Fin 9) (Fin 9) ℝ := bosonicObs9MatrixQ.map (Rat.cast : ℚ → ℝ)
def bosonicObs9MapQ (c : Fin 9 → ℚ) : Fin 9 → ℚ := smObs9BaselineQ + bosonicObs9MatrixQ *ᵥ c
noncomputable def bosonicObs9Map (c : Fin 9 → ℝ) : Obs 9 := smObs9Baseline + bosonicObs9Matrix *ᵥ c

/-- Exact rational `9 × 8` linearized response of `Obs 9` to the 8 electroweak Warsaw
coefficients `(c_{HD}, c_{H□}, c_{Hℓ}^{(1)}, c_{He}, c_{Hq}^{(1)}, c_{Hu}, c_{Hd}, c_{ℓℓ})`
(matching the ordering of `matchZPrime` in `SMEFTUVMatchingCollapse.lean`), with `c_{HD}` and
`c_{H□}` carrying the same Higgs and custodial `M_W` couplings as `bosonicObs9MatrixQ`. -/
def ewZPrimeObs9MatrixQ : Matrix (Fin 9) (Fin 8) ℚ :=
  let v2 := smeftVevSqQ
  let mW := pdg2024WMass.smTheoryMean
  let fW := smeftMWSchemeFactorQ
  !![-(1 / 2) * v2, 2 * v2, 0, 0, 0, 0, 0, 0;
     -(1 / 4) * v2, 2 * v2, 0, 0, 0, 0, 0, 0;
     -(1 / 2) * v2, 2 * v2, 0, 0, 0, 0, 0, 0;
     (1 / 2) * v2, 2 * v2, 0, 0, 0, 0, 0, 0;
     -(1 / 2) * v2, 2 * v2, 0, 0, 0, 0, 0, 0;
     -(mW / 4) * fW * v2, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

noncomputable def ewZPrimeObs9Matrix : Matrix (Fin 9) (Fin 8) ℝ := ewZPrimeObs9MatrixQ.map (Rat.cast : ℚ → ℝ)
def ewZPrimeObs9MapQ (c : Fin 8 → ℚ) : Fin 9 → ℚ := smObs9BaselineQ + ewZPrimeObs9MatrixQ *ᵥ c
noncomputable def ewZPrimeObs9Map (c : Fin 8 → ℝ) : Obs 9 := smObs9Baseline + ewZPrimeObs9Matrix *ᵥ c

/-- Tree-level `{α, G_F, m_Z}`-scheme dimensionless linearized sensitivities of
`(δm_Z, δΓ_Z / Γ_Z, δσ_had⁰ / σ_had⁰, δR_ℓ⁰ / R_ℓ⁰, δA_FB^{0,ℓ})` to
`v² · (c_{HD}, c_{H□}, c_{Hℓ}^{(1)}, c_{He}, c_{Hq}^{(1)}, c_{Hu}, c_{Hd}, c_{ℓℓ})`
evaluated at PDG `s_W² = 0.2312` (rounded to 3 decimal places in exact rationals; Brivio &
Trott `arXiv:1706.08945`, Berthier & Trott `arXiv:1502.02570`). Row 0 is identically zero
because `m_Z = 91.1875 GeV` is held fixed as an electroweak input parameter. -/
def ewZPoleRelMatrixQ : Matrix (Fin 5) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     -674 / 1000, 0, -190 / 1000, -190 / 1000, 474 / 1000, 253 / 1000, -190 / 1000, 0;
     12 / 1000, 0, 2518 / 1000, -1459 / 1000, -262 / 1000, -140 / 1000, 105 / 1000, 0;
     -138 / 1000, 0, -2138 / 1000, 1839 / 1000, 686 / 1000, 366 / 1000, -275 / 1000, 0;
     -292 / 1000, 0, 408 / 1000, 474 / 1000, 0, 0, 0, 0]

/-- Exact rational linearized `5 × 8` response matrix mapping `Fin 8 → ℚ` (in `GeV⁻²`) to
absolute shifts `(δm_Z, δΓ_Z, δσ_had⁰, δR_ℓ⁰, δA_FB^{0,ℓ})` on the separate LEP/SLD
`Z`-pole diagnostic. -/
def ewZPoleObs5MatrixQ : Matrix (Fin 5) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    (![0, smZPoleBaselineQ 1, smZPoleBaselineQ 2, smZPoleBaselineQ 3, 1] i) *
      smeftVevSqQ * ewZPoleRelMatrixQ i j

noncomputable def ewZPoleObs5Matrix : Matrix (Fin 5) (Fin 8) ℝ := ewZPoleObs5MatrixQ.map (Rat.cast : ℚ → ℝ)
def ewZPoleObs5MapQ (c : Fin 8 → ℚ) : Fin 5 → ℚ := smZPoleBaselineQ + ewZPoleObs5MatrixQ *ᵥ c
noncomputable def ewZPoleObs5Map (c : Fin 8 → ℝ) : Obs 5 := smZPoleBaseline + ewZPoleObs5Matrix *ᵥ c

/-- Exact `m_Z`-input invariance: every model evaluated through `ewZPoleObs5MapQ` and
`ewZPoleObs5Map` holds `m_Z = 91.1875 GeV` strictly fixed. -/
theorem ewZPoleObs5_fixes_mZ (cQ : Fin 8 → ℚ) (cR : Fin 8 → ℝ) :
    ewZPoleObs5MapQ cQ 0 = smZPoleBaselineQ 0 ∧ ewZPoleObs5Map cR 0 = smZPoleBaseline 0 := by
  constructor
  · simp [ewZPoleObs5MapQ, ewZPoleObs5MatrixQ, Matrix.mulVec, dotProduct]
  · simp [ewZPoleObs5Map, ewZPoleObs5Matrix, ewZPoleObs5MatrixQ, Matrix.mulVec, dotProduct]

/-- Exact rational `9 × 2` tree-level linearized `b → s μ⁺μ⁻` response of `Obs 9` to the
semileptonic Warsaw coefficients `(c_{ℓq}^{(1)}, c_{ℓq}^{(3)})_{2223}` (in `GeV⁻²`).
In `ℒ_eff = (α / (2 π v²)) V_{tb} V_{ts}^* (C_9 O_9 + C_{10} O_{10})`, the down-type
charged-lepton operator `(c_{ℓq}^{(1)} + c_{ℓq}^{(3)})_{2223} (s̄_L γ_μ b_L)(μ̄_L γ^μ μ_L)`
gives `ΔC_9 = -ΔC_{10} = (π v² / (α V_{tb} V_{ts}^*)) (c_{ℓq}^{(1)} + c_{ℓq}^{(3)})_{2223}`
(Angelescu et al., *JHEP* **10** (2018) 183, `arXiv:1808.08179`, Eq. (15)). With PDG CKM
sign `V_{tb} V_{ts}^* = -|V_{tb} V_{ts}^*| ≈ -0.041` and `C_{10}^{SM} ≈ -4.19`, the exact
tree-level linearized shift is
`δBR(B_s⁰ → μ⁺μ⁻) / BR_SM = -(2 π / (α |V_{tb} V_{ts}^*| |C_{10}^{SM}|)) v² (c_{ℓq}^{(1)} + c_{ℓq}^{(3)})`. -/
def leptoquarkObs9MatrixQ : Matrix (Fin 9) (Fin 2) ℚ :=
  let coef := -smeftBsMuMuFactorQ * smeftVevSqQ * hflavRareFlavor2024.bsToMuMu.smTheoryMean
  !![0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; coef, coef; 0, 0; 0, 0]

noncomputable def leptoquarkObs9Matrix : Matrix (Fin 9) (Fin 2) ℝ := leptoquarkObs9MatrixQ.map (Rat.cast : ℚ → ℝ)
def leptoquarkObs9MapQ (c : Fin 2 → ℚ) : Fin 9 → ℚ := smObs9BaselineQ + leptoquarkObs9MatrixQ *ᵥ c
noncomputable def leptoquarkObs9Map (c : Fin 2 → ℝ) : Obs 9 := smObs9Baseline + leptoquarkObs9Matrix *ᵥ c

/-! ## 3. Exact Rational UV-to-Warsaw Matching Evaluators and Cast Compatibility -/

/-- Exact rational tree-level matching maps for `S`, `Ξ`, `Z'`, and `S₃ ~ (3̄, 3)_{1/3}`
(`arXiv:1711.10391`, Tables 2 & 6; `arXiv:1808.08179`, Eq. (15)). For `S₃`, the inputs are
`(yProd = y_{bμ} y_{sμ}^*, M_{S₃})`, giving `c_{ℓq}^{(1)} = 3 yProd / (4 M_{S₃}²)` and
`c_{ℓq}^{(3)} = yProd / (4 M_{S₃}²)` so `c_{ℓq}^{(1)} + c_{ℓq}^{(3)} = yProd / M_{S₃}²`. -/
def matchSingletMinQ (kS mS : ℚ) : Fin 9 → ℚ := ![0, 0, 0, -(kS ^ 2 / (2 * mS ^ 4)), 0, 0, 0, 0, 0]
def matchTripletQ (lam kXi mXi : ℚ) : Fin 9 → ℚ :=
  ![0, 0, 4 * lam * kXi ^ 2 / mXi ^ 4, kXi ^ 2 / (2 * mXi ^ 4), -(2 * kXi ^ 2 / mXi ^ 4), 0, 0, 0, 0]
def matchZPrimeQ (gZ mZ : ℚ) : Fin 8 → ℚ :=
  let r := gZ ^ 2 / mZ ^ 2
  ![-(1 / 2) * r, -(1 / 8) * r, (1 / 4) * r, (1 / 2) * r, -(1 / 12) * r, -(1 / 3) * r, (1 / 6) * r, -(1 / 8) * r]
noncomputable def matchLeptoquarkS3 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![3 * x 0 / (4 * (x 1) ^ 2), x 0 / (4 * (x 1) ^ 2)]
def matchLeptoquarkS3Q (yProd mS3 : ℚ) : Fin 2 → ℚ := ![3 * yProd / (4 * mS3 ^ 2), yProd / (4 * mS3 ^ 2)]
def tripletToEW8Q (kXi mXi : ℚ) : Fin 8 → ℚ :=
  let c := matchTripletQ (129 / 1000) kXi mXi; ![c 4, c 3, 0, 0, 0, 0, 0, 0]

/-- Exact rational `Obs 9` predictions for each UV completion, computed directly through the
Warsaw matching and linearized forward maps. -/
def singletMinObs9PredQ (kS mS : ℚ) : Fin 9 → ℚ := bosonicObs9MapQ (matchSingletMinQ kS mS)
def tripletObs9PredQ (lam kXi mXi : ℚ) : Fin 9 → ℚ := bosonicObs9MapQ (matchTripletQ lam kXi mXi)
def tripletZPolePredQ (kXi mXi : ℚ) : Fin 5 → ℚ := ewZPoleObs5MapQ (tripletToEW8Q kXi mXi)
def zPrimeObs9PredQ (gZ mZ : ℚ) : Fin 9 → ℚ := ewZPrimeObs9MapQ (matchZPrimeQ gZ mZ)
def zPrimeZPolePredQ (gZ mZ : ℚ) : Fin 5 → ℚ := ewZPoleObs5MapQ (matchZPrimeQ gZ mZ)
def leptoquarkS3Obs9PredQ (yProd mS3 : ℚ) : Fin 9 → ℚ := leptoquarkObs9MapQ (matchLeptoquarkS3Q yProd mS3)

/-- Cast compatibility between rational and real UV-to-Warsaw matching evaluators. -/
theorem uv_matching_rat_cast_compat (lam kS mS kXi mXi gZ mZ yProd mS3 : ℚ) :
    (fun i => (matchSingletMinQ kS mS i : ℝ)) = matchSingletMin ![(kS : ℝ), (mS : ℝ)] ∧
    (fun i => (matchTripletQ lam kXi mXi i : ℝ)) = matchTriplet (lam : ℝ) ![(kXi : ℝ), (mXi : ℝ)] ∧
    (fun i => (matchZPrimeQ gZ mZ i : ℝ)) = matchZPrime ![(gZ : ℝ), (mZ : ℝ)] ∧
    (fun i => (matchLeptoquarkS3Q yProd mS3 i : ℝ)) = matchLeptoquarkS3 ![(yProd : ℝ), (mS3 : ℝ)] := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i <;> simp [matchSingletMinQ, matchSingletMin, matchSinglet]
  · fin_cases i <;> simp [matchTripletQ, matchTriplet]
  · fin_cases i <;>
      (simp [matchZPrimeQ, matchZPrime, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d]; try ring)
  · fin_cases i <;> simp [matchLeptoquarkS3Q, matchLeptoquarkS3]

private lemma cast_affine_map {m p : ℕ} (O₀ : Fin m → ℚ) (M : Matrix (Fin m) (Fin p) ℚ)
    (c : Fin p → ℚ) :
    (fun i => ((O₀ + M *ᵥ c) i : ℝ)) =
      (fun i => (O₀ i : ℝ)) + (M.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun j => (c j : ℝ)) := by
  funext i; simp [Matrix.mulVec, dotProduct]

/-- Cast compatibility between exact rational predictions and real `Obs 9` / `Obs 5` maps. -/
theorem obs_forward_maps_rat_cast_compat (lam kS mS kXi mXi gZ mZ yProd mS3 : ℚ) :
    (fun i => (singletMinObs9PredQ kS mS i : ℝ)) =
      bosonicObs9Map (matchSingletMin ![(kS : ℝ), (mS : ℝ)]) ∧
    (fun i => (tripletObs9PredQ lam kXi mXi i : ℝ)) =
      bosonicObs9Map (matchTriplet (lam : ℝ) ![(kXi : ℝ), (mXi : ℝ)]) ∧
    (fun i => (zPrimeObs9PredQ gZ mZ i : ℝ)) =
      ewZPrimeObs9Map (matchZPrime ![(gZ : ℝ), (mZ : ℝ)]) ∧
    (fun i => (zPrimeZPolePredQ gZ mZ i : ℝ)) =
      ewZPoleObs5Map (matchZPrime ![(gZ : ℝ), (mZ : ℝ)]) ∧
    (fun i => (leptoquarkS3Obs9PredQ yProd mS3 i : ℝ)) =
      leptoquarkObs9Map (matchLeptoquarkS3 ![(yProd : ℝ), (mS3 : ℝ)]) := by
  have hc := uv_matching_rat_cast_compat lam kS mS kXi mXi gZ mZ yProd mS3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc.1]; exact cast_affine_map smObs9BaselineQ bosonicObs9MatrixQ _
  · rw [← hc.2.1]; exact cast_affine_map smObs9BaselineQ bosonicObs9MatrixQ _
  · rw [← hc.2.2.1]; exact cast_affine_map smObs9BaselineQ ewZPrimeObs9MatrixQ _
  · rw [← hc.2.2.1]; exact cast_affine_map smZPoleBaselineQ ewZPoleObs5MatrixQ _
  · rw [← hc.2.2.2]; exact cast_affine_map smObs9BaselineQ leptoquarkObs9MatrixQ _

/-! ## 4. Exact Output-Side `paramsOn` / `predictionsOn` Collapse Directly on `Obs 9` -/

private abbrev coordCLM {p : ℕ} (i : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i

/-- General rank-1 output-side collapse lemma: any map `f x = O₀ + ϕ x • w` into `Obs m`
(`1 ≤ m`) with nonzero direction `w` (`w k ≠ 0`) and a strictly differentiable scalar invariant
`ϕ` having nonzero directional derivative at an interior point `x₀ ∈ D` satisfies
`paramsOn f D = 1`, `predictionsOn f D = m - 1`, and (for `1 < m`) `volume (f '' D) = 0`. -/
private lemma rank1_scalar_obs_paramsOn {m p : ℕ} (hm : 1 < m) (O₀ w : Obs m)
    {k : Fin m} (hw : w k ≠ 0) (ϕ : (Fin p → ℝ) → ℝ) (L : (Fin p → ℝ) →L[ℝ] ℝ)
    {x₀ v : Fin p → ℝ} {D : Set (Fin p → ℝ)} (hD : D ∈ 𝓝 x₀)
    (hϕ : HasStrictFDerivAt ϕ L x₀) (hLv : L v ≠ 0) :
    paramsOn (fun x => O₀ + ϕ x • w) D = 1 ∧
      predictionsOn (fun x => O₀ + ϕ x • w) D = m - 1 ∧
      volume ((fun x => O₀ + ϕ x • w) '' D) = 0 := by
  let g : (Fin 1 → ℝ) → Obs m := fun u => O₀ + u 0 • w
  have hg : Differentiable ℝ g :=
    (differentiable_const O₀).add ((differentiable_apply (0 : Fin 1)).smul_const w)
  have hUp : paramsOn (fun x => O₀ + ϕ x • w) D ≤ 1 :=
    paramsOn_le_of_factorOn g hg.differentiableOn (fun x => ![ϕ x]) (mapsTo_univ _ _)
  let J : Matrix (Fin m) (Fin p) ℝ :=
    Matrix.of fun i j => L (Pi.single j 1) * w i
  have hJmul : ∀ u : Fin p → ℝ, J *ᵥ u = L u • w := fun u => by
    funext i
    have hu : u = ∑ j : Fin p, u j • Pi.single j (1 : ℝ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    calc (J *ᵥ u) i
        = ∑ j : Fin p, L (Pi.single j 1) * w i * u j := by
          simp [Matrix.mulVec, dotProduct, J]
      _ = (∑ j : Fin p, u j * L (Pi.single j 1)) * w i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = L (∑ j : Fin p, u j • Pi.single j (1 : ℝ)) * w i := by
          rw [map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]
      _ = (L u • w) i := by rw [← hu]; rfl
  have hDiff : HasStrictFDerivAt (fun x => O₀ + ϕ x • w)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x₀ := by
    have hsmul : HasStrictFDerivAt (fun x => O₀ + ϕ x • w) (L.smulRight w) x₀ := by
      simpa using (hasStrictFDerivAt_const O₀ x₀).add (hϕ.smul_const w)
    exact hsmul.congr_fderiv (by ext u i; exact (congrFun (hJmul u) i).symm)
  have hRankPos : 1 ≤ Matrix.rank J := by
    rw [matrix_rank_eq_finrank_range_mulVecLin]
    have hnt : Nontrivial (LinearMap.range (Matrix.mulVecLin J)) := by
      refine ⟨⟨⟨Matrix.mulVecLin J v, ⟨v, rfl⟩⟩, 0, ?_⟩⟩
      intro heq
      have hval : (Matrix.mulVecLin J v) k = 0 := congrFun (congrArg Subtype.val heq) k
      rw [Matrix.mulVecLin_apply, hJmul] at hval
      exact mul_ne_zero hLv hw hval
    have hfin : 0 < Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin J)) := Module.finrank_pos
    omega
  have hLow : 1 ≤ paramsOn (fun x => O₀ + ϕ x • w) D :=
    hRankPos.trans (matrix_rank_le_paramsOn hDiff hD)
  have hPar : paramsOn (fun x => O₀ + ϕ x • w) D = 1 := by omega
  have hPred : predictionsOn (fun x => O₀ + ϕ x • w) D = m - 1 := by
    unfold predictionsOn; rw [hPar]
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

private lemma hasStrictFDerivAt_sq_div_pow4 {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) (hj : x j ≠ 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 4)
      ((2 * x i / (x j) ^ 4) • coordCLM i - (4 * (x i) ^ 2 / (x j) ^ 5) • coordCLM j) x := by
  have hi := (coordCLM i).hasStrictFDerivAt (x := x)
  have hj' := (coordCLM j).hasStrictFDerivAt (x := x)
  have hj2 := hj'.mul hj'
  have hprod := (hi.mul hi).mul ((hasStrictDerivAt_inv
    (mul_ne_zero (mul_ne_zero hj hj) (mul_ne_zero hj hj))).comp_hasStrictFDerivAt x (hj2.mul hj2))
  have hfn : (⇑(coordCLM i) * ⇑(coordCLM i) *
      (Inv.inv ∘ (⇑(coordCLM j) * ⇑(coordCLM j) * (⇑(coordCLM j) * ⇑(coordCLM j))))) =
      (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 4) := funext fun y => by
    simp [coordCLM, div_eq_mul_inv]; ring
  rw [hfn] at hprod
  exact hprod.congr_fderiv (by ext v; simp [coordCLM]; field_simp [hj]; ring)

private lemma hasStrictFDerivAt_sq_div_sq {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) (hj : x j ≠ 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 2)
      ((2 * x i / (x j) ^ 2) • coordCLM i - (2 * (x i) ^ 2 / (x j) ^ 3) • coordCLM j) x := by
  have hi := (coordCLM i).hasStrictFDerivAt (x := x)
  have hj' := (coordCLM j).hasStrictFDerivAt (x := x)
  have hprod := (hi.mul hi).mul ((hasStrictDerivAt_inv (mul_ne_zero hj hj)).comp_hasStrictFDerivAt x
    (hj'.mul hj'))
  have hfn : (⇑(coordCLM i) * ⇑(coordCLM i) * (Inv.inv ∘ (⇑(coordCLM j) * ⇑(coordCLM j)))) =
      (fun y : Fin p → ℝ => (y i) ^ 2 / (y j) ^ 2) := funext fun y => by
    simp [coordCLM, div_eq_mul_inv, sq]
  rw [hfn] at hprod
  exact hprod.congr_fderiv (by ext v; simp [coordCLM]; field_simp [hj]; ring)

private lemma couplingMassDomain_nhds_one : couplingMassDomain ∈ 𝓝 (![1, 1] : Fin 2 → ℝ) :=
  ((isOpen_ne.preimage (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))).mem_nhds ⟨by simp, by simp⟩

private lemma singletDomain_nhds_one : singletDomain ∈ 𝓝 (![1, 1, 1] : Fin 3 → ℝ) :=
  ((isOpen_ne.preimage (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 2))).mem_nhds ⟨by simp, by simp⟩

/-- **Real Scalar Singlet `S` (`λ_S = 0` and full `(κ_S, λ_S, M_S)`) on `Obs 9`:**
- Exact `paramsOn = 1`, `predictionsOn = 8`, `volume = 0` in `Obs 9` (even for the full 3-input
  singlet `matchSinglet`, because `c_H` only enters the triple-Higgs coupling `κ_λ` and decouples
  from tree-level single-Higgs production `μ_i`!).
- Universal Higgs signal-strength suppression `δμ_i = 2 v² c_{H□} < 0` across all 5 ATLAS modes,
  with `M_W` and rare-flavor observables untouched at tree level. -/
theorem singlet_obs9_paramsOn :
    (∀ x ∈ couplingMassDomain,
      (∀ i : Fin 5, bosonicObs9Map (matchSingletMin x) (Fin.castAdd 4 i) =
          1 + 2 * smeftVevSq * matchSingletMin x 3 ∧
        bosonicObs9Map (matchSingletMin x) (Fin.castAdd 4 i) < 1) ∧
      bosonicObs9Map (matchSingletMin x) 5 = smObs9Baseline 5) ∧
    paramsOn (bosonicObs9Map ∘ matchSingletMin) couplingMassDomain = 1 ∧
    predictionsOn (bosonicObs9Map ∘ matchSingletMin) couplingMassDomain = 8 ∧
    volume ((bosonicObs9Map ∘ matchSingletMin) '' couplingMassDomain) = 0 ∧
    paramsOn (bosonicObs9Map ∘ matchSinglet) singletDomain = 1 ∧
    predictionsOn (bosonicObs9Map ∘ matchSinglet) singletDomain = 8 ∧
    volume ((bosonicObs9Map ∘ matchSinglet) '' singletDomain) = 0 := by
  let w : Obs 9 := ![-smeftVevSq, -smeftVevSq, -smeftVevSq, -smeftVevSq, -smeftVevSq, 0, 0, 0, 0]
  have hw0 : w 0 ≠ 0 := by simp [w]; exact smeftVevSq_pos.ne'
  have hMinEq : (bosonicObs9Map ∘ matchSingletMin) =
      fun x : Fin 2 → ℝ => smObs9Baseline + ((x 0) ^ 2 / (x 1) ^ 4) • w := by
    funext x i; fin_cases i <;>
      (simp [Function.comp_apply, bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ,
        matchSingletMin, matchSinglet, smeftVevSq, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ];
        try ring)
  have hFullEq : (bosonicObs9Map ∘ matchSinglet) =
      fun x : Fin 3 → ℝ => smObs9Baseline + ((x 0) ^ 2 / (x 2) ^ 4) • w := by
    funext x i; fin_cases i <;>
      (simp [Function.comp_apply, bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ,
        matchSinglet, smeftVevSq, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ];
        try ring)
  have hMin := rank1_scalar_obs_paramsOn (by decide : 1 < 9) smObs9Baseline w hw0
    (fun x : Fin 2 → ℝ => (x 0) ^ 2 / (x 1) ^ 4) _ couplingMassDomain_nhds_one
    (hasStrictFDerivAt_sq_div_pow4 (0 : Fin 2) 1 ![1, 1] (by simp))
    (v := ![1, 0]) (by simp [coordCLM])
  have hFull := rank1_scalar_obs_paramsOn (by decide : 1 < 9) smObs9Baseline w hw0
    (fun x : Fin 3 → ℝ => (x 0) ^ 2 / (x 2) ^ 4) _ singletDomain_nhds_one
    (hasStrictFDerivAt_sq_div_pow4 (0 : Fin 3) 2 ![1, 1, 1] (by simp))
    (v := ![1, 0, 0]) (by simp [coordCLM])
  rw [← hMinEq] at hMin; rw [← hFullEq] at hFull
  refine ⟨fun x hx => ⟨fun i => ?_, ?_⟩, hMin.1, hMin.2.1, hMin.2.2, hFull.1, hFull.2.1, hFull.2.2⟩
  · have hvev : (0 : ℝ) < smeftVevSqQ := by exact_mod_cast smeftVevSqQ_pos
    have hpos : 0 < (x 0) ^ 2 / (2 * (x 1) ^ 4) := by
      have := sq_pos_of_ne_zero hx.1; have := pow_pos hx.2 4; positivity
    fin_cases i <;>
      (simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchSingletMin, matchSinglet,
        smObs9Baseline, smObs9BaselineQ, smeftVevSq, Matrix.mulVec, dotProduct, Fin.sum_univ_succ];
        positivity)
  · simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchSingletMin, matchSinglet,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **Real Scalar Triplet `Ξ ~ (1, 3)_0` (`Y = 0`) on `Obs 9`:**
- Exact `paramsOn = 1`, `predictionsOn = 8`, `volume = 0` in `Obs 9`.
- Strictly positive custodial shift `δM_W = -(M_W / 4) v² c_{HD} > 0` and exact `δμ_{ZH} = 0`
  cancellation from `c_{HD} = -4 c_{H□}`. -/
theorem triplet_obs9_paramsOn (lam : ℝ) :
    (∀ x ∈ couplingMassDomain,
      bosonicObs9Map (matchTriplet lam x) 5 =
        smObs9Baseline 5 - ((pdg2024WMass.smTheoryMean : ℝ) / 4) * smeftMWSchemeFactor *
          smeftVevSq * matchTriplet lam x 4 ∧
      smObs9Baseline 5 < bosonicObs9Map (matchTriplet lam x) 5 ∧
      bosonicObs9Map (matchTriplet lam x) 3 = 1) ∧
    paramsOn (bosonicObs9Map ∘ matchTriplet lam) couplingMassDomain = 1 ∧
    predictionsOn (bosonicObs9Map ∘ matchTriplet lam) couplingMassDomain = 8 ∧
    volume ((bosonicObs9Map ∘ matchTriplet lam) '' couplingMassDomain) = 0 := by
  let mW : ℝ := (pdg2024WMass.smTheoryMean : ℝ)
  let fW : ℝ := smeftMWSchemeFactor
  let w : Obs 9 :=
    ![2 * smeftVevSq, (3 / 2) * smeftVevSq, 2 * smeftVevSq, 0, 2 * smeftVevSq,
      (mW / 2) * fW * smeftVevSq, 0, 0, 0]
  have hw5 : w 5 ≠ 0 := by
    have hmW : (0 : ℝ) < mW := by unfold mW pdg2024WMass; norm_num
    have hfW : 0 < fW := smeftMWSchemeFactor_pos
    have hvev : 0 < smeftVevSq := smeftVevSq_pos
    change (mW / 2) * fW * smeftVevSq ≠ 0
    positivity
  have hEq : (bosonicObs9Map ∘ matchTriplet lam) =
      fun x : Fin 2 → ℝ => smObs9Baseline + ((x 0) ^ 2 / (x 1) ^ 4) • w := by
    funext x i; fin_cases i <;>
      (simp [Function.comp_apply, bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ,
        matchTriplet, smeftVevSq, smeftMWSchemeFactor, fW, mW, w, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]; try ring)
  have hRes := rank1_scalar_obs_paramsOn (by decide : 1 < 9) smObs9Baseline w hw5
    (fun x : Fin 2 → ℝ => (x 0) ^ 2 / (x 1) ^ 4) _ couplingMassDomain_nhds_one
    (hasStrictFDerivAt_sq_div_pow4 (0 : Fin 2) 1 ![1, 1] (by simp))
    (v := ![1, 0]) (by simp [coordCLM])
  rw [← hEq] at hRes
  refine ⟨fun x hx => ?_, hRes.1, hRes.2.1, hRes.2.2⟩
  have hpos : 0 < (x 0) ^ 2 / (x 1) ^ 4 := div_pos (sq_pos_of_ne_zero hx.1) (pow_pos hx.2 4)
  have hmW : (0 : ℝ) < mW := by unfold mW pdg2024WMass; norm_num
  have hfW : 0 < fW := smeftMWSchemeFactor_pos
  have hvev : 0 < smeftVevSq := smeftVevSq_pos
  have h5 : bosonicObs9Map (matchTriplet lam x) 5 =
      smObs9Baseline 5 + ((mW / 2) * fW * smeftVevSq) * ((x 0) ^ 2 / (x 1) ^ 4) := by
    simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchTriplet, smeftVevSq,
      smeftMWSchemeFactor, fW, mW, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h5]; simp [matchTriplet, mW, fW]; ring
  · rw [h5]; nlinarith [mul_pos (mul_pos (div_pos hmW two_pos) hfW) hvev]
  · simp [bosonicObs9Map, bosonicObs9Matrix, bosonicObs9MatrixQ, matchTriplet,
      smObs9Baseline, smObs9BaselineQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-- **Heavy Hypercharge-Coupled `Z'` (`B₁ ~ (1, 1)_0`) on `Obs 9` (and `Z`-pole `m_Z` invariance):**
Exact `paramsOn = 1`, `predictionsOn = 8`, `volume = 0` in `Obs 9`, strictly positive
`{α, G_F, m_Z}`-scheme `δM_W > 0`, and exact `m_Z` invariance in `Obs 5`. -/
theorem zprime_obs9_paramsOn :
    (∀ x ∈ couplingMassDomain, smObs9Baseline 5 < ewZPrimeObs9Map (matchZPrime x) 5) ∧
    (∀ x : Fin 2 → ℝ, ewZPoleObs5Map (matchZPrime x) 0 = smZPoleBaseline 0) ∧
    paramsOn (ewZPrimeObs9Map ∘ matchZPrime) couplingMassDomain = 1 ∧
    predictionsOn (ewZPrimeObs9Map ∘ matchZPrime) couplingMassDomain = 8 ∧
    volume ((ewZPrimeObs9Map ∘ matchZPrime) '' couplingMassDomain) = 0 := by
  let mW : ℝ := (pdg2024WMass.smTheoryMean : ℝ)
  let fW : ℝ := smeftMWSchemeFactor
  let w : Obs 9 :=
    ![0, -(1 / 8) * smeftVevSq, 0, -(1 / 2) * smeftVevSq, 0, (mW / 8) * fW * smeftVevSq, 0, 0, 0]
  have hw5 : w 5 ≠ 0 := by
    have hmW : (0 : ℝ) < mW := by unfold mW pdg2024WMass; norm_num
    have hfW : 0 < fW := smeftMWSchemeFactor_pos
    have hvev : 0 < smeftVevSq := smeftVevSq_pos
    change (mW / 8) * fW * smeftVevSq ≠ 0
    positivity
  have hEq : (ewZPrimeObs9Map ∘ matchZPrime) =
      fun x : Fin 2 → ℝ => smObs9Baseline + ((x 0) ^ 2 / (x 1) ^ 2) • w := by
    funext x i; fin_cases i <;>
      (simp [Function.comp_apply, ewZPrimeObs9Map, ewZPrimeObs9Matrix, ewZPrimeObs9MatrixQ,
        matchZPrime, smY_H, smY_l, smY_e, smY_q, smY_u, smY_d, smeftVevSq, smeftMWSchemeFactor,
        fW, mW, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; try ring)
  have hRes := rank1_scalar_obs_paramsOn (by decide : 1 < 9) smObs9Baseline w hw5
    (fun x : Fin 2 → ℝ => (x 0) ^ 2 / (x 1) ^ 2) _ couplingMassDomain_nhds_one
    (hasStrictFDerivAt_sq_div_sq (0 : Fin 2) 1 ![1, 1] (by simp))
    (v := ![1, 0]) (by simp [coordCLM])
  rw [← hEq] at hRes
  refine ⟨fun x hx => ?_, fun x => (ewZPoleObs5_fixes_mZ 0 (matchZPrime x)).2,
    hRes.1, hRes.2.1, hRes.2.2⟩
  have hpos : 0 < (x 0) ^ 2 / (x 1) ^ 2 := div_pos (sq_pos_of_ne_zero hx.1) (sq_pos_of_pos hx.2)
  have hmW : (0 : ℝ) < mW := by unfold mW pdg2024WMass; norm_num
  have hfW : 0 < fW := smeftMWSchemeFactor_pos
  have hvev : 0 < smeftVevSq := smeftVevSq_pos
  have h5 : ewZPrimeObs9Map (matchZPrime x) 5 =
      smObs9Baseline 5 + ((x 0) ^ 2 / (x 1) ^ 2) * ((mW / 8) * fW * smeftVevSq) := by
    have := congrFun (congrFun hEq x) 5
    simpa [Function.comp_apply, w] using this
  rw [h5]; nlinarith [mul_pos (mul_pos (div_pos hmW (by norm_num : (0 : ℝ) < 8)) hfW) hvev]

private lemma hasStrictFDerivAt_div_sq {p : ℕ} (i j : Fin p) (x : Fin p → ℝ) (hj : x j ≠ 0) :
    HasStrictFDerivAt (fun y : Fin p → ℝ => y i / (y j) ^ 2)
      ((1 / (x j) ^ 2) • coordCLM i - (2 * x i / (x j) ^ 3) • coordCLM j) x := by
  have hi := (coordCLM i).hasStrictFDerivAt (x := x)
  have hj' := (coordCLM j).hasStrictFDerivAt (x := x)
  have hprod := hi.mul ((hasStrictDerivAt_inv (mul_ne_zero hj hj)).comp_hasStrictFDerivAt x
    (hj'.mul hj'))
  have hfn : (⇑(coordCLM i) * (Inv.inv ∘ (⇑(coordCLM j) * ⇑(coordCLM j)))) =
      (fun y : Fin p → ℝ => y i / (y j) ^ 2) := funext fun y => by
    simp [coordCLM, div_eq_mul_inv, sq]
  rw [hfn] at hprod
  exact hprod.congr_fderiv (by ext v; simp [coordCLM]; field_simp [hj]; ring)

/-- **Singlet Leptoquark `S₁ ~ (3̄, 1)_{1/3}` Tree-Level Decoupling from `BR(B_s⁰ → μ⁺μ⁻)`:**
Because `matchLeptoquarkS1` satisfies `c_{ℓq}^{(1)} + c_{ℓq}^{(3)} = 0` identically, `S₁`
induces zero tree-level shift on `Obs 9` (its contribution to `b → s μ⁺μ⁻` enters only at
1-loop via `W`-box / double-LQ box diagrams, Bauer & Neubert `arXiv:1511.01900`, Eq. (15)). -/
theorem leptoquarkS1_tree_level_bsmumu_vanishes (x : Fin 2 → ℝ) :
    leptoquarkObs9Map (matchLeptoquarkS1 x) = smObs9Baseline := by
  funext i; fin_cases i <;>
    (simp [leptoquarkObs9Map, leptoquarkObs9Matrix, leptoquarkObs9MatrixQ,
      matchLeptoquarkS1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)

/-- **Scalar Triplet Leptoquark `S₃ ~ (3̄, 3)_{1/3}` on `Obs 9`:**
Exact `paramsOn = 1`, `predictionsOn = 8`, `volume = 0` in `Obs 9`, shifting `BR(B_s⁰ → μ⁺μ⁻)`
at tree level via `c_{ℓq}^{(1)} + c_{ℓq}^{(3)} = y_{bμ} y_{sμ}^* / M_{S₃}²` (`arXiv:1711.10391`
Table 2, `arXiv:1808.08179`, Eq. (15)) while leaving all 5 LHC Higgs modes and `M_W` at SM. -/
theorem leptoquarkS3_obs9_paramsOn :
    (∀ x ∈ couplingMassDomain,
      (x 0 < 0 → smObs9Baseline 6 < leptoquarkObs9Map (matchLeptoquarkS3 x) 6) ∧
      (∀ i : Fin 5, leptoquarkObs9Map (matchLeptoquarkS3 x) (Fin.castAdd 4 i) = 1) ∧
      leptoquarkObs9Map (matchLeptoquarkS3 x) 5 = smObs9Baseline 5) ∧
    paramsOn (leptoquarkObs9Map ∘ matchLeptoquarkS3) couplingMassDomain = 1 ∧
    predictionsOn (leptoquarkObs9Map ∘ matchLeptoquarkS3) couplingMassDomain = 8 ∧
    volume ((leptoquarkObs9Map ∘ matchLeptoquarkS3) '' couplingMassDomain) = 0 := by
  let brSM : ℝ := (hflavRareFlavor2024.bsToMuMu.smTheoryMean : ℝ)
  let cF : ℝ := smeftBsMuMuFactor
  let w : Obs 9 := ![0, 0, 0, 0, 0, 0, -(cF * smeftVevSq * brSM), 0, 0]
  have hw6 : w 6 ≠ 0 := by
    have hbr : (0 : ℝ) < brSM := by unfold brSM hflavRareFlavor2024 pdg2024BsToMuMu; norm_num
    have hcF : 0 < cF := smeftBsMuMuFactor_pos
    have hvev : 0 < smeftVevSq := smeftVevSq_pos
    change -(cF * smeftVevSq * brSM) ≠ 0
    exact neg_ne_zero.mpr (by positivity)
  have hEq : (leptoquarkObs9Map ∘ matchLeptoquarkS3) =
      fun x : Fin 2 → ℝ => smObs9Baseline + (x 0 / (x 1) ^ 2) • w := by
    funext x i; fin_cases i <;>
      (simp [Function.comp_apply, leptoquarkObs9Map, leptoquarkObs9Matrix, leptoquarkObs9MatrixQ,
        matchLeptoquarkS3, smeftVevSq, smeftBsMuMuFactor, cF, brSM, w, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]; try ring)
  have hRes := rank1_scalar_obs_paramsOn (by decide : 1 < 9) smObs9Baseline w hw6
    (fun x : Fin 2 → ℝ => x 0 / (x 1) ^ 2) _ couplingMassDomain_nhds_one
    (hasStrictFDerivAt_div_sq (0 : Fin 2) 1 ![1, 1] (by simp))
    (v := ![1, 0]) (by simp [coordCLM])
  rw [← hEq] at hRes
  refine ⟨fun x hx => ⟨fun hx0 => ?_, fun i => ?_, ?_⟩, hRes.1, hRes.2.1, hRes.2.2⟩
  · have hneg : x 0 / (x 1) ^ 2 < 0 := div_neg_of_neg_of_pos hx0 (sq_pos_of_pos hx.2)
    have hbr : (0 : ℝ) < brSM := by unfold brSM hflavRareFlavor2024 pdg2024BsToMuMu; norm_num
    have hcF : 0 < cF := smeftBsMuMuFactor_pos
    have hvev : 0 < smeftVevSq := smeftVevSq_pos
    have h6 : leptoquarkObs9Map (matchLeptoquarkS3 x) 6 =
        smObs9Baseline 6 + (x 0 / (x 1) ^ 2) * -(cF * smeftVevSq * brSM) := by
      have := congrFun (congrFun hEq x) 6
      simpa [Function.comp_apply, w] using this
    rw [h6]; nlinarith [mul_pos (mul_pos hcF hvev) hbr]
  · fin_cases i <;>
      simp [leptoquarkObs9Map, leptoquarkObs9Matrix, leptoquarkObs9MatrixQ,
        smObs9Baseline, smObs9BaselineQ, Matrix.mulVec, dotProduct]
  · simp [leptoquarkObs9Map, leptoquarkObs9Matrix, leptoquarkObs9MatrixQ,
      Matrix.mulVec, dotProduct]

end EverythingIsALie.Occam
