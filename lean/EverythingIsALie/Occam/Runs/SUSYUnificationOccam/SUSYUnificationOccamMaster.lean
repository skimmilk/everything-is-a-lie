/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Core.PrefixFreeKraft
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMBetaDerivation
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMTwoLoopRunning
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.SUSYParamsOnDichotomy
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.SUSYObs4TanBetaParams
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMBTauAndProtonDecay

/-!
# MSSM & Minimal SUSY `SU(5)` 2-Loop Gauge/Yukawa Unification & Prefix-Free Kraft Occam Master

Transitively imports every module in `SUSYUnificationOccam/` (`MSSMBetaDerivation`,
`MSSMTwoLoopRunning`, `SUSYParamsOnDichotomy`, `SUSYObs4TanBetaParams`, `MSSMBTauAndProtonDecay`)
and certifies the unified prefix-free Kraft Occam audit with strict `rawDirect` vs. `modelInferred`
provenance separation and fully computed (zero-hardcoded-table) survival verdicts:

1. **First-Principles MSSM & Split-SUSY 1- & 2-Loop Beta Derivation (`MSSMBetaDerivation.lean`):**
   Derives MSSM `(b₁, b₂, b₃) = (33/5, 1, -3)`, `B_{ij} = ((199/25, 27/5, 88/5), (9/5, 25, 24), (11/5, 9, 14))`,
   2-loop Yukawa-into-gauge feedback `(26/5, 6, 4) y_t² + (14/5, 6, 4) y_b² + (18/5, 2, 0) y_τ²`,
   1- and 2-loop MSSM `(y_t, y_b, y_τ)` beta functions, `MS̄ → DR̄` shifts `(0, -1/(6π), -1/(4π))`,
   and Split-SUSY (`SM + gauginos + Higgsinos`) betas `b^{split} = (9/2, -7/6, -5)` and `B^{split}`.
2. **Certified 2-Loop Running & Exact `Parameters.paramsOn` Dichotomy (`MSSMTwoLoopRunning.lean`,
   `SUSYParamsOnDichotomy.lean`):**
   - RK4 step-halving difference `< 10⁻⁶` (`≈ 1.6 × 10⁻⁸`); 1-loop `1 TeV` sanity check `α_s ≈ 0.110`;
     2-loop `α_s^{pred}(M_Z)` strictly decreases across the seven evaluated degenerate `M_SUSY` benchmarks
     `{M_Z, 1 TeV, 2.2 TeV, 10 TeV, 15 TeV, 30 TeV, 100 TeV}` (`0.12933 (+12.6σ)`, `0.12061 (+2.9σ; +0.183
     GUT threshold)`, `0.11800 (0σ, a posteriori fit for free M_SUSY)`, `0.11330 (-5.2σ)`,
     `0.11212 (-6.5σ; Δα₃⁻¹ = 0.444 ≤ 0.50)`, `0.11014 (-8.7σ)`, `0.10687 (-12.4σ)` vs. PDG 2024
     `0.1180 ± 0.0009`).
   - Certified 3-regime 2-loop **Split-SUSY** run (`M_{1,2,3}, μ = 1 TeV, m_{\tilde f}, H_2 = 100 TeV`):
     `α_s^{pred}(M_Z) = 0.11697` (`-1.14σ`, inside `|z| ≤ 2` without heavy GUT thresholds),
     `M_GUT ≈ 1.422 × 10^{16} GeV`, `α_GUT⁻¹ ∈ (26.72, 26.74)`.
   - Proves on `Obs 3 = (α_em⁻¹, sin²θ_W, α_s)`:
     - Fixed-`M_SUSY` minimal SUSY `SU(5)`: `paramsOn = 2`, `predictionsOn = 1`, `volume = 0`.
     - Free-`M_SUSY` minimal SUSY `SU(5)`: `paramsOn = 3`, `predictionsOn = 0`, `volume ≠ 0`.
3. **2-Loop `b–τ` Yukawa Unification & Derived `Obs 4` (`MSSMBTauAndProtonDecay.lean`,
   `SUSYObs4TanBetaParams.lean`):**
   - Under explicit `Δ_b = 0` at `M_SUSY = 1 TeV`: `y_b / y_τ ∈ (0.86, 0.88)` (`tan β = 3/2`),
     `(0.80, 0.82)` (`tan β = 2`), `(0.77, 0.78)` (`tan β = 10`), `(0.78, 0.79)` (`tan β = 45, 50`).
   - Finite SUSY threshold `Δ_b = -0.22` (`tan β = 50`) lifts `y_b / y_τ ∈ (1.22, 1.24) > 1`;
     the 1-loop derived `Obs 4` map `btauRatioOneLoopDerived` reproduces `y_b(M_Z)/y_τ(M_Z) ∈ (3/2, 5/2)`
     with exact `g₃` and `y_t` signs and proves `paramsOn` (`2/2`, `3/1`, `4/0`, free `Δ_b → 0` predictions).
4. **Dimension-6 & Dimension-5 Proton Decay (`MSSMBTauAndProtonDecay.lean`):**
   - `d = 6` `p → e⁺ π⁰` alone does NOT exclude minimal SUSY `SU(5)` for `M_SUSY ≤ 30 TeV` or Split-SUSY,
     while non-SUSY `SU(5)` (`< 10^{30} yr`) and degenerate `100 TeV` (`< 2.0 × 10^{34} yr`) fail.
   - `d = 5` `p → K⁺ ν̄` excludes minimal renormalizable degenerate `M_Z, 1 TeV, 10 TeV` SUSY `SU(5)`
     for all `M_{H_c} ≤ 2 × 10^{16} GeV, tan β ≥ 2` (and `10 TeV` remains excluded even with HMY-linked
     `M_{H_c} < 4.82 × 10^{16} GeV`). Linking `M_{H_c}` consistently via the derived HMY relation
     `Δα₃⁻¹ = (6 / (5 · 2π)) ln(M_{H_c} / M_GUT)`, degenerate `15 TeV` (`Δα₃⁻¹ = 0.444 ≤ 0.50`,
     `M_{H_c} > 6.49 × 10^{16} GeV`, `tan β = 2`) clears BOTH `d = 5` (`> 1.9 × 10^{34} yr`) and `d = 6`
     (`> 1.3 × 10^{35} yr`) — proving `minSusySU5_freeMSusy` survives the joint `±0.5`-unit HMY-linked
     test (`arXiv:1304.3651`) while still making `0` tested predictions on `Obs 3`. Split-SUSY
     (`M_{1,2,3}, μ = 1 TeV, m_{\tilde f}, H_2 = 100 TeV`, input assumption `M_{H_c} = M_GUT^{split} = 1.422 × 10^{16} GeV`,
     `tan β = 10`) clears `d = 6`, `d = 5` (`> 6 × 10^{36} yr`), and threshold-free `α_s` (`-1.14σ`).
5. **Constructive Prefix-Free Kraft Occam Audit (`susy_occam_kraft_audit`):**
   - `kraft_sum_list_le_one`, `0 < remainingAlphaOf`, strict `rawDirect` vs. `modelInferred` separation,
     computed executable verdicts in `auditRowOf`, and exact proof that free-`M_SUSY` minimal SUSY `SU(5)`
     (`0` tested predictions on `Obs 3`) has strictly higher description length (`7 > 3`) and `16×` smaller
     `alphaShare` than `SM_3`.
-/

open MeasureTheory Set
open EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters
open EverythingIsALie.Occam
open EverythingIsALie.Translators
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. Strict `rawDirect` vs. `modelInferred` Provenance Registry -/

/-- Named experimental input entry with explicit `DataProvenance` tag (zero `Prop` fields). -/
structure SUSYAuditInput where
  name : String
  provenance : DataProvenance
  deriving DecidableEq, Repr

def isRawDirectProv : DataProvenance → Bool
  | .rawDirect _ => true
  | .modelInferred _ _ => false

/-- Complete provenance registry for every experimental input in the SUSY unification audit:
Super-K proton-decay lifetime bounds are `.rawDirect`; `MS̄` gauge couplings and running fermion
masses extracted at `M_Z` / `M_t` are strictly `.modelInferred`. -/
def susyAuditInputs : List SUSYAuditInput :=
  [ ⟨"Super-K 2020 tau(p -> e+ pi0) >= 2.4e34 yr", superK2020ProtonPi0Limit.provenance⟩,
    ⟨"Super-K 2014 tau(p -> K+ nubar) >= 5.9e33 yr", superK2014ProtonKnuLimit.provenance⟩,
    ⟨"PDG 2024 MSbar alpha_em^{-1}(M_Z) = 127.93",
      .modelInferred "SM QED/EW vacuum-polarization MSbar extraction at M_Z"
        "PDG 2024, Phys. Rev. D 110, 030001"⟩,
    ⟨"PDG 2024 MSbar sin^2(theta_W)(M_Z) = 0.23129",
      .modelInferred "SM EW radiative-correction MSbar extraction at M_Z"
        "PDG 2024, Phys. Rev. D 110, 030001"⟩,
    ⟨"PDG 2024 MSbar alpha_s(M_Z) = 0.1180 +/- 0.0009",
      .modelInferred "Global perturbative QCD MSbar extraction at M_Z"
        "PDG 2024, Phys. Rev. D 110, 030001"⟩,
    ⟨"PDG 2024 MSbar m_b(m_b) = 4.183 GeV & y_t(M_t)",
      .modelInferred "Perturbative QCD/EW MSbar running mass extraction"
        "PDG 2024, Phys. Rev. D 110, 030001; Buttazzo et al. JHEP 12 (2013) 089"⟩ ]

theorem susy_audit_provenance_strictly_separated :
    (susyAuditInputs.filter fun x => isRawDirectProv x.provenance).length = 2 ∧
    (susyAuditInputs.filter fun x => !isRawDirectProv x.provenance).length = 4 ∧
    susyAuditInputs.length = 6 := by
  decide +kernel

/-! ## 2. Model Menu & Constructive Self-Delimiting Prefix-Free Encoder -/

/-- The 9-model SUSY unification Occam menu. Fixed-`M_SUSY` benchmarks are restricted strictly
to the prior-independent conventional decade grid `{M_Z, 1 TeV, 10 TeV, 100 TeV}` (any scale
chosen after observing `α_s(M_Z) = 0.1180`, such as `2.2 TeV`, belongs to `minSusySU5_freeMSusy`). -/
inductive SUSYOccamModel where
  | sm3
  | unconstrainedMSSM
  | minNonSusySU5
  | minSusySU5_freeMSusy
  | minSusySU5_MZ_deg
  | minSusySU5_1TeV_deg
  | minSusySU5_10TeV_deg
  | minSusySU5_100TeV_deg
  | minSusySU5_1TeV_heavySf100TeV
  deriving DecidableEq, Repr

/-- Complete duplicate-free menu of all 9 models. -/
def allSUSYOccamModels : List SUSYOccamModel :=
  [ .sm3, .unconstrainedMSSM, .minNonSusySU5, .minSusySU5_freeMSusy,
    .minSusySU5_MZ_deg, .minSusySU5_1TeV_deg, .minSusySU5_10TeV_deg,
    .minSusySU5_100TeV_deg, .minSusySU5_1TeV_heavySf100TeV ]

/-- Injective structural specification `(isSU5, nExtraSectors, scaleBenchmarkIndex)`:
- `isSU5`: `false` for `G_SM`, `true` for `SU(5)`.
- `nExtraSectors`: `0` for `SM_3`, `1` for non-SUSY `SU(5)` (`24_H`), `2` for MSSM (SUSY doubling + `H_d`),
  `3` for minimal renormalizable SUSY `SU(5)` (`24_H + 5_H + 5̄_H`), `4` for split heavy-sfermion SUSY `SU(5)`.
- `scaleBenchmarkIndex`: `0` (no fixed BSM scale), `1` (`M_Z`), `2` (`1 TeV`), `3` (`10 TeV`), `4` (`100 TeV`). -/
def susyModelStructCode : SUSYOccamModel → Bool × ℕ × ℕ
  | .sm3                           => (false, 0, 0)
  | .unconstrainedMSSM             => (false, 2, 0)
  | .minNonSusySU5                 => (true,  1, 0)
  | .minSusySU5_freeMSusy          => (true,  3, 0)
  | .minSusySU5_MZ_deg             => (true,  3, 1)
  | .minSusySU5_1TeV_deg           => (true,  3, 2)
  | .minSusySU5_10TeV_deg          => (true,  3, 3)
  | .minSusySU5_100TeV_deg         => (true,  3, 4)
  | .minSusySU5_1TeV_heavySf100TeV => (true,  4, 2)

theorem susyModelStructCode_injective : Function.Injective susyModelStructCode := by
  intro a b h
  cases a <;> cases b <;> simp [susyModelStructCode] at h <;> rfl

/-- Constructive self-delimiting `PrefixFreeEncoder` on `SUSYOccamModel` pulled back from
`boolEncoder.prod (eliasGammaEncoder.prod eliasGammaEncoder)`. -/
def susyOccamEncoder : PrefixFreeEncoder SUSYOccamModel :=
  (boolEncoder.prod (eliasGammaEncoder.prod eliasGammaEncoder)).comap
    susyModelStructCode susyModelStructCode_injective

/-- Executable `.rawDirect` dimension-6 proton-decay survival predicate computed directly from
`tauDim6Pi0Yr` and `superK2020ProtonPi0Limit.bound`. -/
def passesDim6 (mX alphaGInv : ℚ) : Bool :=
  decide (superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr mX alphaGInv (5 / 2))

/-- Executable `.rawDirect` dimension-5 proton-decay survival predicate computed directly from
`tauDim5KnuYr` and `superK2014ProtonKnuLimit.bound`. -/
def passesDim5 (spec : Dim5SpectrumAssumptions) : Bool :=
  decide (superK2014ProtonKnuLimit.bound < tauDim5KnuYr spec)

/-- Executable `.modelInferred` threshold-free `α_s(M_Z)` `2σ` survival predicate. -/
def passesAlphaSNoThresh (z : ℚ) : Bool :=
  decide (|z| ≤ 2)

/-- Executable `.modelInferred` `α_s(M_Z)` survival predicate allowing a `±0.5`-unit heavy GUT
threshold shift `|α₃⁻¹(pred) - α₃⁻¹(PDG)| ≤ 1/2`. -/
def passesAlphaSWithHalfUnitThresh (alphaSPred : ℚ) : Bool :=
  decide (|1 / alphaSPred - 1 / pdg2024AlphaSMZ| ≤ 1 / 2)

/-- Executable `.modelInferred` non-SUSY crossing check `|α₁⁻¹ - α₃⁻¹| ≤ tol` at `α₁ = α₂`. -/
def passesNonSusyCrossing (s : CoupledSMState) (tol : ℚ) : Bool :=
  decide (|alphaInvOfLoop s.g1sq - alphaInvOfLoop s.g3sq| ≤ tol)

/-- Pure-data Occam audit summary row for each model (separating `.rawDirect` proton decay
from `.modelInferred` `Obs 3` gauge running, and separating threshold-free vs. `±0.5`-unit
heavy GUT threshold views as well as marginal vs. single-spectrum joint survival). -/
structure SUSYModelAuditRow where
  model : SUSYOccamModel
  obs3ParamsOn : ℕ
  obs3PredictionsOn : ℕ
  descBits : ℕ
  survivesRawDirectDim6 : Bool
  survivesRawDirectDim5 : Bool
  survivesModelInferredNoGUTThresh : Bool
  survivesModelInferredWithHalfUnitGUTThresh : Bool
  survivesJointNoGUTThresh : Bool
  survivesJointWithHalfUnitGUTThresh : Bool
  spectrumAssumption : String
  deriving DecidableEq, Repr

/-- Build the certified audit row for each model in `allSUSYOccamModels` directly from the
executable lifetime and 2-loop running predicates (zero hardcoded verdict booleans for any GUT). -/
def auditRowOf (m : SUSYOccamModel) : SUSYModelAuditRow :=
  let L := susyOccamEncoder.descLen m
  match m with
  | .sm3 =>
      ⟨m, 3, 0, L, true, true, true, true, true, true,
        "SM_3 (no B-violating GUT mediators; 3 free gauge couplings)"⟩
  | .unconstrainedMSSM =>
      ⟨m, 3, 0, L, true, true, true, true, true, true,
        "R-parity-conserving MSSM without GUT unification"⟩
  | .minNonSusySU5 =>
      let d6 := passesDim6 (10 ^ 14) 42
      let noTh := passesNonSusyCrossing smNonSusyCrossingState (1 / 10)
      let halfTh := passesNonSusyCrossing smNonSusyCrossingState (1 / 2)
      ⟨m, 2, 1, L, d6, true, noTh, halfTh, d6 && noTh, d6 && halfTh,
        "Minimal non-SUSY SU(5) (no SUSY d=5): d=6 & 2-loop crossing miss (>4.9 units)"⟩
  | .minSusySU5_freeMSusy =>
      -- Standalone .rawDirect proton-decay witness (M_Hc <= 2e16): M_SUSY = 30 TeV, M_Hc = 2e16, tanb = 2
      let d6 := passesDim6 (5079 * 10 ^ 12) (2767 / 100)
      let d5 := passesDim5 dim5Deg30TeV_tb2
      -- Marginal Obs 3 fit witnesses: 2.2 TeV (threshold-free, 0 preds) & 15 TeV (|Delta alpha_3^-1| = 0.444 <= 0.50)
      let obs3NoTh := passesAlphaSNoThresh bmSpec2p2TeV.zScoreAlphaS
      let obs3HalfTh := passesAlphaSWithHalfUnitThresh bmSpec15TeV.alphaSPred
      -- Joint threshold-free (M_Hc = M_GUT, pinned to 2.2 TeV by alpha_s = 0.1180 => d=5 fails < 2e31 yr)
      let jointNoTh := passesDim6 (118 * 10 ^ 14) (2566 / 100) &&
        passesDim5 dim5Deg2p2TeV_tb2_MGUT && obs3NoTh
      -- Joint with +/-0.5-unit HMY-linked M_Hc: 15 TeV (dA3 = 0.444 <= 0.50, M_Hc = 6.49e16, tanb = 2 => BOTH pass!)
      let jointHalfTh := passesDim6 (6340 * 10 ^ 12) (2714 / 100) &&
        passesDim5 dim5Deg15TeV_tb2_HcLinked && obs3HalfTh
      ⟨m, 3, 0, L, d6, d5, obs3NoTh, obs3HalfTh, jointNoTh, jointHalfTh,
        "Free degenerate M_SUSY (0 Obs 3 preds): fails threshold-free M_Hc=M_GUT at 2.2 TeV, but SURVIVES joint +/-0.5-unit HMY-linked test at 15 TeV (M_Hc=6.49e16, tanb=2, arXiv:1304.3651)"⟩
  | .minSusySU5_MZ_deg =>
      let d6 := passesDim6 (3386 * 10 ^ 13) (2314 / 100)
      let d5 := passesDim5 dim5DegMZ_tb2
      let noTh := passesAlphaSNoThresh bmSpecMZ.zScoreAlphaS
      let halfTh := passesAlphaSWithHalfUnitThresh bmSpecMZ.alphaSPred
      ⟨m, 2, 1, L, d6, d5, noTh, halfTh, d6 && d5 && noTh, d6 && d5 && halfTh,
        "Fixed M_SUSY = M_Z (deg, M_Hc<=2e16, tanb>=2): +12.6 sigma alpha_s & d=5 (<1e29 yr) excluded"⟩
  | .minSusySU5_1TeV_deg =>
      let d6 := passesDim6 (1526 * 10 ^ 13) (2505 / 100)
      let d5 := passesDim5 dim5Deg1TeV_tb2
      let noTh := passesAlphaSNoThresh bmSpec1TeV.zScoreAlphaS
      let halfTh := passesAlphaSWithHalfUnitThresh bmSpec1TeV.alphaSPred
      ⟨m, 2, 1, L, d6, d5, noTh, halfTh, d6 && d5 && noTh, d6 && d5 && halfTh,
        "Fixed M_SUSY = 1 TeV (deg, M_Hc<=2e16, tanb>=2): clears d=6; +2.9 sigma alpha_s absorbed by +0.183 GUT thresh; excluded by d=5 (<1e31 yr)"⟩
  | .minSusySU5_10TeV_deg =>
      let d6 := passesDim6 (7225 * 10 ^ 12) (2683 / 100)
      let d5 := passesDim5 dim5Deg10TeV_tb2_M2e16
      let d5Hc := passesDim5 dim5Deg10TeV_tb2_HcLinked
      let noTh := passesAlphaSNoThresh bmSpec10TeV.zScoreAlphaS
      let halfTh := passesAlphaSWithHalfUnitThresh bmSpec10TeV.alphaSPred
      ⟨m, 2, 1, L, d6, d5, noTh, halfTh, d6 && d5 && noTh, d6 && d5Hc && halfTh,
        "Fixed M_SUSY = 10 TeV (deg): clears d=6; -5.2 sigma alpha_s (dA3=0.352); excluded by d=5 even with HMY-linked M_Hc<=4.82e16 (<4.8e33 yr)"⟩
  | .minSusySU5_100TeV_deg =>
      let d6 := passesDim6 (346 * 10 ^ 13) (2858 / 100)
      let d5 := passesDim5 dim5Deg100TeV_tb2_M2e16
      let noTh := passesAlphaSNoThresh bmSpec100TeV.zScoreAlphaS
      let halfTh := passesAlphaSWithHalfUnitThresh bmSpec100TeV.alphaSPred
      ⟨m, 2, 1, L, d6, d5, noTh, halfTh, d6 && d5 && noTh, d6 && d5 && halfTh,
        "Fixed M_SUSY = 100 TeV (deg): clears d=5 at M_Hc=2e16, tanb=2, but fails d=6 (<2.0e34 yr) & alpha_s (-12.4 sigma)"⟩
  | .minSusySU5_1TeV_heavySf100TeV =>
      let d6 := passesDim6 (1422 * 10 ^ 13) (2673 / 100)
      let d5 := passesDim5 dim5Split1TeV100TeV_tb10
      let noTh := passesAlphaSNoThresh splitSusyZScoreAlphaS
      let halfTh := passesAlphaSWithHalfUnitThresh splitSusyAlphaSPred
      ⟨m, 2, 1, L, d6, d5, noTh, halfTh, d6 && d5 && noTh, d6 && d5 && halfTh,
        "Fixed Split-SUSY (M_{1,2,3},mu=1 TeV, m_sf,H2=100 TeV, arXiv:1304.3651, input assumption M_Hc=M_GUT=1.422e16, tanb=10): clears d=6, d=5, & threshold-free alpha_s=0.11697 (-1.14 sigma)"⟩

def allSUSYAuditRows : List SUSYModelAuditRow := allSUSYOccamModels.map auditRowOf

private lemma susyOccamEncoder_descLen (m : SUSYOccamModel) :
    susyOccamEncoder.descLen m =
      1 + (2 * Nat.log2 ((susyModelStructCode m).2.1 + 1) + 1) +
        (2 * Nat.log2 ((susyModelStructCode m).2.2 + 1) + 1) := by
  simp only [PrefixFreeEncoder.descLen, susyOccamEncoder, PrefixFreeEncoder.comap,
    PrefixFreeEncoder.prod, boolEncoder, eliasGammaEncoder, List.length_append,
    List.length_singleton, eliasGamma_length]
  omega

/-- **Constructive Prefix-Free Kraft Occam Audit Theorem (`susy_occam_kraft_audit`):**
1. Exact Kraft inequality `∑_{m ∈ menu} 2^(-L(m)) ≤ 1` and strictly positive unspent infinite-tail
   budget `0 < remainingAlphaOf susyOccamEncoder (1 / 20) allSUSYOccamModels` (`817/1024 ≈ 79.8%` unspent!).
2. Exact bit-length ordering:
   - `L(SM_3) = 3 < L(MSSM) = 5 = L(non-SUSY SU(5)) < L(free-M_SUSY SU(5)) = 7 < L(fixed 1 TeV SU(5)) = 9`.
   - On `Obs 3`, free-`M_SUSY` minimal SUSY `SU(5)` makes `0` tested predictions (`paramsOn = 3`),
     has strictly higher description length (`7 > 3`), and receives a `16×` smaller Kraft `α`-share
     than `SM_3` (`alphaShare freeMSusy = alphaShare sm3 / 16`) — strictly Occam-dominated by `SM_3`.
3. Strict `.rawDirect` vs. `.modelInferred` computed survivor counts (every verdict computed
   directly from `tauDim6Pi0Yr`, `tauDim5KnuYr`, and the 2-loop running outputs):
   - `.rawDirect` proton-decay bounds (`d = 6` + `d = 5`) alone leave `4` survivors:
     `{sm3, unconstrainedMSSM, minSusySU5_freeMSusy (via 30 TeV witness), minSusySU5_1TeV_heavySf100TeV}`.
   - Marginal `.modelInferred` threshold-free `Obs 3` (`|z| ≤ 2`) leaves the same `4` survivors
     (`minSusySU5_freeMSusy` via its `2.2 TeV` `0`-prediction fit; `minSusySU5_1TeV_heavySf100TeV`
     via the actual 2-loop Split-SUSY run `α_s = 0.11697, -1.14σ`).
   - Joint threshold-free single-spectrum survival (`M_{H_c} = M_GUT`, `|z| ≤ 2`) leaves `3` survivors:
     `{sm3, unconstrainedMSSM, minSusySU5_1TeV_heavySf100TeV}` (free degenerate `M_SUSY` is pinned to
     `2.2 TeV` by threshold-free `α_s`, where `M_{H_c} = M_GUT` fails `d = 5`).
   - Joint survival with `±0.5`-unit HMY-linked heavy GUT thresholds (`M_{H_c} = M_GUT exp((5π/3) Δα₃⁻¹)`)
     leaves `4` survivors: `{sm3, unconstrainedMSSM, minSusySU5_freeMSusy (via 15 TeV, M_{H_c}=6.49e16,
     tan β=2, arXiv:1304.3651), minSusySU5_1TeV_heavySf100TeV}`. Even when `minSusySU5_freeMSusy`
     survives under HMY-linked thresholds, it makes `0` tested predictions on `Obs 3` and remains
     strictly Occam-dominated by `SM_3` (`7 > 3` bits, `16×` smaller `alphaShare`); `minSusySU5_1TeV_heavySf100TeV`
     is the unique fixed-scale `1`-prediction survivor (`9` bits, input assumption `M_{H_c} = M_GUT^{split}`). -/
theorem susy_occam_kraft_audit :
    let α₀ : ℚ := 1 / 20
    (allSUSYOccamModels.Nodup ∧
     (allSUSYOccamModels.map fun m => (2 : ℚ)⁻¹ ^ susyOccamEncoder.descLen m).sum ≤ 1 ∧
     0 < remainingAlphaOf susyOccamEncoder α₀ allSUSYOccamModels ∧
     (3 / 4 : ℚ) * α₀ < remainingAlphaOf susyOccamEncoder α₀ allSUSYOccamModels) ∧
    (susyOccamEncoder.descLen .sm3 = 3 ∧
     susyOccamEncoder.descLen .unconstrainedMSSM = 5 ∧
     susyOccamEncoder.descLen .minNonSusySU5 = 5 ∧
     susyOccamEncoder.descLen .minSusySU5_freeMSusy = 7 ∧
     susyOccamEncoder.descLen .minSusySU5_1TeV_deg = 9 ∧
     susyOccamEncoder.descLen .minSusySU5_1TeV_heavySf100TeV = 9 ∧
     susyOccamEncoder.descLen .sm3 < susyOccamEncoder.descLen .unconstrainedMSSM ∧
     susyOccamEncoder.descLen .sm3 < susyOccamEncoder.descLen .minSusySU5_freeMSusy ∧
     alphaShare susyOccamEncoder α₀ .minSusySU5_freeMSusy =
       alphaShare susyOccamEncoder α₀ .sm3 / 16) ∧
    ((allSUSYAuditRows.filter fun r => r.survivesRawDirectDim6 && r.survivesRawDirectDim5).map (·.model) =
        [.sm3, .unconstrainedMSSM, .minSusySU5_freeMSusy, .minSusySU5_1TeV_heavySf100TeV] ∧
     (allSUSYAuditRows.filter fun r => r.survivesModelInferredNoGUTThresh).map (·.model) =
        [.sm3, .unconstrainedMSSM, .minSusySU5_freeMSusy, .minSusySU5_1TeV_heavySf100TeV] ∧
     (allSUSYAuditRows.filter fun r => r.survivesJointNoGUTThresh).map (·.model) =
        [.sm3, .unconstrainedMSSM, .minSusySU5_1TeV_heavySf100TeV] ∧
     (allSUSYAuditRows.filter fun r => r.survivesJointWithHalfUnitGUTThresh).map (·.model) =
        [.sm3, .unconstrainedMSSM, .minSusySU5_freeMSusy, .minSusySU5_1TeV_heavySf100TeV]) := by
  have hnd : allSUSYOccamModels.Nodup := by decide +kernel
  have hkraft := kraft_sum_list_le_one susyOccamEncoder hnd
  have hlog : Nat.log2 1 = 0 ∧ Nat.log2 2 = 1 ∧ Nat.log2 3 = 1 ∧ Nat.log2 4 = 2 ∧ Nat.log2 5 = 2 := by
    decide
  have hL : ∀ m : SUSYOccamModel, susyOccamEncoder.descLen m =
      match m with
      | .sm3 => 3 | .unconstrainedMSSM => 5 | .minNonSusySU5 => 5
      | .minSusySU5_freeMSusy => 7 | .minSusySU5_MZ_deg => 9 | .minSusySU5_1TeV_deg => 9
      | .minSusySU5_10TeV_deg => 11 | .minSusySU5_100TeV_deg => 11
      | .minSusySU5_1TeV_heavySf100TeV => 9 := by
    intro m; cases m <;>
      simp [susyOccamEncoder_descLen, susyModelStructCode, hlog.1, hlog.2.1, hlog.2.2.1,
        hlog.2.2.2.1, hlog.2.2.2.2]
  have hrem : remainingAlphaOf susyOccamEncoder (1 / 20) allSUSYOccamModels =
      (1 / 20 : ℚ) * (817 / 1024) := by
    simp only [remainingAlphaOf, allSUSYOccamModels, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hL]
    norm_num
  refine ⟨⟨hnd, hkraft, by rw [hrem]; norm_num, by rw [hrem]; norm_num⟩, ?_, ?_⟩
  · simp only [alphaShare, hL]; norm_num
  · simp only [allSUSYAuditRows, allSUSYOccamModels, auditRowOf, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil, hL]
    decide +kernel

/-! ## 3. Top-Level Master Certificate -/

/-- **Master Certificate for MSSM & Minimal SUSY `SU(5)` 2-Loop Unification and Occam Audit:**
bundles every headline theorem across all six modules of `SUSYUnificationOccam/`:
1. First-principles derivation of MSSM & Split-SUSY 1- & 2-loop gauge betas (`(33/5, 1, -3)`,
   `B_{ij}`, Yukawa-into-gauge `(26/5, 6, 4)`, `(14/5, 6, 4)`, `(18/5, 2, 0)`, Split-SUSY
   `(9/2, -7/6, -5)`), 1- & 2-loop Yukawa betas, and explicit `MS̄ → DR̄` shifts `(0, -1/(6π), -1/(4π))`.
2. Certified 2-loop RK4 running (`< 10⁻⁶` step-halving difference), 1-loop `1 TeV` sanity check (`≈ 0.110`),
   all six degenerate `M_SUSY ∈ {M_Z, 1 TeV, 2.2 TeV, 10 TeV, 30 TeV, 100 TeV}` benchmarks, actual
   3-regime 2-loop Split-SUSY run (`α_s = 0.11697, -1.14σ`), heavy GUT threshold sensitivity, and
   non-SUSY `SU(5)` `> 4.9`-unit miss.
3. Exact output-side `Parameters.paramsOn` dichotomy on `Obs 3` (fixed `M_SUSY`: `2/1`, `volume = 0`;
   free `M_SUSY`: `3/0`, `volume ≠ 0`) and derived 1-loop `Obs 4` (`tan β` and `Δ_b`, with exact
   `g₃` and `y_t` signs giving `y_b(M_Z)/y_τ(M_Z) ∈ (3/2, 5/2)`).
4. Certified 2-loop `b–τ` ratios across `tan β ∈ {3/2, 2, 10, 45, 50}` at explicit `Δ_b = 0` plus
   finite-threshold witness `Δ_b = -0.22`, and `d = 6` / `d = 5` proton decay audits against
   `.rawDirect` Super-K limits across `M_Z, 1 TeV, 10 TeV, 30 TeV, 100 TeV`, and Split-SUSY.
5. Constructive prefix-free Kraft Occam audit with computed executable verdicts and strict
   `rawDirect` vs. `modelInferred` provenance separation. -/
theorem susy_unification_occam_master :
    -- 1. First-principles MSSM & Split-SUSY betas and MSbar -> DRbar conversion
    ((∀ i : Fin 3, mssmB1Derived i = (![33 / 5, 1, -3] : Fin 3 → ℚ) i) ∧
     (∀ i j : Fin 3, mssmB2FromComponents i j =
       (!![199 / 25, 27 / 5, 88 / 5;
            9 / 5,   25,     24;
           11 / 5,   9,      14] : Matrix (Fin 3) (Fin 3) ℚ) i j) ∧
     (∀ i : Fin 3,
       mssmYukawaTopGaugeCoeff i = (![26 / 5, 6, 4] : Fin 3 → ℚ) i ∧
       mssmYukawaBotGaugeCoeff i = (![14 / 5, 6, 4] : Fin 3 → ℚ) i ∧
       mssmYukawaTauGaugeCoeff i = (![18 / 5, 2, 0] : Fin 3 → ℚ) i) ∧
     (∀ i : Fin 3, splitSusyB1Derived i = (![9 / 2, -(7 / 6), -5] : Fin 3 → ℚ) i) ∧
     (∀ invA : Fin 3 → ℝ,
       msbarToDrbarReal invA 0 = invA 0 ∧
       msbarToDrbarReal invA 1 = invA 1 - 1 / (6 * Real.pi) ∧
       msbarToDrbarReal invA 2 = invA 2 - 1 / (4 * Real.pi))) ∧
    -- 2. Certified 2-loop degenerate & Split-SUSY running, 1-loop sanity check, non-SUSY miss
    (unifiesWithin bmSpecMZ.endState (1 / 1000) ∧
     unifiesWithin bmSpec1TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec2p2TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec10TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec15TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec30TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec100TeV.endState (1 / 1000) ∧
     unifiesWithin bmSplitEnd (1 / 1000) ∧
     |splitSusyZScoreAlphaS| < 12 / 10 ∧
     (109 / 1000 < oneLoopAlphaSPredAtTS (23948 / 10000) ∧
      oneLoopAlphaSPredAtTS (23948 / 10000) < 111 / 1000) ∧
     49 / 10 < alphaInvOfLoop smNonSusyCrossingState.g1sq - alphaInvOfLoop smNonSusyCrossingState.g3sq) ∧
    -- 3. Exact output-side Parameters.paramsOn dichotomy on Obs 3 and derived Obs 4
    ((paramsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 2 ∧
      predictionsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 1 ∧
      volume (susyFixedMSusyObs3Map (2 / 5) '' susyFixedDomain (2 / 5)) = 0) ∧
     (paramsOn susyFreeMSusyObs3Map susyFreeDomain = 3 ∧
      predictionsOn susyFreeMSusyObs3Map susyFreeDomain = 0 ∧
      volume (susyFreeMSusyObs3Map '' susyFreeDomain) ≠ 0) ∧
     (paramsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) = 2 ∧
      paramsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) = 3 ∧
      paramsOn susyFreeObs4Map susyFreeObs4Domain = 4 ∧
      (3 / 2 : ℝ) < btauRatioOneLoopDerived 25 5 (2 / 5) 10 ∧
      btauRatioOneLoopDerived 25 5 (2 / 5) 10 < 5 / 2)) ∧
    -- 4. Certified 2-loop b-tau (Delta_b = 0 vs -0.22), d=6 / d=5 proton decay & HMY 15 TeV link
    (((77 / 100 : ℝ) < yukawaRatioReal (mssmBTauAtGUT 10 0).ybsq (mssmBTauAtGUT 10 0).ytausq ∧
      yukawaRatioReal (mssmBTauAtGUT 10 0).ybsq (mssmBTauAtGUT 10 0).ytausq < 78 / 100 ∧
      (122 / 100 : ℝ) < yukawaRatioReal (mssmBTauAtGUT 50 (-(22 / 100))).ybsq
        (mssmBTauAtGUT 50 (-(22 / 100))).ytausq) ∧
     (superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (1526 * 10 ^ 13) (2505 / 100) (5 / 2) ∧
      superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
      superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (1422 * 10 ^ 13) (2673 / 100) (5 / 2) ∧
      tauDim6Pi0Yr (10 ^ 14) 42 (5 / 2) < superK2020ProtonPi0Limit.bound ∧
      (∀ mHc tanB : ℚ, 0 < mHc → mHc ≤ 2 * 10 ^ 16 → 2 ≤ tanB →
        tauDim5KnuYr ⟨"deg", true, true, mHc, 1000, 1000, tanB⟩ < superK2014ProtonKnuLimit.bound) ∧
      superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Deg15TeV_tb2_HcLinked ∧
      superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Split1TeV100TeV_tb10)) ∧
    -- 5. Constructive Prefix-Free Kraft Occam Audit & strict provenance separation
    ((allSUSYOccamModels.map fun m => (2 : ℚ)⁻¹ ^ susyOccamEncoder.descLen m).sum ≤ 1 ∧
     0 < remainingAlphaOf susyOccamEncoder (1 / 20) allSUSYOccamModels ∧
     susyOccamEncoder.descLen .sm3 < susyOccamEncoder.descLen .minSusySU5_freeMSusy ∧
     (susyAuditInputs.filter fun x => isRawDirectProv x.provenance).length = 2 ∧
     (susyAuditInputs.filter fun x => !isRawDirectProv x.provenance).length = 4) := by
  have hB := mssm_gauge_betas_derived
  have hSB := split_susy_gauge_betas_derived
  have hR := mssm_two_loop_running_certified
  have hSR := split_susy_two_loop_running_certified
  have h1L := mssm_1loop_and_gut_threshold_sensitivity
  have hNS := nonsusy_su5_two_loop_miss_certified
  have hP3 := susy_su5_obs3_paramsOn_dichotomy
  have hP4 := susy_su5_obs4_tanBeta_paramsOn
  have hP4S := btauRatioOneLoopDerived_sanity
  have hBT := mssm_btau_running_certified
  have hD6 := dim6_proton_decay_certified
  have hD5 := dim5_proton_decay_certified
  have h15 := dim5_15TeV_hc_threshold_linked_certified
  have hK := susy_occam_kraft_audit
  have hPr := susy_audit_provenance_strictly_separated
  exact ⟨⟨hB.1, fun i j => (hB.2.1 i j).2, hB.2.2, hSB.1, fun invA => (msbar_to_drbar_exact invA).2.1⟩,
    ⟨hR.2.1.1, hR.2.1.2.1, hR.2.1.2.2.1, hR.2.1.2.2.2.1, hR.2.1.2.2.2.2.1, hR.2.1.2.2.2.2.2.1,
     hR.2.1.2.2.2.2.2.2, hSR.1, hSR.2.2.1, h1L.1, hNS.2.1⟩,
    ⟨hP3.1, hP3.2, hP4.1.1, hP4.2.1.1, hP4.2.2.1.1, hP4S.2.2.1, hP4S.2.2.2⟩,
    ⟨⟨hBT.2.2.1.1, hBT.2.2.1.2, hBT.2.2.2.2.2.1.1⟩,
     ⟨hD6.2.2.2.2.2.1, h15.2.2.2.2.1, hD6.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hD6.2.2.1,
      fun mHc tanB h1 h2 h3 => (hD5.2.2.1 mHc tanB h1 h2 h3).2,
      h15.2.2.2.2.2.2.1, hD5.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨hK.1.2.1, hK.1.2.2.1, hK.2.1.2.2.2.2.2.2.2.1, hPr.1, hPr.2.1⟩⟩

end EverythingIsALie.Occam.SUSYUnificationOccam
