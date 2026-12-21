/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Parameters.CorePhysicsParameters
import EverythingIsALie.Predictivity.JacobianPredictivityRank
import EverythingIsALie.Predictivity.CosmoAndAxionJacobianRank
import EverythingIsALie.Predictivity.FutureTestabilityOfPredictiveModels

/-!
# Output-Side Parameter Counts, Multi-Sector Predictivity, and What Experiments Through 2045 Can Decide

- **Multi-Sector Compiler and Output-Side Counts:** Deterministic compiler
  `CompiledMultiSectorSpec → compiledObsMap` (physical slow-roll, cross-sector PQ–seesaw coupling,
  constant-oracle exclusion) together with the output-side `paramsOn`/`predictionsOn` analysis on
  the fixed 10 pre-registered measured observables `MeasuredObs2025 := EverythingIsALie.Parameters.Obs 10`
  (5 NuFIT 6.0 IC24 + 2 ACT/Planck `(A_s, n_s)` + 3 PDG 2024 gauge), strictly separated from partial
  upper bounds (`Σm_ν`, `r`) and unmeasured future tests (`m_{ββ}`, `δ_CP`, `α₂₁, α₃₁`, axion
  `(m_a, g_{aγγ})`), with two-sided parameter-count bounds and proof that coupled SMASH's local
  `+6` is an upper bound while on `MeasuredObs2025` it has `paramsOn = 10` (`predictionsOn = 0`).
  All catalog theorems are scoped strictly to `CompiledMultiSectorSpec`.
-/

namespace EverythingIsALie.Statements.MultiSectorMeasuredPredictivity
open SymmetryPhysics.Gauge.RG
open EverythingIsALie.Predictivity
open SymmetryPhysics.Gauge Matrix EverythingIsALie.Data
noncomputable section

/-! ### 1. Models Ruled Out by 2025 Data vs. Surviving Predictive Models (`SurvivingPredictiveSectorsSummary`) -/

/-- Models ruled out by 2025 data versus surviving predictive models
(`A₁/A₂`, `R²`, QCD axion). -/
def SurvivingPredictiveSectorsSummary : Prop :=
  ((sectorJacobianPredCount gutSingleScaleJacobian = 1 ∧ ∀ p : Fin 2 → ℝ, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p)) ∧
    (sectorJacobianPredCount su5Min5HJacobian = 3 ∧ ∀ y : Fin 3 → ℚ, let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]; ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧ (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000)) ∧
    (sectorJacobianPredCount so10Min10HJacobian = 3 ∧ (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV) ∧
    ((∀ J : Matrix (Fin 10) (Fin 8) ℚ, (2 : ℤ) ≤ sectorJacobianPredCount J) ∧
      (∀ Au Bu Cu Ad Bd Cd mu mc mt md ms mb : ℝ, 0 < Au → 0 < Bu → 0 < Cu → 0 < Ad → 0 < Bd → 0 < Cd → InPDG2024QuarkMassRatioBox mu mc mt md ms mb →
        (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Au Bu Cu).det = (x - mu) * (x + mc) * (x - mt)) →
        (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Ad Bd Cd).det = (x - md) * (x + ms) * (x - mb)) →
        ∀ u d : Fin 3 → ℝ, fritzschMatrix Au Bu Cu *ᵥ u = (-mc) • u → u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → fritzschMatrix Ad Bd Cd *ᵥ d = mb • d →
        d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 → ∀ z₀ z₁ z₂ : ℂ, ‖z₀‖ = 1 → ‖z₁‖ = 1 → ‖z₂‖ = 1 → ¬ (‖(u 0 : ℂ) * z₀ * (d 0 : ℂ) + (u 1 : ℂ) * z₁ * (d 1 : ℂ) + (u 2 : ℂ) * z₂ * (d 2 : ℂ)‖ ≤ 45 / 1000))) ∧
    (sectorJacobianPredCount quarticInflationJacobian = 2 ∧ ∀ p : Fin 1 → ℝ, pactlb2025.rMax95 < quarticInflationObsMap p 2) ∧
    (∀ t : ThreeZeroTriple, ∀ M U m1sq m2sq m3sq, SatisfiesThreeZero t M → ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ∧
    (∀ c : TwoZeroClass, ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) ↔ (c = .A1 ∨ c = .A2)))) ∧
  (HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage)) gjlMassA1Preimage ∧ Matrix.rank (gjlNuJacobianAt gjlMassA1Preimage) = 5 ∧ jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage) = 4 ∧
    MatchesNuFIT60IC24DESI (gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage)) pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1 ∧ effectiveMajoranaMass massA1 = 0 ∧ effectiveMajoranaMass massA2 = 0 ∧
    (∀ M U m1sq m2sq m3sq, MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq → M 0 0 = 0 → (594 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ∧ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 727 / 10000)) ∧
  (HasFDerivAt starobinsky2ParamObsMap (ratJacobianCLM starobinsky2ParamJacobian) starobinsky2ParamWitness ∧ sectorJacobianPredCount starobinsky2ParamJacobian = 1 ∧
    HasFDerivAt starobinskyObsMap (ratJacobianCLM starobinskyJacobian) starobinskyWitness ∧ sectorJacobianPredCount starobinskyJacobian = 2 ∧ starobinskyObsMap starobinskyWitness 2 < pactlb2025.rMax95 ∧
    (∀ N : ℝ, N ≠ 0 → starobinskyR N = 3 * (1 - starobinskyNs N) ^ 2) ∧ (∀ N : ℝ, (50 : ℝ) ≤ N → N ≤ 64 → (12 / 4096 : ℝ) ≤ starobinskyR N ∧ starobinskyR N ≤ 12 / 2500)) ∧
  ((∀ p : Fin 1 → ℝ, HasFDerivAt pqAxionBandObsMap (ratJacobianCLM pqAxionBandJacobian) p) ∧ sectorJacobianPredCount pqAxionBandJacobian = 1 ∧
    HasFDerivAt pqAxionObsMap (ratJacobianCLM pqAxionJacobian) pqAxionWitness ∧ sectorJacobianPredCount pqAxionJacobian = 2 ∧ (∀ p : Fin 2 → ℝ, pqAxionObsMap p 3 = 0))

theorem positive_predictivity_landscape_2025_proved : SurvivingPredictiveSectorsSummary := by
  have hM := predictive_models_future_closure_master; have hA1 := gjlObsMap_massA1_hasFDerivAt_and_rank_five
  have hQ := quartic_inflation_jacobian_predCount_and_falsification; have hS1 := starobinsky_jacobian_predCount_and_data
  have hS2 := starobinsky_twoParam_jacobian_predCount; have hAx1 := pqAxion_without_strongCP_naturalness_predCount_eq_one; have hAx2 := pqAxion_jacobian_predCount_and_predictions
  exact ⟨⟨hM.1.1, hM.1.2.1, hM.1.2.2.1, hM.1.2.2.2.1, ⟨hQ.2.2.1, fun p => (hQ.2.2.2 p).2.2.1⟩, hM.1.2.2.2.2.1, hM.1.2.2.2.2.2⟩,
    ⟨hA1.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.1, hA1.2.2.1, hM.2.1.2.2.2.1, hM.2.1.2.2.2.2.1, fun M U m1 m2 m3 hOsc h00 => let hW := mee_zero_nufit60_ic24_sharp_mass_window hOsc h00; ⟨hW.2.2.1, hW.2.2.2⟩⟩,
    ⟨hS2.1, hS2.2.2.1, hS1.1, hS1.2.2.1, hS1.2.2.2.2.1, hM.2.2.1.1, hM.2.2.1.2.1⟩, ⟨hAx1.1, hAx1.2.2.1, hAx2.1, hAx2.2.2.1, hAx2.2.2.2.1⟩⟩

/-! ### 2. What Experiments Through 2045 Can Decide (`FutureExperimentalClosureTarget`) -/

def FutureExperimentalClosureTarget : Prop :=
  ((∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ), SatisfiesTwoZero c M → 0 < effectiveMajoranaMass M → FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq) ∧
    (∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ), SatisfiesTwoZero c M → Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 594 / 10000 → ¬ (MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq ∧ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000))) ∧
  ((∀ N : ℝ, 0 < N → N ≤ 77 → ¬ (starobinskyR N ≤ litebirdCMB.rMax95)) ∧ (∀ N : ℝ, 0 < N → starobinskyNs N ≤ 979 / 1000 → ¬ (starobinskyR N ≤ cmbs4CMB.rMax95)))
theorem closure_dichotomy_2026_2045_proved : FutureExperimentalClosureTarget :=
  let hM := predictive_models_future_closure_master
  ⟨⟨hM.2.1.1, fun c M U m1 m2 m3 hSat hLe => hM.2.1.2.2.1 c M U m1 m2 m3 hSat (Or.inl hLe)⟩, ⟨hM.2.2.1.2.2.1, hM.2.2.1.2.2.2⟩⟩

/-! ### 3. Deterministic Multi-Sector Compiler with Real Slow-Roll & Cross-Sector Coupling -/

inductive NuSectorSpec | genericMajorana | gjlComplexSingletA1 deriving DecidableEq
inductive InfSectorSpec | genericSlowRoll | starobinskyR2 | quarticPhi4 deriving DecidableEq
inductive GaugeSectorSpec | smGauge | su5SingleScale | su5Split24F deriving DecidableEq
inductive AxionSectorSpec | none | pqLabBand | pqWithThetaBar deriving DecidableEq
inductive CrossSectorCoupling | decoupled | sharedPQSeesaw deriving DecidableEq
structure CompiledMultiSectorSpec where
  nu : NuSectorSpec
  inf : InfSectorSpec
  gauge : GaugeSectorSpec
  axion : AxionSectorSpec
  coupling : CrossSectorCoupling
  deriving DecidableEq
abbrev nuParamDim : NuSectorSpec → ℕ | .genericMajorana => 9 | .gjlComplexSingletA1 => 11
abbrev infParamDim : InfSectorSpec → ℕ | .genericSlowRoll => 3 | .starobinskyR2 => 2 | .quarticPhi4 => 1
abbrev gaugeParamDim : GaugeSectorSpec → ℕ | .smGauge => 3 | .su5SingleScale => 2 | .su5Split24F => 3
abbrev axionParamDim : AxionSectorSpec → ℕ | .none => 0 | .pqLabBand => 1 | .pqWithThetaBar => 1
abbrev axionObsDim : AxionSectorSpec → ℕ | .none => 0 | .pqLabBand => 2 | .pqWithThetaBar => 3
abbrev compiledParamDim (S : CompiledMultiSectorSpec) : ℕ := ((nuParamDim S.nu + infParamDim S.inf) + gaugeParamDim S.gauge) + axionParamDim S.axion
abbrev compiledObsDim (S : CompiledMultiSectorSpec) : ℕ := ((9 + 3) + 3) + axionObsDim S.axion
def hasThetaBarObservable (S : CompiledMultiSectorSpec) : Prop := 2 < axionObsDim S.axion
theorem hasThetaBarObservable_iff (S : CompiledMultiSectorSpec) : hasThetaBarObservable S ↔ S.axion = .pqWithThetaBar := by rcases S with ⟨_, _, _, ax, _⟩; cases ax <;> simp [hasThetaBarObservable]
private def prodMap {p₁ p₂ o₁ o₂ : ℕ} (f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)) (f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)) (x : Fin (p₁ + p₂) → ℝ) : Fin (o₁ + o₂) → ℝ :=
  fun i => match finSumFinEquiv.symm i with | Sum.inl i₁ => f₁ (fun j => x (finSumFinEquiv (Sum.inl j))) i₁ | Sum.inr i₂ => f₂ (fun j => x (finSumFinEquiv (Sum.inr j))) i₂
private def prodPt {p₁ p₂ : ℕ} (x₁ : Fin p₁ → ℝ) (x₂ : Fin p₂ → ℝ) : Fin (p₁ + p₂) → ℝ := fun j => Sum.elim x₁ x₂ (finSumFinEquiv.symm j)
private def prodJac {p₁ p₂ o₁ o₂ : ℕ} (J₁ : Matrix (Fin o₁) (Fin p₁) ℝ) (J₂ : Matrix (Fin o₂) (Fin p₂) ℝ) : Matrix (Fin (o₁ + o₂)) (Fin (p₁ + p₂)) ℝ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂)
private lemma prodMap_castAdd {p₁ p₂ o₁ o₂ : ℕ} (f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)) (f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)) (x : Fin (p₁ + p₂) → ℝ) (i : Fin o₁) : prodMap f₁ f₂ x (Fin.castAdd o₂ i) = f₁ (fun j => x (Fin.castAdd p₂ j)) i := by simp [prodMap, finSumFinEquiv_apply_left]
private lemma prodMap_natAdd {p₁ p₂ o₁ o₂ : ℕ} (f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)) (f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)) (x : Fin (p₁ + p₂) → ℝ) (i : Fin o₂) : prodMap f₁ f₂ x (Fin.natAdd o₁ i) = f₂ (fun j => x (Fin.natAdd p₁ j)) i := by simp [prodMap, finSumFinEquiv_apply_right]
private lemma prodPt_castAdd {p₁ p₂ : ℕ} (x₁ : Fin p₁ → ℝ) (x₂ : Fin p₂ → ℝ) (j : Fin p₁) : prodPt x₁ x₂ (Fin.castAdd p₂ j) = x₁ j := by simp [prodPt]
private lemma prodPt_natAdd {p₁ p₂ : ℕ} (x₁ : Fin p₁ → ℝ) (x₂ : Fin p₂ → ℝ) (j : Fin p₂) : prodPt x₁ x₂ (Fin.natAdd p₁ j) = x₂ j := by simp [prodPt]
/-- Real 3-parameter single-field slow-roll observable map `(V_*, ε_V, η_V) ↦ (A_s, n_s, r)`. -/
noncomputable def genericSlowRollObsMap (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 0 / (24 * Real.pi ^ 2 * p 1), 1 - 6 * p 1 + 2 * p 2, 16 * p 1]
noncomputable def genericSlowRollWitness : Fin 3 → ℝ := ![24 * Real.pi ^ 2 / 1000, 1 / 1000, -(13 / 1000)]
noncomputable def genericSlowRollJac : Matrix (Fin 3) (Fin 3) ℝ := !![1000 / (24 * Real.pi ^ 2), -1000, 0; 0, -6, 2; 0, 16, 0]
def nuObsMap : (s : NuSectorSpec) → (Fin (nuParamDim s) → ℝ) → (Fin 9 → ℝ) | .genericMajorana => genericMajoranaObsMap | .gjlComplexSingletA1 => gjlInvObsMap
def infObsMap : (s : InfSectorSpec) → (Fin (infParamDim s) → ℝ) → (Fin 3 → ℝ) | .genericSlowRoll => genericSlowRollObsMap | .starobinskyR2 => starobinsky2ParamObsMap | .quarticPhi4 => quarticInflationObsMap
def gaugeObsMap : (s : GaugeSectorSpec) → (Fin (gaugeParamDim s) → ℝ) → (Fin 3 → ℝ) | .smGauge => smGaugeObsMap | .su5SingleScale => fun p => smGaugeObsMap (gutSingleScaleMap p) | .su5Split24F => fun p => smGaugeObsMap (gutSplitThresholdMap p)
def axionObsMap : (s : AxionSectorSpec) → (Fin (axionParamDim s) → ℝ) → (Fin (axionObsDim s) → ℝ) | .none => fun _ i => Fin.elim0 i | .pqLabBand => pqAxionBandObsMap | .pqWithThetaBar => pqAxionBandWithStrongCPObsMap
def axionPQScale : (s : AxionSectorSpec) → (Fin (axionParamDim s) → ℝ) → ℝ | .none, _ => 1 | .pqLabBand, p => p 0 | .pqWithThetaBar, p => p 0
def scaleNuParams : (s : NuSectorSpec) → ℝ → (Fin (nuParamDim s) → ℝ) → (Fin (nuParamDim s) → ℝ) | .genericMajorana, x, p => fun j => x * p j | .gjlComplexSingletA1, x, p => fun j => if j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 then x⁻¹ * p j else p j
def decoupledObsMap (S : CompiledMultiSectorSpec) : (Fin (compiledParamDim S) → ℝ) → (Fin (compiledObsDim S) → ℝ) := prodMap (prodMap (prodMap (nuObsMap S.nu) (infObsMap S.inf)) (gaugeObsMap S.gauge)) (axionObsMap S.axion)
def applyCoupling (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : Fin (compiledParamDim S) → ℝ := match S.coupling with
  | .decoupled => p
  | .sharedPQSeesaw => fun j => if h : j.1 < nuParamDim S.nu then scaleNuParams S.nu (axionPQScale S.axion (fun k => p (Fin.natAdd _ k))) (fun k => p (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ k)))) ⟨j.1, h⟩ else p j
def compiledObsMap (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : Fin (compiledObsDim S) → ℝ := decoupledObsMap S (applyCoupling S p)
def nuObsSlice (S : CompiledMultiSectorSpec) (y : Fin (compiledObsDim S) → ℝ) : Fin 9 → ℝ := fun i => y (Fin.castAdd (axionObsDim S.axion) (Fin.castAdd 3 (Fin.castAdd 3 i)))
def infObsSlice (S : CompiledMultiSectorSpec) (y : Fin (compiledObsDim S) → ℝ) : Fin 3 → ℝ := fun i => y (Fin.castAdd (axionObsDim S.axion) (Fin.castAdd 3 (Fin.natAdd 9 i)))
def gaugeObsSlice (S : CompiledMultiSectorSpec) (y : Fin (compiledObsDim S) → ℝ) : Fin 3 → ℝ := fun i => y (Fin.castAdd (axionObsDim S.axion) (Fin.natAdd (9 + 3) i))
def invSMGaugeObs (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![(3 / 5 : ℝ) * y 0 * (1 - y 1), y 0 * y 1, y 2]
private lemma applyCoupling_ge_nu (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) (j : Fin (compiledParamDim S)) (hj : nuParamDim S.nu ≤ j.1) : applyCoupling S p j = p j := by cases hc : S.coupling <;> simp [applyCoupling, hc, Nat.not_lt.mpr hj]
private lemma nuSlice_decoupled (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : nuObsSlice S (decoupledObsMap S p) = nuObsMap S.nu (fun j => p (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ j)))) := by ext i; simp only [nuObsSlice, decoupledObsMap, prodMap_castAdd]
private lemma infSlice_compiled (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : infObsSlice S (compiledObsMap S p) = infObsMap S.inf (fun j => p (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ j)))) := by ext i; simp only [infObsSlice, compiledObsMap, decoupledObsMap, prodMap_castAdd, prodMap_natAdd]; congr 1; ext j; exact applyCoupling_ge_nu S p _ (by dsimp; omega)
private lemma gaugeSlice_compiled (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : gaugeObsSlice S (compiledObsMap S p) = gaugeObsMap S.gauge (fun j => p (Fin.castAdd _ (Fin.natAdd _ j))) := by ext i; simp only [gaugeObsSlice, compiledObsMap, decoupledObsMap, prodMap_castAdd, prodMap_natAdd]; congr 1; ext j; exact applyCoupling_ge_nu S p _ (by dsimp; omega)
/-- **Published 2025 Bounds Only** (NuFIT 6.0 IC24 + DESI, ACT+Planck+BICEP 2025, PDG 2024 gauge). -/
def ClearsPublished2025Bounds (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : Prop :=
  let y := compiledObsMap S p
  (∃ M U m1sq m2sq m3sq, nuObsSlice S y = invObsChart9 M ∧ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ∧
  (0 < infObsSlice S y 0 ∧ (957 / 1000 : ℝ) ≤ infObsSlice S y 1 ∧ infObsSlice S y 1 ≤ 979 / 1000 ∧ 0 ≤ infObsSlice S y 2 ∧ infObsSlice S y 2 < pactlb2025.rMax95) ∧ InPDG2024GaugeBoxReal (invSMGaugeObs (gaugeObsSlice S y))
/-- **Prospective 2026–2045 Null Projections Only** (`0νββ` / `Σm_ν ≤ 0.0594 eV`, CMB-S4 `r ≤ 0.001`), strictly separated. -/
def ClearsProspective2045NullBounds (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : Prop :=
  let y := compiledObsMap S p
  (∃ M U m1sq m2sq m3sq, nuObsSlice S y = invObsChart9 M ∧ MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq ∧ (0 < effectiveMajoranaMass M ∨ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 594 / 10000)) ∧ infObsSlice S y 2 ≤ cmbs4CMB.rMax95
/-- Point-Jacobian catalog ceilings (complemented by output-side `OutputSideMeasuredCeiling` in Section 6). -/
def Compiled2025PredictivityCeiling : Prop := ∀ (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) (J : Matrix (Fin (compiledObsDim S)) (Fin (compiledParamDim S)) ℝ), ¬ hasThetaBarObservable S → HasFDerivAt (compiledObsMap S) (matrixRealCLM J) p → ClearsPublished2025Bounds S p → jacobianPredCount J ≤ 0
def Compiled2045ProjectionCeiling : Prop := ∀ (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) (J : Matrix (Fin (compiledObsDim S)) (Fin (compiledParamDim S)) ℝ), ¬ hasThetaBarObservable S → HasFDerivAt (compiledObsMap S) (matrixRealCLM J) p → ClearsPublished2025Bounds S p → ClearsProspective2045NullBounds S p → jacobianPredCount J ≤ 0
def Compiled2045PreRegisteredCounterexample : Prop := ∃ (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) (J : Matrix (Fin (compiledObsDim S)) (Fin (compiledParamDim S)) ℝ), ¬ hasThetaBarObservable S ∧ HasFDerivAt (compiledObsMap S) (matrixRealCLM J) p ∧ ClearsPublished2025Bounds S p ∧ ClearsProspective2045NullBounds S p ∧ 0 < jacobianPredCount J
theorem compiled2045_preregistered_counterexample_iff : Compiled2045PreRegisteredCounterexample ↔ ¬ Compiled2045ProjectionCeiling := by
  unfold Compiled2045PreRegisteredCounterexample Compiled2045ProjectionCeiling
  exact ⟨fun ⟨S, p, J, hT, hFD, h25, h45, hPos⟩ hAll => absurd (hAll S p J hT hFD h25 h45) (not_le.mpr hPos), fun hN => by by_contra hNo; exact hN fun S p J hT hFD h25 h45 => le_of_not_gt fun hP => hNo ⟨S, p, J, hT, hFD, h25, h45, hP⟩⟩

/-! ### 4. Slow-Roll Physics Map, Decoupled Witnesses & Anti-Constant-Oracle Exclusion -/

private theorem prodMap_hasFDerivAt {p₁ p₂ o₁ o₂ : ℕ} {f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)} {f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)} {J₁ : Matrix (Fin o₁) (Fin p₁) ℝ} {J₂ : Matrix (Fin o₂) (Fin p₂) ℝ} {x₁ : Fin p₁ → ℝ} {x₂ : Fin p₂ → ℝ} (h₁ : HasFDerivAt f₁ (matrixRealCLM J₁) x₁) (h₂ : HasFDerivAt f₂ (matrixRealCLM J₂) x₂) :
    HasFDerivAt (prodMap f₁ f₂) (matrixRealCLM (prodJac J₁ J₂)) (prodPt x₁ x₂) := by
  let pL : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₁ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inl j))
  let pR : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₂ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inr j))
  have hL := (show HasFDerivAt f₁ _ (pL (prodPt x₁ x₂)) by rwa [show pL (prodPt x₁ x₂) = x₁ by ext j; simp [pL, prodPt]]).comp (prodPt x₁ x₂) pL.hasFDerivAt
  have hR := (show HasFDerivAt f₂ _ (pR (prodPt x₁ x₂)) by rwa [show pR (prodPt x₁ x₂) = x₂ by ext j; simp [pR, prodPt]]).comp (prodPt x₁ x₂) pR.hasFDerivAt
  rw [show matrixRealCLM (prodJac J₁ J₂) = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L matrixRealCLM (prodJac J₁ J₂)) by ext v i; rfl, hasFDerivAt_pi]
  intro i; cases hEq : finSumFinEquiv.symm i with
  | inl i₁ => exact (((ContinuousLinearMap.proj i₁).hasFDerivAt.comp _ hL).congr_fderiv <| ContinuousLinearMap.ext fun v => by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixRealCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, prodJac, Matrix.reindex_apply, Matrix.submatrix_apply, hEq]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [pL, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pL])
  | inr i₂ => exact (((ContinuousLinearMap.proj i₂).hasFDerivAt.comp _ hR).congr_fderiv <| ContinuousLinearMap.ext fun v => by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixRealCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, prodJac, Matrix.reindex_apply, Matrix.submatrix_apply, hEq]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [pR, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pR])
private lemma prodJac_rank {p₁ p₂ o₁ o₂ : ℕ} (J₁ : Matrix (Fin o₁) (Fin p₁) ℝ) (J₂ : Matrix (Fin o₂) (Fin p₂) ℝ) : Matrix.rank (prodJac J₁ J₂) = Matrix.rank J₁ + Matrix.rank J₂ := by rw [prodJac, matrix_rank_reindex, (jacobianPredCount_blockDiag_add J₁ J₂).1]
private lemma prodJac4_rank {p₁ p₂ p₃ p₄ o₁ o₂ o₃ o₄ : ℕ} (J₁ : Matrix (Fin o₁) (Fin p₁) ℝ) (J₂ : Matrix (Fin o₂) (Fin p₂) ℝ) (J₃ : Matrix (Fin o₃) (Fin p₃) ℝ) (J₄ : Matrix (Fin o₄) (Fin p₄) ℝ) : Matrix.rank (prodJac (prodJac (prodJac J₁ J₂) J₃) J₄) = Matrix.rank J₁ + Matrix.rank J₂ + Matrix.rank J₃ + Matrix.rank J₄ := by rw [prodJac_rank, prodJac_rank, prodJac_rank]
private lemma rank_eq_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hDet : M.det ≠ 0) : Matrix.rank M = n := by
  have h1 : (M * M⁻¹).rank = n := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet), Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_left M M⁻¹; have h3 : M.rank ≤ n := (by simpa [Fintype.card_fin] using Matrix.rank_le_card_height M); omega
private lemma rank_eq_of_left_inv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ) (hLJ : L * J = 1) : Matrix.rank J = n := by
  have h1 : (L * J).rank = n := by rw [hLJ, Matrix.rank_one]; simp
  have h2 := Matrix.rank_mul_le_right L J; have h3 : J.rank ≤ n := (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width J); omega
private lemma axNone_hasFDeriv : HasFDerivAt (axionObsMap .none) (matrixRealCLM (0 : Matrix (Fin 0) (Fin 0) ℝ)) Fin.elim0 := (hasFDerivAt_const _ _).congr_fderiv (ContinuousLinearMap.ext fun _ => funext fun i => Fin.elim0 i)
private lemma pqAxionBand_eq_clm : pqAxionBandObsMap = fun y => ratJacobianCLM pqAxionBandJacobian y := by funext y; ext i; fin_cases i <;> simp [pqAxionBandObsMap, ratJacobianCLM, pqAxionBandJacobian, Matrix.mulVec, dotProduct]

/-- **Physical Slow-Roll Map:** `HasFDerivAt`, `det ≠ 0`, `rank = 3`, `predCount = 0` from `(V_*, ε_V, η_V) ↦ (A_s, n_s, r)`. -/
theorem genericSlowRoll_jacobian_rank_eq_three :
    HasFDerivAt genericSlowRollObsMap (matrixRealCLM genericSlowRollJac) genericSlowRollWitness ∧ genericSlowRollJac.det ≠ 0 ∧ Matrix.rank genericSlowRollJac = 3 ∧ jacobianPredCount genericSlowRollJac = 0 := by
  have hPiNe : (24 * Real.pi ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
  have hFD : HasFDerivAt genericSlowRollObsMap (matrixRealCLM genericSlowRollJac) genericSlowRollWitness := by
    rw [show matrixRealCLM genericSlowRollJac = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L matrixRealCLM genericSlowRollJac) by ext v i; rfl, hasFDerivAt_pi]
    intro i; have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := genericSlowRollWitness); have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := genericSlowRollWitness); have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := genericSlowRollWitness); fin_cases i
    exacts [(((h0.mul ((hasFDerivAt_inv (by simp [genericSlowRollWitness])).comp genericSlowRollWitness h1)).const_mul (24 * Real.pi ^ 2)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [genericSlowRollObsMap, div_eq_mul_inv]; ring)).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, genericSlowRollJac, genericSlowRollWitness, dotProduct, Fin.sum_univ_three]; field_simp [hPiNe]; ring),
      (((hasFDerivAt_const (1 : ℝ) _).sub (h1.const_mul 6)).add (h2.const_mul 2)).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, genericSlowRollJac, dotProduct, Fin.sum_univ_three]),
      (h1.const_mul 16).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, genericSlowRollJac, dotProduct, Fin.sum_univ_three])]
  have hDet : genericSlowRollJac.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [genericSlowRollJac]
  have hRk := rank_eq_of_det_ne_zero genericSlowRollJac hDet; exact ⟨hFD, hDet, hRk, by unfold jacobianPredCount; rw [hRk, Fintype.card_fin]; norm_num⟩

private def smGaugePDGPt : Fin 3 → ℝ := ![5902 / 100, 2959 / 100, 847 / 100]
private def smGaugePDGJac : Matrix (Fin 3) (Fin 3) ℝ := let E : ℝ := (5 / 3 : ℝ) * smGaugePDGPt 0 + smGaugePDGPt 1; !![5 / 3, 1, 0; -(5 / 3) * smGaugePDGPt 1 / E ^ 2, (5 / 3) * smGaugePDGPt 0 / E ^ 2, 0; 0, 0, 1]
private theorem smGauge_pdg_hasFDeriv_and_rank : HasFDerivAt smGaugeObsMap (matrixRealCLM smGaugePDGJac) smGaugePDGPt ∧ Matrix.rank smGaugePDGJac = 3 := by
  have hFD : HasFDerivAt smGaugeObsMap (matrixRealCLM smGaugePDGJac) smGaugePDGPt := by
    rw [show matrixRealCLM smGaugePDGJac = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L matrixRealCLM smGaugePDGJac) by ext v i; rfl, hasFDerivAt_pi]
    intro i; have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := smGaugePDGPt); have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := smGaugePDGPt); have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := smGaugePDGPt); have hE := (h0.const_mul (5 / 3 : ℝ)).add h1; fin_cases i
    exacts [hE.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, smGaugePDGJac, dotProduct, Fin.sum_univ_three]),
      ((h1.mul ((hasFDerivAt_inv (by simp [smGaugePDGPt]; norm_num)).comp smGaugePDGPt hE)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [smGaugeObsMap, div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, smGaugePDGJac, smGaugePDGPt, dotProduct, Fin.sum_univ_three]; ring),
      h2.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [matrixRealCLM, smGaugePDGJac, dotProduct, Fin.sum_univ_three])]
  exact ⟨hFD, rank_eq_of_det_ne_zero smGaugePDGJac (by rw [Matrix.det_fin_three]; simp [smGaugePDGJac, smGaugePDGPt]; norm_num)⟩

abbrev compiledA1StarobinskySM : CompiledMultiSectorSpec := ⟨.gjlComplexSingletA1, .starobinskyR2, .smGauge, .none, .decoupled⟩
def a1StarSMPt : Fin (compiledParamDim compiledA1StarobinskySM) → ℝ := prodPt (prodPt (prodPt gjlMassA1Preimage starobinsky2ParamWitness) smGaugePDGPt) Fin.elim0
def a1StarSMJac : Matrix (Fin (compiledObsDim compiledA1StarobinskySM)) (Fin (compiledParamDim compiledA1StarobinskySM)) ℝ := prodJac (prodJac (prodJac (gjlNuJacobianAt gjlMassA1Preimage) (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ))) smGaugePDGJac) 0
abbrev compiledGenericSM : CompiledMultiSectorSpec := ⟨.genericMajorana, .genericSlowRoll, .smGauge, .none, .decoupled⟩
def genericSMPt : Fin (compiledParamDim compiledGenericSM) → ℝ := prodPt (prodPt (prodPt (invObsChart9 massA1) genericSlowRollWitness) smGaugePDGPt) Fin.elim0
def genericSMJac : Matrix (Fin (compiledObsDim compiledGenericSM)) (Fin (compiledParamDim compiledGenericSM)) ℝ := prodJac (prodJac (prodJac (1 : Matrix (Fin 9) (Fin 9) ℝ) genericSlowRollJac) smGaugePDGJac) 0
def constOracle : (Fin 1 → ℝ) → (Fin 15 → ℝ) := fun _ => compiledObsMap compiledGenericSM genericSMPt

/-- **Structural Exclusion of Constant Oracles:** NO `S : CompiledMultiSectorSpec` (decoupled OR coupled) is constant. -/
theorem compiled_class_excludes_constant_oracles : ∀ S : CompiledMultiSectorSpec, ∃ p₁ p₂ : Fin (compiledParamDim S) → ℝ, compiledObsMap S p₁ ≠ compiledObsMap S p₂ := by
  rintro ⟨nu, inf, g, ax, coup⟩; let S : CompiledMultiSectorSpec := ⟨nu, inf, g, ax, coup⟩
  let mkPt (x : Fin (nuParamDim nu) → ℝ) : Fin (compiledParamDim S) → ℝ := prodPt (prodPt (prodPt x (0 : Fin (infParamDim inf) → ℝ)) (0 : Fin (gaugeParamDim g) → ℝ)) (fun _ : Fin (axionParamDim ax) => (1 : ℝ))
  have hNuAt1 : ∀ x, nuObsSlice S (compiledObsMap S (mkPt x)) = nuObsMap nu x := fun x => by
    rw [compiledObsMap, nuSlice_decoupled]; congr 1; ext j; cases coup with
    | decoupled => simp [applyCoupling, S, mkPt, prodPt_castAdd]
    | sharedPQSeesaw =>
      have hAx1 : axionPQScale ax (fun k => mkPt x (Fin.natAdd ((nuParamDim nu + infParamDim inf) + gaugeParamDim g) k)) = 1 := by cases ax <;> [rfl; exact prodPt_natAdd _ _ 0; exact prodPt_natAdd _ _ 0]
      simp only [applyCoupling, S, hAx1, Fin.val_castAdd, j.isLt, ↓reduceDIte, mkPt, prodPt_castAdd]; cases nu <;> simp [scaleNuParams]
  cases nu with
  | genericMajorana => refine ⟨mkPt (fun _ => 0), mkPt (fun _ => 1), fun hEq => ?_⟩; have h0 := congrArg (fun y => nuObsSlice S y 0) hEq; rw [hNuAt1, hNuAt1] at h0; simp only [nuObsMap, genericMajoranaObsMap, obsChart9, genericMajoranaMatrix] at h0; norm_num at h0
  | gjlComplexSingletA1 => refine ⟨mkPt 0, mkPt gjlMassA1Preimage, fun hEq => ?_⟩; have h4 := congrArg (fun y => nuObsSlice S y 4) hEq; rw [hNuAt1, hNuAt1] at h4; simp only [nuObsMap] at h4; rw [show gjlInvObsMap 0 4 = 0 by simp [gjlInvObsMap, gjlSeesawMass, gjlDiracD, invObsChart9], gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.1] at h4; exact (Complex.normSq_pos.mpr a1Chart_phase_fixing_det_eq_four.2.2.2.1).ne' h4.symm

/-- **Why `Set.univ` Over Arbitrary Maps Is Vacuous:** `constOracle` has `J = 0`, `rank = 0`, `predCount = 15 > 0`. -/
theorem arbitrary_univ_admits_constant_oracle : HasFDerivAt constOracle (matrixRealCLM (0 : Matrix (Fin 15) (Fin 1) ℝ)) 0 ∧ Matrix.rank (0 : Matrix (Fin 15) (Fin 1) ℝ) = 0 ∧ jacobianPredCount (0 : Matrix (Fin 15) (Fin 1) ℝ) = 15 ∧ 0 < jacobianPredCount (0 : Matrix (Fin 15) (Fin 1) ℝ) := by
  have hFD : HasFDerivAt constOracle (matrixRealCLM (0 : Matrix (Fin 15) (Fin 1) ℝ)) 0 := by rw [show matrixRealCLM (0 : Matrix (Fin 15) (Fin 1) ℝ) = 0 from by ext v i; simp [matrixRealCLM]]; exact hasFDerivAt_const _ 0
  have hRk : Matrix.rank (0 : Matrix (Fin 15) (Fin 1) ℝ) = 0 := by simp [Matrix.rank]
  exact ⟨hFD, hRk, by unfold jacobianPredCount; rw [hRk]; norm_num, by unfold jacobianPredCount; rw [hRk]; norm_num⟩

private lemma starobinskyR2_closed_by_2045 (S : CompiledMultiSectorSpec) (hInfEq : S.inf = .starobinskyR2) : ∀ p, ClearsPublished2025Bounds S p → ¬ ClearsProspective2045NullBounds S p := by
  rcases S with ⟨nu, inf, g, ax, coup⟩; dsimp only at hInfEq; subst hInfEq; intro p h25 h45; have hInf := h25.2.1; have hR := h45.2; rw [infSlice_compiled] at hInf hR
  simp only [infObsMap, starobinsky2ParamObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hInf hR
  set N : ℝ := p (Fin.castAdd (axionParamDim ax) (Fin.castAdd (gaugeParamDim g) (Fin.natAdd (nuParamDim nu) (1 : Fin 2))))
  have hNs : starobinskyNs N ≤ 979 / 1000 := hInf.2.2.1
  have hNpos : 0 < N := by have h2N : (21 / 1000 : ℝ) ≤ 2 / N := (by unfold starobinskyNs at hNs; linarith); by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with h0 | hlt <;> [(rw [h0] at h2N; norm_num at h2N); (have : 2 / N < 0 := div_neg_of_pos_of_neg (by norm_num) hlt; linarith)]
  exact (litebird_r_upper_bound_falsifies_starobinsky.2.2.1 N hNpos hNs).2.2 hR
private lemma starobinsky2Param_real_rank : Matrix.rank (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ)) = 2 := rank_eq_of_left_inv _ !![12 / 3025, -(55 / 2), 0; 0, 3025 / 2, 0] (by ext i j; fin_cases i <;> fin_cases j <;> (simp [starobinsky2ParamJacobian, Matrix.mul_apply, Fin.sum_univ_three]; try norm_num))
private lemma pqAxionBand_real_rank : Matrix.rank (pqAxionBandJacobian.map ((↑) : ℚ → ℝ)) = 1 := rank_eq_of_left_inv _ !![10 / 57, 0] (by ext i j; fin_cases i; fin_cases j; simp [pqAxionBandJacobian, Matrix.mul_apply, Fin.sum_univ_two])

private lemma compiledA1_witness_facts : ¬ hasThetaBarObservable compiledA1StarobinskySM ∧ HasFDerivAt (compiledObsMap compiledA1StarobinskySM) (matrixRealCLM a1StarSMJac) a1StarSMPt ∧ Matrix.rank a1StarSMJac = 10 ∧ jacobianPredCount a1StarSMJac = 5 ∧ ClearsPublished2025Bounds compiledA1StarobinskySM a1StarSMPt ∧ (∀ p, ClearsPublished2025Bounds compiledA1StarobinskySM p → ¬ ClearsProspective2045NullBounds compiledA1StarobinskySM p) := by
  have hA1 := gjlObsMap_massA1_hasFDerivAt_and_rank_five
  have hFD : HasFDerivAt (compiledObsMap compiledA1StarobinskySM) (matrixRealCLM a1StarSMJac) a1StarSMPt := prodMap_hasFDerivAt (prodMap_hasFDerivAt (prodMap_hasFDerivAt hA1.2.2.2.2.2.1 starobinsky_twoParam_jacobian_predCount.1) smGauge_pdg_hasFDeriv_and_rank.1) axNone_hasFDeriv
  have hRk : Matrix.rank a1StarSMJac = 10 := (prodJac4_rank (gjlNuJacobianAt gjlMassA1Preimage) (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ)) smGaugePDGJac (0 : Matrix (Fin 0) (Fin 0) ℝ)).trans (by rw [hA1.2.2.2.2.2.2.2.2.1, starobinsky2Param_real_rank, smGauge_pdg_hasFDeriv_and_rank.2]; simp [Matrix.rank])
  have hClr : ClearsPublished2025Bounds compiledA1StarobinskySM a1StarSMPt := ⟨⟨_, pmnsA1Rephased, m1sqA1, m2sqA1, m3sqA1, by rw [compiledObsMap, nuSlice_decoupled]; simp only [applyCoupling, a1StarSMPt, prodPt_castAdd, nuObsMap]; rfl, hA1.2.2.1⟩,
    by rw [infSlice_compiled]; simp only [a1StarSMPt, prodPt_castAdd, prodPt_natAdd, infObsMap, starobinsky2ParamObsMap, starobinsky2ParamWitness, starobinskyNs, starobinskyR, pactlb2025, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num,
    by rw [gaugeSlice_compiled]; simp only [InPDG2024GaugeBoxReal, invSMGaugeObs, a1StarSMPt, prodPt_castAdd, prodPt_natAdd, gaugeObsMap, smGaugeObsMap, smGaugePDGPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  exact ⟨by simp [hasThetaBarObservable], hFD, hRk, by unfold jacobianPredCount; rw [hRk, Fintype.card_fin]; norm_num, hClr, starobinskyR2_closed_by_2045 compiledA1StarobinskySM rfl⟩
theorem compiled2025_ceiling_counterexample : ¬ Compiled2025PredictivityCeiling := fun hAll => by
  have h := compiledA1_witness_facts; have hLe := hAll compiledA1StarobinskySM a1StarSMPt a1StarSMJac h.1 h.2.1 h.2.2.2.2.1; omega

/-! ### 5. Cross-Sector Shared PQ/Seesaw Coupling (`compiledCoupledSMASH`) -/

abbrev compiledCoupledSMASH : CompiledMultiSectorSpec := ⟨.gjlComplexSingletA1, .starobinskyR2, .smGauge, .pqLabBand, .sharedPQSeesaw⟩
def coupledSMASHPt : Fin (compiledParamDim compiledCoupledSMASH) → ℝ := prodPt (prodPt (prodPt gjlMassA1Preimage starobinsky2ParamWitness) smGaugePDGPt) ![1]
private def isMRIdx (i : Fin 17) : Bool := i == 3 || i == 4 || i == 5 || i == 6
private def smashDecoupledJac : Matrix (Fin 17) (Fin 17) ℝ := prodJac (prodJac (prodJac (gjlNuJacobianAt gjlMassA1Preimage) (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ))) smGaugePDGJac) (pqAxionBandJacobian.map ((↑) : ℚ → ℝ))
private def smashNilp : Matrix (Fin 17) (Fin 17) ℝ := Matrix.of fun i j => if isMRIdx i && j == (16 : Fin 17) then -(coupledSMASHPt i) else 0
private def smashCouplingJac : Matrix (Fin 17) (Fin 17) ℝ := 1 + smashNilp
def coupledSMASHJac : Matrix (Fin (compiledObsDim compiledCoupledSMASH)) (Fin (compiledParamDim compiledCoupledSMASH)) ℝ := smashDecoupledJac * smashCouplingJac
private lemma applyCoupling_smash_apply (p : Fin 17 → ℝ) (i : Fin 17) : applyCoupling compiledCoupledSMASH p i = if isMRIdx i then (p 16)⁻¹ * p i else p i := by fin_cases i <;> simp [applyCoupling, scaleNuParams, axionPQScale, isMRIdx, nuParamDim, infParamDim, gaugeParamDim, axionParamDim]
private lemma coupledSMASHPt_16 : coupledSMASHPt 16 = 1 := by change prodPt (prodPt (prodPt gjlMassA1Preimage starobinsky2ParamWitness) smGaugePDGPt) ![1] (Fin.natAdd 16 (0 : Fin 1)) = 1; rw [prodPt_natAdd]; rfl
private lemma smashPt_fixed : applyCoupling compiledCoupledSMASH coupledSMASHPt = coupledSMASHPt := by ext i; rw [applyCoupling_smash_apply, coupledSMASHPt_16]; split_ifs <;> simp
private lemma smashCouplingJac_right_inv : smashCouplingJac * (1 - smashNilp) = 1 := by
  have hNilpSq : smashNilp * smashNilp = 0 := by ext i j; simp only [smashNilp, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun k _ => by by_cases hk : k = 16 <;> simp [hk, isMRIdx]
  simp only [smashCouplingJac, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hNilpSq, add_zero, add_sub_cancel_right]
/-- **Exact Cross-Sector Fréchet Derivative (`coupled_smash_hasFDerivAt`):** yields the `17 × 17` Jacobian `coupledSMASHJac`. -/
theorem coupled_smash_hasFDerivAt : HasFDerivAt (compiledObsMap compiledCoupledSMASH) (matrixRealCLM coupledSMASHJac) coupledSMASHPt := by
  have hDec : HasFDerivAt (decoupledObsMap compiledCoupledSMASH) (matrixRealCLM smashDecoupledJac) (applyCoupling compiledCoupledSMASH coupledSMASHPt) := by rw [smashPt_fixed]; exact prodMap_hasFDerivAt (prodMap_hasFDerivAt (prodMap_hasFDerivAt gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.2.2.2.2.1 starobinsky_twoParam_jacobian_predCount.1) smGauge_pdg_hasFDeriv_and_rank.1) (pqAxion_without_strongCP_naturalness_predCount_eq_one.1 ![1])
  have hCoup : HasFDerivAt (applyCoupling compiledCoupledSMASH) (matrixRealCLM smashCouplingJac) coupledSMASHPt := by
    rw [show matrixRealCLM smashCouplingJac = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L matrixRealCLM smashCouplingJac) by ext v i; rfl, hasFDerivAt_pi]
    intro i; have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 17 => ℝ) i).hasFDerivAt (x := coupledSMASHPt); have h16 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 17 => ℝ) (16 : Fin 17)).hasFDerivAt (x := coupledSMASHPt)
    have hRow : ∀ v : Fin 17 → ℝ, (matrixRealCLM smashCouplingJac v) i = v i + if isMRIdx i then -(coupledSMASHPt i) * v 16 else 0 := fun v => by
      simp only [matrixRealCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, smashCouplingJac, Matrix.add_apply, Matrix.one_apply, smashNilp, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single (16 : Fin 17) (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]; by_cases hMR : isMRIdx i = true <;> simp [hMR]
    by_cases hMR : isMRIdx i = true
    · exact (((hasFDerivAt_inv (by rw [coupledSMASHPt_16]; norm_num : coupledSMASHPt 16 ≠ 0)).comp coupledSMASHPt h16).mul hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by rw [applyCoupling_smash_apply, hMR]; rfl) |>.congr_fderiv (ContinuousLinearMap.ext fun v => by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hRow]; simp [hMR, coupledSMASHPt_16])
    · exact (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by rw [applyCoupling_smash_apply]; simp [hMR])).congr_fderiv (ContinuousLinearMap.ext fun v => by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hRow, hMR, Bool.false_eq_true, ↓reduceIte, add_zero])
  exact (hDec.comp coupledSMASHPt hCoup).congr_fderiv (ContinuousLinearMap.ext fun v => funext fun i => by simp only [ContinuousLinearMap.comp_apply, matrixRealCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, coupledSMASHJac, Matrix.mulVec_mulVec])
/-- **Non-Block-Diagonal Cross-Sector Coupling (`coupled_smash_jacobian_not_block_diagonal`):** `j_fa = 16` hits `i_nu = 4 < 9` and `i_ax = 15 ≥ 15`. -/
theorem coupled_smash_jacobian_not_block_diagonal :
    ∃ (i_nu i_ax : Fin (compiledObsDim compiledCoupledSMASH)) (j_fa : Fin (compiledParamDim compiledCoupledSMASH)), i_nu.1 < 9 ∧ 15 ≤ i_ax.1 ∧ coupledSMASHJac i_nu j_fa ≠ 0 ∧ coupledSMASHJac i_ax j_fa ≠ 0 := by
  refine ⟨4, 15, 16, by decide, by decide, ?_, ?_⟩
  · let e16 : Fin 17 → ℝ := Pi.single (16 : Fin 17) 1
    have hLine : HasDerivAt (fun t : ℝ => coupledSMASHPt + t • e16) e16 0 := by simpa [e16] using ((hasDerivAt_id (0 : ℝ)).smul_const e16).const_add coupledSMASHPt
    have hAt0 : HasFDerivAt (fun x : Fin 17 → ℝ => compiledObsMap compiledCoupledSMASH x 4) ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 17)).comp (matrixRealCLM coupledSMASHJac)) (coupledSMASHPt + (0 : ℝ) • e16) := by rw [zero_smul, add_zero]; exact (ContinuousLinearMap.proj (R := ℝ) (4 : Fin 17)).hasFDerivAt.comp coupledSMASHPt coupled_smash_hasFDerivAt
    have hD1 : HasDerivAt (fun t : ℝ => compiledObsMap compiledCoupledSMASH (coupledSMASHPt + t • e16) 4) (coupledSMASHJac 4 16) 0 := by simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixRealCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, e16, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hAt0.comp_hasDerivAt 0 hLine
    have hInvSmul : ∀ {c : ℂ}, c ≠ 0 → ∀ (M : Matrix (Fin 3) (Fin 3) ℂ), (c • M)⁻¹ = c⁻¹ • M⁻¹ := fun {c} hc M => by rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin]; simp only [Ring.inverse_eq_inv', smul_smul, mul_inv]; congr 1; field_simp [hc]
    have hEv : (fun t : ℝ => compiledObsMap compiledCoupledSMASH (coupledSMASHPt + t • e16) 4) =ᶠ[nhds (0 : ℝ)] (fun t : ℝ => (1 + t) ^ 2 * Complex.normSq (massA1 0 2)) := by
      filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by norm_num : (1 : ℝ) + 0 ≠ 0)] with t ht
      have ht' : (1 : ℝ) + t ≠ 0 := ht; have h16t : (coupledSMASHPt + t • e16) 16 = 1 + t := by simp [coupledSMASHPt_16, e16]
      have hNu : ∀ k : Fin 11, (coupledSMASHPt + t • e16) (Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd 2 k))) = gjlMassA1Preimage k := fun k => by have hne : Fin.castAdd 1 (Fin.castAdd 3 (Fin.castAdd 2 k)) ≠ (16 : Fin 17) := fun h => (by have := congrArg Fin.val h; dsimp at this; omega); simp [coupledSMASHPt, prodPt_castAdd, e16, hne]
      have hVal : compiledObsMap compiledCoupledSMASH (coupledSMASHPt + t • e16) 4 = gjlInvObsMap (scaleNuParams .gjlComplexSingletA1 (1 + t) gjlMassA1Preimage) 4 := by change nuObsSlice compiledCoupledSMASH (decoupledObsMap compiledCoupledSMASH (applyCoupling compiledCoupledSMASH (coupledSMASHPt + t • e16))) 4 = _; rw [nuSlice_decoupled]; congr 1; ext k; simp only [applyCoupling, Fin.val_castAdd, k.isLt, ↓reduceDIte, axionPQScale]; exact congrFun (congrArg₂ (scaleNuParams .gjlComplexSingletA1) h16t (funext hNu)) k
      have hD : gjlDiracD (scaleNuParams .gjlComplexSingletA1 (1 + t) gjlMassA1Preimage) = gjlDiracD gjlMassA1Preimage := by ext k; fin_cases k <;> simp [gjlDiracD, scaleNuParams]
      have hMR : gjlMajoranaMR (scaleNuParams .gjlComplexSingletA1 (1 + t) gjlMassA1Preimage) = (((1 + t)⁻¹ : ℝ) : ℂ) • gjlMajoranaMR gjlMassA1Preimage := by ext a b; fin_cases a <;> fin_cases b <;> (simp [gjlMajoranaMR, scaleNuParams]; try ring)
      have hM : gjlSeesawMass (gjlDiracD (scaleNuParams .gjlComplexSingletA1 (1 + t) gjlMassA1Preimage)) (gjlMajoranaMR (scaleNuParams .gjlComplexSingletA1 (1 + t) gjlMassA1Preimage)) = ((1 + t : ℝ) : ℂ) • gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage) := by rw [hD, hMR, gjlSeesawMass, hInvSmul (Complex.ofReal_ne_zero.mpr (inv_ne_zero ht')), ← Complex.ofReal_inv, inv_inv]; simp [gjlSeesawMass]
      have h4 := congrFun gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.1 4; rw [hVal]; simp only [gjlInvObsMap, invObsChart9] at h4 ⊢; rw [hM, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← sq, h4]
    have hD2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * Complex.normSq (massA1 0 2)) (2 * Complex.normSq (massA1 0 2)) 0 := by simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (Complex.normSq (massA1 0 2)))
    rw [hD1.unique (hD2.congr_of_eventuallyEq hEv)]; exact mul_ne_zero (by norm_num) (Complex.normSq_pos.mpr a1Chart_phase_fixing_det_eq_four.2.2.2.1).ne'
  · have h15 : (finSumFinEquiv (m := 15) (n := 2)).symm (15 : Fin 17) = Sum.inr 0 := by decide
    have h16 : (finSumFinEquiv (m := 16) (n := 1)).symm (16 : Fin 17) = Sum.inr 0 := by decide
    have h1516 : coupledSMASHJac 15 16 = 57 / 10 := by
      rw [coupledSMASHJac, smashCouplingJac, mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
      have hNilpRow : ∑ k : Fin 17, smashDecoupledJac 15 k * smashNilp k 16 = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hMR : isMRIdx k = true
        · have hk : (finSumFinEquiv (m := 16) (n := 1)).symm k = Sum.inl ⟨k.1, by revert hMR; fin_cases k <;> decide⟩ := finSumFinEquiv.symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
          rw [show smashDecoupledJac 15 k = 0 by simp [smashDecoupledJac, prodJac, h15, hk], zero_mul]
        · simp [smashNilp, hMR]
      rw [hNilpRow, add_zero]; simp [smashDecoupledJac, prodJac, pqAxionBandJacobian, h15, h16]
    rw [h1516]; norm_num
/-- **Cross-Sector SMASH Local Rank `11` (`+6`), 2025 Viability & 2045 Closure:**
Per `coupled_smash_local_rank_is_upper_bound_only`, `+6` is an **upper bound** on `predictionsOn` including 2 unmeasured axion coords; on `MeasuredObs2025`, `paramsOn = 10` (`predictionsOn = 0`). -/
theorem coupled_smash_rank_and_predCount_and_2045_closure :
    ¬ hasThetaBarObservable compiledCoupledSMASH ∧ Matrix.rank coupledSMASHJac = 11 ∧ jacobianPredCount coupledSMASHJac = 6 ∧ 0 < jacobianPredCount coupledSMASHJac ∧
    ClearsPublished2025Bounds compiledCoupledSMASH coupledSMASHPt ∧ ¬ ClearsProspective2045NullBounds compiledCoupledSMASH coupledSMASHPt ∧
    (∀ p, ClearsPublished2025Bounds compiledCoupledSMASH p → ¬ ClearsProspective2045NullBounds compiledCoupledSMASH p) := by
  have hRkEq : Matrix.rank coupledSMASHJac = Matrix.rank smashDecoupledJac := le_antisymm (Matrix.rank_mul_le_left smashDecoupledJac smashCouplingJac) (by have h : smashDecoupledJac = coupledSMASHJac * (1 - smashNilp) := (by rw [coupledSMASHJac, Matrix.mul_assoc, smashCouplingJac_right_inv, Matrix.mul_one]); rw [h]; exact Matrix.rank_mul_le_left coupledSMASHJac (1 - smashNilp))
  have hRk : Matrix.rank coupledSMASHJac = 11 := hRkEq.trans <| (prodJac4_rank (gjlNuJacobianAt gjlMassA1Preimage) (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ)) smGaugePDGJac (pqAxionBandJacobian.map ((↑) : ℚ → ℝ))).trans (by rw [gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.2.2.2.2.2.2.2.1, starobinsky2Param_real_rank, smGauge_pdg_hasFDeriv_and_rank.2, pqAxionBand_real_rank])
  have hPred : jacobianPredCount coupledSMASHJac = 6 := by unfold jacobianPredCount; rw [hRk, Fintype.card_fin]; norm_num
  have hClr : ClearsPublished2025Bounds compiledCoupledSMASH coupledSMASHPt := ⟨⟨_, pmnsA1Rephased, m1sqA1, m2sqA1, m3sqA1, by rw [compiledObsMap, smashPt_fixed, nuSlice_decoupled]; simp only [coupledSMASHPt, prodPt_castAdd, nuObsMap]; rfl, gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.2.1⟩,
    by rw [infSlice_compiled]; simp only [coupledSMASHPt, prodPt_castAdd, prodPt_natAdd, infObsMap, starobinsky2ParamObsMap, starobinsky2ParamWitness, starobinskyNs, starobinskyR, pactlb2025, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num,
    by rw [gaugeSlice_compiled]; simp only [InPDG2024GaugeBoxReal, invSMGaugeObs, coupledSMASHPt, prodPt_castAdd, prodPt_natAdd, gaugeObsMap, smGaugeObsMap, smGaugePDGPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  have hClose := starobinskyR2_closed_by_2045 compiledCoupledSMASH rfl
  exact ⟨by simp [hasThetaBarObservable], hRk, hPred, by rw [hPred]; norm_num, hClr, hClose coupledSMASHPt hClr, hClose⟩
/-- **Non-Vacuity & Anti-Circularity Theorem (`multiSector_nonvacuity_and_anticircularity`):** bundles `+5`, `0` slow-roll, non-block-diagonal SMASH, and oracle exclusion. -/
theorem multiSector_nonvacuity_and_anticircularity :
    (¬ Compiled2025PredictivityCeiling ∧ ¬ hasThetaBarObservable compiledA1StarobinskySM ∧ Matrix.rank a1StarSMJac = 10 ∧ jacobianPredCount a1StarSMJac = 5 ∧ ClearsPublished2025Bounds compiledA1StarobinskySM a1StarSMPt ∧ ∀ p, ClearsPublished2025Bounds compiledA1StarobinskySM p → ¬ ClearsProspective2045NullBounds compiledA1StarobinskySM p) ∧
    (¬ hasThetaBarObservable compiledGenericSM ∧ HasFDerivAt (compiledObsMap compiledGenericSM) (matrixRealCLM genericSMJac) genericSMPt ∧ genericSlowRollJac.det ≠ 0 ∧ Matrix.rank genericSlowRollJac = 3 ∧ jacobianPredCount genericSlowRollJac = 0 ∧ Matrix.rank genericSMJac = 15 ∧ jacobianPredCount genericSMJac = 0 ∧ ClearsPublished2025Bounds compiledGenericSM genericSMPt) ∧
    (HasFDerivAt (compiledObsMap compiledCoupledSMASH) (matrixRealCLM coupledSMASHJac) coupledSMASHPt ∧ (∃ (i_nu i_ax : Fin (compiledObsDim compiledCoupledSMASH)) (j_fa : Fin (compiledParamDim compiledCoupledSMASH)), i_nu.1 < 9 ∧ 15 ≤ i_ax.1 ∧ coupledSMASHJac i_nu j_fa ≠ 0 ∧ coupledSMASHJac i_ax j_fa ≠ 0) ∧ ¬ hasThetaBarObservable compiledCoupledSMASH ∧ Matrix.rank coupledSMASHJac = 11 ∧ jacobianPredCount coupledSMASHJac = 6 ∧ ClearsPublished2025Bounds compiledCoupledSMASH coupledSMASHPt ∧ ¬ ClearsProspective2045NullBounds compiledCoupledSMASH coupledSMASHPt) ∧
    ((∀ S : CompiledMultiSectorSpec, ∃ p₁ p₂ : Fin (compiledParamDim S) → ℝ, compiledObsMap S p₁ ≠ compiledObsMap S p₂) ∧ HasFDerivAt constOracle (matrixRealCLM (0 : Matrix (Fin 15) (Fin 1) ℝ)) 0 ∧ Matrix.rank (0 : Matrix (Fin 15) (Fin 1) ℝ) = 0 ∧ jacobianPredCount (0 : Matrix (Fin 15) (Fin 1) ℝ) = 15 ∧ 0 < jacobianPredCount (0 : Matrix (Fin 15) (Fin 1) ℝ)) := by
  have hA1 := compiledA1_witness_facts; have hGJL := gjlObsMap_massA1_hasFDerivAt_and_rank_five; have hSR := genericSlowRoll_jacobian_rank_eq_three; have hSM := coupled_smash_rank_and_predCount_and_2045_closure
  have hNuFD : HasFDerivAt genericMajoranaObsMap (matrixRealCLM (1 : Matrix (Fin 9) (Fin 9) ℝ)) (invObsChart9 massA1) := by have h := genericMajorana_jacobian_rank_eq_nine.2.2.1 (invObsChart9 massA1); rwa [show matrixRatCLM (1 : Matrix (Fin 9) (Fin 9) ℚ) = matrixRealCLM (1 : Matrix (Fin 9) (Fin 9) ℝ) by ext v i; simp [matrixRatCLM, matrixRealCLM]] at h
  have hGenFD : HasFDerivAt (compiledObsMap compiledGenericSM) (matrixRealCLM genericSMJac) genericSMPt := prodMap_hasFDerivAt (prodMap_hasFDerivAt (prodMap_hasFDerivAt hNuFD hSR.1) smGauge_pdg_hasFDeriv_and_rank.1) axNone_hasFDeriv
  have hGenRk : Matrix.rank genericSMJac = 15 := (prodJac4_rank (1 : Matrix (Fin 9) (Fin 9) ℝ) genericSlowRollJac smGaugePDGJac (0 : Matrix (Fin 0) (Fin 0) ℝ)).trans (by rw [Matrix.rank_one, Fintype.card_fin, hSR.2.2.1, smGauge_pdg_hasFDeriv_and_rank.2]; simp [Matrix.rank])
  have hGenClr : ClearsPublished2025Bounds compiledGenericSM genericSMPt := ⟨⟨_, pmnsA1Rephased, m1sqA1, m2sqA1, m3sqA1, by rw [compiledObsMap, nuSlice_decoupled]; simp only [applyCoupling, genericSMPt, prodPt_castAdd, nuObsMap]; rw [genericMajorana_jacobian_rank_eq_nine.2.1, ← hGJL.2.1]; rfl, hGJL.2.2.1⟩,
    by rw [infSlice_compiled]; simp only [genericSMPt, prodPt_castAdd, prodPt_natAdd, infObsMap, genericSlowRollObsMap, genericSlowRollWitness, pactlb2025, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [show (24 * Real.pi ^ 2 / 1000 : ℝ) = 24 * Real.pi ^ 2 * (1 / 1000) by ring, div_self (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) (by norm_num))]; norm_num,
    by rw [gaugeSlice_compiled]; simp only [InPDG2024GaugeBoxReal, invSMGaugeObs, genericSMPt, prodPt_castAdd, prodPt_natAdd, gaugeObsMap, smGaugeObsMap, smGaugePDGPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  exact ⟨⟨compiled2025_ceiling_counterexample, hA1.1, hA1.2.2.1, hA1.2.2.2.1, hA1.2.2.2.2.1, hA1.2.2.2.2.2⟩, ⟨by simp [hasThetaBarObservable], hGenFD, hSR.2.1, hSR.2.2.1, hSR.2.2.2, hGenRk, by unfold jacobianPredCount; rw [hGenRk, Fintype.card_fin]; norm_num, hGenClr⟩, ⟨coupled_smash_hasFDerivAt, coupled_smash_jacobian_not_block_diagonal, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.2.1, hSM.2.2.2.2.2.1⟩, ⟨compiled_class_excludes_constant_oracles, arbitrary_univ_admits_constant_oracle⟩⟩

/-! ### 6. Output-Side Parameter Dimension, Exact Sandwiches & Measured vs. Future Split -/

/-- Pre-registered 10 currently measured observables (`EverythingIsALie.Parameters.Obs 10`): `0..4` = 5 NuFIT 6.0 IC24 oscillation, `5..6` = 2 ACT+Planck `(A_s, n_s)`,
`7..9` = 3 PDG 2024 gauge `(α_em⁻¹, sin²θ_W, α_s⁻¹)`. Excludes partial bounds (`Σm_ν`, `r`) and unmeasured future tests (`m_{ββ}`, `δ_CP`, `α₂₁, α₃₁`, axion `(m_a, g_{aγγ})`). -/
abbrev MeasuredObs2025 := EverythingIsALie.Parameters.Obs 10
abbrev FutureObs (k : ℕ) := EverythingIsALie.Parameters.Obs k
private def measRow15 (i : Fin 10) : Fin 15 := ⟨if i.1 < 7 then i.1 + 4 else i.1 + 5, by split_ifs <;> omega⟩
def compiledMeasuredProj (S : CompiledMultiSectorSpec) : (Fin (compiledObsDim S) → ℝ) →L[ℝ] MeasuredObs2025 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd (axionObsDim S.axion) (measRow15 i))
def compiledMeasuredObsMap (S : CompiledMultiSectorSpec) (p : Fin (compiledParamDim S) → ℝ) : MeasuredObs2025 := compiledMeasuredProj S (compiledObsMap S p)
def ClearsMeasured2025Box (y : MeasuredObs2025) : Prop := (∃ M U m1sq m2sq m3sq, (∀ k : Fin 5, y ⟨k.1, by omega⟩ = invObsChart9 M ⟨4 + k.1, by omega⟩) ∧ MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq) ∧ (0 < y 5 ∧ (957 / 1000 : ℝ) ≤ y 6 ∧ y 6 ≤ 979 / 1000) ∧ InPDG2024MeasuredGaugeBox ![y 7, y 8, y 9]
/-- **Output-Side Measured Ceiling & Counterexample:** a counterexample requires `0 < predictionsOn` (`volume = 0` in `ℝ¹⁰`) on open `D`. -/
def OutputSideMeasuredCeiling : Prop := ∀ (S : CompiledMultiSectorSpec) (D : Set (Fin (compiledParamDim S) → ℝ)), IsOpen D → (∃ p ∈ D, ClearsMeasured2025Box (compiledMeasuredObsMap S p)) → EverythingIsALie.Parameters.predictionsOn (compiledMeasuredObsMap S) D = 0
def OutputSideMeasuredCounterexample : Prop := ∃ (S : CompiledMultiSectorSpec) (D : Set (Fin (compiledParamDim S) → ℝ)), IsOpen D ∧ 0 < EverythingIsALie.Parameters.predictionsOn (compiledMeasuredObsMap S) D ∧ MeasureTheory.volume (compiledMeasuredObsMap S '' D) = 0 ∧ (∃ p ∈ D, ClearsMeasured2025Box (compiledMeasuredObsMap S p))
theorem outputSide_counterexample_iff : OutputSideMeasuredCounterexample ↔ ¬ OutputSideMeasuredCeiling := by
  unfold OutputSideMeasuredCounterexample OutputSideMeasuredCeiling
  refine ⟨fun ⟨S, D, hO, hPos, _, hBox⟩ hAll => absurd (hAll S D hO hBox) (Nat.ne_of_gt hPos), fun hNot => by by_contra hNo; exact hNot fun S D hO hBox => by by_contra hNe; have hPos := Nat.pos_of_ne_zero hNe; exact hNo ⟨S, D, hO, hPos, EverythingIsALie.Parameters.volume_image_eq_zero_of_predictionsOn_pos hPos, hBox⟩⟩
def D_Star : Set (Fin 2 → ℝ) := {p | 0 < p 1}
def D_PQ : Set (Fin 1 → ℝ) := {p | 0 < p 0}
private lemma starobinsky2Param_contDiffOn : ContDiffOn ℝ 1 starobinsky2ParamObsMap D_Star := by
  have hp0 : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ => p 0) D_Star := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ => p 1) D_Star := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffOn
  rw [contDiffOn_pi]; intro i; fin_cases i; exacts [((hp0.pow 2).mul (hp1.pow 2)).div_const 24, contDiffOn_const.sub (contDiffOn_const.div hp1 fun _ hp => ne_of_gt hp), contDiffOn_const.div (hp1.pow 2) fun _ hp => pow_ne_zero 2 (ne_of_gt hp)]
/-- **Already-Tested Measured-Observable Sandwiches & Positive-Volume Contrast:** `SU(5)` (`paramsOn = 2`, `predictionsOn = 1`, `volume = 0`, PDG-falsified) vs. Majorana (`9`) & SM gauge (`3`). -/
theorem tested_vs_future_outputSide_sandwich :
    (EverythingIsALie.Parameters.paramsOn EverythingIsALie.Parameters.su5MeasuredMap EverythingIsALie.Parameters.D_SU5 = 2 ∧ EverythingIsALie.Parameters.predictionsOn EverythingIsALie.Parameters.su5MeasuredMap EverythingIsALie.Parameters.D_SU5 = 1 ∧ MeasureTheory.volume (EverythingIsALie.Parameters.su5MeasuredMap '' EverythingIsALie.Parameters.D_SU5) = 0 ∧ ∀ x ∈ EverythingIsALie.Parameters.D_SU5, ¬ InPDG2024MeasuredGaugeBox (EverythingIsALie.Parameters.su5MeasuredMap x)) ∧
    ((EverythingIsALie.Parameters.paramDim EverythingIsALie.Parameters.A1PhysRegion = 9 ∧ 9 - EverythingIsALie.Parameters.paramDim EverythingIsALie.Parameters.A1PhysRegion = 0 ∧ MeasureTheory.volume EverythingIsALie.Parameters.A1PhysRegion ≠ 0) ∧ (EverythingIsALie.Parameters.paramDim PDG2024MeasuredGaugeBox = 3 ∧ 3 - EverythingIsALie.Parameters.paramDim PDG2024MeasuredGaugeBox = 0 ∧ MeasureTheory.volume PDG2024MeasuredGaugeBox ≠ 0)) :=
  ⟨EverythingIsALie.Parameters.su5_measured_exact_params_volume_and_falsification, EverythingIsALie.Parameters.unconstrained_majorana_and_sm_gauge_contrast⟩
/-- **Future-Test & Partially-Tested Output-Side Sandwiches:** BOTH halves proved separately from `MeasuredObs2025` for `A₁` (`5`, `+4`, DESI partial test), `R²` (`2`, `+1`), and QCD axion (`1`, `+1`). -/
theorem future_test_predictions_sandwich :
    ((EverythingIsALie.Parameters.paramDim EverythingIsALie.Parameters.A1PhysicalLocus = 5 ∧ 9 - EverythingIsALie.Parameters.paramDim EverythingIsALie.Parameters.A1PhysicalLocus = 4 ∧ MeasureTheory.volume EverythingIsALie.Parameters.A1PhysicalLocus = 0 ∧ ∃ y ∈ EverythingIsALie.Parameters.A1PhysicalLocus, ClearsNuFIT60IC24DESIPhys y) ∧ ((594 / 10000 : ℝ) < 72 / 1000 ∧ (72 / 1000 : ℝ) < 727 / 10000) ∧ EverythingIsALie.Parameters.a1PhysWitness 0 + EverythingIsALie.Parameters.a1PhysWitness 1 + EverythingIsALie.Parameters.a1PhysWitness 2 < 72 / 1000) ∧
    (EverythingIsALie.Parameters.paramsOn starobinsky2ParamObsMap D_Star = 2 ∧ EverythingIsALie.Parameters.predictionsOn starobinsky2ParamObsMap D_Star = 1 ∧ MeasureTheory.volume (starobinsky2ParamObsMap '' D_Star) = 0 ∧ ∀ p ∈ D_Star, starobinsky2ParamObsMap p 2 = 3 * (1 - starobinsky2ParamObsMap p 1) ^ 2) ∧
    (EverythingIsALie.Parameters.paramsOn pqAxionBandObsMap D_PQ = 1 ∧ EverythingIsALie.Parameters.predictionsOn pqAxionBandObsMap D_PQ = 1 ∧ MeasureTheory.volume (pqAxionBandObsMap '' D_PQ) = 0) := by
  have hSN : D_Star ∈ nhds starobinsky2ParamWitness := (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds (by simp [starobinsky2ParamWitness])
  have hSS : HasStrictFDerivAt starobinsky2ParamObsMap (ratJacobianCLM starobinsky2ParamJacobian) starobinsky2ParamWitness := by have h := (starobinsky2Param_contDiffOn.contDiffAt hSN).hasStrictFDerivAt one_ne_zero; rwa [starobinsky_twoParam_jacobian_predCount.1.fderiv] at h
  have hSP : EverythingIsALie.Parameters.paramsOn starobinsky2ParamObsMap D_Star = 2 := le_antisymm (EverythingIsALie.Parameters.paramsOn_le_of_factorOn starobinsky2ParamObsMap (starobinsky2Param_contDiffOn.differentiableOn one_ne_zero) id fun _ h => h) (by have h := EverythingIsALie.Parameters.matrix_rank_le_paramsOn hSS hSN; rw [starobinsky2Param_real_rank] at h; exact h)
  have hPN : D_PQ ∈ nhds (![1] : Fin 1 → ℝ) := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
  have hPQStrict : HasStrictFDerivAt pqAxionBandObsMap (ratJacobianCLM pqAxionBandJacobian) ![1] := by rw [pqAxionBand_eq_clm]; exact (ratJacobianCLM _).hasStrictFDerivAt
  have hPP : EverythingIsALie.Parameters.paramsOn pqAxionBandObsMap D_PQ = 1 := le_antisymm (EverythingIsALie.Parameters.paramsOn_le_of_factorOn pqAxionBandObsMap (by rw [pqAxionBand_eq_clm]; exact (ratJacobianCLM _).differentiable.differentiableOn) id fun _ h => h) (by have h := EverythingIsALie.Parameters.matrix_rank_le_paramsOn hPQStrict hPN; rw [pqAxionBand_real_rank] at h; exact h)
  exact ⟨⟨EverythingIsALie.Parameters.a1_physical_locus_exact_params_and_volume, EverythingIsALie.Parameters.a1_desi_partially_tests_mass_sum_prediction.2.1, EverythingIsALie.Parameters.a1_desi_partially_tests_mass_sum_prediction.2.2⟩, ⟨hSP, by unfold EverythingIsALie.Parameters.predictionsOn; omega, EverythingIsALie.Parameters.volume_image_eq_zero_of_predictionsOn_pos (by unfold EverythingIsALie.Parameters.predictionsOn; omega), fun p hp => starobinsky_twoParam_jacobian_predCount.2.2.2 p (ne_of_gt hp)⟩, ⟨hPP, by unfold EverythingIsALie.Parameters.predictionsOn; omega, EverythingIsALie.Parameters.volume_image_eq_zero_of_predictionsOn_pos (by unfold EverythingIsALie.Parameters.predictionsOn; omega)⟩⟩
private lemma prodMap_contDiffAt {p₁ p₂ o₁ o₂ : ℕ} {f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)} {f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)} {x₁ : Fin p₁ → ℝ} {x₂ : Fin p₂ → ℝ} (h₁ : ContDiffAt ℝ 1 f₁ x₁) (h₂ : ContDiffAt ℝ 1 f₂ x₂) : ContDiffAt ℝ 1 (prodMap f₁ f₂) (prodPt x₁ x₂) := by
  let pL : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₁ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inl j))
  let pR : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₂ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inr j))
  have hL := (show ContDiffAt ℝ 1 f₁ (pL (prodPt x₁ x₂)) by rwa [show pL (prodPt x₁ x₂) = x₁ by ext j; simp [pL, prodPt]]).comp _ pL.contDiff.contDiffAt; have hR := (show ContDiffAt ℝ 1 f₂ (pR (prodPt x₁ x₂)) by rwa [show pR (prodPt x₁ x₂) = x₂ by ext j; simp [pR, prodPt]]).comp _ pR.contDiff.contDiffAt
  rw [contDiffAt_pi]; intro i; cases hEq : finSumFinEquiv.symm i with
  | inl i₁ => exact ((ContinuousLinearMap.proj i₁).contDiff.contDiffAt.comp _ hL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pL])
  | inr i₂ => exact ((ContinuousLinearMap.proj i₂).contDiff.contDiffAt.comp _ hR).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pR])
private lemma gjlInvObsMap_contDiffAt (p : Fin 11 → ℝ) (hDetNe : (gjlMajoranaMR p).det ≠ 0) : ContDiffAt ℝ 1 gjlInvObsMap p := by
  have hp : ∀ j : Fin 11, ContDiffAt ℝ 1 (fun q : Fin 11 → ℝ => q j) p := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 => ℝ) j).contDiff.contDiffAt
  have hof : ∀ {f : (Fin 11 → ℝ) → ℝ}, ContDiffAt ℝ 1 f p → ContDiffAt ℝ 1 (fun q => (f q : ℂ)) p := fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
  have hMR : ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun q => gjlMajoranaMR q a b) p := fun a b => by fin_cases a <;> fin_cases b <;> first | exact hof (hp _) | exact contDiffAt_const | exact (hof (hp 4)).mul ((hof (Real.contDiff_cos.contDiffAt.comp _ (hp 7))).add ((hof (Real.contDiff_sin.contDiffAt.comp _ (hp 7))).mul contDiffAt_const))
  have hDetOf : ∀ A : (Fin 11 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ, (∀ a b, ContDiffAt ℝ 1 (fun q => A q a b) p) → ContDiffAt ℝ 1 (fun q => (A q).det) p := fun A hA => by simp only [Matrix.det_fin_three]; exact ((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add (((hA 0 2).mul (hA 1 0)).mul (hA 2 1)) |>.sub (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))
  have hM : ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun q => gjlSeesawMass (gjlDiracD q) (gjlMajoranaMR q) a b) p := fun a b => by
    have hAdj : ContDiffAt ℝ 1 (fun q => (gjlMajoranaMR q).adjugate a b) p := by simp only [Matrix.adjugate_apply]; refine hDetOf _ fun r c => ?_; simp only [Matrix.updateRow_apply]; by_cases hr : r = b <;> [simpa [hr] using (contDiffAt_const (c := Pi.single (M := fun _ => ℂ) a (1 : ℂ) c)); simpa [hr] using hMR r c]
    have hInv : ContDiffAt ℝ 1 (fun q => (gjlMajoranaMR q)⁻¹ a b) p := by simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Pi.inv_apply] using ((hDetOf _ hMR).inv hDetNe).mul hAdj
    have hD : ∀ k : Fin 3, ContDiffAt ℝ 1 (fun q => gjlDiracD q k) p := fun k => by fin_cases k <;> exact hof (hp _)
    simpa only [gjlSeesawMass, Matrix.neg_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal] using (((hD a).mul hInv).mul (hD b)).neg
  have hS : ∀ {f : (Fin 11 → ℝ) → ℂ}, ContDiffAt ℝ 1 f p → ContDiffAt ℝ 1 (fun q => star (f q)) p := fun hf => Complex.conjCLE.contDiff.contDiffAt.comp _ hf
  have hNS : ∀ {f : (Fin 11 → ℝ) → ℂ}, ContDiffAt ℝ 1 f p → ContDiffAt ℝ 1 (fun q => Complex.normSq (f q)) p := fun hf => by have hRe := Complex.reCLM.contDiff.contDiffAt.comp _ hf; have hIm := Complex.imCLM.contDiff.contDiffAt.comp _ hf; simpa only [Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_def] using (hRe.mul hRe).add (hIm.mul hIm)
  rw [contDiffAt_pi]; intro i; fin_cases i; exacts [Complex.reCLM.contDiff.contDiffAt.comp _ ((((hM 0 0).mul ((hS (hM 0 2)).pow 2)).mul (hM 2 2))), Complex.imCLM.contDiff.contDiffAt.comp _ ((((hM 0 0).mul ((hS (hM 0 2)).pow 2)).mul (hM 2 2))), Complex.reCLM.contDiff.contDiffAt.comp _ (((((hM 0 1).mul (hS (hM 0 2))).mul (hS (hM 1 2))).mul (hM 2 2))), Complex.imCLM.contDiff.contDiffAt.comp _ (((((hM 0 1).mul (hS (hM 0 2))).mul (hS (hM 1 2))).mul (hM 2 2))), hNS (hM 0 2), hNS (hM 1 1), hNS (hM 1 2), hNS (hM 2 2), Complex.imCLM.contDiff.contDiffAt.comp _ ((((hM 1 1).mul ((hS (hM 1 2)).pow 2)).mul (hM 2 2)))]
private lemma gjlNu5_rank (q : Fin 11 → ℝ) (hFD : HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt q)) q) (hRk : Matrix.rank (gjlNuJacobianAt q) = 5) : Matrix.rank ((gjlNuJacobianAt q).submatrix (fun k : Fin 5 => ⟨k.1 + 4, by omega⟩) id) = 5 := by
  let J5 : Matrix (Fin 5) (Fin 11) ℝ := (gjlNuJacobianAt q).submatrix (fun k => ⟨k.1 + 4, by omega⟩) id
  have hZero : ∀ i : Fin 9, i.1 < 4 → ∀ j : Fin 11, gjlNuJacobianAt q i j = 0 := fun i hi j => by
    have hInv0 : ∀ y : Fin 11 → ℝ, gjlInvObsMap y i = 0 := fun y => by have hA00 : (gjlMajoranaMR y).adjugate 0 0 = 0 := (by rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [gjlMajoranaMR, Matrix.updateRow_apply]); have hA01 : (gjlMajoranaMR y).adjugate 0 1 = 0 := (by rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [gjlMajoranaMR, Matrix.updateRow_apply]); have hM00 : gjlSeesawMass (gjlDiracD y) (gjlMajoranaMR y) 0 0 = 0 := (by simp [gjlSeesawMass, Matrix.inv_def, hA00]); have hM01 : gjlSeesawMass (gjlDiracD y) (gjlMajoranaMR y) 0 1 = 0 := (by simp [gjlSeesawMass, Matrix.inv_def, hA01]); fin_cases i <;> first | (dsimp at hi; omega) | simp [gjlInvObsMap, invObsChart9, hM00, hM01]
    have hFD0 : HasFDerivAt (fun y => gjlInvObsMap y i) (0 : (Fin 11 → ℝ) →L[ℝ] ℝ) q := by simpa only [show (fun y => gjlInvObsMap y i) = fun _ => (0 : ℝ) from funext hInv0] using hasFDerivAt_const (0 : ℝ) q
    simpa [matrixRealCLM, Matrix.mulVec, dotProduct] using congrFun (congrArg DFunLike.coe (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).hasFDerivAt.comp _ hFD).unique hFD0)) (Pi.single j 1)
  exact le_antisymm (by simpa [Fintype.card_fin] using Matrix.rank_le_card_height J5) (by let P : Matrix (Fin 9) (Fin 5) ℝ := Matrix.of fun i k => if i.1 = k.1 + 4 then 1 else 0; have hEq : gjlNuJacobianAt q = P * J5 := (by ext i j; simp only [P, J5, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq]; fin_cases i <;> first | (rw [hZero _ (by decide) j]; simp) | (simp [Fin.sum_univ_five])); have h := Matrix.rank_mul_le_right P J5; rw [← hEq, hRk] at h; exact h)
/-- **Output-Side Scope of Coupled SMASH:** local `+6` is an **upper bound** on `predictionsOn` (`≤ 6`)
including `2` unmeasured axion coords `(m_a, g_{aγγ})`; on `MeasuredObs2025`, `paramsOn = 10` and `predictionsOn = 0`. -/
theorem coupled_smash_local_rank_is_upper_bound_only :
    HasStrictFDerivAt (compiledObsMap compiledCoupledSMASH) (matrixRealCLM coupledSMASHJac) coupledSMASHPt ∧
    (∀ D : Set (Fin (compiledParamDim compiledCoupledSMASH) → ℝ), D ∈ nhds coupledSMASHPt → EverythingIsALie.Parameters.predictionsOn (compiledObsMap compiledCoupledSMASH) D ≤ 6) ∧
    EverythingIsALie.Parameters.predictions (compiledObsMap compiledCoupledSMASH) ≤ 6 ∧ axionObsDim compiledCoupledSMASH.axion = 2 ∧
    (∀ D : Set (Fin (compiledParamDim compiledCoupledSMASH) → ℝ), D ∈ nhds coupledSMASHPt → EverythingIsALie.Parameters.paramsOn (compiledMeasuredObsMap compiledCoupledSMASH) D = 10 ∧ EverythingIsALie.Parameters.predictionsOn (compiledMeasuredObsMap compiledCoupledSMASH) D = 0) := by
  have hDetNe : (gjlMajoranaMR gjlMassA1Preimage).det ≠ 0 := fun h0 => by have h4 := congrFun gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.1 4; have hInv0 : (gjlMajoranaMR gjlMassA1Preimage)⁻¹ = 0 := (by rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]); simp only [gjlInvObsMap, gjlSeesawMass, hInv0, Matrix.mul_zero, Matrix.zero_mul, neg_zero, invObsChart9, Matrix.zero_apply, map_zero] at h4; exact (Complex.normSq_pos.mpr a1Chart_phase_fixing_det_eq_four.2.2.2.1).ne' h4.symm
  have hG : ContDiffAt ℝ 1 smGaugeObsMap smGaugePDGPt := by have hp : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun a : Fin 3 → ℝ => a j) smGaugePDGPt := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.contDiffAt; have hE := (contDiffAt_const (c := (5 / 3 : ℝ))).mul (hp 0) |>.add (hp 1); rw [contDiffAt_pi]; intro i; fin_cases i; exacts [hE, (hp 1).div hE (by simp [smGaugePDGPt]; norm_num), hp 2]
  have hDec : ContDiffAt ℝ 1 (decoupledObsMap compiledCoupledSMASH) (applyCoupling compiledCoupledSMASH coupledSMASHPt) := by rw [smashPt_fixed]; exact prodMap_contDiffAt (prodMap_contDiffAt (prodMap_contDiffAt (gjlInvObsMap_contDiffAt gjlMassA1Preimage hDetNe) (starobinsky2Param_contDiffOn.contDiffAt ((isOpen_lt continuous_const (continuous_apply 1)).mem_nhds (by simp [starobinsky2ParamWitness])))) hG) (by change ContDiffAt ℝ 1 pqAxionBandObsMap ![1]; rw [pqAxionBand_eq_clm]; exact (ratJacobianCLM _).contDiff.contDiffAt)
  have hCoup : ContDiffAt ℝ 1 (applyCoupling compiledCoupledSMASH) coupledSMASHPt := by rw [contDiffAt_pi]; intro i; have hi : ContDiffAt ℝ 1 (fun p : Fin 17 → ℝ => p i) coupledSMASHPt := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 17 => ℝ) i).contDiff.contDiffAt; have h16 : ContDiffAt ℝ 1 (fun p : Fin 17 → ℝ => p 16) coupledSMASHPt := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 17 => ℝ) (16 : Fin 17)).contDiff.contDiffAt; rw [show (fun p => applyCoupling compiledCoupledSMASH p i) = if isMRIdx i then fun p => (p 16)⁻¹ * p i else fun p => p i by funext p; rw [applyCoupling_smash_apply]; split_ifs <;> rfl]; split_ifs; exacts [(h16.inv (by rw [coupledSMASHPt_16]; norm_num)).mul hi, hi]
  have hStrict : HasStrictFDerivAt (compiledObsMap compiledCoupledSMASH) (matrixRealCLM coupledSMASHJac) coupledSMASHPt := by have h := (show ContDiffAt ℝ 1 (compiledObsMap compiledCoupledSMASH) coupledSMASHPt from hDec.comp coupledSMASHPt hCoup).hasStrictFDerivAt one_ne_zero; rwa [coupled_smash_hasFDerivAt.fderiv] at h
  have hUpOn : ∀ D, D ∈ nhds coupledSMASHPt → EverythingIsALie.Parameters.predictionsOn (compiledObsMap compiledCoupledSMASH) D ≤ 6 := fun D hD => (EverythingIsALie.Parameters.predictionsOn_le_sub_matrix_rank hStrict hD).trans_eq (by rw [coupled_smash_rank_and_predCount_and_2045_closure.2.1]; rfl)
  let mRows : Fin 10 → Fin 17 := fun i => Fin.castAdd 2 (measRow15 i)
  have hMeasCLM : (compiledMeasuredProj compiledCoupledSMASH).comp (matrixRealCLM coupledSMASHJac) = matrixRealCLM (coupledSMASHJac.submatrix mRows id) := by ext v i; simp [compiledMeasuredProj, matrixRealCLM, Matrix.mulVec, dotProduct, mRows, axionObsDim]
  have hMeasStrict : HasStrictFDerivAt (compiledMeasuredObsMap compiledCoupledSMASH) (matrixRealCLM (coupledSMASHJac.submatrix mRows id)) coupledSMASHPt := hMeasCLM ▸ (compiledMeasuredProj compiledCoupledSMASH).hasStrictFDerivAt.comp coupledSMASHPt hStrict
  let Jnu5 : Matrix (Fin 5) (Fin 11) ℝ := (gjlNuJacobianAt gjlMassA1Preimage).submatrix (fun k => ⟨k.1 + 4, by omega⟩) id
  let Jst2 : Matrix (Fin 2) (Fin 2) ℝ := (starobinsky2ParamJacobian.map ((↑) : ℚ → ℝ)).submatrix (fun k => ⟨k.1, by omega⟩) id
  have hNu5Rk : Matrix.rank Jnu5 = 5 := gjlNu5_rank gjlMassA1Preimage gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.2.2.2.2.1 gjlObsMap_massA1_hasFDerivAt_and_rank_five.2.2.2.2.2.2.2.2.1
  have hSt2Rk : Matrix.rank Jst2 = 2 := rank_eq_of_det_ne_zero Jst2 (by rw [Matrix.det_fin_two]; simp [Jst2, starobinsky2ParamJacobian])
  have hfsL : ∀ (m n : ℕ) (k : Fin (m + n)) (h : k.1 < m), (finSumFinEquiv (m := m) (n := n)).symm k = Sum.inl ⟨k.1, h⟩ := fun m n k h => by rw [← finSumFinEquiv_symm_apply_castAdd]; congr 1
  have hfsR : ∀ (m n : ℕ) (k : Fin (m + n)) (h : m ≤ k.1), (finSumFinEquiv (m := m) (n := n)).symm k = Sum.inr ⟨k.1 - m, by omega⟩ := fun m n k h => by rw [← finSumFinEquiv_symm_apply_natAdd]; congr 1; ext; dsimp; omega
  have hDecRk : Matrix.rank (smashDecoupledJac.submatrix mRows id) = 10 := by
    have hLeft : ∀ (i : Fin 10) (j : Fin 16), (smashDecoupledJac.submatrix mRows id) i (Fin.castAdd 1 j) = prodJac (prodJac Jnu5 Jst2) smGaugePDGJac i j := fun i j => by
      simp only [Matrix.submatrix_apply, id_eq, mRows, smashDecoupledJac, prodJac, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
      by_cases hi7 : i.1 < 7
      · have hmi : (measRow15 i).1 < 12 := (by simp [measRow15, hi7]; omega); rw [hfsL 12 3 (measRow15 i) hmi, hfsL 7 3 i hi7]; by_cases hj13 : j.1 < 13
        · rw [hfsL 13 3 j hj13, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]; simp only [Matrix.submatrix_apply]; by_cases hi5 : i.1 < 5
          · have hmi9 : (⟨(measRow15 i).1, hmi⟩ : Fin 12).1 < 9 := (by simp [measRow15, hi7]; omega); rw [hfsL 9 3 ⟨(measRow15 i).1, hmi⟩ hmi9, hfsL 5 2 ⟨i.1, hi7⟩ hi5]
            by_cases hj11 : j.1 < 11 <;> [ (rw [hfsL 11 2 ⟨j.1, hj13⟩ hj11, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]; simp [Jnu5, measRow15, hi7]); (rw [hfsR 11 2 ⟨j.1, hj13⟩ (by dsimp; omega), Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]; rfl) ]
          · have hmi9 : 9 ≤ (⟨(measRow15 i).1, hmi⟩ : Fin 12).1 := (by simp [measRow15, hi7]; omega); rw [hfsR 9 3 ⟨(measRow15 i).1, hmi⟩ hmi9, hfsR 5 2 ⟨i.1, hi7⟩ (by dsimp; omega)]
            by_cases hj11 : j.1 < 11 <;> [ (rw [hfsL 11 2 ⟨j.1, hj13⟩ hj11, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁]; rfl); (rw [hfsR 11 2 ⟨j.1, hj13⟩ (by dsimp; omega), Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]; simp only [Jst2, Matrix.submatrix_apply, id_eq, measRow15, hi7]; congr 1) ]
        · rw [hfsR 13 3 j (by omega), Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]; rfl
      · have hmi : 12 ≤ (measRow15 i).1 := (by simp [measRow15, hi7]; omega); rw [hfsR 12 3 (measRow15 i) hmi, hfsR 7 3 i (by omega)]
        by_cases hj13 : j.1 < 13 <;> [ (rw [hfsL 13 3 j hj13, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁]; rfl); (rw [hfsR 13 3 j (by omega), Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]; congr 1; ext; simp [measRow15, hi7]) ]
    have hZero : ∀ (i : Fin 10) (j : Fin 1), (smashDecoupledJac.submatrix mRows id) i (Fin.natAdd 16 j) = 0 := fun i j => by simp only [Matrix.submatrix_apply, id_eq, mRows, smashDecoupledJac, prodJac, Matrix.reindex_apply]; rw [hfsL 15 2 _ (by dsimp; omega), hfsR 16 1 _ (by dsimp; omega)]; rfl
    rw [(jacobianPredCount_append_zero_cols (k := 1) (prodJac (prodJac Jnu5 Jst2) smGaugePDGJac) (smashDecoupledJac.submatrix mRows id) hLeft hZero).1, prodJac_rank, prodJac_rank, hNu5Rk, hSt2Rk, smGauge_pdg_hasFDeriv_and_rank.2]
  have hMeasRk : Matrix.rank (coupledSMASHJac.submatrix mRows id) = 10 := by
    have hSubMul : coupledSMASHJac.submatrix mRows id = (smashDecoupledJac.submatrix mRows id) * smashCouplingJac := by ext i j; simp [coupledSMASHJac, Matrix.mul_apply]
    exact (le_antisymm (by rw [hSubMul]; exact Matrix.rank_mul_le_left _ _) (by have h : smashDecoupledJac.submatrix mRows id = (coupledSMASHJac.submatrix mRows id) * (1 - smashNilp) := (by rw [hSubMul, Matrix.mul_assoc, smashCouplingJac_right_inv, Matrix.mul_one]); rw [h]; exact Matrix.rank_mul_le_left _ _)).trans hDecRk
  exact ⟨hStrict, hUpOn, by simpa [EverythingIsALie.Parameters.predictions, EverythingIsALie.Parameters.params, EverythingIsALie.Parameters.predictionsOn, EverythingIsALie.Parameters.paramsOn, Set.image_univ] using hUpOn Set.univ Filter.univ_mem, rfl, fun D hD => by have hLo := EverythingIsALie.Parameters.matrix_rank_le_paramsOn hMeasStrict hD; rw [hMeasRk] at hLo; have hP : EverythingIsALie.Parameters.paramsOn (compiledMeasuredObsMap compiledCoupledSMASH) D = 10 := le_antisymm (EverythingIsALie.Parameters.paramDim_le _) hLo; exact ⟨hP, by unfold EverythingIsALie.Parameters.predictionsOn; omega⟩⟩

/-! ### 7. Exhaustive Finite-Catalog Output-Side Measured Ceiling -/

private def avoidVal (a c r : ℝ) : ℝ := if a = c then a + r / 2 else a
private lemma avoidVal_props (a c r : ℝ) (hr : 0 < r) : avoidVal a c r ≠ c ∧ |avoidVal a c r - a| < r := by unfold avoidVal; split_ifs with h <;> [exact ⟨by linarith, by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith⟩; exact ⟨h, by rw [sub_self, abs_zero]; exact hr⟩]
private lemma exists_cos2_ne (a b p7 r : ℝ) (hr : 0 < r) (hb : b ≠ 0) : ∃ θ, |θ - p7| < r ∧ a * Real.cos (2 * θ) - b ^ 2 ≠ 0 := by
  set δ := min (r / 2) (Real.pi / 4); have hδp : 0 < δ := lt_min (half_pos hr) (by positivity); have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr); have hδpi : 2 * δ ≤ Real.pi / 2 := by linarith [min_le_right (r / 2) (Real.pi / 4)]
  by_contra h; have h0 : a * Real.cos (2 * p7) - b ^ 2 = 0 := not_ne_iff.mp fun hne => h ⟨p7, by simpa using hr, hne⟩
  have hp : a * Real.cos (2 * (p7 + δ)) - b ^ 2 = 0 := not_ne_iff.mp fun hne => h ⟨p7 + δ, by rw [add_sub_cancel_left, abs_of_pos hδp]; exact hδr, hne⟩
  have hm : a * Real.cos (2 * (p7 - δ)) - b ^ 2 = 0 := not_ne_iff.mp fun hne => h ⟨p7 - δ, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδp]; exact hδr, hne⟩
  have hcs : Real.cos (2 * (p7 + δ)) + Real.cos (2 * (p7 - δ)) = 2 * Real.cos (2 * p7) * Real.cos (2 * δ) := by rw [show 2 * (p7 + δ) = 2 * p7 + 2 * δ by ring, show 2 * (p7 - δ) = 2 * p7 - 2 * δ by ring, Real.cos_add, Real.cos_sub]; ring
  have hmul : 2 * b ^ 2 * Real.cos (2 * δ) = 2 * b ^ 2 := by linear_combination hp + hm - 2 * Real.cos (2 * δ) * h0 - a * hcs
  have hcos1 : Real.cos (2 * δ) = 1 := by have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; nlinarith
  have hsin : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]); nlinarith [Real.cos_sq_add_sin_sq (2 * δ)]
private lemma prodPt_eq_self {p₁ p₂ : ℕ} (x : Fin (p₁ + p₂) → ℝ) : prodPt (fun j => x (Fin.castAdd p₂ j)) (fun j => x (Fin.natAdd p₁ j)) = x := by ext j; simp only [prodPt]; cases h : finSumFinEquiv.symm j with | inl a => simpa [finSumFinEquiv_apply_left] using congrArg x (finSumFinEquiv.symm_apply_eq.mp h).symm | inr b => simpa [finSumFinEquiv_apply_right] using congrArg x (finSumFinEquiv.symm_apply_eq.mp h).symm
private lemma dist_prodPt_lt {p₁ p₂ : ℕ} {x₁ y₁ : Fin p₁ → ℝ} {x₂ y₂ : Fin p₂ → ℝ} {r : ℝ} (h₁ : ∀ i, |x₁ i - y₁ i| < r) (h₂ : ∀ i, |x₂ i - y₂ i| < r) : ∀ i, |prodPt x₁ x₂ i - prodPt y₁ y₂ i| < r := fun i => by simp only [prodPt]; cases finSumFinEquiv.symm i <;> [exact h₁ _; exact h₂ _]
private lemma hasStrictFDerivAt_fin2 {n : ℕ} {f : (Fin n → ℝ) → (Fin 2 → ℝ)} {L0 L1 : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (h0 : HasStrictFDerivAt (fun y => f y 0) L0 x) (h1 : HasStrictFDerivAt (fun y => f y 1) L1 x) : HasStrictFDerivAt f (ContinuousLinearMap.pi ![L0, L1]) x := hasStrictFDerivAt_pi.mpr fun i => by fin_cases i; exacts [h0, h1]
private lemma hasStrictFDerivAt_fin3 {n : ℕ} {f : (Fin n → ℝ) → (Fin 3 → ℝ)} {L0 L1 L2 : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (h0 : HasStrictFDerivAt (fun y => f y 0) L0 x) (h1 : HasStrictFDerivAt (fun y => f y 1) L1 x) (h2 : HasStrictFDerivAt (fun y => f y 2) L2 x) : HasStrictFDerivAt f (ContinuousLinearMap.pi ![L0, L1, L2]) x := hasStrictFDerivAt_pi.mpr fun i => by fin_cases i; exacts [h0, h1, h2]
private lemma prodMap_hasStrictFDerivAt_surj {p₁ p₂ o₁ o₂ : ℕ} {f₁ : (Fin p₁ → ℝ) → (Fin o₁ → ℝ)} {f₂ : (Fin p₂ → ℝ) → (Fin o₂ → ℝ)} {L₁ : (Fin p₁ → ℝ) →L[ℝ] (Fin o₁ → ℝ)} {L₂ : (Fin p₂ → ℝ) →L[ℝ] (Fin o₂ → ℝ)} {x₁ : Fin p₁ → ℝ} {x₂ : Fin p₂ → ℝ} (h₁ : HasStrictFDerivAt f₁ L₁ x₁) (h₂ : HasStrictFDerivAt f₂ L₂ x₂) (hs₁ : Function.Surjective L₁) (hs₂ : Function.Surjective L₂) : ∃ L : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin (o₁ + o₂) → ℝ), HasStrictFDerivAt (prodMap f₁ f₂) L (prodPt x₁ x₂) ∧ Function.Surjective L := by
  let pL : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₁ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inl j)); let pR : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin p₂ → ℝ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSumFinEquiv (Sum.inr j))
  have hpL : ∀ v₁ v₂, pL (prodPt v₁ v₂) = v₁ := fun v₁ v₂ => (by ext j; simp [pL, prodPt]); have hpR : ∀ v₁ v₂, pR (prodPt v₁ v₂) = v₂ := fun v₁ v₂ => (by ext j; simp [pR, prodPt])
  let L : (Fin (p₁ + p₂) → ℝ) →L[ℝ] (Fin (o₁ + o₂) → ℝ) := ContinuousLinearMap.pi fun i => match finSumFinEquiv.symm i with | Sum.inl i₁ => (ContinuousLinearMap.proj i₁).comp (L₁.comp pL) | Sum.inr i₂ => (ContinuousLinearMap.proj i₂).comp (L₂.comp pR)
  refine ⟨L, hasStrictFDerivAt_pi.mpr fun i => by cases hEq : finSumFinEquiv.symm i with | inl i₁ => simpa only [L, ContinuousLinearMap.pi_apply, hEq] using ((ContinuousLinearMap.proj i₁).hasStrictFDerivAt.comp _ ((show HasStrictFDerivAt f₁ L₁ (pL (prodPt x₁ x₂)) by rwa [hpL]).comp _ pL.hasStrictFDerivAt)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pL]) | inr i₂ => simpa only [L, ContinuousLinearMap.pi_apply, hEq] using ((ContinuousLinearMap.proj i₂).hasStrictFDerivAt.comp _ ((show HasStrictFDerivAt f₂ L₂ (pR (prodPt x₁ x₂)) by rwa [hpR]).comp _ pR.hasStrictFDerivAt)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [prodMap, hEq, pR]), fun w => by obtain ⟨v₁, hv₁⟩ := hs₁ (fun i₁ => w (finSumFinEquiv (Sum.inl i₁))); obtain ⟨v₂, hv₂⟩ := hs₂ (fun i₂ => w (finSumFinEquiv (Sum.inr i₂))); refine ⟨prodPt v₁ v₂, funext fun i => ?_⟩; cases hEq : finSumFinEquiv.symm i with | inl i₁ => have hi := finSumFinEquiv.symm_apply_eq.mp hEq; simpa [L, hEq, hpL, hi] using congrFun hv₁ i₁ | inr i₂ => have hi := finSumFinEquiv.symm_apply_eq.mp hEq; simpa [L, hEq, hpR, hi] using congrFun hv₂ i₂⟩
private def nuMeas (s : NuSectorSpec) (x : Fin (nuParamDim s) → ℝ) : Fin 5 → ℝ := fun k => nuObsMap s x ⟨k.1 + 4, by omega⟩
private def infMeas (s : InfSectorSpec) (x : Fin (infParamDim s) → ℝ) : Fin 2 → ℝ := fun k => infObsMap s x ⟨k.1, by omega⟩
private lemma scaleNuParams_one (nu : NuSectorSpec) (x : Fin (nuParamDim nu) → ℝ) : scaleNuParams nu 1 x = x := by cases nu <;> (ext j; simp [scaleNuParams])
private lemma compiledMeasuredObsMap_slice (S : CompiledMultiSectorSpec) (u : Fin ((nuParamDim S.nu + infParamDim S.inf) + gaugeParamDim S.gauge) → ℝ) (q_ax : Fin (axionParamDim S.axion) → ℝ) :
    let s : ℝ := match S.coupling with | .decoupled => 1 | .sharedPQSeesaw => axionPQScale S.axion q_ax
    compiledMeasuredObsMap S (prodPt u q_ax) = prodMap (prodMap (fun x => nuMeas S.nu (scaleNuParams S.nu s x)) (infMeas S.inf)) (gaugeObsMap S.gauge) u := by
  intro s; ext i; have hi := i.isLt; set F := prodMap (prodMap (fun x => nuMeas S.nu (scaleNuParams S.nu s x)) (infMeas S.inf)) (gaugeObsMap S.gauge) u
  have hNu : nuObsSlice S (compiledObsMap S (prodPt u q_ax)) = nuObsMap S.nu (scaleNuParams S.nu s (fun k => u (Fin.castAdd _ (Fin.castAdd _ k)))) := by rw [compiledObsMap, nuSlice_decoupled]; congr 1; ext k; cases hc : S.coupling with | decoupled => simp [s, hc, applyCoupling, prodPt_castAdd, scaleNuParams_one] | sharedPQSeesaw => simp only [s, hc, applyCoupling, Fin.val_castAdd, k.isLt, ↓reduceDIte, prodPt_castAdd, prodPt_natAdd]
  have hInf : infObsSlice S (compiledObsMap S (prodPt u q_ax)) = infObsMap S.inf (fun k => u (Fin.castAdd _ (Fin.natAdd _ k))) := by rw [infSlice_compiled]; congr 1; ext k; exact prodPt_castAdd u q_ax _
  have hG : gaugeObsSlice S (compiledObsMap S (prodPt u q_ax)) = gaugeObsMap S.gauge (fun k => u (Fin.natAdd _ k)) := by rw [gaugeSlice_compiled]; congr 1; ext k; exact prodPt_castAdd u q_ax _
  by_cases h5 : i.1 < 5
  · rw [show compiledMeasuredObsMap S (prodPt u q_ax) i = nuObsSlice S (compiledObsMap S (prodPt u q_ax)) ⟨i.1 + 4, by omega⟩ by simp only [compiledMeasuredObsMap, compiledMeasuredProj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, measRow15, show i.1 < 7 by omega, ↓reduceIte, nuObsSlice]; rfl, hNu, congrArg F (Fin.ext rfl : i = Fin.castAdd 3 (Fin.castAdd 2 ⟨i.1, h5⟩))]; simp only [F, prodMap_castAdd]; rfl
  · by_cases h7 : i.1 < 7
    · rw [show compiledMeasuredObsMap S (prodPt u q_ax) i = infObsSlice S (compiledObsMap S (prodPt u q_ax)) ⟨i.1 - 5, by omega⟩ by simp only [compiledMeasuredObsMap, compiledMeasuredProj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, measRow15, h7, ↓reduceIte, infObsSlice]; congr 1; simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega, hInf, congrArg F (Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega) : i = Fin.castAdd 3 (Fin.natAdd 5 (⟨i.1 - 5, by omega⟩ : Fin 2)))]; simp only [F, prodMap_castAdd, prodMap_natAdd]; rfl
    · rw [show compiledMeasuredObsMap S (prodPt u q_ax) i = gaugeObsSlice S (compiledObsMap S (prodPt u q_ax)) ⟨i.1 - 7, by omega⟩ by simp only [compiledMeasuredObsMap, compiledMeasuredProj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, measRow15, h7, ↓reduceIte, gaugeObsSlice]; congr 1; simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega, hG, congrArg F (Fin.ext (by simp only [Fin.val_natAdd]; omega) : i = Fin.natAdd (5 + 2) (⟨i.1 - 7, by omega⟩ : Fin 3))]; simp only [F, prodMap_natAdd]
private lemma nuMeas_regular (nu : NuSectorSpec) (p : Fin (nuParamDim nu) → ℝ) (s r : ℝ) (hr : 0 < r) (hs : s ≠ 0) : ∃ q, (∀ j, |q j - p j| < r) ∧ ∃ L : (Fin (nuParamDim nu) → ℝ) →L[ℝ] (Fin 5 → ℝ), HasStrictFDerivAt (fun x => nuMeas nu (scaleNuParams nu s x)) L q ∧ Function.Surjective L := by
  cases nu with
  | genericMajorana =>
    let L : (Fin 9 → ℝ) →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi fun k => s • ContinuousLinearMap.proj ⟨k.1 + 4, by omega⟩
    exact ⟨p, fun j => by rw [sub_self, abs_zero]; exact hr, L, by rw [show (fun x => nuMeas .genericMajorana (scaleNuParams .genericMajorana s x)) = fun x => L x by ext x k; simp [nuMeas, nuObsMap, genericMajorana_jacobian_rank_eq_nine.2.1, scaleNuParams, L]]; exact L.hasStrictFDerivAt, fun w => ⟨fun j : Fin 9 => if h : 4 ≤ j.1 then s⁻¹ * w ⟨j.1 - 4, by omega⟩ else 0, by ext k; simp [L, mul_inv_cancel_left₀ hs]⟩⟩
  | gjlComplexSingletA1 =>
    let a3 := avoidVal (p 3) 0 r; let a4 := avoidVal (p 4) 0 r; let a6 := avoidVal (p 6) 0 r; obtain ⟨θ, hθr, hθne⟩ := exists_cos2_ne (a3 * a6) a4 (p 7) r hr (avoidVal_props (p 4) 0 r hr).1
    let q : Fin 11 → ℝ := fun j => if j.1 < 7 then avoidVal (p j) 0 r else if j = 7 then θ else p j; let sc : (Fin 11 → ℝ) →L[ℝ] (Fin 11 → ℝ) := ContinuousLinearMap.pi fun j => (if j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 then s⁻¹ else 1) • ContinuousLinearMap.proj j
    have hscEq : ∀ x, scaleNuParams .gjlComplexSingletA1 s x = sc x := fun x => by ext j; simp only [scaleNuParams, sc, ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; split_ifs <;> simp
    have hscSurj : Function.Surjective sc := fun w => ⟨fun j => (if j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 then s else 1) * w j, by ext j; simp only [sc, ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; split_ifs <;> simp [inv_mul_cancel_left₀ hs]⟩
    set q' := scaleNuParams .gjlComplexSingletA1 s q; have hqne : ∀ j : Fin 11, j.1 < 7 → q' j ≠ 0 := fun j hj => by have h0 := (avoidVal_props (p j) 0 r hr).1; simp only [q', scaleNuParams, q, hj, ↓reduceIte]; split_ifs; exacts [mul_ne_zero (inv_ne_zero hs) h0, h0]
    have hND : q' 3 * q' 6 * Real.cos (2 * q' 7) - q' 4 ^ 2 ≠ 0 := by rw [show q' 3 * q' 6 * Real.cos (2 * q' 7) - q' 4 ^ 2 = s⁻¹ ^ 2 * (a3 * a6 * Real.cos (2 * θ) - a4 ^ 2) by simp [q', scaleNuParams, q, a3, a4, a6]; ring]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs)) hθne
    have hDetNe : (gjlMajoranaMR q').det ≠ 0 := by rw [show (gjlMajoranaMR q').det = -((q' 5 : ℂ) ^ 2 * (q' 6 : ℂ)) by rw [Matrix.det_fin_three]; simp [gjlMajoranaMR]; ring]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hqne 5 (by decide)))) (Complex.ofReal_ne_zero.mpr (hqne 6 (by decide))))
    have hGJL := gjlNuJacobianAt_rank_eq_five q' (hqne 0 (by decide)) (hqne 1 (by decide)) (hqne 2 (by decide)) (hqne 3 (by decide)) (hqne 4 (by decide)) (hqne 5 (by decide)) (hqne 6 (by decide)) hND
    have hStrict9 : HasStrictFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt q')) q' := by have h := (gjlInvObsMap_contDiffAt q' hDetNe).hasStrictFDerivAt one_ne_zero; rwa [hGJL.2.1] at h
    let π5 : (Fin 9 → ℝ) →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj ⟨k.1 + 4, by omega⟩; let J5 : Matrix (Fin 5) (Fin 11) ℝ := (gjlNuJacobianAt q').submatrix (fun k => ⟨k.1 + 4, by omega⟩) id
    have hπEq : π5.comp (matrixRealCLM (gjlNuJacobianAt q')) = matrixRealCLM J5 := by ext v k; simp [π5, J5, matrixRealCLM, Matrix.mulVec, dotProduct]
    have hJ5Surj : Function.Surjective (matrixRealCLM J5) := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by change Matrix.rank J5 = Module.finrank ℝ (Fin 5 → ℝ); rw [gjlNu5_rank q' hGJL.1 hGJL.2.2.2.1, Module.finrank_fin_fun]))
    exact ⟨q, fun j => by dsimp only [q]; split_ifs with h1 h2; exacts [(avoidVal_props _ _ _ hr).2, h2 ▸ hθr, by rw [sub_self, abs_zero]; exact hr], (matrixRealCLM J5).comp sc, (hπEq ▸ (π5.hasStrictFDerivAt.comp q' hStrict9)).comp q (show HasStrictFDerivAt (scaleNuParams .gjlComplexSingletA1 s) sc q by rw [funext hscEq]; exact sc.hasStrictFDerivAt), hJ5Surj.comp hscSurj⟩
private lemma infMeas_regular (inf : InfSectorSpec) (hNe : inf ≠ .quarticPhi4) (p : Fin (infParamDim inf) → ℝ) (r : ℝ) (hr : 0 < r) : ∃ q, (∀ j, |q j - p j| < r) ∧ ∃ L : (Fin (infParamDim inf) → ℝ) →L[ℝ] (Fin 2 → ℝ), HasStrictFDerivAt (infMeas inf) L q ∧ Function.Surjective L := by
  cases inf with
  | quarticPhi4 => exact absurd rfl hNe
  | genericSlowRoll =>
    let q : Fin 3 → ℝ := fun j => if j = 1 then avoidVal (p 1) 0 r else p j; have h1 : q 1 ≠ 0 := (avoidVal_props (p 1) 0 r hr).1; have hPi : (24 * Real.pi ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
    have hP0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasStrictFDerivAt (x := q); have hP1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasStrictFDerivAt (x := q); have hP2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasStrictFDerivAt (x := q)
    have hC0 : HasStrictFDerivAt (fun y => infMeas .genericSlowRoll y 0) _ q := ((hP0.mul ((hasStrictFDerivAt_inv h1).comp q hP1)).const_mul (24 * Real.pi ^ 2)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [infMeas, infObsMap, genericSlowRollObsMap, div_eq_mul_inv]; ring)
    have hC1 : HasStrictFDerivAt (fun y => infMeas .genericSlowRoll y 1) _ q := (((hasStrictFDerivAt_const (1 : ℝ) q).sub (hP1.const_mul 6)).add (hP2.const_mul 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [infMeas, infObsMap, genericSlowRollObsMap])
    exact ⟨q, fun j => by dsimp only [q]; split_ifs with hj; exacts [hj ▸ (avoidVal_props _ _ _ hr).2, by rw [sub_self, abs_zero]; exact hr], _, hasStrictFDerivAt_fin2 hC0 hC1, fun w => ⟨![24 * Real.pi ^ 2 * q 1 * w 0, 0, w 1 / 2], by ext i; fin_cases i <;> (simp; try field_simp [hPi, h1]; try ring)⟩⟩
  | starobinskyR2 =>
    let q : Fin 2 → ℝ := fun j => avoidVal (p j) 0 r; have h0 : q 0 ≠ 0 := (avoidVal_props (p 0) 0 r hr).1; have h1 : q 1 ≠ 0 := (avoidVal_props (p 1) 0 r hr).1
    have hP0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasStrictFDerivAt (x := q); have hP1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasStrictFDerivAt (x := q)
    have hC0 : HasStrictFDerivAt (fun y => infMeas .starobinskyR2 y 0) _ q := (((hP0.mul hP0).mul (hP1.mul hP1)).const_mul (1 / 24 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [infMeas, infObsMap, starobinsky2ParamObsMap]; ring)
    have hC1 : HasStrictFDerivAt (fun y => infMeas .starobinskyR2 y 1) _ q := ((hasStrictFDerivAt_const (1 : ℝ) q).sub (((hasStrictFDerivAt_inv h1).comp q hP1).const_mul 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [infMeas, infObsMap, starobinsky2ParamObsMap, starobinskyNs, div_eq_mul_inv])
    exact ⟨q, fun j => (avoidVal_props (p j) 0 r hr).2, _, hasStrictFDerivAt_fin2 hC0 hC1, fun w => let v1 := q 1 ^ 2 * w 1 / 2; ⟨![(12 * w 0 - q 0 ^ 2 * q 1 * v1) / (q 0 * q 1 ^ 2), v1], by ext i; fin_cases i <;> (simp [v1]; field_simp [h0, h1]; try ring)⟩⟩
private lemma smGauge_hasStrictFDerivAt_surj (a : Fin 3 → ℝ) (hE : (5 / 3 : ℝ) * a 0 + a 1 ≠ 0) : ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), HasStrictFDerivAt smGaugeObsMap L a ∧ Function.Surjective L := by
  have hP0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasStrictFDerivAt (x := a); have hP1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasStrictFDerivAt (x := a); have hP2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasStrictFDerivAt (x := a)
  have hEfd := (hP0.const_mul (5 / 3 : ℝ)).add hP1; set E := (5 / 3 : ℝ) * a 0 + a 1
  have hC0 : HasStrictFDerivAt (fun y => smGaugeObsMap y 0) _ a := hEfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [smGaugeObsMap])
  have hC1 : HasStrictFDerivAt (fun y => smGaugeObsMap y 1) _ a := (hP1.mul ((hasStrictFDerivAt_inv hE).comp a hEfd)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [smGaugeObsMap, div_eq_mul_inv])
  have hC2 : HasStrictFDerivAt (fun y => smGaugeObsMap y 2) _ a := hP2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)
  exact ⟨_, hasStrictFDerivAt_fin3 hC0 hC1 hC2, fun w => ⟨![(a 0 * w 0 - (3 / 5 : ℝ) * E ^ 2 * w 1) / E, (a 1 * w 0 + E ^ 2 * w 1) / E, w 2], by ext i; fin_cases i <;> [(simp; rw [show (5 / 3 : ℝ) * ((a 0 * w 0 - 3 / 5 * E ^ 2 * w 1) / E) + (a 1 * w 0 + E ^ 2 * w 1) / E = ((5 / 3 : ℝ) * a 0 + a 1) * w 0 / E by ring, show (5 / 3 : ℝ) * a 0 + a 1 = E from rfl, mul_div_cancel_left₀ _ hE]); (simp; rw [show (5 / 3 : ℝ) * a 0 + a 1 = E from rfl]; field_simp [hE]; dsimp [E]; ring); simp]⟩⟩
private lemma gaugeMeas_regular (g : GaugeSectorSpec) (hNe : g ≠ .su5SingleScale) (p : Fin (gaugeParamDim g) → ℝ) (r : ℝ) (hr : 0 < r) : ∃ q, (∀ j, |q j - p j| < r) ∧ ∃ L : (Fin (gaugeParamDim g) → ℝ) →L[ℝ] (Fin 3 → ℝ), HasStrictFDerivAt (gaugeObsMap g) L q ∧ Function.Surjective L := by
  cases g with
  | su5SingleScale => exact absurd rfl hNe
  | smGauge =>
    set c := -(5 / 3 : ℝ) * p 0; let q : Fin 3 → ℝ := fun j => if j = 1 then avoidVal (p 1) c r else p j
    have hE : (5 / 3 : ℝ) * q 0 + q 1 ≠ 0 := fun h0 => (avoidVal_props (p 1) c r hr).1 (by simp [q] at h0; dsimp [c]; linarith)
    exact ⟨q, fun j => by dsimp only [q]; split_ifs with hj; exacts [hj ▸ (avoidVal_props _ _ _ hr).2, by rw [sub_self, abs_zero]; exact hr], smGauge_hasStrictFDerivAt_surj q hE⟩
  | su5Split24F =>
    set c := -((11 / 8 : ℝ) * p 1 + (1 / 2 : ℝ) * p 2); let q : Fin 3 → ℝ := fun j => if j = 0 then avoidVal (p 0) c r else p j
    have hE : (5 / 3 : ℝ) * gutSplitThresholdMap q 0 + gutSplitThresholdMap q 1 ≠ 0 := fun h0 => (avoidVal_props (p 0) c r hr).1 (by simp [gutSplitThresholdMap, q] at h0; dsimp [c]; linarith)
    obtain ⟨L1, hL1, hs1⟩ := smGauge_hasStrictFDerivAt_surj (gutSplitThresholdMap q) hE; let M := ratJacobianCLM gutSplitThresholdJacobian
    have hMeq : gutSplitThresholdMap = fun x => M x := funext fun x => by ext i; fin_cases i <;> (simp [gutSplitThresholdMap, M, ratJacobianCLM, gutSplitThresholdJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)
    have hMsurj : Function.Surjective M := fun u => let v1 := (5 / 2 : ℝ) * (-u 0 + 3 * u 1 - 2 * u 2); let v0 := u 0 - (41 / 10 : ℝ) * v1; ⟨![v0, v1, (u 2 - v0 + 7 * v1) / 2], by ext i; fin_cases i <;> (simp [M, ratJacobianCLM, gutSplitThresholdJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v0, v1]; try ring)⟩
    exact ⟨q, fun j => by dsimp only [q]; split_ifs with hj; exacts [hj ▸ (avoidVal_props _ _ _ hr).2, by rw [sub_self, abs_zero]; exact hr], L1.comp M, hL1.comp q (by rw [hMeq]; exact M.hasStrictFDerivAt), hs1.comp hMsurj⟩
/-- **Exhaustive Finite-Catalog Output-Side Measured Ceiling:**
Across ALL `108` specs of `CompiledMultiSectorSpec` and EVERY open domain `D` clearing `MeasuredObs2025`,
output-side `predictionsOn (compiledMeasuredObsMap S) D = 0` (and hence `¬ OutputSideMeasuredCounterexample`).
Specifically: `.su5SingleScale` and `.quarticPhi4` never clear `ClearsMeasured2025Box`, while every remaining
spec has a regular rank-10 point inside every nonempty open set `D`. -/
theorem outputSide_measured_ceiling_on_compiled_catalog_proved :
    OutputSideMeasuredCeiling ∧ ¬ OutputSideMeasuredCounterexample := by
  have hCeil : OutputSideMeasuredCeiling := by
    rintro ⟨nu, inf, g, ax, coup⟩ D hO ⟨p, hpD, hBox⟩
    by_cases hInfQ : inf = .quarticPhi4
    · subst hInfQ; exfalso; have hNs : (957 / 1000 : ℝ) ≤ infObsSlice ⟨nu, .quarticPhi4, g, ax, coup⟩ (compiledObsMap ⟨nu, .quarticPhi4, g, ax, coup⟩ p) 1 := hBox.2.1.2.1; rw [infSlice_compiled] at hNs; simp only [infObsMap, quarticInflationObsMap, slowRollNs, monomialEps, monomialEta, Matrix.cons_val_one, Matrix.cons_val] at hNs; norm_num at hNs
    by_cases hGSU5 : g = .su5SingleScale
    · subst hGSU5; exfalso; let S : CompiledMultiSectorSpec := ⟨nu, inf, .su5SingleScale, ax, coup⟩
      have hGBox : InPDG2024MeasuredGaugeBox (gaugeObsSlice S (compiledObsMap S p)) := (show ![compiledMeasuredObsMap S p 7, compiledMeasuredObsMap S p 8, compiledMeasuredObsMap S p 9] = gaugeObsSlice S (compiledObsMap S p) by ext i; fin_cases i <;> rfl) ▸ hBox.2.2
      rw [gaugeSlice_compiled] at hGBox; set pg := fun j => p (Fin.castAdd (axionParamDim ax) (Fin.natAdd (nuParamDim nu + infParamDim inf) j)); rcases hGBox with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩; simp only [S, gaugeObsMap, smGaugeObsMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0l h0u h1l h1u h2l h2u
      set a := gutSingleScaleMap pg; set E := (5 / 3 : ℝ) * a 0 + a 1; have hEpos : 0 < E := by linarith
      have ha1 : a 1 = E * (a 1 / E) := (by field_simp [hEpos.ne']); have ha0 : a 0 = (3 / 5 : ℝ) * E * (1 - a 1 / E) := (by field_simp [hEpos.ne']; ring)
      exact gutGauge_jacobian_predCount_vs_pdg_box.1.2.2.2.2 pg (show InPDG2024GaugeBoxReal a from ⟨⟨by rw [ha0]; nlinarith, by rw [ha0]; nlinarith⟩, ⟨by rw [ha1]; nlinarith, by rw [ha1]; nlinarith⟩, ⟨h2l, h2u⟩⟩)
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO p hpD; let S : CompiledMultiSectorSpec := ⟨nu, inf, g, ax, coup⟩; let p_nu := fun j => p (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ j))); let p_inf := fun j => p (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ j))); let p_g := fun j => p (Fin.castAdd _ (Fin.natAdd _ j)); let p_ax := fun j => p (Fin.natAdd _ j)
    have hAx : ∃ q_ax : Fin (axionParamDim ax) → ℝ, (∀ j, |q_ax j - p_ax j| < r) ∧ axionPQScale ax q_ax ≠ 0 := by cases ax with | none => exact ⟨p_ax, fun j => Fin.elim0 j, by simp [axionPQScale]⟩ | pqLabBand | pqWithThetaBar => exact ⟨![avoidVal (p_ax 0) 0 r], fun j => by fin_cases j; exact (avoidVal_props _ 0 r hr).2, (avoidVal_props _ 0 r hr).1⟩
    obtain ⟨q_ax, hAxD, hAxNe⟩ := hAx; let s : ℝ := match coup with | .decoupled => 1 | .sharedPQSeesaw => axionPQScale ax q_ax; have hs : s ≠ 0 := by cases coup <;> simp [s, hAxNe]
    obtain ⟨q_nu, hNuD, L_nu, hNuFD, hNuS⟩ := nuMeas_regular nu p_nu s r hr hs; obtain ⟨q_inf, hInfD, L_inf, hInfFD, hInfS⟩ := infMeas_regular inf hInfQ p_inf r hr; obtain ⟨q_g, hGD, L_g, hGFD, hGS⟩ := gaugeMeas_regular g hGSU5 p_g r hr
    obtain ⟨L12, h12FD, h12S⟩ := prodMap_hasStrictFDerivAt_surj hNuFD hInfFD hNuS hInfS; obtain ⟨L, hLFD, hLS⟩ := prodMap_hasStrictFDerivAt_surj h12FD hGFD h12S hGS; let u₀ := prodPt (prodPt q_nu q_inf) q_g
    have hqD : prodPt u₀ q_ax ∈ D := hBall <| Metric.mem_ball.mpr <| (dist_pi_lt_iff hr).mpr fun j => by rw [Real.dist_eq, show p = prodPt (prodPt (prodPt p_nu p_inf) p_g) p_ax by dsimp only [p_nu, p_inf, p_g, p_ax]; rw [prodPt_eq_self (fun k => p (Fin.castAdd _ (Fin.castAdd _ k))), prodPt_eq_self (fun k => p (Fin.castAdd _ k)), prodPt_eq_self p]]; exact dist_prodPt_lt (dist_prodPt_lt (dist_prodPt_lt hNuD hInfD) hGD) hAxD j
    have hCont : Continuous (fun u : Fin ((nuParamDim nu + infParamDim inf) + gaugeParamDim g) → ℝ => prodPt u q_ax) := continuous_pi fun j => by unfold prodPt; cases finSumFinEquiv.symm j <;> [exact continuous_apply _; exact continuous_const]
    have hSliceFD : HasStrictFDerivAt (fun u => compiledMeasuredObsMap S (prodPt u q_ax)) L u₀ := by rw [funext fun u => compiledMeasuredObsMap_slice S u q_ax]; rw [show (match S.coupling with | .decoupled => 1 | .sharedPQSeesaw => axionPQScale S.axion q_ax) = s by cases coup <;> rfl]; exact hLFD
    have hFR : Module.finrank ℝ (LinearMap.range (L.toLinearMap)) = 10 := by rw [LinearMap.range_eq_top.mpr hLS, finrank_top, Module.finrank_fin_fun]
    have hLo : 10 ≤ EverythingIsALie.Parameters.paramDim ((fun u => compiledMeasuredObsMap S (prodPt u q_ax)) '' {u | prodPt u q_ax ∈ D}) := by have h := EverythingIsALie.Parameters.finrank_range_le_paramDim hSliceFD ((hO.preimage hCont).mem_nhds hqD); rw [hFR] at h; exact h
    have hMono : EverythingIsALie.Parameters.paramDim ((fun u => compiledMeasuredObsMap S (prodPt u q_ax)) '' {u | prodPt u q_ax ∈ D}) ≤ EverythingIsALie.Parameters.paramsOn (compiledMeasuredObsMap S) D := EverythingIsALie.Parameters.paramDim_le_of_sweptBy ((EverythingIsALie.Parameters.paramDim_spec _).mono fun _ ⟨u, hu, hy⟩ => ⟨prodPt u q_ax, hu, hy⟩)
    change EverythingIsALie.Parameters.predictionsOn (compiledMeasuredObsMap S) D = 0; unfold EverythingIsALie.Parameters.predictionsOn; omega
  exact ⟨hCeil, outputSide_counterexample_iff.not.mpr (not_not.mpr hCeil)⟩
end
end EverythingIsALie.Statements.MultiSectorMeasuredPredictivity
