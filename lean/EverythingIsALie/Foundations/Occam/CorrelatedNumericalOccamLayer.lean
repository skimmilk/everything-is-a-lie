/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Foundations.RGAndLikelihood.NumericalLayerCertificates
import EverythingIsALie.Foundations.Translators.YukawaCoupledTwoLoopRG
import EverythingIsALie.Foundations.Occam.OccamTheorySelector

/-!
# Correlated-Covariance Numerical Occam Scoring Layer

Unifies exact rational `L D Lᵀ` correlated covariance datasets (`CorrelatedCovarianceData`),
provenance-tagged loop/lattice precision certificates (`NumericalLayerCertificates`),
Yukawa-coupled two-loop Machacek–Vaughn RG evolution (`YukawaCoupledTwoLoopRG`), and
lexicographic Occam ranking (`OccamTheorySelector`):

1. **Correlated Scoring Contract (`CorrelatedNumericalEntry`, `scoreCorrelatedNumerical`):**
   pure-data schema (zero `Prop` fields) combining the independent `2 × 2` correlated PDG 2024
   `(ΔS, ΔT)` and ATLAS Run-2 `(κ_V, κ_F)` covariance blocks (`dof = 4`, pre-registered
   `α = 0.05` critical cutoff `9.49`), hard rare-process limits, and Yukawa-coupled 2-loop RG
   gates, with exact real `CovMeasurement.chi2Cov` equivalence, Loewner monotonicity under
   additive positive-semidefinite theory covariances, and `paramsOn` invariance under correlated
   whitening plus fixed tolerance attachment.
2. **8-Model Correlated Numerical Benchmark Suite (`correlatedNumericalSuite`):**
   kernel-verified verdicts on `SM_3` (including Yukawa-coupled 2-loop Higgs metastability
   crossing `t ∈ (16, 20)`), real singlet portal (`cos α = 0.98` passing with `paramsOn = 1` vs.
   `cos α = 0.70` excluded), degenerate chiral 4th generation, `Y = 1` complex scalar triplet
   (`v_T = 8 GeV` excluded vs. `v_T = 0.5 GeV` passing), Type-II 2HDM alignment limit, minimal
   `SU(5)` (`M_X = 2 × 10¹⁵ GeV`), and TeV flavor-violating new physics (`Λ = 1 TeV, |δ₁₂| = 10⁻³`).
3. **Provenance Separation, Occam Ranking, and Correlation Discrimination:**
   keeps every numerical prediction explicitly tagged `.numericalComputed` with pre-registered
   theory tolerances separated from `.rawDirect` laboratory readings and `.modelInferred` global
   fits; proves `occamRank` places `SM_3` strictly ahead of the singlet portal and alignment-limit
   2HDM; and proves that `(ΔS, ΔT) = (0.15, -0.15)` passes a naive diagonal `χ²` cut (`< 8`) while
   being strongly excluded (`> 65`) by the correlated covariance.
-/

open MeasureTheory Set Filter Topology Matrix EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Correlated Numerical Layer Scoring Contract, Equivalence, and Invariance -/

/-- Pre-registered 4-dof `α = 0.05` `χ²` critical cutoff (`949 / 100 = 9.49`). -/
def chi2Crit4 : ℚ := chi2CritOfDof 4 .alpha005

theorem chi2Crit4_eq : chi2Crit4 = 949 / 100 := rfl

/-- Pure-data numerical-layer model entry evaluated on correlated PDG 2024 `(ΔS, ΔT)` and
ATLAS Run-2 `(κ_V, κ_F)`, gated by rare-process limits and Yukawa-coupled 2-loop RG consistency,
with explicit pre-registered rational theory tolerances `stSigmaTh`, `higgsSigmaTh`. -/
structure CorrelatedNumericalEntry where
  modelName : String
  evalLayer : EvalLayer
  stPred : Fin 2 → ℚ
  higgsKappaPred : Fin 2 → ℚ
  stSigmaTh : Fin 2 → ℚ
  higgsSigmaTh : Fin 2 → ℚ
  passesRareLimits : Bool
  passesCoupledRG : Bool
  freeDials : ℕ
  testedDials : ℕ

/-- Provenance check: numerical entries must carry `.numericalComputed` with non-empty citations
and non-negative pre-registered theory tolerances. -/
def CorrelatedNumericalEntry.hasValidProvenance (e : CorrelatedNumericalEntry) : Bool :=
  e.evalLayer.isNumericalComputed && e.evalLayer.hasValidProvenance &&
    decide (0 ≤ e.stSigmaTh 0 ∧ 0 ≤ e.stSigmaTh 1 ∧ 0 ≤ e.higgsSigmaTh 0 ∧ 0 ≤ e.higgsSigmaTh 1)

/-- Exact computable joint correlated `χ²` across PDG 2024 `(ΔS, ΔT)` and ATLAS Run-2 `(κ_V, κ_F)`. -/
def jointCorrelatedChi2 (e : CorrelatedNumericalEntry) : ℚ :=
  pdg2024ObliqueST.ratChi2Cov e.stPred + atlasRun2HiggsKappaVF.ratChi2Cov e.higgsKappaPred

/-- Naive diagonal-only `χ²` ignoring off-diagonal correlations in `(S, T)` and `(κ_V, κ_F)`. -/
def jointDiagChi2 (e : CorrelatedNumericalEntry) : ℚ :=
  pdg2024ObliqueST.ratChi2Diag e.stPred + atlasRun2HiggsKappaVF.ratChi2Diag e.higgsKappaPred

/-- Combined pass/fail gate: joint correlated `χ² ≤ 9.49`, rare-process limits, and 2-loop RG. -/
def passesCorrelatedNumerical (e : CorrelatedNumericalEntry) : Bool :=
  decide (jointCorrelatedChi2 e ≤ chi2Crit4) && e.passesRareLimits && e.passesCoupledRG

/-- Project a `CorrelatedNumericalEntry` into a pure-data `OccamCandidateSummary` (`4` tested obs). -/
def scoreCorrelatedNumerical (e : CorrelatedNumericalEntry) : OccamCandidateSummary :=
  { name := e.modelName, testedObs := 4, futureObs := 0, dials := e.freeDials,
    testedDials := e.testedDials,
    consistent := e.passesRareLimits && e.passesCoupledRG && e.hasValidProvenance,
    fitsData := decide (jointCorrelatedChi2 e ≤ chi2Crit4), chi2Bound := jointCorrelatedChi2 e }

theorem scoreCorrelatedNumerical_survives_eq (e : CorrelatedNumericalEntry)
    (hprov : e.hasValidProvenance = true) :
    ((scoreCorrelatedNumerical e).consistent && (scoreCorrelatedNumerical e).fitsData) =
      passesCorrelatedNumerical e := by
  simp only [scoreCorrelatedNumerical, passesCorrelatedNumerical, hprov, Bool.and_true]
  cases decide (jointCorrelatedChi2 e ≤ chi2Crit4) <;> cases e.passesRareLimits <;>
    cases e.passesCoupledRG <;> rfl

theorem jointCorrelatedChi2_nonneg (e : CorrelatedNumericalEntry) : 0 ≤ jointCorrelatedChi2 e :=
  add_nonneg (pdg2024ObliqueST.ratChi2Cov_nonneg _) (atlasRun2HiggsKappaVF.ratChi2Cov_nonneg _)

/-- Exact equivalence between rational `jointCorrelatedChi2` and real `CovMeasurement.chi2Cov`
summed over PDG 2024 `(S, T)` and ATLAS Run-2 `(κ_V, κ_F)`. -/
theorem jointCorrelatedChi2_cast_eq_real (e : CorrelatedNumericalEntry) :
    (jointCorrelatedChi2 e : ℝ) =
      pdg2024ObliqueST.toCovMeasurement.chi2Cov (fun i => (e.stPred i : ℝ)) +
      atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov (fun i => (e.higgsKappaPred i : ℝ)) := by
  unfold jointCorrelatedChi2; push_cast
  rw [pdg2024ObliqueST.ratChi2Cov_cast_eq_chi2Cov, atlasRun2HiggsKappaVF.ratChi2Cov_cast_eq_chi2Cov]

/-- **Loewner Monotonicity under Additive Theory Covariances:** adding any positive-semidefinite
theory covariances `covThST`, `covThH` preserves positive definiteness and lowers `χ²`. -/
theorem jointCorrelatedChi2_add_theory_cov_le (e : CorrelatedNumericalEntry)
    {covThST covThH : Matrix (Fin 2) (Fin 2) ℝ}
    (hST : covThST.PosSemidef) (hH : covThH.PosSemidef) :
    let dST : Obs 2 := (fun i => (e.stPred i : ℝ)) - pdg2024ObliqueST.toCovMeasurement.mean
    let dH : Obs 2 := (fun i => (e.higgsKappaPred i : ℝ)) - atlasRun2HiggsKappaVF.toCovMeasurement.mean
    (pdg2024ObliqueST.covReal + covThST).PosDef ∧
      (atlasRun2HiggsKappaVF.covReal + covThH).PosDef ∧
      dST ⬝ᵥ ((pdg2024ObliqueST.covReal + covThST)⁻¹ *ᵥ dST) +
        dH ⬝ᵥ ((atlasRun2HiggsKappaVF.covReal + covThH)⁻¹ *ᵥ dH) ≤
        (jointCorrelatedChi2 e : ℝ) := by
  dsimp only
  have h1 := pdg2024ObliqueST.chi2_add_theory_cov_le hST (fun i => (e.stPred i : ℝ))
  have h2 := atlasRun2HiggsKappaVF.chi2_add_theory_cov_le hH (fun i => (e.higgsKappaPred i : ℝ))
  refine ⟨h1.1, h2.1, ?_⟩
  rw [jointCorrelatedChi2_cast_eq_real]; exact add_le_add h1.2 h2.2

/-- Specialization of Loewner monotonicity to each entry's diagonal theory tolerances `stSigmaTh`,
`higgsSigmaTh`. -/
theorem jointCorrelatedChi2_add_entry_tol_le (e : CorrelatedNumericalEntry) :
    let covThST : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => (e.stSigmaTh i : ℝ) ^ 2
    let covThH : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => (e.higgsSigmaTh i : ℝ) ^ 2
    let dST : Obs 2 := (fun i => (e.stPred i : ℝ)) - pdg2024ObliqueST.toCovMeasurement.mean
    let dH : Obs 2 := (fun i => (e.higgsKappaPred i : ℝ)) - atlasRun2HiggsKappaVF.toCovMeasurement.mean
    (pdg2024ObliqueST.covReal + covThST).PosDef ∧ (atlasRun2HiggsKappaVF.covReal + covThH).PosDef ∧
      dST ⬝ᵥ ((pdg2024ObliqueST.covReal + covThST)⁻¹ *ᵥ dST) +
        dH ⬝ᵥ ((atlasRun2HiggsKappaVF.covReal + covThH)⁻¹ *ᵥ dH) ≤ (jointCorrelatedChi2 e : ℝ) :=
  jointCorrelatedChi2_add_theory_cov_le e
    (Matrix.PosSemidef.diagonal fun _ => sq_nonneg _) (Matrix.PosSemidef.diagonal fun _ => sq_nonneg _)

/-- **Parameter-Dimension Preservation under Correlated Whitening and Tolerance Attachment:**
composing any forward map `f : α → Obs n` with `D.toCovMeasurement.whiten` and fixed numerical
tolerance attachment `attachFixedTolerances tol` leaves `paramsOn` and `predictionsOn` invariant. -/
theorem correlated_numerical_layer_preserves_paramsOn {α : Type*} {n k : ℕ}
    (D : RatCovDataset n) (f : α → Obs n) (S : Set α) (tol : Fin k → ℝ) :
    paramsOn (attachFixedTolerances tol ∘ D.toCovMeasurement.whiten ∘ f) S = paramsOn f S ∧
      predictionsOn (D.toCovMeasurement.whiten ∘ f) S = predictionsOn f S := by
  refine ⟨?_, D.predictionsOn_whiten_eq f S⟩
  have h1 : paramsOn (attachFixedTolerances tol ∘ (D.toCovMeasurement.whiten ∘ f)) S =
      paramsOn (D.toCovMeasurement.whiten ∘ f) S := by
    unfold paramsOn; rw [Set.image_comp]
    exact paramDim_image_eq_of_inverse _ (attachFixedTolerances_differentiable tol)
      (testedProj_differentiable n k) (fun y _ => testedProj_attachFixedTolerances tol y)
  exact h1.trans (D.paramsOn_whiten_eq f S)

/-- Block-diagonal 4-observable correlated measurement combining PDG 2024 `(S, T)` and ATLAS `(κ_V, κ_F)`. -/
noncomputable def jointSTHiggsCovMeas : CovMeasurement 4 where
  mean := ![pdg2024ObliqueST.toCovMeasurement.mean 0, pdg2024ObliqueST.toCovMeasurement.mean 1,
    atlasRun2HiggsKappaVF.toCovMeasurement.mean 0, atlasRun2HiggsKappaVF.toCovMeasurement.mean 1]
  whitenLin :=
    let L (v : Obs 4) : Obs 2 := ![v 0, v 1]
    let R (v : Obs 4) : Obs 2 := ![v 2, v 3]
    let J (a b : Obs 2) : Obs 4 := ![a 0, a 1, b 0, b 1]
    have hL : ∀ a b, L (J a b) = a := fun a b => by funext i; fin_cases i <;> rfl
    have hR : ∀ a b, R (J a b) = b := fun a b => by funext i; fin_cases i <;> rfl
    ({ toFun := fun v => J (pdg2024ObliqueST.toCovMeasurement.whitenLin (L v))
        (atlasRun2HiggsKappaVF.toCovMeasurement.whitenLin (R v))
       invFun := fun z => J (pdg2024ObliqueST.toCovMeasurement.whitenLin.symm (L z))
        (atlasRun2HiggsKappaVF.toCovMeasurement.whitenLin.symm (R z))
       left_inv := fun v => by funext i; fin_cases i <;> simp [J, hL, hR, L, R]
       right_inv := fun z => by funext i; fin_cases i <;> simp [J, hL, hR, L, R]
       map_add' := fun x y => by
         have ha : L (x + y) = L x + L y := by funext i; fin_cases i <;> rfl
         have hb : R (x + y) = R x + R y := by funext i; fin_cases i <;> rfl
         funext i; fin_cases i <;> simp [J, ha, hb, map_add]
       map_smul' := fun c x => by
         have ha : L (c • x) = c • L x := by funext i; fin_cases i <;> rfl
         have hb : R (c • x) = c • R x := by funext i; fin_cases i <;> rfl
         funext i; fin_cases i <;> simp [J, ha, hb, map_smul] } :
      Obs 4 ≃ₗ[ℝ] Obs 4).toContinuousLinearEquiv

/-- Joint 4-observable `CovMeasurement.chi2Cov` splits as the sum of the two `2 × 2` blocks,
and joint correlated whitening + tolerance attachment preserves `paramsOn` on `Obs 4`. -/
theorem jointSTHiggsCovMeas_chi2_and_paramsOn {α : Type*} {k : ℕ}
    (yST yH : Obs 2) (f : α → Obs 4) (S : Set α) (tol : Fin k → ℝ) :
    jointSTHiggsCovMeas.chi2Cov ![yST 0, yST 1, yH 0, yH 1] =
      pdg2024ObliqueST.toCovMeasurement.chi2Cov yST +
      atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov yH ∧
    paramsOn (attachFixedTolerances tol ∘ jointSTHiggsCovMeas.whiten ∘ f) S = paramsOn f S := by
  constructor
  · let y : Obs 4 := ![yST 0, yST 1, yH 0, yH 1]
    have hL : ![(y - jointSTHiggsCovMeas.mean) 0, (y - jointSTHiggsCovMeas.mean) 1] =
        yST - pdg2024ObliqueST.toCovMeasurement.mean := by
      funext i; fin_cases i <;> simp [y, jointSTHiggsCovMeas]
    have hR : ![(y - jointSTHiggsCovMeas.mean) 2, (y - jointSTHiggsCovMeas.mean) 3] =
        yH - atlasRun2HiggsKappaVF.toCovMeasurement.mean := by
      funext i; fin_cases i <;> simp [y, jointSTHiggsCovMeas]
    have hw : jointSTHiggsCovMeas.whiten y =
        ![pdg2024ObliqueST.toCovMeasurement.whiten yST 0,
          pdg2024ObliqueST.toCovMeasurement.whiten yST 1,
          atlasRun2HiggsKappaVF.toCovMeasurement.whiten yH 0,
          atlasRun2HiggsKappaVF.toCovMeasurement.whiten yH 1] := by
      have h0 : jointSTHiggsCovMeas.whiten y =
          ![pdg2024ObliqueST.toCovMeasurement.whitenLin ![(y - jointSTHiggsCovMeas.mean) 0, (y - jointSTHiggsCovMeas.mean) 1] 0,
            pdg2024ObliqueST.toCovMeasurement.whitenLin ![(y - jointSTHiggsCovMeas.mean) 0, (y - jointSTHiggsCovMeas.mean) 1] 1,
            atlasRun2HiggsKappaVF.toCovMeasurement.whitenLin ![(y - jointSTHiggsCovMeas.mean) 2, (y - jointSTHiggsCovMeas.mean) 3] 0,
            atlasRun2HiggsKappaVF.toCovMeasurement.whitenLin ![(y - jointSTHiggsCovMeas.mean) 2, (y - jointSTHiggsCovMeas.mean) 3] 1] := rfl
      rw [h0, hL, hR]; rfl
    unfold CovMeasurement.chi2Cov; change ∑ i : Fin 4, jointSTHiggsCovMeas.whiten y i ^ 2 = _
    rw [hw, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]; ring
  · unfold paramsOn; rw [Set.image_comp, Set.image_comp]
    exact (paramDim_image_eq_of_inverse (jointSTHiggsCovMeas.whiten '' (f '' S))
      (attachFixedTolerances_differentiable tol) (testedProj_differentiable 4 k)
      (fun y _ => testedProj_attachFixedTolerances tol y)).trans
      (jointSTHiggsCovMeas.paramDim_whiten_eq (f '' S))

/-! ### Exact Closed-Form Rational `χ²` Evaluation Lemmas -/

theorem pdg2024ObliqueST_ratChi2Cov_eval (s t : ℚ) :
    pdg2024ObliqueST.ratChi2Cov ![s, t] =
      100 * (s + 4 / 100) ^ 2 + (390625 / 864) * ((t - 1 / 100) - (138 / 125) * (s + 4 / 100)) ^ 2 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp only [pdg2024ObliqueST, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem atlasRun2HiggsKappaVF_ratChi2Cov_eval (kV kF : ℚ) :
    atlasRun2HiggsKappaVF.ratChi2Cov ![kV, kF] =
      (1000000 / 961) * (kV - 1035 / 1000) ^ 2 +
        (4000000 / 8479) * ((kF - 95 / 100) - (39 / 62) * (kV - 1035 / 1000)) ^ 2 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp only [atlasRun2HiggsKappaVF, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem pdg2024ObliqueST_ratChi2Diag_eval (s t : ℚ) :
    pdg2024ObliqueST.ratChi2Diag ![s, t] = 100 * (s + 4 / 100) ^ 2 + (625 / 9) * (t - 1 / 100) ^ 2 := by
  simp only [RatCovDataset.ratChi2Diag, pdg2024ObliqueST, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem atlasRun2HiggsKappaVF_ratChi2Diag_eval (kV kF : ℚ) :
    atlasRun2HiggsKappaVF.ratChi2Diag ![kV, kF] =
      (1000000 / 961) * (kV - 1035 / 1000) ^ 2 + 400 * (kF - 95 / 100) ^ 2 := by
  simp only [RatCovDataset.ratChi2Diag, atlasRun2HiggsKappaVF, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ## 2. Eight-Model Correlated Numerical Benchmark Suite -/

/-- Benchmark 1: Standard Model (`SM_3`), `(ΔS, ΔT) = (0, 0)`, `(κ_V, κ_F) = (1, 1)`. -/
def sm3Entry : CorrelatedNumericalEntry :=
  ⟨"SM_3", .numericalComputed "SM 2-loop EW/Higgs + Yukawa-coupled 2-loop Machacek-Vaughn RG"
      "PDG 2024 higher-order EW/QCD matching tolerance (+/-0.005 oblique, +/-0.01 kappa)",
    ![0, 0], ![1, 1], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], true, true, 0, 0⟩

/-- Benchmark 2: Real singlet portal at small mixing `cos α = 49/50 = 0.98`. -/
def realSinglet098Entry : CorrelatedNumericalEntry :=
  ⟨"RealSinglet_cos098", .numericalComputed "Real singlet portal kappa_V = kappa_F = cos(alpha) at 49/50"
      "1-loop scalar-mixing oblique & Higgs matching tolerance",
    ![0, 0], ![49 / 50, 49 / 50], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], true, true, 1, 1⟩

/-- Benchmark 3: Real singlet portal at large mixing `cos α = 7/10 = 0.70`. -/
def realSinglet070Entry : CorrelatedNumericalEntry :=
  ⟨"RealSinglet_cos070", .numericalComputed "Real singlet portal kappa_V = kappa_F = cos(alpha) at 7/10"
      "1-loop scalar-mixing oblique & Higgs matching tolerance",
    ![0, 0], ![7 / 10, 7 / 10], ![1 / 100, 1 / 100], ![2 / 100, 2 / 100], true, true, 1, 1⟩

/-- Benchmark 4: Mass-degenerate chiral 4th generation (`(ΔS, ΔT) = (0.21, 0)` from 1-loop
`ΔS = 2 / (3 π)`, with `(κ_V, κ_F) = (1, 1)`). Splitting the 4th-generation doublet (`ΔT > 0`)
relieves the `(S, T)` tension (see `chiral4Gen_split_relieves_ST_requires_kappaG`); the separate
heavy-quark gluon-fusion `κ_g = 3` leg excludes the generic mass-split case. -/
def chiral4GenEntry : CorrelatedNumericalEntry :=
  ⟨"Chiral4Gen_Degenerate", .numericalComputed "Peskin-Takeuchi 1-loop degenerate Delta S = 2/(3*pi) ~ 0.21"
      "2-loop oblique & finite-mass Higgs matching tolerance",
    ![21 / 100, 0], ![1, 1], ![1 / 100, 1 / 100], ![1 / 100, 1 / 100], true, true, 0, 0⟩

/-- Benchmark 5: SM + `Y = 1` complex scalar triplet with `v_T = 8 GeV` (`ΔT = -27/100`). -/
def complexTriplet8GeVEntry : CorrelatedNumericalEntry :=
  ⟨"ComplexTriplet_Y1_vT8GeV", .numericalComputed "Y = 1 complex triplet Delta T = -(2/alpha)(v_T^2/v^2) at 8 GeV"
      "1-loop triplet radiative shift tolerance (+/-0.01)",
    ![0, -27 / 100], ![1, 1], ![1 / 100, 1 / 100], ![1 / 100, 1 / 100], true, true, 1, 1⟩

/-- Contrasting small-VEV `Y = 1` complex scalar triplet (`v_T = 1/2 GeV`, `ΔT = -1/1000`). -/
def complexTripletHalfGeVEntry : CorrelatedNumericalEntry :=
  ⟨"ComplexTriplet_Y1_vT05GeV", .numericalComputed "Y = 1 complex triplet Delta T = -(2/alpha)(v_T^2/v^2) at 0.5 GeV"
      "1-loop triplet radiative shift tolerance (+/-0.005)",
    ![0, -1 / 1000], ![1, 1], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], true, true, 1, 1⟩

/-- Benchmark 6: Type-II 2HDM in the exact alignment limit `cos(β - α) = 0`. -/
def twoHDMAlignmentEntry : CorrelatedNumericalEntry :=
  ⟨"TwoHDM_TypeII_Alignment", .numericalComputed "Type-II 2HDM custodial alignment cos(beta - alpha) = 0"
      "1-loop heavy-Higgs oblique & radiative coupling tolerance",
    ![0, 0], ![1, 1], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], true, true, 2, 2⟩

/-- Benchmark 7: Minimal `SU(5)` (`M_X = 2 × 10¹⁵ GeV`), excluded by 2-loop RG and Super-K. -/
def minimalSU5Entry : CorrelatedNumericalEntry :=
  ⟨"MinimalSU5_MX2e15", .numericalComputed "Yukawa-coupled 2-loop RG (t = 32) + dim-6 proton decay lattice W_0"
      "2-loop threshold & factor-of-2 lattice hadronic tolerance",
    ![0, 0], ![1, 1], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], false, false, 0, 0⟩

/-- Benchmark 8: TeV flavor-violating new physics (`Λ = 1 TeV, |δ₁₂| = 10⁻³`), excluded by MEG II. -/
def tevFlavorNPEntry : CorrelatedNumericalEntry :=
  ⟨"TeVFlavorNP_1TeV_d12e3", .numericalComputed "1-loop dipole BR(mu -> e gamma) = (3 alpha_0/(8 pi))(v/Lambda)^4 d12^2"
      "2-loop QED/EW dipole matching tolerance",
    ![0, 0], ![1, 1], ![5 / 1000, 5 / 1000], ![1 / 100, 1 / 100], false, true, 2, 0⟩

/-- Complete 8-model correlated numerical benchmark suite. -/
def correlatedNumericalSuite : List CorrelatedNumericalEntry :=
  [sm3Entry, realSinglet098Entry, realSinglet070Entry, chiral4GenEntry,
   complexTriplet8GeVEntry, twoHDMAlignmentEntry, minimalSU5Entry, tevFlavorNPEntry]

/-- Real singlet portal forward map onto the 2-observable ATLAS Run-2 `(κ_V, κ_F)` plane. -/
noncomputable def singletPortalKappaVFMap (x : Fin 1 → ℝ) : Obs (2 + 0) :=
  ![Real.cos (x 0), Real.cos (x 0)]

/-- **Real Singlet Portal Output-Side Dimension on `(κ_V, κ_F)`:** `paramsOn = 1` and
`testedPredictionsOn 2 0 = 1`, preserved identically under ATLAS correlated whitening. -/
theorem singletPortal_kappaVF_paramsOn :
    paramsOn singletPortalKappaVFMap singletPortalDomain = 1 ∧
      predictionsOn singletPortalKappaVFMap singletPortalDomain = 1 ∧
      testedPredictionsOn 2 0 singletPortalKappaVFMap singletPortalDomain = 1 ∧
      paramsOn (atlasRun2HiggsKappaVF.toCovMeasurement.whiten ∘ singletPortalKappaVFMap)
        singletPortalDomain = 1 := by
  have hdiff : Differentiable ℝ singletPortalKappaVFMap := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact Real.differentiable_cos.comp (differentiable_apply 0)
  have hup : paramsOn singletPortalKappaVFMap singletPortalDomain ≤ 1 :=
    paramsOn_le_of_factorOn singletPortalKappaVFMap hdiff.differentiableOn id (mapsTo_univ _ _)
  let π : Obs 2 → Obs 1 := fun y _ => y 0
  have hπdiff : Differentiable ℝ π := by rw [differentiable_pi]; intro _; exact differentiable_apply 0
  let U : Set (Obs 1) := {z | 0 < z 0 ∧ z 0 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)
  have hsub : U ⊆ π '' (singletPortalKappaVFMap '' singletPortalDomain) := fun z ⟨hz0, hz1⟩ => by
    refine ⟨singletPortalKappaVFMap ![Real.arccos (z 0)], ⟨![Real.arccos (z 0)], ?_, rfl⟩, ?_⟩
    · exact ⟨Real.arccos_pos.mpr hz1, Real.arccos_lt_pi_div_two.mpr hz0⟩
    · funext i; fin_cases i; change Real.cos (Real.arccos (z 0)) = z 0; exact Real.cos_arccos (by linarith) hz1.le
  have hmem : π '' (singletPortalKappaVFMap '' singletPortalDomain) ∈ 𝓝 (fun _ : Fin 1 => (1 / 2 : ℝ)) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) hsub
  have hlow : 1 ≤ paramsOn singletPortalKappaVFMap singletPortalDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπdiff)
  have hPar : paramsOn singletPortalKappaVFMap singletPortalDomain = 1 := by omega
  have hTP : testedParamsOn 2 0 singletPortalKappaVFMap singletPortalDomain = 1 := by
    have hproj : testedProj 2 0 = id := by funext y i; rfl
    simpa [testedParamsOn, hproj] using hPar
  refine ⟨hPar, by unfold predictionsOn; omega, (futurePredictionsOn_eq_of_exact hPar hTP).1, ?_⟩
  rw [atlasRun2HiggsKappaVF.paramsOn_whiten_eq, hPar]

private lemma passes_eq_true {e : CorrelatedNumericalEntry}
    (hchi : jointCorrelatedChi2 e ≤ chi2Crit4) (hr : e.passesRareLimits = true)
    (hg : e.passesCoupledRG = true) : passesCorrelatedNumerical e = true := by
  simp [passesCorrelatedNumerical, decide_eq_true hchi, hr, hg]

private lemma passes_eq_false_of_chi2 {e : CorrelatedNumericalEntry}
    (hchi : chi2Crit4 < jointCorrelatedChi2 e) : passesCorrelatedNumerical e = false := by
  simp [passesCorrelatedNumerical, decide_eq_false (not_le.mpr hchi)]

private lemma sm3_chi2_lt : jointCorrelatedChi2 sm3Entry < chi2Crit4 := by
  simp only [jointCorrelatedChi2, sm3Entry, chi2Crit4, chi2CritOfDof,
    pdg2024ObliqueST_ratChi2Cov_eval, atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num

/-- **Benchmark 1 (`SM_3`):** passes the correlated 4-dof test (`< 9.49`) and exhibits
Yukawa-coupled 2-loop Higgs quartic zero-crossing strictly inside `t ∈ (16, 20)`. -/
theorem sm3_benchmark_verified :
    jointCorrelatedChi2 sm3Entry < chi2Crit4 ∧ passesCorrelatedNumerical sm3Entry = true ∧
      0 < (fromLoopState (smRunLoop 16 1)).lam ∧ (fromLoopState (smRunLoop 20 1)).lam < 0 :=
  ⟨sm3_chi2_lt, passes_eq_true sm3_chi2_lt.le rfl rfl,
   sm_higgs_instability_certificate.2.1, sm_higgs_instability_certificate.2.2.1⟩

/-- **Benchmarks 2 & 3 (Real Singlet Portal):** `cos α = 49/50` passes (`< 9.49`, `paramsOn = 1`,
`1` tested prediction on `(κ_V, κ_F)`), while `cos α = 7/10` is excluded (`> 100`). -/
theorem realSinglet_benchmarks_verified :
    jointCorrelatedChi2 realSinglet098Entry < chi2Crit4 ∧
      passesCorrelatedNumerical realSinglet098Entry = true ∧
      paramsOn singletPortalKappaVFMap singletPortalDomain = 1 ∧
      testedPredictionsOn 2 0 singletPortalKappaVFMap singletPortalDomain = 1 ∧
      100 < jointCorrelatedChi2 realSinglet070Entry ∧
      passesCorrelatedNumerical realSinglet070Entry = false := by
  have hlt : jointCorrelatedChi2 realSinglet098Entry < chi2Crit4 := by
    simp only [jointCorrelatedChi2, realSinglet098Entry, chi2Crit4, chi2CritOfDof,
      pdg2024ObliqueST_ratChi2Cov_eval, atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num
  have hgt : 100 < jointCorrelatedChi2 realSinglet070Entry := by
    simp only [jointCorrelatedChi2, realSinglet070Entry,
      pdg2024ObliqueST_ratChi2Cov_eval, atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num
  exact ⟨hlt, passes_eq_true hlt.le rfl rfl, singletPortal_kappaVF_paramsOn.1,
    singletPortal_kappaVF_paramsOn.2.2.1, hgt,
    passes_eq_false_of_chi2 (by rw [chi2Crit4_eq]; linarith)⟩

/-- **Benchmark 4 (Chiral 4th Generation):** the mass-degenerate point `(ΔS, ΔT) = (0.21, 0)` is
excluded on correlated `(S, T)` (`χ² ≈ 43.2 > 15`); separately, heavy-quark gluon fusion `κ_g = 3`
(`χ² > 150` against LHC Run-2 `κ_g = 1.01 ± 0.06`) excludes the generic mass-split 4th generation
(`chiral4gen_oblique_and_higgs_excluded`). -/
theorem chiral4Gen_benchmark_excluded :
    15 < pdg2024ObliqueST.ratChi2Cov chiral4GenEntry.stPred ∧
      15 < jointCorrelatedChi2 chiral4GenEntry ∧
      passesCorrelatedNumerical chiral4GenEntry = false ∧
      ((1 / 5 : ℝ) < deltaS_4gen ∧ kappaG_4gen = 3 ∧ sigmaGGH_ratio_4gen = 9 ∧
        (150 : ℝ) < ((kappaG_4gen : ℝ) - 101 / 100) ^ 2 / ((6 / 100 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2)) := by
  have hst : 15 < pdg2024ObliqueST.ratChi2Cov chiral4GenEntry.stPred := by
    simp only [chiral4GenEntry, pdg2024ObliqueST_ratChi2Cov_eval]; norm_num
  have hjoint : 15 < jointCorrelatedChi2 chiral4GenEntry := by
    unfold jointCorrelatedChi2
    linarith [hst, atlasRun2HiggsKappaVF.ratChi2Cov_nonneg chiral4GenEntry.higgsKappaPred]
  have h4 := chiral4gen_oblique_and_higgs_excluded
  exact ⟨hst, hjoint, passes_eq_false_of_chi2 (by rw [chi2Crit4_eq]; linarith),
    ⟨h4.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2⟩⟩

/-- **Non-Degenerate Chiral 4th Generation Contrast:** allowing doublet mass splitting (`ΔT = 0.29`)
drops the correlated PDG 2024 `(S, T)` `χ²` from `≈ 43.2` down to the `S`-only marginal `≈ 6.26 < 7
< 9.49`, showing that `(S, T)` excludes only the mass-degenerate point whereas the gluon-fusion
`κ_g = 3` bound (`χ² > 150`) excludes the generic chiral 4th generation. -/
theorem chiral4Gen_split_relieves_ST_requires_kappaG :
    pdg2024ObliqueST.ratChi2Cov ![21 / 100, 29 / 100] < 7 ∧
      pdg2024ObliqueST.ratChi2Cov ![21 / 100, 29 / 100] < chi2Crit4 := by
  have hlt : pdg2024ObliqueST.ratChi2Cov ![21 / 100, 29 / 100] < 7 := by
    simp only [pdg2024ObliqueST_ratChi2Cov_eval]; norm_num
  exact ⟨hlt, by rw [chi2Crit4_eq]; linarith⟩

/-- **Benchmark 5 (`Y = 1` Complex Scalar Triplet):** `v_T = 8 GeV` (`ΔT = -27/100`) is excluded
by correlated `(S, T)` (`> 25`), whereas `v_T = 1/2 GeV` (`ΔT = -1/1000`) passes (`< 9.49`). -/
theorem complexTriplet_benchmarks_verified :
    |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) 8 - (-27 / 100 : ℝ)| < 1 / 1000 ∧
      25 < pdg2024ObliqueST.ratChi2Cov complexTriplet8GeVEntry.stPred ∧
      passesCorrelatedNumerical complexTriplet8GeVEntry = false ∧
      |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (1 / 2) - (-1 / 1000 : ℝ)| < 1 / 1000 ∧
      jointCorrelatedChi2 complexTripletHalfGeVEntry < chi2Crit4 ∧
      passesCorrelatedNumerical complexTripletHalfGeVEntry = true := by
  have hst : 25 < pdg2024ObliqueST.ratChi2Cov complexTriplet8GeVEntry.stPred := by
    simp only [complexTriplet8GeVEntry, pdg2024ObliqueST_ratChi2Cov_eval]; norm_num
  have hgt : chi2Crit4 < jointCorrelatedChi2 complexTriplet8GeVEntry := by
    unfold jointCorrelatedChi2
    have hnn := atlasRun2HiggsKappaVF.ratChi2Cov_nonneg complexTriplet8GeVEntry.higgsKappaPred
    rw [chi2Crit4_eq]; linarith
  have hlt : jointCorrelatedChi2 complexTripletHalfGeVEntry < chi2Crit4 := by
    simp only [jointCorrelatedChi2, complexTripletHalfGeVEntry, chi2Crit4, chi2CritOfDof,
      pdg2024ObliqueST_ratChi2Cov_eval, atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num
  exact ⟨by unfold deltaT_complexTriplet alphaMZInvPDG ewVevGeV; norm_num,
    hst, passes_eq_false_of_chi2 hgt,
    by unfold deltaT_complexTriplet alphaMZInvPDG ewVevGeV; norm_num,
    hlt, passes_eq_true hlt.le rfl rfl⟩

/-- **Benchmark 6 (Type-II 2HDM Alignment Limit):** ties SM on `(S, T, κ_V, κ_F)` and passes,
yet ranks strictly behind `SM_3` under `occamBetter` due to extra `freeDials`. -/
theorem twoHDMAlignment_benchmark_verified :
    jointCorrelatedChi2 twoHDMAlignmentEntry = jointCorrelatedChi2 sm3Entry ∧
      passesCorrelatedNumerical twoHDMAlignmentEntry = true ∧
      occamBetter (scoreCorrelatedNumerical sm3Entry)
        (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true ∧
      (∀ beta : ℝ, Real.sin beta ≠ 0 → Real.cos beta ≠ 0 →
        thdmKappaW beta (beta - Real.pi / 2) = 1 ∧
        thdmTypeIKappaF beta (beta - Real.pi / 2) = 1 ∧
        thdmTypeIIKappaD beta (beta - Real.pi / 2) = 1) :=
  ⟨rfl, passes_eq_true sm3_chi2_lt.le rfl rfl,
   by simp [occamBetter, scoreCorrelatedNumerical, sm3Entry, twoHDMAlignmentEntry],
   thdm_custodial_and_alignment.2.2⟩

/-- **Benchmark 7 (Minimal `SU(5)` at `M_X = 2 × 10¹⁵ GeV`):** excluded by both Yukawa-coupled
2-loop gauge non-unification at `t = 32` and Super-K dimension-6 proton decay. -/
theorem minimalSU5_benchmark_excluded :
    passesCorrelatedNumerical minimalSU5Entry = false ∧
      (8 < alphaInvOfLoop (smRunLoop 32 1).g2sq - alphaInvOfLoop (smRunLoop 32 1).g1sq ∧
       7 < alphaInvOfLoop (smRunLoop 32 1).g3sq - alphaInvOfLoop (smRunLoop 32 1).g1sq) ∧
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (2 * 10 ^ 15) (1 / 40)) :=
  ⟨by simp [passesCorrelatedNumerical, minimalSU5Entry], sm_coupled_vs_gauge_only_t32.2.2.2,
   (protonDecay_scaling_and_superK_bound.2.2.1 (2 * 10 ^ 15) (by norm_num) le_rfl).2⟩

/-- **Benchmark 8 (TeV Flavor-Violating NP, `Λ = 1 TeV, |δ₁₂| = 10⁻³`):** fits `(S, T, κ_V, κ_F)`
identically to SM (`< 9.49`), yet is excluded by MEG II `μ → eγ`. -/
theorem tevFlavorNP_benchmark_excluded :
    jointCorrelatedChi2 tevFlavorNPEntry < chi2Crit4 ∧
      passesCorrelatedNumerical tevFlavorNPEntry = false ∧
      ¬ meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma 1000 (1 / 1000)) :=
  ⟨sm3_chi2_lt, by simp [passesCorrelatedNumerical, tevFlavorNPEntry],
   muToEGamma_scaling_and_meg2_bounds.2.2.1 (1 / 1000) (by norm_num)⟩

/-! ## 3. Provenance Separation, Occam Ranking, Correlation Discrimination, and Master Theorem -/

/-- **Provenance-Separation Theorem:** every numerical benchmark entry is `.numericalComputed`
with valid non-negative tolerances, clearly separated from `.modelInferred` global fits and
`.rawDirect` laboratory readings (`rareProcessLimits2024`). -/
theorem provenance_separation_verified :
    correlatedNumericalSuite.all (·.hasValidProvenance) = true ∧
      complexTripletHalfGeVEntry.hasValidProvenance = true ∧
      (pdg2024ObliqueST.provenance 0).isModelInferred = true ∧
      (atlasRun2HiggsKappaVF.provenance 0).isModelInferred = true ∧
      rareProcessLimits2024.muEGamma.provenance.isDirectReading = true ∧
      rareProcessLimits2024.protonPi0.provenance.isDirectReading = true ∧
      rareProcessLimits2024.protonKnu.provenance.isDirectReading = true ∧
      rareProcessLimits2024.bToXsGamma.expProvenance.isDirectReading = true := by
  have h := rare_process_limits_sanity
  refine ⟨?_, ?_, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
  · simp [correlatedNumericalSuite, CorrelatedNumericalEntry.hasValidProvenance,
      EvalLayer.isNumericalComputed, EvalLayer.hasValidProvenance,
      sm3Entry, realSinglet098Entry, realSinglet070Entry, chiral4GenEntry,
      complexTriplet8GeVEntry, twoHDMAlignmentEntry, minimalSU5Entry, tevFlavorNPEntry]; norm_num
  · simp [CorrelatedNumericalEntry.hasValidProvenance, EvalLayer.isNumericalComputed,
      EvalLayer.hasValidProvenance, complexTripletHalfGeVEntry]; norm_num

/-- **Occam Ranking on the 8-Model Correlated Numerical Suite:** filters out all 5 excluded
models and strictly ranks the 3 survivors `SM_3 ≺ RealSinglet_cos098 ≺ TwoHDM_TypeII_Alignment`. -/
theorem correlated_suite_occam_ranking :
    let scored := correlatedNumericalSuite.map scoreCorrelatedNumerical
    occamRank scored =
      [scoreCorrelatedNumerical sm3Entry, scoreCorrelatedNumerical realSinglet098Entry,
       scoreCorrelatedNumerical twoHDMAlignmentEntry] ∧
    occamSelect scored = some (scoreCorrelatedNumerical sm3Entry) ∧
    occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical realSinglet098Entry) = true ∧
    occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true ∧
    occamBetter (scoreCorrelatedNumerical realSinglet098Entry) (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true := by
  have hprov := provenance_separation_verified.1
  simp only [correlatedNumericalSuite, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hprov
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := hprov
  have hsurv : occamSurvivors (correlatedNumericalSuite.map scoreCorrelatedNumerical) =
      [scoreCorrelatedNumerical sm3Entry, scoreCorrelatedNumerical realSinglet098Entry,
       scoreCorrelatedNumerical twoHDMAlignmentEntry] := by
    simp only [occamSurvivors, correlatedNumericalSuite, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil,
      scoreCorrelatedNumerical_survives_eq _ hp1, scoreCorrelatedNumerical_survives_eq _ hp2,
      scoreCorrelatedNumerical_survives_eq _ hp3, scoreCorrelatedNumerical_survives_eq _ hp4,
      scoreCorrelatedNumerical_survives_eq _ hp5, scoreCorrelatedNumerical_survives_eq _ hp6,
      scoreCorrelatedNumerical_survives_eq _ hp7, scoreCorrelatedNumerical_survives_eq _ hp8,
      sm3_benchmark_verified.2.1, realSinglet_benchmarks_verified.2.1,
      realSinglet_benchmarks_verified.2.2.2.2.2, chiral4Gen_benchmark_excluded.2.2.1,
      complexTriplet_benchmarks_verified.2.2.1, twoHDMAlignment_benchmark_verified.2.1,
      minimalSU5_benchmark_excluded.1, tevFlavorNP_benchmark_excluded.2.1,
      ↓reduceIte, Bool.false_eq_true]
  have hb12 : occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical realSinglet098Entry) = true := by
    simp [occamBetter, scoreCorrelatedNumerical, sm3Entry, realSinglet098Entry]
  have hb16 : occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true :=
    twoHDMAlignment_benchmark_verified.2.2.1
  have hb26 : occamBetter (scoreCorrelatedNumerical realSinglet098Entry) (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true := by
    simp [occamBetter, scoreCorrelatedNumerical, realSinglet098Entry, twoHDMAlignmentEntry]
  have hrank : occamRank (correlatedNumericalSuite.map scoreCorrelatedNumerical) =
      [scoreCorrelatedNumerical sm3Entry, scoreCorrelatedNumerical realSinglet098Entry,
       scoreCorrelatedNumerical twoHDMAlignmentEntry] := by
    unfold occamRank; rw [hsurv]; simp [occamInsert, occamBetter_asymm hb26, occamBetter_asymm hb12]
  exact ⟨hrank, by simp [occamSelect, hrank], hb12, hb16, hb26⟩

/-- Probe model `(ΔS, ΔT) = (15/100, -15/100)`, `(κ_V, κ_F) = (1, 1)` testing off-diagonal `(S, T)`. -/
def offDiagSTProbeEntry : CorrelatedNumericalEntry :=
  ⟨"OffDiagST_Probe_15em2",
    .numericalComputed "Oblique probe (Delta S, Delta T) = (+0.15, -0.15), (kappa_V, kappa_F) = (1, 1)"
      "Benchmark correlation-sensitivity probe tolerance",
    ![15 / 100, -15 / 100], ![1, 1], ![0, 0], ![0, 0], true, true, 0, 0⟩

/-- **Off-Diagonal `(S, T)` Correlation Changes Model Verdict:** `(ΔS, ΔT) = (15/100, -15/100)`
passes a naive diagonal `χ² ≤ 9.49` cut (`< 8`), yet is overwhelmingly excluded (`> 65`) by the
true correlated covariance (`passesCorrelatedNumerical = false`). -/
theorem off_diagonal_st_changes_model_verdict :
    jointDiagChi2 offDiagSTProbeEntry < 8 ∧ jointDiagChi2 offDiagSTProbeEntry ≤ chi2Crit4 ∧
      65 < jointCorrelatedChi2 offDiagSTProbeEntry ∧
      passesCorrelatedNumerical offDiagSTProbeEntry = false ∧
      (jointCorrelatedChi2 offDiagSTProbeEntry : ℝ) =
        pdg2024ObliqueST.toCovMeasurement.chi2Cov (fun i => (offDiagSTProbeEntry.stPred i : ℝ)) +
        atlasRun2HiggsKappaVF.toCovMeasurement.chi2Cov (fun i => (offDiagSTProbeEntry.higgsKappaPred i : ℝ)) := by
  have hdiag : jointDiagChi2 offDiagSTProbeEntry < 8 := by
    simp only [jointDiagChi2, offDiagSTProbeEntry,
      pdg2024ObliqueST_ratChi2Diag_eval, atlasRun2HiggsKappaVF_ratChi2Diag_eval]; norm_num
  have hcov : 65 < jointCorrelatedChi2 offDiagSTProbeEntry := by
    simp only [jointCorrelatedChi2, offDiagSTProbeEntry,
      pdg2024ObliqueST_ratChi2Cov_eval, atlasRun2HiggsKappaVF_ratChi2Cov_eval]; norm_num
  exact ⟨hdiag, by rw [chi2Crit4_eq]; linarith, hcov,
    passes_eq_false_of_chi2 (by rw [chi2Crit4_eq]; linarith),
    jointCorrelatedChi2_cast_eq_real offDiagSTProbeEntry⟩

/-- **Master Theorem for the Correlated-Covariance Numerical Occam Layer:** bundles provenance
separation, all 8 benchmark verdicts (plus the small-VEV triplet contrast), 2-loop RG / rare-limit
witnesses, strict Occam ranking (`SM_3 ≺ RealSinglet_cos098 ≺ TwoHDM_TypeII_Alignment`),
off-diagonal `(S, T)` verdict reversal, and `paramsOn` invariance under correlated whitening. -/
theorem correlated_numerical_occam_layer_master :
    (correlatedNumericalSuite.length = 8 ∧ correlatedNumericalSuite.all (·.hasValidProvenance) = true ∧
      rareProcessLimits2024.muEGamma.provenance.isDirectReading = true ∧
      (pdg2024ObliqueST.provenance 0).isModelInferred = true) ∧
    (passesCorrelatedNumerical sm3Entry = true ∧ passesCorrelatedNumerical realSinglet098Entry = true ∧
      passesCorrelatedNumerical realSinglet070Entry = false ∧ passesCorrelatedNumerical chiral4GenEntry = false ∧
      passesCorrelatedNumerical complexTriplet8GeVEntry = false ∧
      passesCorrelatedNumerical complexTripletHalfGeVEntry = true ∧
      passesCorrelatedNumerical twoHDMAlignmentEntry = true ∧
      passesCorrelatedNumerical minimalSU5Entry = false ∧ passesCorrelatedNumerical tevFlavorNPEntry = false) ∧
    (0 < (fromLoopState (smRunLoop 16 1)).lam ∧ (fromLoopState (smRunLoop 20 1)).lam < 0 ∧
      8 < alphaInvOfLoop (smRunLoop 32 1).g2sq - alphaInvOfLoop (smRunLoop 32 1).g1sq ∧
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (2 * 10 ^ 15) (1 / 40)) ∧
      ¬ meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma 1000 (1 / 1000))) ∧
    (occamSelect (correlatedNumericalSuite.map scoreCorrelatedNumerical) = some (scoreCorrelatedNumerical sm3Entry) ∧
      occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical realSinglet098Entry) = true ∧
      occamBetter (scoreCorrelatedNumerical sm3Entry) (scoreCorrelatedNumerical twoHDMAlignmentEntry) = true) ∧
    (jointDiagChi2 offDiagSTProbeEntry < 8 ∧ 65 < jointCorrelatedChi2 offDiagSTProbeEntry ∧
      passesCorrelatedNumerical offDiagSTProbeEntry = false) ∧
    (∀ (α : Type*) (n k : ℕ) (D : RatCovDataset n) (f : α → Obs n) (S : Set α) (tol : Fin k → ℝ),
      paramsOn (attachFixedTolerances tol ∘ D.toCovMeasurement.whiten ∘ f) S = paramsOn f S) :=
  ⟨⟨rfl, provenance_separation_verified.1, provenance_separation_verified.2.2.2.2.1, provenance_separation_verified.2.2.1⟩,
   ⟨sm3_benchmark_verified.2.1, realSinglet_benchmarks_verified.2.1, realSinglet_benchmarks_verified.2.2.2.2.2,
      chiral4Gen_benchmark_excluded.2.2.1, complexTriplet_benchmarks_verified.2.2.1,
      complexTriplet_benchmarks_verified.2.2.2.2.2, twoHDMAlignment_benchmark_verified.2.1,
      minimalSU5_benchmark_excluded.1, tevFlavorNP_benchmark_excluded.2.1⟩,
   ⟨sm3_benchmark_verified.2.2.1, sm3_benchmark_verified.2.2.2, minimalSU5_benchmark_excluded.2.1.1,
      minimalSU5_benchmark_excluded.2.2, tevFlavorNP_benchmark_excluded.2.2⟩,
   ⟨correlated_suite_occam_ranking.2.1, correlated_suite_occam_ranking.2.2.1, correlated_suite_occam_ranking.2.2.2.1⟩,
   ⟨off_diagonal_st_changes_model_verdict.1, off_diagonal_st_changes_model_verdict.2.2.1, off_diagonal_st_changes_model_verdict.2.2.2.1⟩,
   fun _ _ _ D f S tol => (correlated_numerical_layer_preserves_paramsOn D f S tol).1⟩

end EverythingIsALie.Foundations.Occam