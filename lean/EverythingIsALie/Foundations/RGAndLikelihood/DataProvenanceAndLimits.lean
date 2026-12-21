/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.MeasurementUncertainty
import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Data.ExperimentalBenchmarks

/-!
# Data Provenance, Observable-Domain Gating, One-Sided Limits, and Dof-Aware `χ²`

Pure-data provenance and statistical-threshold primitives supporting unified Occam theory
selection across particle-physics and cosmological datasets:

1. **Provenance & Observable Tags (`DataProvenance`, `ObservableTag`):** distinguishes raw
   direct measurements from model-inferred inputs (e.g. `α_s(M_Z)` via perturbative SM fits or
   `Σm_ν` under flat `ΛCDM`) and tags each observable coordinate for domain-compatibility gating.
2. **General One-Sided Limits (`OneSidedLimit`):** uniform lower/upper experimental exclusion
   bounds with confidence levels and provenance, instantiated for Super-K proton decay, LHC
   gluino, LEP chargino, DESI DR2 `Σm_ν`, BK18/PR4 tensor-to-scalar ratio, and the GEMMA reactor
   neutrino electric-charge upper limit.
3. **Tagged Datasets & Domain Matching (`TaggedMeasurement`, `canScoreModel`):** pairs a
   rational measurement dataset and explicit theory-error budget with tags, provenance, and
   one-sided limits, proving `cannot_score_missing_observable` whenever a required observable is
   unsupported by a candidate theory.
4. **Pre-Registered Dof-Aware `χ²` Thresholds, Linear-Constraint `χ²` Bounds, and Look-Elsewhere
   Fraction:** encoded standard upper-tail `χ²` quantile critical values for `dof = 1..6` at
   `α ∈ {0.05, 0.01, 0.0027}`, Bonferroni menu correction, Cauchy-Schwarz `χ²` lower bounds for
   linear relations, and a computable rational look-elsewhere fraction linked to
   `menu_chi2_occam_box_fraction_le`.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Provenance Tags and Observable Taxonomy -/

/-- Provenance classification distinguishing direct experimental measurements from quantities
inferred only under an explicit background modeling assumption. -/
inductive DataProvenance where
  | rawDirect (citation : String)
  | modelInferred (assumedModel : String) (citation : String)
  deriving DecidableEq, Repr

/-- Whether a provenance tag depends on an assumed background model. -/
def DataProvenance.isModelInferred : DataProvenance → Bool
  | .rawDirect _ => false
  | .modelInferred _ _ => true

/-- Whether a provenance tag is a direct experimental reading (not model-inferred). -/
def DataProvenance.isDirectReading : DataProvenance → Bool
  | .rawDirect _ => true
  | .modelInferred _ _ => false

theorem DataProvenance.isDirectReading_eq_not_isModelInferred (p : DataProvenance) :
    p.isDirectReading = !p.isModelInferred := by
  cases p <;> rfl

/-- Extract the assumed background model, if the input is model-inferred. -/
def DataProvenance.assumedModel? : DataProvenance → Option String
  | .rawDirect _ => none
  | .modelInferred m _ => some m

/-- Typed observable tags used to enforce domain compatibility between datasets and models. -/
inductive ObservableTag where
  | alpha1GUTInv
  | alpha2Inv
  | alpha3Inv
  | unificationScaleT
  | bsmThresholdScaleT
  | e2
  | sin2ThetaW
  | mzSqGeV2
  | mwSqGeV2
  | ckmVudSq
  | ckmVusSq
  | ckmVubSq
  | baryonMassN
  | baryonMassLambda
  | baryonMassSigma
  | baryonMassXi
  | electronCharge
  | neutronCharge
  | hydrogenAtomCharge
  | neutrinoCharge
  | alpha0Inv
  | fermiGF
  | mzGeV
  | mwGeV
  | mtGeV
  | mhGeV
  | deltaAlphaHad
  | protonLifetimeYr
  | gluinoMassGeV
  | charginoMassGeV
  | sumNuMassEv
  | cmbNs
  | cmbR
  | custom (name : String)
  deriving DecidableEq, Repr

/-! ## 2. General One-Sided Experimental Limits -/

/-- Direction of a one-sided experimental exclusion bound. -/
inductive LimitDir where
  | lower
  | upper
  deriving DecidableEq, Repr

/-- Pure-data one-sided experimental exclusion bound with provenance and confidence level. -/
structure OneSidedLimit where
  label : String
  tag : ObservableTag
  dir : LimitDir
  bound : ℚ
  confidenceLevel : String
  provenance : DataProvenance
  deriving DecidableEq, Repr

/-- Real-valued satisfaction predicate for a one-sided limit. -/
def OneSidedLimit.satisfiedBy (L : OneSidedLimit) (v : ℝ) : Prop :=
  match L.dir with
  | .lower => (L.bound : ℝ) ≤ v
  | .upper => v ≤ (L.bound : ℝ)

/-- Computable rational satisfaction check for a one-sided limit. -/
def OneSidedLimit.satisfiedByRat (L : OneSidedLimit) (v : ℚ) : Bool :=
  match L.dir with
  | .lower => decide (L.bound ≤ v)
  | .upper => decide (v ≤ L.bound)

theorem OneSidedLimit.satisfiedByRat_eq_true_iff (L : OneSidedLimit) (v : ℚ) :
    L.satisfiedByRat v = true ↔ L.satisfiedBy (v : ℝ) := by
  cases h : L.dir <;> simp [OneSidedLimit.satisfiedByRat, OneSidedLimit.satisfiedBy, h]

/-- Super-Kamiokande 90% CL lower limit `τ(p → e⁺ π⁰) ≥ 2.4 × 10³⁴ yr` (`arXiv:2010.16098`). -/
def superKProtonLimit : OneSidedLimit where
  label := "Super-K p -> e+ pi0 lifetime"
  tag := .protonLifetimeYr
  dir := .lower
  bound := 24 * (10 ^ 33 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .rawDirect "Super-K arXiv:2010.16098"

/-- PDG 2024 / ATLAS–CMS 95% CL direct lower limit `m_g̃ ≥ 2000 GeV`. -/
def lhcGluinoLimit : OneSidedLimit where
  label := "LHC gluino mass"
  tag := .gluinoMassGeV
  dir := .lower
  bound := 2000
  confidenceLevel := "95% CL"
  provenance := .rawDirect "PDG 2024 / ATLAS-CMS"

/-- PDG 2024 / LEP 95% CL direct lower limit `m_χ± ≥ 100 GeV`. -/
def lepCharginoLimit : OneSidedLimit where
  label := "LEP chargino mass"
  tag := .charginoMassGeV
  dir := .lower
  bound := 100
  confidenceLevel := "95% CL"
  provenance := .rawDirect "PDG 2024 / LEP"

/-- DESI DR2 + CMB 95% CL upper limit `Σm_ν ≤ 0.0642 eV` under flat `ΛCDM` (`arXiv:2503.14744`). -/
def desiDR2NuSumLimit : OneSidedLimit where
  label := "DESI DR2 + CMB neutrino mass sum"
  tag := .sumNuMassEv
  dir := .upper
  bound := 642 / 10000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "flat ΛCDM" "DESI DR2 arXiv:2503.14744"

/-- BK18/PR4 95% CL upper limit `r_{0.05} ≤ 0.032` under `ΛCDM + r` (`arXiv:2112.07961`). -/
def bk18PR4TensorLimit : OneSidedLimit where
  label := "BK18/PR4 tensor-to-scalar ratio"
  tag := .cmbR
  dir := .upper
  bound := 32 / 1000
  confidenceLevel := "95% CL"
  provenance := .modelInferred "ΛCDM + r" "BK18/PR4 arXiv:2112.07961"

/-- PDG 2024 / GEMMA reactor `ν̄_e–e⁻` scattering laboratory 90% CL upper limit
`|q_ν / e| ≤ 1.5 × 10⁻¹²` (Beda et al. 2013, Studenikin 2014; zero stellar-model assumptions). -/
def neutrinoChargeLimit : OneSidedLimit where
  label := "GEMMA reactor neutrino charge |q_nu / e|"
  tag := .neutrinoCharge
  dir := .upper
  bound := 15 / (10 ^ 13 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .rawDirect "PDG 2024 / GEMMA reactor nu_e-e scattering (Beda et al. 2013, Studenikin 2014)"

/-- PDG 2024 astrophysical `|q_ν / e|` 90% CL upper limit (`4 × 10⁻¹⁷`, `modelInferred` under
red-giant plasmon-decay stellar cooling; kept separate from laboratory `rawDirect` runs). -/
def astroNeutrinoChargeLimit : OneSidedLimit where
  label := "Astrophysical neutrino charge |q_nu / e|"
  tag := .neutrinoCharge
  dir := .upper
  bound := 4 / (10 ^ 17 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .modelInferred "stellar cooling / red-giant plasmon decay" "PDG 2024"

/-- Anchor check tying encoded physical limits to `Data.ExperimentalBenchmarks` and verifying
lower/upper exclusion polarity on concrete witnesses. -/
theorem physicalLimits_anchored_and_sane :
    (superKProtonLimit.bound : ℝ) = particlePrecision2025.protonLifetimeMinYr ∧
      (desiDR2NuSumLimit.bound : ℝ) = desiDR2MassSumBoundEv ∧
      (bk18PR4TensorLimit.bound : ℝ) = pactlb2025.rMax95 ∧
      lhcGluinoLimit.satisfiedByRat 2500 = true ∧
      lhcGluinoLimit.satisfiedByRat 100 = false ∧
      lepCharginoLimit.satisfiedByRat 100 = true ∧
      lepCharginoLimit.satisfiedByRat 90 = false ∧
      desiDR2NuSumLimit.satisfiedByRat (6 / 100) = true ∧
      desiDR2NuSumLimit.satisfiedByRat (1 / 10) = false ∧
      bk18PR4TensorLimit.satisfiedByRat (1 / 100) = true ∧
      bk18PR4TensorLimit.satisfiedByRat (5 / 100) = false ∧
      neutrinoChargeLimit.satisfiedByRat 0 = true ∧
      neutrinoChargeLimit.satisfiedByRat (1 / 1000) = false := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · unfold superKProtonLimit particlePrecision2025; norm_num
  · unfold desiDR2NuSumLimit desiDR2MassSumBoundEv; norm_num
  · unfold bk18PR4TensorLimit pactlb2025; norm_num

/-! ## 3. Tagged Measurement Datasets and Observable-Domain Matching Gate -/

/-- Measurement dataset bundling rational central values and `1σ` measurement errors, an explicit
nonnegative theory-error vector `sigmaTh`, observable tags, provenance tags, and one-sided
experimental exclusion limits. -/
structure TaggedMeasurement (n : ℕ) where
  base : RatMeasurement n
  sigmaTh : Fin n → ℚ
  sigmaTh_nonneg : ∀ i, 0 ≤ sigmaTh i
  tags : Fin n → ObservableTag
  provenance : Fin n → DataProvenance
  limits : List OneSidedLimit

/-- Total diagonal measurement + quadrature theory-error `Measurement n` (`σ_tot² = σ_meas² + σ_th²`). -/
noncomputable def TaggedMeasurement.toMeasurementWithTh {n : ℕ} (D : TaggedMeasurement n) :
    Measurement n :=
  D.base.toMeasurement.withTheoryError
    (fun i => (D.sigmaTh i : ℝ))
    (fun i => by exact_mod_cast D.sigmaTh_nonneg i)

/-- Ordered list of measured observable tags in `D`. -/
def TaggedMeasurement.measuredTags {n : ℕ} (D : TaggedMeasurement n) : List ObservableTag :=
  (List.finRange n).map D.tags

/-- Observable-domain compatibility gate: every required tag must be supported by the model. -/
def canScoreModel (requiredTags supportedTags : List ObservableTag) : Bool :=
  requiredTags.all (supportedTags.contains ·)

theorem canScoreModel_eq_true_iff (requiredTags supportedTags : List ObservableTag) :
    canScoreModel requiredTags supportedTags = true ↔
      ∀ t ∈ requiredTags, t ∈ supportedTags := by
  simp [canScoreModel, List.all_eq_true]

/-- **Observable-Domain Refusal Theorem:** if any required dataset observable `t` is absent from
a model's supported observables, `canScoreModel` returns `false`. -/
theorem cannot_score_missing_observable {requiredTags supportedTags : List ObservableTag}
    {t : ObservableTag} (hreq : t ∈ requiredTags) (hmiss : t ∉ supportedTags) :
    canScoreModel requiredTags supportedTags = false := by
  rw [Bool.eq_false_iff, ne_eq, canScoreModel_eq_true_iff]
  intro hall
  exact hmiss (hall t hreq)

/-- Whether any measured coordinate or one-sided limit in `D` relies on a background model. -/
def hasModelInferredInput {n : ℕ} (D : TaggedMeasurement n) : Bool :=
  (List.finRange n).any (fun i => (D.provenance i).isModelInferred) ||
    D.limits.any (fun L => L.provenance.isModelInferred)

/-- Explicit list of all assumed background models appearing in `D`'s coordinates or limits. -/
def inferredAssumptions {n : ℕ} (D : TaggedMeasurement n) : List String :=
  ((List.finRange n).filterMap (fun i => (D.provenance i).assumedModel?)) ++
    (D.limits.filterMap (fun L => L.provenance.assumedModel?))

theorem hasModelInferredInput_eq_true_iff {n : ℕ} (D : TaggedMeasurement n) :
    hasModelInferredInput D = true ↔
      (∃ i : Fin n, (D.provenance i).isModelInferred = true) ∨
        (∃ L ∈ D.limits, L.provenance.isModelInferred = true) := by
  simp [hasModelInferredInput, List.any_eq_true]

/-- Whether every measured coordinate and one-sided limit in `D` is a direct experimental
reading (`rawDirect`), with zero `modelInferred` inputs. -/
def TaggedMeasurement.allDirectReadings {n : ℕ} (D : TaggedMeasurement n) : Bool :=
  (List.finRange n).all (fun i => (D.provenance i).isDirectReading) &&
    D.limits.all (fun L => L.provenance.isDirectReading)

theorem TaggedMeasurement.allDirectReadings_eq_not_hasModelInferred {n : ℕ}
    (D : TaggedMeasurement n) :
    D.allDirectReadings = !hasModelInferredInput D := by
  unfold TaggedMeasurement.allDirectReadings hasModelInferredInput
  simp only [Bool.not_or, List.all_eq_not_any_not]
  congr 1
  · congr 2; funext i
    rw [DataProvenance.isDirectReading_eq_not_isModelInferred, Bool.not_not]
  · congr 2; funext L
    rw [DataProvenance.isDirectReading_eq_not_isModelInferred, Bool.not_not]

/-! ## 4. Pre-Registered Significance Levels, Dof-Aware `χ²`, and Linear-Constraint Bounds -/

/-- Pre-registered upper-tail significance levels for statistical `χ²` testing. -/
inductive PreRegisteredAlpha where
  | alpha005
  | alpha001
  | alpha3sigma
  deriving DecidableEq, Repr

/-- Exact rational significance level `α`. -/
def PreRegisteredAlpha.val : PreRegisteredAlpha → ℚ
  | .alpha005 => 1 / 20
  | .alpha001 => 1 / 100
  | .alpha3sigma => 27 / 10000

/-- Bonferroni-corrected per-model significance level `α / M` for a menu of size `M`. -/
def PreRegisteredAlpha.bonferroni (α : PreRegisteredAlpha) (menuSize : ℕ) : ℚ :=
  if menuSize == 0 then α.val else α.val / (menuSize : ℚ)

theorem PreRegisteredAlpha.val_pos (α : PreRegisteredAlpha) : 0 < α.val := by
  cases α <;> norm_num [PreRegisteredAlpha.val]

theorem PreRegisteredAlpha.bonferroni_le_val (α : PreRegisteredAlpha) {menuSize : ℕ}
    (hm : 1 ≤ menuSize) : α.bonferroni menuSize ≤ α.val := by
  have hne : (menuSize == 0) = false := by simp; omega
  rw [PreRegisteredAlpha.bonferroni, if_neg (by simp [hne])]
  have hmQ : (1 : ℚ) ≤ (menuSize : ℚ) := by exact_mod_cast hm
  exact div_le_self α.val_pos.le hmQ

/-- Encoded standard upper-tail `χ²` quantile critical values `χ²_{crit}(dof, α)` for `dof = 1..6`
(literature quantile table inputs, not derived from an incomplete-gamma integral).
At `dof = 0` (saturated / zero-prediction fit), returns `0`; callers must separately flag
`isSaturatedDof 0 = true` because a `dof = 0` fit is not a genuine statistical test.
For `dof ≥ 7`, returns a conservative linear fallback (`2 * dof`, `3 * dof`, `4 * dof`). -/
def chi2CritOfDof (dof : ℕ) (α : PreRegisteredAlpha) : ℚ :=
  match α, dof with
  | _, 0 => 0
  | .alpha005, 1 => 384 / 100
  | .alpha005, 2 => 599 / 100
  | .alpha005, 3 => 781 / 100
  | .alpha005, 4 => 949 / 100
  | .alpha005, 5 => 1107 / 100
  | .alpha005, 6 => 1259 / 100
  | .alpha005, k => 2 * (k : ℚ)
  | .alpha001, 1 => 663 / 100
  | .alpha001, 2 => 921 / 100
  | .alpha001, 3 => 1134 / 100
  | .alpha001, 4 => 1328 / 100
  | .alpha001, 5 => 1509 / 100
  | .alpha001, 6 => 1681 / 100
  | .alpha001, k => 3 * (k : ℚ)
  | .alpha3sigma, 1 => 9
  | .alpha3sigma, 2 => 1183 / 100
  | .alpha3sigma, 3 => 1416 / 100
  | .alpha3sigma, 4 => 1625 / 100
  | .alpha3sigma, 5 => 1821 / 100
  | .alpha3sigma, 6 => 2006 / 100
  | .alpha3sigma, k => 4 * (k : ℚ)

/-- Saturation flag: `true` iff `dof = 0` (zero tested predictions; any data fits trivially). -/
def isSaturatedDof (dof : ℕ) : Bool := (dof == 0)

/-- Genuine statistical test flag: `true` iff `dof ≥ 1` (at least one tested prediction). -/
def isGenuineStatisticalTest (dof : ℕ) : Bool := decide (0 < dof)

theorem chi2CritOfDof_nonneg (dof : ℕ) (α : PreRegisteredAlpha) :
    0 ≤ chi2CritOfDof dof α := by
  cases α <;> match dof with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [chi2CritOfDof]
    | k + 7 => simp only [chi2CritOfDof]; positivity

theorem chi2CritOfDof_pos_of_pos {dof : ℕ} (hd : 0 < dof) (α : PreRegisteredAlpha) :
    0 < chi2CritOfDof dof α := by
  cases α <;> match dof with
    | 0 => omega
    | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [chi2CritOfDof]
    | k + 7 => simp only [chi2CritOfDof]; positivity

/-- Real ellipsoid radius `τ = √(χ²_{crit}(dof, α))` matching `chi2Ellipsoid D τ`. -/
noncomputable def chi2ThresholdRadius (dof : ℕ) (α : PreRegisteredAlpha) : ℝ :=
  Real.sqrt (chi2CritOfDof dof α : ℝ)

theorem chi2ThresholdRadius_sq (dof : ℕ) (α : PreRegisteredAlpha) :
    chi2ThresholdRadius dof α ^ 2 = (chi2CritOfDof dof α : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast chi2CritOfDof_nonneg dof α)

theorem mem_chi2Ellipsoid_thresholdRadius_iff {n : ℕ} (D : Measurement n)
    (dof : ℕ) (α : PreRegisteredAlpha) (y : Obs n) :
    y ∈ chi2Ellipsoid D (chi2ThresholdRadius dof α) ↔
      chi2 D y ≤ (chi2CritOfDof dof α : ℝ) := by
  simp only [chi2Ellipsoid, Set.mem_ofPred_eq, chi2ThresholdRadius_sq]

/-- **Cauchy-Schwarz `χ²` Lower Bound for Linear Relations:** any point `y` obeying
`∑ᵢ cᵢ yᵢ = d` satisfies `(d - ∑ᵢ cᵢ μᵢ)² ≤ (∑ᵢ cᵢ² σᵢ²) · χ²(y)`. -/
theorem chi2_ge_of_linear_constraint {n : ℕ} (D : Measurement n)
    (c : Fin n → ℝ) (d : ℝ) {y : Obs n} (hy : ∑ i, c i * y i = d) :
    (d - ∑ i, c i * D.mean i) ^ 2 ≤ (∑ i, c i ^ 2 * D.sigma i ^ 2) * chi2 D y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => c i * D.sigma i) (fun i : Fin n => (y i - D.mean i) / D.sigma i)
  have hlin : ∑ i : Fin n, (c i * D.sigma i) * ((y i - D.mean i) / D.sigma i) =
      d - ∑ i : Fin n, c i * D.mean i := by
    have hterm : ∀ i : Fin n,
        (c i * D.sigma i) * ((y i - D.mean i) / D.sigma i) = c i * y i - c i * D.mean i := by
      intro i; field_simp [(D.sigma_pos i).ne']
    simp_rw [hterm, Finset.sum_sub_distrib, hy]
  have hsq : ∑ i : Fin n, (c i * D.sigma i) ^ 2 = ∑ i : Fin n, c i ^ 2 * D.sigma i ^ 2 :=
    Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
  rw [hlin, hsq] at hcs
  exact hcs

/-- Combine measurement uncertainties `σ_meas` in quadrature with an explicit nonnegative theory
variance `varTh` (`σ_tot_i² = σ_meas_i² + varTh_i`). -/
noncomputable def Measurement.withTheoryVar {n : ℕ} (D : Measurement n)
    (varTh : Fin n → ℝ) (_hv : ∀ i, 0 ≤ varTh i) : Measurement n :=
  D.withTheoryError (fun i => Real.sqrt (varTh i)) (fun _ => Real.sqrt_nonneg _)

theorem Measurement.sigma_withTheoryVar_sq {n : ℕ} (D : Measurement n)
    (varTh : Fin n → ℝ) (hv : ∀ i, 0 ≤ varTh i) (i : Fin n) :
    (D.withTheoryVar varTh hv).sigma i ^ 2 = D.sigma i ^ 2 + varTh i := by
  unfold Measurement.withTheoryVar
  rw [Measurement.sigma_withTheoryError_sq, Real.sq_sqrt (hv i)]

/-- Same Cauchy-Schwarz `χ²` lower bound on `TaggedMeasurement.toMeasurementWithTh`, expanded
directly into `σ_meas² + σ_th²` (free of square roots). -/
theorem chi2_tagged_ge_of_linear_constraint {n : ℕ} (D : TaggedMeasurement n)
    (c : Fin n → ℝ) (d : ℝ) {y : Obs n} (hy : ∑ i, c i * y i = d) :
    (d - ∑ i, c i * (D.base.mean i : ℝ)) ^ 2 ≤
      (∑ i, c i ^ 2 * ((D.base.sigma i : ℝ) ^ 2 + (D.sigmaTh i : ℝ) ^ 2)) *
        chi2 D.toMeasurementWithTh y := by
  have h := chi2_ge_of_linear_constraint D.toMeasurementWithTh c d hy
  have hsig : ∀ i : Fin n, D.toMeasurementWithTh.sigma i ^ 2 =
      (D.base.sigma i : ℝ) ^ 2 + (D.sigmaTh i : ℝ) ^ 2 := fun i =>
    Measurement.sigma_withTheoryError_sq D.base.toMeasurement _ _ i
  simp_rw [hsig] at h
  exact h

/-- **Exact Minimum `χ²` Witness on a Linear Hyperplane:** weighted orthogonal projection onto
`{y | ∑ᵢ cᵢ yᵢ = d}` achieves `χ²(y*) = (d - ∑ᵢ cᵢ μᵢ)² / (∑ᵢ cᵢ² σᵢ²)` exactly. -/
theorem exists_linear_constraint_chi2_eq {n : ℕ} (D : Measurement n)
    (c : Fin n → ℝ) (d : ℝ) (hV : 0 < ∑ i, c i ^ 2 * D.sigma i ^ 2) :
    ∃ y : Obs n, (∑ i, c i * y i = d) ∧
      chi2 D y = (d - ∑ i, c i * D.mean i) ^ 2 / (∑ i, c i ^ 2 * D.sigma i ^ 2) := by
  set V : ℝ := ∑ i, c i ^ 2 * D.sigma i ^ 2
  set Δ : ℝ := d - ∑ i, c i * D.mean i
  refine ⟨fun i => D.mean i + (Δ / V) * c i * D.sigma i ^ 2, ?_, ?_⟩
  · have hsum : ∑ i : Fin n, c i * (D.mean i + (Δ / V) * c i * D.sigma i ^ 2) =
        (∑ i, c i * D.mean i) + (Δ / V) * V := by
      have hterm : ∀ i : Fin n, c i * (D.mean i + (Δ / V) * c i * D.sigma i ^ 2) =
          c i * D.mean i + (Δ / V) * (c i ^ 2 * D.sigma i ^ 2) := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hsum, div_mul_cancel₀ _ hV.ne']; dsimp [Δ]; ring
  · unfold chi2
    have hterm : ∀ i : Fin n,
        ((D.mean i + (Δ / V) * c i * D.sigma i ^ 2 - D.mean i) / D.sigma i) ^ 2 =
          (Δ / V) ^ 2 * (c i ^ 2 * D.sigma i ^ 2) := fun i => by
      have hs : D.sigma i ≠ 0 := (D.sigma_pos i).ne'
      field_simp [hs]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (Δ / V) ^ 2 * V = Δ ^ 2 / V
    field_simp [hV.ne']

/-- **Hyperplane Minimum-`χ²` Normalization Invariance:** rescaling a linear constraint
`(c, d) ↦ (κ • c, κ * d)` by any `κ ≠ 0` leaves its exact minimum `χ²` strictly invariant. -/
theorem chi2_hyperplane_scale_invariant {n : ℕ} (D : Measurement n)
    (c : Fin n → ℝ) (d κ : ℝ) (hκ : κ ≠ 0) :
    (κ * d - ∑ i, (κ * c i) * D.mean i) ^ 2 / (∑ i, (κ * c i) ^ 2 * D.sigma i ^ 2) =
      (d - ∑ i, c i * D.mean i) ^ 2 / (∑ i, c i ^ 2 * D.sigma i ^ 2) := by
  have hnum : κ * d - ∑ i, (κ * c i) * D.mean i = κ * (d - ∑ i, c i * D.mean i) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hden : ∑ i, (κ * c i) ^ 2 * D.sigma i ^ 2 = κ ^ 2 * ∑ i, c i ^ 2 * D.sigma i ^ 2 := by
    simp_rw [mul_pow, mul_assoc, ← Finset.mul_sum]
  rw [hnum, mul_pow, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hκ)]

/-- Pure-data geometric specification for the finite-menu look-elsewhere volume-fraction bound
`M * 2^n * ((K + 2) * R / lam)^r * (τ / lam)^(n - r)`. -/
structure LookElsewhereSpec where
  n : ℕ
  r : ℕ
  K : ℚ
  R : ℚ
  lam : ℚ
  tau : ℚ
  deriving DecidableEq, Repr

/-- Computable rational look-elsewhere prior-box fraction upper bound for an `M`-model menu. -/
def lookElsewhereFractionBound (M n r : ℕ) (K R lam tau : ℚ) : ℚ :=
  (M : ℚ) * (2 : ℚ) ^ n * (((K + 2) * R / lam) ^ r) * ((tau / lam) ^ (n - r))

/-- Bridge linking the computable rational `lookElsewhereFractionBound` to the measure-theoretic
trials-penalty theorem `menu_chi2_occam_box_fraction_le` from `MeasurementUncertainty.lean`. -/
theorem menu_chi2_occam_box_fraction_le_rat
    {n r : ℕ} (hrn : r ≤ n) (D : Measurement n)
    {K R lam tau : ℚ} (hK : 0 ≤ K) (hlam : 0 < lam) (hR : 0 < R) (htau : 0 < tau) (htauR : tau ≤ R)
    (x₀ : Fin r → ℝ) (models : List ((Fin r → ℝ) → Obs n))
    (hmodels : ∀ g ∈ models, LipschitzOnWith ⟨(K : ℝ), by exact_mod_cast hK⟩
      (whiten D ∘ g) (Metric.closedBall x₀ (R : ℝ))) :
    volume (confBox D (lam : ℝ) ∩
        ⋃ g ∈ models, chi2Thickening D (tau : ℝ) (g '' Metric.closedBall x₀ (R : ℝ))) /
        volume (confBox D (lam : ℝ)) ≤
      ENNReal.ofReal (lookElsewhereFractionBound models.length n r K R lam tau : ℝ) := by
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hRR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have htauR' : (0 : ℝ) < (tau : ℝ) := by exact_mod_cast htau
  have htauLeR : (tau : ℝ) ≤ (R : ℝ) := by exact_mod_cast htauR
  have h := menu_chi2_occam_box_fraction_le D hrn hlamR x₀ hRR models hmodels htauR' htauLeR
  convert h using 2
  unfold lookElsewhereFractionBound
  push_cast
  rfl

end EverythingIsALie.Foundations.RGAndLikelihood