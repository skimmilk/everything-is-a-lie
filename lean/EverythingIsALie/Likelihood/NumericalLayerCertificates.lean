/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Likelihood.DataProvenanceAndLimits
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Numerical-Layer Precision Certificates: Oblique `(S, T, U)`, Higgs Couplings, Proton Decay, and Flavor Dipoles

Pure-data provenance-tagged certificate schema and closed-form 1- and 2-loop precision checks
separating proved algebraic/group-theoretic statements from externally computed numerical
certificates with pre-registered rational theory tolerances:

1. **Certificate Schema & `paramsOn` Invariance:** `EvalLayer`, `NumericalObservableCert`,
   `NumericalModelCert` (zero `Prop` fields), and `numerical_cert_preserves_paramsOn` proving
   that attaching fixed rational tolerances or quadrature theory errors preserves `paramsOn`.
2. **Peskin–Takeuchi 1-Loop `(S, T)` & Oblique `ΔM_W`:** degenerate chiral 4th generation
   (`ΔS = 2 / (3 π) > 1/5`, `κ_g = 3`, `σ(gg → H) = 9 σ_SM`), custodial-breaking `Y = 1`
   complex scalar triplet (`ΔT = -(2/α)(v_T²/v²)`, ruling out `v_T ≥ 4 GeV` against PDG 2024
   `ρ_0`, `|ΔT| > 1/4` for `v_T ≥ 8 GeV`, and `|ΔT| > 1/2` for `v_T ≥ 11 GeV`), real `Y = 0`
   triplet (`ΔT = +(4/α)(v_ξ²/v²)`), heavy vector-like fermion doublet decoupling (`ΔT_VL → 0`)
   and positivity, and the Maksymyk–Burgess–London linear `ΔM_W(ΔS, ΔT, ΔU)` response.
3. **Higgs Coupling Modifiers:** real singlet portal (`κ_W = κ_Z = κ_f = cos α`, exact sum rule
   `κ_V² + sin²α = 1`, `paramsOn = 1`, `testedPredictionsOn = 2`, `volume = 0`) and Type-I /
   Type-II 2HDM custodial equality `κ_W = κ_Z = sin(β - α)` with exact `β - α → π/2` alignment.
4. **Dimension-6 Proton Decay & 1-Loop Flavor Dipoles:** `p → e⁺ π⁰` with Aoki et al. (2017) /
   Yoo et al. (2022) lattice QCD matrix element (`M_X⁴` scaling, `M_X ≤ 2 × 10¹⁵ GeV` ruled out
   by Super-K at `α_GUT = 1/40`), `μ → eγ` vs MEG II (`3.1 × 10⁻¹³`), and `B → X_s γ` vs HFLAV
   2024 and Misiak et al. NNLO SM.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Likelihood
open EverythingIsALie.Parameters
/-! ## 1. Provenance-Tagged Numerical Certificate Schema and `paramsOn` Invariance -/

/-- Evaluation provenance layer separating proved algebraic/tree-level statements from
numerically computed loop/lattice certificates with explicit pre-registered tolerances. -/
inductive EvalLayer where
  | provedGroupTheory
  | provedTreeLevel
  | numericalComputed (toolFormula : String) (tolSource : String)
  deriving DecidableEq, Repr

/-- Whether an evaluation layer relies on a computed numerical formula/table. -/
def EvalLayer.isNumericalComputed : EvalLayer → Bool
  | .numericalComputed _ _ => true
  | _ => false

/-- Provenance completeness check: numerical certificates must name both formula and tolerance source. -/
def EvalLayer.hasValidProvenance : EvalLayer → Bool
  | .provedGroupTheory => true
  | .provedTreeLevel => true
  | .numericalComputed toolFormula tolSource => !toolFormula.isEmpty && !tolSource.isEmpty

/-- Pure-data certificate for a single predicted observable value and pre-registered theory error. -/
structure NumericalObservableCert where
  label : String
  tag : ObservableTag
  layer : EvalLayer
  pred : ℚ
  sigmaTh : ℚ
  deriving DecidableEq, Repr

def NumericalObservableCert.hasNonnegTol (c : NumericalObservableCert) : Bool := decide (0 ≤ c.sigmaTh)
def NumericalObservableCert.isValid (c : NumericalObservableCert) : Bool := c.hasNonnegTol && c.layer.hasValidProvenance

/-- Pure-data model certificate bundling claimed free dials and provenance-tagged observables. -/
structure NumericalModelCert where
  modelName : String
  freeDials : ℕ
  observables : List NumericalObservableCert
  deriving DecidableEq, Repr

def NumericalModelCert.numObservables (m : NumericalModelCert) : ℕ := m.observables.length
def NumericalModelCert.claimedPredictions (m : NumericalModelCert) : ℕ := m.observables.length - m.freeDials
def NumericalModelCert.allValid (m : NumericalModelCert) : Bool := m.observables.all (·.isValid)
def NumericalModelCert.usesNumericalLayer (m : NumericalModelCert) : Bool :=
  m.observables.any (fun c => c.layer.isNumericalComputed)

/-- Augment an observable vector `y : Obs n` with a fixed tolerance/error-bar vector `tol : Fin k → ℝ`. -/
def attachFixedTolerances {n k : ℕ} (tol : Fin k → ℝ) (y : Obs n) : Obs (n + k) := Fin.append y tol

theorem attachFixedTolerances_differentiable {n k : ℕ} (tol : Fin k → ℝ) :
    Differentiable ℝ (attachFixedTolerances (n := n) tol) := by
  rw [differentiable_pi]; intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa [attachFixedTolerances, Fin.append_left] using (differentiable_apply a : Differentiable ℝ (fun y : Obs n => y a))
  · simp [attachFixedTolerances, Fin.append_right]

theorem testedProj_attachFixedTolerances {n k : ℕ} (tol : Fin k → ℝ) (y : Obs n) :
    testedProj n k (attachFixedTolerances tol y) = y := by
  funext i; simp [testedProj, attachFixedTolerances, Fin.append_left]

/-- **Tolerance-Attachment Invariance of `paramsOn`:** composing an observable map with a fixed
tolerance/error-bar assignment (either augmenting the observable vector with fixed `σ_th` values
or whitening by `M.withTheoryError`) leaves `paramsOn` strictly invariant and never reduces it. -/
theorem numerical_cert_preserves_paramsOn {α : Type*} {n k : ℕ}
    (f : α → Obs n) (D : Set α) (tol : Fin k → ℝ)
    (M : Measurement n) (sigmaTh : Fin n → ℝ) (hth : ∀ i, 0 ≤ sigmaTh i) :
    paramsOn (attachFixedTolerances tol ∘ f) D = paramsOn f D ∧
      paramsOn (whiten (M.withTheoryError sigmaTh hth) ∘ f) D = paramsOn f D := by
  constructor
  · unfold paramsOn
    rw [Set.image_comp]
    exact paramDim_image_eq_of_inverse (f '' D) (attachFixedTolerances_differentiable tol)
      (testedProj_differentiable n k) (fun y _ => testedProj_attachFixedTolerances tol y)
  · exact paramsOn_whiten_eq (M.withTheoryError sigmaTh hth) f D

/-! ## 2. Peskin–Takeuchi 1-Loop `(S, T)` Formulas and Oblique `ΔM_W` Linear Response -/

/-- PDG 2024 electroweak baseline constants: `α(M_Z)⁻¹`, `α(0)⁻¹`, `v`, `sin²θ_W`, `M_W`. -/
def alphaMZInvPDG : ℚ := 12793 / 100
def alpha0InvPDG : ℚ := 137036 / 1000
def ewVevGeV : ℚ := 24622 / 100
def sin2ThetaWPDG : ℚ := 23129 / 100000
def mwGeVPDG : ℚ := 803692 / 10000

/-- 1-loop Peskin–Takeuchi `ΔS` for a degenerate chiral doublet (`N_c / (6 π)`) and 4th generation (`2 / (3 π)`). -/
noncomputable def deltaS_chiralDoublet (N_c : ℝ) : ℝ := N_c / (6 * Real.pi)
noncomputable def deltaS_4gen : ℝ := deltaS_chiralDoublet 3 + deltaS_chiralDoublet 1
/-- Heavy-quark gluon-fusion Higgs coupling modifier `κ_g = 3` and rate ratio `κ_g² = 9`. -/
def kappaG_4gen : ℚ := 3
def sigmaGGH_ratio_4gen : ℚ := kappaG_4gen ^ 2

/-- **Chiral 4th-Generation Exclusion Theorem:** `ΔS_4gen = 2 / (3 π) ∈ (1/5, 0.22)` (from
`3.14 < π < 3.15`), and heavy-quark gluon fusion gives `κ_g = 3`, `σ(gg → H) = 9 σ_SM`, yielding
`χ² > 150` against ATLAS Run-2 `κ_g = 1.015 (+0.050, -0.048)` (HEPData 130266 Aux. Fig. 19;
conservative envelope `σ_exp = 0.050`) with `σ_th = 0.15`. -/
theorem chiral4gen_oblique_and_higgs_excluded :
    deltaS_4gen = 2 / (3 * Real.pi) ∧
      (1 / 5 : ℝ) < deltaS_4gen ∧ deltaS_4gen < 22 / 100 ∧
      kappaG_4gen = 3 ∧ sigmaGGH_ratio_4gen = 9 ∧
      (150 : ℝ) < ((kappaG_4gen : ℝ) - 1015 / 1000) ^ 2 / ((50 / 1000 : ℝ) ^ 2 + (15 / 100 : ℝ) ^ 2) := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have heq : deltaS_4gen = 2 / (3 * Real.pi) := by
    unfold deltaS_4gen deltaS_chiralDoublet; field_simp [hpi_pos.ne']; ring
  refine ⟨heq, ?_, ?_, rfl, by norm_num [sigmaGGH_ratio_4gen, kappaG_4gen], by norm_num [kappaG_4gen]⟩
  · rw [heq, lt_div_iff₀ (by positivity)]; linarith
  · rw [heq, div_lt_iff₀ (by positivity)]; linarith

/-- Tree-level / leading oblique `ΔT` and `Δρ` for `Y = 1` complex triplet (`-(2/α)(v_T²/v²)`)
and real `Y = 0` scalar triplet (`+(4/α)(v_ξ²/v²)`). -/
noncomputable def deltaT_complexTriplet (alphaInv v v_T : ℝ) : ℝ := -(2 * alphaInv) * (v_T ^ 2 / v ^ 2)
noncomputable def deltaRho_complexTriplet (v v_T : ℝ) : ℝ := -2 * (v_T ^ 2 / v ^ 2)
noncomputable def deltaT_realTriplet (alphaInv v v_xi : ℝ) : ℝ := (4 * alphaInv) * (v_xi ^ 2 / v ^ 2)

/-- **Scalar-Triplet `ΔT` Bounds and Sign Contrast:**
1. For `Y = 1` complex triplet with `|v_T| ≥ 4 GeV`: `|ΔT| > 1/15` and `χ² > 19` (`> 4σ`) against
   PDG 2024 `ρ_0 - 1 = +0.00031 ± 0.00019`.
2. For `|v_T| ≥ 8 GeV`: `|ΔT| > 1/4 = particlePrecision2025.obliqueTMax`.
3. For `|v_T| ≥ 11 GeV`: `|ΔT| > 1/2`.
4. Real `Y = 0` triplet has the exact opposite sign and twice the magnitude (`ΔT_real = -2 ΔT_complex`). -/
theorem scalarTriplet_deltaT_bounds :
    (∀ v_T : ℝ, 4 ≤ |v_T| →
      (1 / 15 : ℝ) < |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T| ∧
      (19 : ℝ) < (deltaRho_complexTriplet (ewVevGeV : ℝ) v_T - 31 / 100000) ^ 2 / (19 / 100000) ^ 2) ∧
    (∀ v_T : ℝ, 8 ≤ |v_T| →
      particlePrecision2025.obliqueTMax < |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T|) ∧
    (∀ v_T : ℝ, 11 ≤ |v_T| →
      (1 / 2 : ℝ) < |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T|) ∧
    (∀ alphaInv v v_t : ℝ, deltaT_realTriplet alphaInv v v_t = -2 * deltaT_complexTriplet alphaInv v v_t) ∧
    (∀ alphaInv v v_xi : ℝ, 0 < alphaInv → v ≠ 0 → v_xi ≠ 0 → 0 < deltaT_realTriplet alphaInv v v_xi) := by
  have habs_eq : ∀ v_T : ℝ,
      |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T| =
        (2 * (12793 / 100 : ℝ)) * (v_T ^ 2 / (24622 / 100 : ℝ) ^ 2) := fun v_T => by
    unfold deltaT_complexTriplet alphaMZInvPDG ewVevGeV; push_cast
    rw [show -(2 * (12793 / 100 : ℝ)) * (v_T ^ 2 / (24622 / 100 : ℝ) ^ 2) =
      -((2 * (12793 / 100 : ℝ)) * (v_T ^ 2 / (24622 / 100 : ℝ) ^ 2)) by ring, abs_neg]
    exact abs_of_nonneg (by positivity)
  have hsq_of_abs : ∀ {c v_T : ℝ}, 0 ≤ c → c ≤ |v_T| → c ^ 2 ≤ v_T ^ 2 := fun {c v_T} hc h => by
    rw [← sq_abs v_T]; nlinarith [abs_nonneg v_T]
  refine ⟨fun v_T hv => ?_, fun v_T hv => ?_, fun v_T hv => ?_,
    fun alphaInv v v_t => by unfold deltaT_realTriplet deltaT_complexTriplet; ring,
    fun alphaInv v v_xi ha hv hxi => by
      unfold deltaT_realTriplet
      exact mul_pos (by linarith) (div_pos (sq_pos_of_ne_zero hxi) (sq_pos_of_ne_zero hv))⟩
  · have h16 : (16 : ℝ) ≤ v_T ^ 2 := by have := hsq_of_abs (by norm_num) hv; linarith
    have hdiv : (16 : ℝ) / (24622 / 100 : ℝ) ^ 2 ≤ v_T ^ 2 / (24622 / 100 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h16 (by positivity)
    constructor
    · rw [habs_eq]; norm_num at hdiv ⊢; linarith
    · unfold deltaRho_complexTriplet ewVevGeV; push_cast
      have hrho : -2 * (v_T ^ 2 / (24622 / 100 : ℝ) ^ 2) ≤ -2 * (16 / (24622 / 100 : ℝ) ^ 2) := by linarith
      rw [lt_div_iff₀ (by norm_num)]; norm_num at hrho ⊢; nlinarith
  · have h64 : (64 : ℝ) ≤ v_T ^ 2 := by have := hsq_of_abs (by norm_num) hv; linarith
    have hdiv : (64 : ℝ) / (24622 / 100 : ℝ) ^ 2 ≤ v_T ^ 2 / (24622 / 100 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h64 (by positivity)
    rw [habs_eq]; unfold particlePrecision2025; norm_num at hdiv ⊢; linarith
  · have h121 : (121 : ℝ) ≤ v_T ^ 2 := by have := hsq_of_abs (by norm_num) hv; linarith
    have hdiv : (121 : ℝ) / (24622 / 100 : ℝ) ^ 2 ≤ v_T ^ 2 / (24622 / 100 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h121 (by positivity)
    rw [habs_eq]; norm_num at hdiv ⊢; linarith

/-- Leading 1-loop heavy fermion doublet custodial-splitting shift `(N_c / (12 π s_W² M_W²)) (Δm)²`. -/
noncomputable def deltaT_VL (N_c s2W mW dm : ℝ) : ℝ :=
  (N_c / (12 * Real.pi * s2W * mW ^ 2)) * dm ^ 2

/-- **Vector-Like Doublet Decoupling & Positivity:** `ΔT_VL = 0` at `Δm = 0`, `ΔT_VL → 0`
continuously as `Δm → 0`, `ΔT_VL > 0` for `Δm ≠ 0`, and at `N_c = 3, Δm = 50 GeV`,
`ΔT_VL ∈ (0.13, 0.14)`. -/
theorem deltaT_VL_decoupling_and_positivity :
    (∀ N_c s2W mW : ℝ, deltaT_VL N_c s2W mW 0 = 0) ∧
    (∀ N_c s2W mW : ℝ, Tendsto (fun dm => deltaT_VL N_c s2W mW dm) (𝓝 0) (𝓝 0)) ∧
    (∀ N_c s2W mW dm : ℝ, 0 < N_c → 0 < s2W → mW ≠ 0 → dm ≠ 0 → 0 < deltaT_VL N_c s2W mW dm) ∧
    ((13 / 100 : ℝ) < deltaT_VL 3 (sin2ThetaWPDG : ℝ) (mwGeVPDG : ℝ) 50 ∧
      deltaT_VL 3 (sin2ThetaWPDG : ℝ) (mwGeVPDG : ℝ) 50 < 14 / 100) := by
  refine ⟨fun _ _ _ => by simp [deltaT_VL], fun N_c s2W mW => ?_,
    fun N_c s2W mW dm hNc hs hm hdm => ?_, ?_⟩
  · have hcont : Continuous (fun dm : ℝ => deltaT_VL N_c s2W mW dm) :=
      continuous_const.mul (continuous_pow 2)
    simpa [deltaT_VL] using hcont.tendsto 0
  · unfold deltaT_VL
    have hden : 0 < 12 * Real.pi * s2W * mW ^ 2 := by
      have := Real.pi_pos; have := sq_pos_of_ne_zero hm; positivity
    exact mul_pos (div_pos hNc hden) (sq_pos_of_ne_zero hdm)
  · have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    unfold deltaT_VL sin2ThetaWPDG mwGeVPDG; push_cast
    have hden_pos : (0 : ℝ) < 12 * Real.pi * (23129 / 100000) * (803692 / 10000) ^ 2 := by
      have := Real.pi_pos; positivity
    rw [show (3 : ℝ) / (12 * Real.pi * (23129 / 100000) * (803692 / 10000) ^ 2) * 50 ^ 2 =
      7500 / (12 * Real.pi * (23129 / 100000) * (803692 / 10000) ^ 2) by ring]
    constructor
    · rw [lt_div_iff₀ hden_pos]; nlinarith
    · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Peskin–Takeuchi / Maksymyk–Burgess–London linearized oblique `ΔM_W(ΔS, ΔT, ΔU)` in GeV. -/
def obliqueDeltaMWGeV (dS dT dU : ℚ) : ℚ :=
  (-288 / 1000) * dS + (418 / 1000) * dT + (337 / 1000) * dU

/-- Pre-registered rational theory tolerance `±0.015 GeV` on the linearized oblique `ΔM_W` formula. -/
def obliqueDeltaMWTolGeV : ℚ := 15 / 1000

theorem obliqueDeltaMW_benchmarks :
    obliqueDeltaMWGeV 0 0 0 = 0 ∧
      0 ≤ obliqueDeltaMWTolGeV ∧
      obliqueDeltaMWGeV (2122 / 10000) 0 0 = -611136 / 10 ^ 7 ∧
      (75 / 1000 : ℚ) < obliqueDeltaMWGeV 0 (187 / 1000) 0 ∧
      obliqueDeltaMWGeV 0 (187 / 1000) 0 < 80 / 1000 := by
  unfold obliqueDeltaMWGeV obliqueDeltaMWTolGeV; norm_num

/-! ## 3. Higgs Coupling Modifiers: Real Singlet Portal and 2HDM Alignment -/

/-- Real singlet portal Higgs coupling modifiers `(κ_W, κ_Z, κ_f) = (cos α, cos α, cos α)`. -/
noncomputable def singletPortalKappaMap (x : Fin 1 → ℝ) : Obs (3 + 0) :=
  ![Real.cos (x 0), Real.cos (x 0), Real.cos (x 0)]

/-- Physical mixing-angle domain `α ∈ (0, π/2)` where `cos α ∈ (0, 1)`. -/
def singletPortalDomain : Set (Fin 1 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < Real.pi / 2}

/-- **Real Singlet Portal Sum Rule and Output-Side Predictivity (`paramsOn = 1`, `2` Tested
Predictions, `volume = 0`):** universal suppression `κ_W = κ_Z = κ_f = cos α` obeys
`κ_V² + sin²α = 1` and sweeps a 1D Lebesgue-null curve inside `Obs 3`. -/
theorem singletPortal_sum_rule_and_paramsOn :
    (∀ α : ℝ, Real.cos α ^ 2 + Real.sin α ^ 2 = 1) ∧
    (∀ x : Fin 1 → ℝ, singletPortalKappaMap x 0 = singletPortalKappaMap x 1 ∧
      singletPortalKappaMap x 1 = singletPortalKappaMap x 2) ∧
    paramsOn singletPortalKappaMap singletPortalDomain = 1 ∧
    predictionsOn singletPortalKappaMap singletPortalDomain = 2 ∧
    testedPredictionsOn 3 0 singletPortalKappaMap singletPortalDomain = 2 ∧
    volume (singletPortalKappaMap '' singletPortalDomain) = 0 := by
  have hdiff : Differentiable ℝ singletPortalKappaMap := by
    rw [differentiable_pi]; intro i
    fin_cases i <;> exact Real.differentiable_cos.comp (differentiable_apply 0)
  have hup : paramsOn singletPortalKappaMap singletPortalDomain ≤ 1 :=
    paramsOn_le_of_factorOn singletPortalKappaMap hdiff.differentiableOn id (mapsTo_univ _ _)
  let π : Obs 3 → Obs 1 := fun y _ => y 0
  have hπdiff : Differentiable ℝ π := by
    rw [differentiable_pi]; intro _; exact differentiable_apply 0
  let U : Set (Obs 1) := {z | 0 < z 0 ∧ z 0 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)
  have hsub : U ⊆ π '' (singletPortalKappaMap '' singletPortalDomain) := fun z ⟨hz0, hz1⟩ => by
    refine ⟨singletPortalKappaMap ![Real.arccos (z 0)],
      ⟨![Real.arccos (z 0)], ?_, rfl⟩, ?_⟩
    · refine ⟨Real.arccos_pos.mpr hz1, Real.arccos_lt_pi_div_two.mpr hz0⟩
    · funext i; fin_cases i
      change Real.cos (Real.arccos (z 0)) = z 0
      exact Real.cos_arccos (by linarith) hz1.le
  have hmem : π '' (singletPortalKappaMap '' singletPortalDomain) ∈ 𝓝 (fun _ : Fin 1 => (1 / 2 : ℝ)) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) hsub
  have hlow : 1 ≤ paramsOn singletPortalKappaMap singletPortalDomain :=
    calc 1 = paramDim (π '' (singletPortalKappaMap '' singletPortalDomain)) :=
          (paramDim_eq_of_mem_nhds hmem).symm
      _ ≤ paramsOn singletPortalKappaMap singletPortalDomain := paramDim_image_le _ hπdiff
  have hPar : paramsOn singletPortalKappaMap singletPortalDomain = 1 := by omega
  have hTP : testedParamsOn 3 0 singletPortalKappaMap singletPortalDomain = 1 := by
    have hproj : testedProj 3 0 = id := by funext y i; rfl
    simpa [testedParamsOn, hproj] using hPar
  refine ⟨fun α => Real.cos_sq_add_sin_sq α, fun _ => ⟨rfl, rfl⟩, hPar,
    by unfold predictionsOn; omega, (futurePredictionsOn_eq_of_exact hPar hTP).1,
    volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn singletPortalKappaMap singletPortalDomain < 3 by omega))⟩

/-- Type-I / Type-II 2HDM gauge-boson coupling modifiers `κ_W = κ_Z = sin(β - α)`. -/
noncomputable def thdmKappaW (beta alpha : ℝ) : ℝ := Real.sin (beta - alpha)
noncomputable def thdmKappaZ (beta alpha : ℝ) : ℝ := Real.sin (beta - alpha)
/-- Type-I universal fermion (and Type-II up-type) coupling modifier `κ_u = cos α / sin β`. -/
noncomputable def thdmTypeIKappaF (beta alpha : ℝ) : ℝ := Real.cos alpha / Real.sin beta
/-- Type-II down-type coupling modifier `κ_d = -sin α / cos β`. -/
noncomputable def thdmTypeIIKappaD (beta alpha : ℝ) : ℝ := -Real.sin alpha / Real.cos beta

/-- **2HDM Custodial Equality & Alignment Limit:** `κ_W = κ_Z` identically, `κ_V² + cos²(β - α) = 1`,
`κ_V → 1` as `β - α → π/2`, and all Type-I/Type-II couplings equal `1` at exact alignment `α = β - π/2`. -/
theorem thdm_custodial_and_alignment :
    (∀ beta alpha : ℝ, thdmKappaW beta alpha = thdmKappaZ beta alpha ∧
      thdmKappaW beta alpha ^ 2 + Real.cos (beta - alpha) ^ 2 = 1) ∧
    Tendsto (fun δ : ℝ => Real.sin (Real.pi / 2 - δ)) (𝓝 0) (𝓝 1) ∧
    (∀ beta : ℝ, Real.sin beta ≠ 0 → Real.cos beta ≠ 0 →
      thdmKappaW beta (beta - Real.pi / 2) = 1 ∧
      thdmTypeIKappaF beta (beta - Real.pi / 2) = 1 ∧
      thdmTypeIIKappaD beta (beta - Real.pi / 2) = 1) := by
  refine ⟨fun beta alpha => ⟨rfl, Real.sin_sq_add_cos_sq (beta - alpha)⟩, ?_, fun beta hs hc => ?_⟩
  · have hcont : Continuous (fun δ : ℝ => Real.sin (Real.pi / 2 - δ)) :=
      Real.continuous_sin.comp (continuous_const.sub continuous_id)
    simpa [Real.sin_pi_div_two] using hcont.tendsto 0
  · refine ⟨?_, ?_, ?_⟩
    · unfold thdmKappaW; rw [show beta - (beta - Real.pi / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · unfold thdmTypeIKappaF; rw [Real.cos_sub_pi_div_two, div_self hs]
    · unfold thdmTypeIIKappaD; rw [Real.sin_sub_pi_div_two, neg_neg, div_self hc]

/-! ## 4. Dimension-6 Proton Decay (`p → e⁺ π⁰`) and 1-Loop Flavor Dipoles -/

/-- PDG 2024 proton mass `m_p = 0.938272 GeV`. -/
def protonMassGeV : ℚ := 938272 / 1000000

/-- Hadronic + RG prefactor `C_had = 8.34 × 10⁻³² GeV·yr` for dimension-6 `p → e⁺ π⁰` decay
from Aoki et al. (2017, *Phys. Rev. D* **96**, 014506) / Yoo et al. (2022) lattice QCD
`|⟨π⁰|(ud)_R u_L|p⟩| = 0.131 GeV²`, `A_R = 2.5`, and `ℏ/yr = 2.08575 × 10⁻³² GeV·yr`. -/
def protonCHadYr : ℚ := 834 / (10 ^ 34 : ℚ)

/-- Dimension-6 proton partial lifetime `τ(p → e⁺ π⁰) = (M_X⁴ / (α_GUT² m_p⁵)) · C_had` in years. -/
noncomputable def protonLifetimeYr (M_X alphaGUT : ℝ) : ℝ :=
  (M_X ^ 4 / (alphaGUT ^ 2 * (protonMassGeV : ℝ) ^ 5)) * (protonCHadYr : ℝ)

/-- **Dimension-6 Proton Decay Scaling & Super-K Exclusion:** exact `M_X⁴` and `α_GUT⁻²` scaling;
at `α_GUT = 1/40`, every `0 ≤ M_X ≤ 2 × 10¹⁵ GeV` is ruled out against `superKProtonLimit`
(`2.4 × 10³⁴ yr`) even with a `+100%` hadronic-uncertainty factor of `2`, while `M_X = 5 × 10¹⁵ GeV`
passes Super-K. -/
theorem protonDecay_scaling_and_superK_bound :
    (∀ k M_X alphaGUT : ℝ, protonLifetimeYr (k * M_X) alphaGUT = k ^ 4 * protonLifetimeYr M_X alphaGUT) ∧
    (∀ k M_X alphaGUT : ℝ, k ≠ 0 → protonLifetimeYr M_X (k * alphaGUT) = protonLifetimeYr M_X alphaGUT / k ^ 2) ∧
    (∀ M_X : ℝ, 0 ≤ M_X → M_X ≤ 2 * 10 ^ 15 →
      2 * protonLifetimeYr M_X (1 / 40) < (superKProtonLimit.bound : ℝ) ∧
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr M_X (1 / 40))) ∧
    superKProtonLimit.satisfiedBy (protonLifetimeYr (5 * 10 ^ 15) (1 / 40)) := by
  refine ⟨fun k M_X a => by unfold protonLifetimeYr; rw [mul_pow]; ring,
    fun k M_X a hk => by unfold protonLifetimeYr; rw [mul_pow]; field_simp [pow_ne_zero 2 hk],
    fun M_X h0 hle => ?_, ?_⟩
  · have hpow : M_X ^ 4 ≤ (2 * 10 ^ 15 : ℝ) ^ 4 := pow_le_pow_left₀ h0 hle 4
    have hcoeff : (0 : ℝ) < (protonCHadYr : ℝ) / ((1 / 40 : ℝ) ^ 2 * (protonMassGeV : ℝ) ^ 5) := by
      unfold protonCHadYr protonMassGeV; positivity
    have htau_le : protonLifetimeYr M_X (1 / 40) ≤ protonLifetimeYr (2 * 10 ^ 15) (1 / 40) := by
      unfold protonLifetimeYr
      have h1 : M_X ^ 4 / ((1 / 40 : ℝ) ^ 2 * (protonMassGeV : ℝ) ^ 5) * (protonCHadYr : ℝ) =
          M_X ^ 4 * ((protonCHadYr : ℝ) / ((1 / 40 : ℝ) ^ 2 * (protonMassGeV : ℝ) ^ 5)) := by ring
      have h2 : (2 * 10 ^ 15 : ℝ) ^ 4 / ((1 / 40 : ℝ) ^ 2 * (protonMassGeV : ℝ) ^ 5) * (protonCHadYr : ℝ) =
          (2 * 10 ^ 15 : ℝ) ^ 4 * ((protonCHadYr : ℝ) / ((1 / 40 : ℝ) ^ 2 * (protonMassGeV : ℝ) ^ 5)) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_right hpow hcoeff.le
    have htau_nonneg : 0 ≤ protonLifetimeYr M_X (1 / 40) := by
      unfold protonLifetimeYr protonCHadYr protonMassGeV; positivity
    have hnum : 2 * protonLifetimeYr (2 * 10 ^ 15) (1 / 40) < (superKProtonLimit.bound : ℝ) := by
      unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
    refine ⟨by linarith, ?_⟩
    simp only [OneSidedLimit.satisfiedBy, superKProtonLimit]
    have hnum' : 2 * protonLifetimeYr (2 * 10 ^ 15) (1 / 40) < ((24 * (10 ^ 33 : ℚ) : ℚ) : ℝ) := hnum
    linarith
  · simp only [OneSidedLimit.satisfiedBy, superKProtonLimit]
    unfold protonLifetimeYr protonCHadYr protonMassGeV; norm_num

/-- MEG II + MEG combined 90% CL upper limit `BR(μ → eγ) ≤ 3.1 × 10⁻¹³` (`arXiv:2310.12614`). -/
def meg2MuToEGammaLimit : OneSidedLimit where
  label := "MEG II BR(mu -> e gamma)"
  tag := .custom "BR(mu->egamma)"
  dir := .upper
  bound := 31 / (10 ^ 14 : ℚ)
  confidenceLevel := "90% CL"
  provenance := .rawDirect "MEG II arXiv:2310.12614"

/-- 1-loop dipole `BR(μ → eγ) = (3 α_0 / (8 π)) (v / Λ)⁴ δ₁₂²` for unit dipole coupling. -/
noncomputable def brMuToEGamma (Λ δ12 : ℝ) : ℝ :=
  (3 / (8 * Real.pi * (alpha0InvPDG : ℝ))) * ((ewVevGeV : ℝ) / Λ) ^ 4 * δ12 ^ 2

/-- **1-Loop `μ → eγ` Dipole Scaling & MEG II Exclusion:** exact `Λ⁻⁴ δ₁₂²` scaling; rules out
`Λ = 1 TeV` for `|δ₁₂| ≥ 10⁻³` and `0 < Λ ≤ 50 TeV` for `|δ₁₂| = 1`, while `Λ = 100 TeV` passes. -/
theorem muToEGamma_scaling_and_meg2_bounds :
    (∀ k Λ δ12 : ℝ, k ≠ 0 → brMuToEGamma (k * Λ) δ12 = brMuToEGamma Λ δ12 / k ^ 4) ∧
    (∀ c Λ δ12 : ℝ, brMuToEGamma Λ (c * δ12) = c ^ 2 * brMuToEGamma Λ δ12) ∧
    (∀ δ12 : ℝ, (1 / 1000 : ℝ) ≤ |δ12| → ¬ meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma 1000 δ12)) ∧
    (∀ Λ : ℝ, 0 < Λ → Λ ≤ 50000 → ¬ meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma Λ 1)) ∧
    meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma 100000 1) := by
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hden_pos : (0 : ℝ) < 8 * Real.pi * (alpha0InvPDG : ℝ) := by
    have := Real.pi_pos; unfold alpha0InvPDG; positivity
  refine ⟨fun k Λ δ hk => by unfold brMuToEGamma; rw [div_mul_eq_div_div, div_pow]; field_simp [pow_ne_zero 4 hk],
    fun c Λ δ => by unfold brMuToEGamma; rw [mul_pow]; ring, fun δ hδ => ?_, fun Λ hΛ0 hΛ => ?_, ?_⟩
  · simp only [OneSidedLimit.satisfiedBy, meg2MuToEGammaLimit, not_le]
    have hsq : (1 / 1000 : ℝ) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs δ]; nlinarith [abs_nonneg δ]
    have hbase : (31 / (10 ^ 14 : ℝ)) < brMuToEGamma 1000 (1 / 1000) := by
      unfold brMuToEGamma alpha0InvPDG ewVevGeV; push_cast
      rw [show (3 : ℝ) / (8 * Real.pi * (137036 / 1000)) * ((24622 / 100) / 1000) ^ 4 * (1 / 1000) ^ 2 =
        (3 * ((24622 / 100 : ℝ) / 1000) ^ 4 * (1 / 1000) ^ 2) / (8 * Real.pi * (137036 / 1000)) by ring]
      rw [lt_div_iff₀ (by have := Real.pi_pos; positivity)]; nlinarith
    have hmono : brMuToEGamma 1000 (1 / 1000) ≤ brMuToEGamma 1000 δ := by
      unfold brMuToEGamma
      exact mul_le_mul_of_nonneg_left hsq (by unfold alpha0InvPDG ewVevGeV; have := Real.pi_pos; positivity)
    push_cast; linarith
  · simp only [OneSidedLimit.satisfiedBy, meg2MuToEGammaLimit, not_le]
    have hinv : (ewVevGeV : ℝ) / 50000 ≤ (ewVevGeV : ℝ) / Λ :=
      div_le_div_of_nonneg_left (by unfold ewVevGeV; norm_num) hΛ0 hΛ
    have hpow : ((ewVevGeV : ℝ) / 50000) ^ 4 ≤ ((ewVevGeV : ℝ) / Λ) ^ 4 :=
      pow_le_pow_left₀ (by unfold ewVevGeV; positivity) hinv 4
    have hmono : brMuToEGamma 50000 1 ≤ brMuToEGamma Λ 1 := by
      unfold brMuToEGamma; simp only [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left hpow (div_nonneg (by norm_num) hden_pos.le)
    have hbase : (31 / (10 ^ 14 : ℝ)) < brMuToEGamma 50000 1 := by
      unfold brMuToEGamma alpha0InvPDG ewVevGeV; push_cast
      rw [show (3 : ℝ) / (8 * Real.pi * (137036 / 1000)) * ((24622 / 100) / 50000) ^ 4 * 1 ^ 2 =
        (3 * ((24622 / 100 : ℝ) / 50000) ^ 4) / (8 * Real.pi * (137036 / 1000)) by ring]
      rw [lt_div_iff₀ (by have := Real.pi_pos; positivity)]; nlinarith
    push_cast; linarith
  · simp only [OneSidedLimit.satisfiedBy, meg2MuToEGammaLimit]
    unfold brMuToEGamma alpha0InvPDG ewVevGeV; push_cast
    rw [show (3 : ℝ) / (8 * Real.pi * (137036 / 1000)) * ((24622 / 100) / 100000) ^ 4 * 1 ^ 2 =
      (3 * ((24622 / 100 : ℝ) / 100000) ^ 4) / (8 * Real.pi * (137036 / 1000)) by ring]
    rw [div_le_iff₀ (by have := Real.pi_pos; positivity)]; nlinarith

/-- HFLAV 2024 `BR(B → X_s γ) = (3.49 ± 0.19) × 10⁻⁴` and Misiak et al. NNLO SM `(3.40 ± 0.17) × 10⁻⁴`. -/
def hflavBToXsGammaMean : ℚ := 349 / 10 ^ 6
def hflavBToXsGammaSigma : ℚ := 19 / 10 ^ 6
def smNNLOBToXsGammaMean : ℚ := 340 / 10 ^ 6
def smNNLOBToXsGammaSigmaTh : ℚ := 17 / 10 ^ 6

/-- 1-loop NP dipole shift `BR(B → X_s γ) = BR_SM (1 - 1.225 (v / Λ)² δ_bs)²`. -/
noncomputable def brBToXsGamma (Λ δbs : ℝ) : ℝ :=
  (smNNLOBToXsGammaMean : ℝ) * (1 - (1225 / 1000) * ((ewVevGeV : ℝ) / Λ) ^ 2 * δbs) ^ 2

/-- **HFLAV `b → sγ` Dipole Bounds:** NNLO SM (`δ_bs = 0`) passes HFLAV with `χ² < 0.2`,
`Λ = 500 GeV, δ_bs = 1` is ruled out (`χ² > 40 > 9`), and `Λ = 2 TeV, δ_bs = 1` passes (`χ² < 1`). -/
theorem bToXsGamma_hflav_bounds :
    let varTot : ℝ := (hflavBToXsGammaSigma : ℝ) ^ 2 + (smNNLOBToXsGammaSigmaTh : ℝ) ^ 2
    (brBToXsGamma 1000 0 - (hflavBToXsGammaMean : ℝ)) ^ 2 / varTot < 1 / 5 ∧
      (40 : ℝ) < (brBToXsGamma 500 1 - (hflavBToXsGammaMean : ℝ)) ^ 2 / varTot ∧
      (brBToXsGamma 2000 1 - (hflavBToXsGammaMean : ℝ)) ^ 2 / varTot < 1 := by
  dsimp only
  unfold brBToXsGamma hflavBToXsGammaMean hflavBToXsGammaSigma smNNLOBToXsGammaMean
    smNNLOBToXsGammaSigmaTh ewVevGeV
  norm_num

/-! ## 5. Provenance-Tagged Benchmark Certificates and Master Theorem -/

/-- Provenance-tagged numerical certificate for a degenerate chiral 4th generation. -/
def chiral4GenCert : NumericalModelCert where
  modelName := "Chiral4Gen_Degenerate"
  freeDials := 0
  observables :=
    [⟨"Delta S (1-loop degenerate 4th gen)", .custom "oblique_S",
      .numericalComputed "Peskin-Takeuchi 1-loop 2/(3*pi)" "2-loop / non-degenerate splitting tolerance",
      2122 / 10000, 10 / 1000⟩,
     ⟨"kappa_g (heavy-quark gg -> H)", .custom "higgs_kappa_g",
      .numericalComputed "Heavy-quark 1-loop triangle kappa_g = 3" "Finite-mass & NLO QCD tolerance",
      3, 15 / 100⟩,
     ⟨"Delta M_W (oblique linear response)", .mwGeV,
      .numericalComputed "Maksymyk-Burgess-London linear (-0.288 dS + 0.418 dT + 0.337 dU)" "Higher-order EW linearization +/-15 MeV",
      -611136 / 10 ^ 7, obliqueDeltaMWTolGeV⟩]

/-- Provenance-tagged tree-level certificate for the 1-parameter real singlet portal `(κ_W, κ_Z, κ_f)`. -/
def singletPortalCert : NumericalModelCert where
  modelName := "RealSingletPortal_Kappa"
  freeDials := 1
  observables :=
    [⟨"kappa_W", .custom "higgs_kappa_W", .provedTreeLevel, 1, 0⟩,
     ⟨"kappa_Z", .custom "higgs_kappa_Z", .provedTreeLevel, 1, 0⟩,
     ⟨"kappa_f", .custom "higgs_kappa_f", .provedTreeLevel, 1, 0⟩]

/-- Provenance-tagged numerical certificate for dimension-6 `SU(5)` proton decay at `M_X = 2 × 10¹⁵ GeV`. -/
def su5Dim6ProtonCert : NumericalModelCert where
  modelName := "SU5_Dim6_MX2e15_aGUT1over40"
  freeDials := 0
  observables :=
    [⟨"tau(p -> e+ pi0) [yr]", .protonLifetimeYr,
      .numericalComputed "Dim-6 X/Y exchange with Aoki 2017 / Yoo 2022 lattice W_0" "Lattice QCD + RG factor-of-2 hadronic tolerance",
      293 * (10 ^ 31 : ℚ), 293 * (10 ^ 31 : ℚ)⟩]

/-- Provenance-tagged numerical certificate for 1-loop flavor dipoles (`μ → eγ`, `B → X_s γ`). -/
def flavorDipoleCert : NumericalModelCert where
  modelName := "FlavorDipoles_MEG2_HFLAV"
  freeDials := 0
  observables :=
    [⟨"BR(mu -> e gamma) at 1 TeV, d12 = 1e-3", .custom "BR(mu->egamma)",
      .numericalComputed "1-loop dipole (3 alpha_0 / (8 pi)) (v/Lambda)^4 d12^2" "2-loop QED/EW matching tolerance",
      32 / (10 ^ 13 : ℚ), 5 / (10 ^ 13 : ℚ)⟩,
     ⟨"BR(B -> X_s gamma) NNLO SM", .custom "BR(B->XsGamma)",
      .numericalComputed "Misiak et al. (2015, 2020) NNLO QCD SM" "Misiak et al. non-perturbative & scale tolerance +/-0.17e-4",
      smNNLOBToXsGammaMean, smNNLOBToXsGammaSigmaTh⟩]

/-- Complete benchmark catalog cross-checked against `scripts/compute_numerical_layer.py`. -/
def numericalBenchmarkCatalog : List NumericalModelCert :=
  [chiral4GenCert, singletPortalCert, su5Dim6ProtonCert, flavorDipoleCert]

/-- **Master Numerical-Layer Precision Certificate Theorem:** bundles catalog provenance validity,
Peskin–Takeuchi 1-loop `(S, T)` bounds (4th gen excluded, `Y = 1` triplet VEV bounds, real triplet
opposite sign, vector-like doublet decoupling), oblique `ΔM_W` response, real singlet portal
`paramsOn = 1` (`2` tested predictions), 2HDM alignment, dimension-6 proton-decay `M_X` lower
bound, 1-loop flavor dipole bounds, and exact invariance of `paramsOn` under tolerance attachment. -/
theorem numerical_layer_certificates_master :
    (numericalBenchmarkCatalog.all (·.allValid) = true ∧
      chiral4GenCert.usesNumericalLayer = true ∧
      su5Dim6ProtonCert.usesNumericalLayer = true ∧
      flavorDipoleCert.usesNumericalLayer = true ∧
      singletPortalCert.freeDials = 1 ∧ singletPortalCert.claimedPredictions = 2) ∧
    ((1 / 5 : ℝ) < deltaS_4gen ∧ kappaG_4gen = 3 ∧ sigmaGGH_ratio_4gen = 9) ∧
    ((∀ v_T : ℝ, 4 ≤ |v_T| →
        (1 / 15 : ℝ) < |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T| ∧
        (19 : ℝ) < (deltaRho_complexTriplet (ewVevGeV : ℝ) v_T - 31 / 100000) ^ 2 / (19 / 100000) ^ 2) ∧
      (∀ v_T : ℝ, 11 ≤ |v_T| →
        (1 / 2 : ℝ) < |deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) v_T|) ∧
      (∀ N_c s2W mW : ℝ, Tendsto (fun dm => deltaT_VL N_c s2W mW dm) (𝓝 0) (𝓝 0))) ∧
    (paramsOn singletPortalKappaMap singletPortalDomain = 1 ∧
      testedPredictionsOn 3 0 singletPortalKappaMap singletPortalDomain = 2 ∧
      volume (singletPortalKappaMap '' singletPortalDomain) = 0) ∧
    (∀ M_X : ℝ, 0 ≤ M_X → M_X ≤ 2 * 10 ^ 15 →
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr M_X (1 / 40))) ∧
    ((∀ δ12 : ℝ, (1 / 1000 : ℝ) ≤ |δ12| → ¬ meg2MuToEGammaLimit.satisfiedBy (brMuToEGamma 1000 δ12)) ∧
      (brBToXsGamma 1000 0 - (hflavBToXsGammaMean : ℝ)) ^ 2 /
        ((hflavBToXsGammaSigma : ℝ) ^ 2 + (smNNLOBToXsGammaSigmaTh : ℝ) ^ 2) < 1 / 5) ∧
    (∀ (α : Type*) (n k : ℕ) (f : α → Obs n) (D : Set α) (tol : Fin k → ℝ)
        (M : Measurement n) (sigmaTh : Fin n → ℝ) (hth : ∀ i, 0 ≤ sigmaTh i),
      paramsOn (attachFixedTolerances tol ∘ f) D = paramsOn f D ∧
      paramsOn (whiten (M.withTheoryError sigmaTh hth) ∘ f) D = paramsOn f D) := by
  have h4 := chiral4gen_oblique_and_higgs_excluded
  have ht := scalarTriplet_deltaT_bounds
  have hvl := deltaT_VL_decoupling_and_positivity
  have hsp := singletPortal_sum_rule_and_paramsOn
  have hp := protonDecay_scaling_and_superK_bound
  have hm := muToEGamma_scaling_and_meg2_bounds
  have hb := bToXsGamma_hflav_bounds
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩,
    ⟨h4.2.1, h4.2.2.2.1, h4.2.2.2.2.1⟩,
    ⟨ht.1, ht.2.2.1, hvl.2.1⟩,
    ⟨hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩,
    fun M_X h0 hle => (hp.2.2.1 M_X h0 hle).2,
    ⟨hm.2.2.1, hb.1⟩,
    fun _ _ _ f D tol M sigmaTh hth => numerical_cert_preserves_paramsOn f D tol M sigmaTh hth⟩

end EverythingIsALie.Likelihood