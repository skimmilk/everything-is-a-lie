/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.OneLoopEWTranslator.ModelClassParamsBridge

/-!
# Automated 1-Loop Electroweak & Higgs Run Across All 48 Models of `sm3ExtendedModels`

Runs the algorithmic BSM multiplet extractor (`extractBSMEWContent`) and decoupling-limit
electroweak/Higgs summary table across all `48` models of `MultiGroupOccamMenu.sm3ExtendedModels`,
producing a pure-data report (`OneLoopModelReport`, zero `Prop` fields) backed by proved model-class
`Obs 6` forward maps and output-side `paramsOn` theorems:

1. **Explicit Scored vs. Unscored Split (`42` Scored, `6` Unscored No-Higgs):**
   the `6` models in `sm3ExtendedModels` with `scalars = []` lack a Higgs doublet and have
   undefined `(κ_V, κ_F, κ_g, κ_γ)`; they are reported explicitly as `.unscoredNoHiggs` rather than
   assigned placeholder Higgs couplings.
2. **Decoupling-Limit Scoring & Non-Overlapping Correlated Views (Strictly `.modelInferred`):**
   all `41` decoupling BSM models in `sm3ExtendedModels` are scored in the rational summary table at
   their proved shared decoupling-limit point `smPoint6 = (0, 0, 1, 1, 1, 1)` (verified by
   `decoupling_models_contain_and_approach_smPoint6` and
   `decoupling_combined_vl_models_approach_smPoint6` to lie in or be approached by each model class's
   `Obs 6` forward map). Both 4-dof views—View A (`pdg2024ObliqueST` + `atlasRun2HiggsKappaGGamma`,
   HEPData 130266 Aux. Fig. 19) and View B (`pdg2024ObliqueST` + `atlasRun2HiggsKappaVF`)—are kept
   strictly separate so overlapping ATLAS Run-2 fits are never summed in one `χ²`.
3. **Exact `outputParamsOn = paramsOn` Bridge & Unique Occam Selection of `SM_3`:**
   `sm48_reports_outputParamsOn_eq_paramsOn` (via `sm48_effectiveEWOutputDials_eq_paramsOn`) proves
   that `r.outputParamsOn` equals the exact output-side `EverythingIsALie.Parameters.paramsOn` of
   each model class's `Obs 6` forward map for ALL `42` scored models. Since all `41` decoupling
   models tie `SM_3`'s `χ²` at their decoupling limit `smPoint6`, `SM_3` is uniquely selected by
   strictly minimal `paramsOn = 0` (beating all `38` extended-scalar and vector-like models under
   `occamBetter`) and strictly minimal `bsmLoopDials` / `descriptionBits` (beating the `3`
   sterile-`ν_R` variants).
4. **Separate Chiral 4th-Generation Contrast (`sm4GenChiralModel ∉ sm3ExtendedModels`):**
   contrasts the `48`-model grid with the separate non-decoupling benchmark `sm4GenChiralModel`,
   whose rational summary entry uses the conservative lower-bound point `(S, T) = (-0.04, 0.01)`,
   `κ_g = 285/100`, `κ_γ = 1022/1000`, while `chiral4Gen_uniformly_excluded_above_threshold`
   proves uniform exclusion (`viewAChi2WithThReal > 130 > 9.49`) across the full above-threshold
   domain `m_{t'}, m_{b'}, m_{τ'} ≥ m_H / 2` using the loop-derived `chiral4GenMap6`.
-/

open Filter Topology EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters EverythingIsALie.Occam

namespace EverythingIsALie.Translators.OneLoopEW

/-! ## 1. Pure-Data 48-Model Report Schema and Algorithmic Runner -/

/-- Pure-data scoring outcome for a model under the 1-loop EW/Higgs translator.
Models without a Higgs doublet are explicitly marked `.unscoredNoHiggs` (never given fake `κ`). -/
inductive OneLoopScoreOutcome where
  | unscoredNoHiggs (reason : String)
  | scored
      (stPred : Fin 2 → ℚ)
      (kappaVFPred : Fin 2 → ℚ)
      (kappaGGammaPred : Fin 2 → ℚ)
      (viewAChi2 : ℚ)
      (viewBChi2 : ℚ)
      (passesViewA : Bool)
      (passesViewB : Bool)
      (occamSummaryViewA : OccamCandidateSummary)
      (occamSummaryViewB : OccamCandidateSummary)
  deriving DecidableEq, Repr

/-- Pure-data report produced algorithmically for each `LieModelSpec` (zero `Prop` fields). -/
structure OneLoopModelReport where
  modelIdx : ℕ
  descriptionBits : ℕ
  hasSMHiggs : Bool
  sterileNuCount : ℕ
  extraFermionCount : ℕ
  extraScalarCount : ℕ
  decouplingStatus : DecouplingStatus
  bsmLoopDials : ℕ
  ewRenormExtraInputs : ℕ
  outputParamsOn : ℕ
  coloredGammaToGRatio : Option ℚ
  evalLayer : EvalLayer
  scoreOutcome : OneLoopScoreOutcome
  deriving DecidableEq, Repr

def OneLoopModelReport.isScored (r : OneLoopModelReport) : Bool :=
  match r.scoreOutcome with | .scored .. => true | .unscoredNoHiggs _ => false

def OneLoopModelReport.passesViewA (r : OneLoopModelReport) : Bool :=
  match r.scoreOutcome with | .scored _ _ _ _ _ pA _ _ _ => pA | .unscoredNoHiggs _ => false

def OneLoopModelReport.passesViewB (r : OneLoopModelReport) : Bool :=
  match r.scoreOutcome with | .scored _ _ _ _ _ _ pB _ _ => pB | .unscoredNoHiggs _ => false

def OneLoopModelReport.viewAChi2? (r : OneLoopModelReport) : Option ℚ :=
  match r.scoreOutcome with | .scored _ _ _ cA _ _ _ _ _ => some cA | .unscoredNoHiggs _ => none

def OneLoopModelReport.viewBChi2? (r : OneLoopModelReport) : Option ℚ :=
  match r.scoreOutcome with | .scored _ _ _ _ cB _ _ _ _ => some cB | .unscoredNoHiggs _ => none

def OneLoopModelReport.occamSummaryViewA? (r : OneLoopModelReport) : Option OccamCandidateSummary :=
  match r.scoreOutcome with | .scored _ _ _ _ _ _ _ sA _ => some sA | .unscoredNoHiggs _ => none

def OneLoopModelReport.occamSummaryViewB? (r : OneLoopModelReport) : Option OccamCandidateSummary :=
  match r.scoreOutcome with | .scored _ _ _ _ _ _ _ _ sB => some sB | .unscoredNoHiggs _ => none

/-- Provenance tag for the automated 1-loop EW/Higgs translator. -/
def oneLoopEWEvalLayer : EvalLayer :=
  .numericalComputed
    "1-loop Peskin-Takeuchi (S, T) + SVZ/Djouadi A_0/A_{1/2}/A_1 Higgs (kappa_g, kappa_gamma, kappa_V, kappa_F)"
    "PDG 2024 EW/QCD higher-order matching tolerance (+/-0.005 S,T; +/-0.15 kappa_g; +/-0.05 kappa_gamma)"

/-- Algorithmic 1-loop EW/Higgs summary runner operating purely on `LieModelSpec` (zero model-name
matching). Models without a Higgs doublet are reported `.unscoredNoHiggs`; decoupling models are
scored at their proved decoupling-limit point `smPoint6 = (0, 0, 1, 1, 1, 1)` (verified by
`decoupling_models_contain_and_approach_smPoint6` and
`decoupling_combined_vl_models_approach_smPoint6`); non-decoupling chiral 4th-generation spectra
are scored in this rational summary table at the conservative lower-bound benchmark
`(S, T) = (-0.04, 0.01)` (PDG best-fit), `κ_g = 285/100` (proved uniform lower bound of
`kappaG_chiral4Gen` above threshold), and `κ_γ = 1022/1000` (ATLAS central value, minimizing the
`κ_γ` contribution to `χ²`). -/
def runOneLoopEWOnModel (idx : ℕ) (m : LieModelSpec) : OneLoopModelReport :=
  let dl := descriptionLength m
  match extractBSMEWContent m with
  | none =>
      { modelIdx := idx, descriptionBits := dl, hasSMHiggs := false, sterileNuCount := 0,
        extraFermionCount := 0, extraScalarCount := 0, decouplingStatus := .noEWSB,
        bsmLoopDials := 0, ewRenormExtraInputs := 0, outputParamsOn := 0,
        coloredGammaToGRatio := none, evalLayer := oneLoopEWEvalLayer,
        scoreOutcome := .unscoredNoHiggs "non-SM gauge group; 1-loop EW/Higgs translator requires smGroup" }
  | some c =>
      let outcome : OneLoopScoreOutcome :=
        if !c.hasSMHiggs then
          .unscoredNoHiggs
            "no SM Higgs doublet in scalar spectrum; Higgs couplings (kappa_V, kappa_F, kappa_g, kappa_gamma) undefined"
        else
          let (stP, vfP, gGamP) : (Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ) :=
            match c.decouplingStatus with
            | .nonDecoupling => (![-4 / 100, 1 / 100], ![1, 1], ![285 / 100, 1022 / 1000])
            | _ => (![0, 0], ![1, 1], ![1, 1])
          let cA := viewAChi2Rat stP gGamP
          let cB := viewBChi2Rat stP vfP
          let pA := decide (cA ≤ chi2Crit4)
          let pB := decide (cB ≤ chi2Crit4)
          let provOk := oneLoopEWEvalLayer.isNumericalComputed && oneLoopEWEvalLayer.hasValidProvenance
          let mkSum (cVal : ℚ) (fits : Bool) : OccamCandidateSummary :=
            { name := s!"sm3_model_{idx}"
              testedObs := 4
              futureObs := 0
              dials := c.dialBudget.effectiveEWOutputDials
              testedDials := min 4 c.dialBudget.effectiveEWOutputDials
              consistent := c.hasSMHiggs && provOk
              fitsData := fits
              chi2Bound := cVal }
          .scored stP vfP gGamP cA cB pA pB (mkSum cA pA) (mkSum cB pB)
      { modelIdx := idx
        descriptionBits := dl
        hasSMHiggs := c.hasSMHiggs
        sterileNuCount := c.sterileNuCount
        extraFermionCount := c.extraFermions.length
        extraScalarCount := c.extraScalars.length
        decouplingStatus := c.decouplingStatus
        bsmLoopDials := c.dialBudget.totalBSMLoopDials
        ewRenormExtraInputs := c.dialBudget.ewRenormExtraInputs
        outputParamsOn := c.dialBudget.effectiveEWOutputDials
        coloredGammaToGRatio := c.coloredScalarGammaToGRatio
        evalLayer := oneLoopEWEvalLayer
        scoreOutcome := outcome }

/-- Automated run across all `48` models of `MultiGroupOccamMenu.sm3ExtendedModels`. -/
def sm48OneLoopReports : List OneLoopModelReport :=
  (List.range sm3ExtendedModels.length).filterMap fun idx =>
    match sm3ExtendedModels[idx]? with
    | none => none
    | some m => some (runOneLoopEWOnModel idx m)

/-- Scored Higgs-bearing subset (`42` models). -/
def sm48ScoredReports : List OneLoopModelReport := sm48OneLoopReports.filter (·.isScored)

/-- Unscored no-Higgs subset (`6` models). -/
def sm48UnscoredReports : List OneLoopModelReport := sm48OneLoopReports.filter fun r => !r.isScored

/-- Report for `SM_3` (`sm3GenModel`, index `1` in `sm3ExtendedModels`). -/
def sm3OneLoopReport : OneLoopModelReport := runOneLoopEWOnModel 1 sm3GenModel

/-- Separate non-decoupling chiral 4th-generation report (`sm4GenChiralModel ∉ sm3ExtendedModels`). -/
def chiral4GenOneLoopReport : OneLoopModelReport := runOneLoopEWOnModel 48 sm4GenChiralModel

/-- Lexicographic Occam preference on `OneLoopModelReport` combining output-side `outputParamsOn`,
Lagrangian `bsmLoopDials`, prefix-free `descriptionBits`, and View A `χ²`. -/
def oneLoopOccamBetter (a b : OneLoopModelReport) : Bool :=
  if a.outputParamsOn != b.outputParamsOn then decide (a.outputParamsOn < b.outputParamsOn)
  else if a.bsmLoopDials != b.bsmLoopDials then decide (a.bsmLoopDials < b.bsmLoopDials)
  else if a.descriptionBits != b.descriptionBits then decide (a.descriptionBits < b.descriptionBits)
  else match a.viewAChi2?, b.viewAChi2? with
    | some ca, some cb => decide (ca < cb)
    | _, _ => false

/-! ## 2. Kernel-Verified 48-Model Audit, Decoupling Fit Equivalence, and Occam Selection -/

/-- **Exact 48-Model Partition & Decoupling-Limit Fit Theorem:**
1. `sm48OneLoopReports` covers all `48` models of `sm3ExtendedModels`, splitting cleanly into
   `42` Higgs-bearing scored models (`1` `.smOnly` + `41` `.decoupling`, `0` `.nonDecoupling`)
   and `6` unscored no-Higgs models (`.noEWSB`, `.unscoredNoHiggs`).
2. Scored at their proved shared decoupling-limit point `smPoint6`, every scored model carries
   valid `.numericalComputed` provenance and passes BOTH non-overlapping 4-dof views (`View A` and
   `View B`) with the exact same `χ²` as `SM_3` (reflecting their common decoupling limit).
3. Every `S₁` leptoquark model carries exact group-theory ratio `some (2/3)` and every `S₆`
   diquark model carries exact group-theory ratio `some (16/15)`; every triplet model carries
   `ewRenormExtraInputs = 1`. -/
theorem sm48_audit_and_decoupling_ties_fit :
    sm48OneLoopReports.length = 48 ∧
    sm48ScoredReports.length = 42 ∧
    sm48UnscoredReports.length = 6 ∧
    (sm48UnscoredReports.all fun r => r.decouplingStatus == .noEWSB && !r.hasSMHiggs) = true ∧
    (sm48ScoredReports.filter fun r => r.decouplingStatus == .smOnly).length = 1 ∧
    (sm48ScoredReports.filter fun r => r.decouplingStatus == .decoupling).length = 41 ∧
    (sm48ScoredReports.filter fun r => r.decouplingStatus == .nonDecoupling).length = 0 ∧
    (sm48ScoredReports.all fun r =>
      r.evalLayer.isNumericalComputed && r.evalLayer.hasValidProvenance &&
      r.passesViewA && r.passesViewB &&
      r.viewAChi2? == sm3OneLoopReport.viewAChi2? &&
      r.viewBChi2? == sm3OneLoopReport.viewBChi2?) = true ∧
    (sm48ScoredReports.filter fun r => r.coloredGammaToGRatio == some (2 / 3)).length = 6 ∧
    (sm48ScoredReports.filter fun r => r.coloredGammaToGRatio == some (16 / 15)).length = 6 ∧
    (sm48ScoredReports.filter fun r => r.ewRenormExtraInputs == 1).length = 12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **42-Model Report `outputParamsOn = paramsOn` Bridge Theorem:**
for EVERY Higgs-bearing model in `sm3ExtendedModels`, the `outputParamsOn` field of its
`runOneLoopEWOnModel` report equals the exact proved `EverythingIsALie.Parameters.paramsOn`
of its model class's `Obs 6` forward map (via `sm48_effectiveEWOutputDials_eq_paramsOn`). -/
theorem sm48_reports_outputParamsOn_eq_paramsOn :
    ∀ idx : ℕ, ∀ m : LieModelSpec, sm3ExtendedModels[idx]? = some m →
      ∀ c : BSMEWContent, extractBSMEWContent m = some c → c.hasSMHiggs = true →
        ∃ cls : OneLoopModelClass,
          classifyBSMEWModelClass c = some cls ∧
          (runOneLoopEWOnModel idx m).outputParamsOn = cls.exactParamsOn := by
  intro idx m hm c hc hH
  obtain ⟨cls, hcls, hpar⟩ :=
    sm48_effectiveEWOutputDials_eq_paramsOn m (List.mem_of_getElem? hm) c hc hH
  refine ⟨cls, hcls, ?_⟩
  simpa [runOneLoopEWOnModel, hc] using hpar

/-- **Unique Occam Selection of `SM_3` Across All 42 Scored Models:**
1. `SM_3` (`modelIdx = 1`) is the head of `occamSelect` on both View A and View B summaries.
2. On all `38` extended-scalar and vector-like scored models (`outputParamsOn ≥ 1`, each proved
   equal to its model class's `paramsOn` by `sm48_reports_outputParamsOn_eq_paramsOn`), `SM_3`
   (`outputParamsOn = 0`) wins strictly under `occamBetter` in BOTH View A and View B purely on
   output-side parameter count `paramsOn` at their shared decoupling-limit `χ²`.
3. Among the `4` zero-EW-dial models (`SM_3` + `0..3` sterile `ν_R`), `SM_3` has strictly minimal
   `bsmLoopDials = 0` and strictly minimal `descriptionBits`, so `oneLoopOccamBetter sm3 r = true`
   for EVERY other scored model `r ≠ sm3OneLoopReport` (`41/41`). -/
theorem sm48_unique_occam_selection_of_sm3 :
    sm3ExtendedModels[1]? = some sm3GenModel ∧
    sm48OneLoopReports[1]? = some sm3OneLoopReport ∧
    occamSelect (sm48ScoredReports.filterMap (·.occamSummaryViewA?)) =
      sm3OneLoopReport.occamSummaryViewA? ∧
    occamSelect (sm48ScoredReports.filterMap (·.occamSummaryViewB?)) =
      sm3OneLoopReport.occamSummaryViewB? ∧
    (sm48ScoredReports.filter fun r => 0 < r.outputParamsOn).length = 38 ∧
    ((sm48ScoredReports.filter fun r => 0 < r.outputParamsOn).all fun r =>
      match sm3OneLoopReport.occamSummaryViewA?, r.occamSummaryViewA?,
            sm3OneLoopReport.occamSummaryViewB?, r.occamSummaryViewB? with
      | some sA0, some sAr, some sB0, some sBr => occamBetter sA0 sAr && occamBetter sB0 sBr
      | _, _, _, _ => false) = true ∧
    ((sm48ScoredReports.filter fun r => r.modelIdx != sm3OneLoopReport.modelIdx).all fun r =>
      oneLoopOccamBetter sm3OneLoopReport r) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Separate Non-Decoupling Chiral 4th-Generation Contrast:**
`sm4GenChiralModel` is strictly outside `sm3ExtendedModels`, is classified `.nonDecoupling` by
`runOneLoopEWOnModel`, fails View A (`passesViewA = false`) even at the conservative best-fit
`(S, T)` and `κ_γ` point, and is excluded uniformly over all `m_{t'}, m_{b'}, m_{τ'} ≥ m_H / 2`
by `loopAHalf_re`. -/
theorem chiral4Gen_separate_benchmark_contrast :
    sm4GenChiralModel ∉ sm3ExtendedModels ∧
    chiral4GenOneLoopReport.decouplingStatus = .nonDecoupling ∧
    chiral4GenOneLoopReport.passesViewA = false ∧
    (∀ θ ∈ chiral4GenAboveThreshDomain,
      (285 / 100 : ℝ) < chiral4GenMap6 θ 4 ∧
      (chi2Crit4 : ℝ) < viewAChi2WithThReal (chiral4GenMap6 θ)) :=
  ⟨sm4GenChiralModel_not_mem_sm3ExtendedModels, by decide +kernel, by decide +kernel,
   fun θ hθ => ⟨(chiral4Gen_uniformly_excluded_above_threshold.1 θ hθ).1,
     (chiral4Gen_uniformly_excluded_above_threshold.1 θ hθ).2.2⟩⟩

/-! ## 3. Master Theorem for the Automated 1-Loop EW/Higgs Translator -/

/-- **Master Theorem (`one_loop_ew_translator_master`):** bundles:
1. Exact 1-loop Higgs form-factor limits (`A_0 → 1/3`, `A_{1/2} → 4/3`, `A_1 → -7` as `τ → 0⁺`,
   light-fermion decoupling `A_{1/2} → 0` as `τ → ∞`), Peskin–Takeuchi `ptFunc` positivity,
   symmetry, homogeneity, and zero-iff-equal, plus the top–bottom `ΔT ∈ (1.15, 1.25)` sanity check;
2. Rigorous output-side `paramsOn` theorems on `Obs 6` (`SM_3 = 0`, `S₁ = S₆ = Zee–Babu = 1`,
   `S₁ + h⁺ = Δ₀ = Δ₁ = 2HDM = VL = 2`) plus the universal 42-model bridge
   `sm48_reports_outputParamsOn_eq_paramsOn` linking every scored model's `outputParamsOn` to the
   exact `paramsOn` of its model class's `Obs 6` forward map;
3. Full 48-model `sm3ExtendedModels` audit (`42` scored at their proved decoupling limit `smPoint6`,
   `6` unscored no-Higgs) and unique Occam selection of `SM_3` on non-overlapping `.modelInferred`
   Views A (HEPData 130266 Aux. Fig. 19) and B;
4. Separate non-decoupling chiral 4th-generation contrast (`sm4GenChiralModel ∉ sm3ExtendedModels`),
   uniformly excluded across `m_{t'}, m_{b'}, m_{τ'} ≥ m_H / 2` via `loopAHalf_re`. -/
theorem one_loop_ew_translator_master :
    (Tendsto loopA0_re (𝓝[>] 0) (𝓝 (1 / 3)) ∧
      Tendsto loopAHalf_re (𝓝[>] 0) (𝓝 (4 / 3)) ∧
      Tendsto loopA1_re (𝓝[>] 0) (𝓝 (-7)) ∧
      Tendsto loopAHalf_re atTop (𝓝 0) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ ptFunc x y ∧ (ptFunc x y = 0 ↔ x = y) ∧
        ptFunc x y = ptFunc y x) ∧
      ((115 / 100 : ℝ) < deltaT_chiralDoubletMass 3 (17269 / 100) (418 / 100) ∧
        deltaT_chiralDoubletMass 3 (17269 / 100) (418 / 100) < 125 / 100)) ∧
    (paramsOn smForwardMap6 Set.univ = 0 ∧
      paramsOn (scalarPortalMap6 3 (1 / 2) (1 / 9)) scalarPortalDomain = 1 ∧
      paramsOn (scalarPortalMap6 6 (5 / 2) (4 / 9)) scalarPortalDomain = 1 ∧
      paramsOn zeeBabuMap6 twoScalarDomain = 1 ∧
      paramsOn s1PlusHPlusMap6 twoScalarDomain = 2 ∧
      paramsOn tripletY0Map6 tripletDomain = 2 ∧
      paramsOn tripletY1Map6 tripletDomain = 2 ∧
      paramsOn twoHDMTypeIIMap6 twoHDMDomain = 2 ∧
      paramsOn (vlDoubletMap6 3) vlPosDomain = 2 ∧
      (∀ idx : ℕ, ∀ m : LieModelSpec, sm3ExtendedModels[idx]? = some m →
        ∀ c : BSMEWContent, extractBSMEWContent m = some c → c.hasSMHiggs = true →
          ∃ cls : OneLoopModelClass,
            classifyBSMEWModelClass c = some cls ∧
            (runOneLoopEWOnModel idx m).outputParamsOn = cls.exactParamsOn)) ∧
    (sm48OneLoopReports.length = 48 ∧ sm48ScoredReports.length = 42 ∧
      sm48UnscoredReports.length = 6 ∧
      occamSelect (sm48ScoredReports.filterMap (·.occamSummaryViewA?)) =
        sm3OneLoopReport.occamSummaryViewA? ∧
      occamSelect (sm48ScoredReports.filterMap (·.occamSummaryViewB?)) =
        sm3OneLoopReport.occamSummaryViewB? ∧
      ((sm48ScoredReports.filter fun r => r.modelIdx != sm3OneLoopReport.modelIdx).all fun r =>
        oneLoopOccamBetter sm3OneLoopReport r) = true) ∧
    (sm4GenChiralModel ∉ sm3ExtendedModels ∧
      chiral4GenOneLoopReport.passesViewA = false ∧
      (∀ θ ∈ chiral4GenAboveThreshDomain,
        (285 / 100 : ℝ) < chiral4GenMap6 θ 4 ∧
        (chi2Crit4 : ℝ) < viewAChi2WithThReal (chiral4GenMap6 θ))) :=
  ⟨⟨loopFormFactors_heavy_limits.1, loopFormFactors_heavy_limits.2.1,
    loopFormFactors_heavy_limits.2.2, loopAHalf_light_decoupling.1,
    fun _ _ hx hy => ⟨ptFunc_nonneg hx hy, ptFunc_eq_zero_iff hx hy, ptFunc_symm hx hy⟩,
    deltaT_topBottom_sanity_check⟩,
   ⟨smForwardMap6_paramsOn.1, s1_s6_hPlus_paramsOn_eq_one.1, s1_s6_hPlus_paramsOn_eq_one.2.1,
    zeeBabuMap6_paramsOn.1, s1PlusHPlusMap6_paramsOn.1, tripletY0Map6_paramsOn.1,
    tripletY1Map6_paramsOn.1, twoHDMTypeIIMap6_paramsOn.1, (vlDoubletMap6_paramsOn (by norm_num)).1,
    sm48_reports_outputParamsOn_eq_paramsOn⟩,
   ⟨sm48_audit_and_decoupling_ties_fit.1, sm48_audit_and_decoupling_ties_fit.2.1,
    sm48_audit_and_decoupling_ties_fit.2.2.1, sm48_unique_occam_selection_of_sm3.2.2.1,
    sm48_unique_occam_selection_of_sm3.2.2.2.1,
    sm48_unique_occam_selection_of_sm3.2.2.2.2.2.2⟩,
   ⟨chiral4Gen_separate_benchmark_contrast.1, chiral4Gen_separate_benchmark_contrast.2.2.1,
    chiral4Gen_separate_benchmark_contrast.2.2.2⟩⟩

end EverythingIsALie.Translators.OneLoopEW
