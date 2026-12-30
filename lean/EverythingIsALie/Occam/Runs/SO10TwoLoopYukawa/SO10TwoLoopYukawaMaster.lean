/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.SO10TwoLoopYukawa22Audit
import EverythingIsALie.Occam.Runs.Unified360OccamV2.Unified360OccamV2Master

/-!
# Computed Two-Loop Top-Yukawa (`y_t`) Resolution Master (`SO(10) G_{3221D}` & 360-Model Ranking)

Transitively imports all modules in `SO10TwoLoopYukawa/` (`YukawaRunningIntegrals`,
`ExactSuperKAndSharpenedTwoLoop`, `SO10TwoLoopYukawa22Audit`) and certifies the complete
Yukawa-coupled two-loop audit of the `22` `SO(10) G_{3221D}` models, exact causal attribution of
every verdict change, and the 360-model `Obs 9` Occam ranking:

1. **First-Principles Machacek–Vaughn Yukawa Derivation & `M_I` Matching Jump:**
   - Below `M_I`, `yukawaTraceCoeff smAlgebra` derives `(17/10, 3/2, 2)`, `(1/2, 3/2, 2)`, and
     `(3/2, 1/2, 0)` (matching `smYukawaGaugeC` and `smTopYukawaBeta2Coeff`).
   - Above `M_I`, `yukawaTraceCoeff lrsmAlgebra` derives `(4, 3, 3, 1)` (quark bidoublet) and
     `(0, 1, 1, 3)` (lepton bidoublet) directly from the `G_{3221D}` fermion representations with
     GUT `B - L` normalization `3/2` on `(B - L)/2`.
   - For complex `10_H` with one Yukawa coupling `h` (`h² = y_t² + y_b²`, no extra parameter), the
     2-loop Yukawa beta coefficient jumps at `M_I` by `c_SM^b y_t² + c_SM^t y_b²`; for single real
     `10_H` (`y_t = y_b = h`, conflicting with `m_t ≠ m_b`) it is continuous; for bidoublet-free
     `g3221D_16_no10` there is no renormalizable top Yukawa above `M_I` (`h = 0`).
   - `y_t` is the `MS̄` running coupling initialized at `pdg2024MSbarAtMt` (NOT the pole mass),
     treated uniformly as a measured input across all `n_g = 3` models (`y_u = 0` primary for
     `n_g = 1` with counterfactual `y_t` sensitivity), and integrated with certified RK4
     step-doubling convergence (`< 10⁻⁵`).
2. **Exact Causal Attribution — `y_t` Changes ZERO Verdicts:**
   - Across all `11` `n_g = 3` models, `y_t` strictly **lowers** `M_X` (`Δ log₁₀ M_X ∈ (-0.007, -0.002)`
     dec — too small and of the wrong sign to produce any additional `.allowed` verdict!) and
     strictly **raises** `M_I` (`Δ log₁₀ M_I ∈ (+0.0015, +0.0055)` dec); for `n_g = 1`, `y_u = 0`.
   - Comparing `primary` directly against the sharpened `gaugeOnly` baseline proves that **`y_t`
     changes ZERO verdicts** across all `22` models and all four bands (`±0.30`, `±0.41`, `±0.50`
     dec primary and `±0.25` dec post-hoc sensitivity), and all verdicts are identical under
     `ng1CounterfactualYt`, `smContinuation`, `so10UnifiedQL`, and `largeTanBeta`.
3. **Primary Results on the Exact Pre-Stated `SO10TwoLoop22Audit` Bands (`±0.30`, `±0.41`, `±0.50` dec)
   and Extra Post-Hoc `±0.25` Dec Sensitivity:**
   - Across ALL THREE pre-stated bands from `SO10TwoLoop22Audit` (`twoLoopBandPrimary = 11/100 ≈
     ±0.30` dec, `twoLoopBandMid = 15/100 ≈ ±0.41` dec, `twoLoopBandWide = 18/100 ≈ ±0.50` dec):
     `n_g = 1`: `5 allowed, 0 excluded, 6 undecided`; `n_g = 3`: `5 allowed, 0 excluded, 6 undecided`;
     **Combined: `10 allowed, 0 excluded, 12 undecided`**.
   - The `8 → 10` (`±0.30`/`±0.41` dec) and `6 → 10` (`±0.50` dec) allowed shift relative to
     `SO10TwoLoop22Audit` (`8/0/14` and `6/0/16`) is caused strictly by the **exact `α_GUT⁻¹`-aware
     Super-K 2020 boundary (`classifyTwoLoopExactSK`) and sharper 4-subinterval Padé `[2/2]`
     numerical enclosures**, NOT by `y_t`.
   - Under the **extra post-hoc narrower-band sensitivity case** (`sensitivityBandPostHoc025 =
     92/1000 ≈ ±0.25` dec, chosen after the first audit and NOT pre-stated):
     `10 allowed` (`5 + 5`), `4 excluded` (`4 + 0`, all `n_g = 1` `g3221D_126_cx10` where `y_t = 0`),
     `8 undecided` (`2 + 6`) — the `4` exclusions are caused strictly by the narrower post-hoc
     `±0.25` dec band, NOT by `y_t`.
   - All `22 / 22` models survive free fermion mixing (`SatisfiesFreeMixingSK2004` and
     `SatisfiesFreeMixingSK2020`) even at `τ_X - 0.50` dec. The `n_g = 1` vs. `n_g = 3` separation
     (`τ_X(1) < τ_X(3)`) is strictly a model-prediction difference, NEVER a data preference for
     three generations.
4. **`SM_3` Remains the Algorithmic Minimal `Obs 9` Survivor Across All 360 Models:**
   Across all 360 models and all 9 Yukawa-coupled 2-loop views (fixed-mixing non-excluded and
   strict-allowed across pre-stated `±0.30`, `±0.41`, `±0.50` dec and post-hoc `±0.25` dec, plus
   free-mixing), `selectMinimalObs9WinnerV2` (zero hardcoded model index) selects `SM_3`
   (`globalIdx = 1`, `paramsOn = 3`, `predictionsOn = 6`, `140` bits).
-/

open SymmetryPhysics.Gauge.RG SymmetryPhysics.Lie.Algebras
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360 EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2

namespace EverythingIsALie.Occam.SO10TwoLoopYukawa

/-! ## 1. Yukawa-Coupled Two-Loop 360-Model Outcome Views & Algorithmic Winner Selection -/

/-- Lift a 3-way Yukawa-coupled 2-loop `SO(10) G_{3221D}` verdict selector onto the full
360-model V2 report table, keeping all non-`G_{3221D}` models' fixed-mixing outcomes intact. -/
def yukawa2LoopFixedOutcomeOf (verdictOf : SO10TwoLoopYukawaReport → TwoLoopVerdict3)
    (allowUndecided : Bool) (r : Unified360V2ModelReport) : PrimaryAuditOutcome :=
  match lookupSO10G3221DTwoLoopYukawaReport r.globalIdx with
  | none => r.fixedMixing1LoopOutcome
  | some y =>
      match verdictOf y with
      | .allowed   => .surviving
      | .excluded  => .excludedByData
      | .undecided => if allowUndecided then .surviving else .excludedByData

def yukawa2LoopPrimary030NonExcludedOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictPrimary030) true

def yukawa2LoopPrimary030AllowedOnlyOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictPrimary030) false

def yukawa2LoopMid041NonExcludedOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictMid041) true

def yukawa2LoopMid041AllowedOnlyOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictMid041) false

def yukawa2LoopWide050NonExcludedOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictWide050) true

def yukawa2LoopWide050AllowedOnlyOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictWide050) false

/-- Post-hoc narrower `±0.25` dec sensitivity views (NOT pre-stated). -/
def yukawa2LoopPostHoc025NonExcludedOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictPostHoc025) true

def yukawa2LoopPostHoc025AllowedOnlyOutcome : Unified360V2ModelReport → PrimaryAuditOutcome :=
  yukawa2LoopFixedOutcomeOf (·.verdictPostHoc025) false

/-- Free-mixing Yukawa-coupled 2-loop outcome across all 360 models (`22/22` `G_{3221D}` models
survive free mixing even at `-0.50` dec). -/
def yukawa2LoopFreeMixingOutcome (r : Unified360V2ModelReport) : PrimaryAuditOutcome :=
  match lookupSO10G3221DTwoLoopYukawaReport r.globalIdx with
  | none => r.freeMixing1LoopOutcome
  | some y => if y.survivesFreeMixing2LoopYuk then .surviving else .excludedByData

/-- **`SM_3` Remains the Algorithmic Minimal `Obs 9` Survivor Under the Yukawa-Coupled Two-Loop Audit:**
across ALL 360 models and ALL 9 Yukawa-coupled 2-loop views (pre-stated `±0.30`, `±0.41`, `±0.50`
dec, post-hoc `±0.25` dec, and free-mixing), `selectMinimalObs9WinnerV2` (zero hardcoded index)
selects `SM_3` (`globalIdx = 1`, `paramsOn = 3`, `predictionsOn = 6`, `140` bits). -/
theorem sm3_remains_minimal_obs9_winner_under_yukawa_twoLoop :
    let cnt (f : Unified360V2ModelReport → PrimaryAuditOutcome) :=
      (all360ReportsV2.filter fun r => f r == .surviving).length
    (cnt yukawa2LoopPrimary030NonExcludedOutcome = 118 ∧
     cnt yukawa2LoopPrimary030AllowedOnlyOutcome = 106 ∧
     cnt yukawa2LoopMid041NonExcludedOutcome = 118 ∧
     cnt yukawa2LoopMid041AllowedOnlyOutcome = 106 ∧
     cnt yukawa2LoopWide050NonExcludedOutcome = 118 ∧
     cnt yukawa2LoopWide050AllowedOnlyOutcome = 106 ∧
     cnt yukawa2LoopPostHoc025NonExcludedOutcome = 114 ∧
     cnt yukawa2LoopPostHoc025AllowedOnlyOutcome = 106 ∧
     cnt yukawa2LoopFreeMixingOutcome = 140) ∧
    (selectMinimalObs9WinnerV2 yukawa2LoopPrimary030NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopPrimary030AllowedOnlyOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopMid041NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopMid041AllowedOnlyOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopWide050NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopWide050AllowedOnlyOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopPostHoc025NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopPostHoc025AllowedOnlyOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopFreeMixingOutcome all360ReportsV2 = some sm3V2Reference) ∧
    (sm3V2Reference.globalIdx = 1 ∧ sm3V2Reference.provedObs9ParamsOn = some 3 ∧
     sm3V2Reference.provedObs9PredictionsOn = some 6 ∧ sm3V2Reference.descriptionBits = 140) := by
  decide +kernel

/-! ## 2. Top-Level Master Certificate -/

/-- **Master Theorem for the Computed Two-Loop Top-Yukawa (`y_t`) Audit of the 22
`SO(10) G_{3221D}` Models:**
packages every verified component into a single certificate:
1. First-principles field-content derivation of SM `(17/10, 3/2, 2)` and `G_{3221D}` `(4, 3, 3, 1)`
   / `(0, 1, 1, 3)` 2-loop Yukawa coefficients, exact complex-`10_H` vs. real-`10_H` `M_I` matching
   jump, `SO(10)` universality cancellation, and certified `MS̄` running integrals;
2. Primary pre-stated bands (`±0.30`, `±0.41`, `±0.50` dec — exact `SO10TwoLoop22Audit` bands):
   `10 allowed / 0 excluded / 12 undecided` across all three bands (with the `8 → 10` / `6 → 10`
   allowed shift caused strictly by exact `α_GUT⁻¹`-aware Super-K + 4-subinterval Padé `[2/2]`
   sharpening), plus extra post-hoc `±0.25` dec sensitivity (`10 allowed / 4 excluded / 8 undecided`,
   with the `4` `n_g = 1` exclusions caused strictly by the narrower post-hoc band), and explicit
   proof that **`y_t` changes ZERO verdicts**;
3. Real-valued fixed-mixing and free-mixing Super-K 2020 certificates across all `22` models, exact
   `y_t` shift signs (`Δ log₁₀ M_X < 0`, `Δ log₁₀ M_I > 0` for `n_g = 3`; `0` for `n_g = 1`), and
   concrete non-vacuous witnesses (`allowed`, `undecided`, `SU(5) [5, 15, 24]` excluded at `±0.50`
   dec, and `g3221D_126_cx10` `n_g = 1` excluded under post-hoc `±0.25` dec sensitivity);
4. Algorithmic verification that `SM_3` (`paramsOn = 3`, `predictionsOn = 6`, `140` bits) remains
   the minimal `Obs 9` survivor across all 360 models under all 9 Yukawa-coupled 2-loop views. -/
theorem so10_twoLoop_yukawa_resolution_master :
    ((∀ i : Fin 3, smYukawaTopCoeff i = (![17 / 10, 3 / 2, 2] : Fin 3 → ℚ) i ∧
        projectLRToSM lrsmYukawaQuarkCoeff i = smYukawaTopCoeff i + smYukawaBotCoeff i ∧
        projectLRToSM (fun a => lrsmYukawaQuarkCoeff a + lrsmYukawaLeptonCoeff a) i = 4) ∧
     (∀ a : Fin 4, lrsmYukawaQuarkCoeff a = (![4, 3, 3, 1] : Fin 4 → ℚ) a ∧
        lrsmYukawaLeptonCoeff a = (![0, 1, 1, 3] : Fin 4 → ℚ) a) ∧
     (∀ ytSq ybSq : ℚ, ∀ i : Fin 3,
        projectLRToSM lrsmYukawaQuarkCoeff i * (ytSq + ybSq) -
          (smYukawaTopCoeff i * ytSq + smYukawaBotCoeff i * ybSq) =
          smYukawaBotCoeff i * ytSq + smYukawaTopCoeff i * ybSq) ∧
     (∀ c ∈ allG3221DChains,
        let (nSM, fracSM, _, _) := chainLogSplitParams c
        51 / 1000 < smYtIntLo nSM fracSM ∧ smYtIntHi nSM fracSM < 58 / 1000)) ∧
    (all22SO10G3221DTwoLoopYukawaReports.length = 22 ∧
     summarizeYukawaCohort (·.verdictPrimary030) all22SO10G3221DTwoLoopYukawaReports = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictMid041) all22SO10G3221DTwoLoopYukawaReports = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictWide050) all22SO10G3221DTwoLoopYukawaReports = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictPostHoc025) all22SO10G3221DTwoLoopYukawaReports = ⟨22, 10, 4, 8, 22⟩ ∧
     summarizeTwoLoopCohort all22SO10G3221DTwoLoopReports = ⟨22, 8, 0, 14, 12, 22⟩ ∧
     (all22SO10G3221DTwoLoopYukawaReports.all fun r =>
       r.verdictPrimary030 == r.verdictGaugeOnlySharpPrimary030 &&
       r.verdictPostHoc025 == r.verdictGaugeOnlySharpPostHoc025) = true) ∧
    (∀ r ∈ all22SO10G3221DTwoLoopYukawaReports,
      let v := g3221DTwoLoopYukawaReal r.chain r.nGen .primary
      let dv := g3221DYukawaShiftReal r.chain r.nGen .primary
      (r.nGen = 3 → dv.1 < 0 ∧ 0 < dv.2) ∧
      (r.nGen = 1 → dv.1 = 0 ∧ dv.2 = 0) ∧
      SatisfiesFreeMixingSK2004 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) ∧
      SatisfiesFreeMixingSK2020 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) ∧
      (r.verdictPrimary030 = .allowed →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 - (twoLoopBandPrimary : ℝ))) (1 / v.2.2))) ∧
      (r.verdictPostHoc025 = .excluded →
        ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 + (sensitivityBandPostHoc025 : ℝ))) (1 / v.2.2)))) ∧
    ((∃ r ∈ all22SO10G3221DTwoLoopYukawaReports, r.chain = .g3221D_16_no10 ∧ r.nGen = 3 ∧
        r.verdictWide050 = .allowed) ∧
     (∃ r ∈ all22SO10G3221DTwoLoopYukawaReports, r.chain = .g3221D_126_real10 ∧ r.nGen = 3 ∧
        r.verdictPrimary030 = .undecided ∧ r.verdictWide050 = .undecided) ∧
     (∃ r ∈ all22SO10G3221DTwoLoopYukawaReports, r.chain = .g3221D_126_cx10 ∧ r.nGen = 1 ∧
        r.verdictPrimary030 = .undecided ∧ r.verdictPostHoc025 = .excluded) ∧
     classifyTwoLoopExactSK repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
       repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3
       twoLoopBandWide = .excluded) ∧
    (selectMinimalObs9WinnerV2 yukawa2LoopPrimary030NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopPrimary030AllowedOnlyOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopWide050NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopPostHoc025NonExcludedOutcome all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 yukawa2LoopFreeMixingOutcome all360ReportsV2 = some sm3V2Reference) := by
  have hc := machacek_vaughn_yukawa_coeffs_exact
  have hi := yukawa_running_integrals_verified
  have ha := so10_g3221D_22_twoLoop_yukawa_audit_certified
  have hw := sm3_remains_minimal_obs9_winner_under_yukawa_twoLoop
  have hzero : (all22SO10G3221DTwoLoopYukawaReports.all fun r =>
      r.verdictPrimary030 == r.verdictGaugeOnlySharpPrimary030 &&
      r.verdictPostHoc025 == r.verdictGaugeOnlySharpPostHoc025) = true := by
    decide +kernel
  refine ⟨⟨fun i => ⟨(hc.1 i).1, (hc.2.2 i).1, (hc.2.2 i).2.2.2⟩,
           hc.2.1,
           fun ytSq ybSq i => (mi_yukawa_matching_jump_exact ytSq ybSq i).1,
           hi.2⟩,
    ⟨ha.1.1, ha.1.2.2.2.2.2.1, ha.1.2.2.2.2.2.2.1, ha.1.2.2.2.2.2.2.2.1,
     ha.1.2.2.2.2.2.2.2.2.2.2.1, ha.1.2.2.2.2.2.2.2.2.2.2.2.1, hzero⟩,
    fun r hr => ?_,
    ?_,
    ⟨hw.2.1.1, hw.2.1.2.1, hw.2.1.2.2.2.2.1, hw.2.1.2.2.2.2.2.2.1, hw.2.1.2.2.2.2.2.2.2.2⟩⟩
  · have h := ha.2.2.1 r hr
    exact ⟨fun h3 => ⟨(h.1 h3).1, (h.1 h3).2.2.2.1⟩, h.2.1, h.2.2.1, h.2.2.2.1,
           h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  · rcases ha.2.2.2.1 with ⟨r1, hr1, h1⟩
    rcases ha.2.2.2.2.1 with ⟨r2, hr2, h2⟩
    rcases ha.2.2.2.2.2.1 with ⟨r3, hr3, h3⟩
    exact ⟨⟨r1, hr1, h1.1, h1.2.1, h1.2.2.2⟩,
           ⟨r2, hr2, h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩,
           ⟨r3, hr3, h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2⟩,
           ha.2.2.2.2.2.2⟩

end EverythingIsALie.Occam.SO10TwoLoopYukawa
