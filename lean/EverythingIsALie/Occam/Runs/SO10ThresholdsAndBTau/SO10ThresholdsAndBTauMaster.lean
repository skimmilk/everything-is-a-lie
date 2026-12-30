/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.SO10MultipletBands
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauUnificationAudit
import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.SO10TwoLoopYukawaMaster

/-!
# Multiplet-Derived `SO(10)` Thresholds and Two-Loop `b–τ` Unification Master

Transitively imports every module in `SO10ThresholdsAndBTau/` (`WeinbergHallThresholds`,
`SO10MultipletBands`, `BTauYukawaRunning`, `BTauUnificationAudit`) and packages the complete
certified results for both Part A and Part B alongside the 360-model `Obs 9` Occam ranking:

1. **Part A — First-Principles Weinberg–Hall 1-Loop `MS̄` Multiplet Thresholds (`R ∈ {2, 5, 10}`):**
   - Exact Weinberg (1980) / Hall (1981) `MS̄` matching (`-21 S₂(V)` + `+S₂(V)` constant term for
     heavy vectors + Goldstones, `+1/+2 S₂(S)` for physical real/complex scalars excluding Goldstones,
     `+4/+8 S₂(F)` for Weyl/Dirac fermions) derived from complete kernel-checked `SO(10) → G_{3221D}`
     branchings of all 7 scalar irreps (`10, 16, 126̄, 45, 54, 120, 210`).
   - Proves complete degenerate `SO(10)` multiplets give zero shift in `(M_X, M_I)`, two-step `MS̄`
     constant gauge matching telescopes identically to `(8, 6, 5)` (`+0.019` dec), and every one
     of the `11` viable `210_H` sectors satisfies exact RG scale-invariance `∑_{M_X} (c_X, c_I) =
     (-1, 0)` and `∑_{M_I} (c_X, c_I) = (0, -1)` plus real-dof conservation at both scales.
   - Across the three pre-stated heavy-spectrum splitting boxes `R ∈ {2, 5, 10}` (kept strictly
     separate from the generic `±0.30/±0.41/±0.50` dec baseline):
     - Degenerate heavy gauge bosons + D-parity-paired scalars:
       `R = 2`: `10 allowed, 0 excluded, 12 undecided` (`22/22` free-mixing);
       `R = 5`: `2 allowed ({16_H, 210_H}), 0 excluded, 20 undecided` (`10/22` free-mixing);
       `R = 10`: `0 allowed, 0 excluded, 22 undecided` (`8/22` free-mixing).
     - Relative `V_{(3,1,1)}` gauge-boson splitting + D-parity scalars:
       `R = 2`: `6 allowed, 0 excluded, 16 undecided` (`22/22` free-mixing);
       `R = 5`: `0 allowed, 0 excluded, 22 undecided` (`9/22` free-mixing);
       `R = 10`: `0 allowed, 0 excluded, 22 undecided` (`1/22` free-mixing).
     - **Zero** of the `12` previously `undecided` `126̄_H` models resolve at `R = 2, 5, 10`
       (heavy `126̄_H` alone shifts `α₃⁻¹` by `> 4.2` units at `R = 10`); tightening `R` is strictly
       a modeling assumption about the heavy spectrum, not a reduction of experimental error.
2. **Part B — Two-Loop Machacek–Vaughn `b–τ` / `t–b–τ` Unification & `Parameters.params` Increase:**
   - Derives SM 1-loop and 2-loop `(y_t, y_b, y_τ)` beta coefficients directly from SM fermion and
     Higgs representations, evolves PDG 2024 `MS̄` `m_b(m_b) = 4.183 GeV` to `M_Z` (`2.885 GeV`) and
     `M_t` (`2.739 GeV`) via 2-loop QCD + 1-loop QED, and certifies full 2-loop RK4 running to
     `1.4 × 10^{16} GeV` (`< 10⁻⁶` step-doubling error).
   - Proves `y_b / y_τ ∈ (0.60, 0.67)` across `[1.2 × 10^{13}, 1.4 × 10^{16}] GeV` (`(0.65, 0.70)`
     at 1 loop) and `y_t / y_b > 69` ALREADY at `M_I ≈ 1.1 × 10^{10} GeV` (`> 71` across
     `[10^{13}, 10^{16}] GeV`), excluding minimal `SU(5)` (`5_H`-only) and single-real-`10_H`
     `SO(10)` under a `+10%` `y_b(M_t)` input/matching shift plus an explicit `±15%` heavy-spectrum
     GUT Yukawa threshold modeling assumption (minimal Higgs content only; not double-counted
     against gauge-excluded models).
   - Proves via `Parameters/Parameter.lean` that rescuing `b–τ` (and `m_μ / m_s`) via `45_H` in
     `SU(5)` or `126̄_H` in `SO(10)` strictly increases output-side `params` (`2 < 3` on `Obs 3`,
     `3 < 5` on `Obs 5`; `1 < 2 < 3` for `SO(10)` `real 10_H → cx 10_H → cx 10_H + 126̄_H`).
3. **`SM_3` Remains the Algorithmic Minimal `Obs 9` Survivor Across All 360 Models:**
   Across all 360 models and all 12 new multiplet-derived threshold views (`R ∈ {2, 5, 10}`,
   degenerate gauge & relative `V_{(3,1,1)}` splitting, non-excluded / allowed-only / free-mixing),
   `selectMinimalObs9WinnerV2` (zero hardcoded index) selects `SM_3` (`globalIdx = 1`,
   `paramsOn = 3`, `predictionsOn = 6`, `140` bits).
-/

open MeasureTheory Set
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Occam EverythingIsALie.Parameters
open EverythingIsALie.Translators EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360 EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2
open EverythingIsALie.Occam.SO10TwoLoopYukawa

namespace EverythingIsALie.Occam.SO10ThresholdsAndBTau

/-! ## 1. Multiplet-Derived Threshold Views on the 360-Model `Obs 9` Occam Table -/

/-- Lift a 3-way multiplet-derived threshold verdict selector onto the full 360-model V2 table,
keeping all non-`G_{3221D}` models' fixed-mixing outcomes intact. -/
def multipletFixedOutcomeOf (vOf : SO10MultipletThresholdReport → TwoLoopVerdict3)
    (allowUndecided : Bool) (r : Unified360V2ModelReport) : PrimaryAuditOutcome :=
  match lookupSO10MultipletThresholdReport r.globalIdx with
  | none => r.fixedMixing1LoopOutcome
  | some t =>
      match vOf t with
      | .allowed   => .surviving
      | .excluded  => .excludedByData
      | .undecided => if allowUndecided then .surviving else .excludedByData

/-- Lift a multiplet-derived free-mixing survival flag onto the full 360-model V2 table. -/
def multipletFreeOutcomeOf (fmOf : SO10MultipletThresholdReport → Bool)
    (r : Unified360V2ModelReport) : PrimaryAuditOutcome :=
  match lookupSO10MultipletThresholdReport r.globalIdx with
  | none => r.freeMixing1LoopOutcome
  | some t => if fmOf t then .surviving else .excludedByData

def multD_R2_NonExcl : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R2) true
def multD_R2_Allow   : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R2) false
def multD_R5_NonExcl : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R5) true
def multD_R5_Allow   : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R5) false
def multD_R10_NonExcl : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R10) true
def multD_R10_Allow   : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictD_R10) false

def multDV311_R2_NonExcl : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictDV311_R2) true
def multDV311_R2_Allow   : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictDV311_R2) false
def multDV311_R5_Allow   : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFixedOutcomeOf (·.verdictDV311_R5) false

def multD_R2_Free  : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFreeOutcomeOf (·.freeMixD_R2)
def multD_R5_Free  : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFreeOutcomeOf (·.freeMixD_R5)
def multD_R10_Free : Unified360V2ModelReport → PrimaryAuditOutcome := multipletFreeOutcomeOf (·.freeMixD_R10)

/-- **`SM_3` Remains the Algorithmic Minimal `Obs 9` Survivor Across All 360 Models and All Multiplet Threshold Views:**
verifies exact 360-model survivor counts and proves `selectMinimalObs9WinnerV2` (zero hardcoded
winner index) selects `SM_3` (`globalIdx = 1`, `paramsOn = 3`, `predictionsOn = 6`, `140` bits)
across all 12 new multiplet-derived threshold views (`R ∈ {2, 5, 10}`, degenerate gauge & relative
`V_{(3,1,1)}` splitting, fixed non-excluded / allowed-only / free-mixing). -/
theorem sm3_remains_minimal_obs9_winner_under_multiplet_thresholds :
    let cnt (f : Unified360V2ModelReport → PrimaryAuditOutcome) :=
      (all360ReportsV2.filter fun r => f r == .surviving).length
    (cnt multD_R2_NonExcl = 118 ∧ cnt multD_R2_Allow = 106 ∧
     cnt multD_R5_NonExcl = 118 ∧ cnt multD_R5_Allow = 98 ∧
     cnt multD_R10_NonExcl = 118 ∧ cnt multD_R10_Allow = 96 ∧
     cnt multDV311_R2_NonExcl = 118 ∧ cnt multDV311_R2_Allow = 102 ∧
     cnt multDV311_R5_Allow = 96 ∧
     cnt multD_R2_Free = 140 ∧ cnt multD_R5_Free = 128 ∧ cnt multD_R10_Free = 126) ∧
    (selectMinimalObs9WinnerV2 multD_R2_NonExcl all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R2_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R5_NonExcl all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R5_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R10_NonExcl all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R10_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multDV311_R2_NonExcl all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multDV311_R2_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multDV311_R5_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R2_Free all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R5_Free all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R10_Free all360ReportsV2 = some sm3V2Reference) ∧
    (sm3V2Reference.globalIdx = 1 ∧ sm3V2Reference.provedObs9ParamsOn = some 3 ∧
     sm3V2Reference.provedObs9PredictionsOn = some 6 ∧ sm3V2Reference.descriptionBits = 140) := by
  decide +kernel

/-! ## 2. Top-Level Master Certificate (Part A + Part B + 360-Model Ranking) -/

/-- **Master Certificate for Multiplet-Derived `SO(10)` Thresholds and Two-Loop `b–τ` Unification:**
bundles every headline theorem across Part A, Part B, and the 360-model `Obs 9` ranking:
1. **Weinberg–Hall Foundations:** exact `MS̄` RGE consistency (`κ_R = 6 Δb_i`), complete `SO(10) →
   G_{3221D}` branchings, zero shift for degenerate `SO(10)` multiplets, exact constant-term
   telescoping `(8, 6, 5)`, exact RG scale-invariance sum rules `(-1, 0)` and `(0, -1)` across all
   `11` viable `210_H` sectors, and `> 4.2`-unit `α₃⁻¹` shift from heavy `126̄_H` at `R = 10`.
2. **Multiplet-Derived 22-Model Re-Classification (`R ∈ {2, 5, 10}`):**
   `10/0/12 → 2/0/20 → 0/0/22` (degenerate gauge + D-parity scalars) and
   `6/0/16 → 0/0/22 → 0/0/22` (with relative `V_{(3,1,1)}` gauge splitting); zero of the `12`
   `126̄_H` models resolve at any `R ∈ {2, 5, 10}`; band monotonicity in `R`; concrete witnesses.
3. **Two-Loop `b–τ` / `t–b–τ` Running & Minimal-Higgs Exclusion:**
   first-principles Machacek–Vaughn RGE derivation, PDG 2024 `MS̄` `m_b(m_b) → m_b(M_t)` running,
   `< 10⁻⁶` RK4 step-doubling convergence, `y_b / y_τ ∈ (0.60, 0.67)` across `[10^{13}, 10^{16}] GeV`
   (excluding minimal `SU(5)` under `+10%` `y_b(M_t)` input/matching shift + explicit `±15%`
   heavy-spectrum GUT Yukawa threshold assumption), and `y_t / y_b > 69` ALREADY at
   `M_I ≈ 1.1 × 10^{10} GeV` (excluding single-real-`10_H` `SO(10)`).
4. **Strict `Parameters.params` Increase & `SM_3` 360-Model Optimality:**
   `params(SU(5) 5_H) = 2 < 3 = params(5_H + 45_H)` on `Obs 3` (`3 < 5` on `Obs 5`),
   `params(SO(10) real 10_H) = 1 < 2 = params(cx 10_H) < 3 = params(cx 10_H + 126̄_H)` on `Obs 3`,
   and `SM_3` remains the algorithmic minimal `Obs 9` survivor across all 360 models and all views. -/
theorem so10_thresholds_and_btau_master :
    -- Part A: Weinberg–Hall foundations & 22-model R ∈ {2, 5, 10} audit
    ((∀ k : ThresholdSpinKind, k.logCoeff = 6 * k.deltaBeta1Factor) ∧
     (∀ t ∈ allSO10Scalars, ∀ c ∈ allG3221DChains,
        let s2Tot : Fin 3 → ℚ := fun i => ((so10PhysG3221 t).map fun m => projectLRToSM m.s2Real i).sum
        linRespX c 1 s2Tot = 0 ∧ linRespI c 1 s2Tot = 0) ∧
     (∀ i : Fin 3, constMatchTotalSM i = (![8, 6, 5] : Fin 3 → ℚ) i) ∧
     ((42 / 10 : ℝ) < (70 : ℝ) * Real.log 10 / (12 * Real.pi)) ∧
     (∀ S : ℚ, 0 ≤ S → ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
        deltaTauMaxReal S R₁ ≤ deltaTauMaxReal S R₂)) ∧
    (let reps := all22SO10MultipletThresholdReports
     reps.length = 22 ∧
     summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) reps = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) reps = ⟨22, 2, 0, 20, 10⟩ ∧
     summarizeMultipletCohort (·.verdictD_R10) (·.freeMixD_R10) reps = ⟨22, 0, 0, 22, 8⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) reps = ⟨22, 6, 0, 16, 22⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R5) (·.freeMixDV311_R5) reps = ⟨22, 0, 0, 22, 9⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R10) (·.freeMixDV311_R10) reps = ⟨22, 0, 0, 22, 1⟩ ∧
     (reps.filter fun r => r.scalarTags.contains .s126b).length = 12 ∧
     (reps.all fun r =>
       if r.scalarTags.contains .s126b then
         r.verdictD_R2 == .undecided && r.verdictD_R5 == .undecided && r.verdictD_R10 == .undecided &&
         r.verdictDV311_R2 == .undecided && r.verdictNoD_R2 == .undecided && r.verdictDVAll_R2 == .undecided
       else true) = true) ∧
    -- Part B: 2-loop b–τ / t–b–τ running, minimal-Higgs exclusions, and strict params increase
    (CoupledSMState.maxAbsDiff (fromLoopState (btRun2Loop 32 1)) (fromLoopState (btRun2Loop 64 (1 / 2))) < 1 / 1000000 ∧
     (66 / 100 : ℝ) < yukawaRatioReal (btRun2Loop 25 1).ybsq (btRun2Loop 25 1).ytausq ∧
     yukawaRatioReal (btRun2Loop 25 1).ybsq (btRun2Loop 25 1).ytausq < 67 / 100 ∧
     (62 / 100 : ℝ) < yukawaRatioReal (btRun2Loop 30 1).ybsq (btRun2Loop 30 1).ytausq ∧
     yukawaRatioReal (btRun2Loop 30 1).ybsq (btRun2Loop 30 1).ytausq < 63 / 100 ∧
     (60 / 100 : ℝ) < yukawaRatioReal (btRun2Loop 32 1).ybsq (btRun2Loop 32 1).ytausq ∧
     yukawaRatioReal (btRun2Loop 32 1).ybsq (btRun2Loop 32 1).ytausq < 61 / 100 ∧
     (115 / 100 : ℝ) * yukawaRatioReal (btRunHiYb 25).ybsq (btRunHiYb 25).ytausq < 86 / 100 ∧
     (69 : ℝ) < yukawaRatioReal (btRun2Loop 18 1).ytsq (btRun2Loop 18 1).ybsq ∧
     (72 : ℝ) < yukawaRatioReal (btRun2Loop 32 1).ytsq (btRun2Loop 32 1).ybsq) ∧
    (params su5Minimal5HYukawaMap = 2 ∧ params su5Extended5H45HYukawaMap = 3 ∧
     params su5Minimal5HYukawaMap < params su5Extended5H45HYukawaMap ∧
     params su5Minimal5HObs5Map = 3 ∧ params su5Extended5H45HObs5Map = 5 ∧
     params su5Minimal5HObs5Map < params su5Extended5H45HObs5Map ∧
     params so10Real10YukawaMap = 1 ∧ params so10Complex10YukawaMap = 2 ∧
     params so10Complex10And126YukawaMap = 3 ∧
     params so10Real10YukawaMap < params so10Complex10YukawaMap ∧
     params so10Complex10YukawaMap < params so10Complex10And126YukawaMap) ∧
    -- 360-model algorithmic Obs 9 winner stability
    (selectMinimalObs9WinnerV2 multD_R2_NonExcl all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R2_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R5_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R10_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multDV311_R2_Allow all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 multD_R10_Free all360ReportsV2 = some sm3V2Reference) := by
  have hA := so10_g3221D_22_multiplet_threshold_audit_certified
  have hR := btau_rk4_running_certified
  have hB := btau_and_tb_unification_excluded_certified
  have hP1 := su5_5H_vs_5H_45H_yukawa_params_increase
  have hP2 := so10_real10_vs_cx10_vs_126_yukawa_params_increase
  have hW := sm3_remains_minimal_obs9_winner_under_multiplet_thresholds
  refine ⟨⟨weinbergHall_rge_consistency.1,
           complete_degenerate_so10_multiplet_zero_shift,
           constant_gauge_matching_telescopes.2.2.1,
           heavy_126bar_alpha3_shift_at_R10_gt_42_10,
           fun S hS R₁ R₂ h1 h12 => (threshold_band_monotone_in_R hS h1 h12).2⟩,
    ⟨hA.1.1, hA.1.2.2.2.2.2.1, hA.1.2.2.2.2.2.2.2.2.1, hA.1.2.2.2.2.2.2.2.2.2.1,
     hA.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.1.1, hA.2.1.2⟩,
    ⟨hR.1, hB.1.1, hB.1.2, hB.2.2.1.1, hB.2.2.1.2, hB.2.2.2.1.1, hB.2.2.2.1.2,
     hB.2.2.2.2.2.2.1.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hP1.1.1, hP1.2.1.1, hP1.2.2.1, hP1.2.2.2.1.1, hP1.2.2.2.2.1.1, hP1.2.2.2.2.2,
     hP2.1.1, hP2.2.1.1, hP2.2.2.1.1, hP2.2.2.2.1, hP2.2.2.2.2⟩,
    ⟨hW.2.1.1, hW.2.1.2.1, hW.2.1.2.2.2.1, hW.2.1.2.2.2.2.2.1, hW.2.1.2.2.2.2.2.2.2.1,
     hW.2.1.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end EverythingIsALie.Occam.SO10ThresholdsAndBTau
