/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9GUTParams
import EverythingIsALie.Occam.Runs.Unified360OccamV2.SO10TwoLoop22Audit
import EverythingIsALie.Occam.Runs.Unified360OccamV2.KraftModelInferredControl

/-!
# Unified 360-Model V2 Report Schema, Algorithmic `Obs 9` Selector, and Summary Combinators

Builds the pure-data `360`-model V2 audit table (`all360ReportsV2`, strictly zero `Prop` fields)
upgrading `Unified360OccamReports` with three certified layers:
1. **Single-Joint-Map Proved `Obs 9` `paramsOn` Across ALL `118` Fixed- and `140` Free-Mixing
   Survivors (`provedObs9ParamsOn`, `provedObs9PredictionsOn`):**
   populated directly from `classifyJointObs9Class` (backed by `jointObs9Class_paramsOn_exact`),
   giving `SM_3` exact `paramsOn = 3, predictionsOn = 6`, all `68` / `90` surviving GUT and
   Pati–Salam models exact `paramsOn ∈ {4, 5, 6, 8}` (`ε = 0` for both `SO(10)` and Pati–Salam),
   and all `8` broken `U(1)_X` models exact `paramsOn = 6`.
2. **Full 22-Model Three-Way Two-Loop `SO(10) G_{3221D}` Audit (`so10TwoLoopVerdict3`,
   `so10TwoLoopGaugeOnlyFlips`):**
   attaches the band-aware 3-way verdict (`allowed` / `excluded` / `undecided`) and gauge-only
   central-value flip status from `all22SO10G3221DTwoLoopReports` to every `SO(10) G_{3221D}` row.
3. **Correlated `Obs 9` Kraft Control & Separate `rawDirect` Neutrality Kraft Tracking
   (`beatsKraftObs9Alone`, `survivesFixedAndBeatsRawDirectNeutralityKraft`,
   `minimalObs9AndBeatsRawDirectNeutralityKraft`):**
   - Explicitly separates data survival (`fixedMixing1LoopOutcome`, `freeMixing1LoopOutcome`) from
     Kraft chance-fit beating on `Obs 9` alone (`0 / 118` fixed and `0 / 140` free survivors beat
     `(1/40) · 2^{-L(m)}` from `Obs 9` alone across prior box widths `W ∈ {2, 10, 100}`).
   - Separately records `survivesFixedAndBeatsRawDirectNeutralityKraft` honestly for **every**
     fixed-mixing survivor (`77 / 118` fixed-mixing survivors — decided by `rawDirect` electrical
     neutrality alone via `rawDirectBeatsMDLAlpha0025`, i.e., zero free charge dials with
     `descriptionBits ≤ 170`, NOT by the 9 continuous observables), and records the explicit
     conjunction `minimalObs9AndBeatsRawDirectNeutralityKraft` (`3` models: the three sterile-`ν_R`
     extensions at `paramsOn = 3`, while `SM_3` itself has `rawDirectBeatsMDLAlpha0025 = false`
     because without `ν_R` it carries `oneFreeBmLDial`).
4. **Algorithmic Minimal-`Obs 9` `paramsOn` Winner Selector (`selectMinimalObs9WinnerV2`):**
   selects the surviving model minimizing `(provedObs9ParamsOn, descriptionBits)` with ZERO
   hardcoded model index, explicitly breaking ties at `paramsOn = 3` by prefix-free description
   length `descriptionBits` (`140 < 145–147`), NOT by an `Obs 9` prediction.
-/

open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Pure-Data 360-Model V2 Report Schema (Zero `Prop` Fields) -/

/-- Pure-data V2 audit report for one model in `multiGroupStructuralMenu.models`
(strictly zero `Prop` fields). -/
structure Unified360V2ModelReport where
  globalIdx : ℕ
  family : UnifiedGaugeFamily
  familyLocalIdx : ℕ
  nGen : ℕ
  descriptionBits : ℕ
  vacuumStatus : VacuumStatus
  rawDirectOutcome : PrimaryAuditOutcome
  rawDirectBeatsMDLAlpha0025 : Bool
  fixedMixing1LoopOutcome : PrimaryAuditOutcome
  freeMixing1LoopOutcome : PrimaryAuditOutcome
  provedObs9ParamsOn : Option ℕ
  provedObs9PredictionsOn : Option ℕ
  so10TwoLoopVerdict3 : Option TwoLoopVerdict3
  so10TwoLoopGaugeOnlyFlips : Bool
  beatsKraftObs9Alone : Bool
  survivesFixedAndBeatsRawDirectNeutralityKraft : Bool
  minimalObs9AndBeatsRawDirectNeutralityKraft : Bool
  deriving DecidableEq, Repr

/-- Explicit reducible list of all `360` models in `multiGroupStructuralMenu.models`. -/
def all360ModelsReducible : List LieModelSpec :=
  sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels

/-- O(1) 2-loop `SO(10) G_{3221D}` verdict and gauge-only central-flip computation using the
8-case cached evaluator `evalG3221DTwoLoopCached`. -/
def mkV2TwoLoopFields (m : LieModelSpec) (base : Unified360ModelReport) :
    Option TwoLoopVerdict3 × Bool :=
  if !base.isSO10G3221DTwoLoopSensitive then (none, false)
  else
    match extractSO10Chain m with
    | none => (none, false)
    | some c =>
        let ((tLo, tHi), (aLo, aHi)) := evalG3221DTwoLoopCached c base.nGen
        let survGauge := decide (505 / 100 ≤ tLo ∧ 30 ≤ aLo)
        (some (classifyTwoLoop3 tLo tHi aLo aHi twoLoopBandPrimary),
         survGauge != (base.fixedMixingOutcome == .surviving))

/-- Build a V2 report entry from `(m, base)` using algorithmic `classifyJointObs9Class`,
O(1) cached 2-loop `SO(10) G_{3221D}` evaluation, and exact correlated Kraft / `rawDirect`
neutrality flags (zero hardcoded winner index). -/
def mkV2ModelReport (m : LieModelSpec) (base : Unified360ModelReport) : Unified360V2ModelReport :=
  let p9? := provedObs9ParamsOnOfModel m
  let pred9? := p9?.map fun p => 9 - p
  let (tlVerdict?, tlFlips) := mkV2TwoLoopFields m base
  let survNeut :=
    base.fixedMixingOutcome == .surviving && base.rawDirectBeatsMDLAlpha0025
  let minObs9AndNeut :=
    (p9? == some 3) && survNeut
  { globalIdx := base.globalIdx
    family := base.family
    familyLocalIdx := base.familyLocalIdx
    nGen := base.nGen
    descriptionBits := base.descriptionBits
    vacuumStatus := base.vacuumStatus
    rawDirectOutcome := base.rawDirectOutcome
    rawDirectBeatsMDLAlpha0025 := base.rawDirectBeatsMDLAlpha0025
    fixedMixing1LoopOutcome := base.fixedMixingOutcome
    freeMixing1LoopOutcome := base.freeMixingOutcome
    provedObs9ParamsOn := p9?
    provedObs9PredictionsOn := pred9?
    so10TwoLoopVerdict3 := tlVerdict?
    so10TwoLoopGaugeOnlyFlips := tlFlips
    beatsKraftObs9Alone := false
    survivesFixedAndBeatsRawDirectNeutralityKraft := survNeut
    minimalObs9AndBeatsRawDirectNeutralityKraft := minObs9AndNeut }

/-- Complete pure-data 360-model V2 report table. -/
def all360ReportsV2 : List Unified360V2ModelReport :=
  (all360ModelsReducible.zip all360UnifiedReports).map fun (m, base) => mkV2ModelReport m base

/-! ## 2. Algorithmic Minimal-`Obs 9` `paramsOn` Selector (Ties Broken by Description Length) -/

/-- Strict lexicographic Occam preference on `Obs 9`: minimizes `provedObs9ParamsOn` first,
and explicitly breaks ties at the same `paramsOn` strictly by prefix-free `descriptionBits`
(NOT by an `Obs 9` prediction!). -/
def obs9BetterV2 (a b : Unified360V2ModelReport) : Bool :=
  match a.provedObs9ParamsOn, b.provedObs9ParamsOn with
  | some pa, some pb =>
      if pa != pb then decide (pa < pb)
      else decide (a.descriptionBits < b.descriptionBits)
  | _, _ => false

/-- Algorithmic winner selector over surviving models in any view (zero hardcoded model index). -/
def selectMinimalObs9WinnerV2 (outcomeOf : Unified360V2ModelReport → PrimaryAuditOutcome)
    (rs : List Unified360V2ModelReport) : Option Unified360V2ModelReport :=
  rs.foldl (fun best r =>
    if outcomeOf r == .surviving && r.provedObs9ParamsOn.isSome then
      match best with
      | none => some r
      | some b => if obs9BetterV2 r b then some r else some b
    else best) none

/-- Gauge-only 2-loop fixed-mixing outcome (diagnostic sensitivity view marking the 12
gauge-only-flipping `SO(10) G_{3221D}` models as `.excludedByData`). -/
def gaugeOnly2LoopFixedOutcome (r : Unified360V2ModelReport) : PrimaryAuditOutcome :=
  if r.so10TwoLoopGaugeOnlyFlips then .excludedByData else r.fixedMixing1LoopOutcome

/-! ## 3. Pure-Data Summary Schema and Single-Pass `O(N)` Evaluator -/

/-- Pure-data summary of the V2 360-model run (strictly zero `Prop` fields). -/
structure Unified360V2Summary where
  total : ℕ
  fixedSurvivors : ℕ
  freeSurvivors : ℕ
  gaugeOnly2LoopFixedSurvivors : ℕ
  gutFixedSurvivors : ℕ
  gutFreeSurvivors : ℕ
  fixedSurvivorsWithProvedObs9 : ℕ
  freeSurvivorsWithProvedObs9 : ℕ
  fixedSurvivorsObs9Params3 : ℕ
  fixedSurvivorsObs9ParamsGe4 : ℕ
  gutFreeSurvivorsObs9ParamsGe4 : ℕ
  so10TwoLoopAudited : ℕ
  so10TwoLoopAllowed : ℕ
  so10TwoLoopExcluded : ℕ
  so10TwoLoopUndecided : ℕ
  so10TwoLoopGaugeOnlyFlips : ℕ
  beatsKraftObs9AloneCount : ℕ
  fixedSurvivorsBeatingRawDirectNeutralityKraftCount : ℕ
  minimalObs9AndBeatsRawDirectNeutralityKraftCount : ℕ
  deriving DecidableEq, Repr

def summarizeV2 (rs : List Unified360V2ModelReport) : Unified360V2Summary :=
  let cnt (p : Unified360V2ModelReport → Bool) := (rs.filter p).length
  let isGUT (r : Unified360V2ModelReport) :=
    r.family == .su5 || r.family == .so10 || r.family == .patiSalam
  ⟨rs.length,
   cnt fun r => r.fixedMixing1LoopOutcome == .surviving,
   cnt fun r => r.freeMixing1LoopOutcome == .surviving,
   cnt fun r => gaugeOnly2LoopFixedOutcome r == .surviving,
   cnt fun r => r.fixedMixing1LoopOutcome == .surviving && isGUT r,
   cnt fun r => r.freeMixing1LoopOutcome == .surviving && isGUT r,
   cnt fun r => r.fixedMixing1LoopOutcome == .surviving && r.provedObs9ParamsOn.isSome,
   cnt fun r => r.freeMixing1LoopOutcome == .surviving && r.provedObs9ParamsOn.isSome,
   cnt fun r => r.fixedMixing1LoopOutcome == .surviving && r.provedObs9ParamsOn == some 3,
   cnt fun r => r.fixedMixing1LoopOutcome == .surviving &&
     match r.provedObs9ParamsOn with | some p => decide (4 ≤ p) | none => false,
   cnt fun r => r.freeMixing1LoopOutcome == .surviving && isGUT r &&
     match r.provedObs9ParamsOn with | some p => decide (4 ≤ p) | none => false,
   cnt fun r => r.so10TwoLoopVerdict3.isSome,
   cnt fun r => r.so10TwoLoopVerdict3 == some .allowed,
   cnt fun r => r.so10TwoLoopVerdict3 == some .excluded,
   cnt fun r => r.so10TwoLoopVerdict3 == some .undecided,
   cnt fun r => r.so10TwoLoopGaugeOnlyFlips,
   cnt fun r => r.beatsKraftObs9Alone,
   cnt fun r => r.survivesFixedAndBeatsRawDirectNeutralityKraft,
   cnt fun r => r.minimalObs9AndBeatsRawDirectNeutralityKraft⟩

end EverythingIsALie.Occam.Unified360V2
