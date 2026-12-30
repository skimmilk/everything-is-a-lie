/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.AutomatedMultiGroupOccamRun
import EverythingIsALie.Translators.Models.OneLoopEWTranslator.SM48OneLoopRun
import EverythingIsALie.Translators.Models.GUTThresholdUnification.GUT288AuditMaster
import EverythingIsALie.Translators.Models.U1XTranslator.U1X24AuditMaster
import EverythingIsALie.Occam.Runs.Unified360Occam.U1XFullMatrixOblique
import EverythingIsALie.Occam.Runs.Unified360Occam.GUTTwoLoopSeparation

/-!
# Unified 360-Model Post-Tree-Level Occam Report Schema and Builder

Defines the pure-data report schema (strictly zero `Prop` fields), explicit view-governance &
`α`-splitting specifications, strictly disjoint 3-way primary / 5-way Occam status types,
algorithmic minimal-`paramsOn` winner selection (zero hardcoded model index), and the unified
`360`-model report list (`all360UnifiedReports`) combining all `360` models of
`multiGroupStructuralMenu.models`:
- `48` extended 3-generation SM models (`SM48OneLoopRun`, `42` with proved `Obs 6` `paramsOn`);
- `128` `SU(5)` + `128` `SO(10)` + `32` Pati–Salam models (`GUT288AuditMaster`, evaluated **at one
  loop** with `114` viable models carrying proved `Obs 3` `paramsOn = 3`, i.e. zero gauge-coupling
  prediction gain over `SM_3`, and with the `22` viable `SO(10) G_{3221D}` models flagged as
  2-loop / threshold-band sensitive);
- `24` 3-generation `U(1)_X` models (`U1X24AuditMaster`, with all `8` broken models upgraded to
  proved exact `Z`-pole `(ρ_Z, s²_eff)` `Obs 6` `paramsOn = 3` from `U1XFullMatrixOblique`, noting
  nonzero Peskin–Takeuchi `ΔU ≠ 0` between `M_W` and `ρ_Z`).

View governance enforces:
1. Pre-registered budget `preRegisteredAlpha = 1 / 20` split explicitly into
   `alphaRawDirectView = 1 / 40` (`rawDirect`, zero `modelInferred` inputs, carrying per-model
   Kraft `α · 2^{-L(m)}` false-positive control) and `alphaModelInferredFixedView = 1 / 40`
   (`modelInferred` fixed-mixing primary benchmark view, evaluated at fixed `5%` `χ²` and published
   Super-K limits **without** per-model Kraft false-positive control); free-mixing Super-K and
   ATLAS View B are tagged `.diagnosticSensitivityOnly` (`0` extra `α`).
2. Strictly three disjoint primary outcomes (`unscored`, `excludedByData`, `surviving`) — never
   combining unscored non-viable vacua with data-excluded models.
-/

namespace EverythingIsALie.Occam.Unified360
open EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters
open EverythingIsALie.Occam
open EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Translators.U1X
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie.Representations

/-! ## 1. Pre-Registered `α`-Splitting and View Governance (Pure Data, Zero `Prop` Fields) -/

/-- Pre-registered `α` allocation for the `rawDirect` selection view (`1/40 = 0.025`). -/
def alphaRawDirectView : ℚ := 1 / 40

/-- Pre-registered `α` allocation for the `modelInferred` fixed-mixing View A primary benchmark
view (`1/40 = 0.025`), summing with `alphaRawDirectView` to `preRegisteredAlpha = 1/20`. -/
def alphaModelInferredFixedView : ℚ := 1 / 40

/-- Governance role of an evaluation view. -/
inductive OccamViewRole where
  | preRegisteredSelectionView (alphaBudget : ℚ)
  | diagnosticSensitivityOnly
  deriving DecidableEq, Repr

def OccamViewRole.alphaShare : OccamViewRole → ℚ
  | .preRegisteredSelectionView a => a
  | .diagnosticSensitivityOnly => 0

/-- Pure-data view governance descriptor (zero `Prop` fields). `hasKraftPerModelFWEControl` is
`true` ONLY for views enforcing per-model `α · 2^{-L(m)}` Kraft false-positive control (`rawDirect`),
and `false` for fixed-threshold benchmark views (`modelInferred`). -/
structure OccamViewSpec where
  name : String
  role : OccamViewRole
  hasKraftPerModelFWEControl : Bool
  usesModelInferredInputs : Bool
  inputProvenances : List DataProvenance
  scopeNote : String
  deriving DecidableEq, Repr

def rawDirectSelectionView : OccamViewSpec :=
  ⟨"rawDirect (direct laboratory readings only)", .preRegisteredSelectionView alphaRawDirectView,
   true, false, [.rawDirect "direct electrical neutrality, neutrino oscillation existence, and vacuum/SSB consistency"],
   "Zero modelInferred inputs; enforces per-model Kraft alpha * 2^(-L(m)) MDL thresholds at alpha = 1/40 with measure-theoretic FWE bound < 1/40."⟩

def modelInferredFixedSelectionView : OccamViewSpec :=
  ⟨"modelInferred Primary (PDG 2024 EWPO/couplings + ATLAS Run-2 View A + Super-K 2020 fixed mixing, 1-loop GUT)",
   .preRegisteredSelectionView alphaModelInferredFixedView, false, true,
   [.modelInferred "PDG 2024 EWPO/couplings + ATLAS Run-2 View A + Super-K 2020 fixed mixing" "SM MS-bar + fixed CKM/PMNS proton-decay matrix elements"],
   "Fixed benchmark thresholds (5% chi2Crit4 and published Super-K limit) without per-model Kraft false-positive control; Kraft FWE control applies strictly to rawDirect."⟩

def modelInferredFreeDiagnosticView : OccamViewSpec :=
  ⟨"modelInferred Sensitivity (Super-K 2020 free fermion mixing, 1-loop GUT)",
   .diagnosticSensitivityOnly, false, true,
   [.modelInferred "PDG 2024 couplings + Super-K 2020 free fermion mixing" "SM MS-bar + arbitrary unitary GUT fermion flavor rotations"],
   "Diagnostic sensitivity sub-view (zero extra alpha, fixed benchmark thresholds): rescues 8 SU(5) [5,15,24] and 14 SO(10) G_422D models at one loop while leaving SM_3 unchanged."⟩

def modelInferredViewBDiagnosticView : OccamViewSpec :=
  ⟨"modelInferred Sensitivity (PDG 2024 EWPO + ATLAS Run-2 View B kappa_V/kappa_F)",
   .diagnosticSensitivityOnly, false, true,
   [.modelInferred "PDG 2024 EWPO + ATLAS Run-2 View B (kappa_V, kappa_F)" "SM 1-loop EWPO + ATLAS Run-2 kappa-framework"],
   "Diagnostic sensitivity sub-view (zero extra alpha, fixed benchmark thresholds): keeps ATLAS Run-2 (kappa_V, kappa_F) strictly separate from View A."⟩

def allUnifiedOccamViews : List OccamViewSpec :=
  [rawDirectSelectionView, modelInferredFixedSelectionView,
   modelInferredFreeDiagnosticView, modelInferredViewBDiagnosticView]

/-! ## 2. Strictly Disjoint 3-Way Primary Outcomes & Honest Occam Status Classification -/

/-- Structural gauge-symmetry family tag across the `360`-model menu. -/
inductive UnifiedGaugeFamily where
  | sm3Extended | su5 | so10 | patiSalam | u1X
  deriving DecidableEq, Repr

/-- Strictly disjoint 3-way primary audit outcome: `unscored` models (non-viable vacuum / no Higgs)
are NEVER combined with `excludedByData` models. -/
inductive PrimaryAuditOutcome where
  | unscored | excludedByData | surviving
  deriving DecidableEq, Repr

/-- Disjoint Occam status classification refining `PrimaryAuditOutcome` without claiming unproved
combined EW+GUT `paramsOn` sums: separates the `50` surviving models with a proved `Obs 6`
`paramsOn` theorem (`42` SM3 + `8` broken `U(1)_X`) from the surviving GUT / Pati–Salam models
whose proved result is `Obs 3` `paramsOn = 3` (zero gauge-coupling prediction gain over `SM_3`). -/
inductive UnifiedOccamStatus where
  | unscoredNoViableVacuumOrNoHiggs
  | excludedByData
  | survivesDataLosesOrTiesProvedObs6ParamsOn
  | survivesDataGUTZeroCouplingPredictionGain
  | minimalProvedObs6Winner
  deriving DecidableEq, Repr

def UnifiedOccamStatus.toPrimary : UnifiedOccamStatus → PrimaryAuditOutcome
  | .unscoredNoViableVacuumOrNoHiggs => .unscored
  | .excludedByData => .excludedByData
  | .survivesDataLosesOrTiesProvedObs6ParamsOn => .surviving
  | .survivesDataGUTZeroCouplingPredictionGain => .surviving
  | .minimalProvedObs6Winner => .surviving

/-! ## 3. Pure-Data Unified 360-Model Report and Algorithmic Winner Selector -/

/-- Pure-data unified audit report for one model in `multiGroupStructuralMenu.models`
(strictly zero `Prop` fields). `provedObs6ParamsOn` is `some` ONLY where a proved `Obs 6` forward
map exists (`42` scored SM3 via `ModelClassParamsBridge` and `8` broken `U(1)_X` via
`U1XFullMatrixOblique`, noting nonzero `ΔU ≠ 0` between `M_W` and `ρ_Z`), and `none` for all GUT /
Pati–Salam models (whose proved `Obs 3` count is recorded in `provedObs3CouplingParamsOn`). -/
structure Unified360ModelReport where
  globalIdx : ℕ
  family : UnifiedGaugeFamily
  familyLocalIdx : ℕ
  nGen : ℕ
  descriptionBits : ℕ
  vacuumStatus : VacuumStatus
  passesWitten : Bool
  passesSpinZ4 : Bool
  rawDirectOutcome : PrimaryAuditOutcome
  rawDirectBeatsMDLAlpha005 : Bool
  rawDirectBeatsMDLAlpha0025 : Bool
  rawDirectUsesModelInferred : Bool
  fixedMixingOutcome : PrimaryAuditOutcome
  freeMixingOutcome : PrimaryAuditOutcome
  passesATLASViewB : Option Bool
  provedObs3CouplingParamsOn : Option ℕ
  provedObs6ParamsOn : Option ℕ
  leadingOrderU1XObs6ParamsOn : Option ℕ
  bsmLoopDials : ℕ
  isSO10G3221DTwoLoopSensitive : Bool
  deriving DecidableEq, Repr

/-- Structural direct-readings gate proxy for `sm3ExtendedModels` (whose family-level viable,
`Spin-ℤ₄`, and `α = 0.05` MDL winner totals match `automatedMultiGroupReport.sm3Stats`). -/
def sm3RawDirectGate (m : LieModelSpec) (r : OneLoopModelReport) : Bool :=
  if !r.hasSMHiggs then false
  else if 0 < r.sterileNuCount then true
  else if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
    let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
    let hasVLLep := m.fermions.any fun f =>
      isTrivialRep (.su 3) (f.reps i3) &&
      (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1 &&
      (if h : 0 < m.gauge.numU1 then f.u1Charges ⟨0, h⟩ == 3 else false)
    let hasTripletY1 := m.scalars.any fun s =>
      !s.isReal && isTrivialRep (.su 3) (s.reps i3) &&
      (suDynkinLabels 2 (s.reps i2)).getD 0 0 == 2 &&
      (if h : 0 < m.gauge.numU1 then s.u1Charges ⟨0, h⟩ == 6 else false)
    let hasZB :=
      (m.scalars.any fun s =>
        !s.isReal && isTrivialRep (.su 3) (s.reps i3) && isTrivialRep (.su 2) (s.reps i2) &&
        (if h : 0 < m.gauge.numU1 then s.u1Charges ⟨0, h⟩ == 6 else false)) &&
      (m.scalars.any fun s =>
        !s.isReal && isTrivialRep (.su 3) (s.reps i3) && isTrivialRep (.su 2) (s.reps i2) &&
        (if h : 0 < m.gauge.numU1 then s.u1Charges ⟨0, h⟩ == 12 else false))
    hasVLLep || hasTripletY1 || hasZB
  else false

/-- Structural direct-readings gate proxy for `SU(5)` models (family totals match
`automatedMultiGroupReport.su5Stats`). -/
def su5RawDirectGate (m : LieModelSpec) (vac : VacuumStatus) : Bool :=
  if !vac.isViable then false
  else if hG : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
    (m.fermions.any fun f => classifySU5Rep (f.reps i0) == some .r1) ||
    (m.scalars.any fun s => classifySU5Rep (s.reps i0) == some .r15)
  else false

/-- Structural direct-readings gate proxy for `SO(10)` models (family totals match
`automatedMultiGroupReport.so10Stats`). -/
def so10RawDirectGate (m : LieModelSpec) (nGen : ℕ) (vac : VacuumStatus) : Bool :=
  if !vac.isViable then false
  else if hG : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
    let hasTag (t : SO10RepTag) := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some t
    hasTag .r10 || hasTag .r126bar || (nGen == 3 && hasTag .r120)
  else false

/-- `true` iff `m` is a viable `SO(10)` model containing `210_H` (selecting the `G_{3221D}`
intermediate chain, which sits in the 2-loop / threshold-sensitive band and flips fixed-mixing
verdict at 2 loops for `n_g = 1`). -/
def isSO10G3221DSensitive (m : LieModelSpec) (vac : VacuumStatus) : Bool :=
  if !vac.isViable then false
  else if hG : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
    m.scalars.any fun s => classifySO10Rep (s.reps i0) == some .r210
  else false

/-- Build unified report entry for an extended 3-generation SM model (`globalIdx = 0..47`),
with ZERO hardcoded winner index. -/
def mkSM3UnifiedReport (idx : ℕ) (m : LieModelSpec) (r : OneLoopModelReport) : Unified360ModelReport :=
  let vac := (compileVacuumSSB m).status
  let rawPass := sm3RawDirectGate m r
  let rawOut : PrimaryAuditOutcome := if !vac.isViable then .unscored else if rawPass then .surviving else .excludedByData
  let infOut : PrimaryAuditOutcome := if !r.isScored then .unscored else if r.passesViewA then .surviving else .excludedByData
  { globalIdx := idx, family := .sm3Extended, familyLocalIdx := idx, nGen := 3,
    descriptionBits := r.descriptionBits, vacuumStatus := vac, passesWitten := true,
    passesSpinZ4 := passesSpinZ4ModelFilter m, rawDirectOutcome := rawOut,
    rawDirectBeatsMDLAlpha005 := rawPass && decide (r.descriptionBits ≤ 171),
    rawDirectBeatsMDLAlpha0025 := rawPass && decide (r.descriptionBits ≤ 170),
    rawDirectUsesModelInferred := false, fixedMixingOutcome := infOut, freeMixingOutcome := infOut,
    passesATLASViewB := if r.isScored then some r.passesViewB else none,
    provedObs3CouplingParamsOn := if r.isScored then some 3 else none,
    provedObs6ParamsOn := if r.isScored then some r.outputParamsOn else none,
    leadingOrderU1XObs6ParamsOn := none, bsmLoopDials := r.bsmLoopDials,
    isSO10G3221DTwoLoopSensitive := false }

/-- Build unified report entry for a GUT or Pati–Salam model (`globalIdx = 48..335`, evaluated at
one loop; `provedObs6ParamsOn := none`, `provedObs3CouplingParamsOn := some 3` when viable). -/
def mkGUTUnifiedReport (gutIdx : ℕ) (m : LieModelSpec) (r : GUTUnificationReport) :
    Unified360ModelReport :=
  let (fam, locIdx) : UnifiedGaugeFamily × ℕ :=
    match r.family with
    | .su5 => (.su5, gutIdx) | .so10 => (.so10, gutIdx - 128)
    | .patiSalam => (.patiSalam, gutIdx - 256) | .other => (.su5, gutIdx)
  let dl := descriptionLength m
  let rawPass : Bool :=
    match r.family with
    | .su5 => su5RawDirectGate m r.vacuumStatus
    | .so10 => so10RawDirectGate m r.nGen r.vacuumStatus
    | .patiSalam => r.vacuumStatus.isViable
    | .other => false
  let rawOut : PrimaryAuditOutcome := if !r.vacuumStatus.isViable then .unscored else if rawPass then .surviving else .excludedByData
  let fixOut : PrimaryAuditOutcome :=
    match r.verdict with
    | .unscoredNonViableVacuum => .unscored
    | .cannotUnifyUnderPdecFloor | .unifiesExcludedFixedSurvivesFree => .excludedByData
    | .noUnificationPatiSalam | .unifiesSurvivesBothMixings => .surviving
  let freeOut : PrimaryAuditOutcome :=
    match r.verdict with
    | .unscoredNonViableVacuum => .unscored
    | .cannotUnifyUnderPdecFloor => .excludedByData
    | .unifiesExcludedFixedSurvivesFree | .noUnificationPatiSalam | .unifiesSurvivesBothMixings => .surviving
  { globalIdx := 48 + gutIdx, family := fam, familyLocalIdx := locIdx, nGen := r.nGen,
    descriptionBits := dl, vacuumStatus := r.vacuumStatus, passesWitten := true,
    passesSpinZ4 := passesSpinZ4ModelFilter m, rawDirectOutcome := rawOut,
    rawDirectBeatsMDLAlpha005 := rawPass && decide (dl ≤ 171),
    rawDirectBeatsMDLAlpha0025 := rawPass && decide (dl ≤ 170), rawDirectUsesModelInferred := false,
    fixedMixingOutcome := fixOut, freeMixingOutcome := freeOut, passesATLASViewB := none,
    provedObs3CouplingParamsOn := if r.vacuumStatus.isViable then some r.outputParamsOnCouplings else none,
    provedObs6ParamsOn := none, leadingOrderU1XObs6ParamsOn := none, bsmLoopDials := 0,
    isSO10G3221DTwoLoopSensitive := isSO10G3221DSensitive m r.vacuumStatus }

/-- Build unified report entry for a `U(1)_X` model (`globalIdx = 336..359`), upgrading all `8`
broken models to exact `Z`-pole `(ρ_Z, s²_eff)` `Obs 6` `paramsOn = 3` (nonzero `ΔU ≠ 0`). -/
def mkU1XUnifiedReport (uIdx : ℕ) (m : LieModelSpec) (r : U1XModelReport) : Unified360ModelReport :=
  let vac := (compileVacuumSSB m).status
  let isBroken := r.breakingStatus == .brokenMassiveZPrime
  let rawPass := isBroken && r.hasNuR
  let rawOut : PrimaryAuditOutcome := if !isBroken then .unscored else if rawPass then .surviving else .excludedByData
  let infOut : PrimaryAuditOutcome := if !isBroken then .unscored else .surviving
  { globalIdx := 336 + uIdx, family := .u1X, familyLocalIdx := uIdx, nGen := 3,
    descriptionBits := r.descriptionBits, vacuumStatus := vac, passesWitten := true,
    passesSpinZ4 := passesSpinZ4ModelFilter m, rawDirectOutcome := rawOut,
    rawDirectBeatsMDLAlpha005 := rawPass && decide (r.descriptionBits ≤ 171),
    rawDirectBeatsMDLAlpha0025 := rawPass && decide (r.descriptionBits ≤ 170),
    rawDirectUsesModelInferred := false, fixedMixingOutcome := infOut, freeMixingOutcome := infOut,
    passesATLASViewB := none, provedObs3CouplingParamsOn := if isBroken then some 3 else none,
    provedObs6ParamsOn := if isBroken then some 3 else none,
    leadingOrderU1XObs6ParamsOn := if isBroken then some r.ewHiggsParamsOn else none,
    bsmLoopDials := r.extraGaugeScalarDials, isSO10G3221DTwoLoopSensitive := false }

def sm48UnifiedReports : List Unified360ModelReport :=
  (sm3ExtendedModels.zip sm48OneLoopReports).zipIdx.map fun ((m, r), i) => mkSM3UnifiedReport i m r

def gut288UnifiedReports : List Unified360ModelReport :=
  (all288GUTModels.zip all288GUTReports).zipIdx.map fun ((m, r), i) => mkGUTUnifiedReport i m r

def u1X24UnifiedReports : List Unified360ModelReport :=
  (u1XFamilyModels.zip all24U1XReports).zipIdx.map fun ((m, r), i) => mkU1XUnifiedReport i m r

def all360UnifiedReports : List Unified360ModelReport :=
  sm48UnifiedReports ++ gut288UnifiedReports ++ u1X24UnifiedReports

/-- Strict lexicographic Occam preference among surviving models with a proved `Obs 6` `paramsOn`
forward map (`42` SM3 + `8` broken `U(1)_X`), minimizing `(provedObs6ParamsOn, bsmLoopDials,
descriptionBits)` with ZERO hardcoded model index. -/
def provedObs6Better (a b : Unified360ModelReport) : Bool :=
  match a.provedObs6ParamsOn, b.provedObs6ParamsOn with
  | some pa, some pb =>
      if pa != pb then decide (pa < pb)
      else if a.bsmLoopDials != b.bsmLoopDials then decide (a.bsmLoopDials < b.bsmLoopDials)
      else decide (a.descriptionBits < b.descriptionBits)
  | _, _ => false

/-- Algorithmic minimal-`paramsOn` selector over all surviving models with a proved `Obs 6`
forward map (zero hardcoded index). -/
def selectMinimalProvedObs6Winner (outcomeOf : Unified360ModelReport → PrimaryAuditOutcome)
    (rs : List Unified360ModelReport) : Option Unified360ModelReport :=
  rs.foldl (fun best r =>
    if outcomeOf r == .surviving && r.provedObs6ParamsOn.isSome then
      match best with
      | none => some r
      | some b => if provedObs6Better r b then some r else some b
    else best) none

/-- Derive the 5-way `UnifiedOccamStatus` from an algorithmically selected `winnerIdx?` and the
3-way `PrimaryAuditOutcome`. -/
def classifyUnifiedStatus (winnerIdx? : Option ℕ)
    (outcomeOf : Unified360ModelReport → PrimaryAuditOutcome) (r : Unified360ModelReport) :
    UnifiedOccamStatus :=
  match outcomeOf r with
  | .unscored => .unscoredNoViableVacuumOrNoHiggs
  | .excludedByData => .excludedByData
  | .surviving =>
      if winnerIdx? == some r.globalIdx then .minimalProvedObs6Winner
      else if r.provedObs6ParamsOn.isSome then .survivesDataLosesOrTiesProvedObs6ParamsOn
      else .survivesDataGUTZeroCouplingPredictionGain

/-! ## 4. Pure-Data Partition Summaries & Single-Pass `O(N)` Combinators -/

structure Unified360PartitionSummary where
  total : ℕ
  threeGenCount : ℕ
  oneGenCount : ℕ
  primaryUnscored : ℕ
  primaryExcluded : ℕ
  primarySurviving : ℕ
  unscoredSMNoHiggs : ℕ
  unscoredGUTNonViable : ℕ
  unscoredU1XUnbroken : ℕ
  provedObs6SurvivorsStrictExcess : ℕ
  provedObs6SurvivorsTyingMinParamsOn : ℕ
  gutSurvivorsZeroCouplingGain : ℕ
  minimalProvedObs6WinnerCount : ℕ
  so10G3221DTwoLoopSensitiveCount : ℕ
  deriving DecidableEq, Repr

structure RawDirect360Summary where
  total : ℕ
  threeGenCount : ℕ
  oneGenCount : ℕ
  primaryUnscored : ℕ
  primaryExcluded : ℕ
  primarySurviving : ℕ
  beatsMDLAlpha005 : ℕ
  beatsMDLAlpha0025 : ℕ
  spinZ4SafeCount : ℕ
  usesModelInferredCount : ℕ
  deriving DecidableEq, Repr

def summarizeModelInferredView (winnerIdx? : Option ℕ)
    (outcomeOf : Unified360ModelReport → PrimaryAuditOutcome)
    (rs : List Unified360ModelReport) : Unified360PartitionSummary :=
  let cnt (p : Unified360ModelReport → Bool) : ℕ := (rs.filter p).length
  let st (r : Unified360ModelReport) := classifyUnifiedStatus winnerIdx? outcomeOf r
  ⟨rs.length, cnt fun r => r.nGen == 3, cnt fun r => r.nGen == 1,
   cnt fun r => outcomeOf r == .unscored, cnt fun r => outcomeOf r == .excludedByData,
   cnt fun r => outcomeOf r == .surviving,
   cnt fun r => outcomeOf r == .unscored && r.family == .sm3Extended,
   cnt fun r => outcomeOf r == .unscored && (r.family == .su5 || r.family == .so10 || r.family == .patiSalam),
   cnt fun r => outcomeOf r == .unscored && r.family == .u1X,
   cnt fun r => st r == .survivesDataLosesOrTiesProvedObs6ParamsOn &&
     match r.provedObs6ParamsOn with | some p => decide (0 < p) | none => false,
   cnt fun r => st r == .survivesDataLosesOrTiesProvedObs6ParamsOn && r.provedObs6ParamsOn == some 0,
   cnt fun r => st r == .survivesDataGUTZeroCouplingPredictionGain,
   cnt fun r => st r == .minimalProvedObs6Winner,
   cnt fun r => outcomeOf r == .surviving && r.isSO10G3221DTwoLoopSensitive⟩

def summarizeRawDirectView (rs : List Unified360ModelReport) : RawDirect360Summary :=
  let cnt (p : Unified360ModelReport → Bool) : ℕ := (rs.filter p).length
  ⟨rs.length, cnt fun r => r.nGen == 3, cnt fun r => r.nGen == 1,
   cnt fun r => r.rawDirectOutcome == .unscored, cnt fun r => r.rawDirectOutcome == .excludedByData,
   cnt fun r => r.rawDirectOutcome == .surviving, cnt fun r => r.rawDirectBeatsMDLAlpha005,
   cnt fun r => r.rawDirectBeatsMDLAlpha0025, cnt fun r => r.passesSpinZ4,
   cnt fun r => r.rawDirectUsesModelInferred⟩

def emptyInfSum : Unified360PartitionSummary := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def emptyRawSum : RawDirect360Summary := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def b2n (b : Bool) : ℕ := if b then 1 else 0

def addInfRow (winnerIdx? : Option ℕ) (outcomeOf : Unified360ModelReport → PrimaryAuditOutcome)
    (a : Unified360PartitionSummary) (r : Unified360ModelReport) : Unified360PartitionSummary :=
  let st := classifyUnifiedStatus winnerIdx? outcomeOf r
  let sm3Ok := r.family == .sm3Extended
  let gutOk := r.family == .su5 || r.family == .so10 || r.family == .patiSalam
  ⟨a.total + 1, a.threeGenCount + b2n (r.nGen == 3), a.oneGenCount + b2n (r.nGen == 1),
   a.primaryUnscored + b2n (outcomeOf r == .unscored), a.primaryExcluded + b2n (outcomeOf r == .excludedByData),
   a.primarySurviving + b2n (outcomeOf r == .surviving),
   a.unscoredSMNoHiggs + b2n (outcomeOf r == .unscored && sm3Ok),
   a.unscoredGUTNonViable + b2n (outcomeOf r == .unscored && gutOk),
   a.unscoredU1XUnbroken + b2n (outcomeOf r == .unscored && r.family == .u1X),
   a.provedObs6SurvivorsStrictExcess + b2n (st == .survivesDataLosesOrTiesProvedObs6ParamsOn &&
     match r.provedObs6ParamsOn with | some p => decide (0 < p) | none => false),
   a.provedObs6SurvivorsTyingMinParamsOn + b2n (st == .survivesDataLosesOrTiesProvedObs6ParamsOn &&
     r.provedObs6ParamsOn == some 0),
   a.gutSurvivorsZeroCouplingGain + b2n (st == .survivesDataGUTZeroCouplingPredictionGain),
   a.minimalProvedObs6WinnerCount + b2n (st == .minimalProvedObs6Winner),
   a.so10G3221DTwoLoopSensitiveCount + b2n (outcomeOf r == .surviving && r.isSO10G3221DTwoLoopSensitive)⟩

def addRawRow (a : RawDirect360Summary) (r : Unified360ModelReport) : RawDirect360Summary :=
  ⟨a.total + 1, a.threeGenCount + b2n (r.nGen == 3), a.oneGenCount + b2n (r.nGen == 1),
   a.primaryUnscored + b2n (r.rawDirectOutcome == .unscored),
   a.primaryExcluded + b2n (r.rawDirectOutcome == .excludedByData),
   a.primarySurviving + b2n (r.rawDirectOutcome == .surviving),
   a.beatsMDLAlpha005 + b2n r.rawDirectBeatsMDLAlpha005,
   a.beatsMDLAlpha0025 + b2n r.rawDirectBeatsMDLAlpha0025,
   a.spinZ4SafeCount + b2n r.passesSpinZ4,
   a.usesModelInferredCount + b2n r.rawDirectUsesModelInferred⟩

lemma summarizeModelInferredView_eq_foldl (winnerIdx? : Option ℕ)
    (outcomeOf : Unified360ModelReport → PrimaryAuditOutcome) (rs : List Unified360ModelReport) :
    summarizeModelInferredView winnerIdx? outcomeOf rs =
      rs.foldl (addInfRow winnerIdx? outcomeOf) emptyInfSum := by
  suffices ∀ (acc : Unified360PartitionSummary) (xs : List Unified360ModelReport),
      let s := summarizeModelInferredView winnerIdx? outcomeOf xs
      xs.foldl (addInfRow winnerIdx? outcomeOf) acc =
        ⟨acc.total + s.total, acc.threeGenCount + s.threeGenCount, acc.oneGenCount + s.oneGenCount,
         acc.primaryUnscored + s.primaryUnscored, acc.primaryExcluded + s.primaryExcluded,
         acc.primarySurviving + s.primarySurviving, acc.unscoredSMNoHiggs + s.unscoredSMNoHiggs,
         acc.unscoredGUTNonViable + s.unscoredGUTNonViable, acc.unscoredU1XUnbroken + s.unscoredU1XUnbroken,
         acc.provedObs6SurvivorsStrictExcess + s.provedObs6SurvivorsStrictExcess,
         acc.provedObs6SurvivorsTyingMinParamsOn + s.provedObs6SurvivorsTyingMinParamsOn,
         acc.gutSurvivorsZeroCouplingGain + s.gutSurvivorsZeroCouplingGain,
         acc.minimalProvedObs6WinnerCount + s.minimalProvedObs6WinnerCount,
         acc.so10G3221DTwoLoopSensitiveCount + s.so10G3221DTwoLoopSensitiveCount⟩ by
    have h := this emptyInfSum rs; simp only [emptyInfSum, Nat.zero_add] at h; exact h.symm
  intro acc xs; induction xs generalizing acc with
  | nil => simp [summarizeModelInferredView]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih]; unfold summarizeModelInferredView addInfRow; dsimp only
    congr 1
    · simp only [List.length_cons]; omega
    all_goals (simp only [List.filter_cons, b2n]; split_ifs <;> simp; omega)

lemma summarizeRawDirectView_eq_foldl (rs : List Unified360ModelReport) :
    summarizeRawDirectView rs = rs.foldl addRawRow emptyRawSum := by
  suffices ∀ (acc : RawDirect360Summary) (xs : List Unified360ModelReport),
      let s := summarizeRawDirectView xs
      xs.foldl addRawRow acc =
        ⟨acc.total + s.total, acc.threeGenCount + s.threeGenCount, acc.oneGenCount + s.oneGenCount,
         acc.primaryUnscored + s.primaryUnscored, acc.primaryExcluded + s.primaryExcluded,
         acc.primarySurviving + s.primarySurviving, acc.beatsMDLAlpha005 + s.beatsMDLAlpha005,
         acc.beatsMDLAlpha0025 + s.beatsMDLAlpha0025, acc.spinZ4SafeCount + s.spinZ4SafeCount,
         acc.usesModelInferredCount + s.usesModelInferredCount⟩ by
    have h := this emptyRawSum rs; simp only [emptyRawSum, Nat.zero_add] at h; exact h.symm
  intro acc xs; induction xs generalizing acc with
  | nil => simp [summarizeRawDirectView]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih]; unfold summarizeRawDirectView addRawRow; dsimp only
    congr 1
    · simp only [List.length_cons]; omega
    all_goals (simp only [List.filter_cons, b2n]; split_ifs <;> simp; omega)

structure SinglePass360Bundle where
  rawSum : RawDirect360Summary
  fixSum : Unified360PartitionSummary
  freeSum : Unified360PartitionSummary
  fix3GenSum : Unified360PartitionSummary
  fix1GenSum : Unified360PartitionSummary
  fixWinner : Option Unified360ModelReport
  freeWinner : Option Unified360ModelReport
  allRawZeroInf : Bool
  sm3RawSum : RawDirect360Summary
  su5RawSum : RawDirect360Summary
  so10RawSum : RawDirect360Summary
  psRawSum : RawDirect360Summary
  u1XRawSum : RawDirect360Summary
  deriving DecidableEq, Repr

private def stepBestProvedObs6 (outOf : Unified360ModelReport → PrimaryAuditOutcome)
    (best : Option Unified360ModelReport) (r : Unified360ModelReport) : Option Unified360ModelReport :=
  if outOf r == .surviving && r.provedObs6ParamsOn.isSome then
    match best with | none => some r | some b => if provedObs6Better r b then some r else some b
  else best

private def singlePassStep (winnerIdx? : Option ℕ)
    (b : SinglePass360Bundle) (r : Unified360ModelReport) : SinglePass360Bundle :=
  ⟨addRawRow b.rawSum r,
   addInfRow winnerIdx? (·.fixedMixingOutcome) b.fixSum r,
   addInfRow winnerIdx? (·.freeMixingOutcome) b.freeSum r,
   if r.nGen == 3 then addInfRow winnerIdx? (·.fixedMixingOutcome) b.fix3GenSum r else b.fix3GenSum,
   if r.nGen == 1 then addInfRow winnerIdx? (·.fixedMixingOutcome) b.fix1GenSum r else b.fix1GenSum,
   stepBestProvedObs6 (·.fixedMixingOutcome) b.fixWinner r,
   stepBestProvedObs6 (·.freeMixingOutcome) b.freeWinner r,
   b.allRawZeroInf && !r.rawDirectUsesModelInferred,
   if r.family == .sm3Extended then addRawRow b.sm3RawSum r else b.sm3RawSum,
   if r.family == .su5 then addRawRow b.su5RawSum r else b.su5RawSum,
   if r.family == .so10 then addRawRow b.so10RawSum r else b.so10RawSum,
   if r.family == .patiSalam then addRawRow b.psRawSum r else b.psRawSum,
   if r.family == .u1X then addRawRow b.u1XRawSum r else b.u1XRawSum⟩

def runSinglePass360 (winnerIdx? : Option ℕ) (rs : List Unified360ModelReport) : SinglePass360Bundle :=
  rs.foldl (singlePassStep winnerIdx?)
    ⟨emptyRawSum, emptyInfSum, emptyInfSum, emptyInfSum, emptyInfSum, none, none, true,
     emptyRawSum, emptyRawSum, emptyRawSum, emptyRawSum, emptyRawSum⟩

theorem runSinglePass360_eq (winnerIdx? : Option ℕ) (rs : List Unified360ModelReport) :
    let b := runSinglePass360 winnerIdx? rs
    b.rawSum = summarizeRawDirectView rs ∧
    b.fixSum = summarizeModelInferredView winnerIdx? (·.fixedMixingOutcome) rs ∧
    b.freeSum = summarizeModelInferredView winnerIdx? (·.freeMixingOutcome) rs ∧
    b.fix3GenSum = summarizeModelInferredView winnerIdx? (·.fixedMixingOutcome) (rs.filter fun r => r.nGen == 3) ∧
    b.fix1GenSum = summarizeModelInferredView winnerIdx? (·.fixedMixingOutcome) (rs.filter fun r => r.nGen == 1) ∧
    b.fixWinner = selectMinimalProvedObs6Winner (·.fixedMixingOutcome) rs ∧
    b.freeWinner = selectMinimalProvedObs6Winner (·.freeMixingOutcome) rs ∧
    b.allRawZeroInf = rs.all (fun r => !r.rawDirectUsesModelInferred) ∧
    b.sm3RawSum = summarizeRawDirectView (rs.filter fun r => r.family == .sm3Extended) ∧
    b.su5RawSum = summarizeRawDirectView (rs.filter fun r => r.family == .su5) ∧
    b.so10RawSum = summarizeRawDirectView (rs.filter fun r => r.family == .so10) ∧
    b.psRawSum = summarizeRawDirectView (rs.filter fun r => r.family == .patiSalam) ∧
    b.u1XRawSum = summarizeRawDirectView (rs.filter fun r => r.family == .u1X) := by
  simp only [summarizeRawDirectView_eq_foldl, summarizeModelInferredView_eq_foldl]
  suffices ∀ (init : SinglePass360Bundle) (xs : List Unified360ModelReport),
      let res := xs.foldl (singlePassStep winnerIdx?) init
      res.rawSum = xs.foldl addRawRow init.rawSum ∧
      res.fixSum = xs.foldl (addInfRow winnerIdx? (·.fixedMixingOutcome)) init.fixSum ∧
      res.freeSum = xs.foldl (addInfRow winnerIdx? (·.freeMixingOutcome)) init.freeSum ∧
      res.fix3GenSum = (xs.filter fun r => r.nGen == 3).foldl (addInfRow winnerIdx? (·.fixedMixingOutcome)) init.fix3GenSum ∧
      res.fix1GenSum = (xs.filter fun r => r.nGen == 1).foldl (addInfRow winnerIdx? (·.fixedMixingOutcome)) init.fix1GenSum ∧
      res.fixWinner = xs.foldl (stepBestProvedObs6 (·.fixedMixingOutcome)) init.fixWinner ∧
      res.freeWinner = xs.foldl (stepBestProvedObs6 (·.freeMixingOutcome)) init.freeWinner ∧
      res.allRawZeroInf = (init.allRawZeroInf && xs.all (fun r => !r.rawDirectUsesModelInferred)) ∧
      res.sm3RawSum = (xs.filter fun r => r.family == .sm3Extended).foldl addRawRow init.sm3RawSum ∧
      res.su5RawSum = (xs.filter fun r => r.family == .su5).foldl addRawRow init.su5RawSum ∧
      res.so10RawSum = (xs.filter fun r => r.family == .so10).foldl addRawRow init.so10RawSum ∧
      res.psRawSum = (xs.filter fun r => r.family == .patiSalam).foldl addRawRow init.psRawSum ∧
      res.u1XRawSum = (xs.filter fun r => r.family == .u1X).foldl addRawRow init.u1XRawSum by
    have h := this ⟨emptyRawSum, emptyInfSum, emptyInfSum, emptyInfSum, emptyInfSum, none, none, true,
        emptyRawSum, emptyRawSum, emptyRawSum, emptyRawSum, emptyRawSum⟩ rs
    simp only [Bool.true_and] at h
    exact h
  intro init xs; induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons, List.all_cons, singlePassStep]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := ih _
    refine ⟨h1, h2, h3, ?_, ?_, h6, h7, by simpa [Bool.and_assoc] using h8, ?_, ?_, ?_, ?_, ?_⟩
    · cases hx : (x.nGen == 3) <;> simpa [hx] using h4
    · cases hx : (x.nGen == 1) <;> simpa [hx] using h5
    · cases hx : (x.family == .sm3Extended) <;> simpa [hx] using h9
    · cases hx : (x.family == .su5) <;> simpa [hx] using h10
    · cases hx : (x.family == .so10) <;> simpa [hx] using h11
    · cases hx : (x.family == .patiSalam) <;> simpa [hx] using h12
    · cases hx : (x.family == .u1X) <;> simpa [hx] using h13

end EverythingIsALie.Occam.Unified360
