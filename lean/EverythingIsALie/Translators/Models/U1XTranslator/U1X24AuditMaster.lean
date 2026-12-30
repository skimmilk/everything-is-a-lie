/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.U1XTranslator.U1XBoundsAndParams
import EverythingIsALie.Translators.Models.OneLoopEWTranslator.SM48OneLoopRun
import EverythingIsALie.Translators.Models.GUTThresholdUnification.GUT288AuditMaster

/-!
# Algorithmic 24-Model `U(1)_X` Audit Master and 360/360 `multiGroupStructuralMenu` Coverage

Compiles a pure-data audit report (`U1XModelReport`, strictly zero `Prop` fields) algorithmically
from every `LieModelSpec` in `MultiGroupOccamMenu.u1XFamilyModels` (`24` models = `8` anomaly-free
fermion charge assignments × `3` scalar sectors `[.higgs]`, `[.higgs, .breaker]`, `[.higgs, .higgs]`),
proves exact partition counts, links EVERY report field (including unbroken `[.higgs]` vs.
`[.higgs, .higgs]` 2HDM `paramsOn` counts, `extraGaugeScalarDials`, `lepIIScaledSqGeV2 : Option ℚ`,
`ewpoDeltaTScaleGeV : Option ℚ`, and `tridentScaleGeV : Option ℚ`) directly to the proved theorems,
and establishes complete `360 / 360` post-tree-level coverage of `multiGroupStructuralMenu`:

1. **Exact 24-Model Breaking & Mixing Partition (`u1x_24_partition_counts`):**
   - `16` `unbrokenExtraU1` (`8` `[.higgs]` with SM `ewHiggsParamsOn = 0, extraGaugeScalarDials = 2`
     + `8` `[.higgs, .higgs]` with 2HDM `ewHiggsParamsOn = 2, extraGaugeScalarDials = 4`):
     `rank(M²) ≤ 1`, leaving a massless extra neutral gauge boson alongside the photon (`none` for
     heavy-`Z'` LEP-II / EWPO / trident bounds);
   - `8` `brokenMassiveZPrime` (`[.higgs, .breaker]`): exact `rank(M²) = 2` (unique photon +
     massive `Z, Z'`), splitting into `5` models with strict tree-level `Z - Z'` mixing
     (`q_H ≠ 0`, leading-order `ewHiggsParamsOn = 3`, forcing `M_{Z'} / (|q_H| g_X) > 8.0 TeV` at `ε = 0` under
     PDG 2024 `|ΔT| ≤ 0.12`, `U = 0`, `S` free) and `3` models with zero tree-level mass mixing
     (`q_H = 0`, leading-order `ewHiggsParamsOn = 2` [higher-order full-matrix corrections raise to `3`]:
     `1` pure `B − L` + `2` leptophilic `L_μ − L_τ`).
2. **Exact 1-Loop Kinetic-Mixing & Fermion-Coupling Partition:**
   - `6` zero-UV (`L_μ − L_τ`), `3` `SO(10)` (`b_{YX}^{ferm} = 0, b_{YX}^{scal} ≠ 0`),
     `3` pure `B − L` (`b_{YX}^{ferm} = 24, b_{YX}^{scal} = 0`), `12` general `b ≠ 0`;
   - `18` universal hadro/leptophilic (`c_u, c_d, c_e > 0`; `6` broken models carry `some` rescaled
     LEP-II `6.9 TeV` contact scale, exact when `|q_{e_L}| = |q_{e_R}|`) vs. `6` leptophilic
     `L_μ − L_τ` (`c_u = c_d = c_e = 0, c_μ = c_τ = 1`; `2` broken models carry `some 530 GeV`
     trident bound).
3. **Complete Field-by-Field Consistency (`u1x_24_reports_consistent_with_formulas`):**
   bridges every report field on all `24` models (broken AND unbroken) to the proved theorems.
4. **Complete `360 / 360` Post-Tree-Level Coverage (`multiGroup_360_post_tree_level_coverage`):**
   `48` SM-3gen + `288` GUT/Pati–Salam + `24` `U(1)_X` = `360` (`multiGroupStructuralMenu.models`).
-/

open Filter Topology
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators.OneLoopEW
open EverythingIsALie.Translators.GUTThresholdUnification

namespace EverythingIsALie.Translators.U1X
open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie

/-! ## 1. Pure-Data 24-Model `U(1)_X` Audit Report Schema (Strictly Zero `Prop` Fields) -/

/-- Neutral gauge symmetry-breaking status derived from the scalar sector's `(T_3, Y, q_X)` rank. -/
inductive U1XBreakingStatus where
  | unbrokenExtraU1
  | brokenMassiveZPrime
  deriving DecidableEq, Repr

/-- Tree-level fermion coupling class distinguishing universal models from leptophilic `L_μ − L_τ`. -/
inductive U1XCouplingClass where
  | universalHadroLeptophilic
  | leptophilicLMuMinusLTau
  deriving DecidableEq, Repr

/-- Pure-data phenomenological audit verdict separating unbroken extra-`U(1)` models from broken
massive-`Z'` models with or without tree-level `Z - Z'` mixing. -/
inductive U1XAuditVerdict where
  | unbrokenExtraU1DecoupledOrExcluded
  | brokenMassiveZPrimeTreeMixing
  | brokenMassiveZPrimeZeroTreeMixing
  deriving DecidableEq, Repr

/-- Pure-data audit report compiled algorithmically from any `smBmLGroup` `LieModelSpec`
(strictly zero `Prop` fields). `lepIIScaledSqGeV2` is `Option ℚ`: `some (c_e · 6900²)` ONLY for
broken universal models (`c_e > 0`, rescaled by RMS electron charge `√c_e`, an approximation exact
only when `|q_{e_L}| = |q_{e_R}|`), and `none` for all unbroken models (massless extra gauge boson)
and leptophilic `L_μ − L_τ` models (`c_e = 0`). -/
structure U1XModelReport where
  modelIdx : ℕ
  descriptionBits : ℕ
  scalarCount : ℕ
  hasBreaker : Bool
  hasNuR : Bool
  higgsQX : ℚ
  breakerQX : Option ℚ
  neutralMassRank : ℕ
  breakingStatus : U1XBreakingStatus
  hasTreeLevelZZPrimeMixing : Bool
  betaYXFerm : ℚ
  betaYXScal : ℚ
  betaYXTotal : ℚ
  hasUVKineticMixing : Bool
  couplingClass : U1XCouplingClass
  reducedWidthU : ℚ
  reducedWidthD : ℚ
  reducedWidthE : ℚ
  reducedWidthMu : ℚ
  reducedWidthTau : ℚ
  reducedWidthTotal : ℚ
  lepIIScaledSqGeV2 : Option ℚ
  ewpoDeltaTScaleGeV : Option ℚ
  tridentScaleGeV : Option ℚ
  extraGaugeScalarDials : ℕ
  ewHiggsParamsOn : ℕ
  verdict : U1XAuditVerdict
  boundsProvenance : DataProvenance
  scopeNote : String
  deriving DecidableEq, Repr

/-- Explicit provenance and scope note carried on every `U1XModelReport`. -/
def u1XAuditScopeNote : String :=
  ".modelInferred bounds (LEP-II B-L 6.9 TeV [arXiv:1408.6845 eq. (16)], RMS sqrt(c_e) rescaling " ++
  "exact only when |q_(e_L)| = |q_(e_R)| and applied only to broken universal models; LHC Run-2 " ++
  "dilepton; PDG 2024 EWPO |Delta T| <= 0.12 [U = 0, S free], 8 TeV scale at eps = 0; CCFR/CHARM-II " ++
  "trident 530 GeV); unbrokenExtraU1 models are excluded for nonzero g_X by fifth-force/LEP/N_eff " ++
  "or reduce to decoupled free U(1)_X + SM (paramsOn = 0) / 2HDM (paramsOn = 2) as g_X -> 0"

/-- Algorithmic pure-data auditor for a `smBmLGroup` `LieModelSpec` (zero model-name matching). -/
def auditU1XModelWithProof (idx : ℕ) (m : LieModelSpec) (hG : m.gauge = smBmLGroup) :
    U1XModelReport :=
  let ferms : List (ChiralMultiplet smBmLGroup) := hG ▸ m.fermions
  let scals : List (ScalarMultipletSpec smBmLGroup 0) :=
    m.scalars.map fun s => ⟨s.isReal, hG ▸ s.reps, hG ▸ s.u1Charges, Fin.elim0⟩
  let higgsList := scals.filter fun s => s.reps 1 == hwSUFund && s.u1Charges 0 == 3
  let breakerList := scals.filter fun s => s.reps 1 == hwTrivial && s.u1Charges 0 == 0 && s.u1Charges 1 != 0
  let hasBreaker := !breakerList.isEmpty
  let isTwoHiggs := !hasBreaker && higgsList.length == 2
  let qH : ℚ := match higgsList.head? with | some h => scalarQX h | none => 0
  let qP? : Option ℚ := breakerList.head?.map scalarQX
  let bF := u1XBetaYXFerm ferms
  let bS := u1XBetaYXScal scals
  let bT := bF + bS
  let ct := extractFermionCouplings ferms
  let isLepto := ct.u.reducedWidth == 0 && ct.d.reducedWidth == 0 && ct.e.reducedWidth == 0
  let cClass : U1XCouplingClass :=
    if isLepto then .leptophilicLMuMinusLTau else .universalHadroLeptophilic
  let bStatus : U1XBreakingStatus :=
    if hasBreaker then .brokenMassiveZPrime else .unbrokenExtraU1
  let treeMix := hasBreaker && (qH != 0)
  let ewParams : ℕ :=
    if hasBreaker then (if qH != 0 then 3 else 2) else (if isTwoHiggs then 2 else 0)
  let extraDials : ℕ := if hasBreaker then 4 else (if isTwoHiggs then 4 else 2)
  let ewpoScale : Option ℚ := if treeMix then some 8000 else none
  let tridentScale : Option ℚ := if hasBreaker && isLepto then some tridentLMuMinusLTauScaleGeV else none
  let verdict : U1XAuditVerdict :=
    if !hasBreaker then .unbrokenExtraU1DecoupledOrExcluded
    else if qH != 0 then .brokenMassiveZPrimeTreeMixing
    else .brokenMassiveZPrimeZeroTreeMixing
  ⟨idx, descriptionLength m, scals.length, hasBreaker, ct.hasNuR, qH, qP?,
   if hasBreaker then 2 else 1, bStatus, treeMix, bF, bS, bT, bF != 0 || bS != 0,
   cClass, ct.u.reducedWidth, ct.d.reducedWidth, ct.e.reducedWidth, ct.mu.reducedWidth,
   ct.tau.reducedWidth, ct.totalRedWidth, lepIIScaledSqOption hasBreaker ferms, ewpoScale,
   tridentScale, extraDials, ewParams, verdict, pdg2024ObliqueTLimit.provenance, u1XAuditScopeNote⟩

/-- Executable auditor for any `LieModelSpec` (fallback unbroken report if `m.gauge ≠ smBmLGroup`). -/
def auditU1XModel (idx : ℕ) (m : LieModelSpec) : U1XModelReport :=
  if hG : m.gauge = smBmLGroup then auditU1XModelWithProof idx m hG
  else
    ⟨idx, descriptionLength m, m.scalars.length, false, false, 0, none, 0, .unbrokenExtraU1,
     false, 0, 0, 0, false, .universalHadroLeptophilic, 0, 0, 0, 0, 0, 0, none, none, none, 0, 0,
     .unbrokenExtraU1DecoupledOrExcluded, pdg2024ObliqueTLimit.provenance, u1XAuditScopeNote⟩

/-- Complete pure-data audit table across all `24` models of `u1XFamilyModels`. -/
def all24U1XReports : List U1XModelReport :=
  u1XFamilyModels.zipIdx.map fun (m, i) => auditU1XModel i m

/-- Pure-data summary of the `24`-model `U(1)_X` audit partition (zero `Prop` fields). -/
structure U1XPartitionSummary where
  total : ℕ
  unbrokenTotal : ℕ
  unbrokenSingleHiggs : ℕ
  unbrokenTwoHiggs : ℕ
  brokenTotal : ℕ
  brokenTreeMixing : ℕ
  brokenZeroTreeMixing : ℕ
  brokenZeroTreeMixingBmL : ℕ
  brokenZeroTreeMixingLMuMinusLTau : ℕ
  kineticZeroUV : ℕ
  kineticFermZeroScalNonzero : ℕ
  kineticFermNonzeroScalZero : ℕ
  kineticBothNonzero : ℕ
  universalCount : ℕ
  leptophilicCount : ℕ
  deriving DecidableEq, Repr

def summarizeU1XReports (rs : List U1XModelReport) : U1XPartitionSummary :=
  let cnt (p : U1XModelReport → Bool) : ℕ := (rs.filter p).length
  ⟨rs.length,
   cnt fun r => r.breakingStatus == .unbrokenExtraU1,
   cnt fun r => r.breakingStatus == .unbrokenExtraU1 && r.scalarCount == 1,
   cnt fun r => r.breakingStatus == .unbrokenExtraU1 && r.scalarCount == 2,
   cnt fun r => r.breakingStatus == .brokenMassiveZPrime,
   cnt fun r => r.verdict == .brokenMassiveZPrimeTreeMixing,
   cnt fun r => r.verdict == .brokenMassiveZPrimeZeroTreeMixing,
   cnt fun r => r.verdict == .brokenMassiveZPrimeZeroTreeMixing &&
     r.couplingClass == .universalHadroLeptophilic,
   cnt fun r => r.verdict == .brokenMassiveZPrimeZeroTreeMixing &&
     r.couplingClass == .leptophilicLMuMinusLTau,
   cnt fun r => r.betaYXFerm == 0 && r.betaYXScal == 0,
   cnt fun r => r.betaYXFerm == 0 && r.betaYXScal != 0,
   cnt fun r => r.betaYXFerm != 0 && r.betaYXScal == 0,
   cnt fun r => r.betaYXFerm != 0 && r.betaYXScal != 0,
   cnt fun r => r.couplingClass == .universalHadroLeptophilic,
   cnt fun r => r.couplingClass == .leptophilicLMuMinusLTau⟩

/-! ## 2. Exact 24-Model Partition Counts & Complete Field-by-Field Consistency -/

/-- **Kernel-Verified 24-Model `U(1)_X` Partition Counts:**
verifies all breaking/mixing/kinetic-mixing/coupling counts, universal `.modelInferred` provenance,
`6` broken universal models with `some` LEP-II limit (`18` with `none`), `2` broken `L_μ − L_τ`
models with `some 530` trident limit (`22` with `none`), and `8` unbroken 2HDM models with
`ewHiggsParamsOn = 2` vs. `8` unbroken single-Higgs models with `ewHiggsParamsOn = 0`. -/
theorem u1x_24_partition_counts :
    all24U1XReports.length = 24 ∧
    summarizeU1XReports all24U1XReports =
      ⟨24, 16, 8, 8, 8, 5, 3, 1, 2, 6, 3, 3, 12, 18, 6⟩ ∧
    (all24U1XReports.filter fun r => r.lepIIScaledSqGeV2.isSome).length = 6 ∧
    (all24U1XReports.filter fun r => r.tridentScaleGeV.isSome).length = 2 ∧
    all24U1XReports.all (fun r => r.boundsProvenance.isModelInferred) = true := by
  decide +kernel

/-- Canonical `(fermionTag, scalarSector)` constructor for any of the `24` `u1XFamilyModels`. -/
def mkU1XSpec (f : U1XFermionTag) (sc : List U1XScalarTag) : LieModelSpec :=
  ⟨smBmLGroup, 0, f.fermions, [], sc.map f.mkScalar⟩

/-- Computable consistency check linking ALL pure-data fields of `auditU1XModel 0 (mkU1XSpec f sc)`
(traces, partial widths, LEP-II `Option ℚ`, trident `Option ℚ`, EWPO `Option ℚ`, breaking rank,
unbroken `[.higgs]` vs. `[.higgs, .higgs]` parameter counts, and broken parameter counts). -/
private def u1xReportConsistentBool (f : U1XFermionTag) (sc : List U1XScalarTag) : Bool :=
  let r := auditU1XModel 0 (mkU1XSpec f sc)
  let ct := extractFermionCouplings f.fermions
  (r.betaYXFerm == u1XBetaYXFerm f.fermions) &&
  (r.betaYXScal == u1XBetaYXScal (sc.map f.mkScalar)) &&
  (r.betaYXTotal == u1XBetaYXTotal f.fermions (sc.map f.mkScalar)) &&
  (r.hasUVKineticMixing == (r.betaYXFerm != 0 || r.betaYXScal != 0)) &&
  (r.reducedWidthU == ct.u.reducedWidth) && (r.reducedWidthD == ct.d.reducedWidth) &&
  (r.reducedWidthE == ct.e.reducedWidth) && (r.reducedWidthMu == ct.mu.reducedWidth) &&
  (r.reducedWidthTau == ct.tau.reducedWidth) &&
  (r.reducedWidthTotal == directTotalRedWidth f.fermions) &&
  (r.tridentScaleGeV ==
    if r.breakingStatus == .brokenMassiveZPrime && r.couplingClass == .leptophilicLMuMinusLTau
    then some tridentLMuMinusLTauScaleGeV else none) &&
  (if r.couplingClass == .universalHadroLeptophilic then
      decide (0 < r.reducedWidthU) && decide (0 < r.reducedWidthD) &&
      decide (0 < r.reducedWidthE) &&
      (r.lepIIScaledSqGeV2 ==
        if r.breakingStatus == .brokenMassiveZPrime then some (r.reducedWidthE * lepIIBmLScaleGeV ^ 2)
        else none)
    else
      (r.reducedWidthU == 0) && (r.reducedWidthD == 0) && (r.reducedWidthE == 0) &&
      (r.reducedWidthMu == 1) && (r.reducedWidthTau == 1) && (r.lepIIScaledSqGeV2 == none)) &&
  (if r.breakingStatus == .unbrokenExtraU1 then
      (r.neutralMassRank == 1) && (!r.hasTreeLevelZZPrimeMixing) &&
      (r.ewpoDeltaTScaleGeV == none) &&
      ((sc == [.higgs] && r.ewHiggsParamsOn == 0 && r.extraGaugeScalarDials == 2) ||
       (sc == [.higgs, .higgs] && r.ewHiggsParamsOn == 2 && r.extraGaugeScalarDials == 4))
    else
      (sc == [.higgs, .breaker]) && (r.neutralMassRank == 2) && (r.extraGaugeScalarDials == 4) &&
      (if r.higgsQX == 0 then
          (r.ewHiggsParamsOn == 2) && (!r.hasTreeLevelZZPrimeMixing) &&
          (r.ewpoDeltaTScaleGeV == none)
        else
          (r.ewHiggsParamsOn == 3) && r.hasTreeLevelZZPrimeMixing &&
          (r.ewpoDeltaTScaleGeV == some 8000)))

/-- **Complete Field-by-Field Consistency Across All `24` Models:**
for EVERY `f ∈ allU1XFermions` and EVERY `sc ∈ u1XScalarSectors` (`8 × 3 = 24` models), the
pure-data report `r = auditU1XModel idx (mkU1XSpec f sc)` matches EVERY proved mathematical
theorem directly:
1. Exact 1-loop kinetic-mixing traces (`b_{YX}^{ferm}`, `b_{YX}^{scal}`, `b_{YX}^{tot}`,
   `hasUVKineticMixing`) and partial widths (`reducedWidthU..Total = directTotalRedWidth`);
2. Coupling class, LEP-II `Option ℚ` (`some (c_e · 6900²)` iff broken & universal, else `none`),
   and neutrino-trident `Option ℚ` (`some 530` iff broken & leptophilic `L_μ − L_τ`, else `none`);
3. Unbroken models (`16` models): `rank(M²) ≤ 1`, `dim ker(M²) ≥ 2`, `ewpoDeltaTScaleGeV = none`,
   and explicit `[.higgs]` (`ewHiggsParamsOn = paramsOn smForwardMap6 Set.univ = 0`,
   `extraGaugeScalarDials = paramsOn u1XUnbrokenGaugeMap2 u1XUnbrokenGaugeDomain = 2`) vs.
   `[.higgs, .higgs]` (`ewHiggsParamsOn = paramsOn twoHDMTypeIIMap6 twoHDMDomain = 2`,
   `extraGaugeScalarDials = paramsOn u1XUnbroken2HDMNPMap4 u1XUnbroken2HDMDomain = 4`);
4. Broken models (`8` models): `rank(M²) = 2`, `ewHiggsParamsOn = paramsOn (u1XBrokenMap6 q_H)`
   strictly exceeding `SM_3`, `extraGaugeScalarDials = paramsOn u1XBrokenNPMap4 = 4`, heavy-`Z'`
   decoupling to `smPoint6` as `M_Φ → ∞` **even at fixed `ε ≠ 0, g_X ≠ 0`**, and zero-kinetic-mixing
   (`ε = 0`) EWPO `ΔT` lower bound `M_{Z'} / (|q_H| g_X) > 8000 GeV` when `q_H ≠ 0`. -/
theorem u1x_24_reports_consistent_with_formulas :
    ∀ f ∈ allU1XFermions, ∀ sc ∈ u1XScalarSectors, ∀ idx : ℕ,
      let m := mkU1XSpec f sc
      let r := auditU1XModel idx m
      let ct := extractFermionCouplings f.fermions
      (r.betaYXFerm = u1XBetaYXFerm f.fermions ∧
       r.betaYXScal = u1XBetaYXScal (sc.map f.mkScalar) ∧
       r.betaYXTotal = u1XBetaYXTotal f.fermions (sc.map f.mkScalar) ∧
       r.hasUVKineticMixing = (r.betaYXFerm != 0 || r.betaYXScal != 0) ∧
       r.reducedWidthU = ct.u.reducedWidth ∧ r.reducedWidthD = ct.d.reducedWidth ∧
       r.reducedWidthE = ct.e.reducedWidth ∧ r.reducedWidthMu = ct.mu.reducedWidth ∧
       r.reducedWidthTau = ct.tau.reducedWidth ∧
       r.reducedWidthTotal = directTotalRedWidth f.fermions ∧
       r.tridentScaleGeV =
         if r.breakingStatus = .brokenMassiveZPrime ∧ r.couplingClass = .leptophilicLMuMinusLTau
         then some tridentLMuMinusLTauScaleGeV else none) ∧
      ((r.couplingClass = .universalHadroLeptophilic →
          0 < r.reducedWidthU ∧ 0 < r.reducedWidthD ∧ 0 < r.reducedWidthE ∧
          r.lepIIScaledSqGeV2 =
            if r.breakingStatus = .brokenMassiveZPrime
            then some (r.reducedWidthE * lepIIBmLScaleGeV ^ 2) else none) ∧
       (r.couplingClass = .leptophilicLMuMinusLTau →
          r.reducedWidthU = 0 ∧ r.reducedWidthD = 0 ∧ r.reducedWidthE = 0 ∧
          r.reducedWidthMu = 1 ∧ r.reducedWidthTau = 1 ∧ r.lepIIScaledSqGeV2 = none)) ∧
      (r.breakingStatus = .unbrokenExtraU1 →
        sc ∈ ([[.higgs], [.higgs, .higgs]] : List (List U1XScalarTag)) ∧
        r.neutralMassRank = 1 ∧ r.hasTreeLevelZZPrimeMixing = false ∧
        r.ewpoDeltaTScaleGeV = none ∧
        (sc = [.higgs] →
          r.ewHiggsParamsOn = paramsOn smForwardMap6 Set.univ ∧
          r.extraGaugeScalarDials = paramsOn u1XUnbrokenGaugeMap2 u1XUnbrokenGaugeDomain) ∧
        (sc = [.higgs, .higgs] →
          r.ewHiggsParamsOn = paramsOn twoHDMTypeIIMap6 twoHDMDomain ∧
          r.extraGaugeScalarDials = paramsOn u1XUnbroken2HDMNPMap4 u1XUnbroken2HDMDomain) ∧
        ∀ (g g' gX : ℝ) (vevs : Fin (sc.map f.mkScalar).length → ℝ),
          Module.finrank ℝ (LinearMap.range (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin) ≤ 1 ∧
          2 ≤ Module.finrank ℝ (LinearMap.ker (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin)) ∧
      (r.breakingStatus = .brokenMassiveZPrime →
        sc = [.higgs, .breaker] ∧ r.neutralMassRank = 2 ∧
        r.ewHiggsParamsOn = paramsOn (u1XBrokenMap6 (r.higgsQX : ℝ)) u1XBrokenDomain ∧
        paramsOn smForwardMap6 Set.univ < r.ewHiggsParamsOn ∧
        r.extraGaugeScalarDials = paramsOn u1XBrokenNPMap4 u1XBrokenDomain ∧
        (∀ gX eps : ℝ, 0 < gX →
          Tendsto (fun mPhi : ℝ => u1XBrokenMap6 (r.higgsQX : ℝ) ![gX, mPhi, eps, 0]) atTop (𝓝 smPoint6)) ∧
        (∀ {g g' gX : ℝ} (vevs : Fin ([U1XScalarTag.higgs, .breaker].map f.mkScalar).length → ℝ),
          0 < g → 0 < g' → 0 < gX → vevs ⟨0, by simp⟩ ≠ 0 → vevs ⟨1, by simp⟩ ≠ 0 →
          Module.finrank ℝ (LinearMap.range (neutralMassSqMatrix g g' gX
            ([U1XScalarTag.higgs, .breaker].map f.mkScalar) vevs).mulVecLin) = 2) ∧
        (r.hasTreeLevelZZPrimeMixing = true →
          r.higgsQX ≠ 0 ∧ r.ewpoDeltaTScaleGeV = some 8000 ∧
          (∀ {gZ gX mPhiSq : ℝ}, 0 < gZ → 0 < gX → 0 < mPhiSq →
            let mZ0Sq : ℝ := (1 / 4 : ℝ) * gZ ^ 2 * (ewVevGeV : ℝ) ^ 2
            let delta : ℝ := 2 * (r.higgsQX : ℝ) * gX / gZ
            0 < deltaTTree (alphaMZInvPDG : ℝ) mZ0Sq mPhiSq delta ∧
            (deltaTTree (alphaMZInvPDG : ℝ) mZ0Sq mPhiSq delta ≤ (pdg2024ObliqueTCeiling : ℝ) →
              (8000 : ℝ) < Real.sqrt (mZPrimeSqEig mZ0Sq mPhiSq delta) / (|(r.higgsQX : ℝ)| * gX)))) ∧
        (r.hasTreeLevelZZPrimeMixing = false →
          r.higgsQX = 0 ∧ r.ewpoDeltaTScaleGeV = none ∧
          ∀ {alphaInv mZ0Sq mPhiSq : ℝ}, 0 < mZ0Sq →
            deltaTTree alphaInv mZ0Sq mPhiSq 0 = 0)) := by
  have hall : allU1XFermions.all (fun f => u1XScalarSectors.all (u1xReportConsistentBool f)) = true := by
    decide +kernel
  have hidx : ∀ f sc idx,
      auditU1XModel idx (mkU1XSpec f sc) = { auditU1XModel 0 (mkU1XSpec f sc) with modelIdx := idx } := by
    intro f sc idx; simp [auditU1XModel, auditU1XModelWithProof, mkU1XSpec]
  intro f hf sc hsc idx
  have hchk : u1xReportConsistentBool f sc = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hall f hf) sc hsc
  unfold u1xReportConsistentBool at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbF, hbS⟩, hbT⟩, huv⟩, hwU⟩, hwD⟩, hwE⟩, hwMu⟩, hwTau⟩, hwTot⟩, htrid⟩, hcBranch⟩, hbBranch⟩
  dsimp only; rw [hidx f sc idx]; dsimp only
  set r0 := auditU1XModel 0 (mkU1XSpec f sc)
  have htridProp : r0.tridentScaleGeV =
      if r0.breakingStatus = .brokenMassiveZPrime ∧ r0.couplingClass = .leptophilicLMuMinusLTau
      then some tridentLMuMinusLTauScaleGeV else none := by
    by_cases h1 : r0.breakingStatus = .brokenMassiveZPrime <;>
      by_cases h2 : r0.couplingClass = .leptophilicLMuMinusLTau <;>
      simp_all
  refine ⟨⟨hbF, hbS, hbT, huv, hwU, hwD, hwE, hwMu, hwTau, hwTot, htridProp⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hcc
    rw [hcc] at hcBranch
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcBranch
    have hlep : r0.lepIIScaledSqGeV2 =
        if r0.breakingStatus = .brokenMassiveZPrime
        then some (r0.reducedWidthE * lepIIBmLScaleGeV ^ 2) else none := by
      by_cases hb : r0.breakingStatus = .brokenMassiveZPrime <;> simp_all
    exact ⟨hcBranch.1.1.1, hcBranch.1.1.2, hcBranch.1.2, hlep⟩
  · intro hcc
    rw [hcc] at hcBranch
    simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hcBranch
    exact ⟨hcBranch.1.1.1.1.1, hcBranch.1.1.1.1.2, hcBranch.1.1.1.2, hcBranch.1.1.2,
      hcBranch.1.2, hcBranch.2⟩
  · intro hunb
    rw [hunb] at hbBranch
    simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hbBranch
    rcases hbBranch with ⟨⟨⟨hrank1, hnoMix⟩, hnoEwpo⟩, hscCases⟩
    have hsc' : sc ∈ ([[.higgs], [.higgs, .higgs]] : List (List U1XScalarTag)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hscCases with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    refine ⟨hsc', hrank1, hnoMix, hnoEwpo, ?_, ?_, fun g g' gX vevs => ?_⟩
    · intro h1
      rcases hscCases with ⟨⟨_, hew⟩, hdials⟩ | ⟨⟨h2, _⟩, _⟩
      · rw [hew, hdials, smForwardMap6_paramsOn.1, u1XUnbrokenGaugeMap2_paramsOn]; exact ⟨rfl, rfl⟩
      · rw [h1] at h2; cases h2
    · intro h2
      rcases hscCases with ⟨⟨h1, _⟩, _⟩ | ⟨⟨_, hew⟩, hdials⟩
      · rw [h2] at h1; cases h1
      · rw [hew, hdials, twoHDMTypeIIMap6_paramsOn.1, u1XUnbroken2HDMNPMap4_paramsOn]; exact ⟨rfl, rfl⟩
    · have hr := u1x_unbroken_extra_u1_rank_le_one f hf sc hsc' g g' gX vevs
      exact ⟨hr.2.2.2.1, hr.2.2.2.2.1⟩
  · intro hbrk
    rw [hbrk] at hbBranch
    simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hbBranch
    rcases hbBranch with ⟨⟨⟨hscEq, hrank2⟩, hdials⟩, hqBranch⟩
    have hdecoup := u1x_broken_decouples_and_never_beats_sm3_paramsOn (r0.higgsQX : ℝ)
    by_cases h0 : r0.higgsQX = 0
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hqBranch
      rcases hqBranch with ⟨⟨hewP, hnoMix⟩, hnoScale⟩
      have hparams : r0.ewHiggsParamsOn = paramsOn (u1XBrokenMap6 (r0.higgsQX : ℝ)) u1XBrokenDomain := by
        rw [hewP, h0, Rat.cast_zero, u1XBrokenMap6_qhZero_paramsOn.1]
      refine ⟨hscEq, hrank2, hparams, by rw [hparams]; exact hdecoup.2.2.1,
        by rw [hdials, hdecoup.2.2.2], hdecoup.1,
        fun {g g' gX} vevs hg hg' hgX hvH hvP =>
          (u1x_broken_rank_eq_two f hf vevs hg hg' hgX hvH hvP).2.2,
        (fun htm => by rw [hnoMix] at htm; cases htm),
        (fun _ => ⟨h0, hnoScale, fun hm0 => deltaTTree_zero hm0.ne'⟩)⟩
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hqBranch
      rcases hqBranch with ⟨⟨hewP, hMix⟩, hScale⟩
      have h0R : (r0.higgsQX : ℝ) ≠ 0 := by exact_mod_cast h0
      have hparams : r0.ewHiggsParamsOn = paramsOn (u1XBrokenMap6 (r0.higgsQX : ℝ)) u1XBrokenDomain := by
        rw [hewP, (u1XBrokenMap6_qhNeZero_paramsOn h0R).1]
      refine ⟨hscEq, hrank2, hparams, by rw [hparams]; exact hdecoup.2.2.1,
        by rw [hdials, hdecoup.2.2.2], hdecoup.1,
        fun {g g' gX} vevs hg hg' hgX hvH hvP =>
          (u1x_broken_rank_eq_two f hf vevs hg hg' hgX hvH hvP).2.2,
        ?_, (fun hntm => by rw [hMix] at hntm; cases hntm)⟩
      intro _
      refine ⟨h0, hScale, fun {gZ gX mPhiSq} hgZ hgX hmP => ?_⟩
      have ha : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
      have hvH : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
      have hm0 : (0 : ℝ) < (1 / 4 : ℝ) * gZ ^ 2 * (ewVevGeV : ℝ) ^ 2 := by positivity
      have hdne : 2 * (r0.higgsQX : ℝ) * gX / gZ ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h0R) hgX.ne') hgZ.ne'
      exact ⟨mul_pos ha (deltaRhoTree_pos_of_ne_zero hm0 hmP hdne).2.2.2.2.2.2.2,
        fun hT => ((ewpo_deltaT_zeroKinMix_forces_8TeV_scale rfl hgZ hgX h0R hmP).2 hT).2⟩

/-! ## 3. Non-Vacuous Benchmark Sanity, 360/360 Complete Coverage, and Master Theorem -/

/-- **Non-Vacuous Concrete Benchmark Audit Verification:**
checks unbroken single-Higgs (`ewHiggsParamsOn = 0, lepIIScaledSqGeV2 = none`), unbroken 2HDM
(`ewHiggsParamsOn = 2, extraGaugeScalarDials = 4, lepIIScaledSqGeV2 = none`), broken pure `B − L`
(`lepIIScaledSqGeV2 = some (9 · 6900²)`), broken `SO(10)`, broken `b = 1`, and broken `L_μ − L_τ`
(`lepIIScaledSqGeV2 = none, tridentScaleGeV = some 530`). -/
theorem u1x_24_benchmark_sanity :
    sm3Gen3NuRDiracModel = mkU1XSpec (.univ 1 0 1) [.higgs] ∧
    (auditU1XModel 0 sm3Gen3NuRDiracModel).verdict = .unbrokenExtraU1DecoupledOrExcluded ∧
    (auditU1XModel 0 sm3Gen3NuRDiracModel).ewHiggsParamsOn = 0 ∧
    (auditU1XModel 0 sm3Gen3NuRDiracModel).extraGaugeScalarDials = 2 ∧
    (auditU1XModel 0 sm3Gen3NuRDiracModel).lepIIScaledSqGeV2 = none ∧
    (auditU1XModel 2 (mkU1XSpec (.univ 1 0 1) [.higgs, .higgs])).ewHiggsParamsOn = 2 ∧
    (auditU1XModel 2 (mkU1XSpec (.univ 1 0 1) [.higgs, .higgs])).extraGaugeScalarDials = 4 ∧
    (auditU1XModel 2 (mkU1XSpec (.univ 1 0 1) [.higgs, .higgs])).lepIIScaledSqGeV2 = none ∧
    (auditU1XModel 1 (mkU1XSpec (.univ 1 0 1) [.higgs, .breaker])).verdict =
      .brokenMassiveZPrimeZeroTreeMixing ∧
    (auditU1XModel 1 (mkU1XSpec (.univ 1 0 1) [.higgs, .breaker])).ewHiggsParamsOn = 2 ∧
    (auditU1XModel 1 (mkU1XSpec (.univ 1 0 1) [.higgs, .breaker])).lepIIScaledSqGeV2 =
      some (9 * 6900 ^ 2) ∧
    (auditU1XModel 1 (mkU1XSpec (.univ 1 0 1) [.higgs, .breaker])).tridentScaleGeV = none ∧
    (auditU1XModel 16 (mkU1XSpec (.univ 5 (-2) 3) [.higgs, .breaker])).verdict =
      .brokenMassiveZPrimeTreeMixing ∧
    (auditU1XModel 16 (mkU1XSpec (.univ 5 (-2) 3) [.higgs, .breaker])).betaYXFerm = 0 ∧
    (auditU1XModel 16 (mkU1XSpec (.univ 5 (-2) 3) [.higgs, .breaker])).betaYXScal = -1 ∧
    (auditU1XModel 16 (mkU1XSpec (.univ 5 (-2) 3) [.higgs, .breaker])).ewHiggsParamsOn = 3 ∧
    (auditU1XModel 4 (mkU1XSpec (.univ 1 1 1) [.higgs, .breaker])).betaYXFerm = 84 ∧
    (auditU1XModel 4 (mkU1XSpec (.univ 1 1 1) [.higgs, .breaker])).betaYXScal = 3 / 2 ∧
    (auditU1XModel 19 (mkU1XSpec (.lMuMinusLTau false) [.higgs, .breaker])).verdict =
      .brokenMassiveZPrimeZeroTreeMixing ∧
    (auditU1XModel 19 (mkU1XSpec (.lMuMinusLTau false) [.higgs, .breaker])).lepIIScaledSqGeV2 = none ∧
    (auditU1XModel 19 (mkU1XSpec (.lMuMinusLTau false) [.higgs, .breaker])).tridentScaleGeV = some 530 ∧
    (auditU1XModel 22 (mkU1XSpec (.lMuMinusLTau true) [.higgs, .breaker])).reducedWidthTotal = 4 := by
  decide +kernel

/-- **360/360 Complete Post-Tree-Level Coverage of `multiGroupStructuralMenu`:**
`48` SM-3gen + `288` GUT & Pati–Salam + `24` `U(1)_X` = `360` with zero unaudited models. -/
theorem multiGroup_360_post_tree_level_coverage :
    multiGroupStructuralMenu.models = sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels ∧
    sm48OneLoopReports.length = 48 ∧
    all288GUTReports.length = 288 ∧
    all24U1XReports.length = 24 ∧
    sm48OneLoopReports.length + all288GUTReports.length + all24U1XReports.length =
      multiGroupStructuralMenu.models.length ∧
    multiGroupStructuralMenu.models.length = 360 ∧
    (∀ m ∈ multiGroupStructuralMenu.models,
      m ∈ sm3ExtendedModels ∨ m ∈ all288GUTModels ∨ m ∈ u1XFamilyModels) := by
  have heq : multiGroupStructuralMenu.models =
      sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels := by
    simp only [multiGroupStructuralMenu, multiGroupStructuralModels, all288GUTModels,
      List.append_assoc]
  have h48 : sm48OneLoopReports.length = 48 := sm48_audit_and_decoupling_ties_fit.1
  have h288 : all288GUTReports.length = 288 := by
    simp only [all288GUTReports, List.length_map, gut_288_partition_counts.1]
  have h24 : all24U1XReports.length = 24 := u1x_24_partition_counts.1
  have h360 : multiGroupStructuralMenu.models.length = 360 :=
    multiGroupStructuralMenu_family_counts.2.2.2.2.2
  refine ⟨heq, h48, h288, h24, by omega, h360, fun m hm => ?_⟩
  rw [heq] at hm; simp only [List.mem_append] at hm
  rcases hm with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Master Theorem (`u1x_24_audit_master`):** packages the complete `24`-model `U(1)_X` audit
together with `360 / 360` coverage of `multiGroupStructuralMenu`. -/
theorem u1x_24_audit_master :
    (∀ f ∈ allU1XFermions, ∀ sc ∈ ([[.higgs], [.higgs, .higgs]] : List (List U1XScalarTag)),
      ∀ (g g' gX : ℝ) (vevs : Fin (sc.map f.mkScalar).length → ℝ),
        Module.finrank ℝ (LinearMap.range (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin) ≤ 1 ∧
        2 ≤ Module.finrank ℝ (LinearMap.ker (neutralMassSqMatrix g g' gX (sc.map f.mkScalar) vevs).mulVecLin)) ∧
    (∀ a b : ℤ, u1XBetaYXFerm (sm3GenU1XFermions a b 1) = 24 * (a : ℚ) + 60 * (b : ℚ)) ∧
    (∀ f ∈ allU1XFermions,
      (extractFermionCouplings f.fermions).totalRedWidth = directTotalRedWidth f.fermions) ∧
    (∀ qH : ℝ, paramsOn smForwardMap6 Set.univ < paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain ∧
      paramsOn u1XBrokenNPMap4 u1XBrokenDomain = 4) ∧
    (all24U1XReports.length = 24 ∧
      summarizeU1XReports all24U1XReports =
        ⟨24, 16, 8, 8, 8, 5, 3, 1, 2, 6, 3, 3, 12, 18, 6⟩) ∧
    (sm48OneLoopReports.length + all288GUTReports.length + all24U1XReports.length = 360 ∧
      multiGroupStructuralMenu.models = sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels) :=
  ⟨fun f hf sc hsc g g' gX vevs =>
      ⟨(u1x_unbroken_extra_u1_rank_le_one f hf sc hsc g g' gX vevs).2.2.2.1,
       (u1x_unbroken_extra_u1_rank_le_one f hf sc hsc g g' gX vevs).2.2.2.2.1⟩,
   fun a b => (u1x_betaYX_univ_polynomial_forall a b).1,
   u1x_partial_widths_and_coupling_dichotomy.1,
   fun qH => ⟨(u1x_broken_decouples_and_never_beats_sm3_paramsOn qH).2.2.1,
     (u1x_broken_decouples_and_never_beats_sm3_paramsOn qH).2.2.2⟩,
   ⟨u1x_24_partition_counts.1, u1x_24_partition_counts.2.1⟩,
   ⟨by rw [multiGroup_360_post_tree_level_coverage.2.2.2.2.1,
      multiGroup_360_post_tree_level_coverage.2.2.2.2.2.1],
    multiGroup_360_post_tree_level_coverage.1⟩⟩

end EverythingIsALie.Translators.U1X
