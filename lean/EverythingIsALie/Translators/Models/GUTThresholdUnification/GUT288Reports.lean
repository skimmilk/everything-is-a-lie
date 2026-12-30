/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.GUTThresholdUnification.ThresholdSolverAndBounds
import EverythingIsALie.Occam.Runs.MultiGroupOccamMenu
import EverythingIsALie.Translators.Models.SSBAndVacuumCompiler

/-!
# `SO(10)` Intermediate-Chain Certificates and Pure-Data 288-Model Audit Reports

Provides the kernel-verified two-scale `SO(10)` intermediate-chain solutions and proton-decay
verdicts, the pure-data `GUTUnificationReport` and `CohortAuditSummary` structures (strictly
zero `Prop` fields), the algorithmic `auditGUTUnification` evaluator across all `288` models in
`multiGroupStructuralMenu` (`SU(5)`, `SO(10)`, Pati–Salam), and the computable bound checker
`reportHasCertifiedBounds` backing verdict-to-`(M_X, α_GUT)` consistency.
-/

open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive

namespace EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-! ## 1. Exact Two-Scale `SO(10)` Intermediate-Chain Certification -/

/-- Exact 1-loop two-scale solution for an `SO(10)` intermediate gauge-breaking chain `c` at
PDG 2024 central couplings and `nGen` generations. -/
def solveSO10Chain (c : SO10IntermediateChain) (nGen : ℕ) : ThresholdSolution :=
  solveThresholdSplit (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1)
    (pdg2024AlphaInvCentral 2) nGen (c.deltaBetaEff nGen)

/-- **Kernel-Verified Two-Scale `SO(10)` Intermediate-Scale Certification (`nGen ∈ {1, 3}`):**
Evaluated for the minimal-ESH intermediate chain at PDG 2024 central couplings, following
`arXiv:0903.4049` Table I for D-parity (`54_H` preserves D-parity in `G_{422D}`; `45_H` breaks
D-parity in `G_{3221}`; `210_H` preserves D-parity in `G_{3221D}` and breaks D-parity in
`G_{422}`):
1. Every `G_{422D}` chain (`54_H`-only, preserving D-parity at `M_X`) unifies cleanly with
   `0 < τ_I < τ_X`, `456/100 ≤ τ_X ≤ 4935/1000`, and `25 ≤ α_GUT⁻¹ ≤ 59` — hence **excluded**
   by Super-K 2020 under fixed fermion mixing, and **surviving** under free fermion mixing
   (`SatisfiesFreeMixingSK2004` and `SatisfiesFreeMixingSK2020`).
2. Every D-parity-broken `G_{422}` (`210_H + 126̄_H`), D-parity-preserved `G_{3221D}` (`210_H`),
   and D-parity-broken `G_{3221}` (`45_H`) chain unifies cleanly with `0 < τ_I < τ_X`,
   `505/100 ≤ τ_X`, and `30 ≤ α_GUT⁻¹` — hence **surviving** Super-K 2020 under BOTH fixed and
   free fermion mixing. -/
theorem so10_intermediate_chains_certified :
    (∀ c ∈ ([.g422D_126_real10, .g422D_126_no10, .g422D_16_real10, .g422D_16_no10] :
        List SO10IntermediateChain),
      ∀ nGen ∈ ([1, 3] : List ℕ),
        let s := solveSO10Chain c nGen
        0 < s.det ∧ 0 < s.tauSplit ∧ s.tauSplit < s.tauX ∧
        456 / 100 ≤ s.tauX ∧ s.tauX ≤ 4935 / 1000 ∧ 25 ≤ s.alphaGUTInv ∧ s.alphaGUTInv ≤ 59) ∧
    (∀ c ∈ ([.g422_126_real10, .g422_126_cx10, .g3221D_126_real10, .g3221D_126_cx10,
             .g3221D_16_real10, .g3221D_16_no10, .g3221_126_real10, .g3221_126_cx10,
             .g3221_16_real10, .g3221_16_no10] :
        List SO10IntermediateChain),
      ∀ nGen ∈ ([1, 3] : List ℕ),
        let s := solveSO10Chain c nGen
        0 < s.det ∧ 0 < s.tauSplit ∧ s.tauSplit < s.tauX ∧
        505 / 100 ≤ s.tauX ∧ 30 ≤ s.alphaGUTInv) := by
  decide +kernel

/-- Real-valued proton-decay corollary of `so10_intermediate_chains_certified`:
for the minimal-ESH intermediate chain at PDG 2024 central couplings, every `G_{422D}` chain fails
`superKProtonLimit` under fixed mixing and passes BOTH `SatisfiesFreeMixingSK2004`
(`4.3 × 10^{14} √α_GUT GeV`, `arXiv:hep-ph/0410198` eq. (10)) and `SatisfiesFreeMixingSK2020`,
while every `G_{422}(126̄)`, `G_{3221D}` (`210_H`), and `G_{3221}` (`45_H`) chain passes
`superKProtonLimit` under BOTH fixed and free mixing. -/
theorem so10_intermediate_proton_decay_verdicts :
    (∀ c ∈ ([.g422D_126_real10, .g422D_126_no10, .g422D_16_real10, .g422D_16_no10] :
        List SO10IntermediateChain),
      ∀ nGen ∈ ([1, 3] : List ℕ),
        let s := solveSO10Chain c nGen
        ¬ superKProtonLimit.satisfiedBy
            (protonLifetimeYr (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ))) ∧
        SatisfiesFreeMixingSK2004 (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ)) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ))) ∧
    (∀ c ∈ ([.g422_126_real10, .g422_126_cx10, .g3221D_126_real10, .g3221D_126_cx10,
             .g3221D_16_real10, .g3221D_16_no10, .g3221_126_real10, .g3221_126_cx10,
             .g3221_16_real10, .g3221_16_no10] :
        List SO10IntermediateChain),
      ∀ nGen ∈ ([1, 3] : List ℕ),
        let s := solveSO10Chain c nGen
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ))) ∧
        SatisfiesFreeMixingSK2004 (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ)) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ))) := by
  constructor
  · intro c hc nGen hn
    have h := so10_intermediate_chains_certified.1 c hc nGen hn
    have h1 : ((solveSO10Chain c nGen).tauX : ℝ) ≤ 4935 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.2.1; push_cast at this; exact this
    have h2 : (454 / 100 : ℝ) ≤ ((solveSO10Chain c nGen).tauX : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1; push_cast at this; linarith
    have hα25 : (25 : ℝ) ≤ ((solveSO10Chain c nGen).alphaGUTInv : ℝ) := by
      exact_mod_cast h.2.2.2.2.2.1
    have hfree := tauX_ge_454_100_survives_freeMixing h2 hα25
    exact ⟨tauX_le_4935_1000_fails_fixedMixing h1 (by linarith) (by exact_mod_cast h.2.2.2.2.2.2),
      hfree.1, hfree.2⟩
  · intro c hc nGen hn
    have h := so10_intermediate_chains_certified.2 c hc nGen hn
    have h1 : (505 / 100 : ℝ) ≤ ((solveSO10Chain c nGen).tauX : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1; push_cast at this; exact this
    exact tauX_ge_505_100_survives_fixedMixing h1 (by exact_mod_cast h.2.2.2.2)

/-! ## 2. Pure-Data 288-Model GUT Unification Report (Zero `Prop` Fields) -/

/-- Gauge family tag for GUT threshold-unification auditing. -/
inductive GUTFamilyKind where
  | su5
  | so10
  | patiSalam
  | other
  deriving DecidableEq, Repr

/-- Physical unification / non-unification mechanism assigned to a model. -/
inductive UnificationMechanism where
  | none
  | su5FragmentSplitting
  | so10IntermediateScale
  | patiSalamNoUnification
  deriving DecidableEq, Repr

/-- Pure-data unification and proton-decay verdict separating unscored non-viable vacua from
scored unification outcomes under both fixed and free fermion mixing. -/
inductive GUTUnificationVerdict where
  | unscoredNonViableVacuum
  | noUnificationPatiSalam
  | cannotUnifyUnderPdecFloor
  | unifiesExcludedFixedSurvivesFree
  | unifiesSurvivesBothMixings
  deriving DecidableEq, Repr

/-- Pure-data GUT threshold-unification and proton-decay report compiled algorithmically from a
`LieModelSpec` (strictly zero `Prop` fields).
- `requiresTreeLevelTachyonicStabilization` is `true` strictly for viable `SO(10)` models having
  `45_H` with **neither** `54_H` nor `210_H` (where the tree-level tachyonic `45_H + 16_H/126̄_H`
  theorem of Bertolini, Di Luzio, and Malinský 2010 directly applies).
- `hasSO10Mixed45And54No210` separately flags viable `SO(10)` models containing `45_H + 54_H`
  (without `210_H`), where `54_H` introduces additional tree-level scalar potential invariants not
  covered by the `45_H`-only theorem. -/
structure GUTUnificationReport where
  family : GUTFamilyKind
  nGen : ℕ
  vacuumStatus : VacuumStatus
  verdict : GUTUnificationVerdict
  mechanism : UnificationMechanism
  outputParamsOnCouplings : ℕ
  testedCouplingPredictions : ℕ
  minCommonSplitDecades : Option ℚ
  achievedTauX : Option ℚ
  achievedTauSplitOrI : Option ℚ
  alphaGUTInv : Option ℚ
  survivesSuperKFixedMixing : Bool
  survivesSuperKFreeMixing : Bool
  requiresTreeLevelTachyonicStabilization : Bool
  hasSO10Mixed45And54No210 : Bool
  gaugeCouplingProvenance : DataProvenance
  numericalScopeTag : String
  deriving DecidableEq, Repr

/-- Explicit `.numericalComputed` provenance note stating 1-loop scope and 2-loop / `O(1)`
heavy-threshold theoretical uncertainty. -/
def gutOneLoopNumericalNote : String :=
  ".numericalComputed: 1-loop RG evaluated on PDG 2024 MS-bar M_Z inputs (modelInferred); " ++
  "2-loop running and O(1) heavy threshold uncertainties omitted from 1-loop central values"

/-! ## 3. Algorithmic Extraction & Compilation Across `SU(5)`, `SO(10)`, and Pati–Salam -/

/-- Extract generation count `nGen` algorithmically from `m.fermions` for `SU(5)`. -/
def su5GenCount (m : LieModelSpec) (hG : m.gauge = su5Group) : ℕ :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  (m.fermions.filter fun f => classifySU5Rep (f.reps i0) == some .r5bar).length

/-- Extract generation count `nGen` algorithmically from `m.fermions` for `SO(10)`. -/
def so10GenCount (m : LieModelSpec) (hG : m.gauge = so10Group) : ℕ :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  (m.fermions.filter fun f => classifySO10Rep (f.reps i0) == some .r16).length

/-- Extract generation count `nGen` algorithmically from `m.fermions` for Pati–Salam
(`(4, 2, 1)` left-handed fermion multiplets). -/
def psGenCount (m : LieModelSpec) (hG : m.gauge = patiSalamGroup) : ℕ :=
  let i4 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let iL : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hG]; decide⟩
  (m.fermions.filter fun f =>
    suNormPart 4 (f.reps i4) == suNormPart 4 hwSUFund &&
    (suDynkinLabels 2 (f.reps iL)).getD 0 0 == 1).length

/-- Optimal common-scale splitting decades `log₁₀(M_X / M_split)` for unifying `SU(5)` sectors
(`S32 + D3 + Σ₃` for `[5, 15, 24]`/`[15, 24, 45]`; `S32 + D3 + Σ₃ + F12` for `[5, 15, 24, 45]`). -/
def su5MinCommonSplitDecades (has5 has45 : Bool) (nGen : ℕ) : ℚ :=
  let db : ℚ × ℚ × ℚ :=
    if has5 && has45 then
      (11 / 15, 5 / 3, 1 / 3)
    else
      (19 / 30, 3 / 2, 1 / 3)
  let s := solveThresholdSplit (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1)
    (pdg2024AlphaInvCentral 2) nGen db
  decadesOfTau s.deltaTau

/-- Algorithmic audit of an `SU(5)` `LieModelSpec` (backed by the multi-scale LP theorems in
`ThresholdSolverAndBounds.lean`). -/
def auditSU5Model (m : LieModelSpec) (hG : m.gauge = su5Group) : GUTUnificationReport :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let nG := su5GenCount m hG
  let vac := compileVacuumSSB m
  let hasTag (t : SU5RepTag) : Bool := m.scalars.any fun s => classifySU5Rep (s.reps i0) == some t
  let has5 := hasTag .r5
  let has15 := hasTag .r15
  let has45 := hasTag .r45
  if vac.status != .viableSMVacuum then
    ⟨.su5, nG, vac.status, .unscoredNonViableVacuum, .none, 2, 1, none, none, none, none,
     false, false, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩
  else if !has15 then
    -- Covers `[5_H, 24_H]` (impossible across all hierarchies & the entire PDG 2024 box) and
    -- `[24_H, 45_H]`/`[5_H, 24_H, 45_H]` (impossible at PDG 2024 central couplings under
    -- `M_T, M_{(3,3,-1/3)} ≥ 10^{12} GeV`).
    ⟨.su5, nG, vac.status, .cannotUnifyUnderPdecFloor, .su5FragmentSplitting, 3, 0, none, none,
     none, none, false, false, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩
  else if !has45 then
    -- `[5_H, 15_H, 24_H]` with ALL BSM scalars (colored `S32, Σ₈`, doubly-charged `D3(1,3,1)`,
    -- and `Σ₃`) strictly `≥ 1 TeV`: unifies at `τ_X = 7273/1600 ≈ 4.546` (`M_X ≈ 2.31 × 10^{14} GeV`);
    -- excluded under fixed mixing across the entire PDG 2024 box, survives under free mixing.
    let tauX : ℚ := 7273 / 1600
    let aGInv : ℚ := pdg2024AlphaInvCentral 0 - smBeta1OfGen nG 0 * tauX -
      (1 / 30 + 3 / 5) * (tauX - coloredColliderTauMin)
    ⟨.su5, nG, vac.status, .unifiesExcludedFixedSurvivesFree, .su5FragmentSplitting, 3, 0,
     some (su5MinCommonSplitDecades has5 false nG), some tauX, some (tauX - 369 / 160),
     some aGInv, false, true, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩
  else
    -- `[15_H, 24_H, 45_H]` (`τ_X = 6231/1150`, all BSM scalars `≥ 1 TeV`, `M_{F33} = 10^{12} GeV`)
    -- and `[5_H, 15_H, 24_H, 45_H]` (`τ_X = 14507/2900`, all colored & doubly-charged scalars
    -- `≥ 1 TeV`, zero light proton-decay mediators, formal `M_Z` floor on uncolored `Σ₃, F12`),
    -- both surviving Super-K under BOTH fixed and free fermion mixing.
    let tauX : ℚ := if has5 then 14507 / 2900 else 6231 / 1150
    let tauSplit : ℚ := if has5 then 14507 / 2900 - 769 / 290 else 6231 / 1150 - 3777 / 2300
    let aGInv : ℚ :=
      if has5 then
        pdg2024AlphaInvCentral 0 - smBeta1OfGen nG 0 * tauX -
          (1 / 30 + 3 / 5 + 4 / 5) * (tauX - coloredColliderTauMin) - (1 / 10) * tauX
      else
        pdg2024AlphaInvCentral 0 - smBeta1OfGen nG 0 * tauX -
          (1 / 30 + 4 / 5) * (tauX - coloredColliderTauMin) -
          (3 / 5) * (3777 / 2300) - (1 / 5) * (tauX - scalarProtonMediatorTauMin)
    ⟨.su5, nG, vac.status, .unifiesSurvivesBothMixings, .su5FragmentSplitting, 3, 0,
     some (su5MinCommonSplitDecades has5 true nG), some tauX, some tauSplit,
     some aGInv, true, true, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩

/-- Select the optimal minimal-ESH `SO(10) → G_I → G_SM` intermediate gauge-breaking chain
enabled by `(has10, has16, has126b, has45, has54, has120, has210)` following `arXiv:0903.4049`
Table I for D-parity, returning `(chain, requiresTreeLevelTachyonicStabilization, hasMixed45And54No210)`:
- `210_H`: D-parity **preserved** in `G_{3221D}` (and broken in `G_{422}`); tree-level stable;
- `45_H` without `54_H` or `210_H`: D-parity **broken** in `G_{3221}`; tree-level tachyonic
  vacuum requires 1-loop stabilization (Bertolini, Di Luzio, and Malinský 2010);
- `45_H + 54_H` without `210_H`: D-parity **broken** in `G_{3221}`; tracked separately because
  `54_H` adds new tree-level scalar potential invariants not covered by the `45_H`-only theorem;
- `54_H`-only: D-parity **preserved** in `G_{422D}`. -/
def selectSO10Chain (has10 has16 has126b has45 has54 has120 has210 : Bool) :
    SO10IntermediateChain × Bool × Bool :=
  let hasBidoub := has10 || has120
  if has210 then
    if has126b then
      (if hasBidoub then .g3221D_126_real10 else .g3221D_126_cx10, false, false)
    else
      (if hasBidoub then .g3221D_16_real10 else .g3221D_16_no10, false, false)
  else if has45 then
    if has126b then
      (if hasBidoub then .g3221_126_real10 else .g3221_126_cx10, !has54, has54)
    else
      (if hasBidoub then .g3221_16_real10 else .g3221_16_no10, !has54, has54)
  else
    if has126b then
      (if hasBidoub then .g422D_126_real10 else .g422D_126_no10, false, false)
    else if has16 then
      (if hasBidoub then .g422D_16_real10 else .g422D_16_no10, false, false)
    else
      (.g422D_126_real10, false, false)

/-- Algorithmic audit of an `SO(10)` `LieModelSpec` (minimal-ESH two-step intermediate-scale
unification at PDG 2024 central couplings, backed by `so10_intermediate_proton_decay_verdicts`). -/
def auditSO10Model (m : LieModelSpec) (hG : m.gauge = so10Group) : GUTUnificationReport :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let nG := so10GenCount m hG
  let vac := compileVacuumSSB m
  let hasTag (t : SO10RepTag) : Bool := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some t
  if vac.status != .viableSMVacuum then
    ⟨.so10, nG, vac.status, .unscoredNonViableVacuum, .none, 2, 1, none, none, none, none,
     false, false, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩
  else
    let has45 := hasTag .r45
    let has210 := hasTag .r210
    let (chain, needsLoopStab, mixed45And54) := selectSO10Chain (hasTag .r10) (hasTag .r16)
      (hasTag .r126bar) has45 (hasTag .r54) (hasTag .r120) has210
    let s := solveSO10Chain chain nG
    let survivesFixed := has45 || has210
    let verdict :=
      if survivesFixed then GUTUnificationVerdict.unifiesSurvivesBothMixings
      else GUTUnificationVerdict.unifiesExcludedFixedSurvivesFree
    ⟨.so10, nG, vac.status, verdict, .so10IntermediateScale, 3, 0,
     some (decadesOfTau s.deltaTau), some s.tauX, some s.tauSplit, some s.alphaGUTInv,
     survivesFixed, true, needsLoopStab, mixed45And54, pdg2024GaugeCouplingProvenance,
     gutOneLoopNumericalNote⟩

/-- Algorithmic audit of a Pati–Salam `SU(4)_c × SU(2)_L × SU(2)_R` `LieModelSpec`.
Pati–Salam has 3 independent gauge couplings (`paramsOn = 3, predictionsOn = 0`), does NOT unify
the SM gauge couplings by itself, and has zero gauge-boson-mediated proton decay. -/
def auditPSModel (m : LieModelSpec) (hG : m.gauge = patiSalamGroup) : GUTUnificationReport :=
  let nG := psGenCount m hG
  let vac := compileVacuumSSB m
  if vac.status != .viableSMVacuum then
    ⟨.patiSalam, nG, vac.status, .unscoredNonViableVacuum, .none, 3, 0, none, none, none, none,
     true, true, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩
  else
    ⟨.patiSalam, nG, vac.status, .noUnificationPatiSalam, .patiSalamNoUnification, 3, 0, none,
     none, none, none, true, true, false, false, pdg2024GaugeCouplingProvenance,
     gutOneLoopNumericalNote⟩

/-- **Executable Pure-Data GUT Threshold-Unification Auditor:** evaluates any `LieModelSpec`
across `SU(5)`, `SO(10)`, and Pati–Salam `SU(4)_c × SU(2)_L × SU(2)_R`. -/
def auditGUTUnification (m : LieModelSpec) : GUTUnificationReport :=
  if hSU5 : m.gauge = su5Group then auditSU5Model m hSU5
  else if hSO10 : m.gauge = so10Group then auditSO10Model m hSO10
  else if hPS : m.gauge = patiSalamGroup then auditPSModel m hPS
  else
    let vac := compileVacuumSSB m
    ⟨.other, 0, vac.status, .unscoredNonViableVacuum, .none, 0, 0, none, none, none, none,
     false, false, false, false, pdg2024GaugeCouplingProvenance, gutOneLoopNumericalNote⟩

/-! ## 4. Exact 288-Model Audit Table, Cohort Summaries, and Certified Bound Checker -/

/-- Complete list of all `288` GUT and Pati–Salam models in `multiGroupStructuralMenu`
(`128` `SU(5)` + `128` `SO(10)` + `32` Pati–Salam). -/
def all288GUTModels : List LieModelSpec :=
  su5FamilyModels ++ so10FamilyModels ++ patiSalamFamilyModels

/-- Evaluated pure-data unification reports for all `288` models. -/
def all288GUTReports : List GUTUnificationReport :=
  all288GUTModels.map auditGUTUnification

/-- Pure-data summary table for a single `(family, nGen)` cohort (zero `Prop` fields).
Separately reports `so10NeedsLoopStabilization` (`45_H` without `54_H` or `210_H`) and
`so10Mixed45And54No210` (`45_H + 54_H` without `210_H`). -/
structure CohortAuditSummary where
  total : ℕ
  unscoredNonViable : ℕ
  unscoredUnbrokenGUT : ℕ
  unscoredNoEWSB : ℕ
  viableTotal : ℕ
  noUnificationPatiSalam : ℕ
  cannotUnifyUnderPdecFloor : ℕ
  unifiesExcludedFixedSurvivesFree : ℕ
  unifiesSurvivesBothMixings : ℕ
  so10NeedsLoopStabilization : ℕ
  so10Mixed45And54No210 : ℕ
  deriving DecidableEq, Repr

/-- Summarize a list of `GUTUnificationReport` entries into exact partition counts. -/
def summarizeReports (rs : List GUTUnificationReport) : CohortAuditSummary :=
  let cnt (p : GUTUnificationReport → Bool) : ℕ := (rs.filter p).length
  ⟨rs.length,
   cnt fun r => r.verdict == .unscoredNonViableVacuum,
   cnt fun r => r.verdict == .unscoredNonViableVacuum && r.vacuumStatus == .unbrokenGUT,
   cnt fun r => r.verdict == .unscoredNonViableVacuum && r.vacuumStatus == .noEWSBScalar,
   cnt fun r => r.vacuumStatus == .viableSMVacuum,
   cnt fun r => r.verdict == .noUnificationPatiSalam,
   cnt fun r => r.verdict == .cannotUnifyUnderPdecFloor,
   cnt fun r => r.verdict == .unifiesExcludedFixedSurvivesFree,
   cnt fun r => r.verdict == .unifiesSurvivesBothMixings,
   cnt fun r => r.requiresTreeLevelTachyonicStabilization,
   cnt fun r => r.hasSO10Mixed45And54No210⟩

/-- Filter `all288GUTReports` to a specific `(family, nGen)` cohort. -/
def cohortSummary (fam : GUTFamilyKind) (nG : ℕ) : CohortAuditSummary :=
  summarizeReports (all288GUTReports.filter fun r => r.family == fam && r.nGen == nG)

/-- Computable certificate checker verifying that a `GUTUnificationReport`'s verdict label and
boolean survival flags match its reported `(achievedTauX, alphaGUTInv)` within the certified
rational windows of `ProtonDecayThresholds.lean`. -/
def reportHasCertifiedBounds (r : GUTUnificationReport) : Bool :=
  match r.verdict with
  | .unifiesExcludedFixedSurvivesFree =>
      match r.achievedTauX, r.alphaGUTInv with
      | some τX, some aInv =>
          !r.survivesSuperKFixedMixing && r.survivesSuperKFreeMixing &&
          decide ((454 / 100 : ℚ) ≤ τX) && decide (τX ≤ (4935 / 1000 : ℚ)) &&
          decide ((25 : ℚ) ≤ aInv) && decide (aInv ≤ (59 : ℚ))
      | _, _ => false
  | .unifiesSurvivesBothMixings =>
      match r.achievedTauX, r.alphaGUTInv with
      | some τX, some aInv =>
          r.survivesSuperKFixedMixing && r.survivesSuperKFreeMixing &&
          ((decide ((14507 / 2900 : ℚ) ≤ τX) && decide ((31 : ℚ) ≤ aInv)) ||
           (decide ((505 / 100 : ℚ) ≤ τX) && decide ((30 : ℚ) ≤ aInv)))
      | _, _ => false
  | _ => true

end EverythingIsALie.Translators.GUTThresholdUnification
