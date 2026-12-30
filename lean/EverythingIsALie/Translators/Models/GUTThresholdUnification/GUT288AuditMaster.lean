/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.GUTThresholdUnification.GUT288Reports

/-!
# Algorithmic 288-Model GUT Threshold Unification & Proton-Decay Audit Master

Evaluates every single one of the `288` GUT and Pati–Salam models in `multiGroupStructuralMenu`
(`128` `SU(5)` + `128` `SO(10)` + `32` Pati–Salam), strictly separating `1`-generation (`144`)
from `3`-generation (`144`) models, reporting non-viable vacua as **unscored** (never excluded),
reporting **both** fixed-fermion-mixing and free-fermion-mixing Super-K 2020 proton-decay
verdicts, and preserving `.modelInferred` provenance on all `M_Z`-scale gauge-coupling inputs:

1. **Pure-Data `GUTUnificationReport` (zero `Prop` fields, in `GUT288Reports.lean`):**
   compiled algorithmically from any `LieModelSpec` via `auditGUTUnification`, recording gauge
   family, generation count `nGen`, `compileVacuumSSB` vacuum status, unification verdict,
   mechanism, output-side `paramsOn` / `predictionsOn` on `Obs 3`, required splitting decades
   `log₁₀(M_X / M_split)` or `log₁₀(M_X / M_I)`, achieved `τ_X`, `τ_split / τ_I`, `α_GUT⁻¹`,
   both fixed-mixing and free-mixing Super-K survival booleans, separate flags for `45_H`-only
   tachyonic stabilization (`requiresTreeLevelTachyonicStabilization`, `45_H` with neither `54_H`
   nor `210_H`) vs. mixed `45_H + 54_H` without `210_H` (`hasSO10Mixed45And54No210`), and
   `.modelInferred` / `.numericalComputed` provenance metadata.
2. **Exact Kernel-Verified 288-Model Audit Partition (`gut_288_partition_counts`) & Scope of
   "Impossible" / "Excluded" Verdicts:**
   - **3-gen `SU(5)` (`64` models):** `40` unscored (non-viable vacuum: `32` unbroken GUT + `8`
     no EWSB), `12` cannot unify under `M_k ≥ M_k^{min}` + scalar proton-decay floor
     `M_T, M_{(3,3,-1/3)} ≥ 10^{12} GeV`, `4` unifies & excluded under fixed mixing / survives
     under free mixing (`[5_H, 15_H, 24_H]`, with ALL BSM colored, doubly-charged `(1, 3, 1)`, and
     uncolored scalars `≥ 1 TeV`), `8` unifies & survives Super-K under BOTH fixed and free mixing
     (`[15_H, 24_H, 45_H]` with all BSM scalars `≥ 1 TeV` and `[5_H, 15_H, 24_H, 45_H]` with all
     colored & doubly-charged scalars `≥ 1 TeV`, zero light proton-decay mediators, and formal
     `M_Z` lower bound on uncolored singly- or neutrally-charged EW scalars).
     - *Scope of `SU(5)` exclusions:* `[5_H, 24_H]` impossibility (`4` models) and `[5_H, 15_H, 24_H]`
       fixed-mixing exclusion (`4` models) hold across **all** valid multi-scale mass hierarchies
       and the **entire** PDG 2024 gauge-coupling box; `[24_H, 45_H]` and `[5_H, 24_H, 45_H]`
       impossibility under `M_pdec ≥ 10^{12} GeV` (`8` models) is proved across all valid
       multi-scale mass hierarchies at **PDG 2024 central couplings**.
   - **1-gen `SU(5)` (`64` models):** identical 1-loop counts (`40 / 12 / 4 / 8`) with identical
     scope, kept strictly separate from 3-generation phenomenology.
   - **3-gen `SO(10)` (`64` models):** `37` unscored (non-viable vacuum), `7` two-scale `G_{422D}`
     (`54_H`-only, D-parity intact) excluded under fixed mixing / survives under free mixing,
     `20` two-scale `G_{3221}` / `G_{3221D}` (`45_H` or `210_H`) surviving Super-K under BOTH fixed
     and free mixing: `7` `45_H`-only (neither `54_H` nor `210_H`, flagged by
     `requiresTreeLevelTachyonicStabilization = true` where the `45_H + 16_H/126̄_H` 1-loop
     stabilization theorem directly applies), `2` mixed `45_H + 54_H` without `210_H` (tracked
     separately via `hasSO10Mixed45And54No210 = true`, since `54_H` adds new tree-level scalar
     potential invariants not covered by the `45_H`-only theorem), and `11` with `210_H`.
     - *Scope of `SO(10)` fixed-mixing exclusion:* the `7` `54_H`-only `G_{422D}` models'
       fixed-mixing exclusion is proved for the **minimal-ESH intermediate chain at PDG 2024
       central couplings**.
   - **1-gen `SO(10)` (`64` models):** identical 1-loop counts (`37 / 7 / 20`, with `7` `45_H`-only
     + `2` `45_H + 54_H` + `11` `210_H`), kept strictly separate.
   - **3-gen Pati–Salam (`16` models) & 1-gen Pati–Salam (`16` models):** `10` unscored (`4`
     unbroken + `6` no EWSB) and `6` viable vacuum (`noUnificationPatiSalam`, `paramsOn = 3`,
     `predictionsOn = 0`, zero gauge-mediated proton decay via `3B + L` conservation) in each
     generation cohort.
3. **Verdict-to-`(M_X, α_GUT)` Consistency (`gut_288_verdicts_consistent_with_reported_MX`) &
   Master Theorem (`gut_288_threshold_unification_master`):**
   directly connects every model's verdict label in `all288GUTReports` to `protonLifetimeYr`,
   `superKProtonLimit`, `SatisfiesFreeMixingSK2004`, and `SatisfiesFreeMixingSK2020` evaluated at
   its reported `(M_X, α_GUT)`, and packages all parameter-counting, `3B + L` conservation,
   one-step desert failure, full `SU(5)`/`SO(10)` branching completeness, `SU(5)` split-mass LP
   bounds, `SO(10)` intermediate-chain proton-decay verdicts, 288-model partition counts, and
   verdict-consistency certificates into a single master theorem.
-/

namespace EverythingIsALie.Translators.GUTThresholdUnification
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.Occam
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-- **Kernel-Verified 288-Model Partition Counts (Strict 1-Gen vs. 3-Gen Separation):**
Certifies every exact cohort count (separating the `7` `45_H`-only `SO(10)` models needing 1-loop
stabilization from the `2` mixed `45_H + 54_H` models without `210_H`), total sum
(`144` 1-gen + `144` 3-gen = `288`), universal `.modelInferred` provenance across all `288`
reports, mutual exclusivity of the `45_H`-only and `45_H + 54_H` flags, and exact equivalence
between `unscoredNonViableVacuum` and `vacuumStatus ≠ .viableSMVacuum`. -/
theorem gut_288_partition_counts :
    all288GUTModels.length = 288 ∧
    (all288GUTReports.filter fun r => r.nGen == 1).length = 144 ∧
    (all288GUTReports.filter fun r => r.nGen == 3).length = 144 ∧
    cohortSummary .su5 3 = ⟨64, 40, 32, 8, 24, 0, 12, 4, 8, 0, 0⟩ ∧
    cohortSummary .su5 1 = ⟨64, 40, 32, 8, 24, 0, 12, 4, 8, 0, 0⟩ ∧
    cohortSummary .so10 3 = ⟨64, 37, 37, 0, 27, 0, 0, 7, 20, 7, 2⟩ ∧
    cohortSummary .so10 1 = ⟨64, 37, 37, 0, 27, 0, 0, 7, 20, 7, 2⟩ ∧
    cohortSummary .patiSalam 3 = ⟨16, 10, 4, 6, 6, 6, 0, 0, 0, 0, 0⟩ ∧
    cohortSummary .patiSalam 1 = ⟨16, 10, 4, 6, 6, 6, 0, 0, 0, 0, 0⟩ ∧
    all288GUTReports.all (fun r => r.gaugeCouplingProvenance.isModelInferred) = true ∧
    all288GUTReports.all (fun r =>
      !(r.requiresTreeLevelTachyonicStabilization && r.hasSO10Mixed45And54No210)) = true ∧
    all288GUTReports.all (fun r =>
      (r.verdict == .unscoredNonViableVacuum) == (r.vacuumStatus != .viableSMVacuum)) = true ∧
    all288GUTReports.all (fun r =>
      r.vacuumStatus != .viableSMVacuum ||
      (r.outputParamsOnCouplings == 3 && r.testedCouplingPredictions == 0)) = true := by
  decide +kernel

/-- **Direct Verdict-to-`(M_X, α_GUT)` Consistency Across All 288 Audited Models:**
For every report `r ∈ all288GUTReports`:
1. Whenever `r.verdict = .unifiesExcludedFixedSurvivesFree`, `r.achievedTauX = some τX` and
   `r.alphaGUTInv = some aInv` such that `massOfTau τX` **fails** fixed-mixing `superKProtonLimit`
   (`protonLifetimeYr (massOfTau τX) (1 / aInv) < superKProtonLimit.bound`) AND **satisfies** both
   `SatisfiesFreeMixingSK2004 (massOfTau τX) (1 / aInv)` and
   `SatisfiesFreeMixingSK2020 (massOfTau τX) (1 / aInv)`, with matching boolean flags.
2. Whenever `r.verdict = .unifiesSurvivesBothMixings`, `r.achievedTauX = some τX` and
   `r.alphaGUTInv = some aInv` such that `massOfTau τX` **satisfies** fixed-mixing
   `superKProtonLimit` (`superKProtonLimit.bound ≤ protonLifetimeYr (massOfTau τX) (1 / aInv)`)
   AND both free-mixing bounds, with matching boolean flags. -/
theorem gut_288_verdicts_consistent_with_reported_MX :
    ∀ r ∈ all288GUTReports,
      (r.verdict = .unifiesExcludedFixedSurvivesFree →
        ∃ τX aInv : ℚ,
          r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
          r.survivesSuperKFixedMixing = false ∧ r.survivesSuperKFreeMixing = true ∧
          protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) < (superKProtonLimit.bound : ℝ) ∧
          ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
          SatisfiesFreeMixingSK2004 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
          SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
      (r.verdict = .unifiesSurvivesBothMixings →
        ∃ τX aInv : ℚ,
          r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
          r.survivesSuperKFixedMixing = true ∧ r.survivesSuperKFreeMixing = true ∧
          (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
          superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
          SatisfiesFreeMixingSK2004 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
          SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) := by
  have hall : all288GUTReports.all reportHasCertifiedBounds = true := by decide +kernel
  intro r hr
  have hcert : reportHasCertifiedBounds r = true := List.all_eq_true.mp hall r hr
  constructor
  · intro hv
    unfold reportHasCertifiedBounds at hcert
    rw [hv] at hcert
    cases hτ : r.achievedTauX with
    | none => rw [hτ] at hcert; simp at hcert
    | some τX =>
      cases hα : r.alphaGUTInv with
      | none => rw [hτ, hα] at hcert; simp at hcert
      | some aInv =>
        rw [hτ, hα] at hcert
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcert
        rcases hcert with ⟨⟨⟨⟨⟨hfix, hfree⟩, hτLo⟩, hτHi⟩, hαLo⟩, hαHi⟩
        have hτLoR : (454 / 100 : ℝ) ≤ (τX : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr hτLo; push_cast at this; exact this
        have hτHiR : (τX : ℝ) ≤ 4935 / 1000 := by
          have := (Rat.cast_le (K := ℝ)).mpr hτHi; push_cast at this; exact this
        have hαLoR : (25 : ℝ) ≤ (aInv : ℝ) := by exact_mod_cast hαLo
        have hαHiR : (aInv : ℝ) ≤ 59 := by exact_mod_cast hαHi
        have hfail := tauX_le_4935_1000_fails_fixedMixing hτHiR (by linarith) hαHiR
        have hfreeOK := tauX_ge_454_100_survives_freeMixing hτLoR hαLoR
        exact ⟨τX, aInv, rfl, rfl, hfix, hfree,
          lt_of_not_ge ((superK_satisfiedBy_iff _).not.mp hfail), hfail, hfreeOK.1, hfreeOK.2⟩
  · intro hv
    unfold reportHasCertifiedBounds at hcert
    rw [hv] at hcert
    cases hτ : r.achievedTauX with
    | none => rw [hτ] at hcert; simp at hcert
    | some τX =>
      cases hα : r.alphaGUTInv with
      | none => rw [hτ, hα] at hcert; simp at hcert
      | some aInv =>
        rw [hτ, hα] at hcert
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
        rcases hcert with ⟨⟨hfix, hfree⟩, hbranch⟩
        have hsurv :
            superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
            SatisfiesFreeMixingSK2004 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
            SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) := by
          rcases hbranch with ⟨hτLo, hαLo⟩ | ⟨hτLo, hαLo⟩
          · have hτLoR : (14507 / 2900 : ℝ) ≤ (τX : ℝ) := by
              have := (Rat.cast_le (K := ℝ)).mpr hτLo; push_cast at this; exact this
            exact tauX_ge_14507_2900_survives_fixedMixing hτLoR (by exact_mod_cast hαLo)
          · have hτLoR : (505 / 100 : ℝ) ≤ (τX : ℝ) := by
              have := (Rat.cast_le (K := ℝ)).mpr hτLo; push_cast at this; exact this
            exact tauX_ge_505_100_survives_fixedMixing hτLoR (by exact_mod_cast hαLo)
        exact ⟨τX, aInv, rfl, rfl, hfix, hfree,
          (superK_satisfiedBy_iff _).mp hsurv.1, hsurv.1, hsurv.2.1, hsurv.2.2⟩

/-- **Non-Vacuous Concrete Benchmark Audit Verification:**
Verifies concrete benchmark models from `MultiGroupOccamMenu`:
- `su5MinimalModel` (`[5_H]`, 1-gen): `unscoredNonViableVacuum` (`unbrokenGUT`);
- `su5Broken3Gen` (`[5_H, 24_H]`, 3-gen minimal Georgi–Glashow): `cannotUnifyUnderPdecFloor`;
- `su5Broken3NuR3Gen` (`[5_H, 24_H] + 3 ν_R`, 3-gen): `cannotUnifyUnderPdecFloor`;
- `so10Realistic3Gen` (`[10_H, 126̄_H, 45_H]`, 3-gen): `unifiesSurvivesBothMixings`,
  `requiresTreeLevelTachyonicStabilization = true`, `hasSO10Mixed45And54No210 = false`;
- `so10Realistic210_3Gen` (`[10_H, 126̄_H, 210_H]`, 3-gen): `unifiesSurvivesBothMixings`,
  `requiresTreeLevelTachyonicStabilization = false`, `hasSO10Mixed45And54No210 = false`;
- `so10Witten3Gen` (`[10_H, 16_H, 45_H]`, 3-gen): `unifiesSurvivesBothMixings`,
  `requiresTreeLevelTachyonicStabilization = true`, `hasSO10Mixed45And54No210 = false`;
- `psRealistic3GenModel` (`3 × ((4,2,1)+(4̄,1,2)) + (1,2,2)+(10,1,3)+(15,1,1)`):
  `noUnificationPatiSalam`, `paramsOn = 3`, `predictionsOn = 0`. -/
theorem gut_288_benchmark_sanity :
    (auditGUTUnification su5MinimalModel).verdict = .unscoredNonViableVacuum ∧
    (auditGUTUnification su5Broken3Gen).verdict = .cannotUnifyUnderPdecFloor ∧
    (auditGUTUnification su5Broken3NuR3Gen).verdict = .cannotUnifyUnderPdecFloor ∧
    (auditGUTUnification so10Realistic3Gen).verdict = .unifiesSurvivesBothMixings ∧
    (auditGUTUnification so10Realistic3Gen).requiresTreeLevelTachyonicStabilization = true ∧
    (auditGUTUnification so10Realistic3Gen).hasSO10Mixed45And54No210 = false ∧
    (auditGUTUnification so10Realistic210_3Gen).verdict = .unifiesSurvivesBothMixings ∧
    (auditGUTUnification so10Realistic210_3Gen).requiresTreeLevelTachyonicStabilization = false ∧
    (auditGUTUnification so10Realistic210_3Gen).hasSO10Mixed45And54No210 = false ∧
    (auditGUTUnification so10Witten3Gen).verdict = .unifiesSurvivesBothMixings ∧
    (auditGUTUnification so10Witten3Gen).requiresTreeLevelTachyonicStabilization = true ∧
    (auditGUTUnification psRealistic3GenModel).verdict = .noUnificationPatiSalam ∧
    (auditGUTUnification psRealistic3GenModel).outputParamsOnCouplings = 3 ∧
    (auditGUTUnification psRealistic3GenModel).testedCouplingPredictions = 0 := by
  decide +kernel

/-- **Master Theorem for the 288-Model GUT Threshold-Unification & Proton-Decay Audit:**
Packages every core certificate directly into its conjuncts:
1. Output-side parameter-count collapse (`paramsOn = 2 → 3`) under a single free threshold scale
   or Pati–Salam matching, together with Pati–Salam `3B + L` gauge-mediated proton stability
   (`patiSalam_gauge_conserves_3B_plus_L`);
2. Universal one-step desert failure across the entire PDG 2024 box and every `n_g : ℕ`;
3. First-principles GUT completeness (`dim`, `Tr(Y) = 0`, `T₃ = T₂ = T₁^{GUT} = T_G`) across ALL
   `SU(5)` (`1, 5, 10, 15, 24, 40, 45, 50, 75`) and `SO(10)` (`10, 16, 45, 54, 120, 126̄, 210`)
   irreps (`all_su5_and_so10_branchings_complete`) plus `SU(5)` scalar-fragment completeness and
   the `1 TeV` LHC floor on all `15_H` fragments including doubly-charged `(1, 3, 1)`
   (`su5_scalar_fragment_completeness`);
4. Universal multi-scale LP bounds and feasible witnesses for all four `SU(5)` scalar sectors
   (`su5_minimal_5_24_impossible_all_hierarchies`, `su5_45_without_15_impossible_with_pdec_floor`,
   `su5_5_15_24_excluded_fixed_survives_free`, `su5_15_45_survives_both_mixings`);
5. Exact two-scale `SO(10)` intermediate-chain proton-decay verdicts under both fixed and free
   fermion mixing (`so10_intermediate_proton_decay_verdicts`);
6. Complete kernel-verified 288-model partition counts separating 1-gen (`144`) vs. 3-gen (`144`)
   and separating `7` `45_H`-only from `2` `45_H + 54_H` `SO(10)` models (`gut_288_partition_counts`),
   together with direct verdict-to-`(M_X, α_GUT)` consistency across all `288` audited reports
   (`gut_288_verdicts_consistent_with_reported_MX`). -/
theorem gut_288_threshold_unification_master :
    (paramsOn (oneStepGUTMap fun i => (smBeta1OfGen 3 i : ℝ)) Set.univ = 2 ∧
     paramsOn (thresholdSplitGUTMap (fun i => (smBeta1OfGen 3 i : ℝ)) ![0, 1 / 3, 0]) Set.univ = 3 ∧
     paramsOn (patiSalamMatchMap (fun i => (smBeta1OfGen 3 i : ℝ)) 4) Set.univ = 3 ∧
     ((3 * (1 / 3 : ℚ) + 0 = 1 ∧ 3 * (0 : ℚ) + 1 = 1) ∧
      ((3 * (1 / 3 : ℚ) + 0) - (3 * (0 : ℚ) + 1) = 0) ∧
      (3 * (0 - 1 : ℚ) + ((-1) - 0) = -4 ∧ (-4 : ℚ) ≠ 0))) ∧
    (∀ nGen : ℕ, ∀ {a3 a2 a1 : ℚ}, InPDG2024GaugeBox a3 a2 a1 →
      smBRatio nGen = 115 / 218 ∧
      2000 < ((oneStepAlphaSPred a1 a2 - pdg2024AlphaSMean) / pdg2024AlphaSSigma) ^ 2 ∧
      massOfTau (oneStepTauX a1 a2 : ℝ) < 2 * 10 ^ 13 ∧
      ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (oneStepTauX a1 a2 : ℝ)) (1 / 40)) ∧
      ¬ SatisfiesFreeMixingSK2004 (massOfTau (oneStepTauX a1 a2 : ℝ)) (1 / 40) ∧
      ¬ SatisfiesFreeMixingSK2020 (massOfTau (oneStepTauX a1 a2 : ℝ)) (1 / 40)) ∧
    ((isCompleteSMBranching su5ToSM_1 su5_1 = true ∧
      isCompleteSMBranching su5ToSM_5 su5_5 = true ∧
      isCompleteSMBranching su5ToSM_10 su5_10 = true ∧
      isCompleteSMBranching su5ToSM_15 su5_15 = true ∧
      isCompleteSMBranching su5ToSM_24 su5_24 = true ∧
      isCompleteSMBranching su5ToSM_40 su5_40 = true ∧
      isCompleteSMBranching su5ToSM_45 su5_45 = true ∧
      isCompleteSMBranching su5ToSM_50 su5_50 = true ∧
      isCompleteSMBranching su5ToSM_75 su5_75 = true) ∧
     (isCompleteSMBranching so10ToSM_10 so10_10 = true ∧
      isCompleteSMBranching so10ToSM_16 so10_16 = true ∧
      isCompleteSMBranching so10ToSM_45 so10_45 = true ∧
      isCompleteSMBranching so10ToSM_54 so10_54 = true ∧
      isCompleteSMBranching so10ToSM_120 so10_120 = true ∧
      isCompleteSMBranching so10ToSM_126bar so10_126 = true ∧
      isCompleteSMBranching so10ToSM_210 so10_210 = true) ∧
     (sumDeltaBeta1 su5Frags_5 = (1 / 6, 1 / 6, 1 / 6) ∧
      sumDeltaBeta1 su5Frags_15 = (7 / 6, 7 / 6, 7 / 6) ∧
      sumDeltaBeta1 su5Frags_24 = (5 / 6, 5 / 6, 5 / 6) ∧
      sumDeltaBeta1 (su5Frags_45 false) = (4, 4, 4) ∧
      su5Frags_15.all (fun f => f.tauMin == coloredColliderTauMin) = true)) ∧
    ((∀ (enforcePdec : Bool) (nGen : ℕ) {a3Inv a2Inv a1Inv : ℚ},
        InPDG2024GaugeBox a3Inv a2Inv a1Inv →
        ∀ (aGInv tauX : ℚ) (dtau : Fin (su5SplittableFragments true false true false).length → ℚ),
          ¬ IsValidFragmentHierarchy (su5SplittableFragments true false true false) enforcePdec
              a1Inv a2Inv a3Inv nGen aGInv tauX dtau) ∧
     ((∀ (nGen : ℕ) (aGInv tauX : ℚ)
          (dtau : Fin (su5SplittableFragments true false true true).length → ℚ),
        ¬ IsValidFragmentHierarchy (su5SplittableFragments true false true true) true
            (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
            nGen aGInv tauX dtau) ∧
      (∀ (nGen : ℕ) (aGInv tauX : ℚ)
          (dtau : Fin (su5SplittableFragments false false true true).length → ℚ),
        ¬ IsValidFragmentHierarchy (su5SplittableFragments false false true true) true
            (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
            nGen aGInv tauX dtau) ∧
      (∃ dtau : Fin (su5SplittableFragments false false true true).length → ℚ,
        IsValidFragmentHierarchy (su5SplittableFragments false false true true) false
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          3 (1040249 / 31600) (82161 / 15800) dtau)) ∧
     ((∀ (enforcePdec : Bool) (nGen : ℕ) {a3Inv a2Inv a1Inv : ℚ},
        InPDG2024GaugeBox a3Inv a2Inv a1Inv →
        ∀ (aGInv tauX : ℚ) (dtau : Fin (su5SplittableFragments true true true false).length → ℚ),
          IsValidFragmentHierarchy (su5SplittableFragments true true true false) enforcePdec
            a1Inv a2Inv a3Inv nGen aGInv tauX dtau →
          tauX ≤ 462 / 100 ∧
          (aGInv ≤ 60 →
            ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (tauX : ℝ)) (1 / (aGInv : ℝ))))) ∧
      (∃ dtau : Fin (su5SplittableFragments true true true false).length → ℚ,
        IsValidFragmentHierarchy (su5SplittableFragments true true true false) true
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          3 (36241 / 960) (7273 / 1600) dtau ∧
        (∀ k, dtau k ≤ 7273 / 1600 - coloredColliderTauMin) ∧
        SatisfiesFreeMixingSK2004 (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ)) ∧
        SatisfiesFreeMixingSK2020 (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ)) ∧
        ¬ superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau ((7273 / 1600 : ℚ) : ℝ)) (1 / ((36241 / 960 : ℚ) : ℝ))))) ∧
     ((∃ dtau : Fin (su5SplittableFragments false true true true).length → ℚ,
        IsValidFragmentHierarchy (su5SplittableFragments false true true true) true
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          3 (143897 / 4600) (6231 / 1150) dtau ∧
        (∀ k, dtau k ≤ 6231 / 1150 - coloredColliderTauMin) ∧
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ))) ∧
        SatisfiesFreeMixingSK2004 (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ)) ∧
        SatisfiesFreeMixingSK2020 (massOfTau ((6231 / 1150 : ℚ) : ℝ)) (1 / ((143897 / 4600 : ℚ) : ℝ))) ∧
      (∃ dtau : Fin (su5SplittableFragments true true true true).length → ℚ,
        IsValidFragmentHierarchy (su5SplittableFragments true true true true) true
          (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) (pdg2024AlphaInvCentral 2)
          3 (273169 / 8700) (14507 / 2900) dtau ∧
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ))) ∧
        SatisfiesFreeMixingSK2004 (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ)) ∧
        SatisfiesFreeMixingSK2020 (massOfTau ((14507 / 2900 : ℚ) : ℝ)) (1 / ((273169 / 8700 : ℚ) : ℝ))))) ∧
    ((∀ c ∈ ([.g422D_126_real10, .g422D_126_no10, .g422D_16_real10, .g422D_16_no10] :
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
          SatisfiesFreeMixingSK2020 (massOfTau (s.tauX : ℝ)) (1 / (s.alphaGUTInv : ℝ)))) ∧
    ((cohortSummary .su5 3 = ⟨64, 40, 32, 8, 24, 0, 12, 4, 8, 0, 0⟩ ∧
      cohortSummary .su5 1 = ⟨64, 40, 32, 8, 24, 0, 12, 4, 8, 0, 0⟩ ∧
      cohortSummary .so10 3 = ⟨64, 37, 37, 0, 27, 0, 0, 7, 20, 7, 2⟩ ∧
      cohortSummary .so10 1 = ⟨64, 37, 37, 0, 27, 0, 0, 7, 20, 7, 2⟩ ∧
      cohortSummary .patiSalam 3 = ⟨16, 10, 4, 6, 6, 6, 0, 0, 0, 0, 0⟩ ∧
      cohortSummary .patiSalam 1 = ⟨16, 10, 4, 6, 6, 6, 0, 0, 0, 0, 0⟩) ∧
     (∀ r ∈ all288GUTReports,
       (r.verdict = .unifiesExcludedFixedSurvivesFree →
         ∃ τX aInv : ℚ,
           r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
           r.survivesSuperKFixedMixing = false ∧ r.survivesSuperKFreeMixing = true ∧
           protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) < (superKProtonLimit.bound : ℝ) ∧
           ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
           SatisfiesFreeMixingSK2004 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
           SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
       (r.verdict = .unifiesSurvivesBothMixings →
         ∃ τX aInv : ℚ,
           r.achievedTauX = some τX ∧ r.alphaGUTInv = some aInv ∧
           r.survivesSuperKFixedMixing = true ∧ r.survivesSuperKFreeMixing = true ∧
           (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
           superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))) ∧
           SatisfiesFreeMixingSK2004 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ)) ∧
           SatisfiesFreeMixingSK2020 (massOfTau (τX : ℝ)) (1 / (aInv : ℝ))))) := by
  refine ⟨⟨oneStep_and_params_sanity.2.1.1, oneStep_and_params_sanity.2.2.1.1,
      oneStep_and_params_sanity.2.2.2.1, patiSalam_gauge_conserves_3B_plus_L⟩,
    fun nGen {_ _ _} hBox => ?_,
    ⟨all_su5_and_so10_branchings_complete.1, all_su5_and_so10_branchings_complete.2.2,
     ⟨su5_scalar_fragment_completeness.1.2, su5_scalar_fragment_completeness.2.1.2,
      su5_scalar_fragment_completeness.2.2.1.2, su5_scalar_fragment_completeness.2.2.2.1.2,
      su5_scalar_fragment_completeness.2.2.2.2.2⟩⟩,
    ⟨fun ef nGen {_ _ _} hBox aG tauX dtau =>
        su5_minimal_5_24_impossible_all_hierarchies ef nGen hBox aG tauX dtau,
     su5_45_without_15_impossible_with_pdec_floor,
     su5_5_15_24_excluded_fixed_survives_free,
     su5_15_45_survives_both_mixings⟩,
    so10_intermediate_proton_decay_verdicts,
    ⟨⟨gut_288_partition_counts.2.2.2.1, gut_288_partition_counts.2.2.2.2.1,
      gut_288_partition_counts.2.2.2.2.2.1, gut_288_partition_counts.2.2.2.2.2.2.1,
      gut_288_partition_counts.2.2.2.2.2.2.2.1, gut_288_partition_counts.2.2.2.2.2.2.2.2.1⟩,
     gut_288_verdicts_consistent_with_reported_MX⟩⟩
  have hf := oneStepDesert_universal_failure nGen hBox
  exact ⟨hf.1.1, hf.2.1.2.2, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩

end EverythingIsALie.Translators.GUTThresholdUnification
