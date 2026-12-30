/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.Unified360OccamV2Reports
import EverythingIsALie.Occam.Runs.Unified360Occam.Unified360OccamMaster

/-!
# Unified 360-Model Occam V2 Master: Proved Joint `Obs 9` Ranking, 22-Model 2-Loop `SO(10)` Audit, and Correlated `Obs 9` Kraft Control

Unifies and certifies all three V2 extensions over the full `360`-model multi-group menu
(`multiGroupStructuralMenu.models`):

1. **Single-Joint-Map Proved `Obs 9` `paramsOn` Ranking Across ALL `118` Fixed- and `140`
   Free-Mixing Survivors:**
   every surviving model carries a proved `Parameters.paramsOn` value on ONE single joint physical
   map targeting `Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]` (never summing
   separate counts). Three free gauge couplings already give `paramsOn ≥ 3`, and `SM_3` reaches
   `3` (`predictionsOn = 6`, `140` bits); all `68` fixed-mixing (`90` free-mixing) surviving GUT
   and Pati–Salam models have strictly `paramsOn ≥ 4 > 3` (`4` for `16_H`-only `SO(10)` [`ε = 0`],
   `5` for bidoublet `SO(10)` [`ε = 0`], `6` for split `SU(5)` `[5,15,24]`/`[15,24,45]` and viable
   Pati–Salam [`ε = 0`], `8` for `SU(5)` `[5,15,24,45]`), and all `8` broken `U(1)_X` models have
   `paramsOn = 6`. No unified model reaches `3`.
   The algorithmic selector `selectMinimalObs9WinnerV2` (zero hardcoded model index) selects `SM_3`
   across 1-loop fixed (`118`), 1-loop free (`140`), and gauge-only 2-loop fixed (`106`) views,
   breaking the `3` sterile-`ν_R` ties at `paramsOn = 3` strictly by prefix-free description length
   `L(m)` (`140 < 145–147`), NOT by an `Obs 9` prediction.
2. **Full 22-Model Three-Way Two-Loop `SO(10) G_{3221D}` Audit:**
   across all `22` `SO(10) G_{3221D}` models (`11` `n_g = 1` + `11` `n_g = 3`), accounting for
   omitted top-Yukawa `y_t` and `O(1)` heavy-threshold matching uncertainties via a 3-way verdict
   (`allowed` / `excluded` / `undecided`) yields `8 allowed` (`3 + 5`), `0 excluded`, and
   `14 undecided` (`8 + 6`) at `±0.30` and `±0.41` decade half-bands (shifting smoothly to
   `6 allowed / 0 excluded / 16 undecided` at `±0.50` decades; `12` flip at the pure gauge-only
   central point and `22/22` survive free mixing, with `SU(5) [5, 15, 24]` serving as a
   non-vacuous `.excluded` witness). The gauge-only `n_g = 1` vs. `n_g = 3` shift is strictly a
   model-prediction difference, NOT a data preference for `n_g = 3`.
3. **Correlated `Obs 9` Kraft False-Positive Control (`modelInferred`) vs. `rawDirect` Neutrality:**
   `tubeVol B T = volume (B ∩ T) / volume B` is the probability a random point in the stated prior
   box `B` lands in the tolerance region `T` (NOT the probability the model is wrong), and
   "pre-registered" means only that the scoring rule and prior box were fixed before the run (the
   measurements were already known). Incorporating the exact correlated `(S, T)` (`ρ_{ST} = +0.92`)
   and `(κ_V, κ_F)` (`ρ_{VF} = +0.39`) ellipses via a `det = 1` shear gives `tubeVol ≤ (5/1000)/W^6`
   and `tubeVol ≥ (2/(100·W))^6` across all three prior boxes `W ∈ {2, 10, 100}`, proving honestly
   that **0 / 118** fixed-mixing (**0 / 140** free-mixing) survivors beat `(1/40) · 2^{-L(m)}`
   from `Obs 9` alone (while Stage-2 Kraft filtering enforces FWE `< 1/40`, combining with
   `rawDirect` to `< 1/20`).
   Separately, `77 / 118` fixed-mixing survivors beat `(1/40) · 2^{-L(m)}` in `rawDirect` from
   **electrical neutrality alone** (`exactZeroDials`, `descriptionBits ≤ 170`, including the `3`
   sterile-`ν_R` models at `paramsOn = 3`, while `SM_3` itself has `oneFreeBmLDial` without `ν_R`
   so `rawDirectBeatsMDLAlpha0025 = false` for `SM_3`). Any numerical product of neutrality with
   `(5/1000)/W^6` is decided by electrical neutrality alone, does not test the 9 continuous
   observables, and is not a joint `Obs 12` prior/region construction.
-/

open MeasureTheory Set
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360 EverythingIsALie.Occam.Unified360Occam

namespace EverythingIsALie.Occam.Unified360V2

/-- Reference `SM_3` V2 report entry (computed from `mkV2ModelReport`, never hardcoded into
`selectMinimalObs9WinnerV2`). -/
def sm3V2Reference : Unified360V2ModelReport :=
  mkV2ModelReport sm3GenModel sm3UnifiedReference

/-- **Kernel-Verified 360-Model V2 Summary & Algorithmic Winner Selection Theorem:**
verifies `all360ReportsV2.length = 360`, exact partition counts across all views (including all
`77` fixed-mixing survivors beating `rawDirect` neutrality Kraft and the `3` sterile-`ν_R`
models satisfying both `paramsOn = 3` and `rawDirect` neutrality Kraft), and algorithmic selection
of `SM_3` (`globalIdx = 1`, `paramsOn = 3`, `predictionsOn = 6`, `descriptionBits = 140`) with
zero hardcoded winner index. -/
theorem unified_360_v2_summary_and_winner :
    all360ReportsV2.length = 360 ∧
    summarizeV2 all360ReportsV2 =
      ⟨360, 118, 140, 106, 68, 90, 118, 140, 4, 114, 90, 22, 8, 0, 14, 12, 0, 77, 3⟩ ∧
    selectMinimalObs9WinnerV2 (·.fixedMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
    selectMinimalObs9WinnerV2 (·.freeMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
    selectMinimalObs9WinnerV2 gaugeOnly2LoopFixedOutcome all360ReportsV2 = some sm3V2Reference ∧
    sm3V2Reference.globalIdx = 1 ∧
    sm3V2Reference.provedObs9ParamsOn = some 3 ∧
    sm3V2Reference.provedObs9PredictionsOn = some 6 ∧
    sm3V2Reference.descriptionBits = 140 ∧
    sm3V2Reference.beatsKraftObs9Alone = false ∧
    sm3V2Reference.survivesFixedAndBeatsRawDirectNeutralityKraft = false ∧
    sm3V2Reference.minimalObs9AndBeatsRawDirectNeutralityKraft = false := by
  decide +kernel

private def checkAllTwoLoopMatches (tls : List SO10TwoLoopModelReport)
    (rs : List Unified360V2ModelReport) : Bool :=
  rs.all fun r =>
    r.so10TwoLoopVerdict3 == (tls.find? fun t => t.globalIdx == r.globalIdx).map (·.verdictPrimary)

private lemma all360ReportsV2_twoLoop_matches :
    checkAllTwoLoopMatches all22SO10G3221DTwoLoopReports all360ReportsV2 = true := by
  decide +kernel

private lemma all360V2_validity_and_coverage :
    ((all360ModelsReducible.zip all360UnifiedReports).all fun (m, base) =>
      (match classifyJointObs9Class m with
       | some cls => cls.isMenuValid
       | none => true) &&
      (if base.freeMixingOutcome == .surviving then (provedObs9ParamsOnOfModel m).isSome else true) &&
      (if base.fixedMixingOutcome == .surviving then (provedObs9ParamsOnOfModel m).isSome else true)) = true := by
  decide +kernel

/-- **Complete Index-by-Index 360-Model V2 Consistency Theorem (`∀ i < 360`):**
links EVERY row `all360ReportsV2[i]` directly to `multiGroupStructuralMenu.models[i]`,
`all360UnifiedReports[i]`, the literal single-joint-map `Parameters.paramsOn` theorem
(`jointObs9Class_paramsOn_exact`), the 22-model 2-loop `SO(10) G_{3221D}` audit
(`lookupSO10G3221DTwoLoopReport`), and the multi-box correlated `Obs 9` Kraft theorem
(`obs9_kraft_no_survivor_beats_alone_across_boxes`). -/
theorem unified_360_v2_reports_consistent :
    ∀ i < 360,
      match multiGroupStructuralMenu.models[i]?, all360UnifiedReports[i]?, all360ReportsV2[i]? with
      | some m, some base, some r =>
          r = mkV2ModelReport m base ∧
          r.globalIdx = i ∧
          (∀ p : ℕ, r.provedObs9ParamsOn = some p →
            ∃ cls : JointObs9ModelClass,
              classifyJointObs9Class m = some cls ∧
              cls.isMenuValid = true ∧
              cls.actualParamsOn = p ∧
              r.provedObs9PredictionsOn = some (9 - p)) ∧
          (r.freeMixing1LoopOutcome = .surviving → r.provedObs9ParamsOn.isSome = true) ∧
          (r.fixedMixing1LoopOutcome = .surviving → r.provedObs9ParamsOn.isSome = true) ∧
          r.so10TwoLoopVerdict3 =
            (lookupSO10G3221DTwoLoopReport i).map SO10TwoLoopModelReport.verdictPrimary ∧
          r.beatsKraftObs9Alone = false ∧
          r.survivesFixedAndBeatsRawDirectNeutralityKraft =
            (base.fixedMixingOutcome == .surviving && base.rawDirectBeatsMDLAlpha0025) ∧
          r.minimalObs9AndBeatsRawDirectNeutralityKraft =
            (r.provedObs9ParamsOn == some 3 && r.survivesFixedAndBeatsRawDirectNeutralityKraft) ∧
          (∀ W ∈ ([2, 10] : List ℝ),
            ENNReal.ofReal (modelAlphaShare alphaModelInferredFixedView m : ℝ) <
              volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W)) ∧
          (r.freeMixing1LoopOutcome = .surviving →
            ∀ W ∈ ([2, 10, 100] : List ℝ),
              ENNReal.ofReal (modelAlphaShare alphaModelInferredFixedView m : ℝ) <
                volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W))
      | _, _, _ => False := by
  have hmodels : multiGroupStructuralMenu.models = all360ModelsReducible :=
    multiGroup_360_post_tree_level_coverage.1
  have hbaseAll := unified_360_reports_consistent.1
  have hkraftAll := obs9_kraft_no_survivor_beats_alone_across_boxes.2.1
  have hkraftSurv := obs9_kraft_no_survivor_beats_alone_across_boxes.2.2
  intro i hi
  have hbi := hbaseAll i hi
  cases hm : multiGroupStructuralMenu.models[i]? with
  | none => rw [hm] at hbi; exact False.elim hbi
  | some m =>
      cases hb : all360UnifiedReports[i]? with
      | none => rw [hm, hb] at hbi; exact False.elim hbi
      | some base =>
          rw [hm, hb] at hbi
          have hmRed : all360ModelsReducible[i]? = some m := by rwa [← hmodels]
          have hzipI : (all360ModelsReducible.zip all360UnifiedReports)[i]? = some (m, base) := by
            rw [List.zip, List.getElem?_zipWith, hmRed, hb]
          have hrI : all360ReportsV2[i]? = some (mkV2ModelReport m base) := by
            unfold all360ReportsV2
            rw [List.getElem?_map, hzipI]; rfl
          rw [hrI]
          set r := mkV2ModelReport m base with hrEq
          have hidx : r.globalIdx = i := hbi.1
          have hmMem : m ∈ multiGroupStructuralMenu.models := List.mem_of_getElem? hm
          have hval := List.all_eq_true.mp all360V2_validity_and_coverage (m, base) (List.mem_of_getElem? hzipI)
          simp only [Bool.and_eq_true] at hval
          rcases hval with ⟨⟨hvalid, hfree⟩, hfix⟩
          have htlMatch := List.all_eq_true.mp all360ReportsV2_twoLoop_matches r (List.mem_of_getElem? hrI)
          simp only [beq_iff_eq] at htlMatch
          refine ⟨rfl, hidx, ?_, ?_, ?_, ?_, rfl, rfl, rfl,
            fun W hW => hkraftAll W hW m hmMem, fun hfs W hW => ?_⟩
          · intro p hp
            dsimp only [r, mkV2ModelReport, provedObs9ParamsOnOfModel] at hp
            cases hcls : classifyJointObs9Class m with
            | none => simp [hcls] at hp
            | some cls =>
                rw [hcls] at hvalid
                simp only [hcls, Option.map_some, Option.some.injEq] at hp
                refine ⟨cls, rfl, hvalid, ?_, ?_⟩
                · rw [jointObs9Class_paramsOn_exact cls hvalid, hp]
                · simp [r, mkV2ModelReport, provedObs9ParamsOnOfModel, hcls, hp]
          · intro hfs
            have hfs' : base.freeMixingOutcome = .surviving := hfs
            simp only [hfs', beq_self_eq_true, ↓reduceIte] at hfree
            exact hfree
          · intro hfs
            have hfs' : base.fixedMixingOutcome = .surviving := hfs
            simp only [hfs', beq_self_eq_true, ↓reduceIte] at hfix
            exact hfix
          · rw [htlMatch, hidx]; rfl
          · have hpairMem : (m, base) ∈ (multiGroupStructuralMenu.models.zip all360UnifiedReports).filter
                (fun (_, b) => b.freeMixingOutcome == .surviving) := by
              rw [List.mem_filter, hmodels]
              refine ⟨List.mem_of_getElem? hzipI, ?_⟩
              have hfs' : base.freeMixingOutcome = .surviving := hfs
              dsimp only; rw [hfs']; rfl
            exact (hkraftSurv (m, base) hpairMem).2 W hW

/-- **Unified 360-Model Occam V2 Master Theorem:**
bundles all verified V2 components into a single top-level certificate:
1. Complete `360`-model V2 summary (`118` fixed / `140` free / `106` gauge-only-2-loop-fixed
   survivors, ALL `118` / `140` carrying proved single-joint-map `Obs 9` `paramsOn`, `SM_3`
   algorithmically selected as unique winner at `paramsOn = 3, predictionsOn = 6, 140` bits);
2. Complete proved `Obs 9` ranking (`all_118_fixed_and_140_free_survivors_obs9_paramsOn_ranking`:
   all `68` / `90` surviving GUT & Pati–Salam models have `paramsOn ≥ 4 > 3` [`ε = 0` for `SO(10)`
   and Pati–Salam], ties at `3` are strictly the `3` sterile-`ν_R` models broken by description
   length `L(m)`);
3. Full `22`-model 3-way 2-loop `SO(10) G_{3221D}` audit (`8 allowed / 0 excluded / 14 undecided`
   at `±0.30` / `±0.41` dec, `6 allowed / 0 excluded / 16 undecided` at `±0.50` dec; `12` gauge-only
   flips; `22/22` free-mixing survival; non-vacuous `.excluded` witness `SU(5) [5, 15, 24]`);
4. Correlated `Obs 9` Kraft control across `W ∈ {2, 10, 100}` (`0 / 118` beat Kraft from `Obs 9`
   alone; separately `77 / 118` fixed-mixing survivors — including the `3` sterile-`ν_R` models at
   `paramsOn = 3` — beat `rawDirect` Kraft from electrical neutrality alone, and multiplying by
   `(5/1000)/W^6` is decided by electrical neutrality alone rather than `Obs 9`; `1/40 + 1/40 = 1/20`);
5. Complete index-by-index consistency (`unified_360_v2_reports_consistent`). -/
theorem unified_360_v2_occam_master :
    (all360ReportsV2.length = 360 ∧
     summarizeV2 all360ReportsV2 =
       ⟨360, 118, 140, 106, 68, 90, 118, 140, 4, 114, 90, 22, 8, 0, 14, 12, 0, 77, 3⟩ ∧
     selectMinimalObs9WinnerV2 (·.fixedMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 (·.freeMixing1LoopOutcome) all360ReportsV2 = some sm3V2Reference ∧
     selectMinimalObs9WinnerV2 gaugeOnly2LoopFixedOutcome all360ReportsV2 = some sm3V2Reference) ∧
    (sm3V2Reference.globalIdx = 1 ∧ sm3V2Reference.provedObs9ParamsOn = some 3 ∧
     sm3V2Reference.provedObs9PredictionsOn = some 6 ∧ sm3V2Reference.descriptionBits = 140) ∧
    (all22SO10G3221DTwoLoopReports.length = 22 ∧
     summarizeTwoLoopCohort all22SO10G3221DTwoLoopReports = ⟨22, 8, 0, 14, 12, 22⟩ ∧
     classifyTwoLoop3 repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
       repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3 twoLoopBandWide = .excluded) ∧
    ((∀ W ∈ ([2, 10] : List ℝ), ∀ m ∈ multiGroupStructuralMenu.models,
        ENNReal.ofReal (modelAlphaShare alphaModelInferredFixedView m : ℝ) <
          volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W)) ∧
     (∀ mr ∈ (multiGroupStructuralMenu.models.zip all360UnifiedReports).filter
        (fun (_, r) => r.freeMixingOutcome == .surviving),
        ∀ W ∈ ([2, 10, 100] : List ℝ),
          ENNReal.ofReal (modelAlphaShare alphaModelInferredFixedView mr.1 : ℝ) <
            volume (obs9PriorBox W ∩ obs9CorrelatedAcceptRegion) / volume (obs9PriorBox W)) ∧
     (∀ m : LieModelSpec, descriptionLength m ≤ 170 →
        ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit <
          modelAlphaShare alphaModelInferredFixedView m ∧
        ∀ W ∈ ([2, 10, 100] : List ℚ),
          ((5 / 1000 : ℚ) / W ^ 6) * ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit <
            modelAlphaShare alphaModelInferredFixedView m) ∧
     alphaRawDirectView + alphaModelInferredFixedView = preRegisteredAlpha) ∧
    (∀ i < 360,
      match multiGroupStructuralMenu.models[i]?, all360UnifiedReports[i]?, all360ReportsV2[i]? with
      | some m, some base, some r =>
          r = mkV2ModelReport m base ∧ r.globalIdx = i ∧
          (∀ p : ℕ, r.provedObs9ParamsOn = some p →
            ∃ cls : JointObs9ModelClass, classifyJointObs9Class m = some cls ∧ cls.actualParamsOn = p) ∧
          r.so10TwoLoopVerdict3 =
            (lookupSO10G3221DTwoLoopReport i).map SO10TwoLoopModelReport.verdictPrimary ∧
          r.beatsKraftObs9Alone = false ∧
          r.survivesFixedAndBeatsRawDirectNeutralityKraft =
            (base.fixedMixingOutcome == .surviving && base.rawDirectBeatsMDLAlpha0025)
      | _, _, _ => False) := by
  have hs := unified_360_v2_summary_and_winner
  have htl := so10_g3221D_22_twoLoop_audit_certified
  have hk := obs9_kraft_no_survivor_beats_alone_across_boxes
  have hc := unified_360_v2_reports_consistent
  refine ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩,
    ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩,
    ⟨htl.1.1, htl.1.2.2.2.2.2.1, htl.2.2.2⟩,
    ⟨hk.2.1, fun mr hmr W hW => (hk.2.2 mr hmr).2 W hW,
      fun m hm => neutrality_dominates_numerical_kraft_product m hm,
      by unfold alphaRawDirectView alphaModelInferredFixedView preRegisteredAlpha; norm_num⟩,
    fun i hi => ?_⟩
  have hci := hc i hi
  cases hm : multiGroupStructuralMenu.models[i]? with
  | none => rw [hm] at hci; exact hci
  | some m =>
      cases hb : all360UnifiedReports[i]? with
      | none => rw [hm, hb] at hci; exact hci
      | some base =>
          cases hr : all360ReportsV2[i]? with
          | none => rw [hm, hb, hr] at hci; exact hci
          | some r =>
              rw [hm, hb, hr] at hci
              exact ⟨hci.1, hci.2.1, fun p hp => let ⟨cls, h1, _, h3, _⟩ := hci.2.2.1 p hp; ⟨cls, h1, h3⟩,
                hci.2.2.2.2.2.1, hci.2.2.2.2.2.2.1, hci.2.2.2.2.2.2.2.1⟩

end EverythingIsALie.Occam.Unified360V2
