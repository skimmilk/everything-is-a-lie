/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.AutomatedMultiGroupOccamBase

/-!
# Automated Multi-Group, Vacuum-Checked, Global-Anomaly-Filtered Occam Run

Executes the unified automated pipeline (`evaluateAutomatedModel`) across ALL `360` perturbatively
and Witten-globally anomaly-free models in `multiGroupStructuralMenu`:
1. **Per-Family Kernel Certifications:** exact certified summaries for `SU(5)` (`128` models),
   `SO(10)` (`128` models), Pati–Salam `SU(4) × SU(2)_L × SU(2)_R` (`32` models), and 3-generation
   `U(1)_X` / `B − L` / `L_μ − L_τ` (`24` models), combining with `sm3Family_stats_certified` (`48`
   models) via `summarizeAutomatedFamily_append`.
2. **Complete 360-Model Certification (`automated_multi_group_360_certified`):**
   - `360 / 360` perturbatively & Witten-globally anomaly-free (`221` `Spin-ℤ₄`-safe);
   - `164` viable SM-preserving vacua (`152` custodial + `12` non-custodial triplet) vs. `196`
     rejected by SSB/vacuum checks (`34` `noEWSBScalar` + `146` `unbrokenGUT` + `16` `unbrokenExtraU1`);
   - `164` direct-scoreable models — strict `+12` coverage gain over `translateLieModel` (`152`
     viable scored; `174` total scored; `0` Pati–Salam scored vs. `12` Pati–Salam scored);
   - `116` direct-baseline MDL winners (`70` `Spin-ℤ₄`-safe; minimum `96` bits), `7`
     `cleanPhenoSurvivor` models (all in SM3, including 2-loop Zee–Babu), and `2` `Spin-ℤ₄`-clean
     survivors (`SM_3 + 3 ν_R + H` and `SM_3 + 3 ν_R + H + h⁺ + k⁺⁺`).
3. **Measure-Theoretic Family-Wise Error Soundness (`automated_multi_group_familyWise_sound`):**
   combines `multiGroupStructuralMenu_kraft_and_remainingAlpha` with
   `twoStage_familyWise_chanceFit_le_alpha` to bound total chance-fit probability strictly below
   `preRegisteredAlpha = 1 / 20` with positive `remainingAlpha > 0` for the infinite tail.
4. **Concrete 5-Family Benchmark Witnesses & Master Theorem (`automated_multi_group_benchmark_witnesses`,
   `automated_multi_group_occam_run_master`).**
-/

open MeasureTheory Set
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Foundations

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Gauge.RG

/-! ## 1. Per-Family Kernel Certifications (`Pati–Salam`, `SU(5)`, `SO(10)`, `U(1)_X`) -/

private def mkPS (n : ℕ) (sc : List PSScalarTag) : LieModelSpec := ⟨patiSalamGroup, 0, psFermionsOf n, [], sc.map PSScalarTag.toSpec⟩
private def expectedPSViable (sc : List PSScalarTag) : Bool := sc.contains .s122 && (sc.contains .s412 || sc.contains .s1013)
private def psGateOk (sc : List PSScalarTag) : Option PatiSalamGateResult → Bool
  | none => !expectedPSViable sc
  | some r => expectedPSViable sc && passesDirectGroupTheoryGate r.toGroupTheorySignature &&
      (r.chargeNeutrality == .exactZeroDials) && r.forcesDiracMassRelations

private lemma ps_oldTr_and_colP_false (m : LieModelSpec) (hPS : m.gauge = patiSalamGroup) :
    (translateLieModel m).isTranslated = false ∧ hasColoredScalarProtonDecayRisk m = false ∧
    hasColoredDiquarkRisk m = false ∧ hasSMZ6FractionalScalar m = false := by
  have h1 : ¬ m.gauge.simpleFactors = [.su 3, .su 2] := by rw [hPS]; decide
  have h2 : m.gauge ≠ su5Group := by rw [hPS]; decide
  have h3 : m.gauge ≠ so10Group := by rw [hPS]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold translateLieModel; split_ifs <;> simp_all [TranslationOutcome.isTranslated]
  · unfold hasColoredScalarProtonDecayRisk; simp [h1, h2, h3]
  · unfold hasColoredDiquarkRisk; simp [h1]
  · unfold hasSMZ6FractionalScalar; simp [h1]

private def expectedPSFlags (n : ℕ) (sc : List PSScalarTag) : AutomatedModelFlags :=
  let m := mkPS n sc; let v := expectedPSViable sc
  ⟨descriptionLength m, (compileVacuumSSB m).status, v, false, true, true, v, v, v, false⟩

private lemma ps_fastFlags_eq :
    ∀ n ∈ allPSGens, ∀ sc ∈ psScalarSectors, fastFlagsOf (mkPS n sc) = expectedPSFlags n sc := by
  have ps_gate_tr : ∀ n ∈ allPSGens, ∀ sc ∈ psScalarSectors, psGateOk sc (patiSalamGate (mkPS n sc)) = true := by
    intro n hn sc hsc
    simp only [allPSGens, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · have hAF : IsReductiveAnomalyFree patiSalamGroup (psFermionsOf 1) := by decide +kernel
      unfold mkPS; rw [patiSalamGate, dif_pos rfl, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true]
      clear hAF; revert sc hsc; decide +kernel
    · have hAF : IsReductiveAnomalyFree patiSalamGroup (psFermionsOf 3) := by decide +kernel
      unfold mkPS; rw [patiSalamGate, dif_pos rfl, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true]
      clear hAF; revert sc hsc; decide +kernel
  have ps_aux_props :
      ∀ n ∈ allPSGens, ∀ sc ∈ psScalarSectors,
        (compileVacuumSSB (mkPS n sc)).status.isViable = expectedPSViable sc ∧
        (compileVacuumSSB (mkPS n sc)).custodialTreeExact = expectedPSViable sc ∧
        passesSpinZ4ModelFilter (mkPS n sc) = true ∧
        (ewHiggsScalarIdxs (mkPS n sc)).length ≤ 1 ∧
        (expectedPSViable sc = true → descriptionLength (mkPS n sc) ≤ 171) := by
    decide +kernel
  intro n hn sc hsc
  obtain ⟨hOld, hColP, hColD, hZ6⟩ := ps_oldTr_and_colP_false (mkPS n sc) rfl
  have hW : passesGlobalAnomalyFilter (mkPS n sc) = true :=
    multiGroupStructuralMenu_allGlobalAnomalyFree _
      ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, sc, (mem_enumSublists_iff _ _).mp hsc, rfl⟩)))))
  obtain ⟨hViab, hCust, hZ4, _, hBits⟩ := ps_aux_props n hn sc hsc
  have hGate := ps_gate_tr n hn sc hsc
  have hBase : fastBaseOutcome (mkPS n sc) =
      match patiSalamGate (mkPS n sc) with
      | some ps => let s := ps.toGroupTheorySignature; .translated s s.chargeNeutrality.directDials s.extraFreeParamCount
      | none => translateLieModel (mkPS n sc) := by
    unfold fastBaseOutcome
    cases htl : translateLieModel (mkPS n sc) with
    | translated _ _ _ => simp [htl, TranslationOutcome.isTranslated] at hOld
    | cannotScore _ => cases patiSalamGate (mkPS n sc) <;> rfl
  have hFPS : fastForcesPS (mkPS n sc) =
      match patiSalamGate (mkPS n sc) with
      | some ps => ps.forcesDiracMassRelations
      | none => false := by
    unfold fastForcesPS
    cases htl : translateLieModel (mkPS n sc) with
    | translated _ _ _ => simp [htl, TranslationOutcome.isTranslated] at hOld
    | cannotScore _ => rfl
  unfold fastFlagsOf expectedPSFlags
  dsimp only
  rw [hOld, hW, hZ4, hViab, hCust, hColP, hColD, hZ6, hBase, hFPS]
  dsimp only [beatsDirectBaselineOf]
  cases hps : patiSalamGate (mkPS n sc) with
  | none =>
    rw [hps] at hGate; simp only [psGateOk, Bool.not_eq_true'] at hGate
    simp [hGate, hOld]
  | some r =>
    rw [hps] at hGate; simp only [psGateOk, Bool.and_eq_true, beq_iff_eq] at hGate
    obtain ⟨⟨⟨hvT, hpg⟩, hcn⟩, hfd⟩ := hGate
    have hle171 : decide (descriptionLength (mkPS n sc) ≤ 171) = true := decide_eq_true (hBits hvT)
    have hcn' : r.toGroupTheorySignature.chargeNeutrality = .exactZeroDials := hcn
    simp [hvT, hpg, hcn', hfd, directMdlBitHorizon, hle171, TranslationOutcome.isTranslated]

/-- **Certified Pati–Salam Family Summary (`32` models):** `12` viable vacua (`12` `noEWSBScalar`,
`8` `unbrokenGUT`), `32` Witten-safe and `Spin-ℤ₄`-safe, `0` scored by `translateLieModel` vs. `12`
`directScoreable`, all `12` beating the direct baseline (min `114` bits), and `0` `cleanPhenoSurvivor`
models (all `12` minimal single-bidoublet models lack `(15, 2, 2)` and force tree-level `M_e = M_d`
and `M_ν^D = M_u`). -/
theorem psFamily_stats_certified :
    automatedMultiGroupReport.psStats =
      ⟨"Pati-Salam Family", 32, 32, 32, 12, 0, 12, 12, 8, 0, 0, 0, 0, 12, 12, 12, 0, 0, some 114⟩ := by
  change summarizeAutomatedFamily "Pati-Salam Family" patiSalamFamilyModels = _
  rw [summarizeAutomatedFamily_eq_fast]
  have hmap : patiSalamFamilyModels.map fastFlagsOf =
      allPSGens.flatMap fun n => psScalarSectors.map fun sc => expectedPSFlags n sc := by
    unfold patiSalamFamilyModels buildFamilyDep; rw [List.map_flatMap]
    refine List.flatMap_congr fun n hn => ?_; rw [List.map_map]
    exact List.map_congr_left fun sc hsc => ps_fastFlags_eq n hn sc hsc
  rw [hmap, summarizeFlags_eq_foldl]; decide +kernel

private def mkSU5 (p : ℕ × ℕ) (sc : List SU5ScalarTag) : LieModelSpec := ⟨su5Group, 0, su5FermionsOf p, [], sc.map SU5ScalarTag.toSpec⟩
private def expectedSU5Viable (sc : List SU5ScalarTag) : Bool := sc.contains .s24 && (sc.contains .s5 || sc.contains .s45)
private def expectedSU5Gate (p : ℕ × ℕ) (sc : List SU5ScalarTag) : Bool := 0 < p.2 || sc.contains .s15
private def su5TrOk (p : ℕ × ℕ) (sc : List SU5ScalarTag) : TranslationOutcome → Bool
  | .cannotScore _ => !expectedSU5Viable sc
  | .translated sig _ _ => expectedSU5Viable sc && (passesDirectGroupTheoryGate sig == expectedSU5Gate p sc) && (sig.chargeNeutrality == .exactZeroDials)

private lemma forall_mem_of_chunks4_16 {α : Type*} {P : α → Prop} {l : List α}
    (h0 : ∀ x ∈ l.take 4, P x) (h1 : ∀ x ∈ (l.drop 4).take 4, P x)
    (h2 : ∀ x ∈ (l.drop 8).take 4, P x) (h3 : ∀ x ∈ l.drop 12, P x) : ∀ x ∈ l, P x := by
  have step : ∀ (k : ℕ) (xs : List α), (∀ x ∈ xs.take k, P x) → (∀ x ∈ xs.drop k, P x) → ∀ x ∈ xs, P x := fun k xs ht hd x hx => by
    rw [← List.take_append_drop k xs, List.mem_append] at hx; exact hx.elim (ht x) (hd x)
  have d4 : ∀ (n : ℕ), (l.drop n).drop 4 = l.drop (n + 4) := fun n => by rw [List.drop_drop, Nat.add_comm]
  refine step 4 l h0 (step 4 (l.drop 4) h1 ?_); rw [d4]
  refine step 4 (l.drop 8) h2 ?_; rw [d4]; exact h3

private lemma forall_mem_of_chunks8_64 {α : Type*} {P : α → Prop} {l : List α}
    (h0 : ∀ x ∈ l.take 8, P x) (h1 : ∀ x ∈ (l.drop 8).take 8, P x)
    (h2 : ∀ x ∈ (l.drop 16).take 8, P x) (h3 : ∀ x ∈ (l.drop 24).take 8, P x)
    (h4 : ∀ x ∈ (l.drop 32).take 8, P x) (h5 : ∀ x ∈ (l.drop 40).take 8, P x)
    (h6 : ∀ x ∈ (l.drop 48).take 8, P x) (h7 : ∀ x ∈ l.drop 56, P x) : ∀ x ∈ l, P x := by
  have step : ∀ (k : ℕ) (xs : List α), (∀ x ∈ xs.take k, P x) → (∀ x ∈ xs.drop k, P x) → ∀ x ∈ xs, P x := fun k xs ht hd x hx => by
    rw [← List.take_append_drop k xs, List.mem_append] at hx; exact hx.elim (ht x) (hd x)
  have d8 : ∀ (n : ℕ), (l.drop n).drop 8 = l.drop (n + 8) := fun n => by rw [List.drop_drop, Nat.add_comm]
  refine step 8 l h0 (step 8 (l.drop 8) h1 ?_); rw [d8]
  refine step 8 (l.drop 16) h2 ?_; rw [d8]
  refine step 8 (l.drop 24) h3 ?_; rw [d8]
  refine step 8 (l.drop 32) h4 ?_; rw [d8]
  refine step 8 (l.drop 40) h5 ?_; rw [d8]
  refine step 8 (l.drop 48) h6 ?_; rw [d8]; exact h7

private lemma su5_ne_sm : ¬ (su5Group.simpleFactors = [.su 3, .su 2]) := by decide
private lemma su5_af (p : ℕ × ℕ) (hp : p ∈ allSU5Fermions) : IsReductiveAnomalyFree su5Group (su5FermionsOf p) :=
  multiGroupStructuralMenu.allAnomalyFree (mkSU5 p []) ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inl ⟨p, hp, [], by decide, rfl⟩)))
private def expectedSU5Flags (p : ℕ × ℕ) (sc : List SU5ScalarTag) : AutomatedModelFlags :=
  let m := mkSU5 p sc; let db := descriptionLength m; let v := expectedSU5Viable sc
  ⟨db, (compileVacuumSSB m).status, false, v, true, p.1 == p.2, v, v, v && expectedSU5Gate p sc && decide (db ≤ 171), false⟩

private lemma su5_tr_1gen :
    ∀ p ∈ ([(1, 0), (1, 1), (1, 2), (1, 3)] : List (ℕ × ℕ)),
      ∀ sc ∈ su5ScalarSectors, su5TrOk p sc (translateLieModel (mkSU5 p sc)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have hAF := su5_af (1, 0) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (1, 1) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (1, 2) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (1, 3) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)

private lemma su5_tr_3gen :
    ∀ p ∈ ([(3, 0), (3, 1), (3, 2), (3, 3)] : List (ℕ × ℕ)),
      ∀ sc ∈ su5ScalarSectors, su5TrOk p sc (translateLieModel (mkSU5 p sc)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have hAF := su5_af (3, 0) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (3, 1) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (3, 2) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  · have hAF := su5_af (3, 3) (by decide)
    refine forall_mem_of_chunks4_16 ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSU5; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg su5_ne_sm, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)

private lemma su5_fastFlags_eq :
    ∀ p ∈ allSU5Fermions, ∀ sc ∈ su5ScalarSectors, fastFlagsOf (mkSU5 p sc) = expectedSU5Flags p sc := by
  have su5_aux_props :
      ∀ p ∈ allSU5Fermions, ∀ sc ∈ su5ScalarSectors,
        (compileVacuumSSB (mkSU5 p sc)).status.isViable = expectedSU5Viable sc ∧
        (compileVacuumSSB (mkSU5 p sc)).custodialTreeExact = false ∧
        passesSpinZ4ModelFilter (mkSU5 p sc) = (p.1 == p.2) := by
    decide +kernel
  intro p hp sc hsc
  have hok : su5TrOk p sc (translateLieModel (mkSU5 p sc)) = true := by
    simp only [allSU5Fermions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact su5_tr_1gen _ (by decide) sc hsc | exact su5_tr_3gen _ (by decide) sc hsc
  have hW : passesGlobalAnomalyFilter (mkSU5 p sc) = true :=
    multiGroupStructuralMenu_allGlobalAnomalyFree _
      ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inl ⟨p, hp, sc, (mem_enumSublists_iff _ _).mp hsc, rfl⟩)))
  obtain ⟨hViab, hCust, hZ4⟩ := su5_aux_props p hp sc hsc
  have hnePS : (mkSU5 p sc).gauge ≠ patiSalamGroup := by show su5Group ≠ patiSalamGroup; decide
  unfold fastFlagsOf expectedSU5Flags
  dsimp only
  rw [fastBaseOutcome_eq_translateLieModel_of_gauge_ne hnePS, hW, hZ4, hViab, hCust]
  dsimp only [beatsDirectBaselineOf]
  cases htl : translateLieModel (mkSU5 p sc) with
  | cannotScore _ =>
    rw [htl] at hok; simp only [su5TrOk, Bool.not_eq_true'] at hok
    simp [hok, TranslationOutcome.isTranslated]
  | translated sig _ _ =>
    rw [htl] at hok; simp only [su5TrOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hvT, hpg⟩, hcn⟩ := hok
    simp [hvT, hpg, hcn, directMdlBitHorizon, TranslationOutcome.isTranslated]

/-- **Certified `SU(5)` Family Summary (`128` models):** `48` viable vacua (`16` `noEWSBScalar`,
`64` `unbrokenGUT`), `128` Witten-safe, `32` `Spin-ℤ₄`-safe, `48` direct-scoreable, `42`
direct-baseline winners (`12` `Spin-ℤ₄`-safe; minimum `96` bits), and `0` `cleanPhenoSurvivor`
models (all broken `SU(5)` models carry `24_H` triplet and color-triplet Higgs partners). -/
theorem su5Family_stats_certified :
    automatedMultiGroupReport.su5Stats =
      ⟨"SU(5) Family", 128, 128, 32, 48, 0, 48, 16, 64, 0, 0, 48, 48, 48, 42, 12, 0, 0, some 96⟩ := by
  change summarizeAutomatedFamily "SU(5) Family" su5FamilyModels = _
  rw [summarizeAutomatedFamily_eq_fast]
  have hmap : su5FamilyModels.map fastFlagsOf =
      allSU5Fermions.flatMap fun p => su5ScalarSectors.map fun sc => expectedSU5Flags p sc := by
    unfold su5FamilyModels buildFamilyDep; rw [List.map_flatMap]
    refine List.flatMap_congr fun p hp => ?_; rw [List.map_map]
    exact List.map_congr_left fun sc hsc => su5_fastFlags_eq p hp sc hsc
  rw [hmap, summarizeFlags_eq_foldl]; decide +kernel

private def mkSO10 (n : ℕ) (sc : List SO10ScalarTag) : LieModelSpec := ⟨so10Group, 0, so10FermionsOf n, [], sc.map SO10ScalarTag.toSpec⟩
private def expectedSO10Viable (sc : List SO10ScalarTag) : Bool := (sc.contains .s45 || sc.contains .s54 || sc.contains .s210) && (sc.contains .s16 || sc.contains .s126b)
private def expectedSO10Gate (n : ℕ) (sc : List SO10ScalarTag) : Bool := sc.contains .s10 || sc.contains .s126b || (n == 3 && sc.contains .s120)
private def so10TrOk (n : ℕ) (sc : List SO10ScalarTag) : TranslationOutcome → Bool
  | .cannotScore _ => !expectedSO10Viable sc
  | .translated sig _ _ => expectedSO10Viable sc && (passesDirectGroupTheoryGate sig == expectedSO10Gate n sc) && (sig.chargeNeutrality == .exactZeroDials)

private lemma so10_ne_sm : ¬ (so10Group.simpleFactors = [.su 3, .su 2]) := by decide
private lemma so10_ne_su5 : ¬ (so10Group = su5Group) := by decide
private def expectedSO10Flags (n : ℕ) (sc : List SO10ScalarTag) : AutomatedModelFlags :=
  let m := mkSO10 n sc; let db := descriptionLength m; let v := expectedSO10Viable sc
  ⟨db, (compileVacuumSSB m).status, false, v, true, true, v, v, v && expectedSO10Gate n sc && decide (db ≤ 171), false⟩

private lemma so10_fastFlags_eq :
    ∀ n ∈ allSO10Gens, ∀ sc ∈ so10ScalarSectors, fastFlagsOf (mkSO10 n sc) = expectedSO10Flags n sc := by
  have so10_tr_1 : ∀ sc ∈ so10ScalarSectors, so10TrOk 1 sc (translateLieModel (mkSO10 1 sc)) = true := by
    have hAF : IsReductiveAnomalyFree so10Group (so10FermionsOf 1) := isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _
    refine forall_mem_of_chunks8_64 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSO10; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg so10_ne_sm, dif_neg so10_ne_su5, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  have so10_tr_3 : ∀ sc ∈ so10ScalarSectors, so10TrOk 3 sc (translateLieModel (mkSO10 3 sc)) = true := by
    have hAF : IsReductiveAnomalyFree so10Group (so10FermionsOf 3) := isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _
    refine forall_mem_of_chunks8_64 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro sc hsc; unfold mkSO10; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_neg so10_ne_sm, dif_neg so10_ne_su5, dif_pos rfl]; clear hAF; revert sc hsc; decide +kernel)
  have so10_aux_props :
      ∀ n ∈ allSO10Gens, ∀ sc ∈ so10ScalarSectors,
        (compileVacuumSSB (mkSO10 n sc)).status.isViable = expectedSO10Viable sc ∧
        (compileVacuumSSB (mkSO10 n sc)).custodialTreeExact = false ∧
        passesSpinZ4ModelFilter (mkSO10 n sc) = true := by
    decide +kernel
  intro n hn sc hsc
  have hok : so10TrOk n sc (translateLieModel (mkSO10 n sc)) = true := by
    simp only [allSO10Gens, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> first | exact so10_tr_1 sc hsc | exact so10_tr_3 sc hsc
  have hW : passesGlobalAnomalyFilter (mkSO10 n sc) = true := by
    obtain ⟨hsub, hlen⟩ := (mem_enumSublistsUpTo_iff _ _ _).mp hsc
    exact multiGroupStructuralMenu_allGlobalAnomalyFree _
      ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨n, hn, sc, hsub, hlen, rfl⟩))))
  obtain ⟨hViab, hCust, hZ4⟩ := so10_aux_props n hn sc hsc
  have hnePS : (mkSO10 n sc).gauge ≠ patiSalamGroup := by show so10Group ≠ patiSalamGroup; decide
  unfold fastFlagsOf expectedSO10Flags
  dsimp only
  rw [fastBaseOutcome_eq_translateLieModel_of_gauge_ne hnePS, hW, hZ4, hViab, hCust]
  dsimp only [beatsDirectBaselineOf]
  cases htl : translateLieModel (mkSO10 n sc) with
  | cannotScore _ =>
    rw [htl] at hok; simp only [so10TrOk, Bool.not_eq_true'] at hok
    simp [hok, TranslationOutcome.isTranslated]
  | translated sig _ _ =>
    rw [htl] at hok; simp only [so10TrOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hvT, hpg⟩, hcn⟩ := hok
    simp [hvT, hpg, hcn, directMdlBitHorizon, TranslationOutcome.isTranslated]

/-- **Certified `SO(10)` Family Summary (`128` models):** `54` viable vacua (`74` `unbrokenGUT`),
all `128` Witten-safe and `Spin-ℤ₄`-safe, `54` direct-scoreable, `39` direct-baseline winners (all
`39` `Spin-ℤ₄`-safe; minimum `114` bits), and `0` `cleanPhenoSurvivor` models. -/
theorem so10Family_stats_certified :
    automatedMultiGroupReport.so10Stats =
      ⟨"SO(10) Family", 128, 128, 128, 54, 0, 54, 0, 74, 0, 0, 54, 54, 54, 39, 39, 0, 0, some 114⟩ := by
  change summarizeAutomatedFamily "SO(10) Family" so10FamilyModels = _
  rw [summarizeAutomatedFamily_eq_fast]
  have hmap : so10FamilyModels.map fastFlagsOf =
      allSO10Gens.flatMap fun n => so10ScalarSectors.map fun sc => expectedSO10Flags n sc := by
    unfold so10FamilyModels buildFamilyDep; rw [List.map_flatMap]
    refine List.flatMap_congr fun n hn => ?_; rw [List.map_map]
    exact List.map_congr_left fun sc hsc => so10_fastFlags_eq n hn sc hsc
  rw [hmap, summarizeFlags_eq_foldl]; decide +kernel

private def mkU1X (f : U1XFermionTag) (sc : List U1XScalarTag) : LieModelSpec :=
  ⟨smBmLGroup, 0, f.fermions, [], sc.map f.mkScalar⟩

private lemma u1x_af (f : U1XFermionTag) (hf : f ∈ allU1XFermions) : IsReductiveAnomalyFree smBmLGroup f.fermions :=
  multiGroupStructuralMenu.allAnomalyFree (mkU1X f [.higgs])
    ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, [.higgs], by decide, rfl⟩)))))

private def expectedU1XFlags (f : U1XFermionTag) (sc : List U1XScalarTag) : AutomatedModelFlags :=
  let isBroken := sc.contains .breaker
  let st : VacuumStatus := if isBroken then .viableSMVacuum else .unbrokenExtraU1
  ⟨descriptionLength (mkU1X f sc), st, isBroken, true, true, f != .lMuMinusLTau false,
   isBroken, isBroken, false, false⟩

private lemma u1x_tr_01 (f : U1XFermionTag) (hf : f ∈ ([U1XFermionTag.univ 1 0 1, .univ 1 1 1] : List U1XFermionTag))
    (hAF : IsReductiveAnomalyFree smBmLGroup f.fermions) (sc : List U1XScalarTag) (hsc : sc ∈ u1XScalarSectors) :
    (translateLieModel (mkU1X f sc)).isTranslated = true ∧ 172 ≤ descriptionLength (mkU1X f sc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; simp only [u1XScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hf with rfl | rfl <;> rcases hsc with rfl | rfl | rfl <;> (unfold mkU1X; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smBmLGroup.numU1)]; clear hAF; decide +kernel)
private lemma u1x_tr_23 (f : U1XFermionTag) (hf : f ∈ ([U1XFermionTag.univ 1 (-1) 1, .univ 1 2 1] : List U1XFermionTag))
    (hAF : IsReductiveAnomalyFree smBmLGroup f.fermions) (sc : List U1XScalarTag) (hsc : sc ∈ u1XScalarSectors) :
    (translateLieModel (mkU1X f sc)).isTranslated = true ∧ 172 ≤ descriptionLength (mkU1X f sc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; simp only [u1XScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hf with rfl | rfl <;> rcases hsc with rfl | rfl | rfl <;> (unfold mkU1X; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smBmLGroup.numU1)]; clear hAF; decide +kernel)
private lemma u1x_tr_45 (f : U1XFermionTag) (hf : f ∈ ([U1XFermionTag.univ 1 (-2) 1, .univ 5 (-2) 3] : List U1XFermionTag))
    (hAF : IsReductiveAnomalyFree smBmLGroup f.fermions) (sc : List U1XScalarTag) (hsc : sc ∈ u1XScalarSectors) :
    (translateLieModel (mkU1X f sc)).isTranslated = true ∧ 172 ≤ descriptionLength (mkU1X f sc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; simp only [u1XScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hf with rfl | rfl <;> rcases hsc with rfl | rfl | rfl <;> (unfold mkU1X; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smBmLGroup.numU1)]; clear hAF; decide +kernel)
private lemma u1x_tr_67 (f : U1XFermionTag) (hf : f ∈ ([U1XFermionTag.lMuMinusLTau false, .lMuMinusLTau true] : List U1XFermionTag))
    (hAF : IsReductiveAnomalyFree smBmLGroup f.fermions) (sc : List U1XScalarTag) (hsc : sc ∈ u1XScalarSectors) :
    (translateLieModel (mkU1X f sc)).isTranslated = true ∧ 172 ≤ descriptionLength (mkU1X f sc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; simp only [u1XScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hf with rfl | rfl <;> rcases hsc with rfl | rfl | rfl <;> (unfold mkU1X; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smBmLGroup.numU1)]; clear hAF; decide +kernel)

private lemma u1X_fastFlags_eq :
    ∀ f ∈ allU1XFermions, ∀ sc ∈ u1XScalarSectors, fastFlagsOf (mkU1X f sc) = expectedU1XFlags f sc := by
  have u1x_aux_props :
      ∀ f ∈ allU1XFermions, ∀ sc ∈ u1XScalarSectors,
        (compileVacuumSSB (mkU1X f sc)).status = (if sc.contains .breaker then .viableSMVacuum else .unbrokenExtraU1) ∧
        (compileVacuumSSB (mkU1X f sc)).custodialTreeExact = sc.contains .breaker ∧
        passesSpinZ4ModelFilter (mkU1X f sc) = (f != .lMuMinusLTau false) := by
    decide +kernel
  intro f hf sc hsc
  have htr_ge : (translateLieModel (mkU1X f sc)).isTranslated = true ∧ 172 ≤ descriptionLength (mkU1X f sc) := by
    have hAF := u1x_af f hf
    simp only [allU1XFermions, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact u1x_tr_01 _ (by decide) hAF sc hsc | exact u1x_tr_23 _ (by decide) hAF sc hsc
            | exact u1x_tr_45 _ (by decide) hAF sc hsc | exact u1x_tr_67 _ (by decide) hAF sc hsc
  obtain ⟨htr, hge⟩ := htr_ge
  have hW : passesGlobalAnomalyFilter (mkU1X f sc) = true :=
    multiGroupStructuralMenu_allGlobalAnomalyFree _
      ((mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, sc, hsc, rfl⟩)))))
  obtain ⟨hSt, hCust, hZ4⟩ := u1x_aux_props f hf sc hsc
  have hnePS : (mkU1X f sc).gauge ≠ patiSalamGroup := by show smBmLGroup ≠ patiSalamGroup; decide
  have h171 : decide (descriptionLength (mkU1X f sc) ≤ 171) = false := decide_eq_false (by omega)
  have h103 : decide (descriptionLength (mkU1X f sc) ≤ 103) = false := decide_eq_false (by omega)
  have hViab : (compileVacuumSSB (mkU1X f sc)).status.isViable = sc.contains .breaker := by
    rw [hSt]; cases sc.contains .breaker <;> rfl
  have hBeatsF : beatsDirectBaselineOf (descriptionLength (mkU1X f sc))
      ((compileVacuumSSB (mkU1X f sc)).status.isViable && true) true (translateLieModel (mkU1X f sc)) = false := by
    unfold beatsDirectBaselineOf
    cases htl : translateLieModel (mkU1X f sc) with
    | cannotScore _ => simp
    | translated sig _ _ =>
      cases hcn : sig.chargeNeutrality with
      | exactZeroDials => simp [hcn, directMdlBitHorizon, h171]
      | oneFreeBmLDial => simp [hcn, directMdlBitHorizon, h103]
      | cannotQuantize _ => simp [hcn, directMdlBitHorizon]
  unfold fastFlagsOf expectedU1XFlags
  rw [fastBaseOutcome_eq_translateLieModel_of_gauge_ne hnePS]
  simp only [htr, hW, hZ4]; rw [hBeatsF, hViab, hSt, hCust]; simp

/-- **Certified `U(1)_X` Family Summary (`24` models):** `8` viable SM-preserving vacua (those
with an SM-singlet `U(1)_X`-breaking scalar `breaker`) vs. `16` rejected as `unbrokenExtraU1`
(massless fifth-force boson); all `24` Witten-safe; `21` `Spin-ℤ₄`-safe; `8` direct-scoreable;
`0` direct-baseline winners because every 3-generation `U(1)_X` model exceeds the `rawDirect`
`α = 0.05` MDL bit horizon (`≥ 173 > 171`). -/
theorem u1XFamily_stats_certified :
    automatedMultiGroupReport.u1XStats =
      ⟨"U(1)_X Family", 24, 24, 21, 8, 0, 8, 0, 0, 16, 0, 24, 8, 8, 0, 0, 0, 0, none⟩ := by
  change summarizeAutomatedFamily "U(1)_X Family" u1XFamilyModels = _
  rw [summarizeAutomatedFamily_eq_fast]
  have hmap : u1XFamilyModels.map fastFlagsOf =
      allU1XFermions.flatMap fun f => u1XScalarSectors.map fun sc => expectedU1XFlags f sc := by
    unfold u1XFamilyModels buildFamilyDep; rw [List.map_flatMap]
    refine List.flatMap_congr fun f hf => ?_; rw [List.map_map]
    exact List.map_congr_left fun sc hsc => u1X_fastFlags_eq f hf sc hsc
  rw [hmap, summarizeFlags_eq_foldl]; decide +kernel

/-! ## 2. Complete 360-Model Certification & Coverage Gain Over `translateLieModel` -/

/-- **Complete Kernel-Certified 360-Model Multi-Group Occam Report (`automated_multi_group_360_certified`):**
certifies exact counts across ALL `360` models in `multiGroupStructuralMenu` and all 5 gauge families,
proving 100% perturbative + Witten global anomaly freedom, exact SSB/vacuum filtering (`164` viable
vs. `196` rejected: `34` `noEWSBScalar` + `146` `unbrokenGUT` + `16` `unbrokenExtraU1`), strict `+12`
coverage gain over `translateLieModel` (`152 → 164` viable scored; `0 → 12` Pati–Salam scored),
`116` direct-baseline winners (minimum `96` bits), `7` `cleanPhenoSurvivor` models, and `2`
`Spin-ℤ₄`-clean survivors. -/
theorem automated_multi_group_360_certified :
    let rep := automatedMultiGroupReport
    rep.overall = ⟨"All 360 Multi-Group Models", 360, 360, 221, 152, 12, 164, 34, 146, 16, 0, 174, 152, 164, 116, 70, 7, 2, some 96⟩ ∧
    (∀ m ∈ multiGroupStructuralMenu.models,
      IsReductiveAnomalyFree m.gauge m.fermions ∧ passesGlobalAnomalyFilter m = true) ∧
    rep.overall.totalModels = 360 ∧ rep.overall.wittenSafeCount = 360 ∧ rep.overall.viableVacuumCount = 164 ∧
    rep.overall.noEWSBCount + rep.overall.unbrokenGUTCount + rep.overall.unbrokenExtraU1Count +
      rep.overall.coloredOrChargedOnlyCount = 196 ∧
    rep.overall.oldViableScoredCount < rep.overall.directScoreableCount ∧
    rep.psStats.oldTranslatorScoredCount = 0 ∧ rep.psStats.directScoreableCount = 12 ∧
    rep.overall.beatsDirectBaselineCount = 116 ∧ rep.overall.cleanPhenoSurvivorCount = 7 ∧
    rep.overall.spinZ4CleanSurvivorCount = 2 ∧ rep.overall.minWinnerDescBits = some 96 ∧
    rep.sm3Stats = ⟨"SM3 Extended", 48, 48, 8, 30, 12, 42, 6, 0, 0, 0, 48, 42, 42, 23, 7, 7, 2, some 145⟩ ∧
    rep.su5Stats = ⟨"SU(5) Family", 128, 128, 32, 48, 0, 48, 16, 64, 0, 0, 48, 48, 48, 42, 12, 0, 0, some 96⟩ ∧
    rep.so10Stats = ⟨"SO(10) Family", 128, 128, 128, 54, 0, 54, 0, 74, 0, 0, 54, 54, 54, 39, 39, 0, 0, some 114⟩ ∧
    rep.psStats = ⟨"Pati-Salam Family", 32, 32, 32, 12, 0, 12, 12, 8, 0, 0, 0, 0, 12, 12, 12, 0, 0, some 114⟩ ∧
    rep.u1XStats = ⟨"U(1)_X Family", 24, 24, 21, 8, 0, 8, 0, 0, 16, 0, 24, 8, 8, 0, 0, 0, 0, none⟩ := by
  have h1 := sm3Family_stats_certified
  have h2 := su5Family_stats_certified
  have h3 := so10Family_stats_certified
  have h4 := psFamily_stats_certified
  have h5 := u1XFamily_stats_certified
  have hov : automatedMultiGroupReport.overall =
      ⟨"All 360 Multi-Group Models", 360, 360, 221, 152, 12, 164, 34, 146, 16, 0, 174, 152, 164, 116, 70, 7, 2, some 96⟩ := by
    change summarizeAutomatedFamily "All 360 Multi-Group Models"
      (sm3ExtendedModels ++ su5FamilyModels ++ so10FamilyModels ++ patiSalamFamilyModels ++ u1XFamilyModels) = _
    rw [summarizeAutomatedFamily_append _ "s4" "U(1)_X Family",
      summarizeAutomatedFamily_append _ "s3" "Pati-Salam Family",
      summarizeAutomatedFamily_append _ "s2" "SO(10) Family",
      summarizeAutomatedFamily_append _ "SM3 Extended" "SU(5) Family"]
    change combineFamilyStats _ (combineFamilyStats _ (combineFamilyStats _
      (combineFamilyStats _ automatedMultiGroupReport.sm3Stats automatedMultiGroupReport.su5Stats)
      automatedMultiGroupReport.so10Stats) automatedMultiGroupReport.psStats)
      automatedMultiGroupReport.u1XStats = _
    rw [h1, h2, h3, h4, h5]; decide
  dsimp only
  refine ⟨hov, fun m hm => ⟨multiGroupStructuralMenu.allAnomalyFree m hm, multiGroupStructuralMenu_allGlobalAnomalyFree m hm⟩,
    by rw [hov], by rw [hov], by rw [hov], by rw [hov]; decide, by rw [hov]; decide,
    by rw [h4], by rw [h4], by rw [hov], by rw [hov], by rw [hov], by rw [hov], h1, h2, h3, h4, h5⟩

/-! ## 3. Measure-Theoretic Family-Wise Error Soundness & Concrete 5-Family Witnesses -/

/-- **Measure-Theoretic Family-Wise Error Soundness (`automated_multi_group_familyWise_sound`):**
combining `multiGroupStructuralMenu_kraft_and_remainingAlpha` with
`twoStage_familyWise_chanceFit_le_alpha`, the Lebesgue chance-fit union bound over all
`evaluateAutomatedModel` direct-baseline winners across the `360`-model menu stays strictly below
`preRegisteredAlpha = 1 / 20`, with strictly positive `remainingAlpha > 0` covering the infinite
tail of all unlisted models outside the `360`-model box. -/
theorem automated_multi_group_familyWise_sound :
    let menu := multiGroupStructuralMenu
    let winners := menu.models.filter fun m => (evaluateAutomatedModel m).beatsDirectBaseline
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, automatedDirectTube m) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal ((preRegisteredAlpha * (1 - remainingAlpha preRegisteredAlpha menu.models / preRegisteredAlpha) : ℚ) : ℝ) ∧
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, automatedDirectTube m) / volume chargeNeutralityUnitBox <
      ENNReal.ofReal (preRegisteredAlpha : ℝ) ∧
    0 < remainingAlpha preRegisteredAlpha menu.models ∧
    remainingAlpha preRegisteredAlpha menu.models < preRegisteredAlpha ∧
    (∀ ext : List LieModelSpec, ext.Nodup → menu.models.Disjoint ext →
      (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha menu.models ∧
      ((menu.models ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) := by
  dsimp only
  have hα : (0 : ℚ) < preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  have hEq : (multiGroupStructuralMenu.models.filter fun m => (evaluateAutomatedModel m).beatsDirectBaseline) =
      (multiGroupStructuralMenu.models.filter fun m =>
        beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (automatedDirectVerdict m)) := by
    congr 1; funext m; exact evaluateAutomatedModel_beatsDirectBaseline_eq_mdl m
  obtain ⟨hfw1, hfw2⟩ := twoStage_familyWise_chanceFit_le_alpha hα (fun d => chi2CritOfDof d .alpha005)
    multiGroupStructuralMenu.nodup automatedDirectVerdict chargeNeutralityUnitBox automatedDirectTube
    (fun m _ => (automatedDirectVerdict_chanceFit_sound m).1)
    (fun m _ => (automatedDirectVerdict_chanceFit_sound m).2)
  obtain ⟨_, hremPos, hremLt, htail⟩ := multiGroupStructuralMenu_kraft_and_remainingAlpha
  rw [hEq]
  exact ⟨hfw1, hfw2, hremPos, hremLt, htail⟩

/-- 3-generation SM + `3 ν_R` + colored leptoquark `S_1 = (3̄, 1, 1/3)` (beats direct baseline and
passes `Spin-ℤ₄`, while colored-scalar proton-decay risk flags it out of `cleanPhenoSurvivor`). -/
def sm3Gen3NuRLeptoquarkModel : LieModelSpec :=
  ⟨smGroup, 0, SM3FermionTag.sm3_3.fermions, [], [smHiggs, SMExtScalarTag.leptoquarkS1.toSpec]⟩

/-- 3-generation Pati–Salam with bidoublet `(1, 2, 2)` and right-handed triplet `(10, 1, 3)`. -/
def ps3Gen122DeltaRModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, psFermionsOf 3, [], [PSScalarTag.s122.toSpec, PSScalarTag.s1013.toSpec]⟩

/-- **Concrete Benchmark Witnesses Across All 5 Families:**
1. 3-gen SM + `3 ν_R` (`viableSMVacuum`, `passesSpinZ4 = true`, `beatsDirectBaseline = true`, `cleanPhenoSurvivor = true`)
   and 2-loop Zee–Babu (`sm3GenZeeBabuModel`: `0 ν_R` with `h⁺ + k⁺⁺`, `viableSMVacuum`, `beatsDirectBaseline = true`, `cleanPhenoSurvivor = true`, `164` bits);
2. 3-gen SM + colored leptoquark (`sm3GenLeptoquarkModel` and `sm3Gen3NuRLeptoquarkModel`:
   `hasColoredScalarProtonDecayRisk = true`, flagged out of `cleanPhenoSurvivor`);
3. Unbroken `SU(5)` (`su5MinimalModel`: `unbrokenGUT`; `su5AdjointOnlyModel`: `noEWSBScalar`; both rejected by SSB);
4. Broken `SU(5)` (`su5Broken3NuR3Gen`: `5_H + 24_H + 3 × 1_F`, `viableSMVacuum`, `goldstoneCount = 15`, `beatsDirectBaseline = true`);
5. Realistic `SO(10)` (`so10Realistic3Gen`: `10_H + 126̄_H + 45_H`, `viableSMVacuum`, `goldstoneCount = 36`, `passesSpinZ4 = true`, `beatsDirectBaseline = true`);
6. Pati–Salam (`ps3Gen122DeltaRModel`: `(1,2,2) + (10,1,3)`, `viableSMVacuum`, `directScoreable = true`,
   `(translateLieModel ...).isTranslated = false`, `passesSpinZ4 = true`, `beatsDirectBaseline = true`,
   `cleanPhenoSurvivor = false` due to single-bidoublet `M_e = M_d` / `M_ν^D = M_u` mass relations);
7. Gauged `U(1)_{B-L}` Dirac 3-gen (`sm3Gen3NuRDiracModel`: `unbrokenExtraU1`, `hasViableVacuum = false`,
   `directScoreable = false`, `passesSpinZ4 = true`, `beatsDirectBaseline = false` at `173` bits). -/
theorem automated_multi_group_benchmark_witnesses :
    let eSM := evaluateAutomatedModel sm3Gen3NuRModel
    let eZB := evaluateAutomatedModel sm3GenZeeBabuModel
    let eLQ0 := evaluateAutomatedModel sm3GenLeptoquarkModel
    let eLQ3 := evaluateAutomatedModel sm3Gen3NuRLeptoquarkModel
    let eSU5U := evaluateAutomatedModel su5MinimalModel
    let eSU5Adj := evaluateAutomatedModel su5AdjointOnlyModel
    let eSU5B := evaluateAutomatedModel su5Broken3NuR3Gen
    let eSO10 := evaluateAutomatedModel so10Realistic3Gen
    let ePS := evaluateAutomatedModel ps3Gen122DeltaRModel
    let eU1X := evaluateAutomatedModel sm3Gen3NuRDiracModel
    (eSM.vacuumReport.status = .viableSMVacuum ∧ eSM.passesWitten = true ∧ eSM.passesSpinZ4 = true ∧
      eSM.directScoreable = true ∧ eSM.beatsDirectBaseline = true ∧ eSM.cleanPhenoSurvivor = true ∧ eSM.descBits = 147 ∧
      eZB.vacuumReport.status = .viableSMVacuum ∧ eZB.beatsDirectBaseline = true ∧ eZB.cleanPhenoSurvivor = true ∧ eZB.descBits = 164) ∧
    (hasColoredScalarProtonDecayRisk sm3GenLeptoquarkModel = true ∧ eLQ0.cleanPhenoSurvivor = false ∧
      sm3Gen3NuRLeptoquarkModel ∈ multiGroupStructuralMenu.models ∧
      hasColoredScalarProtonDecayRisk sm3Gen3NuRLeptoquarkModel = true ∧
      eLQ3.beatsDirectBaseline = true ∧ eLQ3.passesSpinZ4 = true ∧ eLQ3.cleanPhenoSurvivor = false) ∧
    (eSU5U.vacuumReport.status = .unbrokenGUT ∧ eSU5U.hasViableVacuum = false ∧ eSU5U.directScoreable = false ∧
      eSU5Adj.vacuumReport.status = .noEWSBScalar ∧ eSU5Adj.hasViableVacuum = false ∧ eSU5Adj.directScoreable = false) ∧
    (eSU5B.vacuumReport.status = .viableSMVacuum ∧ eSU5B.vacuumReport.goldstoneCount = 15 ∧
      eSU5B.passesSpinZ4 = true ∧ eSU5B.beatsDirectBaseline = true ∧ eSU5B.descBits = 107 ∧ eSU5B.cleanPhenoSurvivor = false) ∧
    (eSO10.vacuumReport.status = .viableSMVacuum ∧ eSO10.vacuumReport.goldstoneCount = 36 ∧
      eSO10.passesSpinZ4 = true ∧ eSO10.beatsDirectBaseline = true ∧ eSO10.descBits = 147) ∧
    (ps3Gen122DeltaRModel ∈ multiGroupStructuralMenu.models ∧
      ePS.vacuumReport.status = .viableSMVacuum ∧ ePS.directScoreable = true ∧
      (translateLieModel ps3Gen122DeltaRModel).isTranslated = false ∧
      ePS.passesSpinZ4 = true ∧ ePS.beatsDirectBaseline = true ∧ ePS.cleanPhenoSurvivor = false ∧ ePS.descBits = 122) ∧
    (eU1X.vacuumReport.status = .unbrokenExtraU1 ∧ eU1X.hasViableVacuum = false ∧ eU1X.directScoreable = false ∧
      eU1X.passesSpinZ4 = true ∧ eU1X.beatsDirectBaseline = false ∧ eU1X.descBits = 173) := by
  have hFlag : ∀ m, (evaluateAutomatedModel m).toFlags (translateLieModel m).isTranslated = fastFlagsOf m :=
    toFlags_eq_fastFlagsOf
  have hSM := (hFlag sm3Gen3NuRModel).trans (sm3_fastFlags_eq .sm3_3 (by decide) [.higgs] (by decide))
  have hZB := (hFlag sm3GenZeeBabuModel).trans (sm3_fastFlags_eq .sm3_0 (by decide) [.higgs, .zeeBabuH, .zeeBabuK] (by decide))
  have hLQ0 := (hFlag sm3GenLeptoquarkModel).trans (sm3_fastFlags_eq .sm3_0 (by decide) [.higgs, .leptoquarkS1] (by decide))
  have hLQ3 := (hFlag sm3Gen3NuRLeptoquarkModel).trans (sm3_fastFlags_eq .sm3_3 (by decide) [.higgs, .leptoquarkS1] (by decide))
  have hSU5U := (hFlag su5MinimalModel).trans (su5_fastFlags_eq (1, 0) (by decide) [.s5] (by decide))
  have hSU5Adj := (hFlag su5AdjointOnlyModel).trans (su5_fastFlags_eq (1, 0) (by decide) [.s24] (by decide))
  have hSU5B := (hFlag su5Broken3NuR3Gen).trans (su5_fastFlags_eq (3, 3) (by decide) [.s5, .s24] (by decide))
  have hSO10 := (hFlag so10Realistic3Gen).trans (so10_fastFlags_eq 3 (by decide) [.s10, .s126b, .s45] (by decide))
  have hPS := (hFlag ps3Gen122DeltaRModel).trans (ps_fastFlags_eq 3 (by decide) [.s122, .s1013] (by decide))
  have hU1X := (hFlag sm3Gen3NuRDiracModel).trans (u1X_fastFlags_eq (.univ 1 0 1) (by decide) [.higgs] (by decide))
  have hGold : (compileVacuumSSB su5Broken3NuR3Gen).goldstoneCount = 15 ∧
      (compileVacuumSSB so10Realistic3Gen).goldstoneCount = 36 ∧
      hasColoredScalarProtonDecayRisk sm3GenLeptoquarkModel = true ∧
      hasColoredScalarProtonDecayRisk sm3Gen3NuRLeptoquarkModel = true := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hMemLQ3 : sm3Gen3NuRLeptoquarkModel ∈ multiGroupStructuralMenu.models :=
    (mem_multiGroupMenu_iff _).mpr (Or.inl ⟨.sm3_3, by decide, [.higgs, .leptoquarkS1], by decide, rfl⟩)
  have hMemPS : ps3Gen122DeltaRModel ∈ multiGroupStructuralMenu.models :=
    (mem_multiGroupMenu_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, [.s122, .s1013], by decide, rfl⟩))))
  have hEvalFlags :
      expectedSM3Flags .sm3_3 [.higgs] = ⟨147, .viableSMVacuum, true, true, true, true, true, true, true, true⟩ ∧
      expectedSM3Flags .sm3_0 [.higgs, .zeeBabuH, .zeeBabuK] = ⟨164, .viableSMVacuum, true, true, true, false, true, true, true, true⟩ ∧
      expectedSM3Flags .sm3_0 [.higgs, .leptoquarkS1] = ⟨160, .viableSMVacuum, true, true, true, false, true, true, false, false⟩ ∧
      expectedSM3Flags .sm3_3 [.higgs, .leptoquarkS1] = ⟨167, .viableSMVacuum, true, true, true, true, true, true, true, false⟩ ∧
      expectedSU5Flags (1, 0) [.s5] = ⟨67, .unbrokenGUT, false, false, true, false, false, false, false, false⟩ ∧
      expectedSU5Flags (1, 0) [.s24] = ⟨84, .noEWSBScalar, false, false, true, false, false, false, false, false⟩ ∧
      expectedSU5Flags (3, 3) [.s5, .s24] = ⟨107, .viableSMVacuum, false, true, true, true, true, true, true, false⟩ ∧
      expectedSO10Flags 3 [.s10, .s126b, .s45] = ⟨147, .viableSMVacuum, false, true, true, true, true, true, true, false⟩ ∧
      expectedPSFlags 3 [.s122, .s1013] = ⟨122, .viableSMVacuum, true, false, true, true, true, true, true, false⟩ ∧
      expectedU1XFlags (.univ 1 0 1) [.higgs] = ⟨173, .unbrokenExtraU1, false, true, true, true, false, false, false, false⟩ := by
    decide +kernel
  rw [hEvalFlags.1] at hSM; rw [hEvalFlags.2.1] at hZB; rw [hEvalFlags.2.2.1] at hLQ0; rw [hEvalFlags.2.2.2.1] at hLQ3
  rw [hEvalFlags.2.2.2.2.1] at hSU5U; rw [hEvalFlags.2.2.2.2.2.1] at hSU5Adj; rw [hEvalFlags.2.2.2.2.2.2.1] at hSU5B
  rw [hEvalFlags.2.2.2.2.2.2.2.1] at hSO10; rw [hEvalFlags.2.2.2.2.2.2.2.2.1] at hPS; rw [hEvalFlags.2.2.2.2.2.2.2.2.2] at hU1X
  simp only [AutomatedModelSummary.toFlags, AutomatedModelFlags.mk.injEq] at hSM hZB hLQ0 hLQ3 hSU5U hSU5Adj hSU5B hSO10 hPS hU1X
  refine ⟨⟨hSM.2.1, hSM.2.2.2.2.1, hSM.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.2.1, hSM.2.2.2.2.2.2.2.2.2, hSM.1,
      hZB.2.1, hZB.2.2.2.2.2.2.2.2.1, hZB.2.2.2.2.2.2.2.2.2, hZB.1⟩,
    ⟨hGold.2.2.1, hLQ0.2.2.2.2.2.2.2.2.2, hMemLQ3, hGold.2.2.2, hLQ3.2.2.2.2.2.2.2.2.1, hLQ3.2.2.2.2.2.1, hLQ3.2.2.2.2.2.2.2.2.2⟩,
    ⟨hSU5U.2.1, hSU5U.2.2.2.2.2.2.1, hSU5U.2.2.2.2.2.2.2.1, hSU5Adj.2.1, hSU5Adj.2.2.2.2.2.2.1, hSU5Adj.2.2.2.2.2.2.2.1⟩,
    ⟨hSU5B.2.1, hGold.1, hSU5B.2.2.2.2.2.1, hSU5B.2.2.2.2.2.2.2.2.1, hSU5B.1, hSU5B.2.2.2.2.2.2.2.2.2⟩,
    ⟨hSO10.2.1, hGold.2.1, hSO10.2.2.2.2.2.1, hSO10.2.2.2.2.2.2.2.2.1, hSO10.1⟩,
    ⟨hMemPS, hPS.2.1, hPS.2.2.2.2.2.2.2.1, hPS.2.2.2.1, hPS.2.2.2.2.2.1, hPS.2.2.2.2.2.2.2.2.1, hPS.2.2.2.2.2.2.2.2.2, hPS.1⟩,
    ⟨hU1X.2.1, hU1X.2.2.2.2.2.2.1, hU1X.2.2.2.2.2.2.2.1, hU1X.2.2.2.2.2.1, hU1X.2.2.2.2.2.2.2.2.1, hU1X.1⟩⟩

/-! ## 4. Master Theorem (`automated_multi_group_occam_run_master`) -/

/-- **Master Theorem for the Automated Multi-Group, Vacuum-Checked, Global-Anomaly-Filtered Occam Run:**
unifies the universal MDL bit-horizon equivalence and Goldstone conservation theorem with the
complete kernel-certified 360-model execution, strict `+12` Pati–Salam coverage gain over
`translateLieModel`, measure-theoretic infinite-tail family-wise error bound `< 0.05`, and
concrete benchmark witnesses across all 5 gauge families. -/
theorem automated_multi_group_occam_run_master :
    (∀ m : LieModelSpec,
      (evaluateAutomatedModel m).beatsDirectBaseline =
        beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (automatedDirectVerdict m) ∧
      (evaluateAutomatedModel m).vacuumReport.goldstoneCount +
        (evaluateAutomatedModel m).vacuumReport.dimUnbroken =
        dimReductiveGroup m.gauge) ∧
    (automatedMultiGroupReport.overall =
      ⟨"All 360 Multi-Group Models", 360, 360, 221, 152, 12, 164, 34, 146, 16, 0, 174, 152, 164, 116, 70, 7, 2, some 96⟩ ∧
      automatedMultiGroupReport.overall.oldViableScoredCount < automatedMultiGroupReport.overall.directScoreableCount ∧
      automatedMultiGroupReport.psStats.oldTranslatorScoredCount = 0 ∧
      automatedMultiGroupReport.psStats.directScoreableCount = 12) ∧
    (let winners := multiGroupStructuralMenu.models.filter fun m => (evaluateAutomatedModel m).beatsDirectBaseline
     volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, automatedDirectTube m) / volume chargeNeutralityUnitBox <
       ENNReal.ofReal (preRegisteredAlpha : ℝ) ∧
     0 < remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models ∧
     ∀ ext : List LieModelSpec, ext.Nodup → multiGroupStructuralMenu.models.Disjoint ext →
       (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha multiGroupStructuralMenu.models ∧
       ((multiGroupStructuralMenu.models ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) ∧
    ((evaluateAutomatedModel sm3Gen3NuRModel).cleanPhenoSurvivor = true ∧
     (evaluateAutomatedModel sm3GenZeeBabuModel).cleanPhenoSurvivor = true ∧
     (evaluateAutomatedModel sm3Gen3NuRLeptoquarkModel).cleanPhenoSurvivor = false ∧
     (evaluateAutomatedModel su5MinimalModel).hasViableVacuum = false ∧
     (evaluateAutomatedModel su5Broken3NuR3Gen).vacuumReport.goldstoneCount = 15 ∧
     (evaluateAutomatedModel so10Realistic3Gen).passesSpinZ4 = true ∧
     (evaluateAutomatedModel ps3Gen122DeltaRModel).directScoreable = true ∧
     (evaluateAutomatedModel ps3Gen122DeltaRModel).cleanPhenoSurvivor = false ∧
     (evaluateAutomatedModel sm3Gen3NuRDiracModel).vacuumReport.status = .unbrokenExtraU1) := by
  have h360 := automated_multi_group_360_certified
  have hfw := automated_multi_group_familyWise_sound
  have hbm := automated_multi_group_benchmark_witnesses
  refine ⟨fun m => ⟨evaluateAutomatedModel_beatsDirectBaseline_eq_mdl m, ?_⟩,
    ⟨h360.1, h360.2.2.2.2.2.2.1, h360.2.2.2.2.2.2.2.1, h360.2.2.2.2.2.2.2.2.1⟩,
    ⟨hfw.2.1, hfw.2.2.1, hfw.2.2.2.2⟩,
    ⟨hbm.1.2.2.2.2.2.1, hbm.1.2.2.2.2.2.2.2.2.2.1, hbm.2.1.2.2.2.2.2.2, hbm.2.2.1.2.1,
     hbm.2.2.2.1.2.1, hbm.2.2.2.2.1.2.2.1, hbm.2.2.2.2.2.1.2.2.1, hbm.2.2.2.2.2.1.2.2.2.2.2.2.1,
     hbm.2.2.2.2.2.2.1⟩⟩
  have hg := goldstone_plus_unbroken_eq_dimGauge m
  change (compileVacuumSSB m).goldstoneCount + (compileVacuumSSB m).dimUnbroken = dimReductiveGroup m.gauge
  omega

end EverythingIsALie.Foundations.Occam