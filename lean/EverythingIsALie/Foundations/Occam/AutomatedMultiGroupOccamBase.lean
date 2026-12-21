/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.MultiGroupOccamMenu
import EverythingIsALie.Foundations.Translators.SSBAndVacuumCompiler
import EverythingIsALie.Foundations.Translators.GeneralModelTranslator

/-!
# Automated Multi-Group Vacuum, Translator, and Bordism Pipeline (Base)

Defines the unified algorithmic Occam pipeline combining `compileVacuumSSB`,
`translateGeneralLieModel`, `compileLagrangianBudget`, `passesGlobalAnomalyFilter`, and
`passesSpinZ4ModelFilter`:
1. **Pure-Data Model Summary (`AutomatedModelSummary`, `evaluateAutomatedModel`):** zero `Prop`
   fields, zero model-name matching, exact equivalence (`evaluateAutomatedModel_beatsDirectBaseline_eq_mdl`)
   between the `rawDirect` `α = 0.05` MDL bit horizons (`171` bits for `.exactZeroDials`, `103` bits
   for `.oneFreeBmLDial`) and `beatsBaselineByMDL` under `automatedDirectVerdict`, plus Lebesgue
   acceptance-region chance-fit soundness (`automatedDirectVerdict_chanceFit_sound`).
2. **Kernel-Equivalent Flag Projection & Additive Family Statistics (`AutomatedModelFlags`,
   `fastFlagsOf`, `toFlags_eq_fastFlagsOf`, `FamilyOccamStats`, `summarizeFlags_append`):**
   proves natural flavor conservation (`hasTreeLevelFCNC = false`) for single-Higgs models, zero
   colored-scalar proton-decay risk when no colored scalar is present, and additive aggregation for
   `automatedMultiGroupReport`.
3. **Kernel-Certified Extended 3-Generation SM Family (`sm3Family_stats_certified`):** exact
   certified summary across all `48` models in `sm3ExtendedModels`.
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

/-! ## 1. Unified Automated Pipeline (`AutomatedModelSummary`, `evaluateAutomatedModel`) -/

/-- Exact `rawDirect` `α = 0.05` MDL bit horizon under `lieModelEncoder` inside `[-1, 1]³`
(`171` bits for `.exactZeroDials`, `103` bits for `.oneFreeBmLDial`, `none` for `.cannotQuantize`). -/
def directMdlBitHorizon : ChargeNeutralityPred → Option ℕ
  | .exactZeroDials => some 171 | .oneFreeBmLDial => some 103 | .cannotQuantize _ => none

/-- Exact equivalence between `p.unitBoxChanceFit < modelAlphaShare preRegisteredAlpha m` and
`descriptionLength m ≤ h` for both scoreable charge-neutrality classes. -/
theorem directMdlBitHorizon_iff_lt_alphaShare (m : LieModelSpec) :
    (ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit < modelAlphaShare preRegisteredAlpha m ↔
      descriptionLength m ≤ 171) ∧
    (ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit < modelAlphaShare preRegisteredAlpha m ↔
      descriptionLength m ≤ 103) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨h171, h172⟩, _, ⟨h103, h104⟩⟩ := extended_menu_additional_descriptionLengths
  have hα : (0 : ℚ) ≤ preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  refine ⟨⟨fun hlt => by by_contra hgt; exact h172 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 172 ≤ descriptionLength m by omega)) hα)),
    fun hle => lt_of_lt_of_le h171 (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) hle) hα)⟩,
    ⟨fun hlt => by by_contra hgt; exact h104 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 104 ≤ descriptionLength m by omega)) hα)),
    fun hle => lt_of_lt_of_le h103 (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) hle) hα)⟩⟩

/-- `true` iff a compiled vacuum status yields a viable SM-preserving electroweak vacuum. -/
def _root_.EverythingIsALie.Foundations.Translators.VacuumStatus.isViable : VacuumStatus → Bool
  | .viableSMVacuum | .nonCustodialTripletPresent => true | _ => false

/-- Pure-data automated evaluation summary for an arbitrary `LieModelSpec` (zero `Prop` fields). -/
structure AutomatedModelSummary where
  descBits            : ℕ
  vacuumReport        : VacuumSSBReport
  generalOutcome      : GeneralTranslationOutcome
  budget              : LagrangianBudget
  passesWitten        : Bool
  passesSpinZ4        : Bool
  hasViableVacuum     : Bool
  directScoreable     : Bool
  beatsDirectBaseline : Bool
  cleanPhenoSurvivor  : Bool
  deriving DecidableEq, Repr

/-- Exact `rawDirect` `α = 0.05` MDL baseline-beating predicate evaluated from description length,
vacuum/translation scoreability, Witten global-anomaly pass, and base `TranslationOutcome`. -/
def beatsDirectBaselineOf (descBits : ℕ) (directScoreable passesWitten : Bool)
    (baseOut : TranslationOutcome) : Bool :=
  directScoreable && passesWitten &&
  match baseOut with
  | .cannotScore _ => false
  | .translated sig _ _ =>
      passesDirectGroupTheoryGate sig &&
      match directMdlBitHorizon sig.chargeNeutrality with
      | some h => decide (descBits ≤ h) | none => false

/-- **Unified Automated Vacuum + General-Translator + Bordism Evaluator:** operates algorithmically
on any `LieModelSpec` without model-name matching. -/
def evaluateAutomatedModel (m : LieModelSpec) : AutomatedModelSummary :=
  let descBits := descriptionLength m; let vac := compileVacuumSSB m
  let gOut := translateGeneralLieModel m; let budget := compileLagrangianBudget m
  let witt := passesGlobalAnomalyFilter m; let z4 := passesSpinZ4ModelFilter m
  let viable := vac.status.isViable; let scoreable := viable && gOut.isTranslated
  let beats := beatsDirectBaselineOf descBits scoreable witt gOut.toBaseOutcome
  let clean := beats && !hasTreeLevelFCNC m && !hasColoredScalarProtonDecayRisk m &&
    !hasColoredDiquarkRisk m && !hasSMZ6FractionalScalar m &&
    !gOut.forcesPSMassRelations && vac.custodialTreeExact
  ⟨descBits, vac, gOut, budget, witt, z4, viable, scoreable, beats, clean⟩

/-- Direct-readings `TranslatorVerdict` gated by the executable vacuum/SSB check and Witten
`SU(2)/Sp(k)` global-anomaly filter, backed by `translateGeneralLieModel`. -/
def automatedDirectVerdict (m : LieModelSpec) : TranslatorVerdict :=
  let vac := compileVacuumSSB m
  if !vac.status.isViable then .cannotScore "Vacuum/SSB check failed (no viable SM-preserving electroweak vacuum)"
  else if !passesGlobalAnomalyFilter m then .cannotScore "Model fails Witten SU(2)/Sp(k) global anomaly filter"
  else (translateGeneralLieModel m).toTranslatorVerdict

/-- Stage-1 `α = 0.05` charge-neutrality acceptance tube in `Obs 3` associated with
`automatedDirectVerdict m` (`∅` whenever unscored or rejected by vacuum/global-anomaly filters). -/
def automatedDirectTube (m : LieModelSpec) : Set (Obs 3) :=
  let vac := compileVacuumSSB m
  if !vac.status.isViable || !passesGlobalAnomalyFilter m then ∅
  else match (translateGeneralLieModel m).toBaseOutcome with
    | .cannotScore _ => ∅
    | .translated sig _ _ => chargeNeutralityAcceptanceRegion sig.chargeNeutrality

/-- **Exact MDL Equivalence Theorem:** for every `m : LieModelSpec`, `(evaluateAutomatedModel m).beatsDirectBaseline`
agrees identically with `beatsBaselineByMDL` under `automatedDirectVerdict` at `α = 0.05`. -/
theorem evaluateAutomatedModel_beatsDirectBaseline_eq_mdl (m : LieModelSpec) :
    (evaluateAutomatedModel m).beatsDirectBaseline =
      beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (automatedDirectVerdict m) := by
  unfold evaluateAutomatedModel beatsDirectBaselineOf automatedDirectVerdict; dsimp only
  cases hv : (compileVacuumSSB m).status.isViable
  · simp [beatsBaselineByMDL]
  · cases hw : passesGlobalAnomalyFilter m
    · simp [beatsBaselineByMDL]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_true]
      unfold GeneralTranslationOutcome.toTranslatorVerdict
      cases ho : translateGeneralLieModel m with
      | cannotScore _ _ =>
        simp [GeneralTranslationOutcome.isTranslated, GeneralTranslationOutcome.toBaseOutcome,
          TranslationOutcome.toTranslatorVerdict, beatsBaselineByMDL]
      | translated gsig =>
        simp only [GeneralTranslationOutcome.isTranslated, GeneralTranslationOutcome.toBaseOutcome,
          TranslationOutcome.toTranslatorVerdict, beatsBaselineByMDL, passesUniformFitGate, Bool.true_and]
        obtain ⟨h171, h103⟩ := directMdlBitHorizon_iff_lt_alphaShare m
        cases hcn : gsig.base.chargeNeutrality with
        | exactZeroDials =>
          have hchi : decide (ChargeNeutralityPred.exactZeroDials.publishedChi2 ≤ chi2CritOfDof ChargeNeutralityPred.exactZeroDials.testedDof .alpha005) = true :=
            decide_eq_true (by norm_num [ChargeNeutralityPred.publishedChi2, ChargeNeutralityPred.testedDof, chi2CritOfDof])
          simp only [directMdlBitHorizon, hchi, show decide (0 < ChargeNeutralityPred.exactZeroDials.testedDof) = true by decide, Bool.and_true]
          by_cases h : descriptionLength m ≤ 171
          · simp [h, h171.mpr h]
          · simp only [h, decide_false, Bool.and_false, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inr fun hc => h (h171.mp hc)
        | oneFreeBmLDial =>
          have hchi : decide (ChargeNeutralityPred.oneFreeBmLDial.publishedChi2 ≤ chi2CritOfDof ChargeNeutralityPred.oneFreeBmLDial.testedDof .alpha005) = true :=
            decide_eq_true (by norm_num [ChargeNeutralityPred.publishedChi2, ChargeNeutralityPred.testedDof, chi2CritOfDof])
          simp only [directMdlBitHorizon, hchi, show decide (0 < ChargeNeutralityPred.oneFreeBmLDial.testedDof) = true by decide, Bool.and_true]
          by_cases h : descriptionLength m ≤ 103
          · simp [h, h103.mpr h]
          · simp only [h, decide_false, Bool.and_false, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inr fun hc => h (h103.mp hc)
        | cannotQuantize r => simp [directMdlBitHorizon, passesDirectGroupTheoryGate, hcn]

/-- **Measure-Theoretic Chance-Fit Soundness** for `automatedDirectVerdict` and `automatedDirectTube`. -/
theorem automatedDirectVerdict_chanceFit_sound (m : LieModelSpec) :
    0 ≤ (automatedDirectVerdict m).chanceFit ∧
    volume (chargeNeutralityUnitBox ∩ automatedDirectTube m) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal (((automatedDirectVerdict m).chanceFit : ℚ) : ℝ) := by
  unfold automatedDirectVerdict automatedDirectTube; dsimp only
  cases hv : (compileVacuumSSB m).status.isViable
  · simp [TranslatorVerdict.chanceFit]
  · cases hw : passesGlobalAnomalyFilter m
    · simp [TranslatorVerdict.chanceFit]
    · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      unfold GeneralTranslationOutcome.toTranslatorVerdict
      cases ho : (translateGeneralLieModel m).toBaseOutcome with
      | cannotScore _ => simp [TranslationOutcome.toTranslatorVerdict, TranslatorVerdict.chanceFit]
      | translated sig _ _ =>
        simp only [TranslationOutcome.toTranslatorVerdict, TranslatorVerdict.chanceFit]
        refine ⟨?_, chargeNeutrality_unitBox_acceptance_le sig.chargeNeutrality⟩
        cases sig.chargeNeutrality <;> norm_num [ChargeNeutralityPred.unitBoxChanceFit]

/-! ## 2. Kernel-Equivalent Flag Projection and Additive Family Statistics -/

/-- Fast base `TranslationOutcome` matching `(translateGeneralLieModel m).toBaseOutcome`. -/
def fastBaseOutcome (m : LieModelSpec) : TranslationOutcome :=
  match translateLieModel m with
  | .translated sig td ef => .translated sig td ef
  | .cannotScore reason =>
      match patiSalamGate m with
      | some ps =>
          let baseSig := ps.toGroupTheorySignature
          .translated baseSig baseSig.chargeNeutrality.directDials baseSig.extraFreeParamCount
      | none => .cannotScore reason

/-- Fast Pati–Salam mass-relation flag matching `(translateGeneralLieModel m).forcesPSMassRelations`. -/
def fastForcesPS (m : LieModelSpec) : Bool :=
  match translateLieModel m with
  | .translated _ _ _ => false
  | .cannotScore _ =>
      match patiSalamGate m with
      | some ps => ps.forcesDiracMassRelations
      | none => false

theorem translateGeneralLieModel_base_eq_fast (m : LieModelSpec) :
    (translateGeneralLieModel m).toBaseOutcome = fastBaseOutcome m ∧
    (translateGeneralLieModel m).isTranslated = (fastBaseOutcome m).isTranslated ∧
    (translateGeneralLieModel m).forcesPSMassRelations = fastForcesPS m := by
  unfold translateGeneralLieModel fastBaseOutcome fastForcesPS; dsimp only
  cases translateLieModel m with
  | translated _ _ _ =>
      simp [GeneralTranslationOutcome.toBaseOutcome, GeneralTranslationOutcome.isTranslated,
        GeneralTranslationOutcome.forcesPSMassRelations, TranslationOutcome.isTranslated]
  | cannotScore _ =>
      cases patiSalamGate m <;>
        simp [GeneralTranslationOutcome.toBaseOutcome, GeneralTranslationOutcome.isTranslated,
          GeneralTranslationOutcome.forcesPSMassRelations, TranslationOutcome.isTranslated]

private lemma nodup_length_le_one_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₂.length ≤ 1) : l₁.length ≤ 1 := by
  match l₁ with
  | [] | [_] => simp
  | a :: b :: _ =>
    exfalso; have ha := hsub a (by simp); have hb := hsub b (by simp)
    have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    match l₂, hlen, ha, hb with
    | [], _, ha, _ => cases ha
    | [c], _, ha, hb => simp only [List.mem_singleton] at ha hb; exact hne (ha.trans hb.symm)
    | _ :: _ :: _, hlen, _, _ => simp at hlen

/-- Every single-Higgs model (`(ewHiggsScalarIdxs m).length ≤ 1`) has `hasTreeLevelFCNC m = false`. -/
theorem hasTreeLevelFCNC_eq_false_of_ewHiggs_len_le_one (m : LieModelSpec)
    (h : (ewHiggsScalarIdxs m).length ≤ 1) : hasTreeLevelFCNC m = false := by
  unfold hasTreeLevelFCNC; dsimp only; rw [List.any_eq_false]; intro t _; rw [decide_eq_true_eq, not_le]
  refine Nat.lt_of_le_of_lt (nodup_length_le_one_of_subset (List.nodup_dedup _) ?_ h) (by decide)
  intro j hj; rcases List.mem_filterMap.mp (List.mem_dedup.mp hj) with ⟨t', ht', hsj⟩
  have ht1 := (List.mem_filter.mp (List.mem_filter.mp ht').1).2; rw [hsj] at ht1; simpa using ht1

/-- Any SM-like model without colored scalars has `hasColoredScalarProtonDecayRisk m = false`. -/
theorem hasColoredScalarProtonDecayRisk_eq_false_of_no_colored_sm (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2])
    (hno : ∀ s ∈ m.scalars, isTrivialRep (.su 3) (s.reps ⟨0, by rw [hF]; decide⟩) = true) :
    hasColoredScalarProtonDecayRisk m = false := by
  unfold hasColoredScalarProtonDecayRisk; rw [dif_pos hF]; dsimp only; rw [List.any_eq_false]; intro j hj; exfalso
  rw [List.mem_filter] at hj; have hlt : j < m.scalars.length := List.mem_range.mp hj.1
  rw [List.getElem?_eq_getElem hlt] at hj; simpa [hno m.scalars[j] (List.getElem_mem hlt)] using hj.2

/-- Any SM-like model without colored scalars has `hasColoredDiquarkRisk m = false`. -/
theorem hasColoredDiquarkRisk_eq_false_of_no_colored_sm (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2])
    (hno : ∀ s ∈ m.scalars, isTrivialRep (.su 3) (s.reps ⟨0, by rw [hF]; decide⟩) = true) :
    hasColoredDiquarkRisk m = false := by
  unfold hasColoredDiquarkRisk; rw [dif_pos hF]; dsimp only; rw [List.any_eq_false]; intro j hj; exfalso
  rw [List.mem_filter] at hj; have hlt : j < m.scalars.length := List.mem_range.mp hj.1
  rw [List.getElem?_eq_getElem hlt] at hj; simpa [hno m.scalars[j] (List.getElem_mem hlt)] using hj.2

/-- Compact pure-data flag record projected from `AutomatedModelSummary` for additive aggregation. -/
structure AutomatedModelFlags where
  descBits            : ℕ
  vacuumStatus        : VacuumStatus
  custodialTreeExact  : Bool
  oldTranslated       : Bool
  passesWitten        : Bool
  passesSpinZ4        : Bool
  hasViableVacuum     : Bool
  directScoreable     : Bool
  beatsDirectBaseline : Bool
  cleanPhenoSurvivor  : Bool
  deriving DecidableEq, Repr

def AutomatedModelSummary.toFlags (oldTr : Bool) (s : AutomatedModelSummary) : AutomatedModelFlags :=
  ⟨s.descBits, s.vacuumReport.status, s.vacuumReport.custodialTreeExact, oldTr,
   s.passesWitten, s.passesSpinZ4, s.hasViableVacuum, s.directScoreable,
   s.beatsDirectBaseline, s.cleanPhenoSurvivor⟩

/-- Short-circuiting kernel-equivalent flag evaluator. -/
def fastFlagsOf (m : LieModelSpec) : AutomatedModelFlags :=
  let db := descriptionLength m; let vac := compileVacuumSSB m
  let viable := vac.status.isViable; let oldTr := (translateLieModel m).isTranslated
  let baseOut := fastBaseOutcome m; let witt := passesGlobalAnomalyFilter m
  let z4 := passesSpinZ4ModelFilter m; let scoreable := viable && baseOut.isTranslated
  let beats := beatsDirectBaselineOf db scoreable witt baseOut
  let clean :=
    if beats && vac.custodialTreeExact && !fastForcesPS m &&
       !hasSMZ6FractionalScalar m && !hasColoredScalarProtonDecayRisk m &&
       !hasColoredDiquarkRisk m then
      if (ewHiggsScalarIdxs m).length ≤ 1 then true else !hasTreeLevelFCNC m
    else false
  ⟨db, vac.status, vac.custodialTreeExact, oldTr, witt, z4, viable, scoreable, beats, clean⟩

theorem toFlags_eq_fastFlagsOf (m : LieModelSpec) :
    (evaluateAutomatedModel m).toFlags (translateLieModel m).isTranslated = fastFlagsOf m := by
  obtain ⟨hbase, histr, hfps⟩ := translateGeneralLieModel_base_eq_fast m
  unfold evaluateAutomatedModel AutomatedModelSummary.toFlags fastFlagsOf; simp only [hbase, histr, hfps]; congr 1
  by_cases hb : beatsDirectBaselineOf (descriptionLength m)
      ((compileVacuumSSB m).status.isViable && (fastBaseOutcome m).isTranslated)
      (passesGlobalAnomalyFilter m) (fastBaseOutcome m) = true
  · by_cases hc : (compileVacuumSSB m).custodialTreeExact = true
    · by_cases hps : fastForcesPS m = true
      · simp [hb, hc, hps]
      · by_cases hz6 : hasSMZ6FractionalScalar m = true
        · simp [hb, hc, hps, hz6]
        · by_cases hp : hasColoredScalarProtonDecayRisk m = true
          · simp [hb, hc, hps, hz6, hp]
          · by_cases hd : hasColoredDiquarkRisk m = true
            · simp [hb, hc, hps, hz6, hp, hd]
            · simp only [hb, hc, Bool.eq_false_iff.mpr hps, Bool.eq_false_iff.mpr hz6,
                Bool.eq_false_iff.mpr hp, Bool.eq_false_iff.mpr hd,
                Bool.not_false, Bool.true_and, Bool.and_true, ↓reduceIte]
              by_cases h1 : (ewHiggsScalarIdxs m).length ≤ 1
              · simp [h1, hasTreeLevelFCNC_eq_false_of_ewHiggs_len_le_one m h1]
              · simp [h1]
    · simp [hb, Bool.eq_false_iff.mpr hc]
  · simp [Bool.eq_false_iff.mpr hb]

def minOptNat : Option ℕ → Option ℕ → Option ℕ | none, b => b | a, none => a | some x, some y => some (min x y)
private lemma minOptNat_assoc (a b c : Option ℕ) : minOptNat (minOptNat a b) c = minOptNat a (minOptNat b c) := by
  cases a <;> cases b <;> cases c <;> simp [minOptNat, min_assoc]
def minWinnerBits : List AutomatedModelFlags → Option ℕ
  | [] => none | f :: fs => if f.beatsDirectBaseline then minOptNat (some f.descBits) (minWinnerBits fs) else minWinnerBits fs
private lemma minWinnerBits_append (l₁ l₂ : List AutomatedModelFlags) :
    minWinnerBits (l₁ ++ l₂) = minOptNat (minWinnerBits l₁) (minWinnerBits l₂) := by
  induction l₁ with
  | nil => simp [minWinnerBits, minOptNat]
  | cons f fs ih => simp only [List.cons_append, minWinnerBits, ih]; cases f.beatsDirectBaseline <;> simp [minOptNat_assoc]

/-- Pure-data per-family and global summary counts produced by the automated multi-group run. -/
structure FamilyOccamStats where
  familyName                : String
  totalModels               : ℕ
  wittenSafeCount           : ℕ
  spinZ4SafeCount           : ℕ
  viableSMVacuumCount       : ℕ
  nonCustodialTripletCount  : ℕ
  viableVacuumCount         : ℕ
  noEWSBCount               : ℕ
  unbrokenGUTCount          : ℕ
  unbrokenExtraU1Count      : ℕ
  coloredOrChargedOnlyCount : ℕ
  oldTranslatorScoredCount  : ℕ
  oldViableScoredCount      : ℕ
  directScoreableCount      : ℕ
  beatsDirectBaselineCount  : ℕ
  spinZ4WinnersCount        : ℕ
  cleanPhenoSurvivorCount   : ℕ
  spinZ4CleanSurvivorCount  : ℕ
  minWinnerDescBits         : Option ℕ
  deriving DecidableEq, Repr

def summarizeFlags (name : String) (fs : List AutomatedModelFlags) : FamilyOccamStats :=
  ⟨name, fs.length, (fs.filter (·.passesWitten)).length, (fs.filter (·.passesSpinZ4)).length,
   (fs.filter (·.vacuumStatus == .viableSMVacuum)).length, (fs.filter (·.vacuumStatus == .nonCustodialTripletPresent)).length,
   (fs.filter (·.hasViableVacuum)).length, (fs.filter (·.vacuumStatus == .noEWSBScalar)).length,
   (fs.filter (·.vacuumStatus == .unbrokenGUT)).length, (fs.filter (·.vacuumStatus == .unbrokenExtraU1)).length,
   (fs.filter (·.vacuumStatus == .coloredOrChargedOnly)).length,
   (fs.filter (·.oldTranslated)).length, (fs.filter fun f => f.hasViableVacuum && f.oldTranslated).length,
   (fs.filter (·.directScoreable)).length, (fs.filter (·.beatsDirectBaseline)).length,
   (fs.filter fun f => f.beatsDirectBaseline && f.passesSpinZ4).length,
   (fs.filter (·.cleanPhenoSurvivor)).length, (fs.filter fun f => f.cleanPhenoSurvivor && f.passesSpinZ4).length,
   minWinnerBits fs⟩

def combineFamilyStats (name : String) (a b : FamilyOccamStats) : FamilyOccamStats :=
  ⟨name, a.totalModels + b.totalModels, a.wittenSafeCount + b.wittenSafeCount, a.spinZ4SafeCount + b.spinZ4SafeCount,
   a.viableSMVacuumCount + b.viableSMVacuumCount, a.nonCustodialTripletCount + b.nonCustodialTripletCount,
   a.viableVacuumCount + b.viableVacuumCount, a.noEWSBCount + b.noEWSBCount, a.unbrokenGUTCount + b.unbrokenGUTCount,
   a.unbrokenExtraU1Count + b.unbrokenExtraU1Count,
   a.coloredOrChargedOnlyCount + b.coloredOrChargedOnlyCount, a.oldTranslatorScoredCount + b.oldTranslatorScoredCount,
   a.oldViableScoredCount + b.oldViableScoredCount, a.directScoreableCount + b.directScoreableCount,
   a.beatsDirectBaselineCount + b.beatsDirectBaselineCount, a.spinZ4WinnersCount + b.spinZ4WinnersCount,
   a.cleanPhenoSurvivorCount + b.cleanPhenoSurvivorCount, a.spinZ4CleanSurvivorCount + b.spinZ4CleanSurvivorCount,
   minOptNat a.minWinnerDescBits b.minWinnerDescBits⟩

def emptyFamilyStats (name : String) : FamilyOccamStats := ⟨name, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, none⟩

def addFlagStats (acc : FamilyOccamStats) (f : AutomatedModelFlags) : FamilyOccamStats :=
  ⟨acc.familyName, acc.totalModels + 1, acc.wittenSafeCount + (if f.passesWitten then 1 else 0),
   acc.spinZ4SafeCount + (if f.passesSpinZ4 then 1 else 0), acc.viableSMVacuumCount + (if f.vacuumStatus == .viableSMVacuum then 1 else 0),
   acc.nonCustodialTripletCount + (if f.vacuumStatus == .nonCustodialTripletPresent then 1 else 0),
   acc.viableVacuumCount + (if f.hasViableVacuum then 1 else 0), acc.noEWSBCount + (if f.vacuumStatus == .noEWSBScalar then 1 else 0),
   acc.unbrokenGUTCount + (if f.vacuumStatus == .unbrokenGUT then 1 else 0),
   acc.unbrokenExtraU1Count + (if f.vacuumStatus == .unbrokenExtraU1 then 1 else 0),
   acc.coloredOrChargedOnlyCount + (if f.vacuumStatus == .coloredOrChargedOnly then 1 else 0),
   acc.oldTranslatorScoredCount + (if f.oldTranslated then 1 else 0),
   acc.oldViableScoredCount + (if f.hasViableVacuum && f.oldTranslated then 1 else 0),
   acc.directScoreableCount + (if f.directScoreable then 1 else 0), acc.beatsDirectBaselineCount + (if f.beatsDirectBaseline then 1 else 0),
   acc.spinZ4WinnersCount + (if f.beatsDirectBaseline && f.passesSpinZ4 then 1 else 0),
   acc.cleanPhenoSurvivorCount + (if f.cleanPhenoSurvivor then 1 else 0),
   acc.spinZ4CleanSurvivorCount + (if f.cleanPhenoSurvivor && f.passesSpinZ4 then 1 else 0),
   if f.beatsDirectBaseline then minOptNat acc.minWinnerDescBits (some f.descBits) else acc.minWinnerDescBits⟩

private lemma foldl_addFlagStats_eq_combine (acc : FamilyOccamStats) (fs : List AutomatedModelFlags) :
    fs.foldl addFlagStats acc = combineFamilyStats acc.familyName acc (summarizeFlags "" fs) := by
  induction fs generalizing acc with
  | nil => cases acc with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a18 => cases a18 <;> rfl
  | cons f fs ih =>
    rw [List.foldl_cons, ih]
    cases acc with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [addFlagStats, combineFamilyStats, summarizeFlags, List.length_cons, List.filter_cons, minWinnerBits]
      congr 1
      · omega
      all_goals try (split_ifs <;> simp <;> omega)
      cases f.beatsDirectBaseline <;> simp [minOptNat_assoc]

theorem summarizeFlags_eq_foldl (name : String) (fs : List AutomatedModelFlags) :
    summarizeFlags name fs = fs.foldl addFlagStats (emptyFamilyStats name) := by
  rw [foldl_addFlagStats_eq_combine]
  cases h : summarizeFlags "" fs with
  | mk _ b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 =>
    have hname : summarizeFlags name fs =
        ⟨name, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩ := by
      unfold summarizeFlags at h ⊢; cases h; rfl
    rw [hname]; simp [combineFamilyStats, emptyFamilyStats, minOptNat]

theorem summarizeFlags_append (name n₁ n₂ : String) (l₁ l₂ : List AutomatedModelFlags) :
    summarizeFlags name (l₁ ++ l₂) = combineFamilyStats name (summarizeFlags n₁ l₁) (summarizeFlags n₂ l₂) := by
  simp [summarizeFlags, combineFamilyStats, List.filter_append, List.length_append, minWinnerBits_append]

def summarizeAutomatedFamily (name : String) (ms : List LieModelSpec) : FamilyOccamStats :=
  summarizeFlags name (ms.map fun m => (evaluateAutomatedModel m).toFlags (translateLieModel m).isTranslated)

theorem summarizeAutomatedFamily_eq_fast (name : String) (ms : List LieModelSpec) :
    summarizeAutomatedFamily name ms = summarizeFlags name (ms.map fastFlagsOf) := by
  unfold summarizeAutomatedFamily; congr 1
  exact List.map_congr_left fun m _ => toFlags_eq_fastFlagsOf m

theorem summarizeAutomatedFamily_append (name n₁ n₂ : String) (l₁ l₂ : List LieModelSpec) :
    summarizeAutomatedFamily name (l₁ ++ l₂) =
      combineFamilyStats name (summarizeAutomatedFamily n₁ l₁) (summarizeAutomatedFamily n₂ l₂) := by
  unfold summarizeAutomatedFamily; rw [List.map_append, summarizeFlags_append]

/-- Complete automated report across `multiGroupStructuralMenu` (`360` models) and all 5 families. -/
structure AutomatedMultiGroupReport where
  overall   : FamilyOccamStats
  sm3Stats  : FamilyOccamStats
  su5Stats  : FamilyOccamStats
  so10Stats : FamilyOccamStats
  psStats   : FamilyOccamStats
  u1XStats  : FamilyOccamStats
  deriving DecidableEq, Repr

def automatedMultiGroupReport : AutomatedMultiGroupReport :=
  ⟨summarizeAutomatedFamily "All 360 Multi-Group Models" multiGroupStructuralMenu.models,
   summarizeAutomatedFamily "SM3 Extended" sm3ExtendedModels,
   summarizeAutomatedFamily "SU(5) Family" su5FamilyModels,
   summarizeAutomatedFamily "SO(10) Family" so10FamilyModels,
   summarizeAutomatedFamily "Pati-Salam Family" patiSalamFamilyModels,
   summarizeAutomatedFamily "U(1)_X Family" u1XFamilyModels⟩

/-! ## 3. Kernel-Certified `SM3` Extended Family (`48` Models) -/

lemma patiSalamGate_eq_none_of_gauge_ne {m : LieModelSpec} (hne : m.gauge ≠ patiSalamGroup) :
    patiSalamGate m = none := by unfold patiSalamGate; simp [hne]

lemma fastBaseOutcome_eq_translateLieModel_of_gauge_ne {m : LieModelSpec}
    (hne : m.gauge ≠ patiSalamGroup) : fastBaseOutcome m = translateLieModel m := by
  unfold fastBaseOutcome
  cases translateLieModel m with
  | translated _ _ _ => rfl
  | cannotScore _ => simp [patiSalamGate_eq_none_of_gauge_ne hne]

lemma fastForcesPS_eq_false_of_gauge_ne {m : LieModelSpec} (hne : m.gauge ≠ patiSalamGroup) :
    fastForcesPS m = false := by
  unfold fastForcesPS
  cases translateLieModel m with
  | translated _ _ _ => rfl
  | cannotScore _ => simp [patiSalamGate_eq_none_of_gauge_ne hne]

def mkSM3 (f : SM3FermionTag) (sc : List SMExtScalarTag) : LieModelSpec :=
  ⟨smGroup, 0, f.fermions, [], sc.map SMExtScalarTag.toSpec⟩

private def expectedSM3Gate (f : SM3FermionTag) (sc : List SMExtScalarTag) : Bool :=
  match f with
  | .sm3_0 | .sm3VLQuark => sc.contains .tripletY1 || (sc.contains .zeeBabuH && sc.contains .zeeBabuK)
  | .sm3_1 | .sm3_2 | .sm3_3 | .sm3VLLep => sc != []

private def sm3TrOk (f : SM3FermionTag) (sc : List SMExtScalarTag) (o : TranslationOutcome) : Bool :=
  match o with
  | .cannotScore _ => false
  | .translated sig _ _ =>
      if sc.isEmpty then true
      else (passesDirectGroupTheoryGate sig == expectedSM3Gate f sc) && (sig.chargeNeutrality == .exactZeroDials)

private lemma sm3_af (f : SM3FermionTag) (hf : f ∈ allSM3Fermions) : IsReductiveAnomalyFree smGroup f.fermions :=
  multiGroupStructuralMenu.allAnomalyFree (mkSM3 f []) ((mem_multiGroupMenu_iff _).mpr (Or.inl ⟨f, hf, [], by decide, rfl⟩))

private lemma sm3_tr_0 (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : sm3TrOk .sm3_0 sc (translateLieModel (mkSM3 .sm3_0 sc)) = true := by
  have hAF := sm3_af .sm3_0 (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)
private lemma sm3_tr_1 (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : sm3TrOk .sm3_1 sc (translateLieModel (mkSM3 .sm3_1 sc)) = true := by
  have hAF := sm3_af .sm3_1 (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)
private lemma sm3_tr_2 (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : sm3TrOk .sm3_2 sc (translateLieModel (mkSM3 .sm3_2 sc)) = true := by
  have hAF := sm3_af .sm3_2 (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)
private lemma sm3_tr_3 (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : sm3TrOk .sm3_3 sc (translateLieModel (mkSM3 .sm3_3 sc)) = true := by
  have hAF := sm3_af .sm3_3 (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)
private lemma sm3_tr_vlLep (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : (translateLieModel (mkSM3 .sm3VLLep sc)).isTranslated = true ∧ (sc ≠ [] → 172 ≤ descriptionLength (mkSM3 .sm3VLLep sc)) := by
  have hAF := sm3_af .sm3VLLep (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)
private lemma sm3_tr_vlQuark (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) : (translateLieModel (mkSM3 .sm3VLQuark sc)).isTranslated = true ∧ (sc ≠ [] → 172 ≤ descriptionLength (mkSM3 .sm3VLQuark sc)) := by
  have hAF := sm3_af .sm3VLQuark (by decide); simp only [sm3ScalarSectors, List.mem_cons, List.not_mem_nil, or_false] at hsc
  rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mkSM3; rw [translateLieModel, decide_eq_true hAF, Bool.not_true, if_neg Bool.false_ne_true, dif_pos rfl, dif_pos (by decide : 1 ≤ smGroup.numU1)]; clear hAF; decide +kernel)

def expectedSM3Flags (f : SM3FermionTag) (sc : List SMExtScalarTag) : AutomatedModelFlags :=
  let m := mkSM3 f sc; let db := descriptionLength m; let vac := compileVacuumSSB m
  let viable := vac.status.isViable; let beats := viable && expectedSM3Gate f sc && decide (db ≤ 171)
  let clean := beats && vac.custodialTreeExact && !sc.contains .leptoquarkS1 &&
    !sc.contains .diquark6 && (sc != [.higgs, .higgs])
  ⟨db, vac.status, vac.custodialTreeExact, true, true, f == .sm3_3, viable, viable, beats, clean⟩

private lemma sm3_pheno_checks :
    (∀ f ∈ ([.sm3_0, .sm3_1, .sm3_2, .sm3_3] : List SM3FermionTag),
      ∀ sc ∈ ([ [.higgs, .leptoquarkS1], [.higgs, .diquark6] ] : List (List SMExtScalarTag)),
        hasColoredScalarProtonDecayRisk (mkSM3 f sc) = sc.contains .leptoquarkS1 ∧
        hasColoredDiquarkRisk (mkSM3 f sc) = true) ∧
    (∀ f ∈ ([.sm3_1, .sm3_2, .sm3_3] : List SM3FermionTag),
      hasTreeLevelFCNC (mkSM3 f [.higgs, .higgs]) = true) := by
  refine ⟨fun f hf4 sc hsc2 => ?_, fun f hf3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf4 hsc2
    rcases hf4 with rfl | rfl | rfl | rfl <;> (rcases hsc2 with rfl | rfl <;> decide +kernel)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf3
    rcases hf3 with rfl | rfl | rfl <;> decide +kernel

private lemma sm3_aux_z4 :
    ∀ f ∈ allSM3Fermions, ∀ sc ∈ sm3ScalarSectors, passesSpinZ4ModelFilter (mkSM3 f sc) = (f == .sm3_3) := by
  decide +kernel

private lemma sm3_aux_ew :
    ∀ f ∈ allSM3Fermions, ∀ sc ∈ sm3ScalarSectors,
      (ewHiggsScalarIdxs (mkSM3 f sc)).length ≤ 1 ↔ sc ≠ [.higgs, .higgs] := by
  decide +kernel

private lemma sm3_aux_nil_z6 :
    (∀ f ∈ allSM3Fermions, (compileVacuumSSB (mkSM3 f [])).status.isViable = false) ∧
    (∀ f ∈ allSM3Fermions, ∀ sc ∈ sm3ScalarSectors, hasSMZ6FractionalScalar (mkSM3 f sc) = false) := by
  refine ⟨by decide +kernel, fun f hf sc hsc => ?_⟩
  simp only [allSM3Fermions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (revert sc hsc; decide +kernel)

private lemma sm3_aux_cust :
    ∀ f ∈ ([.sm3_0, .sm3_1, .sm3_2, .sm3_3] : List SM3FermionTag), ∀ sc ∈ sm3ScalarSectors,
      ((compileVacuumSSB (mkSM3 f sc)).status.isViable && expectedSM3Gate f sc &&
        decide (descriptionLength (mkSM3 f sc) ≤ 171) && (compileVacuumSSB (mkSM3 f sc)).custodialTreeExact) = true →
      (sc = [.higgs, .higgs] → f ∈ ([.sm3_1, .sm3_2, .sm3_3] : List SM3FermionTag)) ∧
      (sc ∈ ([ [.higgs], [.higgs, .higgs], [.higgs, .zeeBabuH, .zeeBabuK] ] : List (List SMExtScalarTag)) ∨
       sc ∈ ([ [.higgs, .leptoquarkS1], [.higgs, .diquark6] ] : List (List SMExtScalarTag))) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> decide +kernel

private lemma sm3_uncolored_trivial (sc : List SMExtScalarTag)
    (hUnc : sc ∈ ([ [.higgs], [.higgs, .higgs], [.higgs, .zeeBabuH, .zeeBabuK] ] : List (List SMExtScalarTag))) :
    (∀ s ∈ sc.map SMExtScalarTag.toSpec, isTrivialRep (.su 3) (s.reps ⟨0, by decide⟩) = true) ∧
    sc.contains .leptoquarkS1 = false ∧ sc.contains .diquark6 = false := by
  revert sc hUnc; decide +kernel

lemma sm3_fastFlags_eq (f : SM3FermionTag) (hf : f ∈ allSM3Fermions)
    (sc : List SMExtScalarTag) (hsc : sc ∈ sm3ScalarSectors) :
    fastFlagsOf (mkSM3 f sc) = expectedSM3Flags f sc := by
  have hnePS : (mkSM3 f sc).gauge ≠ patiSalamGroup := by show smGroup ≠ patiSalamGroup; decide
  have hW : passesGlobalAnomalyFilter (mkSM3 f sc) = true :=
    multiGroupStructuralMenu_allGlobalAnomalyFree _ ((mem_multiGroupMenu_iff _).mpr (Or.inl ⟨f, hf, sc, hsc, rfl⟩))
  have hZ4 : passesSpinZ4ModelFilter (mkSM3 f sc) = (f == .sm3_3) := sm3_aux_z4 f hf sc hsc
  have hEw : (ewHiggsScalarIdxs (mkSM3 f sc)).length ≤ 1 ↔ sc ≠ [.higgs, .higgs] := sm3_aux_ew f hf sc hsc
  have hNilV : (compileVacuumSSB (mkSM3 f [])).status.isViable = false := sm3_aux_nil_z6.1 f hf
  have hZ6 : hasSMZ6FractionalScalar (mkSM3 f sc) = false := sm3_aux_nil_z6.2 f hf sc hsc
  have hFPS : fastForcesPS (mkSM3 f sc) = false := fastForcesPS_eq_false_of_gauge_ne hnePS
  have hLow : f ∈ ([.sm3_0, .sm3_1, .sm3_2, .sm3_3] : List SM3FermionTag) →
      sm3TrOk f sc (translateLieModel (mkSM3 f sc)) = true → fastFlagsOf (mkSM3 f sc) = expectedSM3Flags f sc := by
    intro hf4 hok
    unfold fastFlagsOf expectedSM3Flags
    rw [fastBaseOutcome_eq_translateLieModel_of_gauge_ne hnePS, hW, hZ4, hZ6, hFPS]
    dsimp only [beatsDirectBaselineOf]
    cases htl : translateLieModel (mkSM3 f sc) with
    | cannotScore _ => simp [sm3TrOk, htl] at hok
    | translated sig _ _ =>
      rw [htl] at hok; simp only [TranslationOutcome.isTranslated, Bool.and_true]
      by_cases hnil : sc = []
      · subst hnil; simp [hNilV]
      · have hneE : sc.isEmpty = false := by cases sc with | nil => exact absurd rfl hnil | cons _ _ => rfl
        simp only [sm3TrOk, hneE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hgate, hcn⟩ := hok
        simp only [hgate, hcn, directMdlBitHorizon, ← Bool.and_assoc]; congr 1
        by_cases hCust : ((compileVacuumSSB (mkSM3 f sc)).status.isViable && expectedSM3Gate f sc &&
            decide (descriptionLength (mkSM3 f sc) ≤ 171) && (compileVacuumSSB (mkSM3 f sc)).custodialTreeExact) = true
        · have hf3 := sm3_aux_cust f hf4 sc hsc hCust
          simp only [Bool.and_eq_true] at hCust
          have hcp : hasColoredScalarProtonDecayRisk (mkSM3 f sc) = sc.contains .leptoquarkS1 ∧
              hasColoredDiquarkRisk (mkSM3 f sc) = (sc.contains .leptoquarkS1 || sc.contains .diquark6) := by
            rcases hf3.2 with hUnc | hCol
            · obtain ⟨hno, hflq, hfdq⟩ := sm3_uncolored_trivial sc hUnc
              refine ⟨?_, ?_⟩
              · rw [hasColoredScalarProtonDecayRisk_eq_false_of_no_colored_sm (mkSM3 f sc) rfl hno, hflq]
              · rw [hasColoredDiquarkRisk_eq_false_of_no_colored_sm (mkSM3 f sc) rfl hno, hflq, hfdq]; rfl
            · obtain ⟨hp, hd⟩ := sm3_pheno_checks.1 f hf4 sc hCol
              have hor : (sc.contains .leptoquarkS1 || sc.contains .diquark6) = true := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hCol
                rcases hCol with rfl | rfl <;> decide
              exact ⟨hp, hd.trans hor.symm⟩
          simp only [hCust.1.1.1, hCust.1.1.2, hCust.1.2, hCust.2, hcp.1, hcp.2, Bool.not_false,
            Bool.true_and, Bool.and_true]
          by_cases hlp : sc.contains .leptoquarkS1 = true
          · rw [hlp]; simp
          · by_cases hdq : sc.contains .diquark6 = true
            · rw [Bool.eq_false_iff.mpr hlp, hdq]; simp
            · simp only [Bool.eq_false_iff.mpr hlp, Bool.eq_false_iff.mpr hdq,
                Bool.or_false, Bool.not_false, ↓reduceIte, Bool.true_and]
              by_cases h2h : sc = [.higgs, .higgs]
              · have hnot : ¬ (ewHiggsScalarIdxs (mkSM3 f sc)).length ≤ 1 := by rw [hEw]; exact not_not.mpr h2h
                have hf123 := hf3.1 h2h
                subst h2h; simp [hnot, sm3_pheno_checks.2 f hf123]
              · simp [hEw.mpr h2h, bne_iff_ne.mpr h2h]
        · simp [Bool.eq_false_iff.mpr hCust]
  have hHigh : (translateLieModel (mkSM3 f sc)).isTranslated = true →
      (sc ≠ [] → 172 ≤ descriptionLength (mkSM3 f sc)) → fastFlagsOf (mkSM3 f sc) = expectedSM3Flags f sc := by
    intro htr hbits
    have hBeatsF : beatsDirectBaselineOf (descriptionLength (mkSM3 f sc))
        ((compileVacuumSSB (mkSM3 f sc)).status.isViable && true) true (translateLieModel (mkSM3 f sc)) = false ∧
        ((compileVacuumSSB (mkSM3 f sc)).status.isViable && expectedSM3Gate f sc &&
          decide (descriptionLength (mkSM3 f sc) ≤ 171)) = false := by
      by_cases hnil : sc = []
      · subst hnil; simp [beatsDirectBaselineOf, hNilV]
      · have hge := hbits hnil
        have h171 : decide (descriptionLength (mkSM3 f sc) ≤ 171) = false := decide_eq_false (by omega)
        have h103 : decide (descriptionLength (mkSM3 f sc) ≤ 103) = false := decide_eq_false (by omega)
        refine ⟨?_, by simp [h171]⟩; unfold beatsDirectBaselineOf
        cases htl : translateLieModel (mkSM3 f sc) with
        | cannotScore _ => simp
        | translated sig _ _ =>
          cases hcn : sig.chargeNeutrality with
          | exactZeroDials => simp [hcn, directMdlBitHorizon, h171]
          | oneFreeBmLDial => simp [hcn, directMdlBitHorizon, h103]
          | cannotQuantize _ => simp [hcn, directMdlBitHorizon]
    unfold fastFlagsOf expectedSM3Flags
    rw [fastBaseOutcome_eq_translateLieModel_of_gauge_ne hnePS]
    simp only [htr, hW, hZ4]; rw [hBeatsF.1, hBeatsF.2]; simp
  cases f with
  | sm3_0 => exact hLow (by decide) (sm3_tr_0 sc hsc)
  | sm3_1 => exact hLow (by decide) (sm3_tr_1 sc hsc)
  | sm3_2 => exact hLow (by decide) (sm3_tr_2 sc hsc)
  | sm3_3 => exact hLow (by decide) (sm3_tr_3 sc hsc)
  | sm3VLLep => have h := sm3_tr_vlLep sc hsc; exact hHigh h.1 h.2
  | sm3VLQuark => have h := sm3_tr_vlQuark sc hsc; exact hHigh h.1 h.2

/-- **Certified `SM3` Extended Family Summary (`48` models):** `42` viable vacua (`30` custodial +
`12` non-custodial triplet), `6` scalar-free `noEWSBScalar`, `48` Witten-safe, `8` `Spin-ℤ₄`-safe,
`42` direct-scoreable, `23` direct-baseline winners (`7` `Spin-ℤ₄`-safe; min `145` bits), `7` clean
pheno survivors (`0..3 ν_R` Zee–Babu and `1..3 ν_R` minimal SM), and `2` `Spin-ℤ₄`-clean survivors. -/
theorem sm3Family_stats_certified :
    automatedMultiGroupReport.sm3Stats =
      ⟨"SM3 Extended", 48, 48, 8, 30, 12, 42, 6, 0, 0, 0, 48, 42, 42, 23, 7, 7, 2, some 145⟩ := by
  change summarizeAutomatedFamily "SM3 Extended" sm3ExtendedModels = _
  rw [summarizeAutomatedFamily_eq_fast]
  have hmap : sm3ExtendedModels.map fastFlagsOf =
      allSM3Fermions.flatMap fun f => sm3ScalarSectors.map fun sc => expectedSM3Flags f sc := by
    unfold sm3ExtendedModels buildFamilyDep; rw [List.map_flatMap]
    refine List.flatMap_congr fun f hf => ?_; rw [List.map_map]
    exact List.map_congr_left fun sc hsc => sm3_fastFlags_eq f hf sc hsc
  rw [hmap, summarizeFlags_eq_foldl]; decide +kernel

end EverythingIsALie.Foundations.Occam