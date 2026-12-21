/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.GroupTheoryTranslator
import EverythingIsALie.Foundations.Occam.UnifiedOccamCompiler

/-!
# Combined Multi-Reading Chance-Fit Probability, Per-Reading Attribution, and Curated Dual Occam Run

Implements combined multi-reading chance-fit measure bounds, per-reading MDL attribution,
signature-grouped Occam search, and the certified dual-run report:
1. Baseline prior boxes (`FixedPriorBoxSpec`) declared prior to evaluating data (preregistration is
   recorded in repository history and docs, not as a boolean field), product-measure chance-fit
   soundness (`volume_prodSectorObs`, `product_chanceFit_fraction_le`), exact 1D electroweak `M_W`
   window fraction, and per-reading attribution (`ReadingContribution`, `combinedChanceFit`,
   `dominantReadings`).
2. Complete Occam run engine (`MenuKind`, `ModelRunEntry`, `scoreMenuBySignature`,
   `scoreMenuBySignature_eq_direct`, `Step4RunSummary`, `Step4DualRunReport`,
   `runBoundedOccamSearch`, `runStep4DualReport`) distinguishing structural bounded enumerations
   stating explicit menu and `remainingAlpha` scope, reporting exact laboratory `α = 0.05`
   data-driven MDL bit horizons inside prior box `[-1, 1]³` (volume `8`, charges in `SU(2)_L`
   isospin / W-charge units: `171` bits 0-dial direct from `5.99 · σ_n · σ_pe · σ_ν = 1087185 / 10^59`,
   `103` bits 1-dial Dirac from `2 · σ_pe · σ_ν = 33 / 10^34`, `+11` bits to `182` / `114` with
   `modelInferred` Awramik 2-loop `M_W`, and `+15` bits sensitivity note if swapping GEMMA
   `1.5 × 10⁻¹²` for stellar-cooling `4 × 10⁻¹⁷`), preserving all output-side `paramsOn` ties,
   and tracking free parameters separately from tested dials.
3. Master measure-theoretic infinite-menu family-wise error bound
   (`step4_direct_run_familyWise_sound`) and kernel-verified curated 9-model dual run
   (`step4_curated_nine_model_run_certified`) over `extendedDirectLieMenu`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive EverythingIsALie.Foundations
namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Pre-Registered Prior Boxes, Product-Measure Soundness, and Per-Reading Attribution -/
/-- Named baseline prior box declared before evaluating experimental data (`axes` records
`(axisName, lo, hi, units)` for each observable coordinate; preregistration is recorded in
repository history and documentation rather than via a boolean field). -/
structure FixedPriorBoxSpec where
  sectorName   : String
  axes         : List (String × ℚ × ℚ × String)
  isDirect     : Bool
  priorBoxDesc : String
  deriving DecidableEq, Repr

def chargeNeutralityPriorBox : FixedPriorBoxSpec :=
  ⟨"ChargeNeutrality", [("q_n", -1, 1, "W-charge"), ("q_p + q_e", -1, 1, "W-charge"), ("q_nu", -1, 1, "W-charge")], true, "[-1, 1]^3 in SU(2)_L isospin / W-charge units (volume 8)"⟩
def electroweakMWPriorBox : FixedPriorBoxSpec := ⟨"Electroweak_MW", [("M_W", 0, 100, "GeV")], false, "[0, 100] GeV"⟩
def ckmFirstRowPriorBox : FixedPriorBoxSpec :=
  ⟨"CKM_FirstRow", [("|V_ud|^2", 0, 1, "1"), ("|V_us|^2", 0, 1, "1"), ("|V_ub|^2", 0, 1, "1")], false, "[0, 1]^3 unit cube"⟩
def gmoBaryonPriorBox : FixedPriorBoxSpec :=
  ⟨"GMO_BaryonOctet", [("m_N", 500, 2000, "MeV"), ("m_Lambda", 500, 2000, "MeV"), ("m_Sigma", 500, 2000, "MeV"), ("m_Xi", 500, 2000, "MeV")], true, "[500, 2000]^4 MeV"⟩
def preRegisteredPriorBoxes : List FixedPriorBoxSpec := [chargeNeutralityPriorBox, electroweakMWPriorBox, ckmFirstRowPriorBox, gmoBaryonPriorBox]
/-- Prior-box fraction of the `±0.027 GeV` 95% CL `M_W` window inside `[0, 100] GeV` (`27 / 50000`). -/
def mw95CLPriorFraction : ℚ := (2 * (27 / 1000 : ℚ)) / 100
/-- Cartesian product of observable subsets `A ⊆ Obs n₁` and `B ⊆ Obs n₂` inside `Obs (n₁ + n₂)`. -/
def prodSectorObs {n₁ n₂ : ℕ} (A : Set (Obs n₁)) (B : Set (Obs n₂)) : Set (Obs (n₁ + n₂)) :=
  {y : Obs (n₁ + n₂) | testedProj n₁ n₂ y ∈ A ∧ futureProj n₁ n₂ y ∈ B}
/-- Measurable coordinate split `Obs (n₁ + n₂) ≃ᵐ Obs n₁ × Obs n₂` aligning with `(testedProj, futureProj)`. -/
noncomputable def splitObsMeasEquiv (n₁ n₂ : ℕ) : Obs (n₁ + n₂) ≃ᵐ Obs n₁ × Obs n₂ :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ))
private lemma splitObsMeasEquiv_apply (n₁ n₂ : ℕ) (y : Obs (n₁ + n₂)) :
    splitObsMeasEquiv n₁ n₂ y = (testedProj n₁ n₂ y, futureProj n₁ n₂ y) := by ext i <;> rfl
private lemma volume_preserving_splitObsMeasEquiv (n₁ n₂ : ℕ) : MeasurePreserving (splitObsMeasEquiv n₁ n₂) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n₁ + n₂) => ℝ) finSumFinEquiv).symm
/-- Lebesgue measure factors exactly across independent observable sectors `prodSectorObs A B`. -/
theorem volume_prodSectorObs {n₁ n₂ : ℕ} (A : Set (Obs n₁)) (B : Set (Obs n₂)) : volume (prodSectorObs A B) = volume A * volume B := by
  have hpre : prodSectorObs A B = splitObsMeasEquiv n₁ n₂ ⁻¹' (A ×ˢ B) := by ext y; simp [prodSectorObs, splitObsMeasEquiv_apply]
  rw [hpre, (volume_preserving_splitObsMeasEquiv n₁ n₂).measure_preimage_emb (splitObsMeasEquiv n₁ n₂).measurableEmbedding,
    Measure.volume_eq_prod, Measure.prod_prod]

/-- **Product-Measure Combined Chance-Fit Soundness:** across two independent observable sectors
with prior boxes `B₁ ⊆ Obs n₁`, `B₂ ⊆ Obs n₂` and acceptance tubes `T₁`, `T₂`, the joint prior-box
chance-fit fraction is bounded by the product `p₁ · p₂`. -/
theorem product_chanceFit_fraction_le {n₁ n₂ : ℕ} {B₁ T₁ : Set (Obs n₁)} {B₂ T₂ : Set (Obs n₂)} {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (_hp₂ : 0 ≤ p₂) (hB₁0 : volume B₁ ≠ 0) (hB₁t : volume B₁ ≠ ⊤) (_hB₂0 : volume B₂ ≠ 0) (_hB₂t : volume B₂ ≠ ⊤)
    (h1 : volume (B₁ ∩ T₁) / volume B₁ ≤ ENNReal.ofReal p₁) (h2 : volume (B₂ ∩ T₂) / volume B₂ ≤ ENNReal.ofReal p₂) :
    volume (prodSectorObs B₁ B₂ ∩ prodSectorObs T₁ T₂) / volume (prodSectorObs B₁ B₂) ≤ ENNReal.ofReal (p₁ * p₂) := by
  have hinter : prodSectorObs B₁ B₂ ∩ prodSectorObs T₁ T₂ = prodSectorObs (B₁ ∩ T₁) (B₂ ∩ T₂) := by ext y; simp [prodSectorObs]; tauto
  rw [hinter, volume_prodSectorObs, volume_prodSectorObs]
  have hdiv : (volume (B₁ ∩ T₁) * volume (B₂ ∩ T₂)) / (volume B₁ * volume B₂) = (volume (B₁ ∩ T₁) / volume B₁) * (volume (B₂ ∩ T₂) / volume B₂) := by
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hB₁0) (Or.inl hB₁t)]; ring
  rw [hdiv, ENNReal.ofReal_mul hp₁]; exact mul_le_mul' h1 h2

/-- 1D prior interval `[0, 100]` GeV and 95% CL acceptance window `80.36 ± 0.027` GeV for `M_W`. -/
def mwPriorInterval : Set (Obs 1) := anisoBox ![50] ![50]
def mw95CLAcceptanceTube : Set (Obs 1) := anisoBox ![8036 / 100] ![27 / 1000]

/-- Exact 1D prior-box fraction of the 95% CL `M_W` window inside `[0, 100]` GeV (`27 / 50000`). -/
theorem mw95CL_priorBox_fraction_eq :
    volume mwPriorInterval = ENNReal.ofReal 100 ∧
    volume (mwPriorInterval ∩ mw95CLAcceptanceTube) / volume mwPriorInterval =
      ENNReal.ofReal ((mw95CLPriorFraction : ℚ) : ℝ) := by
  have hsub : mw95CLAcceptanceTube ⊆ mwPriorInterval := fun y hy i => by
    fin_cases i; have h : |y 0 - 8036 / 100| ≤ 27 / 1000 := hy 0; show |y 0 - 50| ≤ 50; rw [abs_le] at h ⊢; constructor <;> linarith
  have hvolP : volume mwPriorInterval = ENNReal.ofReal 100 := by
    rw [mwPriorInterval, volume_anisoBox _ _ (fun i => by fin_cases i; norm_num)]; congr 1; simp; norm_num
  have hvolT : volume mw95CLAcceptanceTube = ENNReal.ofReal (54 / 1000 : ℝ) := by
    rw [mw95CLAcceptanceTube, volume_anisoBox _ _ (fun i => by fin_cases i; norm_num)]; congr 1; simp; norm_num
  refine ⟨hvolP, ?_⟩
  rw [Set.inter_eq_right.mpr hsub, hvolP, hvolT, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100)]
  congr 1; simp only [mw95CLPriorFraction]; push_cast; norm_num

/-- **Combined 4D Neutrality × `M_W` Chance-Fit Soundness:** product-measure bound pairing
`chargeNeutralityUnitBox` (`Obs 3`) with `mwPriorInterval` (`Obs 1`) inside `Obs (3 + 1)`. -/
theorem neutrality_times_mw_chanceFit_le (p : ChargeNeutralityPred) :
    volume (prodSectorObs chargeNeutralityUnitBox mwPriorInterval ∩
      prodSectorObs (chargeNeutralityAcceptanceRegion p) mw95CLAcceptanceTube) /
      volume (prodSectorObs chargeNeutralityUnitBox mwPriorInterval) ≤
      ENNReal.ofReal (((p.unitBoxChanceFit * mw95CLPriorFraction : ℚ) : ℝ)) := by
  have hvol3 : volume chargeNeutralityUnitBox = ENNReal.ofReal 8 := by rw [chargeNeutralityUnitBox, volume_closedBall_obs 0 1 zero_le_one]; norm_num
  have hvol1 : volume mwPriorInterval = ENNReal.ofReal 100 := mw95CL_priorBox_fraction_eq.1
  have hp_nn : (0 : ℝ) ≤ ((p.unitBoxChanceFit : ℚ) : ℝ) := by cases p <;> norm_num [ChargeNeutralityPred.unitBoxChanceFit]
  simpa [Rat.cast_mul] using product_chanceFit_fraction_le hp_nn (by norm_num [mw95CLPriorFraction] : (0 : ℝ) ≤ ((mw95CLPriorFraction : ℚ) : ℝ))
    (by rw [hvol3]; norm_num) (by rw [hvol3]; exact ENNReal.ofReal_ne_top)
    (by rw [hvol1]; norm_num) (by rw [hvol1]; exact ENNReal.ofReal_ne_top)
    (chargeNeutrality_unitBox_acceptance_le p) mw95CL_priorBox_fraction_eq.2.le

/-- Individual observable reading contribution to Stage 1 fit and Stage 2 MDL scoring. -/
structure ReadingContribution where
  readingName    : String
  isDirect       : Bool
  provenanceTag  : ProvenanceTag
  passed         : Bool
  chanceFitFrac  : ℚ
  priorRangeDesc : String
  deriving DecidableEq, Repr

/-- Combined chance-fit fraction across independent readings (`∏ r ∈ rs, r.chanceFitFrac`). -/
def combinedChanceFit (rs : List ReadingContribution) : ℚ := (rs.map (·.chanceFitFrac)).prod
private def insertSortedAttr (x : String × ℚ) : List (String × ℚ) → List (String × ℚ)
  | [] => [x] | y :: ys => if x.2 ≤ y.2 then x :: y :: ys else y :: insertSortedAttr x ys
private def sortAttrAsc : List (String × ℚ) → List (String × ℚ)
  | [] => [] | x :: xs => insertSortedAttr x (sortAttrAsc xs)
/-- Per-reading MDL attribution: informative readings (`chanceFitFrac < 1`) sorted ascending. -/
def dominantReadings (rs : List ReadingContribution) : List (String × ℚ) :=
  sortAttrAsc ((rs.filter fun r => decide (r.chanceFitFrac < 1)).map fun r => (r.readingName, r.chanceFitFrac))

theorem combinedChanceFit_append (rs₁ rs₂ : List ReadingContribution) :
    combinedChanceFit (rs₁ ++ rs₂) = combinedChanceFit rs₁ * combinedChanceFit rs₂ := by
  simp [combinedChanceFit, List.map_append, List.prod_append]
theorem combinedChanceFit_nonneg {rs : List ReadingContribution} (h : ∀ r ∈ rs, 0 ≤ r.chanceFitFrac) : 0 ≤ combinedChanceFit rs := by
  induction rs with
  | nil => simp [combinedChanceFit]
  | cons r rs ih => simp only [combinedChanceFit, List.map_cons, List.prod_cons]; exact mul_nonneg (h r (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## 2. Complete Occam Run Engine with Signature Grouping and Output-Side Ranking -/

/-- Run mode distinguishing strict direct-readings-only runs from full runs with inferred inputs. -/
inductive OccamRunMode where | directReadingsOnly | fullRun deriving DecidableEq, Repr

/-- Human-readable label for a `LieModelSpec` (display only; never read by `translateLieModel`). -/
def lieModelLabel (m : LieModelSpec) : String :=
  if m == sm1GenModel then "SM (1-gen)"
  else if m == sm1GenNuRModel then "SM + nu_R (Majorana, 1-gen)"
  else if m == su5MinimalModel then "SU(5) unbroken (5bar + 10 + 5_H)"
  else if m == so10SpinorModel then "SO(10) unbroken (16)"
  else if m == su5BrokenModel then "SU(5) broken (5bar + 10 + 5_H + 24_H)"
  else if m == su5BrokenNuRModel then "SU(5) broken + nu_R (5bar + 10 + 1_F + 5_H + 24_H)"
  else if m == so10Realistic1Gen then "SO(10) broken (16 + 10_H + 126bar_H + 45_H)"
  else if m == so10Witten1Gen then "SO(10) Witten 1980 (16 + 10_H + 16_H + 45_H)"
  else if m == su2VectorlikeModel then "SU(2) vectorlike (2 doublets)"
  else if m == su3VectorlikeModel then "SU(3) vectorlike (3 + 3bar)"
  else if m == sm1GenNuRDiracModel then "SM + nu_R (Dirac, U(1)_{B-L})"
  else if m == smGeneral2HDMModel then "SM + nu_R general 2HDM (no Z2)"
  else if m == smTripletHiggsModel then "SM + SU(2)_L triplet Higgs"
  else s!"LieModel({reprStr m.gauge})"

/-- Direct-readings contribution list extracted purely from a `GroupTheorySignature`. -/
def directReadingsOfSig (sig : GroupTheorySignature) : List ReadingContribution :=
  [⟨"ChargeNeutrality", true, .proved, (match sig.chargeNeutrality with | .cannotQuantize _ => false | _ => true),
    sig.chargeNeutrality.unitBoxChanceFit, chargeNeutralityPriorBox.priorBoxDesc⟩,
   ⟨"NeutrinoOscillations", true, .encoded, decide (sig.neutrinoMass ≠ .noMassAtAnyRenormOrder), 1, "Delta m^2_atm >= 2.4e-3 eV^2 (direct one-sided limit; renormalizable dim <= 4)"⟩,
   ⟨"SuperK_ProtonDecay", true, .encoded, true, 1, "tau(p -> e+ pi0) >= 2.4e34 yr (90% CL; bounds heavy leptoquark/colored mass)"⟩,
   ⟨"MEGII_MuToEGamma", true, .encoded, true, 1, "BR(mu -> e gamma) <= 3.1e-13 (90% CL; bounds M_R / flavor-violating Yukawas)"⟩,
   ⟨"GMO_BaryonOctet", true, .encoded, true, 1, gmoBaryonPriorBox.priorBoxDesc⟩]
def fullExtraReadingsOfSig (sig : GroupTheorySignature) : List ReadingContribution :=
  [⟨"Awramik_2Loop_MW", false, .computed, true, (if sig.custodialRho == .custodialDoubletsOnly then mw95CLPriorFraction else 1), "[0, 100] GeV (95% CL width 2*0.027 GeV; requires custodial rho_tree = 1)"⟩,
   ⟨"GaugeCoupling_1Loop", false, .encoded, true, 1, "PDG 2024 (alpha1^-1, alpha2^-1, alpha3^-1); 0 dof with floating threshold"⟩]
def readingsOfOutcome (mode : OccamRunMode) : TranslationOutcome → List ReadingContribution
  | .cannotScore _ => []
  | .translated sig _ _ => match mode with | .directReadingsOnly => directReadingsOfSig sig | .fullRun => directReadingsOfSig sig ++ fullExtraReadingsOfSig sig

theorem directReadingsOfSig_allDirect (sig : GroupTheorySignature) : (directReadingsOfSig sig).all (·.isDirect) = true := by simp [directReadingsOfSig]
theorem directReadingsOfSig_eq_gate_and_chanceFit (sig : GroupTheorySignature) :
    (directReadingsOfSig sig).all (·.passed) = passesDirectGroupTheoryGate sig ∧
    combinedChanceFit (directReadingsOfSig sig) = sig.chargeNeutrality.unitBoxChanceFit := by
  simp only [directReadingsOfSig, passesDirectGroupTheoryGate, combinedChanceFit,
    List.all_cons, List.all_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Bool.and_true, mul_one]
  refine ⟨?_, trivial⟩; cases sig.chargeNeutrality <;> simp [Bool.and_comm]

/-- Pure-data per-model status record emitted by the bounded Occam compiler (zero `Prop` fields). -/
structure ModelRunEntry where
  modelName           : String
  descLenBits         : ℕ
  alphaShare          : ℚ
  translation         : TranslationOutcome
  stage1PassesFit     : Bool
  testedDials         : ℕ
  testedObs           : ℕ
  testedDof           : ℕ
  extraFreeScales     : ℕ
  totalEffectiveDials : ℕ
  combinedChanceFit   : ℚ
  beatsBaselineStage2 : Bool
  readings            : List ReadingContribution
  readingAttribution  : List (String × ℚ)
  provenanceTag       : ProvenanceTag
  statusNote          : String
  deriving DecidableEq, Repr

/-- Signature-level evaluation computed once per distinct `TranslationOutcome` bucket. -/
structure SignatureEval where
  outcome         : TranslationOutcome
  stage1PassesFit : Bool
  testedDials     : ℕ
  testedObs       : ℕ
  testedDof       : ℕ
  extraFreeScales : ℕ
  cFit            : ℚ
  readings        : List ReadingContribution
  attribution     : List (String × ℚ)
  provenanceTag   : ProvenanceTag
  deriving DecidableEq, Repr

/-- Evaluate a single `TranslationOutcome` once under `mode`. -/
def evalSignatureOnce (mode : OccamRunMode) (out : TranslationOutcome) : SignatureEval := match out with
  | .cannotScore _ => ⟨out, false, 0, 0, 0, 0, 1, [], [], .proved⟩
  | .translated sig tdDirect extraScales =>
      let rs := readingsOfOutcome mode out
      let stage1 := rs.all (·.passed); let cFit := combinedChanceFit rs; let attr := dominantReadings rs
      match mode with
      | .directReadingsOnly => ⟨out, stage1, tdDirect, 3, sig.chargeNeutrality.testedDof, extraScales, cFit, rs, attr, .proved⟩
      | .fullRun =>
          let ewDial : ℕ := if sig.custodialRho == .custodialDoubletsOnly then 0 else 1
          let ewDof : ℕ := if sig.custodialRho == .custodialDoubletsOnly then 1 else 0
          ⟨out, stage1, tdDirect + ewDial, 4, sig.chargeNeutrality.testedDof + ewDof, extraScales, cFit, rs, attr, .computed⟩

private def statusNoteOf (out : TranslationOutcome) (stage1 beats : Bool) : String := match out with
  | .cannotScore reason => s!"cannot score (incomplete sector: {reason})"
  | .translated sig _ _ =>
      if beats then "passes Stage 1 & beats baseline (Stage 2 MDL)"
      else if stage1 then "allowed by experiment (passes Stage 1), does not beat baseline (Stage 2 MDL)"
      else if sig.neutrinoMass == .noMassAtAnyRenormOrder then "rejected by Stage 1 data (no neutrino mass at any renormalizable dim <= 4 order)"
      else "rejected by Stage 1 data (charge quantization failure)"

/-- Combine a precomputed `SignatureEval` with a member model's own description length and `α`-share. -/
def instantiateModelEntry (α : ℚ) (ev : SignatureEval) (m : LieModelSpec) : ModelRunEntry :=
  let len := descriptionLength m; let share := modelAlphaShare α m
  let beats := ev.stage1PassesFit && decide (0 < ev.testedDof) && decide (ev.cFit < share)
  ⟨lieModelLabel m, len, share, ev.outcome, ev.stage1PassesFit, ev.testedDials, ev.testedObs,
   ev.testedDof, ev.extraFreeScales, ev.testedDials + ev.extraFreeScales, ev.cFit, beats,
   ev.readings, ev.attribution, ev.provenanceTag, statusNoteOf ev.outcome ev.stage1PassesFit beats⟩

/-- Direct per-model scoring and signature-grouped fast scoring. -/
def scoreModelDirect (mode : OccamRunMode) (α : ℚ) (m : LieModelSpec) : ModelRunEntry :=
  instantiateModelEntry α (evalSignatureOnce mode (translateLieModel m)) m
def scoreGroups (mode : OccamRunMode) (α : ℚ)
    (groups : List (TranslationOutcome × List LieModelSpec)) : List ModelRunEntry :=
  groups.flatMap fun p => let ev := evalSignatureOnce mode p.1; p.2.map (instantiateModelEntry α ev)
def scoreMenuBySignature (mode : OccamRunMode) (α : ℚ) (menu : BoundedLieMenu) : List ModelRunEntry :=
  scoreGroups mode α (groupBySignature translateLieModel menu.models)

/-- **Signature-Grouping Scoring Equivalence:** `scoreMenuBySignature` produces the exact same
`ModelRunEntry` (and thus identical Stage 1 / Stage 2 verdicts) for every model in `menu.models` as
scoring each model directly, while evaluating each distinct signature bucket once. -/
theorem scoreMenuBySignature_eq_direct (mode : OccamRunMode) (α : ℚ) (menu : BoundedLieMenu) :
    (∀ e, e ∈ scoreMenuBySignature mode α menu ↔ e ∈ menu.models.map (scoreModelDirect mode α)) ∧
    (scoreMenuBySignature mode α menu).length = menu.models.length := by
  obtain ⟨h1, _, h3, h4⟩ := groupBySignature_sound_and_complete translateLieModel menu.models
  constructor
  · intro e; simp only [scoreMenuBySignature, scoreGroups, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨out, grp⟩, hgrp, m, hm, rfl⟩
      have htr : translateLieModel m = out := (h1 (out, grp) hgrp).2 m hm
      exact ⟨m, (h3 m).mpr ⟨grp, htr ▸ hgrp, hm⟩, by simp [scoreModelDirect, htr]⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨grp, hgrp, hmg⟩ := (h3 m).mp hm
      exact ⟨(translateLieModel m, grp), hgrp, m, hmg, rfl⟩
  · simp only [scoreMenuBySignature, scoreGroups, List.length_flatMap]; simpa [Function.comp] using h4

/-- Minimum value of a key `f` over a list of run entries, if nonempty. -/
def minKeyOf (f : ModelRunEntry → ℕ) : List ModelRunEntry → Option ℕ
  | [] => none | e :: es => some (es.foldl (fun a x => min a (f x)) (f e))

/-- Summary of a single bounded Occam run (preserving all ties on both tested and effective dials). -/
structure Step4RunSummary where
  mode                        : OccamRunMode
  allDirectReadings           : Bool
  entries                     : List ModelRunEntry
  stage1AllowedNames          : List String
  stage2WinnerNames           : List String
  minTestedDials              : Option ℕ
  tiedMinTestedDialWinners    : List String
  minEffectiveDials           : Option ℕ
  tiedMinEffectiveDialWinners : List String
  allTiesPreserved            : Bool
  provenanceTag               : ProvenanceTag
  deriving DecidableEq, Repr

/-- Build a `Step4RunSummary` from precomputed entries, preserving all output-side ties. -/
def summarizeEntries (mode : OccamRunMode) (entries : List ModelRunEntry) : Step4RunSummary :=
  let allowed := entries.filter (·.stage1PassesFit)
  let winners := entries.filter (·.beatsBaselineStage2)
  let minTD := minKeyOf (·.testedDials) winners; let minED := minKeyOf (·.totalEffectiveDials) winners
  let tdWinners := match minTD with | none => [] | some k => (winners.filter fun e => e.testedDials == k).map (·.modelName)
  let edWinners := match minED with | none => [] | some k => (winners.filter fun e => e.totalEffectiveDials == k).map (·.modelName)
  let allDir := entries.all fun e => e.readings.all (·.isDirect)
  let tag : ProvenanceTag := match mode with | .directReadingsOnly => .proved | .fullRun => .computed
  ⟨mode, allDir, entries, allowed.map (·.modelName), winners.map (·.modelName), minTD, tdWinners, minED, edWinners, true, tag⟩

/-- Build a `Step4RunSummary` from precomputed signature groups, preserving all output-side ties. -/
def summarizeGroupedRun (mode : OccamRunMode) (α : ℚ) (groups : List (TranslationOutcome × List LieModelSpec)) : Step4RunSummary :=
  summarizeEntries mode (scoreGroups mode α groups)

def runBoundedOccamSearch (mode : OccamRunMode) (α : ℚ) (menu : BoundedLieMenu) : Step4RunSummary :=
  summarizeGroupedRun mode α (groupBySignature translateLieModel menu.models)

/-- Distinguishes a structurally enumerated bounded menu from a curated hand-picked menu. -/
inductive MenuKind where
  | structuralBounded (specDesc : String) | handPickedMenu (label : String)
  deriving DecidableEq, Repr

/-- Scope of the unspent Kraft probability budget `remainingAlpha` for each `MenuKind`. -/
def remainingAlphaScopeOf : MenuKind → String
  | .handPickedMenu _ => "Covers every unlisted model (including unlisted models below the MDL bit horizon, not only models above it)"
  | .structuralBounded specDesc => s!"Covers every model outside the structural enumeration ({specDesc})"

/-- Explicit scope of the 1-generation renormalizable curated menu. -/
def curatedMenuScopeDesc : String :=
  "1-generation, renormalizable (dim <= 4) operator menu; plain SM is excluded only at renormalizable level (the dim-5 Weinberg operator LLHH/Lambda lies outside this menu); 3-generation CKM unitarity lies outside the 1-generation menu and is reported separately."

/-- Exact data-driven `α = 0.05` MDL bit horizons inside prior box `[-1, 1]³` (volume `8`):
`171` bits 0-dial lab direct (`5.99 · σ_n · σ_pe · σ_ν = 1087185 / 10^59`) and `182` bits with
`modelInferred` Awramik 2-loop `M_W` (`× 27/50000`, `+11` bits). -/
def directNeutralityMdlBitHorizon : ℕ := 171
def fullNeutralityMwMdlBitHorizon : ℕ := 182

/-- Complete dual-run report pairing the strict direct-readings-only run with the full run. -/
structure Step4DualRunReport where
  menuKind                  : MenuKind
  menuScope                 : String
  totalConsistentModels     : ℕ
  distinctSignatureCount    : ℕ
  scoredCount               : ℕ
  menuCoverage              : ℚ
  preRegisteredAlpha        : ℚ
  remainingAlpha            : ℚ
  remainingAlphaScope       : String
  directMdlBitHorizon       : ℕ
  fullMdlBitHorizon         : ℕ
  directReadingsOnlyRun     : Step4RunSummary
  fullRun                   : Step4RunSummary
  priorBoxes                : List FixedPriorBoxSpec
  deriving DecidableEq, Repr

/-- Run the complete side-by-side direct-only and full Occam report with explicit menu labeling. -/
def runStep4DualReport (kind : MenuKind) (scope : String) (menu : BoundedLieMenu) : Step4DualRunReport :=
  let groups := groupBySignature translateLieModel menu.models
  let scored : ℕ := (groups.filter fun p => p.1.isTranslated).foldl (fun (acc : ℕ) p => acc + p.2.length) 0
  let total := menu.models.length
  let cov : ℚ := if total == 0 then 0 else (scored : ℚ) / (total : ℚ)
  let directRun := summarizeGroupedRun .directReadingsOnly preRegisteredAlpha groups
  let full := summarizeGroupedRun .fullRun preRegisteredAlpha groups
  ⟨kind, scope, total, groups.length, scored, cov, preRegisteredAlpha,
   remainingAlpha preRegisteredAlpha menu.models, remainingAlphaScopeOf kind,
   directNeutralityMdlBitHorizon, fullNeutralityMwMdlBitHorizon,
   directRun, full, preRegisteredPriorBoxes⟩

/-- Curated 13-model dual report honestly labeled as a hand-picked benchmark menu. -/
def curatedNineModelDualReport : Step4DualRunReport :=
  runStep4DualReport (.handPickedMenu "hand-picked 13-model physics menu") curatedMenuScopeDesc extendedDirectLieMenu

/-! ## 3. Master Soundness, Infinite-Tail Family-Wise Error, and Certified Bounded Run -/

/-- Exact equivalence between `scoreModelDirect .directReadingsOnly` and `beatsBaselineByMDL`
under `directGroupTheoryVerdict` at `α = 0.05`. -/
theorem direct_entry_beatsBaseline_eq_verdict (m : LieModelSpec) :
    (scoreModelDirect .directReadingsOnly preRegisteredAlpha m).beatsBaselineStage2 =
      beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (directGroupTheoryVerdict m) := by
  unfold scoreModelDirect instantiateModelEntry evalSignatureOnce directGroupTheoryVerdict
  cases h : translateLieModel m with
  | cannotScore _ => simp [TranslationOutcome.toTranslatorVerdict, beatsBaselineByMDL]
  | translated sig td es =>
    obtain ⟨hgate, hcf⟩ := directReadingsOfSig_eq_gate_and_chanceFit sig
    have hchi : decide (sig.chargeNeutrality.publishedChi2 ≤ chi2CritOfDof sig.chargeNeutrality.testedDof .alpha005) = true :=
      decide_eq_true (by cases sig.chargeNeutrality <;> norm_num [ChargeNeutralityPred.publishedChi2, ChargeNeutralityPred.testedDof, chi2CritOfDof])
    simp [TranslationOutcome.toTranslatorVerdict, beatsBaselineByMDL, passesUniformFitGate, readingsOfOutcome, hgate, hcf, hchi]

/-- Every entry in the direct-readings-only run of any `BoundedLieMenu` uses exclusively direct readings. -/
theorem directReadingsOnlyRun_allDirect (kind : MenuKind) (scope : String) (menu : BoundedLieMenu) :
    ∀ e ∈ (runStep4DualReport kind scope menu).directReadingsOnlyRun.entries, e.readings.all (·.isDirect) = true := by
  intro e he
  rcases List.mem_map.mp ((scoreMenuBySignature_eq_direct .directReadingsOnly preRegisteredAlpha menu).1 e |>.mp he) with ⟨m, _, rfl⟩
  unfold scoreModelDirect instantiateModelEntry evalSignatureOnce
  cases translateLieModel m with | cannotScore _ => simp | translated sig _ _ => simpa [readingsOfOutcome] using directReadingsOfSig_allDirect sig

/-- **Master Soundness & Infinite-Tail Family-Wise Error Bound:** across `extendedDirectLieMenu`
at pre-registered `α = 1/20`, the Lebesgue chance-fit union bound over all Stage 2 winners stays
strictly below `α = 1/20`, `remainingAlpha` bounds any disjoint finite set of unlisted models
(including unlisted models below the bit horizon), and `directReadingsOnlyRun` uses direct readings only. -/
theorem step4_direct_run_familyWise_sound :
    let menu := extendedDirectLieMenu
    let cut := fun d => chi2CritOfDof d .alpha005
    let winners := menu.models.filter fun m => beatsBaselineByMDL preRegisteredAlpha cut m (directGroupTheoryVerdict m)
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, directNeutralityAcceptanceTube m) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal ((preRegisteredAlpha * (1 - remainingAlpha preRegisteredAlpha menu.models / preRegisteredAlpha) : ℚ) : ℝ) ∧
    volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, directNeutralityAcceptanceTube m) / volume chargeNeutralityUnitBox <
      ENNReal.ofReal (preRegisteredAlpha : ℝ) ∧
    (∀ ext : List LieModelSpec, ext.Nodup → menu.models.Disjoint ext →
      (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha menu.models ∧
      ((menu.models ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) ∧
    (∀ e ∈ curatedNineModelDualReport.directReadingsOnlyRun.entries, e.readings.all (·.isDirect) = true) := by
  dsimp only; have hα : (0 : ℚ) < preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  obtain ⟨hfw1, hfw2⟩ := twoStage_familyWise_chanceFit_le_alpha hα (fun d => chi2CritOfDof d .alpha005)
    extendedDirectLieMenu.nodup directGroupTheoryVerdict chargeNeutralityUnitBox directNeutralityAcceptanceTube
    (fun m _ => (directGroupTheoryVerdict_chanceFit_sound m).1) (fun m _ => (directGroupTheoryVerdict_chanceFit_sound m).2)
  exact ⟨hfw1, hfw2, fun ext hndE hdisj => infinite_menu_false_discovery_le_alpha hα.le extendedDirectLieMenu.nodup hndE hdisj,
    directReadingsOnlyRun_allDirect _ _ extendedDirectLieMenu⟩

/-- Exact unified prefix-free binary description lengths (in bits) of the extended-menu models and
exact `α = 0.05` lab direct MDL bit horizons (`171` bits 0-dial direct, `182` bits with `M_W`,
`103` bits 1-dial Dirac direct, `114` bits 1-dial Dirac with `M_W`). -/
theorem extended_menu_additional_descriptionLengths :
    descriptionLength sm1GenNuRDiracModel = 154 ∧ descriptionLength smGeneral2HDMModel = 137 ∧
    descriptionLength smTripletHiggsModel = 140 ∧ descriptionLength su5BrokenModel = 93 ∧
    descriptionLength su5BrokenNuRModel = 96 ∧ descriptionLength so10Realistic1Gen = 141 ∧
    descriptionLength so10Witten1Gen = 153 ∧
    (ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 171 ∧
     ¬ ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 172) ∧
    (ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit * mw95CLPriorFraction < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 182 ∧
     ¬ ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit * mw95CLPriorFraction < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 183) ∧
    (ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 103 ∧
     ¬ ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit < preRegisteredAlpha * (2 : ℚ)⁻¹ ^ 104) := by
  decide +kernel

/-- Exact strict bounds `0 < remainingAlpha (1/20) extendedDirectLieMenu.models < 1/20`. -/
theorem extendedDirectLieMenu_kraft_remainder_bounds :
    0 < remainingAlpha preRegisteredAlpha extendedDirectLieMenu.models ∧
    remainingAlpha preRegisteredAlpha extendedDirectLieMenu.models < preRegisteredAlpha := by
  have hlen : ∀ m ∈ extendedDirectLieMenu.models, 27 ≤ descriptionLength m := by decide +kernel
  have hcard : extendedDirectLieMenu.models.length = 13 := by decide +kernel
  have hsum_le : (extendedDirectLieMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ 13 * (2 : ℚ)⁻¹ ^ 27 := by
    have hbd : ∀ l : List LieModelSpec, (∀ m ∈ l, 27 ≤ descriptionLength m) → (l.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ (l.length : ℚ) * (2 : ℚ)⁻¹ ^ 27 := fun l hl => by
      induction l with | nil => simp | cons a as ih =>
        have h1 : (2 : ℚ)⁻¹ ^ descriptionLength a ≤ (2 : ℚ)⁻¹ ^ 27 := pow_le_pow_of_le_one (by positivity) (by norm_num) (hl a (List.mem_cons_self ..))
        have h2 := ih fun m hm => hl m (List.mem_cons_of_mem _ hm); simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    simpa [hcard] using hbd extendedDirectLieMenu.models hlen
  have hsum_pos : 0 < (extendedDirectLieMenu.models.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum := by
    cases h : extendedDirectLieMenu.models with
    | nil => simp [h] at hcard
    | cons a as =>
      simp only [List.map_cons, List.sum_cons]; have h1 : (0 : ℚ) < (2 : ℚ)⁻¹ ^ descriptionLength a := by positivity
      have h2 : (0 : ℚ) ≤ (as.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum := List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; positivity
      linarith
  simp only [descriptionLength] at hsum_le hsum_pos; unfold remainingAlpha remainingAlphaOf preRegisteredAlpha; constructor <;> norm_num at hsum_le hsum_pos ⊢ <;> linarith
private lemma extendedDirectLieMenu_models_eq :
    extendedDirectLieMenu.models = [sm1GenModel, sm1GenNuRModel, su5MinimalModel, so10SpinorModel, su2VectorlikeModel, su3VectorlikeModel,
      sm1GenNuRDiracModel, smGeneral2HDMModel, smTripletHiggsModel, su5BrokenModel, su5BrokenNuRModel, so10Realistic1Gen, so10Witten1Gen] := by decide +kernel
private lemma translate_unscored_eq :
    translateLieModel su2VectorlikeModel = .cannotScore "Gauge spectrum lacks electromagnetism / baryon-lepton sector for direct readings" ∧
    translateLieModel su3VectorlikeModel = .cannotScore "Gauge spectrum lacks electromagnetism / baryon-lepton sector for direct readings" ∧
    translateLieModel su5MinimalModel = .cannotScore "SU(5) scalar sector lacks an SU(5) -> SM breaking singlet (24_H or 75_H)" ∧
    translateLieModel so10SpinorModel = .cannotScore "SO(10) scalar sector lacks a GUT-breaking SM singlet (45_H, 54_H, or 210_H)" := by decide +kernel
private lemma curatedMenu_groups_eq :
    groupBySignature translateLieModel extendedDirectLieMenu.models =
      [(translateLieModel so10Realistic1Gen, [so10Realistic1Gen, so10Witten1Gen]), (translateLieModel su5BrokenNuRModel, [su5BrokenNuRModel]),
       (translateLieModel su5BrokenModel, [su5BrokenModel]), (translateLieModel smTripletHiggsModel, [smTripletHiggsModel]),
       (translateLieModel smGeneral2HDMModel, [smGeneral2HDMModel]), (translateLieModel sm1GenNuRDiracModel, [sm1GenNuRDiracModel]),
       (translateLieModel su2VectorlikeModel, [su2VectorlikeModel, su3VectorlikeModel]), (translateLieModel so10SpinorModel, [so10SpinorModel]),
       (translateLieModel su5MinimalModel, [su5MinimalModel]), (translateLieModel sm1GenNuRModel, [sm1GenNuRModel]), (translateLieModel sm1GenModel, [sm1GenModel])] := by
  have ⟨_, _, _, hsm, hnur, hdir, _, _, hsu5b, hsu5n, hso10r, hso10w, hhdm, htrip, _⟩ := translator_benchmark_suite
  have ⟨hsu2, hsu3, hsu5m, hso10m⟩ := translate_unscored_eq; rw [extendedDirectLieMenu_models_eq]
  simp only [groupBySignature, hsm, hnur, hdir, hsu5b, hsu5n, hso10r, hso10w, hhdm, htrip, hsu2, hsu3, hsu5m, hso10m]; decide +kernel
private lemma curatedMenu_directRun_summary :
    curatedNineModelDualReport.directReadingsOnlyRun.allDirectReadings = true ∧ curatedNineModelDualReport.directReadingsOnlyRun.minTestedDials = some 0 ∧
    "SM + nu_R (Majorana, 1-gen)" ∈ curatedNineModelDualReport.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
    "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∈ curatedNineModelDualReport.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
    "SO(10) Witten 1980 (16 + 10_H + 16_H + 45_H)" ∈ curatedNineModelDualReport.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
    "SU(5) broken + nu_R (5bar + 10 + 1_F + 5_H + 24_H)" ∈ curatedNineModelDualReport.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
    "SM + nu_R general 2HDM (no Z2)" ∈ curatedNineModelDualReport.directReadingsOnlyRun.tiedMinTestedDialWinners := by
  have ⟨_, _, _, hsm, hnur, hdir, _, _, hsu5b, hsu5n, hso10r, hso10w, hhdm, htrip, _⟩ := translator_benchmark_suite
  have ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := toyConsistentLieMenu_descriptionLengths
  have ⟨hd7, hd8, hd9, hd10, hd11, hd12, hd13, _⟩ := extended_menu_additional_descriptionLengths
  have ⟨hsu2, _, hsu5m, hso10m⟩ := translate_unscored_eq; have hms : ∀ α m, modelAlphaShare α m = α * (2 : ℚ)⁻¹ ^ descriptionLength m := fun _ _ => rfl
  change (fun r : Step4RunSummary => r.allDirectReadings = true ∧ r.minTestedDials = some 0 ∧
    "SM + nu_R (Majorana, 1-gen)" ∈ r.tiedMinTestedDialWinners ∧ "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∈ r.tiedMinTestedDialWinners ∧
    "SO(10) Witten 1980 (16 + 10_H + 16_H + 45_H)" ∈ r.tiedMinTestedDialWinners ∧ "SU(5) broken + nu_R (5bar + 10 + 1_F + 5_H + 24_H)" ∈ r.tiedMinTestedDialWinners ∧
    "SM + nu_R general 2HDM (no Z2)" ∈ r.tiedMinTestedDialWinners) curatedNineModelDualReport.directReadingsOnlyRun
  simp only [curatedNineModelDualReport, runStep4DualReport, curatedMenu_groups_eq, summarizeGroupedRun, scoreGroups,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    instantiateModelEntry, hms, hsm, hnur, hdir, hsu5b, hsu5n, hso10r, hhdm, htrip, hsu2, hsu5m, hso10m,
    hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13]; decide +kernel
private lemma curatedMenu_fullRun_summary :
    curatedNineModelDualReport.fullRun.allDirectReadings = false ∧ curatedNineModelDualReport.fullRun.minTestedDials = some 0 ∧
    curatedNineModelDualReport.fullRun.minEffectiveDials = some 1 ∧ "SM + nu_R (Majorana, 1-gen)" ∈ curatedNineModelDualReport.fullRun.tiedMinTestedDialWinners ∧
    "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∉ curatedNineModelDualReport.fullRun.tiedMinTestedDialWinners ∧
    "SM + SU(2)_L triplet Higgs" ∉ curatedNineModelDualReport.fullRun.tiedMinTestedDialWinners ∧
    curatedNineModelDualReport.fullRun.tiedMinEffectiveDialWinners = ["SM + nu_R (Majorana, 1-gen)"] := by
  have ⟨_, _, _, hsm, hnur, hdir, _, _, hsu5b, hsu5n, hso10r, hso10w, hhdm, htrip, _⟩ := translator_benchmark_suite
  have ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := toyConsistentLieMenu_descriptionLengths
  have ⟨hd7, hd8, hd9, hd10, hd11, hd12, hd13, _⟩ := extended_menu_additional_descriptionLengths
  have ⟨hsu2, _, hsu5m, hso10m⟩ := translate_unscored_eq; have hms : ∀ α m, modelAlphaShare α m = α * (2 : ℚ)⁻¹ ^ descriptionLength m := fun _ _ => rfl
  change (fun r : Step4RunSummary => r.allDirectReadings = false ∧ r.minTestedDials = some 0 ∧ r.minEffectiveDials = some 1 ∧
    "SM + nu_R (Majorana, 1-gen)" ∈ r.tiedMinTestedDialWinners ∧ "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∉ r.tiedMinTestedDialWinners ∧
    "SM + SU(2)_L triplet Higgs" ∉ r.tiedMinTestedDialWinners ∧ r.tiedMinEffectiveDialWinners = ["SM + nu_R (Majorana, 1-gen)"]) curatedNineModelDualReport.fullRun
  simp only [curatedNineModelDualReport, runStep4DualReport, curatedMenu_groups_eq, summarizeGroupedRun, scoreGroups,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    instantiateModelEntry, hms, hsm, hnur, hdir, hsu5b, hsu5n, hso10r, hhdm, htrip, hsu2, hsu5m, hso10m,
    hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13]; decide +kernel

/-- **Certified Curated 13-Model Occam Run:** kernel-verified execution of `curatedNineModelDualReport`
(honestly labeled `MenuKind.handPickedMenu`, `9/13` menu coverage, unbroken GUTs `.cannotScore`,
broken `SU(5)` failing Stage 1 via `U(1)_{B-L}`, broken `SU(5) + ν_R` and broken `SO(10)` including
Witten 1980 passing Stage 1 & 2 while paying heavy breaking-scale and triplet-VEV dials). -/
theorem step4_curated_nine_model_run_certified :
    let rep := curatedNineModelDualReport
    let smE := scoreModelDirect .directReadingsOnly preRegisteredAlpha sm1GenModel; let su5E := scoreModelDirect .directReadingsOnly preRegisteredAlpha su5BrokenModel
    let hdmE := scoreModelDirect .directReadingsOnly preRegisteredAlpha smGeneral2HDMModel; let diracE := scoreModelDirect .directReadingsOnly preRegisteredAlpha sm1GenNuRDiracModel
    let majE := scoreModelDirect .directReadingsOnly preRegisteredAlpha sm1GenNuRModel; let so10E := scoreModelDirect .directReadingsOnly preRegisteredAlpha so10Realistic1Gen
    let wittE := scoreModelDirect .directReadingsOnly preRegisteredAlpha so10Witten1Gen; let su5nE := scoreModelDirect .directReadingsOnly preRegisteredAlpha su5BrokenNuRModel
    let majF := scoreModelDirect .fullRun preRegisteredAlpha sm1GenNuRModel; let hdmF := scoreModelDirect .fullRun preRegisteredAlpha smGeneral2HDMModel
    let so10F := scoreModelDirect .fullRun preRegisteredAlpha so10Realistic1Gen; let tripF := scoreModelDirect .fullRun preRegisteredAlpha smTripletHiggsModel
    (rep.menuKind = .handPickedMenu "hand-picked 13-model physics menu" ∧ rep.menuScope = curatedMenuScopeDesc ∧
     rep.remainingAlphaScope = remainingAlphaScopeOf rep.menuKind ∧ rep.directMdlBitHorizon = 171 ∧ rep.fullMdlBitHorizon = 182 ∧
     rep.totalConsistentModels = 13 ∧ rep.scoredCount = 9 ∧ rep.menuCoverage = 9 / 13 ∧
     rep.distinctSignatureCount = 11 ∧ rep.distinctSignatureCount < rep.totalConsistentModels ∧ rep.preRegisteredAlpha = 1 / 20) ∧
    (smE.stage1PassesFit = false ∧ smE.statusNote = "rejected by Stage 1 data (no neutrino mass at any renormalizable dim <= 4 order)" ∧
     su5E.stage1PassesFit = false ∧ su5nE.stage1PassesFit = true ∧ su5nE.beatsBaselineStage2 = true ∧ su5nE.extraFreeScales = 2 ∧
     hdmE.stage1PassesFit = true ∧ hdmE.beatsBaselineStage2 = true ∧ hdmE.testedDials = 0 ∧ hdmE.extraFreeScales = 2 ∧
     majE.totalEffectiveDials < hdmE.totalEffectiveDials ∧
     diracE.stage1PassesFit = true ∧ diracE.beatsBaselineStage2 = false ∧ diracE.testedDials = 1 ∧ diracE.combinedChanceFit = 33 / (10 ^ 34 : ℚ) ∧
     majE.stage1PassesFit = true ∧ majE.beatsBaselineStage2 = true ∧ majE.testedDials = 0 ∧ majE.extraFreeScales = 1 ∧
     majE.readingAttribution = [("ChargeNeutrality", 1087185 / (10 ^ 59 : ℚ))] ∧
     so10E.stage1PassesFit = true ∧ so10E.beatsBaselineStage2 = true ∧ so10E.testedDials = 0 ∧ so10E.extraFreeScales = 2 ∧
     wittE.stage1PassesFit = true ∧ wittE.beatsBaselineStage2 = true ∧ wittE.testedDials = 0 ∧ wittE.extraFreeScales = 2) ∧
    (majF.beatsBaselineStage2 = true ∧ majF.testedDials = 0 ∧ majF.totalEffectiveDials = 1 ∧
     majF.readingAttribution = [("ChargeNeutrality", 1087185 / (10 ^ 59 : ℚ)), ("Awramik_2Loop_MW", 27 / 50000)] ∧
     hdmF.stage1PassesFit = true ∧ hdmF.totalEffectiveDials = 2 ∧ so10F.beatsBaselineStage2 = true ∧ so10F.testedDials = 1 ∧ so10F.totalEffectiveDials = 3 ∧
     tripF.stage1PassesFit = true ∧ tripF.testedDials = 1 ∧ tripF.totalEffectiveDials = 2) ∧
    (rep.directReadingsOnlyRun.allDirectReadings = true ∧ rep.directReadingsOnlyRun.minTestedDials = some 0 ∧
     "SM + nu_R (Majorana, 1-gen)" ∈ rep.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
     "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∈ rep.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
     "SO(10) Witten 1980 (16 + 10_H + 16_H + 45_H)" ∈ rep.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
     "SU(5) broken + nu_R (5bar + 10 + 1_F + 5_H + 24_H)" ∈ rep.directReadingsOnlyRun.tiedMinTestedDialWinners ∧
     "SM + nu_R general 2HDM (no Z2)" ∈ rep.directReadingsOnlyRun.tiedMinTestedDialWinners) ∧
    (rep.fullRun.allDirectReadings = false ∧ rep.fullRun.minTestedDials = some 0 ∧ rep.fullRun.minEffectiveDials = some 1 ∧
     "SM + nu_R (Majorana, 1-gen)" ∈ rep.fullRun.tiedMinTestedDialWinners ∧
     "SO(10) broken (16 + 10_H + 126bar_H + 45_H)" ∉ rep.fullRun.tiedMinTestedDialWinners ∧
     "SM + SU(2)_L triplet Higgs" ∉ rep.fullRun.tiedMinTestedDialWinners ∧
     rep.fullRun.tiedMinEffectiveDialWinners = ["SM + nu_R (Majorana, 1-gen)"]) ∧
    (0 < rep.remainingAlpha ∧ rep.remainingAlpha < 1 / 20) ∧
    (paramsOn id (structurelessOutcomeSet 3 0) = 3 ∧ testedPredictionsOn 3 0 id (structurelessOutcomeSet 3 0) = 0) := by
  have ⟨_, _, _, hsm, hnur, hdir, _, _, hsu5b, hsu5n, hso10r, hso10w, hhdm, htrip, _⟩ := translator_benchmark_suite
  have ⟨hd1, hd2, _, _, _, _⟩ := toyConsistentLieMenu_descriptionLengths
  have ⟨hd7, hd8, hd9, hd10, hd11, hd12, hd13, _⟩ := extended_menu_additional_descriptionLengths
  have ⟨hsu2, _, hsu5m, hso10m⟩ := translate_unscored_eq
  have hms : ∀ α m, modelAlphaShare α m = α * (2 : ℚ)⁻¹ ^ descriptionLength m := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, curatedMenu_directRun_summary, curatedMenu_fullRun_summary, extendedDirectLieMenu_kraft_remainder_bounds,
    (structurelessBaseline_exact 3 0 directReadingsBenchmarks.toMeasurementWithTh).1,
    (structurelessBaseline_exact 3 0 directReadingsBenchmarks.toMeasurementWithTh).2.2.1⟩
  · simp only [curatedNineModelDualReport, runStep4DualReport]; rw [curatedMenu_groups_eq]
    simp only [extendedDirectLieMenu_models_eq, hsm, hnur, hdir, hsu5b, hsu5n, hso10r, hhdm, htrip, hsu2, hsu5m, hso10m]; decide +kernel
  · simp only [scoreModelDirect, instantiateModelEntry, hms, hsm, hnur, hdir, hsu5b, hsu5n, hso10r, hso10w, hhdm, hd1, hd2, hd7, hd8, hd10, hd11, hd12, hd13]; decide +kernel
  · simp only [scoreModelDirect, instantiateModelEntry, hms, hnur, hso10r, hhdm, htrip, hd2, hd8, hd9, hd12]; decide +kernel

end EverythingIsALie.Foundations.Occam