/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.ThreeGenOccamBenchmark
import EverythingIsALie.Foundations.RGAndLikelihood.CosmologyAndLabNeutrinoBounds

/-!
# Three-Generation Cosmology and Laboratory Neutrino-Mass Occam Report

Wires `ThreeGenOccamBenchmark` and `CosmologyAndLabNeutrinoBounds` into a translator-derived
three-generation Occam report separating direct laboratory limits from model-inferred bounds:
1. **Provenance-separated limits (`OneSidedLimit`):** KATRIN 2025 (`m_β ≤ 0.45 eV`, `rawDirect`),
   KamLAND-Zen 800 `¹³⁶Xe` NME band (`0.122 eV` permissive, `0.028 eV` tight, `modelInferred`),
   and DESI DR2 + CMB (`Σm_ν ≤ 0.0642 eV`, `modelInferred` under `flat ΛCDM`).
2. **Structurally derived neutrino-mass sector (`classifyNeutrinoMassSector`):** derived purely
   from `translateLieModel`, `hasEnoughSterileSingletsFor3GenOsc`, and sterile singlet / spinor
   counts in `m.fermions`. Distinguishes **parameter constraints** on free-`m₁` models (`SM_3 + 3 ν_R`,
   Dirac `SM_3 + 3 ν_R`, broken `SO(10)`) from genuine **future predictions** of rank-2
   `SM_3 + 2 ν_R` (`m_lightest = 0`, `0` absolute neutrino mass dials).
3. **Ordering as a dial-space region and parameter-count tie-break:** Inverted Ordering (IO) is a
   dial-space region (not a separate Lie model): every surviving model clears KATRIN in NO and IO,
   while DESI DR2 under `flat ΛCDM` removes the IO region across every model while keeping all four
   joint-`χ²` survivors in NO. On every current reading, `SM_3 + 2 ν_R` and `SM_3 + 3 ν_R` tie
   (same `147` bits, same Stage-1 pass, same Stage-2 chance-fit); the 4-versus-5 effective dial
   count (`lcdmFewestDialSurvivors`) is a tie-break by parameter counting rather than a p-value
   separation, and rank-2 `SM_3 + 2 ν_R`'s `m_lightest = 0` windows for `Σm_ν`, `m_β`, and
   `m_{ββ}` are future tests rather than tests already passed against `3 ν_R`.
4. **Outside-the-menu flavor textures (`OutsideMenuTextureReport`):** separates `A₁` and `A₂`
   (`outsideLieMenu = true`, outside `lieModelEncoder` and Kraft's sum) with `m_{ββ} = 0` and DESI
   DR2 slivers `(0.0631, 0.0642)` and `(0.0625, 0.0642) eV`.
-/

open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Foundations EverythingIsALie.Data
namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Gauge.RG
open EverythingIsALie.Gauge.Predictivity

/-! ## 1. Provenance-Separated Neutrino-Mass One-Sided Limits -/

/-- KATRIN 2025 direct kinematic tritium β-decay limit `m_β ≤ 0.45 eV` (`rawDirect`). -/
def katrin2025Limit : OneSidedLimit :=
  ⟨"KATRIN 2025 tritium beta-decay effective mass", .custom "m_beta_eV", .upper,
   katrin2025BetaMassBoundEv, "90% CL", .rawDirect "KATRIN 2025, Science 388, 180 (arXiv:2406.13516)"⟩
/-- KamLAND-Zen 800 `0νββ` upper bound at the most permissive `¹³⁶Xe` NME (`0.122 eV`). -/
def kamlandZenPermissiveLimit : OneSidedLimit :=
  ⟨"KamLAND-Zen 800 m_bb upper bound (permissive NME)", .custom "m_bb_eV", .upper,
   kamlandZen800MbbPermissiveEv, "90% CL (most permissive NME)",
   .modelInferred "136Xe nuclear matrix element band [0.028, 0.122] eV" "KamLAND-Zen 800 arXiv:2406.11438"⟩
/-- KamLAND-Zen 800 `0νββ` upper bound at the tightest `¹³⁶Xe` NME (`0.028 eV`). -/
def kamlandZenTightLimit : OneSidedLimit :=
  ⟨"KamLAND-Zen 800 m_bb upper bound (tightest NME)", .custom "m_bb_eV", .upper,
   kamlandZen800MbbTightEv, "90% CL (tightest NME)",
   .modelInferred "136Xe nuclear matrix element band [0.028, 0.122] eV" "KamLAND-Zen 800 arXiv:2406.11438"⟩

/-! ## 2. Structurally Derived Neutrino-Mass Sector Classification -/

/-- Output-side absolute neutrino-mass dial classification of a three-generation Lie model. -/
inductive NeutrinoMassDialClass where
  | noTwoSplittingMass | rank2MajoranaZeroLightest | freeLightestMajorana | freeLightestDirac | unscoredGUT
  deriving DecidableEq, Repr

/-- Free output-side absolute neutrino-mass dials (`0` for rank-2 `2 ν_R`, `1` for free-`m₁`). -/
def NeutrinoMassDialClass.absMassDials : NeutrinoMassDialClass → ℕ
  | .rank2MajoranaZeroLightest => 0 | .freeLightestMajorana | .freeLightestDirac => 1
  | .noTwoSplittingMass | .unscoredGUT => 0
/-- True strictly for rank-2 `2 ν_R` (`m_lightest = 0`), which genuinely predicts `Σm_ν`, `m_β`, `m_{ββ}`. -/
def NeutrinoMassDialClass.makesMassSumFuturePrediction : NeutrinoMassDialClass → Bool
  | .rank2MajoranaZeroLightest => true | _ => false
/-- Whether the class accommodates two distinct nonzero measured mass-squared splittings. -/
def NeutrinoMassDialClass.supportsTwoSplittings : NeutrinoMassDialClass → Bool
  | .rank2MajoranaZeroLightest | .freeLightestMajorana | .freeLightestDirac => true
  | .noTwoSplittingMass | .unscoredGUT => false
/-- Output-side interpretation of cosmological and laboratory neutrino-mass bounds. -/
def NeutrinoMassDialClass.interpretation : NeutrinoMassDialClass → String
  | .rank2MajoranaZeroLightest => "future prediction: 0.0579 < Sum m_nu < 0.0601 eV (m_lightest = 0)"
  | .freeLightestMajorana | .freeLightestDirac =>
      "parameter constraint on free dial: m_1 < 0.0049 eV (NO); IO dial region excluded under flat LCDM"
  | .noTwoSplittingMass => "no two-splitting three-generation neutrino mass spectrum"
  | .unscoredGUT => "unscored GUT (no symmetry-breaking Higgs sector)"

/-- Structural count of sterile right-handed neutrinos in `m.fermions` (`(1,1,0)`, `1_F`, or `16_F`). -/
def sterileNeutrinoCount (m : LieModelSpec) : ℕ :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      (m.fermions.filter fun f => suNormPart 3 (f.reps ⟨0, by rw [hF]; decide⟩) == List.replicate 3 0 &&
        (suDynkinLabels 2 (f.reps ⟨1, by rw [hF]; decide⟩)).getD 0 0 == 0 && f.u1Charges ⟨0, hU⟩ == 0).length
    else 0
  else if h5 : m.gauge = su5Group then
    (m.fermions.filter fun f => classifySU5Rep (f.reps ⟨0, by rw [h5]; decide⟩) == some .r1).length
  else if h10 : m.gauge = so10Group then
    (m.fermions.filter fun f => classifySO10Rep (f.reps ⟨0, by rw [h10]; decide⟩) == some .r16).length
  else 0

/-- Structural check for Type-II scalar or Type-III fermion triplet seesaw multiplets in SM or `SU(5)`. -/
def hasTypeIIorIIISeesaw (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
      let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
      m.scalars.any (fun s => !s.isReal && suNormPart 3 (s.reps i3) == List.replicate 3 0 && (suDynkinLabels 2 (s.reps i2)).getD 0 0 == 2) ||
      m.fermions.any (fun f => suNormPart 3 (f.reps i3) == List.replicate 3 0 && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 2 && f.u1Charges ⟨0, hU⟩ == 0)
    else false
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    m.scalars.any (fun s => let t := classifySU5Rep (s.reps i0); t == some .r15 || t == some .r15bar) ||
    m.fermions.any (fun f => classifySU5Rep (f.reps i0) == some .r24)
  else false

/-- Algorithmic neutrino-mass classifier derived purely from `translateLieModel m`,
`hasEnoughSterileSingletsFor3GenOsc m`, `sterileNeutrinoCount m`, and `hasTypeIIorIIISeesaw m`.
Classifying two-scale `SO(10)` (`3 × 16 + 10_H + 126̄_H`) as `.freeLightestMajorana` is a counting
assumption, since realistic `10_H + 126̄_H` fits couple neutrino masses to charged-fermion Yukawas. -/
def classifyNeutrinoMassSector (m : LieModelSpec) : NeutrinoMassDialClass :=
  match translateLieModel m with
  | .cannotScore _ => .unscoredGUT
  | .translated sig _ _ =>
      if !hasEnoughSterileSingletsFor3GenOsc m then .noTwoSplittingMass
      else match sig.neutrinoMass with
        | .noMassAtAnyRenormOrder => .noTwoSplittingMass
        | .diracOnly => if 3 ≤ sterileNeutrinoCount m then .freeLightestDirac else .noTwoSplittingMass
        | .majoranaAllowed | .majoranaSpontaneousVev =>
            let nNu := sterileNeutrinoCount m
            if nNu == 2 && !hasTypeIIorIIISeesaw m then .rank2MajoranaZeroLightest
            else if 3 ≤ nNu || hasTypeIIorIIISeesaw m then .freeLightestMajorana
            else .noTwoSplittingMass

/-! ## 3. Derived Three-Generation Cosmology & Laboratory Neutrino-Mass Report -/

/-- Provenance-separated cosmology and laboratory neutrino-mass Occam report for one Lie model. -/
structure CosmologyModelReport where
  modelName                      : String
  descLenBits                    : ℕ
  massClass                      : NeutrinoMassDialClass
  absMassDials                   : ℕ
  makesMassSumFuturePrediction   : Bool
  baseDirectBeatsBaseline        : Bool
  baseAllPredNoCKMThreshBeats    : Bool
  baseAllPredWithCKMBeats        : Bool
  baseAllPredTestedDials         : ℕ
  baseAllPredEffectiveDials      : ℕ
  totalEffectiveDialsWithAbsMass : ℕ
  clearsKatrinDirect             : Bool
  ioRegionAllowedLab             : Bool
  labDirectBeatsBaseline         : Bool
  clearsKamlandZenPermissiveNME  : Bool
  mbbMinBelowTightNME            : Bool
  noRegionAllowedLCDM            : Bool
  ioRegionAllowedLCDM            : Bool
  lcdmAllPredNoCKMBeats          : Bool
  lcdmAllPredWithCKMStage1Passes : Bool
  lcdmAllPredWithCKMBeats        : Bool
  massBoundInterpretation        : String
  deriving DecidableEq, Repr

/-- Build a `CosmologyModelReport` strictly from `mkThreeGenReport name m` and
`classifyNeutrinoMassSector m`, evaluating each provenance layer against its `OneSidedLimit` at
the proved rational endpoints from `CosmologyAndLabNeutrinoBounds`. Evaluating the upper endpoint
of the proved rank-2 window (`rank2NoMBetaUpperEv`, `rank2NoMbbUpperEv`, `rank2NoMassSumUpperEv`,
`rank2IoMBetaUpperEv`) is a valid witness check for free-`m₁` classes because `m₁ = 0` lies inside
the free-`m₁` dial space, and any window clearing an upper bound at its upper endpoint clears it
everywhere; `ioMassSumLowerEv` witnesses the universal `flat ΛCDM` IO lower floor. -/
def mkCosmologyReport (name : String) (m : LieModelSpec) : CosmologyModelReport :=
  let base := mkThreeGenReport name m; let cls := classifyNeutrinoMassSector m
  let absDials := cls.absMassDials; let hasMass := cls.supportsTwoSplittings
  let clearsKatrin := hasMass && katrin2025Limit.satisfiedByRat rank2NoMBetaUpperEv
  let mbbMinRep : ℚ := match cls with
    | .freeLightestDirac => 0 | .rank2MajoranaZeroLightest | .freeLightestMajorana => rank2NoMbbUpperEv
    | .noTwoSplittingMass | .unscoredGUT => 1
  let noLCDM := hasMass && desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv
  ⟨base.modelName, base.descLenBits, cls, absDials, cls.makesMassSumFuturePrediction,
   base.headlineBeatsBaselineDirect, base.noCKMThresholdBeatsBaseline, base.fullWithCKMBeatsBaseline,
   base.noCKMThresholdTestedDials, base.noCKMThresholdEffectiveDials,
   base.noCKMThresholdEffectiveDials + absDials, clearsKatrin,
   hasMass && katrin2025Limit.satisfiedByRat rank2IoMBetaUpperEv, base.headlineBeatsBaselineDirect && clearsKatrin,
   hasMass && kamlandZenPermissiveLimit.satisfiedByRat mbbMinRep,
   hasMass && kamlandZenTightLimit.satisfiedByRat mbbMinRep,
   noLCDM, hasMass && desiDR2NuSumLimit.satisfiedByRat ioMassSumLowerEv,
   base.noCKMThresholdBeatsBaseline && noLCDM, base.fullWithCKMStage1Passes && noLCDM,
   base.fullWithCKMBeatsBaseline && noLCDM, cls.interpretation⟩

/-- Canonical named pairing of all 12 models in `threeGenBenchmarkModels`. -/
def threeGenNamedModels : List (String × LieModelSpec) :=
  [("SM_3 + H", sm3GenModel), ("SM_3 + 1 nu_R + H", sm3Gen1NuRModel), ("SM_3 + 2 nu_R + H", sm3Gen2NuRModel),
   ("SM_3 + 3 nu_R + H", sm3Gen3NuRModel), ("SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})", sm3Gen3NuRDiracModel),
   ("SO(10) 3 x 16 (unbroken)", so10ThreeGenModel), ("SO(10) 3 x 16 + 10_H + 126bar_H + 45_H", so10Realistic3Gen),
   ("SO(10) 3 x 16 + 10_H + 126bar_H + 210_H", so10Realistic210_3Gen), ("SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)", so10Witten3Gen),
   ("SU(5) 3 x (5bar + 10) + 5_H + 24_H", su5Broken3Gen), ("SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H", su5Broken2NuR3Gen),
   ("SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H", su5Broken3NuR3Gen)]
def cosmologyBenchmarkReports : List CosmologyModelReport := threeGenNamedModels.map fun p => mkCosmologyReport p.1 p.2
def cosmoRep3GenSM2NuR        : CosmologyModelReport := mkCosmologyReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel
def cosmoRep3GenSM3NuR        : CosmologyModelReport := mkCosmologyReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel
def cosmoRep3GenSM3NuRDirac   : CosmologyModelReport := mkCosmologyReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel
def cosmoRep3GenSO10Realistic : CosmologyModelReport := mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen
def cosmoRep3GenSO10_210      : CosmologyModelReport := mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen
def labDirectWinners : List String := (cosmologyBenchmarkReports.filter (·.labDirectBeatsBaseline)).map (·.modelName)
def lcdmAllPredNoCKMWinners : List String := (cosmologyBenchmarkReports.filter (·.lcdmAllPredNoCKMBeats)).map (·.modelName)
def lcdmAllPredWithCKMWinners : List String := (cosmologyBenchmarkReports.filter (·.lcdmAllPredWithCKMBeats)).map (·.modelName)
def lcdmAllPredWithCKMSurvivors : List CosmologyModelReport := cosmologyBenchmarkReports.filter (·.lcdmAllPredWithCKMBeats)
def lcdmMinEffectiveDials : Option ℕ := (lcdmAllPredWithCKMSurvivors.map (·.totalEffectiveDialsWithAbsMass)).min?
/-- Fewest-dial survivors among `lcdmAllPredWithCKMSurvivors`: a parameter-counting tie-break
(`4` vs. `5` effective dials), not a p-value separation on current readings. -/
def lcdmFewestDialSurvivors : List String :=
  (lcdmAllPredWithCKMSurvivors.filter fun r => some r.totalEffectiveDialsWithAbsMass == lcdmMinEffectiveDials).map (·.modelName)

/-! ## 4. Outside-the-Menu Two-Zero Majorana Flavor-Texture Records (`A₁` and `A₂`) -/

/-- Separate record for two-zero Majorana flavor textures outside `lieModelEncoder` and Kraft's sum. -/
structure OutsideMenuTextureReport where
  textureName           : String
  outsideLieMenu        : Bool
  vanishingMbb          : Bool
  sliverLowerEv         : ℚ
  sliverUpperEv         : ℚ
  desiExcludedPctLower  : ℚ
  clearsKatrinDirect    : Bool
  clearsKamlandZenTight : Bool
  clearsDESIInSliver    : Bool
  provenanceNote        : String
  deriving DecidableEq, Repr
def outsideMenuTextureA1 : OutsideMenuTextureReport :=
  ⟨"Two-zero Majorana flavor texture A_1 (M_ee = M_emu = 0)", true, true, 631 / 10000, desiDR2NuSumLimit.bound, 88 / 100,
   katrin2025Limit.satisfiedByRat desiDR2NuSumLimit.bound, kamlandZenTightLimit.satisfiedByRat 0,
   decide ((631 / 10000 : ℚ) < desiDR2NuSumLimit.bound) && desiDR2NuSumLimit.satisfiedByRat desiDR2NuSumLimit.bound,
   "Outside lieModelEncoder and Kraft sum; DESI DR2 flat LCDM sliver (0.0631, 0.0642) eV (>88% cut), m_bb = 0"⟩
def outsideMenuTextureA2 : OutsideMenuTextureReport :=
  ⟨"Two-zero Majorana flavor texture A_2 (M_ee = M_etau = 0)", true, true, 625 / 10000, desiDR2NuSumLimit.bound, 81 / 100,
   katrin2025Limit.satisfiedByRat desiDR2NuSumLimit.bound, kamlandZenTightLimit.satisfiedByRat 0,
   decide ((625 / 10000 : ℚ) < desiDR2NuSumLimit.bound) && desiDR2NuSumLimit.satisfiedByRat desiDR2NuSumLimit.bound,
   "Outside lieModelEncoder and Kraft sum; DESI DR2 flat LCDM sliver (0.0625, 0.0642) eV (>81% cut), m_bb = 0"⟩
def outsideMenuTextureReports : List OutsideMenuTextureReport := [outsideMenuTextureA1, outsideMenuTextureA2]
/-! ## 5. Universal Structural Agreement and Kernel-Certified Cosmology Occam Theorem -/
/-- Structural sanity theorem: `mkCosmologyReport` derives all cosmology/lab fields directly from
`mkThreeGenReport` and `classifyNeutrinoMassSector`, keeps `labDirectBeatsBaseline` free of
`modelInferred` inputs, and enforces `ioRegionAllowedLCDM = false`. -/
theorem mkCosmologyReport_matches_base_and_classifier (name : String) (m : LieModelSpec) :
    let r := mkCosmologyReport name m; let base := mkThreeGenReport name m
    r.descLenBits = base.descLenBits ∧ r.massClass = classifyNeutrinoMassSector m ∧
    r.absMassDials = (classifyNeutrinoMassSector m).absMassDials ∧
    r.makesMassSumFuturePrediction = (classifyNeutrinoMassSector m == .rank2MajoranaZeroLightest) ∧
    r.totalEffectiveDialsWithAbsMass = base.noCKMThresholdEffectiveDials + (classifyNeutrinoMassSector m).absMassDials ∧
    r.labDirectBeatsBaseline = (base.headlineBeatsBaselineDirect && r.clearsKatrinDirect) ∧
    r.ioRegionAllowedLCDM = false := by
  dsimp only [mkCosmologyReport]
  have hIO : desiDR2NuSumLimit.satisfiedByRat ioMassSumLowerEv = false := by decide +kernel
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, by simp [hIO]⟩; cases classifyNeutrinoMassSector m <;> rfl
private lemma classifyNeutrinoMassSector_of_cannotScore {m : LieModelSpec} {r : String}
    (h : translateLieModel m = .cannotScore r) :
    classifyNeutrinoMassSector m = .unscoredGUT := by
  unfold classifyNeutrinoMassSector; rw [h]

private lemma classifyNeutrinoMassSector_of_translated {m : LieModelSpec} {sig : GroupTheorySignature} {td es : ℕ}
    (h : translateLieModel m = .translated sig td es) :
    classifyNeutrinoMassSector m =
      if !hasEnoughSterileSingletsFor3GenOsc m then .noTwoSplittingMass
      else match sig.neutrinoMass with
        | .noMassAtAnyRenormOrder => .noTwoSplittingMass
        | .diracOnly => if 3 ≤ sterileNeutrinoCount m then .freeLightestDirac else .noTwoSplittingMass
        | .majoranaAllowed | .majoranaSpontaneousVev =>
            let nNu := sterileNeutrinoCount m
            if nNu == 2 && !hasTypeIIorIIISeesaw m then .rank2MajoranaZeroLightest
            else if 3 ≤ nNu || hasTypeIIorIIISeesaw m then .freeLightestMajorana
            else .noTwoSplittingMass := by
  unfold classifyNeutrinoMassSector; rw [h]

private lemma mkThreeGenReport_modelName (s : String) (m : LieModelSpec) :
    (mkThreeGenReport s m).modelName = s := by simp [mkThreeGenReport]; cases translateLieModel m <;> rfl

private lemma mkCosmologyReport_modelName (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).modelName = s := by
  change (mkThreeGenReport s m).modelName = s; exact mkThreeGenReport_modelName s m

private lemma mkThreeGenReport_noCKMThresholdEffectiveDials_of_translated {name : String} {m : LieModelSpec}
    {sig : GroupTheorySignature} {td es : ℕ} (htr : translateLieModel m = .translated sig td es) :
    (mkThreeGenReport name m).noCKMThresholdEffectiveDials =
      let ext := evalGUTExtendedGate m
      let ewDials : ℕ := match sig.custodialRho with
        | .custodialDoubletsOnly => 0 | .allowedExtraVevDial _ => 1 | .noElectroweakSector => 0
      let extraScalesDesert := es - (if ext.isGUT then sig.protonDecay.paramCount else 0)
      let extraScalesThreshold := extraScalesDesert - (if m.gauge == so10Group then ext.extraThresholdDialUsed else 0)
      sig.chargeNeutrality.directDials + ewDials + (if ext.isGUT then 2 + ext.extraThresholdDialUsed else 3) + extraScalesThreshold := by
  unfold mkThreeGenReport; rw [htr]; rfl

private lemma mkCosmologyReport_descLenBits (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).descLenBits = (mkThreeGenReport s m).descLenBits := rfl
private lemma mkCosmologyReport_massClass (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).massClass = classifyNeutrinoMassSector m := rfl
private lemma mkCosmologyReport_absMassDials (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).absMassDials = (classifyNeutrinoMassSector m).absMassDials := rfl
private lemma mkCosmologyReport_makesPred (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).makesMassSumFuturePrediction = (classifyNeutrinoMassSector m).makesMassSumFuturePrediction := rfl
private lemma mkCosmologyReport_baseEffDials (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).baseAllPredEffectiveDials = (mkThreeGenReport s m).noCKMThresholdEffectiveDials := rfl
private lemma mkCosmologyReport_totalEffDials (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).totalEffectiveDialsWithAbsMass =
      (mkThreeGenReport s m).noCKMThresholdEffectiveDials + (classifyNeutrinoMassSector m).absMassDials := rfl
private lemma mkCosmologyReport_clearsKatrin (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).clearsKatrinDirect =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings && katrin2025Limit.satisfiedByRat rank2NoMBetaUpperEv) := rfl
private lemma mkCosmologyReport_ioLab (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).ioRegionAllowedLab =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings && katrin2025Limit.satisfiedByRat rank2IoMBetaUpperEv) := rfl
private lemma mkCosmologyReport_labDirectBeats (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).labDirectBeatsBaseline =
      ((mkThreeGenReport s m).headlineBeatsBaselineDirect &&
        ((classifyNeutrinoMassSector m).supportsTwoSplittings && katrin2025Limit.satisfiedByRat rank2NoMBetaUpperEv)) := rfl
private lemma mkCosmologyReport_kamPerm (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).clearsKamlandZenPermissiveNME =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings &&
        kamlandZenPermissiveLimit.satisfiedByRat (match classifyNeutrinoMassSector m with
          | .freeLightestDirac => 0 | .rank2MajoranaZeroLightest | .freeLightestMajorana => rank2NoMbbUpperEv
          | .noTwoSplittingMass | .unscoredGUT => 1)) := rfl
private lemma mkCosmologyReport_kamTight (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).mbbMinBelowTightNME =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings &&
        kamlandZenTightLimit.satisfiedByRat (match classifyNeutrinoMassSector m with
          | .freeLightestDirac => 0 | .rank2MajoranaZeroLightest | .freeLightestMajorana => rank2NoMbbUpperEv
          | .noTwoSplittingMass | .unscoredGUT => 1)) := rfl
private lemma mkCosmologyReport_noLCDM (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).noRegionAllowedLCDM =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings && desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv) := rfl
private lemma mkCosmologyReport_ioLCDM (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).ioRegionAllowedLCDM =
      ((classifyNeutrinoMassSector m).supportsTwoSplittings && desiDR2NuSumLimit.satisfiedByRat ioMassSumLowerEv) := rfl
private lemma mkCosmologyReport_lcdmNoCKMBeats (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).lcdmAllPredNoCKMBeats =
      ((mkThreeGenReport s m).noCKMThresholdBeatsBaseline &&
        ((classifyNeutrinoMassSector m).supportsTwoSplittings && desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv)) := rfl
private lemma mkCosmologyReport_lcdmWithCKMStage1 (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).lcdmAllPredWithCKMStage1Passes =
      ((mkThreeGenReport s m).fullWithCKMStage1Passes &&
        ((classifyNeutrinoMassSector m).supportsTwoSplittings && desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv)) := rfl
private lemma mkCosmologyReport_lcdmWithCKMBeats (s : String) (m : LieModelSpec) :
    (mkCosmologyReport s m).lcdmAllPredWithCKMBeats =
      ((mkThreeGenReport s m).fullWithCKMBeatsBaseline &&
        ((classifyNeutrinoMassSector m).supportsTwoSplittings && desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv)) := rfl

private lemma threeGenBenchmarkReports_eq_map :
    threeGenBenchmarkReports = threeGenNamedModels.map fun p => mkThreeGenReport p.1 p.2 := rfl
private lemma cosmologyBenchmarkReports_eq :
    cosmologyBenchmarkReports =
      [mkCosmologyReport "SM_3 + H" sm3GenModel,
       mkCosmologyReport "SM_3 + 1 nu_R + H" sm3Gen1NuRModel,
       mkCosmologyReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel,
       mkCosmologyReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel,
       mkCosmologyReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel,
       mkCosmologyReport "SO(10) 3 x 16 (unbroken)" so10ThreeGenModel,
       mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen,
       mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen,
       mkCosmologyReport "SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)" so10Witten3Gen,
       mkCosmologyReport "SU(5) 3 x (5bar + 10) + 5_H + 24_H" su5Broken3Gen,
       mkCosmologyReport "SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H" su5Broken2NuR3Gen,
       mkCosmologyReport "SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H" su5Broken3NuR3Gen] := rfl
private lemma rep3GenSM2NuR_eq : rep3GenSM2NuR = mkThreeGenReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel := rfl
private lemma rep3GenSM3NuR_eq : rep3GenSM3NuR = mkThreeGenReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel := rfl
private lemma rep3GenSM3NuRDirac_eq : rep3GenSM3NuRDirac = mkThreeGenReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel := rfl
private lemma rep3GenSO10Realistic_eq : rep3GenSO10Realistic = mkThreeGenReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen := rfl
private lemma rep3GenSO10_210_eq : rep3GenSO10_210 = mkThreeGenReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen := rfl
private lemma rep3GenSO10Witten_eq : rep3GenSO10Witten = mkThreeGenReport "SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)" so10Witten3Gen := rfl
private lemma rep3GenSU5_2NuR_eq : rep3GenSU5_2NuR = mkThreeGenReport "SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H" su5Broken2NuR3Gen := rfl
private lemma rep3GenSU5_3NuR_eq : rep3GenSU5_3NuR = mkThreeGenReport "SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H" su5Broken3NuR3Gen := rfl
private lemma cosmoRep3GenSM2NuR_eq : cosmoRep3GenSM2NuR = mkCosmologyReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel := rfl
private lemma cosmoRep3GenSM3NuR_eq : cosmoRep3GenSM3NuR = mkCosmologyReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel := rfl
private lemma cosmoRep3GenSM3NuRDirac_eq : cosmoRep3GenSM3NuRDirac = mkCosmologyReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel := rfl
private lemma cosmoRep3GenSO10Realistic_eq : cosmoRep3GenSO10Realistic = mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen := rfl
private lemma cosmoRep3GenSO10_210_eq : cosmoRep3GenSO10_210 = mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen := rfl

/-- Exact structural classification of all 12 benchmark models (inhabiting all 5 constructors). -/
theorem threeGen_neutrinoMassClass_certified :
    threeGenNamedModels.map Prod.snd = threeGenBenchmarkModels ∧
    cosmologyBenchmarkReports.map (·.modelName) = threeGenBenchmarkReports.map (·.modelName) ∧
    (classifyNeutrinoMassSector sm3GenModel, classifyNeutrinoMassSector sm3Gen1NuRModel,
     classifyNeutrinoMassSector sm3Gen2NuRModel, classifyNeutrinoMassSector sm3Gen3NuRModel,
     classifyNeutrinoMassSector sm3Gen3NuRDiracModel, classifyNeutrinoMassSector so10ThreeGenModel) =
      (.noTwoSplittingMass, .noTwoSplittingMass, .rank2MajoranaZeroLightest,
       .freeLightestMajorana, .freeLightestDirac, .unscoredGUT) ∧
    (classifyNeutrinoMassSector so10Realistic3Gen, classifyNeutrinoMassSector so10Realistic210_3Gen,
     classifyNeutrinoMassSector so10Witten3Gen, classifyNeutrinoMassSector su5Broken3Gen,
     classifyNeutrinoMassSector su5Broken2NuR3Gen, classifyNeutrinoMassSector su5Broken3NuR3Gen) =
      (.freeLightestMajorana, .freeLightestMajorana, .freeLightestMajorana,
       .noTwoSplittingMass, .rank2MajoranaZeroLightest, .freeLightestMajorana) := by
  have ⟨tr_sm3, tr_sm3_1, tr_sm3_2, tr_sm3_3, tr_sm3_dirac, tr_so10_unb⟩ := threeGen_sm_and_unbroken_translations
  have ⟨_, _, _, _, _, t9, t10, t11, t12, t13, t14⟩ := threeGen_lepton_number_and_gut_certificates
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [show cosmologyBenchmarkReports = threeGenNamedModels.map fun p => mkCosmologyReport p.1 p.2 from rfl,
        threeGenBenchmarkReports_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => (mkCosmologyReport_modelName p.1 p.2).trans (mkThreeGenReport_modelName p.1 p.2).symm
  · rw [classifyNeutrinoMassSector_of_translated tr_sm3, classifyNeutrinoMassSector_of_translated tr_sm3_1,
      classifyNeutrinoMassSector_of_translated tr_sm3_2, classifyNeutrinoMassSector_of_translated tr_sm3_3,
      classifyNeutrinoMassSector_of_translated tr_sm3_dirac, classifyNeutrinoMassSector_of_cannotScore tr_so10_unb]
    decide +kernel
  · rw [classifyNeutrinoMassSector_of_translated t9, classifyNeutrinoMassSector_of_translated t10,
      classifyNeutrinoMassSector_of_translated t11, classifyNeutrinoMassSector_of_translated t12,
      classifyNeutrinoMassSector_of_translated t13, classifyNeutrinoMassSector_of_translated t14]
    decide +kernel
private lemma filter_false_of_not_in_winners {l : List ThreeGenModelReport} {f : ThreeGenModelReport → Bool}
    {w : List String} (hw : (l.filter f).map (·.modelName) = w) {r : ThreeGenModelReport} (hr : r ∈ l)
    (hnot : r.modelName ∉ w) : f r = false := by
  cases h : f r with
  | false => rfl
  | true => exact False.elim (hnot (hw ▸ List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, h⟩, rfl⟩))
private lemma filter_map_and_eq {α : Type} (l : List α) (f g : α → Bool) (name : α → String)
    (h : ∀ x ∈ l, f x = true → g x = true) :
    (l.filter fun x => f x && g x).map name = (l.filter f).map name := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      cases hfx : f x
      · simp [List.filter, hfx, hxs]
      · simp [List.filter, hfx, h x (List.mem_cons_self ..) hfx, hxs]

/-- **Kernel-Certified Three-Generation Cosmology & Laboratory Neutrino-Mass Occam Theorem:**
1. **Laboratory `rawDirect` headline unchanged (`171`-bit 0-dial / `103`-bit Dirac):** all `7`
   direct winners clear KATRIN `0.45 eV` and allow IO in lab data (`katrin2025Limit` is `rawDirect`).
2. **KamLAND-Zen NME band (`modelInferred`):** every surviving model clears `0.122 eV` and reaches
   minimum `m_{ββ} ≤ 0.028 eV`, tied to `rank2_no_katrin_and_mbb_windows`,
   `rank2_io_lab_clears_but_lcdm_excluded`, and `katrin_m1_dial_constraint`.
3. **DESI DR2 `flat ΛCDM` (`modelInferred`):** IO dial space is excluded across all 12 models
   (`io_region_excluded_by_desi_dr2`), and all `4` joint-`χ²` survivors remain in NO. On every
   current reading, `SM_3 + 2 ν_R` and `SM_3 + 3 ν_R` tie (same `147` bits, same Stage-1 pass,
   same Stage-2 chance-fit). The `4`-versus-`5` effective dial count (`lcdmFewestDialSurvivors =
   ["SM_3 + 2 nu_R + H"]`, `absMassDials = 0` via `seesaw_rank2_forces_lightest_zero`, ahead of
   `SM_3 + 3 ν_R` (`5`), `SO(10) 45_H` (`5`), and `SO(10) 210_H` (`5`)) is a tie-break by
   parameter counting rather than a p-value separation; rank-2 `SM_3 + 2 ν_R`'s `m_lightest = 0`
   windows for `Σm_ν` (`rank2_no_sum_window`), `m_β`, and `m_{ββ}` are future tests rather than
   tests already passed against `3 ν_R`. Dirac `SM_3 + 3 ν_R` (`173` bits, `m_{ββ} = 0`) passes
   Stage 1 in NO and fails Stage 2 MDL.
4. **Outside-the-menu flavor textures `A₁` and `A₂`:** tagged `outsideLieMenu = true` and tied to
   `flavor_textures_a1_a2_outside_menu_summary`. -/
theorem cosmology_occam_run_certified :
    (katrin2025Limit.provenance.isDirectReading = true ∧ (katrin2025Limit.bound : ℝ) = (katrin2025BetaMassBoundEv : ℝ) ∧
     labDirectWinners = directOnlyWinners3Gen ∧ labDirectWinners.length = 7 ∧
     (∀ r ∈ cosmologyBenchmarkReports, r.massClass.supportsTwoSplittings = true → r.clearsKatrinDirect = true ∧ r.ioRegionAllowedLab = true)) ∧
    (kamlandZenPermissiveLimit.provenance.isModelInferred = true ∧ kamlandZenTightLimit.provenance.isModelInferred = true ∧
     (∀ r ∈ cosmologyBenchmarkReports, r.massClass.supportsTwoSplittings = true → r.clearsKamlandZenPermissiveNME = true ∧ r.mbbMinBelowTightNME = true) ∧
     (∀ dm21 dm31 s12sq s13sq α : ℝ, MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
       noMBeta 0 dm21 dm31 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ) ∧
       BelowKamlandZenTight (rank2NoMbb dm21 dm31 s12sq s13sq α) ∧ ClearsKamlandZenBand (rank2NoMbb dm21 dm31 s12sq s13sq α)) ∧
     (∀ dm21 absDm32 s12sq s13sq α : ℝ, MatchesNuFIT60IO3Sigma dm21 absDm32 s12sq s13sq →
       ioMBeta 0 dm21 absDm32 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ) ∧
       ClearsKamlandZenBand (rank2IoMbb dm21 absDm32 s12sq s13sq α) ∧ rank2IoMbb dm21 absDm32 s12sq s13sq Real.pi < (kamlandZen800MbbTightEv : ℝ)) ∧
     (∀ m1 dm21 dm31 s12sq s13sq : ℝ, 0 ≤ m1 → MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
       noMBeta m1 dm21 dm31 s12sq s13sq < (katrin2025BetaMassBoundEv : ℝ) → m1 < (katrin2025BetaMassBoundEv : ℝ)) ∧
     (BelowKamlandZenTight diracMbb ∧ ClearsKamlandZenBand diracMbb)) ∧
    (desiDR2NuSumLimit.provenance.isModelInferred = true ∧
     (∀ r ∈ cosmologyBenchmarkReports, r.ioRegionAllowedLCDM = false) ∧
     (∀ m3 dm21 absDm32 s12sq s13sq : ℝ, 0 ≤ m3 → MatchesNuFIT60IO3Sigma dm21 absDm32 s12sq s13sq →
       (ioMassSumLowerEv : ℝ) < ioMassSum m3 dm21 absDm32 ∧ ¬ (ioMassSum m3 dm21 absDm32 < desiDR2MassSumBoundEv)) ∧
     (∀ m1 dm21 dm31 s12sq s13sq : ℝ, 0 ≤ m1 → MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
       noMassSum m1 dm21 dm31 < desiDR2MassSumBoundEv → m1 < 49 / 10000) ∧
     lcdmAllPredNoCKMWinners = allPredictedNoCKMThresholdWinners3Gen ∧
     lcdmAllPredWithCKMWinners = allPredictedWithCKMWinners3Gen ∧
     lcdmMinEffectiveDials = some 4 ∧ lcdmFewestDialSurvivors = ["SM_3 + 2 nu_R + H"] ∧
     (cosmoRep3GenSM2NuR.descLenBits, cosmoRep3GenSM2NuR.massClass, cosmoRep3GenSM2NuR.absMassDials, cosmoRep3GenSM2NuR.baseAllPredEffectiveDials,
       cosmoRep3GenSM2NuR.totalEffectiveDialsWithAbsMass, cosmoRep3GenSM2NuR.makesMassSumFuturePrediction, cosmoRep3GenSM2NuR.noRegionAllowedLCDM,
       cosmoRep3GenSM2NuR.lcdmAllPredWithCKMBeats) = (147, .rank2MajoranaZeroLightest, 0, 4, 4, true, true, true) ∧
     (cosmoRep3GenSM3NuR.descLenBits, cosmoRep3GenSM3NuR.massClass, cosmoRep3GenSM3NuR.absMassDials, cosmoRep3GenSM3NuR.baseAllPredEffectiveDials,
       cosmoRep3GenSM3NuR.totalEffectiveDialsWithAbsMass, cosmoRep3GenSM3NuR.makesMassSumFuturePrediction, cosmoRep3GenSM3NuR.noRegionAllowedLCDM,
       cosmoRep3GenSM3NuR.lcdmAllPredWithCKMBeats) = (147, .freeLightestMajorana, 1, 4, 5, false, true, true) ∧
     (cosmoRep3GenSO10Realistic.descLenBits, cosmoRep3GenSO10Realistic.massClass, cosmoRep3GenSO10Realistic.absMassDials, cosmoRep3GenSO10Realistic.baseAllPredEffectiveDials,
       cosmoRep3GenSO10Realistic.totalEffectiveDialsWithAbsMass, cosmoRep3GenSO10Realistic.makesMassSumFuturePrediction, cosmoRep3GenSO10Realistic.noRegionAllowedLCDM,
       cosmoRep3GenSO10Realistic.lcdmAllPredWithCKMBeats) = (147, .freeLightestMajorana, 1, 4, 5, false, true, true) ∧
     (cosmoRep3GenSO10_210.descLenBits, cosmoRep3GenSO10_210.massClass, cosmoRep3GenSO10_210.absMassDials, cosmoRep3GenSO10_210.baseAllPredEffectiveDials,
       cosmoRep3GenSO10_210.totalEffectiveDialsWithAbsMass, cosmoRep3GenSO10_210.makesMassSumFuturePrediction, cosmoRep3GenSO10_210.noRegionAllowedLCDM,
       cosmoRep3GenSO10_210.lcdmAllPredWithCKMBeats) = (151, .freeLightestMajorana, 1, 4, 5, false, true, true) ∧
     (cosmoRep3GenSM3NuRDirac.descLenBits, cosmoRep3GenSM3NuRDirac.massClass, cosmoRep3GenSM3NuRDirac.absMassDials, cosmoRep3GenSM3NuRDirac.totalEffectiveDialsWithAbsMass,
       cosmoRep3GenSM3NuRDirac.makesMassSumFuturePrediction, cosmoRep3GenSM3NuRDirac.noRegionAllowedLCDM, cosmoRep3GenSM3NuRDirac.lcdmAllPredWithCKMStage1Passes,
       cosmoRep3GenSM3NuRDirac.lcdmAllPredWithCKMBeats, diracMbb) = (173, .freeLightestDirac, 1, 6, false, true, true, false, 0) ∧
     (∀ y₁ y₂ : Fin 3 → ℝ, ∀ invM₁ invM₂ : ℝ, ∀ v : Fin 3 → (Fin 3 → ℝ), ∀ m : Fin 3 → ℝ, LinearIndependent ℝ v →
       (∀ k : Fin 3, (Foundations.seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVec (v k) = m k • v k) →
       ((0 ≤ m 0 ∧ m 0 ≤ m 1 ∧ m 1 ≤ m 2) → m 0 = 0) ∧ ((0 ≤ m 2 ∧ m 2 ≤ m 0 ∧ m 0 ≤ m 1) → m 2 = 0)) ∧
     (∀ dm21 dm31 s12sq s13sq : ℝ, MatchesNuFIT60NO3Sigma dm21 dm31 s12sq s13sq →
       (579 / 10000 : ℝ) < noMassSum 0 dm21 dm31 ∧ noMassSum 0 dm21 dm31 < (rank2NoMassSumUpperEv : ℝ) ∧ noMassSum 0 dm21 dm31 < desiDR2MassSumBoundEv)) ∧
    (outsideMenuTextureReports.all (·.outsideLieMenu) = true ∧
     (outsideMenuTextureA1.outsideLieMenu, outsideMenuTextureA1.vanishingMbb, outsideMenuTextureA1.sliverLowerEv,
       outsideMenuTextureA1.sliverUpperEv, outsideMenuTextureA1.clearsDESIInSliver) = (true, true, 631 / 10000, 642 / 10000, true) ∧
     (outsideMenuTextureA2.outsideLieMenu, outsideMenuTextureA2.vanishingMbb, outsideMenuTextureA2.sliverLowerEv,
       outsideMenuTextureA2.sliverUpperEv, outsideMenuTextureA2.clearsDESIInSliver) = (true, true, 625 / 10000, 642 / 10000, true) ∧
     (∀ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y → (631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
     (∀ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y → (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
     (∀ y ∈ A1PhysicalLocus ∪ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
       ‖a1MEE y‖ = 0 ∧ BelowKamlandZenTight ‖a1MEE y‖ ∧ ClearsKamlandZenBand ‖a1MEE y‖)) := by
  have ⟨_, _, hC1, hC2⟩ := threeGen_neutrinoMassClass_certified
  simp only [Prod.mk.injEq] at hC1 hC2
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC1; obtain ⟨c7, c8, c9, c10, c11, c12⟩ := hC2
  obtain ⟨⟨_, _, _, _, _, _, _, _, hSM2L, _, hSM3L, _, hDirL, _, _, _, _, _, hSO10L, _, _, h210L, _, _, _, _, _, _, _, _, _, _, _, hDirW⟩,
    ⟨_, hNoCKMW0, _, hSM2Eff, _, _, _, hDirEff, _, _, _, hSO10Eff, _, _, _, h210Eff, _⟩,
    ⟨⟨hWithCKMW0, _, _, _, _, hSM2B, _, _, _, hSM3B, _, _, _, hDirS1, hDirB, _, _, _, _, hSO10B, _, _, _, h210B, _⟩, _, _⟩, _⟩ :=
    threeGen_occam_headline_certified
  have hLim : katrin2025Limit.satisfiedByRat rank2NoMBetaUpperEv = true ∧ katrin2025Limit.satisfiedByRat rank2IoMBetaUpperEv = true ∧
      kamlandZenPermissiveLimit.satisfiedByRat rank2NoMbbUpperEv = true ∧ kamlandZenTightLimit.satisfiedByRat rank2NoMbbUpperEv = true ∧
      kamlandZenPermissiveLimit.satisfiedByRat 0 = true ∧ kamlandZenTightLimit.satisfiedByRat 0 = true ∧
      desiDR2NuSumLimit.satisfiedByRat rank2NoMassSumUpperEv = true ∧ desiDR2NuSumLimit.satisfiedByRat ioMassSumLowerEv = false := by decide +kernel
  obtain ⟨hK95, hK51, hZ43P, hZ43T, hZ0P, hZ0T, hDNO, hDIO⟩ := hLim
  rw [rep3GenSM2NuR_eq] at hSM2L hSM2Eff hSM2B
  rw [rep3GenSM3NuR_eq] at hSM3L hSM3B
  rw [rep3GenSM3NuRDirac_eq] at hDirL hDirEff hDirS1 hDirB
  rw [rep3GenSO10Realistic_eq] at hSO10L hSO10Eff hSO10B
  rw [rep3GenSO10_210_eq] at h210L h210Eff h210B
  have hSM3Eff : (mkThreeGenReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel).noCKMThresholdEffectiveDials = 4 := by
    have hext : (evalGUTExtendedGate sm3Gen3NuRModel).isGUT = false := by decide +kernel
    have hneq : (sm3Gen3NuRModel.gauge == so10Group) = false := by decide +kernel
    rw [mkThreeGenReport_noCKMThresholdEffectiveDials_of_translated threeGen_sm_and_unbroken_translations.2.2.2.1]
    simp only [hext, hneq, ChargeNeutralityPred.directDials, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add]
  have hBaseMap : ∀ r ∈ cosmologyBenchmarkReports,
      (r.massClass.supportsTwoSplittings = true → r.clearsKatrinDirect = true ∧ r.ioRegionAllowedLab = true ∧
        r.clearsKamlandZenPermissiveNME = true ∧ r.mbbMinBelowTightNME = true ∧ r.noRegionAllowedLCDM = true) ∧
      r.ioRegionAllowedLCDM = false := by
    intro r hr; simp only [cosmologyBenchmarkReports_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mkCosmologyReport_massClass, mkCosmologyReport_clearsKatrin, mkCosmologyReport_ioLab,
        mkCosmologyReport_kamPerm, mkCosmologyReport_kamTight, mkCosmologyReport_noLCDM, mkCosmologyReport_ioLCDM,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hK95, hK51, hZ43P, hZ43T, hZ0P, hZ0T, hDNO, hDIO]; decide)
  have hMatchW : ∀ (p : ThreeGenModelReport → Bool) (q : CosmologyModelReport → Bool)
      (_ : ∀ nm ∈ threeGenNamedModels,
        q (mkCosmologyReport nm.1 nm.2) = (p (mkThreeGenReport nm.1 nm.2) && (classifyNeutrinoMassSector nm.2).supportsTwoSplittings))
      {w : List String} (_ : (threeGenBenchmarkReports.filter p).map (·.modelName) = w)
      (_ : ∀ s ∈ ["SM_3 + H", "SM_3 + 1 nu_R + H", "SO(10) 3 x 16 (unbroken)", "SU(5) 3 x (5bar + 10) + 5_H + 24_H"], s ∉ w),
      (cosmologyBenchmarkReports.filter q).map (·.modelName) = (threeGenBenchmarkReports.filter p).map (·.modelName) := by
    intro p q hPq w hw hNot
    have hEqL : (cosmologyBenchmarkReports.filter q).map (·.modelName) =
        ((threeGenNamedModels.filter fun nm => p (mkThreeGenReport nm.1 nm.2) && (classifyNeutrinoMassSector nm.2).supportsTwoSplittings).map
          fun nm => nm.1) := by
      simp only [cosmologyBenchmarkReports, List.filter_map, List.map_map, Function.comp_def]
      rw [List.filter_congr fun nm hnm => hPq nm hnm]
      exact List.map_congr_left fun nm _ => mkCosmologyReport_modelName nm.1 nm.2
    have hEqR : (threeGenBenchmarkReports.filter p).map (·.modelName) =
        ((threeGenNamedModels.filter fun nm => p (mkThreeGenReport nm.1 nm.2)).map fun nm => nm.1) := by
      have htb : threeGenBenchmarkReports = threeGenNamedModels.map fun nm => mkThreeGenReport nm.1 nm.2 := rfl
      rw [htb, List.filter_map, List.map_map, Function.comp_def]
      exact List.map_congr_left fun nm _ => mkThreeGenReport_modelName nm.1 nm.2
    rw [hEqL, hEqR]; apply filter_map_and_eq; intro nm hnm hpt
    have hf : nm.1 ∉ w → False := fun hnw =>
      Bool.false_ne_true ((filter_false_of_not_in_winners hw
        (show mkThreeGenReport nm.1 nm.2 ∈ threeGenBenchmarkReports from
          (List.mem_map (f := fun p : String × LieModelSpec => mkThreeGenReport p.1 p.2)).mpr ⟨nm, hnm, rfl⟩)
        (by rwa [mkThreeGenReport_modelName])).symm.trans hpt)
    simp only [threeGenNamedModels, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (dsimp only; rw [c3]; rfl) | (dsimp only; rw [c4]; rfl) | (dsimp only; rw [c5]; rfl)
            | (dsimp only; rw [c7]; rfl) | (dsimp only; rw [c8]; rfl) | (dsimp only; rw [c9]; rfl)
            | (dsimp only; rw [c11]; rfl) | (dsimp only; rw [c12]; rfl)
            | exact False.elim (hf (hNot _ (by simp)))
  have hLabW : labDirectWinners = directOnlyWinners3Gen :=
    hMatchW (·.headlineBeatsBaselineDirect) (·.labDirectBeatsBaseline) (fun _ _ => by simp only [mkCosmologyReport_labDirectBeats, hK95, Bool.and_true]) hDirW (by decide)
  have hNoCKMW : lcdmAllPredNoCKMWinners = allPredictedNoCKMThresholdWinners3Gen :=
    hMatchW (·.noCKMThresholdBeatsBaseline) (·.lcdmAllPredNoCKMBeats) (fun _ _ => by simp only [mkCosmologyReport_lcdmNoCKMBeats, hDNO, Bool.and_true]) hNoCKMW0 (by decide)
  have hWithCKMW : lcdmAllPredWithCKMWinners = allPredictedWithCKMWinners3Gen :=
    hMatchW (·.fullWithCKMBeatsBaseline) (·.lcdmAllPredWithCKMBeats) (fun _ _ => by simp only [mkCosmologyReport_lcdmWithCKMBeats, hDNO, Bool.and_true]) hWithCKMW0 (by decide)
  have hSurv : lcdmAllPredWithCKMSurvivors =
      [cosmoRep3GenSM2NuR, cosmoRep3GenSM3NuR, cosmoRep3GenSO10Realistic, cosmoRep3GenSO10_210] := by
    have hF : ∀ r ∈ [rep3GenSO10Witten, rep3GenSU5_2NuR, rep3GenSU5_3NuR], r.fullWithCKMBeatsBaseline = false := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact filter_false_of_not_in_winners hWithCKMW0 (by simp [threeGenBenchmarkReports])
          (by simp [rep3GenSO10Witten_eq, rep3GenSU5_2NuR_eq, rep3GenSU5_3NuR_eq, mkThreeGenReport_modelName])
    have f9 := hF rep3GenSO10Witten (by simp); have f11 := hF rep3GenSU5_2NuR (by simp); have f12 := hF rep3GenSU5_3NuR (by simp)
    rw [rep3GenSO10Witten_eq] at f9; rw [rep3GenSU5_2NuR_eq] at f11; rw [rep3GenSU5_3NuR_eq] at f12
    rw [lcdmAllPredWithCKMSurvivors, cosmologyBenchmarkReports_eq,
      cosmoRep3GenSM2NuR_eq, cosmoRep3GenSM3NuR_eq, cosmoRep3GenSO10Realistic_eq, cosmoRep3GenSO10_210_eq]
    have hF1 : (mkCosmologyReport "SM_3 + H" sm3GenModel).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c1]; simp [NeutrinoMassDialClass.supportsTwoSplittings]
    have hF2 : (mkCosmologyReport "SM_3 + 1 nu_R + H" sm3Gen1NuRModel).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c2]; simp [NeutrinoMassDialClass.supportsTwoSplittings]
    have hT3 : (mkCosmologyReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel).lcdmAllPredWithCKMBeats = true := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c3, hDNO, hSM2B]; rfl
    have hT4 : (mkCosmologyReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel).lcdmAllPredWithCKMBeats = true := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c4, hDNO, hSM3B]; rfl
    have hF5 : (mkCosmologyReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c5, hDNO, hDirB]; rfl
    have hF6 : (mkCosmologyReport "SO(10) 3 x 16 (unbroken)" so10ThreeGenModel).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c6]; simp [NeutrinoMassDialClass.supportsTwoSplittings]
    have hT7 : (mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen).lcdmAllPredWithCKMBeats = true := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c7, hDNO, hSO10B]; rfl
    have hT8 : (mkCosmologyReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen).lcdmAllPredWithCKMBeats = true := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c8, hDNO, h210B]; rfl
    have hF9 : (mkCosmologyReport "SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)" so10Witten3Gen).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c9, hDNO, f9]; rfl
    have hF10 : (mkCosmologyReport "SU(5) 3 x (5bar + 10) + 5_H + 24_H" su5Broken3Gen).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c10]; simp [NeutrinoMassDialClass.supportsTwoSplittings]
    have hF11 : (mkCosmologyReport "SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H" su5Broken2NuR3Gen).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c11, hDNO, f11]; rfl
    have hF12 : (mkCosmologyReport "SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H" su5Broken3NuR3Gen).lcdmAllPredWithCKMBeats = false := by
      rw [mkCosmologyReport_lcdmWithCKMBeats, c12, hDNO, f12]; rfl
    rw [List.filter_cons_of_neg (by simp [hF1]), List.filter_cons_of_neg (by simp [hF2]),
      List.filter_cons_of_pos hT3, List.filter_cons_of_pos hT4,
      List.filter_cons_of_neg (by simp [hF5]), List.filter_cons_of_neg (by simp [hF6]),
      List.filter_cons_of_pos hT7, List.filter_cons_of_pos hT8,
      List.filter_cons_of_neg (by simp [hF9]), List.filter_cons_of_neg (by simp [hF10]),
      List.filter_cons_of_neg (by simp [hF11]), List.filter_cons_of_neg (by simp [hF12]),
      List.filter_nil]
  have hEffs : cosmoRep3GenSM2NuR.totalEffectiveDialsWithAbsMass = 4 ∧ cosmoRep3GenSM3NuR.totalEffectiveDialsWithAbsMass = 5 ∧
      cosmoRep3GenSO10Realistic.totalEffectiveDialsWithAbsMass = 5 ∧ cosmoRep3GenSO10_210.totalEffectiveDialsWithAbsMass = 5 := by
    simp only [cosmoRep3GenSM2NuR_eq, cosmoRep3GenSM3NuR_eq, cosmoRep3GenSO10Realistic_eq, cosmoRep3GenSO10_210_eq,
      mkCosmologyReport_totalEffDials, c3, c4, c7, c8, hSM2Eff, hSM3Eff, hSO10Eff, h210Eff]
    decide
  have hD4 : lcdmMinEffectiveDials = some 4 := by
    rw [lcdmMinEffectiveDials, hSurv, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hEffs.1, hEffs.2.1, hEffs.2.2.1, hEffs.2.2.2]; decide
  have hMinW : lcdmFewestDialSurvivors = ["SM_3 + 2 nu_R + H"] := by
    rw [lcdmFewestDialSurvivors, hSurv, hD4,
      List.filter_cons_of_pos (by rw [hEffs.1]; rfl),
      List.filter_cons_of_neg (by rw [hEffs.2.1]; decide),
      List.filter_cons_of_neg (by rw [hEffs.2.2.1]; decide),
      List.filter_cons_of_neg (by rw [hEffs.2.2.2]; decide),
      List.filter_nil, List.map_cons, List.map_nil, cosmoRep3GenSM2NuR_eq, mkCosmologyReport_modelName]
  have hTex := flavor_textures_a1_a2_outside_menu_summary
  refine ⟨⟨rfl, rfl, hLabW, by rw [hLabW, hDirW]; rfl, fun r hr hs => ⟨((hBaseMap r hr).1 hs).1, ((hBaseMap r hr).1 hs).2.1⟩⟩,
    ⟨rfl, rfl, fun r hr hs => ⟨((hBaseMap r hr).1 hs).2.2.1, ((hBaseMap r hr).1 hs).2.2.2.1⟩,
     fun _ _ _ _ α hNO => let h := rank2_no_katrin_and_mbb_windows hNO α; ⟨h.1.2.2, h.2.2.2.1, h.2.2.2.2⟩,
     fun _ _ _ _ α hIO => let h := rank2_io_lab_clears_but_lcdm_excluded hIO α; ⟨h.1.2, h.2.1.2.2.1, h.2.1.2.2.2⟩,
     katrin_m1_dial_constraint.1, katrin_m1_dial_constraint.2.2⟩,
    ⟨rfl, fun r hr => (hBaseMap r hr).2, fun _ _ _ _ _ hm3 hIO => io_region_excluded_by_desi_dr2 hm3 hIO,
     no_desi_dr2_m1_dial_constraint.1, hNoCKMW, hWithCKMW, hD4, hMinW, ?_, ?_, ?_, ?_, ?_,
     fun y₁ y₂ invM₁ invM₂ v m hv heig => seesaw_rank2_forces_lightest_zero y₁ y₂ invM₁ invM₂ v m hv heig,
     fun _ _ _ _ hNO => rank2_no_sum_window hNO⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, hTex.1.1, hTex.2.1.1,
     fun y hy hDR2 => let h := hTex.2.2 y hy hDR2; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩⟩
  · simp only [cosmoRep3GenSM2NuR_eq, mkCosmologyReport_descLenBits, mkCosmologyReport_massClass, mkCosmologyReport_absMassDials, mkCosmologyReport_baseEffDials, mkCosmologyReport_totalEffDials, mkCosmologyReport_makesPred, mkCosmologyReport_noLCDM, mkCosmologyReport_lcdmWithCKMBeats, c3, hDNO, hSM2L, hSM2Eff, hSM2B]; rfl
  · simp only [cosmoRep3GenSM3NuR_eq, mkCosmologyReport_descLenBits, mkCosmologyReport_massClass, mkCosmologyReport_absMassDials, mkCosmologyReport_baseEffDials, mkCosmologyReport_totalEffDials, mkCosmologyReport_makesPred, mkCosmologyReport_noLCDM, mkCosmologyReport_lcdmWithCKMBeats, c4, hDNO, hSM3L, hSM3Eff, hSM3B]; rfl
  · simp only [cosmoRep3GenSO10Realistic_eq, mkCosmologyReport_descLenBits, mkCosmologyReport_massClass, mkCosmologyReport_absMassDials, mkCosmologyReport_baseEffDials, mkCosmologyReport_totalEffDials, mkCosmologyReport_makesPred, mkCosmologyReport_noLCDM, mkCosmologyReport_lcdmWithCKMBeats, c7, hDNO, hSO10L, hSO10Eff, hSO10B]; rfl
  · simp only [cosmoRep3GenSO10_210_eq, mkCosmologyReport_descLenBits, mkCosmologyReport_massClass, mkCosmologyReport_absMassDials, mkCosmologyReport_baseEffDials, mkCosmologyReport_totalEffDials, mkCosmologyReport_makesPred, mkCosmologyReport_noLCDM, mkCosmologyReport_lcdmWithCKMBeats, c8, hDNO, h210L, h210Eff, h210B]; rfl
  · simp only [cosmoRep3GenSM3NuRDirac_eq, mkCosmologyReport_descLenBits, mkCosmologyReport_massClass, mkCosmologyReport_absMassDials, mkCosmologyReport_totalEffDials, mkCosmologyReport_makesPred, mkCosmologyReport_noLCDM, mkCosmologyReport_lcdmWithCKMStage1, mkCosmologyReport_lcdmWithCKMBeats, c5, hDNO, hDirL, hDirEff, hDirS1, hDirB, diracMbb]; rfl

end EverythingIsALie.Foundations.Occam