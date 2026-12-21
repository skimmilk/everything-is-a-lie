/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.GUTBreakingAndYukawa
import EverythingIsALie.Foundations.RGAndLikelihood.DataProvenanceAndLimits
import EverythingIsALie.Foundations.Parameters.CustodialRhoAndHiggsReps

/-!
# Group-Theory Translator on Short-Path Direct Readings

Algorithmic group-theory translator mapping any `LieModelSpec` to its short-path direct-reading
prediction signature, with exact output-side `Foundations.Parameters.paramsOn` counts and unit-box chance-fit
volume bounds:
1. Pure-data signatures (`ProcessStatus`, `NeutrinoMassStatus`, `ChargeNeutralityPred`,
   `CustodialRhoPred`, `GroupTheorySignature`, `TranslationOutcome`).
2. Algorithmic translator (`translateLieModel`) inspecting `gauge`, `fermions`, `scalars`, and
   `compiledYukawas` without model-name matching across `SU(3) × SU(2) × U(1)^r`, minimal `SU(5)`,
   `SO(10)` 16-plet, and explicitly refusing incomplete spectra (`.cannotScore`).
3. Pure laboratory direct-readings dataset (`directReadingsBenchmarks`, 100% `rawDirect`, zero
   stellar-model or other `modelInferred` assumptions): published PDG 2024 `q_n = (-0.4 ± 1.1) × 10⁻²¹ e`
   (Baumann et al. 1988), `q_p + q_e = (-0.1 ± 1.1) × 10⁻²¹ e` (Bressi et al. 2011), and GEMMA reactor
   `|q_ν| ≤ 1.5 × 10⁻¹² e` (Beda et al. 2013, Studenikin 2014).
4. Output-side `paramsOn` / `testedPredictionsOn` and exact `α = 0.05` acceptance-region volume
   upper bounds inside the prior box `chargeNeutralityUnitBox = [-1, 1]³` (volume `2³ = 8`, each
   dimensionless charge normalized to the `SU(2)_L` isospin / W-charge unit):
   - 0-dial (`.exactZeroDials`): 2-dof `χ² ≤ 5.99` ellipse on `(q_n, q_p + q_e)` crossed with
     `|q_ν| ≤ σ_ν`; exact fraction `(π · 5.99 / 4) · σ_n · σ_pe · σ_ν ≈ 8.54 × 10⁻⁵⁴` (`172` bits);
     proved circumscribing `√5.99`-box upper bound `5.99 · σ_n · σ_pe · σ_ν = 1087185 / 10^59 ≈ 1.087 × 10⁻⁵³`
     (`171`-bit direct headline horizon).
   - 1-dial Dirac `B − L` (`.oneFreeBmLDial`): 1-dof `χ² ≤ 3.84` on `(q_n - ε, q_p + q_e)` crossed
     with `|q_ν + ε| ≤ σ_ν`; exact fraction `√3.84 · σ_pe · σ_ν ≈ 3.23 × 10⁻³³` (`103` bits);
     proved safe upper bound `2 · σ_pe · σ_ν = 33 / 10^34 = 3.3 × 10⁻³³` (`103`-bit direct horizon).
   - Separate `modelInferred` notes: adding 2-loop Awramik `M_W` (`× 27/50000`, `+11` bits) yields
     `182` bits (0-dial) / `114` bits (1-dial Dirac); swapping GEMMA `1.5 × 10⁻¹²` for stellar-cooling
     `4 × 10⁻¹⁷` adds `log₂(37,500) ≈ 15.19` (`+15`) bits.
   - `passesDirectGroupTheoryGate`, `directGroupTheoryVerdict`, benchmark suite, and
     `groupBySignature_translator_equivalence`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive EverythingIsALie.Foundations
namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
/-! ## 1. Pure-Data Group-Theory Prediction Signatures -/
/-- Two-way group-theory status of a rare or forbidden process (never invented rates). -/
inductive ProcessStatus where
  | forbidden | allowedFreeParams (paramDesc : String) (extraParams : ℕ)
  deriving DecidableEq, Repr
/-- Renormalizable (`dim ≤ 4`) neutrino-mass status derived from the certified Abelian (`U(1)` and
`ℤ_d`) solver across all compiled Yukawa and scalar-potential operators: `.noMassAtAnyRenormOrder`
applies when a verified `U(1)` or `ℤ_d` witness exists with no neutral-partner Dirac Yukawa;
`.majoranaAllowed` means Majorana mass is not forbidden by any `U(1)` or `ℤ_n` symmetry (certified
by an integer operator-row combination `yᵀ A = e_{l₁} + e_{l₂}`; accidental cancellations or
vanishing couplings are not ruled out); `.majoranaSpontaneousVev` adds `+1` non-Higgs VEV dial. -/
inductive NeutrinoMassStatus where
  | noMassAtAnyRenormOrder | diracOnly | majoranaAllowed | majoranaSpontaneousVev
  deriving DecidableEq, Repr
/-- Output-side electric-charge neutrality prediction on `(q_n, q_p + q_e, q_ν)` normalized to
the `SU(2)_L` isospin / W-boson charge unit (`q_ν - q_e = q_u - q_d = 1`; equals `|q_e|` when
`q_ν = 0` and differs by `O(ε)` along the Dirac `B - L` family). -/
inductive ChargeNeutralityPred where
  | exactZeroDials | oneFreeBmLDial | cannotQuantize (reason : String)
  deriving DecidableEq, Repr
/-- Tree-level electroweak custodial `ρ = 1` status; non-custodial scalars preserve `ρ_tree = 1`
at `v_Δ = 0` and contribute `+1` free VEV dial bounded by EW precision data. -/
inductive CustodialRhoPred where
  | custodialDoubletsOnly | allowedExtraVevDial (vevName : String) | noElectroweakSector
  deriving DecidableEq, Repr
/-- Complete short-path direct-reading group-theory signature (exact key for `groupBySignature`). -/
structure GroupTheorySignature where
  chargeNeutrality : ChargeNeutralityPred
  neutrinoMass     : NeutrinoMassStatus
  protonDecay      : ProcessStatus
  muToEGamma       : ProcessStatus
  custodialRho     : CustodialRhoPred
  deriving DecidableEq, Repr
/-- Outcome of running the pure group-theory translator on a `LieModelSpec`. -/
inductive TranslationOutcome where
  | cannotScore (reason : String)
  | translated (sig : GroupTheorySignature) (testedDialsDirect : ℕ) (extraFreeParams : ℕ)
  deriving DecidableEq, Repr

def ProcessStatus.paramCount : ProcessStatus → ℕ | .forbidden => 0 | .allowedFreeParams _ k => k
def ProcessStatus.paramDesc? : ProcessStatus → Option String | .forbidden => none | .allowedFreeParams s _ => some s
def NeutrinoMassStatus.spontaneousVevParamCount : NeutrinoMassStatus → ℕ | .majoranaSpontaneousVev => 1 | _ => 0
def GroupTheorySignature.extraFreeParamCount (sig : GroupTheorySignature) : ℕ :=
  sig.protonDecay.paramCount + sig.muToEGamma.paramCount + sig.neutrinoMass.spontaneousVevParamCount
def GroupTheorySignature.freeParamDescs (sig : GroupTheorySignature) : List String :=
  let base := ([sig.protonDecay, sig.muToEGamma].filterMap ProcessStatus.paramDesc?).dedup
  match sig.neutrinoMass with | .majoranaSpontaneousVev => base ++ ["spontaneous LNV scalar VEV (breaks U(1)_L spontaneously)"] | _ => base
def ChargeNeutralityPred.directDials : ChargeNeutralityPred → ℕ | .exactZeroDials => 0 | .oneFreeBmLDial => 1 | .cannotQuantize _ => 3
/-- Continuous `χ²` degrees of freedom on the two signed laboratory neutrality measurements
`(q_n, q_p + q_e)`; the one-sided GEMMA reactor limit `|q_ν| ≤ 1.5 × 10⁻¹²` stays a hard bound outside `χ²`. -/
def ChargeNeutralityPred.testedDof : ChargeNeutralityPred → ℕ | .exactZeroDials => 2 | .oneFreeBmLDial => 1 | .cannotQuantize _ => 0
/-- Published PDG 2024 `χ²` on `(q_n, q_p + q_e)`: `(0.4/1.1)² + (0.1/1.1)² = 17/121` (0-dial)
and `(0.1/1.1)² = 1/121` (1-dial Dirac `B − L`). -/
def ChargeNeutralityPred.publishedChi2 : ChargeNeutralityPred → ℚ
  | .exactZeroDials => 17 / 121 | .oneFreeBmLDial => 1 / 121 | .cannotQuantize _ => 0
/-- Proved safe upper bound on the `α = 0.05` acceptance-region volume fraction inside the prior box
`[-1, 1]³` (volume `8`, charges in `SU(2)_L` isospin / W-charge units):
- `.exactZeroDials`: `5.99 · σ_n · σ_pe · σ_ν = 1087185 / 10^59 ≈ 1.087 × 10⁻⁵³` (circumscribing
  `√5.99`-box upper bound on exact ellipse `(π · 5.99 / 4) · σ_n · σ_pe · σ_ν ≈ 8.54 × 10⁻⁵⁴`; `171` bits).
- `.oneFreeBmLDial`: `2 · σ_pe · σ_ν = 33 / 10^34 = 3.3 × 10⁻³³` (safe upper bound on exact
  `√3.84 · σ_pe · σ_ν ≈ 3.23 × 10⁻³³`; `103` bits). -/
def ChargeNeutralityPred.unitBoxChanceFit : ChargeNeutralityPred → ℚ
  | .exactZeroDials => (599 / 100) * (11 / (10 ^ 22 : ℚ)) * (11 / (10 ^ 22 : ℚ)) * (15 / (10 ^ 13 : ℚ))
  | .oneFreeBmLDial => 2 * (11 / (10 ^ 22 : ℚ)) * (15 / (10 ^ 13 : ℚ))
  | .cannotQuantize _ => 1
def TranslationOutcome.isTranslated : TranslationOutcome → Bool | .cannotScore _ => false | .translated _ _ _ => true
/-! ## 2. Algorithmic Pure-Group-Theory Translator (`translateLieModel`) -/
private def isSUTrivial (n : ℕ) (lam : HighestWeight) : Bool := suNormPart n lam == List.replicate n 0
private def isSUFund (n : ℕ) (lam : HighestWeight) : Bool := suNormPart n lam == suNormPart n hwSUFund
private def isSUAntifund (n : ℕ) (lam : HighestWeight) : Bool := suNormPart n lam == suNormPart n (hwSUAntifund n)
private def isSUAntisym2 (n : ℕ) (lam : HighestWeight) : Bool := suNormPart n lam == suNormPart n hwSUAntisym2
private def su2TwoI (lam : HighestWeight) : ℕ := (suDynkinLabels 2 lam).getD 0 0
private def isSO10SpinorRep (lam : HighestWeight) : Bool :=
  let pos := posRootsOf (.so 10); let w := normWeight pos lam
  w == normWeight pos hwSO10Spinor || w == conjHighestWeight (.so 10) hwSO10Spinor
/-- Exact integer custodial criterion `2 I (2 I + 2) q_L² = 3 q²` (equivalent to `I(I+1) - 3 Y² = 0`). -/
def isCustodialEWScalar (qL : ℤ) (isReal : Bool) (twoI : ℕ) (q : ℤ) : Bool :=
  !isReal && decide (qL ≠ 0) && decide (((twoI * (twoI + 2) : ℕ) : ℤ) * qL ^ 2 = 3 * q ^ 2)
/-- Bridge tying `isCustodialEWScalar` to `CustodialRhoAndHiggsReps.single_multiplet_rho_eq_one_iff`. -/
theorem isCustodialEWScalar_iff_veltmanRho_eq_one {c : ComplexScalarRep}
    (hv : c.vev ≠ 0) (hY : c.twoY ≠ 0) :
    isCustodialEWScalar (-3) false c.twoI (3 * c.twoY) = true ↔ veltmanRho [c] [] = 1 := by
  rw [single_multiplet_rho_eq_one_iff hv hY]
  simp only [isCustodialEWScalar, Bool.not_false, Bool.true_and,
    show decide ((-3 : ℤ) ≠ 0) = true by decide, decide_eq_true_eq]
  constructor <;> intro h <;> (push_cast at h ⊢; linarith)
/-- A doublet plus complex `Y = 1` triplet (or real `Y = 0` triplet) preserves `ρ_tree = 1` at
`v_Δ = 0`; a non-custodial scalar therefore contributes `+1` free VEV dial rather than failing fit. -/
theorem doublet_plus_triplet_zero_vev_preserves_rho {v : ℝ} (hv : v ≠ 0) :
    veltmanRho [smDoublet v, complexTriplet 0] [] = 1 ∧
    veltmanRho [smDoublet v] [realTriplet 0] = 1 := by
  have h1 := (smDoublet_rho_eq_one hv).2.2.2
  simp only [veltmanRho, wMassCoeff, zCosSqMassCoeff, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, complexWCoeff, complexZCoeff, realWCoeff,
    complexTriplet, realTriplet] at h1 ⊢
  constructor <;> simpa using h1
private def translateSMLike (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1) : TranslationOutcome :=
  let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
  let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
  let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
  let fFilter (p : ChiralMultiplet m.gauge → Bool) : List ℕ :=
    (List.range m.fermions.length).filter fun i => match m.fermions[i]? with | some f => p f | none => false
  let qIdxs := fFilter fun f => isSUFund 3 (f.reps i3) && su2TwoI (f.reps i2) == 1
  let antiQIdxs := fFilter fun f => isSUAntifund 3 (f.reps i3) && su2TwoI (f.reps i2) == 0
  let sIdxs := fFilter fun f => isSUTrivial 3 (f.reps i3) && su2TwoI (f.reps i2) == 0
  let (lIdxs, higgsIdxs, allNeutralScIdxs) := smLeptonSolverIndices m hF hU
  if qIdxs.isEmpty || antiQIdxs.length < 2 || lIdxs.isEmpty || sIdxs.isEmpty then
    .cannotScore "no readout map for this SU(3) x SU(2) x U(1)^r spectrum yet (translator currently maps only the SM (3,2) + 2*(3bar,1) + (1,2) + (1,1) pattern)"
  else
    let qL : ℤ := match lIdxs.head? with | some i => (match m.fermions[i]? with | some f => f.u1Charges u0 | none => 0) | none => 0
    let yuks := m.compiledYukawas
    let isNeutralScRef : ScalarRef → Bool | .bare => false | .scalar j | .scalarConj j => allNeutralScIdxs.contains j
    let isNeutralDiracPartner (idx : ℕ) : Bool := !lIdxs.contains idx && match m.fermions[idx]? with
      | some f => isSUTrivial 3 (f.reps i3) && hasElectricallyNeutralComp qL (su2TwoI (f.reps i2)) (f.u1Charges u0) | none => false
    let hasDiracYuk := yuks.any fun t => isNeutralScRef t.scalarRef &&
      ((lIdxs.contains t.leftIdx && isNeutralDiracPartner t.rightIdx) || (lIdxs.contains t.rightIdx && isNeutralDiracPartner t.leftIdx))
    let nuStatus? : Option NeutrinoMassStatus :=
      match analyzeLeptonNumberWithOps m.fermions.length m.scalars.length yuks m.compiledScalarOps lIdxs higgsIdxs allNeutralScIdxs with
      | .majoranaExplicitCert _ _ _ => some .majoranaAllowed
      | .majoranaSpontaneousVevCert _ _ _ _ => some .majoranaSpontaneousVev
      | .majoranaForbiddenU1 _ _ | .majoranaForbiddenZd _ _ _ => some (if hasDiracYuk then .diracOnly else .noMassAtAnyRenormOrder)
      | .undecided => none
    match nuStatus? with
    | none => .cannotScore "lepton-number symmetry solver did not produce a certified verdict for this spectrum"
    | some nuStatus =>
    let lepYuks := yuks.filter fun t => t.scalarRef != .bare &&
      ((lIdxs.contains t.leftIdx && sIdxs.contains t.rightIdx) || (lIdxs.contains t.rightIdx && sIdxs.contains t.leftIdx))
    let chargePred : ChargeNeutralityPred :=
      if lepYuks.isEmpty then .cannotQuantize "No renormalizable Yukawa linking left and right charged leptons"
      else match nuStatus with
        | .diracOnly => .oneFreeBmLDial
        | .majoranaAllowed | .majoranaSpontaneousVev | .noMassAtAnyRenormOrder => .exactZeroDials
    let colScIdxs := (List.range m.scalars.length).filter fun idx =>
      match m.scalars[idx]? with | some s => !isSUTrivial 3 (s.reps i3) | none => false
    let isQ (i : ℕ) := qIdxs.contains i || antiQIdxs.contains i
    let isL (i : ℕ) := lIdxs.contains i || sIdxs.contains i
    let hasTreeP := colScIdxs.any fun sIdx =>
      let hits (sr : ScalarRef) := sr == .scalar sIdx || sr == .scalarConj sIdx
      yuks.any (fun t => hits t.scalarRef && isQ t.leftIdx && isQ t.rightIdx) &&
      yuks.any (fun t => hits t.scalarRef && ((isQ t.leftIdx && isL t.rightIdx) || (isL t.leftIdx && isQ t.rightIdx)))
    let protonStatus : ProcessStatus :=
      if colScIdxs.isEmpty then .forbidden
      else if hasTreeP then .allowedFreeParams "M_colored (colored scalar mass & leptoquark/diquark couplings)" 1
      else .allowedFreeParams "M_colored (colored scalar mass)" 1
    let hasMultiLep := lepYuks.any fun t =>
      ((lepYuks.filter fun t' => t'.leftIdx == t.leftIdx && t'.rightIdx == t.rightIdx).map (·.scalarRef)).dedup.length ≥ 2
    let muEGammaStatus : ProcessStatus :=
      if hasMultiLep then match nuStatus with
        | .noMassAtAnyRenormOrder => .allowedFreeParams "2HDM flavor-violating Yukawa couplings" 1
        | .diracOnly | .majoranaAllowed | .majoranaSpontaneousVev => .allowedFreeParams "2HDM flavor-violating Yukawa couplings + M_R" 2
      else match nuStatus with
        | .noMassAtAnyRenormOrder => .forbidden
        | .diracOnly | .majoranaAllowed | .majoranaSpontaneousVev => .allowedFreeParams "M_R / neutrino mass scale" 1
    let ewScalars := m.scalars.filter fun s => isSUTrivial 3 (s.reps i3) && decide (0 < su2TwoI (s.reps i2))
    let rhoPred : CustodialRhoPred :=
      if ewScalars.isEmpty then .noElectroweakSector
      else if ewScalars.all fun s => isCustodialEWScalar qL s.isReal (su2TwoI (s.reps i2)) (s.u1Charges u0) then
        .custodialDoubletsOnly
      else .allowedExtraVevDial "triplet VEV v_Delta (bounded by M_W/M_Z; v_Delta = 0 preserves rho = 1)"
    let sig : GroupTheorySignature := ⟨chargePred, nuStatus, protonStatus, muEGammaStatus, rhoPred⟩
    .translated sig chargePred.directDials sig.extraFreeParamCount

def gutTripletVevPred : CustodialRhoPred :=
  .allowedExtraVevDial "GUT-embedded SU(2)_L triplet VEV v_Delta (bounded by M_W/M_Z; v_Delta = 0 preserves rho = 1; assuming SM-preserving vacuum)"
def gutBreakingProtonStatus : ProcessStatus :=
  .allowedFreeParams "M_GUT (GUT breaking & leptoquark mass; assuming SM-preserving vacuum)" 1

private def translateSU5 (m : LieModelSpec) (hG : m.gauge = su5Group) : TranslationOutcome :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  if !(m.fermions.any (fun f => isSUAntifund 5 (f.reps i0)) && m.fermions.any (fun f => isSUAntisym2 5 (f.reps i0))) then
    .cannotScore "SU(5) matter content lacks chiral 5bar + 10 family"
  else if !(m.scalars.any fun s => su5ScalarHasSMSinglet (s.reps i0)) then
    .cannotScore "SU(5) scalar sector lacks an SU(5) -> SM breaking singlet (24_H or 75_H)"
  else if !(m.scalars.any fun s => su5ScalarHasEWDoublet (s.reps i0)) then
    .cannotScore "SU(5) scalar sector lacks an EW Higgs doublet (5_H, 5bar_H, or 45_H)"
  else
    let hasDiracPartner := m.fermions.any fun f => match classifySU5Rep (f.reps i0) with | some .r1 | some .r24 => true | _ => false
    let nuStatus? : Option NeutrinoMassStatus := match analyzeSU5LeptonNumber m hG with
      | .majoranaExplicitCert _ _ => some .majoranaAllowed
      | .majoranaForbiddenU1 _ | .majoranaForbiddenZd _ _ => some (if hasDiracPartner then .diracOnly else .noMassAtAnyRenormOrder)
      | .undecided => none
    match nuStatus? with
    | none => .cannotScore "SU(5) Abelian lepton-number solver did not produce a certified verdict"
    | some nuStatus =>
        let rhoPred := if m.scalars.any fun s => su5ScalarHasNonCustodialTriplet (s.reps i0) then gutTripletVevPred else .custodialDoubletsOnly
        let muS := match nuStatus with | .noMassAtAnyRenormOrder => .forbidden | _ => .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1
        let sig : GroupTheorySignature := ⟨.exactZeroDials, nuStatus, gutBreakingProtonStatus, muS, rhoPred⟩
        .translated sig 0 sig.extraFreeParamCount

private def translateSO10 (m : LieModelSpec) (hG : m.gauge = so10Group) : TranslationOutcome :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  if !(m.fermions.any fun f => isSO10SpinorRep (f.reps i0)) then .cannotScore "SO(10) matter content lacks chiral 16 spinor"
  else if !(m.scalars.any fun s => so10ScalarHasGUTSinglet (s.reps i0)) then
    .cannotScore "SO(10) scalar sector lacks a GUT-breaking SM singlet (45_H, 54_H, or 210_H)"
  else if !(m.scalars.any fun s => so10ScalarHasBmLSinglet (s.reps i0)) then
    .cannotScore "SO(10) scalar sector lacks a B-L breaking SM singlet (16_H, 16bar_H, 126_H, or 126bar_H)"
  else if !(m.scalars.any fun s => so10ScalarHasEWDoublet (s.reps i0)) then
    .cannotScore "SO(10) scalar sector lacks an EW Higgs doublet (10_H, 120_H, 16_H, or 126_H)"
  else
    let nuStatus? : Option NeutrinoMassStatus := match analyzeSO10LeptonNumber m hG with
      | .majoranaExplicitCert _ _ => some .majoranaAllowed
      | .majoranaForbiddenU1 _ | .majoranaForbiddenZd _ _ => some .noMassAtAnyRenormOrder
      | .undecided => none
    match nuStatus? with
    | none => .cannotScore "SO(10) Abelian lepton-number solver did not produce a certified verdict"
    | some nuStatus =>
        let rhoPred := if m.scalars.any fun s => so10ScalarHasNonCustodialTriplet (s.reps i0) then gutTripletVevPred else .custodialDoubletsOnly
        let muS := match nuStatus with
          | .noMassAtAnyRenormOrder => .allowedFreeParams "M_{B-L} (B-L breaking scale; assuming SM-preserving vacuum)" 1
          | _ => .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1
        let sig : GroupTheorySignature := ⟨.exactZeroDials, nuStatus, gutBreakingProtonStatus, muS, rhoPred⟩
        .translated sig 0 sig.extraFreeParamCount

/-- **Algorithmic Pure-Group-Theory Translator:** derives short-path direct-reading predictions
purely from `m.gauge`, `m.fermions`, `m.scalars`, and `m.compiledYukawas`. -/
def translateLieModel (m : LieModelSpec) : TranslationOutcome :=
  if !decide (IsReductiveAnomalyFree m.gauge m.fermions) then
    .cannotScore "Model fails gauge, gravitational, or Witten anomaly cancellation"
  else if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then translateSMLike m hF hU
    else .cannotScore "Gauge spectrum lacks U(1) hypercharge for electromagnetism"
  else if h5 : m.gauge = su5Group then translateSU5 m h5
  else if h10 : m.gauge = so10Group then translateSO10 m h10
  else .cannotScore "Gauge spectrum lacks electromagnetism / baryon-lepton sector for direct readings"
/-- Fail-safe soundness: any SM-like model successfully translated by `translateLieModel` was
decided (non-`.undecided`) by the certified Abelian lepton-number solver `analyzeSMLeptonNumber`. -/
theorem translateLieModel_isTranslated_imp_smLepton_decided (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1)
    (ht : (translateLieModel m).isTranslated = true) : (analyzeSMLeptonNumber m hF hU).isDecided = true := by
  cases hres : analyzeSMLeptonNumber m hF hU with
  | undecided =>
      have hU' : analyzeLeptonNumberWithOps m.fermions.length m.scalars.length m.compiledYukawas m.compiledScalarOps
          (smLeptonSolverIndices m hF hU).1 (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2 = .undecided := hres
      unfold translateLieModel at ht; simp only [hF, hU, ↓reduceDIte] at ht
      by_cases hA : (!decide (IsReductiveAnomalyFree m.gauge m.fermions)) = true
      · simp [hA, TranslationOutcome.isTranslated] at ht
      · simp only [hA, translateSMLike, hU', TranslationOutcome.isTranslated] at ht; split_ifs at ht
  | _ => rfl
/-! ## 3. Pure Direct-Readings Dataset, Output-Side Soundness, and Direct Gate -/

/-- Direct neutrino flavor-oscillation evidence requiring nonzero mass splitting (`Δm²_atm ≥ 2.4 × 10⁻³ eV²`). -/
def neutrinoOscillationObserved : OneSidedLimit :=
  ⟨"Direct neutrino flavor oscillation (nonzero mass splitting)", .custom "deltaMSqAtmEv2",
   .lower, 24 / (10 ^ 4 : ℚ), ">5 sigma", .rawDirect "Super-K (1998), SNO (2001), KamLAND (2003); NuFIT 6.0"⟩
/-- MEG II 2024 90% CL direct upper limit `BR(μ → e γ) ≤ 3.1 × 10⁻¹³` (`arXiv:2310.12614`). -/
def megIIMuToEGammaLimit : OneSidedLimit :=
  ⟨"MEG II BR(mu -> e gamma)", .custom "brMuToEGamma", .upper, 31 / (10 ^ 14 : ℚ),
   "90% CL", .rawDirect "MEG II Collaboration (2024) arXiv:2310.12614"⟩
/-- **Pure Laboratory Direct-Readings Dataset:** 100% `rawDirect` inputs (zero stellar-model or
other `modelInferred` assumptions), using published PDG 2024 central values and errors
`q_n = (-0.4 ± 1.1) × 10⁻²¹ e` (Baumann et al. 1988), `q_p + q_e = (-0.1 ± 1.1) × 10⁻²¹ e`
(Bressi et al. 2011), and the GEMMA reactor upper bound `|q_ν| ≤ 1.5 × 10⁻¹² e` (Beda et al. 2013, Studenikin 2014). -/
def directReadingsBenchmarks : TaggedMeasurement 3 where
  base := { mean := ![-(4 / (10 ^ 22 : ℚ)), -(1 / (10 ^ 22 : ℚ)), 0],
            sigma := ![11 / (10 ^ 22 : ℚ), 11 / (10 ^ 22 : ℚ), 15 / (10 ^ 13 : ℚ)],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := fun _ => 0; sigmaTh_nonneg := fun _ => le_rfl
  tags := ![.neutronCharge, .hydrogenAtomCharge, .neutrinoCharge]
  provenance :=
    ![.rawDirect "Baumann et al. 1988, Phys. Rev. D 37, 3107; PDG 2024",
      .rawDirect "Bressi et al. 2011, Phys. Rev. A 83, 052101; PDG 2024",
      .rawDirect "PDG 2024 / GEMMA reactor nu_e-e scattering (Beda et al. 2013, Studenikin 2014)"]
  limits := [neutrinoChargeLimit, neutrinoOscillationObserved, superKProtonLimit, megIIMuToEGammaLimit]
/-- Provenance and polarity audit of `directReadingsBenchmarks`. -/
theorem directReadingsBenchmarks_allDirect :
    directReadingsBenchmarks.allDirectReadings = true ∧ hasModelInferredInput directReadingsBenchmarks = false ∧
    inferredAssumptions directReadingsBenchmarks = [] ∧ directReadingsBenchmarks.limits.length = 4 ∧
    neutrinoOscillationObserved.satisfiedByRat 0 = false ∧ neutrinoOscillationObserved.satisfiedByRat (25 / 10 ^ 4) = true ∧
    megIIMuToEGammaLimit.satisfiedByRat 0 = true ∧ megIIMuToEGammaLimit.satisfiedByRat (1 / 10 ^ 12) = false := by
  decide +kernel
/-- Outcome set in `Obs 3 = (q_n, q_p + q_e, q_ν)` (normalized to the `SU(2)_L` isospin / W-boson
charge unit `q_ν - q_e = q_u - q_d = 1`; equals `|q_e|` when `q_ν = 0` and differs by `O(ε)` along
the Dirac `B - L` family) for each neutrality class. -/
def chargeNeutralityOutcomeSet : ChargeNeutralityPred → Set (Obs 3)
  | .exactZeroDials => {(0 : Obs 3)}
  | .oneFreeBmLDial => {y : Obs 3 | ∃ ε : ℝ, y = ![ε, 0, -ε]}
  | .cannotQuantize _ => Set.univ
/-- Prior box `[-1, 1]³ ⊆ Obs 3` (volume `2³ = 8`) for dimensionless electric-charge ratios
`(q_n, q_p + q_e, q_ν)` normalized to the `SU(2)_L` isospin / W-charge unit. -/
def chargeNeutralityUnitBox : Set (Obs 3) := Metric.closedBall (0 : Obs 3) 1
/-- Exact `α = 0.05` Stage-1 acceptance region in `Obs 3` for each neutrality class:
2-dof `χ² ≤ 5.99` on `(q_n, q_p + q_e)` crossed with hard reactor bound `|q_ν| ≤ σ_ν` (0-dial),
1-dof `χ² ≤ 3.84` on `(q_n - ε, q_p + q_e)` crossed with `|q_ν + ε| ≤ σ_ν` (1-dial Dirac `B − L`),
and `Set.univ` for `.cannotQuantize`. -/
def chargeNeutralityAcceptanceRegion : ChargeNeutralityPred → Set (Obs 3)
  | .exactZeroDials =>
      let D := directReadingsBenchmarks.toMeasurementWithTh
      {y : Obs 3 | (y 0 / D.sigma 0) ^ 2 + (y 1 / D.sigma 1) ^ 2 ≤ (599 / 100 : ℝ) ∧ |y 2| ≤ D.sigma 2}
  | .oneFreeBmLDial =>
      let D := directReadingsBenchmarks.toMeasurementWithTh
      {y : Obs 3 | ∃ ε : ℝ, ((y 0 - ε) / D.sigma 0) ^ 2 + (y 1 / D.sigma 1) ^ 2 ≤ (384 / 100 : ℝ) ∧ |y 2 + ε| ≤ D.sigma 2}
  | .cannotQuantize _ => Set.univ
private lemma directReadingsBenchmarks_sigma :
    directReadingsBenchmarks.toMeasurementWithTh.sigma 0 = (11 / 10 ^ 22 : ℝ) ∧
    directReadingsBenchmarks.toMeasurementWithTh.sigma 1 = (11 / 10 ^ 22 : ℝ) ∧
    directReadingsBenchmarks.toMeasurementWithTh.sigma 2 = (15 / 10 ^ 13 : ℝ) := by
  have hsig : ∀ i : Fin 3, directReadingsBenchmarks.toMeasurementWithTh.sigma i = ((directReadingsBenchmarks.base.sigma i : ℚ) : ℝ) := fun i => by
    have hsq := Measurement.sigma_withTheoryError_sq directReadingsBenchmarks.base.toMeasurement (fun j => (directReadingsBenchmarks.sigmaTh j : ℝ)) (fun j => by exact_mod_cast directReadingsBenchmarks.sigmaTh_nonneg j) i
    have h0 : (directReadingsBenchmarks.sigmaTh i : ℝ) = 0 := by simp [directReadingsBenchmarks]
    have hs := directReadingsBenchmarks.toMeasurementWithTh.sigma_pos i
    have hb : (0 : ℝ) < (directReadingsBenchmarks.base.sigma i : ℚ) := by exact_mod_cast directReadingsBenchmarks.base.sigma_pos i
    change directReadingsBenchmarks.toMeasurementWithTh.sigma i ^ 2 = ((directReadingsBenchmarks.base.sigma i : ℚ) : ℝ) ^ 2 + (directReadingsBenchmarks.sigmaTh i : ℝ) ^ 2 at hsq; rw [h0] at hsq; nlinarith
  exact ⟨by rw [hsig]; simp [directReadingsBenchmarks], by rw [hsig]; simp [directReadingsBenchmarks], by rw [hsig]; simp [directReadingsBenchmarks]⟩
private noncomputable def shearObs3 : Obs 3 ≃ₗ[ℝ] Obs 3 where
  toFun y := ![y 0, y 1, y 2 + y 0]; invFun w := ![w 0, w 1, w 2 - w 0]
  left_inv y := funext fun i => by fin_cases i <;> simp
  right_inv w := funext fun i => by fin_cases i <;> simp
  map_add' x y := funext fun i => by fin_cases i <;> (simp; try ring)
  map_smul' c x := funext fun i => by fin_cases i <;> (simp; try ring)
private lemma volume_shearObs3_image (E : Set (Obs 3)) : volume (shearObs3.toLinearMap '' E) = volume E := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
  have hmat : shearObs3.toLinearMap = Matrix.toLin' M := LinearMap.ext fun y => by rw [Matrix.toLin'_apply]; funext i; fin_cases i <;> simp [shearObs3, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hdet : LinearMap.det shearObs3.toLinearMap = 1 := by rw [hmat, LinearMap.det_toLin', Matrix.det_fin_three]; simp [M]
  rw [Measure.addHaar_image_linearMap, hdet]; simp
private lemma volume_chargeNeutralityUnitBox : volume chargeNeutralityUnitBox = ENNReal.ofReal 8 := by
  rw [chargeNeutralityUnitBox, volume_closedBall_obs 0 1 zero_le_one]; norm_num
private lemma ofReal_mul_eight_div_eight (x : ℝ) : ENNReal.ofReal (8 * x) / ENNReal.ofReal 8 = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), mul_comm (ENNReal.ofReal 8), mul_div_assoc, ENNReal.div_self (by norm_num) ENNReal.ofReal_ne_top, mul_one]
private lemma abs_le_mul_of_div_sq_le {x σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) (h : (x / σ) ^ 2 ≤ c ^ 2) : |x| ≤ c * σ := by
  have h1 : |x / σ| ≤ c := by nlinarith [sq_abs (x / σ), abs_nonneg (x / σ)]
  rwa [abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at h1
/-- **Output-Side Parameter Counts and `α = 0.05` Unit-Box Acceptance-Region Volume Bounds:**
`.exactZeroDials` has `paramsOn = 0`, `testedPredictionsOn = 3`, `volume = 0`, and proved
`α = 0.05` acceptance-region fraction `≤ 5.99 · σ_n · σ_pe · σ_ν = 1087185 / 10^59` (`171` bits);
`.oneFreeBmLDial` has `paramsOn = 1`, `testedPredictionsOn = 2`, `volume = 0`, and proved
`α = 0.05` acceptance-region fraction `≤ 2 · σ_pe · σ_ν = 33 / 10^34` (`103` bits). -/
theorem chargeNeutralityPred_paramsOn_and_chanceFit :
    let B := chargeNeutralityUnitBox
    let S0 := chargeNeutralityOutcomeSet .exactZeroDials
    let S1 := chargeNeutralityOutcomeSet .oneFreeBmLDial
    (paramsOn id S0 = 0 ∧ testedPredictionsOn 3 0 id S0 = 3 ∧ volume S0 = 0 ∧
      volume (B ∩ chargeNeutralityAcceptanceRegion .exactZeroDials) / volume B ≤
        ENNReal.ofReal ((ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit : ℚ) : ℝ)) ∧
    (paramsOn id S1 = 1 ∧ testedPredictionsOn 3 0 id S1 = 2 ∧ volume S1 = 0 ∧
      volume (B ∩ chargeNeutralityAcceptanceRegion .oneFreeBmLDial) / volume B ≤
        ENNReal.ofReal ((ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit : ℚ) : ℝ)) := by
  dsimp only
  set D := directReadingsBenchmarks.toMeasurementWithTh; set B := chargeNeutralityUnitBox
  set S0 := chargeNeutralityOutcomeSet .exactZeroDials; set S1 := chargeNeutralityOutcomeSet .oneFreeBmLDial
  have hσ0 : D.sigma 0 = (11 / 10 ^ 22 : ℝ) := directReadingsBenchmarks_sigma.1
  have hσ1 : D.sigma 1 = (11 / 10 ^ 22 : ℝ) := directReadingsBenchmarks_sigma.2.1
  have hσ2 : D.sigma 2 = (15 / 10 ^ 13 : ℝ) := directReadingsBenchmarks_sigma.2.2
  have hBvol : volume B = ENNReal.ofReal 8 := volume_chargeNeutralityUnitBox
  have htpEq : ∀ (S : Set (Obs 3)) (r : ℕ), paramsOn id S = r → testedPredictionsOn 3 0 id S = 3 - r := fun S r hp =>
    (futurePredictionsOn_eq_of_exact hp (by have hproj : testedProj 3 0 = id := funext fun _ => funext fun _ => rfl
                                            simpa [testedParamsOn, hproj] using hp)).1
  have hp0 : paramsOn id S0 = 0 := by unfold paramsOn; rw [Set.image_id]; exact paramDim_singleton 0
  have ht0 : testedPredictionsOn 3 0 id S0 = 3 := htpEq S0 0 hp0
  have hv0 : volume S0 = 0 :=
    volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id S0 < 3 by omega))
  set r599 : ℝ := Real.sqrt (599 / 100); have hr599_sq : r599 ^ 2 = (599 / 100 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsub0 : B ∩ chargeNeutralityAcceptanceRegion .exactZeroDials ⊆ anisoBox 0 ![r599 * D.sigma 0, r599 * D.sigma 1, D.sigma 2] := by
    rintro y ⟨_, hchi, hnu⟩ i; fin_cases i
    · simpa using abs_le_mul_of_div_sq_le (D.sigma_pos 0) (Real.sqrt_nonneg _) (by rw [hr599_sq]; linarith [sq_nonneg (y 1 / D.sigma 1)])
    · simpa using abs_le_mul_of_div_sq_le (D.sigma_pos 1) (Real.sqrt_nonneg _) (by rw [hr599_sq]; linarith [sq_nonneg (y 0 / D.sigma 0)])
    · simpa using hnu
  have hbox0 : volume (anisoBox 0 ![r599 * D.sigma 0, r599 * D.sigma 1, D.sigma 2]) =
      ENNReal.ofReal (8 * ((ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit : ℚ) : ℝ)) := by
    have hr599_nn : 0 ≤ r599 := Real.sqrt_nonneg _
    rw [volume_anisoBox _ _ (fun i => by fin_cases i <;> simp [hσ0, hσ1, hσ2] <;> positivity), Fin.prod_univ_three]
    congr 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ChargeNeutralityPred.unitBoxChanceFit]
    push_cast; rw [hσ0, hσ1, hσ2]
    calc 2 * (r599 * (11 / 10 ^ 22 : ℝ)) * (2 * (r599 * (11 / 10 ^ 22 : ℝ))) * (2 * (15 / 10 ^ 13 : ℝ))
        = 8 * (r599 ^ 2 * (11 / 10 ^ 22) * (11 / 10 ^ 22) * (15 / 10 ^ 13)) := by ring
      _ = 8 * (599 / 100 * (11 / 10 ^ 22) * (11 / 10 ^ 22) * (15 / 10 ^ 13)) := by rw [hr599_sq]
  have hchi0 : volume (B ∩ chargeNeutralityAcceptanceRegion .exactZeroDials) / volume B ≤
      ENNReal.ofReal ((ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit : ℚ) : ℝ) := by
    calc volume (B ∩ chargeNeutralityAcceptanceRegion .exactZeroDials) / volume B
        ≤ volume (anisoBox 0 ![r599 * D.sigma 0, r599 * D.sigma 1, D.sigma 2]) / ENNReal.ofReal 8 := by rw [hBvol]; exact ENNReal.div_le_div_right (measure_mono hsub0) _
      _ = ENNReal.ofReal ((ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit : ℚ) : ℝ) := by rw [hbox0, ofReal_mul_eight_div_eight]
  let lineMap : (Fin 1 → ℝ) → Obs 3 := fun u => ![u 0, 0, -u 0]
  have hS1_eq : S1 = Set.range lineMap := by
    ext y; simp only [S1, chargeNeutralityOutcomeSet, Set.mem_ofPred_eq, Set.mem_range]; exact ⟨fun ⟨ε, hε⟩ => ⟨![ε], hε.symm⟩, fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩⟩
  have hp1_le : paramsOn id S1 ≤ 1 := by
    rw [hS1_eq]; simpa [paramsOn, params] using params_le_input_dim lineMap (differentiable_pi.mpr fun i => by fin_cases i; exact differentiable_apply 0; exact differentiable_const 0; exact (differentiable_apply 0).neg)
  have hp1_ge : 1 ≤ paramsOn id S1 := by
    let π0 : Obs 3 → Obs 1 := fun y _ => y 0
    have hsurj : π0 '' S1 = Set.univ := Set.eq_univ_of_forall fun z => ⟨![z 0, 0, -z 0], ⟨z 0, rfl⟩, funext fun i => by fin_cases i; rfl⟩
    calc 1 = paramDim (π0 '' S1) := by rw [hsurj, paramDim_univ]
      _ ≤ paramsOn id S1 := by simpa [paramsOn] using paramDim_image_le S1 (differentiable_pi.mpr fun _ => differentiable_apply 0)
  have hp1 : paramsOn id S1 = 1 := by omega
  have ht1 : testedPredictionsOn 3 0 id S1 = 2 := htpEq S1 1 hp1
  have hv1 : volume S1 = 0 := volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id S1 < 3 by omega))
  let box1 : Set (Obs 3) := anisoBox 0 ![1, (196 / 100) * D.sigma 1, (1001 / 1000) * D.sigma 2]
  have hcov : shearObs3.toLinearMap '' (B ∩ chargeNeutralityAcceptanceRegion .oneFreeBmLDial) ⊆ box1 := by
    rintro _ ⟨y, ⟨hyB, ε, hchi, hnu⟩, rfl⟩ i
    have hy0B : |y 0| ≤ 1 := by have hB' : y ∈ Metric.closedBall (0 : Obs 3) 1 := hyB; rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one] at hB'; simpa [Real.dist_eq] using hB' 0
    have h384 : (384 / 100 : ℝ) ≤ (196 / 100 : ℝ) ^ 2 := by norm_num
    have h0b : |y 0 - ε| ≤ (196 / 100) * D.sigma 0 := abs_le_mul_of_div_sq_le (D.sigma_pos 0) (by norm_num) (by linarith [sq_nonneg (y 1 / D.sigma 1)])
    have h1b : |y 1| ≤ (196 / 100) * D.sigma 1 := abs_le_mul_of_div_sq_le (D.sigma_pos 1) (by norm_num) (by linarith [sq_nonneg ((y 0 - ε) / D.sigma 0)])
    fin_cases i
    · simpa [shearObs3, box1] using hy0B
    · simpa [shearObs3, box1] using h1b
    · change |y 2 + y 0 - 0| ≤ (1001 / 1000) * D.sigma 2; rw [sub_zero, show y 2 + y 0 = (y 2 + ε) + (y 0 - ε) by ring]
      change |y 2 + ε| ≤ D.sigma 2 at hnu; rw [hσ0] at h0b; rw [hσ2] at hnu ⊢
      exact (abs_add_le _ _).trans (by linarith)
  have hvol1 : volume box1 ≤ ENNReal.ofReal (8 * ((ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit : ℚ) : ℝ)) := by
    rw [volume_anisoBox _ _ (fun i => by fin_cases i <;> simp [hσ1, hσ2] <;> norm_num), Fin.prod_univ_three]
    apply ENNReal.ofReal_le_ofReal; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ChargeNeutralityPred.unitBoxChanceFit, hσ1, hσ2]; norm_num
  have hchi1 : volume (B ∩ chargeNeutralityAcceptanceRegion .oneFreeBmLDial) / volume B ≤
      ENNReal.ofReal ((ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit : ℚ) : ℝ) := by
    calc volume (B ∩ chargeNeutralityAcceptanceRegion .oneFreeBmLDial) / volume B
        = volume (shearObs3.toLinearMap '' (B ∩ chargeNeutralityAcceptanceRegion .oneFreeBmLDial)) / ENNReal.ofReal 8 := by rw [volume_shearObs3_image, hBvol]
      _ ≤ volume box1 / ENNReal.ofReal 8 := ENNReal.div_le_div_right (measure_mono hcov) _
      _ ≤ ENNReal.ofReal (8 * ((ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit : ℚ) : ℝ)) / ENNReal.ofReal 8 := ENNReal.div_le_div_right hvol1 _
      _ = ENNReal.ofReal ((ChargeNeutralityPred.oneFreeBmLDial.unitBoxChanceFit : ℚ) : ℝ) := ofReal_mul_eight_div_eight _
  exact ⟨⟨hp0, ht0, hv0, hchi0⟩, ⟨hp1, ht1, hv1, hchi1⟩⟩

/-- Uniform `α = 0.05` acceptance-region volume fraction bound inside `[-1, 1]³` across every `ChargeNeutralityPred`. -/
theorem chargeNeutrality_unitBox_acceptance_le (p : ChargeNeutralityPred) :
    volume (chargeNeutralityUnitBox ∩ chargeNeutralityAcceptanceRegion p) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal ((p.unitBoxChanceFit : ℚ) : ℝ) := by
  cases p with
  | exactZeroDials => exact chargeNeutralityPred_paramsOn_and_chanceFit.1.2.2.2
  | oneFreeBmLDial => exact chargeNeutralityPred_paramsOn_and_chanceFit.2.2.2.2
  | cannotQuantize _ =>
    calc volume (chargeNeutralityUnitBox ∩ Set.univ) / volume chargeNeutralityUnitBox
        ≤ volume chargeNeutralityUnitBox / volume chargeNeutralityUnitBox := ENNReal.div_le_div_right (measure_mono Set.inter_subset_left) _
      _ = ENNReal.ofReal ((ChargeNeutralityPred.cannotQuantize "" |>.unitBoxChanceFit : ℚ) : ℝ) := by
          rw [volume_chargeNeutralityUnitBox, ENNReal.div_self (by norm_num) ENNReal.ofReal_ne_top]; simp [ChargeNeutralityPred.unitBoxChanceFit]

/-- **Direct Group-Theory Gate:** checks compatibility with short-path direct readings (processes
with free heavy scales or couplings are allowed and bounded by experiment, never rejected here). -/
def passesDirectGroupTheoryGate (sig : GroupTheorySignature) : Bool :=
  decide (sig.neutrinoMass ≠ .noMassAtAnyRenormOrder) &&
  match sig.chargeNeutrality with | .cannotQuantize _ => false | _ => true
/-- Lift a `TranslationOutcome` to `OccamMenuContract.TranslatorVerdict` for direct-readings scoring. -/
def TranslationOutcome.toTranslatorVerdict : TranslationOutcome → TranslatorVerdict
  | .cannotScore reason => .cannotScore reason
  | .translated sig testedDials extraFreeParams =>
      .scored testedDials (testedDials + extraFreeParams) sig.chargeNeutrality.testedDof
        sig.chargeNeutrality.publishedChi2 (passesDirectGroupTheoryGate sig) sig.chargeNeutrality.unitBoxChanceFit
/-- Direct-readings `TranslatorVerdict` for any `LieModelSpec`. -/
def directGroupTheoryVerdict (m : LieModelSpec) : TranslatorVerdict := (translateLieModel m).toTranslatorVerdict
/-- Exact `α = 0.05` Stage-1 direct-readings acceptance region in `Obs 3` associated with a
`LieModelSpec` (`∅` when unscored). -/
def directNeutralityAcceptanceTube (m : LieModelSpec) : Set (Obs 3) :=
  match translateLieModel m with
  | .cannotScore _ => ∅
  | .translated sig _ _ => chargeNeutralityAcceptanceRegion sig.chargeNeutrality

/-- Soundness bridge linking `directGroupTheoryVerdict` to `directNeutralityAcceptanceTube`. -/
theorem directGroupTheoryVerdict_chanceFit_sound (m : LieModelSpec) :
    0 ≤ (directGroupTheoryVerdict m).chanceFit ∧
    volume (chargeNeutralityUnitBox ∩ directNeutralityAcceptanceTube m) / volume chargeNeutralityUnitBox ≤
      ENNReal.ofReal (((directGroupTheoryVerdict m).chanceFit : ℚ) : ℝ) := by
  unfold directGroupTheoryVerdict directNeutralityAcceptanceTube
  cases h : translateLieModel m with
  | cannotScore _ => simp [TranslationOutcome.toTranslatorVerdict, TranslatorVerdict.chanceFit]
  | translated sig td es =>
    simp only [TranslationOutcome.toTranslatorVerdict, TranslatorVerdict.chanceFit]
    refine ⟨?_, chargeNeutrality_unitBox_acceptance_le sig.chargeNeutrality⟩
    cases sig.chargeNeutrality <;> norm_num [ChargeNeutralityPred.unitBoxChanceFit]

/-! ## 4. Concrete Extended Menu Models, Benchmark Suite, and Signature Grouping -/

abbrev smBmLGroup : ReductiveGroup := ⟨[.su 3, .su 2], 2⟩
def sm1GenNuRDiracModel : LieModelSpec :=
  ⟨smBmLGroup, 0,
   [⟨![hwSUFund, hwSUFund], ![1, 1]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![-4, -1]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![2, -1]⟩,
    ⟨![hwTrivial, hwSUFund], ![-3, -3]⟩, ⟨![hwTrivial, hwTrivial], ![6, 3]⟩, ⟨![hwTrivial, hwTrivial], ![0, 3]⟩],
   [], [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩]⟩
def smGeneral2HDMModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ [⟨![hwTrivial, hwTrivial], ![0]⟩], [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
def smTripletHiggsModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [], [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwSUSym2], ![6], Fin.elim0⟩]⟩
def smTypeIIISeesawModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ [⟨![hwTrivial, hwSUSym2], ![0]⟩], [], [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
/-- Hand-picked 13-model benchmark menu pairing unbroken GUTs (`.cannotScore`) with broken
realistic `SU(5)` and `SO(10)` (including Witten 1980) alongside SM extensions. -/
def extendedDirectLieMenu : BoundedLieMenu :=
  buildBoundedMenu 200 (toyCandidatePool ++ [sm1GenNuRDiracModel, smGeneral2HDMModel, smTripletHiggsModel,
    su5BrokenModel, su5BrokenNuRModel, so10Realistic1Gen, so10Witten1Gen])
/-- **Kernel-Checked Translator Benchmark Suite:** exact translations, branching-gated GUT checks
(`su5MinimalModel`/`so10SpinorModel` → `.cannotScore`; `su5BrokenModel` → `U(1)_{B-L}` Stage 1 fail;
`su5BrokenNuRModel`, `so10Realistic1Gen`, and Witten 1980 `so10Witten1Gen` → certified Majorana
Stage 1 & 2 pass), and MDL outcomes. -/
theorem translator_benchmark_suite :
    let cut := fun d => chi2CritOfDof d .alpha005
    IsReductiveAnomalyFree sm1GenNuRDiracModel.gauge sm1GenNuRDiracModel.fermions ∧
    IsReductiveAnomalyFree smTypeIIISeesawModel.gauge smTypeIIISeesawModel.fermions ∧
    sm1GenNuRDiracModel.compiledYukawas.length = 4 ∧
    translateLieModel sm1GenModel = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, .forbidden, .forbidden, .custodialDoubletsOnly⟩ 0 0 ∧
    translateLieModel sm1GenNuRModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 1 ∧
    translateLieModel sm1GenNuRDiracModel = .translated ⟨.oneFreeBmLDial, .diracOnly, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 1 1 ∧
    (translateLieModel su5MinimalModel).isTranslated = false ∧ (translateLieModel so10SpinorModel).isTranslated = false ∧
    translateLieModel su5BrokenModel = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, gutBreakingProtonStatus, .forbidden, gutTripletVevPred⟩ 0 1 ∧
    translateLieModel su5BrokenNuRModel = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
    translateLieModel so10Realistic1Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
    translateLieModel so10Witten1Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
    translateLieModel smGeneral2HDMModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "2HDM flavor-violating Yukawa couplings + M_R" 2, .custodialDoubletsOnly⟩ 0 2 ∧
    translateLieModel smTripletHiggsModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .allowedExtraVevDial "triplet VEV v_Delta (bounded by M_W/M_Z; v_Delta = 0 preserves rho = 1)"⟩ 0 1 ∧
    translateLieModel smTypeIIISeesawModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 1 ∧
    translateLieModel sm1GenChargedSingletTest = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, .forbidden, .forbidden, .custodialDoubletsOnly⟩ 0 0 ∧
    translateLieModel smMajoronTest = .translated ⟨.exactZeroDials, .majoranaSpontaneousVev, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 2 ∧
    (translateLieModel su2VectorlikeModel).isTranslated = false ∧ (translateLieModel su3VectorlikeModel).isTranslated = false ∧
    passesUniformFitGate cut (directGroupTheoryVerdict sm1GenModel) = false ∧ passesUniformFitGate cut (directGroupTheoryVerdict su5BrokenModel) = false ∧
    passesUniformFitGate cut (directGroupTheoryVerdict smGeneral2HDMModel) = true ∧ passesUniformFitGate cut (directGroupTheoryVerdict smTripletHiggsModel) = true ∧
    passesUniformFitGate cut (directGroupTheoryVerdict sm1GenNuRDiracModel) = true ∧
    beatsBaselineByMDL preRegisteredAlpha cut sm1GenNuRDiracModel (directGroupTheoryVerdict sm1GenNuRDiracModel) = false ∧
    beatsBaselineByMDL preRegisteredAlpha cut sm1GenNuRModel (directGroupTheoryVerdict sm1GenNuRModel) = true ∧
    beatsBaselineByMDL preRegisteredAlpha cut so10Realistic1Gen (directGroupTheoryVerdict so10Realistic1Gen) = true ∧
    beatsBaselineByMDL preRegisteredAlpha cut so10Witten1Gen (directGroupTheoryVerdict so10Witten1Gen) = true ∧
    extendedDirectLieMenu.models.length = 13 ∧ (extendedDirectLieMenu.models.filter fun m => (translateLieModel m).isTranslated).length = 9 := by
  decide +kernel

/-- **Signature-Grouping Equivalence for `translateLieModel`.** -/
theorem groupBySignature_translator_equivalence (menu : BoundedLieMenu) :
    let groups := groupBySignature translateLieModel menu.models
    (∀ p ∈ groups, p.2 ≠ [] ∧ ∀ m ∈ p.2, translateLieModel m = p.1) ∧ (groups.map Prod.fst).Nodup ∧
    (∀ m, m ∈ menu.models ↔ ∃ grp, (translateLieModel m, grp) ∈ groups ∧ m ∈ grp) ∧
    (groups.map fun p => p.2.length).sum = menu.models.length ∧
    (∀ p ∈ groups, ∀ m₁ ∈ p.2, ∀ m₂ ∈ p.2, directGroupTheoryVerdict m₁ = directGroupTheoryVerdict m₂) := by
  obtain ⟨h1, h2, h3, h4⟩ := groupBySignature_sound_and_complete translateLieModel menu.models
  exact ⟨h1, h2, h3, h4, fun p hp m₁ hm₁ m₂ hm₂ => by unfold directGroupTheoryVerdict; rw [(h1 p hp).2 m₁ hm₁, (h1 p hp).2 m₂ hm₂]⟩

end EverythingIsALie.Foundations.Translators