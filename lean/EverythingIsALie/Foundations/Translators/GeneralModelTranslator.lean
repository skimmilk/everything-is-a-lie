/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.GeneralModelTranslatorBase

/-!
# General End-to-End Tree-Level Lagrangian Translator: Selection Rules, Pati–Salam Gate, & Benchmarks

Builds on `GeneralModelTranslatorBase.lean` to provide:
1. **General Selection Rules, Rare-Process Classifiers, & Massless-Fermion Predictor:**
   `hasTreeLevelFCNC`, `hasColoredScalarProtonDecayRisk`, `hasTreeLevelCLFV`, and
   `masslessChiralFermionCount`, operating algorithmically on any `LieModelSpec`.
2. **Pati–Salam (`SU(4) × SU(2)_L × SU(2)_R`) Algebraic Theorems & Translator Gate (`patiSalamGate`):**
   proves automatic electric-charge quantization `Q = T_{3L} + T_{3R} + (B-L)/2` with 0 free charge
   dials, automatic `ν_R ∈ (4̄, 1, 2)`, and automatic tree-level `M_ν^D = M_u` and `M_e = M_d` from
   the `SU(4)` singlet contraction of a single bidoublet `(1, 2, 2)` (contrasted with the
   `(15, 2, 2)` `B-L`-traceless splitting counterexample).
3. **Extended Algorithmic Translator (`translateGeneralLieModel`):** universally compatible with
   `translateLieModel` on every model scored by `GroupTheoryTranslator`, extends scoring to
   Pati–Salam, proves `generalTranslator_signature_invariant`, and passes kernel-verified
   benchmarks across 1-gen/3-gen SM (`18` non-`θ` continuous parameters), general vs. `ℤ₂`
   Type-I/II 2HDM, 3-gen Pati–Salam, anomaly-free chiral decoupled sterile fermions, colored
   diquark+leptoquark vs. `ℤ₂`-protected leptoquark scalars, and vector-like leptons.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Foundations

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
open EverythingIsALie.Gauge.RG

/-! ## 1. General Selection Rules, Rare-Process Classifiers, and Massless-Fermion Predictor -/

private def isPSBidoublet (s : ScalarMultipletSpec patiSalamGroup n) : Bool :=
  isTrivialRep (.su 4) (s.reps ⟨0, by decide⟩) &&
  (suDynkinLabels 2 (s.reps ⟨1, by decide⟩)).getD 0 0 == 1 &&
  (suDynkinLabels 2 (s.reps ⟨2, by decide⟩)).getD 0 0 == 1

private def isPS15Bidoublet (s : ScalarMultipletSpec patiSalamGroup n) : Bool :=
  suNormPart 4 (s.reps ⟨0, by decide⟩) == suNormPart 4 (hwSUAdjoint 4) &&
  (suDynkinLabels 2 (s.reps ⟨1, by decide⟩)).getD 0 0 == 1 &&
  (suDynkinLabels 2 (s.reps ⟨2, by decide⟩)).getD 0 0 == 1

private def isPSDeltaR (s : ScalarMultipletSpec patiSalamGroup n) : Bool :=
  (suNormPart 4 (s.reps ⟨0, by decide⟩) == suNormPart 4 hwSUSym2 ||
   suNormPart 4 (s.reps ⟨0, by decide⟩) == suConjPart 4 hwSUSym2) &&
  (suDynkinLabels 2 (s.reps ⟨1, by decide⟩)).getD 0 0 == 0 &&
  (suDynkinLabels 2 (s.reps ⟨2, by decide⟩)).getD 0 0 == 2

private def isPSChiR (s : ScalarMultipletSpec patiSalamGroup n) : Bool :=
  (suNormPart 4 (s.reps ⟨0, by decide⟩) == suNormPart 4 hwSUFund ||
   suNormPart 4 (s.reps ⟨0, by decide⟩) == suNormPart 4 (hwSUAntifund 4)) &&
  (suDynkinLabels 2 (s.reps ⟨1, by decide⟩)).getD 0 0 == 0 &&
  (suDynkinLabels 2 (s.reps ⟨2, by decide⟩)).getD 0 0 == 1

private def isPSLeftTriplet (s : ScalarMultipletSpec patiSalamGroup n) : Bool :=
  2 ≤ (suDynkinLabels 2 (s.reps ⟨1, by decide⟩)).getD 0 0

private def scalarRefIdx? : ScalarRef → Option ℕ
  | .bare => none | .scalar j | .scalarConj j => some j

/-- Indices of EW-Higgs-doublet / EW-breaking scalars in `m.scalars`. -/
def ewHiggsScalarIdxs (m : LieModelSpec) : List ℕ :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then (smLeptonSolverIndices m hF hU).2.1 else []
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with | some s => su5ScalarHasEWDoublet (s.reps i0) | none => false
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with | some s => so10ScalarHasEWDoublet (s.reps i0) | none => false
  else if hPS : m.gauge = patiSalamGroup then
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with
      | some s =>
          let s' : ScalarMultipletSpec patiSalamGroup m.numZ2 := hPS ▸ s
          isPSBidoublet s' || isPS15Bidoublet s'
      | none => false
  else []

/-- Indices of all scalars in `m.scalars` containing an electrically neutral VEV component. -/
def neutralVevScalarIdxs (m : LieModelSpec) : List ℕ :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then (smLeptonSolverIndices m hF hU).2.2 else []
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with
      | some s => match classifySU5Rep (s.reps i0) with | some t => !t.neutralVevTwoYs.isEmpty | none => false
      | none => false
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with
      | some s => match classifySO10Rep (s.reps i0) with | some t => !t.smPreservingVevs.isEmpty | none => false
      | none => false
  else if hPS : m.gauge = patiSalamGroup then
    (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with
      | some s =>
          let s' : ScalarMultipletSpec patiSalamGroup m.numZ2 := hPS ▸ s
          isPSBidoublet s' || isPS15Bidoublet s' || isPSDeltaR s' || isPSChiR s'
      | none => false
  else []

/-- **Tree-Level FCNC Classifier:** `true` iff `≥ 2` distinct Higgs doublets / EW-breaking scalars
couple to the same chiral fermion species pair (violating Glashow–Weinberg natural flavor
conservation; exact `ℤ₂` Type-I/II 2HDM returns `false`, general 2HDM without `ℤ₂` returns `true`). -/
def hasTreeLevelFCNC (m : LieModelSpec) : Bool :=
  let hIdxs := ewHiggsScalarIdxs m
  let hYuks := (compiledSpeciesYukawas m).filter fun t =>
    match scalarRefIdx? t.scalarRef with | some j => hIdxs.contains j | none => false
  hYuks.any fun t =>
    let matchingScalars := (hYuks.filter fun t' => t'.leftIdx == t.leftIdx && t'.rightIdx == t.rightIdx).filterMap
      (fun t' => scalarRefIdx? t'.scalarRef)
    2 ≤ matchingScalars.dedup.length

/-- **Colored-Scalar Proton-Decay Classifier:** `true` iff a colored scalar has both diquark `Q Q`
and leptoquark `Q L` gauge-invariant Yukawa contractions (or a GUT color-triplet Higgs partner in
`SU(5)` / `SO(10)` couples to matter). -/
def hasColoredScalarProtonDecayRisk (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
    let yuks := m.compiledYukawas
    let colScIdxs := (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with | some s => !isTrivialRep (.su 3) (s.reps i3) | none => false
    let isQ (i : ℕ) : Bool := match m.fermions[i]? with | some f => !isTrivialRep (.su 3) (f.reps i3) | none => false
    let isL (i : ℕ) : Bool := match m.fermions[i]? with | some f => isTrivialRep (.su 3) (f.reps i3) | none => false
    colScIdxs.any fun sIdx =>
      let hits (sr : ScalarRef) := sr == .scalar sIdx || sr == .scalarConj sIdx
      yuks.any (fun t => hits t.scalarRef && isQ t.leftIdx && isQ t.rightIdx) &&
      yuks.any (fun t => hits t.scalarRef && ((isQ t.leftIdx && isL t.rightIdx) || (isL t.leftIdx && isQ t.rightIdx)))
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    m.scalars.any fun s => su5ScalarHasEWDoublet (s.reps i0)
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    m.scalars.any fun s => so10ScalarHasEWDoublet (s.reps i0)
  else false

/-- **Colored-Diquark Risk Classifier:** `true` iff an `SU(3) × SU(2) × U(1)^r` model contains
a colored scalar with a gauge-invariant diquark (`Q Q`) Yukawa contraction (subject to LHC dijet
resonance, `ΔF = 2` meson-mixing, and `ΔB = 2` bounds). -/
def hasColoredDiquarkRisk (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
    let yuks := m.compiledYukawas
    let colScIdxs := (List.range m.scalars.length).filter fun j =>
      match m.scalars[j]? with | some s => !isTrivialRep (.su 3) (s.reps i3) | none => false
    let isQ (i : ℕ) : Bool := match m.fermions[i]? with | some f => !isTrivialRep (.su 3) (f.reps i3) | none => false
    colScIdxs.any fun sIdx =>
      let hits (sr : ScalarRef) := sr == .scalar sIdx || sr == .scalarConj sIdx
      yuks.any (fun t => hits t.scalarRef && isQ t.leftIdx && isQ t.rightIdx)
  else false

/-- **SM/`ℤ₆` Scalar Charge-Integrality Classifier:** `true` iff an `SU(3) × SU(2) × U(1)^r` model
contains a scalar multiplet violating the `SM / ℤ₆` congruence `2 t₃ + 3 (2I mod 2) + 6Y ≡ 0 (mod 6)`
(in units of the lepton-doublet hypercharge `q_L`), producing fractionally charged color-singlet
bound states. -/
def hasSMZ6FractionalScalar (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
      let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
      let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
      let lIdxs := (smLeptonSolverIndices m hF hU).1
      let qL : ℤ := match lIdxs.head? with
        | some i => (match m.fermions[i]? with | some f => f.u1Charges u0 | none => 0)
        | none => 0
      if qL == 0 then false
      else
        m.scalars.any fun s =>
          let t3 : ℤ := ((suNormPart 3 (s.reps i3)).sum % 3 : ℕ)
          let twoI : ℤ := ((suDynkinLabels 2 (s.reps i2)).getD 0 0 % 2 : ℕ)
          let qY : ℤ := s.u1Charges u0
          (qL * (2 * t3 + 3 * twoI) - 3 * qY) % (6 * qL) != 0
    else false
  else false

/-- **Tree-Level CLFV Classifier:** `true` iff lepton flavor is violated at tree level by `≥ 2`
scalars coupling to the same charged-lepton species pair, an `SU(2)_L` triplet (or higher
`twoI ≥ 2`) scalar coupling to leptons, a doubly-charged `SU(2)_L`-singlet scalar (`|Y| = 2`)
coupling to right-handed charged leptons (`e^c e^c k⁻⁻`, mediating tree-level `μ → 3e`), or a
coupled vector-like / exotic charged lepton. -/
def hasTreeLevelCLFV (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
      let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
      let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
      let sp := fermionSpeciesGroups m; let yuks := compiledSpeciesYukawas m
      let isColSing (s : ChiralSpecies m.toYukawaSymmetry) : Bool := isTrivialRep (.su 3) (s.reps i3)
      let lSp := (List.range sp.length).filter fun i =>
        match sp[i]? with | some f => isColSing f && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1 | none => false
      let qL : ℚ := match lSp.head? with | some i => (match sp[i]? with | some f => f.u1Charges u0 | none => 0) | none => 0
      let stdL (i : ℕ) : Bool := match sp[i]? with
        | some f => isColSing f && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1 && f.u1Charges u0 == qL | none => false
      let stdE (i : ℕ) : Bool := match sp[i]? with
        | some f => isColSing f && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 0 && f.u1Charges u0 == -(2 * qL) | none => false
      let exoticChargedLep (i : ℕ) : Bool := match sp[i]? with
        | some f => isColSing f && !stdL i && !stdE i &&
            ((suDynkinLabels 2 (f.reps i2)).getD 0 0 != 0 || f.u1Charges u0 != 0)
        | none => false
      let lepYuks := yuks.filter fun t =>
        t.scalarRef != .bare && ((stdL t.leftIdx && stdE t.rightIdx) || (stdE t.leftIdx && stdL t.rightIdx))
      let multiDoubletLep := lepYuks.any fun t =>
        let scs := (lepYuks.filter fun t' => t'.leftIdx == t.leftIdx && t'.rightIdx == t.rightIdx).filterMap
          (fun t' => scalarRefIdx? t'.scalarRef)
        2 ≤ scs.dedup.length
      let tripletLep := yuks.any fun t =>
        match scalarRefIdx? t.scalarRef with
        | none => false
        | some j => match m.scalars[j]? with
            | none => false
            | some s => isTrivialRep (.su 3) (s.reps i3) && decide (2 ≤ (suDynkinLabels 2 (s.reps i2)).getD 0 0) &&
                (stdL t.leftIdx || stdE t.leftIdx) && (stdL t.rightIdx || stdE t.rightIdx)
      let doublyChargedLep := yuks.any fun t =>
        match scalarRefIdx? t.scalarRef with
        | none => false
        | some j => match m.scalars[j]? with
            | none => false
            | some s => isTrivialRep (.su 3) (s.reps i3) && (suDynkinLabels 2 (s.reps i2)).getD 0 0 == 0 &&
                ((s.u1Charges u0 : ℚ) == -(4 * qL) || (s.u1Charges u0 : ℚ) == 4 * qL) &&
                stdE t.leftIdx && stdE t.rightIdx
      let vlLepCoupled := yuks.any fun t =>
        (exoticChargedLep t.leftIdx && (stdL t.rightIdx || stdE t.rightIdx)) ||
        (exoticChargedLep t.rightIdx && (stdL t.leftIdx || stdE t.leftIdx))
      multiDoubletLep || tripletLep || doublyChargedLep || vlLepCoupled
    else false
  else hasTreeLevelFCNC m

/-- **Tree-Level Massless Chiral Fermion Predictor:** counts chiral fermion multiplets in
`m.fermions` that participate in ZERO gauge-invariant bare-mass or neutral-VEV scalar Yukawa
contractions, predicting exact tree-level zero masses. -/
def masslessChiralFermionCount (m : LieModelSpec) : ℕ :=
  let neutSc := neutralVevScalarIdxs m
  let yuks := generalCompiledYukawas m
  let massOps := yuks.filter fun t => match t.scalarRef with
    | .bare => true | .scalar j | .scalarConj j => neutSc.contains j
  ((List.range m.fermions.length).filter fun i =>
    !(massOps.any fun t => t.leftIdx == i || t.rightIdx == i)).length

/-! ## 2. Pati–Salam (`SU(4) × SU(2)_L × SU(2)_R`) Charge Quantization, Mass Relations, & Gate -/

/-- Exact Pati–Salam electric charge formula `Q = T_{3L} + T_{3R} + (B - L) / 2` embedded inside
the semisimple Cartan subalgebra of `SU(4) × SU(2)_L × SU(2)_R` (zero free charge dials). -/
def psElectricCharge (t3L t3R bMinusL : ℚ) : ℚ := t3L + t3R + bMinusL / 2

/-- **Pati–Salam Cartan Charge Quantization & Automatic `ν_R` Theorem:** for the `(4, 2, 1) ⊕ (4̄, 1, 2)`
matter multiplet, `Q = T_{3L} + T_{3R} + (B-L)/2` fixes every quark and lepton charge uniquely with
0 free dials (`q_n = 0`, `q_p + q_e = 0`, `q_ν = 0`) and automatically supplies the neutral
right-handed neutrino `ν^c ∈ (4̄, 1, 2)` with `Q(ν^c) = 0`, `B - L = +1`. -/
theorem patiSalam_charge_quantization_and_nuR :
    let q_uL := psElectricCharge (1 / 2) 0 (1 / 3)
    let q_dL := psElectricCharge (-(1 / 2)) 0 (1 / 3)
    let q_nuL := psElectricCharge (1 / 2) 0 (-1)
    let q_eL := psElectricCharge (-(1 / 2)) 0 (-1)
    let q_uc := psElectricCharge 0 (-(1 / 2)) (-(1 / 3))
    let q_dc := psElectricCharge 0 (1 / 2) (-(1 / 3))
    let q_nuc := psElectricCharge 0 (-(1 / 2)) 1
    let q_ec := psElectricCharge 0 (1 / 2) 1
    q_uL = 2 / 3 ∧ q_dL = -(1 / 3) ∧ q_nuL = 0 ∧ q_eL = -1 ∧
    q_uc = -(2 / 3) ∧ q_dc = 1 / 3 ∧ q_nuc = 0 ∧ q_ec = 1 ∧
    q_uL + 2 * q_dL = 0 ∧ (2 * q_uL + q_dL) + q_eL = 0 ∧ q_nuL = 0 ∧ q_nuc = 0 := by
  decide +kernel

/-- Diagonal `SU(4)` color-lepton VEV matrix `c₁ I₄ + c₁₅ diag(1, 1, 1, -3)` encoding the
`SU(3)_c`-preserving VEVs of a singlet bidoublet `(1, 2, 2)` (`c₁`) and an adjoint bidoublet
`(15, 2, 2)` (`c₁₅`). -/
def psSU4ColorFactor (c₁ c₁₅ : ℂ) (a : Fin 4) : ℂ :=
  c₁ + (if a.1 < 3 then (1 : ℂ) else (-3 : ℂ)) * c₁₅

/-- **Pati–Salam Single-Bidoublet Tree-Level Mass Relations (`M_ν^D = M_u`, `M_e = M_d`) & `(15,2,2)`
Splitting Theorem:** with only a singlet bidoublet `(1, 2, 2)` (`c₁₅ = 0`), the `SU(4)` contraction
acts identically on quark colors `0, 1, 2` and lepton color `3`, forcing `M_ν^D = M_u` and
`M_e = M_d`; turning on a `(15, 2, 2)` VEV (`v₁₅ ≠ 0`) splits leptons from quarks by `-4 v₁₅ Y₁₅`
(the Georgi–Jarlskog `m_e / m_d = -3` limit when `c₁ = 0`). -/
theorem patiSalam_singleBidoublet_mass_relations {N_g : ℕ}
    (Y₁ Y₂ Y₁₅ : Matrix (Fin N_g) (Fin N_g) ℂ) (v₁ v₂ v₁₅ : ℂ) :
    let massUp (a : Fin 4) (s₁₅ : ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ :=
      psSU4ColorFactor v₁ 0 a • Y₁ + psSU4ColorFactor v₂ 0 a • Y₂ + psSU4ColorFactor 0 s₁₅ a • Y₁₅
    let massDown (a : Fin 4) (s₁₅ : ℂ) : Matrix (Fin N_g) (Fin N_g) ℂ :=
      psSU4ColorFactor v₂ 0 a • Y₁ + psSU4ColorFactor v₁ 0 a • Y₂ + psSU4ColorFactor 0 s₁₅ a • Y₁₅
    (∀ qCol : Fin 3, massUp ⟨3, by decide⟩ 0 = massUp ⟨qCol.1, by omega⟩ 0) ∧
    (∀ qCol : Fin 3, massDown ⟨3, by decide⟩ 0 = massDown ⟨qCol.1, by omega⟩ 0) ∧
    (∀ qCol : Fin 3, massDown ⟨3, by decide⟩ v₁₅ - massDown ⟨qCol.1, by omega⟩ v₁₅ = ((-4 : ℂ) * v₁₅) • Y₁₅) := by
  refine ⟨fun qCol => ?_, fun qCol => ?_, fun qCol => ?_⟩
  · simp [psSU4ColorFactor]
  · simp [psSU4ColorFactor]
  · ext i j
    simp only [psSU4ColorFactor, show ¬ (3 < 3) by decide, qCol.2, ↓reduceIte, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add]
    ring

/-- Pure-data Pati–Salam algorithmic translator verdict. -/
structure PatiSalamGateResult where
  chargeNeutrality         : ChargeNeutralityPred
  hasAutomaticNuR          : Bool
  forcesDiracMassRelations : Bool
  hasMajoranaSeesaw        : Bool
  neutrinoStatus           : NeutrinoMassStatus
  protonDecay              : ProcessStatus
  custodialRho             : CustodialRhoPred
  deriving DecidableEq, Repr

/-- Lift a `PatiSalamGateResult` to `GroupTheorySignature`. -/
def PatiSalamGateResult.toGroupTheorySignature (r : PatiSalamGateResult) : GroupTheorySignature :=
  let muS : ProcessStatus := match r.neutrinoStatus with
    | .noMassAtAnyRenormOrder => .forbidden
    | _ => .allowedFreeParams "M_PS / M_R (Pati-Salam & neutrino mass scale)" 1
  ⟨r.chargeNeutrality, r.neutrinoStatus, r.protonDecay, muS, r.custodialRho⟩

/-- **Algorithmic Pati–Salam Translator Gate (`patiSalamGate`):** inspects `SU(4) × SU(2)_L × SU(2)_R`
anomaly cancellation, `(4, 2, 1) + (4̄, 1, 2)` chiral matter, PS-breaking scalars (`(10, 1, 3)` or
`(4, 1, 2)`), and EW bidoublets `(1, 2, 2)` / `(15, 2, 2)` without model-name matching. Sets
`forcesDiracMassRelations := !(hasBidoub && has15Bidoub)` because any number of `(1, 2, 2)`
bidoublets alone still enforces `M_e = M_d` and `M_ν^D = M_u`, while `(15, 2, 2)` alone enforces
`M_e = -3 M_d`; breaking the rigid quark–lepton mass ratios requires both `(1, 2, 2)` and `(15, 2, 2)`. -/
def patiSalamGate (m : LieModelSpec) : Option PatiSalamGateResult :=
  if hPS : m.gauge = patiSalamGroup then
    if !decide (IsReductiveAnomalyFree m.gauge m.fermions) then none
    else
      let i4 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hPS]; decide⟩
      let iL : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hPS]; decide⟩
      let iR : Fin m.gauge.simpleFactors.length := ⟨2, by rw [hPS]; decide⟩
      let hasFL := m.fermions.any fun f =>
        suNormPart 4 (f.reps i4) == suNormPart 4 hwSUFund &&
        (suDynkinLabels 2 (f.reps iL)).getD 0 0 == 1 && (suDynkinLabels 2 (f.reps iR)).getD 0 0 == 0
      let hasFR := m.fermions.any fun f =>
        suNormPart 4 (f.reps i4) == suNormPart 4 (hwSUAntifund 4) &&
        (suDynkinLabels 2 (f.reps iL)).getD 0 0 == 0 && (suDynkinLabels 2 (f.reps iR)).getD 0 0 == 1
      let scs : List (ScalarMultipletSpec patiSalamGroup m.numZ2) := m.scalars.map fun s => hPS ▸ s
      let hasBidoub := scs.any isPSBidoublet
      let has15Bidoub := scs.any isPS15Bidoublet
      let hasDeltaR := scs.any isPSDeltaR
      let hasChiR := scs.any isPSChiR
      if !(hasFL && hasFR && (hasBidoub || has15Bidoub) && (hasDeltaR || hasChiR)) then none
      else
        let nuS : NeutrinoMassStatus := if hasDeltaR then .majoranaAllowed else .diracOnly
        let rho : CustodialRhoPred :=
          if scs.any isPSLeftTriplet then .allowedExtraVevDial "SU(2)_L triplet VEV v_L"
          else .custodialDoubletsOnly
        some ⟨.exactZeroDials, true, !(hasBidoub && has15Bidoub), hasDeltaR, nuS, .forbidden, rho⟩
  else none

/-! ## 3. Extended Algorithmic Translator (`translateGeneralLieModel`) & Signature Invariance -/

/-- Complete algorithmic prediction & Lagrangian-budget signature of a translated `LieModelSpec`. -/
structure GeneralSignature where
  base                     : GroupTheorySignature
  testedDials              : ℕ
  extraFreeParams          : ℕ
  treeLevelFCNC            : Bool
  treeLevelCLFV            : Bool
  coloredScalarProtonDecay : Bool
  coloredDiquarkRisk       : Bool
  smZ6FractionalScalar     : Bool
  masslessFermionCount     : ℕ
  isPatiSalam              : Bool
  forcesPSMassRelations    : Bool
  budget                   : LagrangianBudget
  deriving DecidableEq, Repr

/-- Outcome of running the general algorithmic translator `translateGeneralLieModel`. -/
inductive GeneralTranslationOutcome where
  | cannotScore (reason : String) (budget : LagrangianBudget)
  | translated (sig : GeneralSignature)
  deriving DecidableEq, Repr

def GeneralTranslationOutcome.isTranslated : GeneralTranslationOutcome → Bool
  | .cannotScore _ _ => false | .translated _ => true

def GeneralTranslationOutcome.signature? : GeneralTranslationOutcome → Option GeneralSignature
  | .cannotScore _ _ => none | .translated s => some s

def GeneralTranslationOutcome.budget : GeneralTranslationOutcome → LagrangianBudget
  | .cannotScore _ b => b | .translated s => s.budget

def GeneralTranslationOutcome.toBaseOutcome : GeneralTranslationOutcome → TranslationOutcome
  | .cannotScore r _ => .cannotScore r
  | .translated s => .translated s.base s.testedDials s.extraFreeParams

def GeneralTranslationOutcome.toTranslatorVerdict (o : GeneralTranslationOutcome) : TranslatorVerdict :=
  o.toBaseOutcome.toTranslatorVerdict

def GeneralTranslationOutcome.forcesPSMassRelations : GeneralTranslationOutcome → Bool
  | .cannotScore _ _ => false | .translated s => s.forcesPSMassRelations

/-- **Extended Algorithmic General Translator:** preserves every `translateLieModel` verdict,
adds Pati–Salam (`SU(4) × SU(2)_L × SU(2)_R`), and enriches every model with its compiled
`LagrangianBudget`, tree-level FCNC/CLFV/proton-decay/diquark/`SM/ℤ₆` flags, and massless-fermion count. -/
def translateGeneralLieModel (m : LieModelSpec) : GeneralTranslationOutcome :=
  let budget := compileLagrangianBudget m
  let fcnc := hasTreeLevelFCNC m
  let clfv := hasTreeLevelCLFV m
  let colP := hasColoredScalarProtonDecayRisk m
  let colD := hasColoredDiquarkRisk m
  let z6Fr := hasSMZ6FractionalScalar m
  let mless := masslessChiralFermionCount m
  match translateLieModel m with
  | .translated baseSig td ef =>
      .translated ⟨baseSig, td, ef, fcnc, clfv, colP, colD, z6Fr, mless, false, false, budget⟩
  | .cannotScore reason =>
      match patiSalamGate m with
      | some ps =>
          let baseSig := ps.toGroupTheorySignature
          .translated ⟨baseSig, baseSig.chargeNeutrality.directDials, baseSig.extraFreeParamCount,
            fcnc, clfv, colP, colD, z6Fr, mless, true, ps.forcesDiracMassRelations, budget⟩
      | none => .cannotScore reason budget

/-- **Universal Compatibility Theorem:** on EVERY `LieModelSpec` scored by `translateLieModel`,
`translateGeneralLieModel` agrees identically on the base `TranslationOutcome` and `TranslatorVerdict`. -/
theorem translateGeneralLieModel_agrees_with_translateLieModel (m : LieModelSpec)
    {sig : GroupTheorySignature} {td ef : ℕ} (h : translateLieModel m = .translated sig td ef) :
    (translateGeneralLieModel m).toBaseOutcome = translateLieModel m ∧
    (translateGeneralLieModel m).toTranslatorVerdict = directGroupTheoryVerdict m := by
  unfold translateGeneralLieModel GeneralTranslationOutcome.toTranslatorVerdict directGroupTheoryVerdict
  rw [h]; exact ⟨rfl, rfl⟩

/-- **Signature-Invariance Theorem:** any two models sharing the same `GeneralSignature` receive
identical `GeneralTranslationOutcome`, `TranslatorVerdict`, and compiled non-`θ` parameter counts. -/
theorem generalTranslator_signature_invariant (m₁ m₂ : LieModelSpec) (s : GeneralSignature)
    (h₁ : (translateGeneralLieModel m₁).signature? = some s)
    (h₂ : (translateGeneralLieModel m₂).signature? = some s) :
    translateGeneralLieModel m₁ = translateGeneralLieModel m₂ ∧
    (translateGeneralLieModel m₁).toTranslatorVerdict = (translateGeneralLieModel m₂).toTranslatorVerdict ∧
    (translateGeneralLieModel m₁).budget.totalNonThetaParams = (translateGeneralLieModel m₂).budget.totalNonThetaParams := by
  cases ho1 : translateGeneralLieModel m₁ with
  | cannotScore _ _ => simp [ho1, GeneralTranslationOutcome.signature?] at h₁
  | translated s₁ =>
    cases ho2 : translateGeneralLieModel m₂ with
    | cannotScore _ _ => simp [ho2, GeneralTranslationOutcome.signature?] at h₂
    | translated s₂ =>
      simp only [ho1, ho2, GeneralTranslationOutcome.signature?, Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂; exact ⟨rfl, rfl, rfl⟩

/-- Signature-grouping equivalence for `translateGeneralLieModel` over any `BoundedLieMenu`. -/
theorem groupBySignature_generalTranslator_equivalence (menu : BoundedLieMenu) :
    let groups := groupBySignature translateGeneralLieModel menu.models
    (∀ p ∈ groups, p.2 ≠ [] ∧ ∀ m ∈ p.2, translateGeneralLieModel m = p.1) ∧
    (groups.map Prod.fst).Nodup ∧
    (∀ m, m ∈ menu.models ↔ ∃ grp, (translateGeneralLieModel m, grp) ∈ groups ∧ m ∈ grp) ∧
    (groups.map fun p => p.2.length).sum = menu.models.length :=
  groupBySignature_sound_and_complete translateGeneralLieModel menu.models

/-! ## 4. Concrete Benchmark Models and Kernel-Verified Sanity Suite -/

private def sm1Higgs : List (ScalarMultipletSpec smGroup 0) :=
  [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]

/-- 3-generation Standard Model (`15` chiral multiplets, `1` Higgs doublet). -/
def sm3GenTranslatorModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ attachSM smHypercharge ++ attachSM smHypercharge, [], sm1Higgs⟩

/-- 3-generation SM + 3 right-handed neutrinos (Type-I seesaw). -/
def sm3GenNuRModel : LieModelSpec :=
  let gen1 := attachSM smHypercharge ++ [⟨![hwTrivial, hwTrivial], ![0]⟩]
  ⟨smGroup, 0, gen1 ++ gen1 ++ gen1, [], sm1Higgs⟩

/-- 3-generation General 2HDM (no `ℤ₂` natural flavor conservation symmetry). -/
def sm3GenGeneral2HDMModel : LieModelSpec :=
  ⟨smGroup, 0, sm3GenTranslatorModel.fermions, [], sm1Higgs ++ sm1Higgs⟩

private def sm1GenZ2Parities (zD zE : Bool) : List (List Bool) :=
  [[false], [false], [zD], [false], [zE]]

private def twoHDMZ2ScalarSpecs : List (ScalarMultipletSpec smGroup 1) :=
  [⟨false, ![hwTrivial, hwSUFund], ![3], ![true]⟩, ⟨false, ![hwTrivial, hwSUFund], ![3], ![false]⟩]

/-- 3-generation Type-I `ℤ₂`-2HDM (`H₂` even couples to all fermions; `H₁` odd decoupled). -/
def sm3GenTypeI2HDMModel : LieModelSpec :=
  let z1 := sm1GenZ2Parities false false
  ⟨smGroup, 1, sm3GenTranslatorModel.fermions, z1 ++ z1 ++ z1, twoHDMZ2ScalarSpecs⟩

/-- 3-generation Type-II `ℤ₂`-2HDM (`H₂` even couples to `u^c`; `H₁` odd couples to `d^c, e^c`). -/
def sm3GenTypeII2HDMModel : LieModelSpec :=
  let z1 := sm1GenZ2Parities true true
  ⟨smGroup, 1, sm3GenTranslatorModel.fermions, z1 ++ z1 ++ z1, twoHDMZ2ScalarSpecs⟩

/-- 3-generation Pati–Salam `SU(4) × SU(2)_L × SU(2)_R` with single complex bidoublet `(1, 2, 2)`
and PS-breaking right-handed doublet `χ_R ~ (4, 1, 2)`. -/
def patiSalam3GenModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, patiSalamSpec ++ patiSalamSpec ++ patiSalamSpec, [],
   [⟨false, ![hwTrivial, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩,
    ⟨false, ![hwSUFund, hwTrivial, hwSUFund], Fin.elim0, Fin.elim0⟩]⟩

/-- 3-generation Pati–Salam with `Δ_R ~ (10, 1, 3)` (Type-I Majorana seesaw for `ν_R`). -/
def patiSalam3GenDeltaRModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, patiSalamSpec ++ patiSalamSpec ++ patiSalamSpec, [],
   [⟨false, ![hwTrivial, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩,
    ⟨false, ![hwSUSym2, hwTrivial, hwSUSym2], Fin.elim0, Fin.elim0⟩]⟩

/-- 1-generation SM + chiral anomaly-free decoupled dark `U(1)_D` sterile fermions
(`1 + 5 - 7 - 8 + 9 = 0`, `1³ + 5³ - 7³ - 8³ + 9³ = 0`, zero bare masses, zero Higgs Yukawas). -/
def smDecoupledSterileModel : LieModelSpec :=
  let smF : List (ChiralMultiplet smBmLGroup) :=
    [⟨![hwSUFund, hwSUFund], ![1, 0]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![-4, 0]⟩,
     ⟨![hwSUAntifund 3, hwTrivial], ![2, 0]⟩, ⟨![hwTrivial, hwSUFund], ![-3, 0]⟩,
     ⟨![hwTrivial, hwTrivial], ![6, 0]⟩]
  let darkF : List (ChiralMultiplet smBmLGroup) :=
    ([1, 5, -7, -8, 9] : List ℤ).map fun qD => ⟨![hwTrivial, hwTrivial], ![0, qD]⟩
  ⟨smBmLGroup, 0, smF ++ darkF, [], [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩]⟩

/-- 1-generation SM + colored scalar `S₁ ~ (3̄, 1, +1/3)` carrying BOTH diquark (`QQ S₁†`, `u^c d^c S₁`)
and leptoquark (`QL S₁`, `u^c e^c S₁†`) gauge-invariant Yukawa contractions. -/
def smColoredTripletScalarModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [],
   sm1Higgs ++ [⟨false, ![hwSUAntifund 3, hwTrivial], ![2], Fin.elim0⟩]⟩

/-- 1-generation SM + `ℤ₂`-protected leptoquark `S₁ ~ (3̄, 1, +1/3)` (`L, e^c, S₁` odd, quarks & `H`
even: allows `QL S₁` while forbidding diquark `QQ S₁†` and `u^c d^c S₁`, preventing tree-level proton decay). -/
def smZ2ProtectedLeptoquarkModel : LieModelSpec :=
  ⟨smGroup, 1, attachSM smHypercharge, [[false], [false], [false], [true], [true]],
   [⟨false, ![hwTrivial, hwSUFund], ![3], ![false]⟩,
    ⟨false, ![hwSUAntifund 3, hwTrivial], ![2], ![true]⟩]⟩

/-- 3-generation Pati–Salam with both `(1, 2, 2)` and `(15, 2, 2)` bidoublets plus `Δ_R ~ (10, 1, 3)`
(splits `M_e ≠ M_d` and `M_ν^D ≠ M_u`, clearing `forcesDiracMassRelations`). -/
def patiSalam3GenTwoBidoubletModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, patiSalamSpec ++ patiSalamSpec ++ patiSalamSpec, [],
   [⟨false, ![hwTrivial, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩,
    ⟨false, ![hwSUAdjoint 4, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩,
    ⟨false, ![hwSUSym2, hwTrivial, hwSUSym2], Fin.elim0, Fin.elim0⟩]⟩

/-- 1-generation SM + color-sextet diquark `(6, 1, -2/3)` (`SM/ℤ₆`-clean, `d^c d^c` diquark Yukawa). -/
def smColoredDiquark6Model : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [],
   sm1Higgs ++ [⟨false, ![hwSUSym2, hwTrivial], ![-4], Fin.elim0⟩]⟩

/-- 1-generation SM + fractionally charged color-sextet scalar `(6, 1, +2/3)` (`SM/ℤ₆` violation). -/
def smFractionalSextetDecoyModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [],
   sm1Higgs ++ [⟨false, ![hwSUSym2, hwTrivial], ![4], Fin.elim0⟩]⟩

/-- 3-generation SM + Zee–Babu charged scalars `h⁺(1, 1, +1) + k⁺⁺(1, 1, +2)` (tree-level `μ → 3e` CLFV via `e^c e^c k⁻⁻`). -/
def sm3GenZeeBabuCLFVModel : LieModelSpec :=
  ⟨smGroup, 0, sm3GenTranslatorModel.fermions, [],
   sm1Higgs ++ [⟨false, ![hwTrivial, hwTrivial], ![6], Fin.elim0⟩,
                ⟨false, ![hwTrivial, hwTrivial], ![12], Fin.elim0⟩]⟩

/-- 1-generation SM + vector-like lepton doublet pair `(1, 2, -1/2) ⊕ (1, 2, +1/2)`. -/
def smVectorLikeLeptonModel : LieModelSpec :=
  ⟨smGroup, 0,
   attachSM smHypercharge ++ [⟨![hwTrivial, hwSUFund], ![-3]⟩, ⟨![hwTrivial, hwSUFund], ![3]⟩],
   [], sm1Higgs⟩

/-- **Kernel-Verified General Translator Benchmark & Sanity Suite:**
1. Exact 1-gen (`8`) and 3-gen (`18`) SM non-`θ` continuous physical parameters (`3 + 2 + 13 = 18`,
   with `flavorSymmetry = 45`, `unbrokenGlobalStab = 4`, `masslessChiralFermionCount = 0`), plus
   3-gen Type-I seesaw (`36 = 3 + 2 + 31`).
2. General 2HDM without `ℤ₂` (`hasTreeLevelFCNC = true`, `hasTreeLevelCLFV = true`, `physScalarParams = 11`)
   vs. Type-I & Type-II `ℤ₂`-2HDM (`hasTreeLevelFCNC = false`, `hasTreeLevelCLFV = false`, `physScalarParams = 7`).
3. 3-gen Pati–Salam (`IsReductiveAnomalyFree`, `patiSalamGate` with `.exactZeroDials`, automatic `ν_R`,
   `forcesDiracMassRelations = true`, `masslessChiralFermionCount = 0`, translated by `translateGeneralLieModel`;
   and `Δ_R ~ (10, 1, 3)` activates `.majoranaAllowed`).
4. Anomaly-free SM + decoupled sterile fermions (`masslessChiralFermionCount = 5 ≥ 1`, `hasTreeLevelCLFV = false`).
5. Colored scalar `S₁ ~ (3̄, 1, +1/3)` (`hasColoredScalarProtonDecayRisk = true`) vs. `ℤ₂`-protected
   leptoquark (`hasColoredScalarProtonDecayRisk = false`), and vector-like lepton (`hasTreeLevelCLFV = true`). -/
theorem generalModelTranslator_benchmark_suite :
    (let b1 := compileLagrangianBudget sm1GenModel
     let b3 := compileLagrangianBudget sm3GenTranslatorModel
     let b3R := compileLagrangianBudget sm3GenNuRModel
     b1.totalNonThetaParams = 8 ∧ b1.flavorSymmetry = 5 ∧ b1.unbrokenGlobalStab = 2 ∧
     b3.gaugeCouplings = 3 ∧ b3.thetaAngles = 2 ∧ b3.physScalarParams = 2 ∧
     b3.rawYukawaCouplings = 54 ∧ b3.flavorSymmetry = 45 ∧ b3.unbrokenGlobalStab = 4 ∧
     b3.physYukawaParams = 13 ∧ b3.totalNonThetaParams = 18 ∧
     b3R.totalNonThetaParams = 36 ∧ b3R.physYukawaParams = 31 ∧
     masslessChiralFermionCount sm1GenModel = 0 ∧ masslessChiralFermionCount sm3GenTranslatorModel = 0) ∧
    (hasTreeLevelFCNC smGeneral2HDMModel = true ∧ hasTreeLevelFCNC sm3GenGeneral2HDMModel = true ∧
     hasTreeLevelCLFV sm3GenGeneral2HDMModel = true ∧
     (compileLagrangianBudget sm3GenGeneral2HDMModel).physScalarParams = 11 ∧
     hasTreeLevelFCNC sm3GenTypeI2HDMModel = false ∧ hasTreeLevelCLFV sm3GenTypeI2HDMModel = false ∧
     (compileLagrangianBudget sm3GenTypeI2HDMModel).physScalarParams = 7 ∧
     (compileLagrangianBudget sm3GenTypeI2HDMModel).physYukawaParams = 13 ∧
     hasTreeLevelFCNC sm3GenTypeII2HDMModel = false ∧ hasTreeLevelCLFV sm3GenTypeII2HDMModel = false ∧
     (compileLagrangianBudget sm3GenTypeII2HDMModel).physScalarParams = 7) ∧
    (IsReductiveAnomalyFree patiSalam3GenModel.gauge patiSalam3GenModel.fermions ∧
     patiSalamGate patiSalam3GenModel = some ⟨.exactZeroDials, true, true, false, .diracOnly, .forbidden, .custodialDoubletsOnly⟩ ∧
     patiSalamGate patiSalam3GenDeltaRModel = some ⟨.exactZeroDials, true, true, true, .majoranaAllowed, .forbidden, .custodialDoubletsOnly⟩ ∧
     patiSalamGate patiSalam3GenTwoBidoubletModel = some ⟨.exactZeroDials, true, false, true, .majoranaAllowed, .forbidden, .custodialDoubletsOnly⟩ ∧
     (translateGeneralLieModel patiSalam3GenModel).isTranslated = true ∧
     (translateLieModel patiSalam3GenModel).isTranslated = false ∧
     masslessChiralFermionCount patiSalam3GenModel = 0) ∧
    (IsReductiveAnomalyFree smDecoupledSterileModel.gauge smDecoupledSterileModel.fermions ∧
     masslessChiralFermionCount smDecoupledSterileModel = 5 ∧
     1 ≤ masslessChiralFermionCount smDecoupledSterileModel ∧
     hasTreeLevelCLFV smDecoupledSterileModel = false) ∧
    (IsReductiveAnomalyFree smColoredTripletScalarModel.gauge smColoredTripletScalarModel.fermions ∧
     hasColoredScalarProtonDecayRisk smColoredTripletScalarModel = true ∧
     hasColoredDiquarkRisk smColoredTripletScalarModel = true ∧
     hasSMZ6FractionalScalar smColoredTripletScalarModel = false ∧
     hasColoredScalarProtonDecayRisk smZ2ProtectedLeptoquarkModel = false ∧
     hasColoredDiquarkRisk smZ2ProtectedLeptoquarkModel = false ∧
     hasColoredScalarProtonDecayRisk smColoredDiquark6Model = false ∧
     hasColoredDiquarkRisk smColoredDiquark6Model = true ∧
     hasSMZ6FractionalScalar smColoredDiquark6Model = false ∧
     hasSMZ6FractionalScalar smFractionalSextetDecoyModel = true ∧
     hasColoredScalarProtonDecayRisk sm1GenModel = false ∧
     hasColoredDiquarkRisk sm1GenModel = false ∧
     hasSMZ6FractionalScalar sm1GenModel = false ∧
     IsReductiveAnomalyFree smVectorLikeLeptonModel.gauge smVectorLikeLeptonModel.fermions ∧
     hasTreeLevelCLFV smVectorLikeLeptonModel = true ∧
     hasTreeLevelCLFV smTripletHiggsModel = true ∧
     hasTreeLevelCLFV smTypeIIISeesawModel = true ∧
     hasTreeLevelCLFV sm3GenZeeBabuCLFVModel = true ∧
     hasTreeLevelCLFV sm1GenChargedSingletTest = false ∧
     hasTreeLevelCLFV sm1GenModel = false) := by
  decide +kernel

end EverythingIsALie.Foundations.Translators