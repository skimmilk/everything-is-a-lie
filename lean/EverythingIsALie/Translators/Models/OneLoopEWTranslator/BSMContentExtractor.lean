/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.MultiGroupOccamMenu

/-!
# Algorithmic BSM Electroweak & Color Multiplet Extractor

Algorithmically extracts all Beyond-the-Standard-Model (BSM) fermion and scalar multiplets from any
`LieModelSpec` with gauge group `smGroup = SU(3) × SU(2) × U(1)_Y` relative to the three-generation
Standard Model (`sm3GenFermions`, `smHiggs`), without model-name matching:

1. **Exact Representation Invariants (`BSMFermionMultiplet`, `BSMScalarMultiplet`):**
   computes `(dimSU3, dynkinSU3, twoI, sixY, yNorm, sumQ2)` directly from each multiplet's
   `HighestWeight` and `u1Charges` (`repDim`, `repDynkinIndex`, `suDynkinLabels`), distinguishing
   real vs. complex scalar degrees of freedom (`effDynkinSU3`, `effSumQ2`), custodial symmetry
   (`isCustodialEWScalar`), electric-charge neutrality (`canHaveVev`), and vector-like conjugate
   pairing (`isVectorLikePaired`).
2. **Decoupling Classification & Continuous Parameter Budget (`DecouplingStatus`,
   `BSMLoopDialBudget`):**
   explicitly records free BSM masses, VEVs/splittings, and Higgs-portal/Yukawa couplings induced
   by every extra multiplet (`totalBSMLoopDials`) together with the effective output-side dial count
   on `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)` (`effectiveEWOutputDials`), and classifies each spectrum as
   `.smOnly`, `.noEWSB`, `.decoupling`, or `.nonDecoupling`.
3. **Group-Theory Loop-Coupling Ratio & Chiral 4th-Generation Benchmark (`sm4GenChiralModel`):**
   computes the exact heavy-scalar correlation ratio `(N_c ∑ Q²) / T(r₃)` (`2/3` for leptoquark
   `S₁(3̄,1,1/3)`, `16/15` for diquark `S₆(6,1,-2/3)`) and verifies all representative spectra
   in `sm3ExtendedModels` alongside the anomaly-free non-decoupling benchmark `sm4GenChiralModel`.
-/

open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie

namespace EverythingIsALie.Translators.OneLoopEW
open EverythingIsALie.Translators
open EverythingIsALie.Occam
open SymmetryPhysics.Gauge.RG

/-! ## 1. Pure-Data BSM Multiplet and Parameter-Budget Structures -/

/-- Pure-data electroweak/color descriptor for a single BSM chiral fermion multiplet on `smGroup`
(hypercharge normalized by `Y = sixY / 6`, so `Q = T₃ + Y`). -/
structure BSMFermionMultiplet where
  dimSU3 : ℚ
  dynkinSU3 : ℚ
  twoI : ℕ
  sixY : ℤ
  yNorm : ℚ
  sumQ2 : ℚ
  isSterile : Bool
  isVectorLikePaired : Bool
  deriving DecidableEq, Repr

/-- Pure-data electroweak/color descriptor for a single BSM scalar multiplet on `smGroup`.
Real scalars carry half the complex loop multiplicity (`effDynkinSU3`, `effSumQ2`). -/
structure BSMScalarMultiplet where
  isReal : Bool
  dimSU3 : ℚ
  dynkinSU3 : ℚ
  twoI : ℕ
  sixY : ℤ
  yNorm : ℚ
  sumQ2 : ℚ
  effDynkinSU3 : ℚ
  effSumQ2 : ℚ
  isCustodial : Bool
  canHaveVev : Bool
  deriving DecidableEq, Repr

/-- Decoupling classification of an `smGroup` model's electroweak/color BSM spectrum. -/
inductive DecouplingStatus where
  | smOnly
  | noEWSB
  | decoupling
  | nonDecoupling
  deriving DecidableEq, Repr

/-- Pure-data continuous BSM parameter budget induced by the extracted BSM multiplets.
When a non-custodial scalar multiplet with an electrically neutral component (`Δ₀` or `Δ₁`) is
present, its free tree-level VEV `v_T` breaks custodial `ρ_tree = 1` and introduces an extra
electroweak renormalization input (`ewRenormExtraInputs`) at 1-loop beyond the three SM EW
inputs `(α, G_F, M_Z)`. -/
structure BSMLoopDialBudget where
  bsmMassDials : ℕ
  bsmVevOrSplitDials : ℕ
  ewRenormExtraInputs : ℕ
  bsmPortalOrYukawaDials : ℕ
  totalBSMLoopDials : ℕ
  effectiveEWOutputDials : ℕ
  deriving DecidableEq, Repr

/-- Pure-data BSM electroweak/color content extracted algorithmically from a `LieModelSpec`. -/
structure BSMEWContent where
  hasSMHiggs : Bool
  higgsCount : ℕ
  sterileNuCount : ℕ
  vlFermionPairCount : ℕ
  unpairedChiralCount : ℕ
  extraFermions : List BSMFermionMultiplet
  extraScalars : List BSMScalarMultiplet
  decouplingStatus : DecouplingStatus
  dialBudget : BSMLoopDialBudget
  coloredScalarGammaToGRatio : Option ℚ
  deriving DecidableEq, Repr

/-! ## 2. Exact Group-Theory Invariants and Multiset Subtraction Helpers -/

/-- Exact electric-charge-squared sum `∑_{m = -I}^I (m + Y)² = (2I + 1)(I(I+1)/3 + Y²)`
over an `SU(2)_L` multiplet of isospin `I = twoI / 2` and hypercharge `Y`. -/
def sumQ2OfTwoI (twoI : ℕ) (yNorm : ℚ) : ℚ :=
  ((twoI + 1 : ℕ) : ℚ) * (((twoI * (twoI + 2) : ℕ) : ℚ) / 12 + yNorm ^ 2)

/-- Exact check that a color-singlet `SU(2)_L × U(1)_Y` multiplet contains an electrically
neutral component `Q = T₃ + sixY / 6 = 0`. -/
def hasColorSingletNeutralComponent (dimSU3 : ℚ) (twoI : ℕ) (sixY : ℤ) : Bool :=
  (dimSU3 == 1) &&
    (List.range (twoI + 1)).any fun k => (2 * (k : ℤ) - (twoI : ℤ)) * 3 + sixY == 0

/-- Erase the first occurrence of `x` from a list. -/
def listEraseFirst {α : Type} [BEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x == y then ys else y :: listEraseFirst x ys

/-- Multiset subtraction `full \ base`, removing one matching element for each entry in `base`. -/
def multisetSub {α : Type} [BEq α] (base full : List α) : List α :=
  base.foldl (fun acc b => listEraseFirst b acc) full

/-- Canonical raw tuple representation of an `smGroup` fermion multiplet `(r₃, r₂, 6Y)`. -/
private abbrev RawSMFermion := HighestWeight × HighestWeight × ℤ

/-- Canonical raw tuple representation of an `smGroup` scalar multiplet `(isReal, r₃, r₂, 6Y)`. -/
private abbrev RawSMScalar := Bool × HighestWeight × HighestWeight × ℤ

private def rawSMFermion (f : ChiralMultiplet smGroup) : RawSMFermion :=
  (f.reps 0, f.reps 1, f.u1Charges 0)

private def rawSMScalar {numZ2 : ℕ} (s : ScalarMultipletSpec smGroup numZ2) : RawSMScalar :=
  (s.isReal, s.reps 0, s.reps 1, s.u1Charges 0)

private def isRawSterile (f : RawSMFermion) : Bool :=
  let (r3, r2, qY) := f
  (suNormPart 3 r3 == List.replicate 3 0) && ((suDynkinLabels 2 r2).getD 0 0 == 0) && (qY == 0)

/-- Exact conjugate-representation test on `smGroup = SU(3) × SU(2) × U(1)_Y`:
`SU(3)` conjugates via Dynkin-label reversal (`suConjPart 3`), `SU(2)` is self-conjugate,
and `U(1)_Y` negates hypercharge. -/
def isConjugateRawSMFermion (a b : RawSMFermion) : Bool :=
  let (r3a, r2a, qYa) := a
  let (r3b, r2b, qYb) := b
  (suConjPart 3 r3a == suNormPart 3 r3b) &&
    ((suDynkinLabels 2 r2a).getD 0 0 == (suDynkinLabels 2 r2b).getD 0 0) &&
    (qYa + qYb == 0)

/-- Find and remove the first conjugate partner of `x` in `xs`. -/
private def popConjugate (x : RawSMFermion) : List RawSMFermion → Option (RawSMFermion × List RawSMFermion)
  | [] => none
  | y :: ys =>
      if isConjugateRawSMFermion x y then some (y, ys)
      else match popConjugate x ys with
        | none => none
        | some (hit, rest) => some (hit, y :: rest)

/-- Build a `BSMFermionMultiplet` descriptor from raw `smGroup` quantum numbers. -/
def buildBSMFermion (f : RawSMFermion) (isVL : Bool) : BSMFermionMultiplet :=
  let (r3, r2, qY) := f
  let dim3 := repDim (.su 3) r3
  let t3 := repDynkinIndex (.su 3) r3
  let twoI := (suDynkinLabels 2 r2).getD 0 0
  let yQ : ℚ := (qY : ℚ) / 6
  { dimSU3 := dim3
    dynkinSU3 := t3
    twoI := twoI
    sixY := qY
    yNorm := yQ
    sumQ2 := sumQ2OfTwoI twoI yQ
    isSterile := isRawSterile f
    isVectorLikePaired := isVL }

/-- Greedily partition non-sterile BSM chiral fermions into vector-like conjugate pairs
and unpaired chiral states. Structural recursion with fuel guarantees totality. -/
private def pairVectorLikeAux :
    ℕ → List RawSMFermion → (ℕ × ℕ × List BSMFermionMultiplet)
  | 0, rem => (0, rem.length, rem.map fun x => buildBSMFermion x false)
  | _ + 1, [] => (0, 0, [])
  | n + 1, x :: xs =>
      if isRawSterile x then
        let (p, u, rest) := pairVectorLikeAux n xs
        (p, u, buildBSMFermion x false :: rest)
      else
        match popConjugate x xs with
        | some (partner, rem) =>
            let (p, u, rest) := pairVectorLikeAux n rem
            (p + 1, u, buildBSMFermion x true :: buildBSMFermion partner true :: rest)
        | none =>
            let (p, u, rest) := pairVectorLikeAux n xs
            (p, u + 1, buildBSMFermion x false :: rest)

/-- Build a `BSMScalarMultiplet` descriptor from raw `smGroup` quantum numbers. -/
def buildBSMScalar (s : RawSMScalar) : BSMScalarMultiplet :=
  let (isR, r3, r2, qY) := s
  let dim3 := repDim (.su 3) r3
  let t3 := repDynkinIndex (.su 3) r3
  let twoI := (suDynkinLabels 2 r2).getD 0 0
  let yQ : ℚ := (qY : ℚ) / 6
  let q2 := sumQ2OfTwoI twoI yQ
  { isReal := isR
    dimSU3 := dim3
    dynkinSU3 := t3
    twoI := twoI
    sixY := qY
    yNorm := yQ
    sumQ2 := q2
    effDynkinSU3 := if isR then t3 / 2 else t3
    effSumQ2 := if isR then q2 / 2 else q2
    isCustodial := isCustodialEWScalar (-3) isR twoI qY
    canHaveVev := hasColorSingletNeutralComponent dim3 twoI qY }

/-- Compute the continuous BSM parameter budget from extracted multiplets.
- Every BSM multiplet's Lagrangian parameters (masses, VEVs/splittings, portals/Yukawas) are counted
  explicitly in `totalBSMLoopDials`.
- `effectiveEWOutputDials` counts the independent continuous combinations entering the 6-observable
  EW/Higgs output vector `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)`:
  * Sterile `ν_R` contributes `0` EW/Higgs output dials (`2` Lagrangian dials per `ν_R`).
  * Extra custodial Higgs doublet (`2HDM`) activates `2` mixing dials `(cos(β-α), tan β)` on `(κ_V, κ_F)`.
  * Non-custodial neutral-component scalar (`Δ₀, Δ₁`) activates `1` VEV dial (`ΔT`) + `1` portal dial (`κ_γ`).
  * Pure colorless charged scalars (`h⁺, k⁺⁺`) activate at most `1` output direction (`κ_γ`), even when
    multiple colorless charged scalars are present (Zee–Babu collapses 4 Lagrangian inputs to 1 output dial).
  * Colored scalar portals (`S₁, S₆`) activate `1` dial each on `(κ_g, κ_γ)` (capped at 2 on that 2D plane).
  * Vector-like fermion doublet pairs `(M, y_H)` activate `2` dials on `(ΔS, ΔT)`.
  * Unpaired chiral BSM quarks/leptons activate free-mass dials on `(ΔS, ΔT)` while keeping `κ_g` non-decoupling. -/
def computeBSMLoopDialBudget (sterileCount vlPairs unpairedChiral : ℕ)
    (extraScalars : List BSMScalarMultiplet) : BSMLoopDialBudget :=
  let extraHiggsCount :=
    (extraScalars.filter fun s => s.isCustodial && s.canHaveVev && s.twoI == 1).length
  let nonCustVevCount :=
    (extraScalars.filter fun s => !s.isCustodial && s.canHaveVev).length
  let coloredScalars := extraScalars.filter fun s => s.effDynkinSU3 != 0
  let colorlessChargedNonHiggs :=
    extraScalars.filter fun s =>
      !(s.isCustodial && s.canHaveVev && s.twoI == 1) && s.effDynkinSU3 == 0 && s.effSumQ2 != 0
  let bsmMassDials := sterileCount + vlPairs + unpairedChiral + extraScalars.length
  let bsmVevOrSplitDials := extraHiggsCount + nonCustVevCount
  let ewRenormExtra := if 0 < nonCustVevCount then 1 else 0
  let bsmPortalOrYukawaDials := sterileCount + vlPairs + extraScalars.length
  let totalLag := bsmMassDials + bsmVevOrSplitDials + ewRenormExtra + bsmPortalOrYukawaDials
  -- Effective independent directions in the 6D observable space `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)`
  let stDials :=
    min 2 (2 * vlPairs + (if unpairedChiral > 0 then 2 else 0) + (if nonCustVevCount > 0 then 1 else 0))
  let vfDials := if extraHiggsCount > 0 then 2 else 0
  let gGammaDials :=
    min 2 (coloredScalars.length + (if colorlessChargedNonHiggs.isEmpty then 0 else 1))
  let effOut := min 6 (stDials + vfDials + gGammaDials)
  { bsmMassDials := bsmMassDials
    bsmVevOrSplitDials := bsmVevOrSplitDials
    ewRenormExtraInputs := ewRenormExtra
    bsmPortalOrYukawaDials := bsmPortalOrYukawaDials
    totalBSMLoopDials := totalLag
    effectiveEWOutputDials := effOut }

/-- Exact group-theory loop-coupling correlation ratio `(N_c · effSumQ2) / effDynkinSU3` when the
model contains colored BSM scalars with nonzero `SU(3)` Dynkin index (for a single colored scalar
multiplet this fixes `Δκ_γ / Δκ_g` independently of `(m_S, λ_{HS})`). -/
def computeColoredGammaToGRatio (extraScalars : List BSMScalarMultiplet) : Option ℚ :=
  let colored := extraScalars.filter fun s => s.effDynkinSU3 != 0
  match colored with
  | [s] => some ((s.dimSU3 * s.effSumQ2) / s.effDynkinSU3)
  | _ => none

/-! ## 3. Algorithmic Extractor on Arbitrary `LieModelSpec` -/

/-- Extract all BSM electroweak/color multiplets, decoupling status, continuous dial budget, and
group-theory `Δκ_γ / Δκ_g` ratio from any `LieModelSpec` on `smGroup`. Returns `none` for models
whose gauge group is not `smGroup`. -/
def extractBSMEWContent (m : LieModelSpec) : Option BSMEWContent :=
  if h : m.gauge = smGroup then
    let smRawFermions : List RawSMFermion := sm3GenFermions.map rawSMFermion
    let modRawFermions : List RawSMFermion :=
      (h ▸ m.fermions : List (ChiralMultiplet smGroup)).map rawSMFermion
    let smRawHiggs : RawSMScalar := rawSMScalar smHiggs
    let modRawScalars : List RawSMScalar :=
      (h ▸ m.scalars : List (ScalarMultipletSpec smGroup m.numZ2)).map rawSMScalar
    let higgsCnt := (modRawScalars.filter (· == smRawHiggs)).length
    let hasHiggs := 0 < higgsCnt
    let bsmRawFermions := multisetSub smRawFermions modRawFermions
    let bsmRawScalars := if hasHiggs then listEraseFirst smRawHiggs modRawScalars else modRawScalars
    let sterileCnt := (bsmRawFermions.filter isRawSterile).length
    let (vlPairs, unpairedCnt, extraF) := pairVectorLikeAux bsmRawFermions.length bsmRawFermions
    let extraS := bsmRawScalars.map buildBSMScalar
    let status : DecouplingStatus :=
      if !hasHiggs then .noEWSB
      else if 0 < unpairedCnt then .nonDecoupling
      else if extraF.isEmpty && extraS.isEmpty then .smOnly
      else .decoupling
    let budget := computeBSMLoopDialBudget sterileCnt vlPairs unpairedCnt extraS
    some
      { hasSMHiggs := hasHiggs
        higgsCount := higgsCnt
        sterileNuCount := sterileCnt
        vlFermionPairCount := vlPairs
        unpairedChiralCount := unpairedCnt
        extraFermions := extraF
        extraScalars := extraS
        decouplingStatus := status
        dialBudget := budget
        coloredScalarGammaToGRatio := computeColoredGammaToGRatio extraS }
  else none

/-! ## 4. Canonical Benchmark Models and Kernel-Verified Extraction Suite -/

/-- Anomaly-free 4-generation chiral SM benchmark (`sm3GenFermions` + 1 full 4th chiral generation
`Q₄, u₄ᶜ, d₄ᶜ, L₄, e₄ᶜ` + `[smHiggs]`). -/
def sm4GenChiralModel : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions ++ [smQ, smUc, smDc, smL, smEc], [], [smHiggs]⟩

/-- Representative `sm3ExtendedModels` benchmarks for direct extraction verification. -/
def sm3Gen2HDMModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions, [], [smHiggs, smHiggs]⟩
def sm3GenTripletY0Model : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions, [], [smHiggs, SMExtScalarTag.tripletY0.toSpec]⟩
def sm3GenTripletY1Model : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions, [], [smHiggs, SMExtScalarTag.tripletY1.toSpec]⟩
def sm3GenDiquark6Model : LieModelSpec :=
  ⟨smGroup, 0, sm3GenFermions, [], [smHiggs, SMExtScalarTag.diquark6.toSpec]⟩
def sm3GenVLLepModel : LieModelSpec :=
  ⟨smGroup, 0, SM3FermionTag.sm3VLLep.fermions, [], [smHiggs]⟩
def sm3GenVLQuarkModel : LieModelSpec :=
  ⟨smGroup, 0, SM3FermionTag.sm3VLQuark.fermions, [], [smHiggs]⟩
def sm3GenNoHiggsModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions, [], []⟩

/-- The 4-generation chiral SM benchmark is perturbatively and globally anomaly-free. -/
theorem sm4GenChiralModel_anomalyFree :
    IsReductiveAnomalyFree sm4GenChiralModel.gauge sm4GenChiralModel.fermions ∧
      passesGlobalAnomalyFilter sm4GenChiralModel = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Exact verification of group-theory invariants (`dimSU3, dynkinSU3, twoI, yNorm, sumQ2, effSumQ2,
isCustodial, canHaveVev`) on every extended scalar building block in `sm3ExtendedModels`. -/
theorem smExtScalars_invariants_verified :
    let sc (t : SMExtScalarTag) := buildBSMScalar (rawSMScalar t.toSpec)
    (sc .higgs).dimSU3 = 1 ∧ (sc .higgs).twoI = 1 ∧ (sc .higgs).yNorm = 1 / 2 ∧
      (sc .higgs).sumQ2 = 1 ∧ (sc .higgs).isCustodial = true ∧ (sc .higgs).canHaveVev = true ∧
    (sc .tripletY0).isReal = true ∧ (sc .tripletY0).twoI = 2 ∧ (sc .tripletY0).yNorm = 0 ∧
      (sc .tripletY0).sumQ2 = 2 ∧ (sc .tripletY0).effSumQ2 = 1 ∧
      (sc .tripletY0).isCustodial = false ∧ (sc .tripletY0).canHaveVev = true ∧
    (sc .tripletY1).isReal = false ∧ (sc .tripletY1).twoI = 2 ∧ (sc .tripletY1).yNorm = 1 ∧
      (sc .tripletY1).sumQ2 = 5 ∧ (sc .tripletY1).effSumQ2 = 5 ∧
      (sc .tripletY1).isCustodial = false ∧ (sc .tripletY1).canHaveVev = true ∧
    (sc .zeeBabuH).dimSU3 = 1 ∧ (sc .zeeBabuH).twoI = 0 ∧ (sc .zeeBabuH).yNorm = 1 ∧
      (sc .zeeBabuH).sumQ2 = 1 ∧ (sc .zeeBabuH).canHaveVev = false ∧
    (sc .zeeBabuK).dimSU3 = 1 ∧ (sc .zeeBabuK).twoI = 0 ∧ (sc .zeeBabuK).yNorm = 2 ∧
      (sc .zeeBabuK).sumQ2 = 4 ∧ (sc .zeeBabuK).canHaveVev = false ∧
    (sc .leptoquarkS1).dimSU3 = 3 ∧ (sc .leptoquarkS1).dynkinSU3 = 1 / 2 ∧
      (sc .leptoquarkS1).yNorm = 1 / 3 ∧ (sc .leptoquarkS1).sumQ2 = 1 / 9 ∧
      (sc .leptoquarkS1).canHaveVev = false ∧
    (sc .diquark6).dimSU3 = 6 ∧ (sc .diquark6).dynkinSU3 = 5 / 2 ∧
      (sc .diquark6).yNorm = -2 / 3 ∧ (sc .diquark6).sumQ2 = 4 / 9 ∧
      (sc .diquark6).canHaveVev = false := by
  decide +kernel

/-- Algorithmic extraction verification across all canonical benchmarks: `SM_3`, `2HDM`, `Δ₀`, `Δ₁`,
Zee–Babu, leptoquark `S₁`, diquark `S₆`, `sm3VLLep`, `sm3VLQuark`, no-Higgs, non-SM `SU(5)` (`none`),
and the non-decoupling chiral 4th-generation benchmark `sm4GenChiralModel`. -/
theorem bsm_extractor_benchmarks_verified :
    (extractBSMEWContent sm3GenModel).map (fun c =>
      (c.decouplingStatus, c.dialBudget.totalBSMLoopDials, c.dialBudget.effectiveEWOutputDials)) =
      some (.smOnly, 0, 0) ∧
    (extractBSMEWContent sm3Gen2HDMModel).map (fun c =>
      (c.decouplingStatus, c.dialBudget.totalBSMLoopDials, c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 3, 2) ∧
    (extractBSMEWContent sm3GenTripletY0Model).map (fun c =>
      (c.decouplingStatus, c.dialBudget.ewRenormExtraInputs, c.dialBudget.totalBSMLoopDials,
       c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 1, 4, 2) ∧
    (extractBSMEWContent sm3GenTripletY1Model).map (fun c =>
      (c.decouplingStatus, c.dialBudget.ewRenormExtraInputs, c.dialBudget.totalBSMLoopDials,
       c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 1, 4, 2) ∧
    (extractBSMEWContent sm3GenZeeBabuModel).map (fun c =>
      (c.decouplingStatus, c.dialBudget.totalBSMLoopDials, c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 4, 1) ∧
    (extractBSMEWContent sm3GenLeptoquarkModel).map (fun c =>
      (c.decouplingStatus, c.dialBudget.totalBSMLoopDials, c.dialBudget.effectiveEWOutputDials,
       c.coloredScalarGammaToGRatio)) =
      some (.decoupling, 2, 1, some (2 / 3)) ∧
    (extractBSMEWContent sm3GenDiquark6Model).map (fun c =>
      (c.decouplingStatus, c.dialBudget.totalBSMLoopDials, c.dialBudget.effectiveEWOutputDials,
       c.coloredScalarGammaToGRatio)) =
      some (.decoupling, 2, 1, some (16 / 15)) ∧
    (extractBSMEWContent sm3GenVLLepModel).map (fun c =>
      (c.decouplingStatus, c.vlFermionPairCount, c.unpairedChiralCount,
       c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 1, 0, 2) ∧
    (extractBSMEWContent sm3GenVLQuarkModel).map (fun c =>
      (c.decouplingStatus, c.vlFermionPairCount, c.unpairedChiralCount,
       c.dialBudget.effectiveEWOutputDials)) =
      some (.decoupling, 1, 0, 2) ∧
    (extractBSMEWContent sm3GenNoHiggsModel).map (·.decouplingStatus) = some .noEWSB ∧
    (extractBSMEWContent sm4GenChiralModel).map (fun c =>
      (c.decouplingStatus, c.vlFermionPairCount, c.unpairedChiralCount)) =
      some (.nonDecoupling, 0, 5) ∧
    extractBSMEWContent su5MinimalModel = none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The 48-model `sm3ExtendedModels` grid contains no chiral 4th-generation model;
`sm4GenChiralModel` is strictly outside `sm3ExtendedModels` and serves as a separate
non-decoupling benchmark. -/
theorem sm4GenChiralModel_not_mem_sm3ExtendedModels :
    sm4GenChiralModel ∉ sm3ExtendedModels := by
  intro hm
  have h1 : ∀ m ∈ sm3ExtendedModels,
      (extractBSMEWContent m).map (·.decouplingStatus) ≠ some .nonDecoupling := by
    intro m hm'
    have hall : sm3ExtendedModels.all (fun x =>
        (extractBSMEWContent x).map (·.decouplingStatus) != some .nonDecoupling) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) m hm'
    simpa using hmem
  exact h1 sm4GenChiralModel hm (by decide +kernel)

end EverythingIsALie.Translators.OneLoopEW
