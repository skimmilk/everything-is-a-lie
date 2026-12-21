/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedQuarticSinglet
import EverythingIsALie.Foundations.Translators.GeneralYukawaFlavorCompiler
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import Mathlib.Analysis.Matrix.Spectrum

/-!
# 4D Renormalizable Scalar Potential Operator Compiler and Basis-Rotation Quotient Bounds

1. **Executable Scalar Potential Compiler (`compileScalarPotential`, `ScalarPotentialSummary`)**:
   maps Euclidean highest weights of supported simple Lie factors (`SU(2)..SU(5)`, `Sp(2)`, `G₂`,
   `SO(7)`, `SO(8)`, `SO(10)`, `E₆`) to Dynkin labels, evaluates certified trilinear/quartic singlet
   multiplicities with Bose symmetrization, and enumerates all renormalizable (`d = 2, 3, 4`)
   gauge-invariant, `U(1)^r`-neutral, `ℤ₂`-even scalar operators as pure data (zero `Prop` fields).
2. **Smooth Basis-Rotation Quotient Bounds (`scalar_tangent_orbit_stabilizer`,
   `scalar_basis_orbit_paramsOn_le`, `scalar_linear_slice_paramsOn_le`)**: bounds `Foundations.Parameters.paramsOn`,
   `Foundations.Parameters.predictionsOn`, and Lebesgue measure zero for any smooth basis-invariant observable
   readout `Φ : V → Obs obsDim`.
3. **Verified 4D Benchmarks, Counterexample, and Concrete Observable Readouts**: SM 1-Higgs (`2`;
   exact `paramsOn = 2`, `predictionsOn = 1` on `(v², m_H², λ_{hhhh})`), SM + `ℤ₂` real singlet
   portal (`5`; exact `paramsOn = 5`, `predictionsOn = 1` on 6 physical observables), unconstrained
   singlet counterexample (`7 > 5`, adding cubics `S|H|²`, `S³`), general 2HDM (`14`, `SO(3)` slice
   `paramsOn ≤ 11`, concrete 12-observable readout), and exact `ℤ₂`-2HDM (`8`, `SO(2)` slice
   `paramsOn ≤ 7`, concrete 8-observable readout, saving `4` parameters).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Lie.WeylDimension (posRootsG2 posRootsE6)

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ## 1. Executable 4D Renormalizable Scalar Potential Operator Compiler -/

def simpleFactorRootSys : SimpleFactor → Option (RootSys × List PosRoot)
  | .su 2 => some (rsSU2, generatePosRoots rsSU2) | .su 3 => some (rsSU3, generatePosRoots rsSU3)
  | .su 4 => some (rsSU4, generatePosRoots rsSU4) | .su 5 => some (rsSU5, generatePosRoots rsSU5)
  | .sp 2 => some (rsSp2, generatePosRoots rsSp2) | .g2 => some (rsG2, generatePosRoots rsG2)
  | .so 7 => some (rsSO7, generatePosRoots rsSO7) | .so 8 => some (rsSO8, generatePosRoots rsSO8)
  | .so 10 => some (rsSO10, generatePosRoots rsSO10) | .e6 => some (rsE6, generatePosRoots rsE6)
  | _ => none

private def ratToIntOpt (q : ℚ) : Option Int := if q.den == 1 then some q.num else none
private def listRatToIntOpt : List ℚ → Option Wt
  | [] => some [] | q :: qs => match ratToIntOpt q, listRatToIntOpt qs with | some z, some zs => some (z :: zs) | _, _ => none
/-- Converts a Euclidean `HighestWeight` for a supported `SimpleFactor` into Dynkin labels `Wt`. -/
def scalarEuclideanToDynkin (F : SimpleFactor) (lam : HighestWeight) : Option Wt := match F with
  | .su 2 => some ((suDynkinLabels 2 lam).map Int.ofNat) | .su 3 => some ((suDynkinLabels 3 lam).map Int.ofNat)
  | .su 4 => some ((suDynkinLabels 4 lam).map Int.ofNat) | .su 5 => some ((suDynkinLabels 5 lam).map Int.ofNat)
  | .sp 2 => let w := normWeight (posRootsOf (.sp 2)) lam; listRatToIntOpt [w.getD 0 0 - w.getD 1 0, w.getD 1 0]
  | .g2 => let w := normWeight posRootsG2 lam; listRatToIntOpt [w.getD 0 0 - w.getD 1 0, (-2 * w.getD 0 0 + w.getD 1 0 + w.getD 2 0) / 3]
  | .so 7 => let w := normWeight (posRootsOf (.so 7)) lam; listRatToIntOpt [w.getD 0 0 - w.getD 1 0, w.getD 1 0 - w.getD 2 0, 2 * w.getD 2 0]
  | .so 8 => let w := normWeight (posRootsOf (.so 8)) lam; listRatToIntOpt [w.getD 0 0 - w.getD 1 0, w.getD 1 0 - w.getD 2 0, w.getD 2 0 - w.getD 3 0, w.getD 2 0 + w.getD 3 0]
  | .so 10 => let w := normWeight (posRootsOf (.so 10)) lam; listRatToIntOpt [w.getD 0 0 - w.getD 1 0, w.getD 1 0 - w.getD 2 0, w.getD 2 0 - w.getD 3 0, w.getD 3 0 - w.getD 4 0, w.getD 3 0 + w.getD 4 0]
  | .e6 => let w := normWeight posRootsE6 lam
    let a0 := (w.getD 0 0 + w.getD 1 0 + w.getD 2 0 - w.getD 3 0 - w.getD 4 0 - w.getD 5 0 - w.getD 6 0 + w.getD 7 0) / 2
    listRatToIntOpt [a0, w.getD 6 0 - w.getD 7 0, w.getD 5 0 - w.getD 6 0, w.getD 4 0 - w.getD 5 0, w.getD 3 0 - w.getD 4 0, w.getD 6 0 + w.getD 7 0]
  | _ => none
def factorToCertifiedData (F : SimpleFactor) (lam : HighestWeight) : Option (RootSys × List PosRoot × Wt) :=
  match simpleFactorRootSys F, scalarEuclideanToDynkin F lam with | some (R, pos), some d => some (R, pos, d) | _, _ => none
def isTrivialRep (F : SimpleFactor) (r : HighestWeight) : Bool := match F with
  | .su n => suNormPart n r == List.replicate n 0 | _ => let pos := posRootsOf F; normWeight pos r == List.replicate (ambientDim pos) 0
def factorBilinearSinglet (F : SimpleFactor) (r1 r2 : HighestWeight) : Bool := match F with
  | .su n => suConjPart n r1 == suNormPart n r2 | _ => conjHighestWeight F r1 == normWeight (posRootsOf F) r2
def factorTrilinearSingletMult (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : ℕ :=
  if isTrivialRep F r1 then if factorBilinearSinglet F r2 r3 then 1 else 0
  else if isTrivialRep F r2 then if factorBilinearSinglet F r1 r3 then 1 else 0
  else if isTrivialRep F r3 then if factorBilinearSinglet F r1 r2 then 1 else 0
  else match simpleFactorRootSys F, scalarEuclideanToDynkin F r1, scalarEuclideanToDynkin F r2, scalarEuclideanToDynkin F r3 with
    | some (R, pos), some d1, some d2, some d3 => match certifiedTrilinearSingletMult R pos d1 d2 d3 with | some m => if 0 < m then m.toNat else 0 | none => 0
    | _, _, _, _ => 0
/-- Certified quartic singlet multiplicity `mult(1, r₁ ⊗ r₂ ⊗ r₃ ⊗ r₄)` with trivial-leg reduction. -/
def factorQuarticSingletMult (F : SimpleFactor) (r1 r2 r3 r4 : HighestWeight) : ℕ :=
  if isTrivialRep F r1 then factorTrilinearSingletMult F r2 r3 r4 else if isTrivialRep F r2 then factorTrilinearSingletMult F r1 r3 r4
  else if isTrivialRep F r3 then factorTrilinearSingletMult F r1 r2 r4 else if isTrivialRep F r4 then factorTrilinearSingletMult F r1 r2 r3
  else match simpleFactorRootSys F, scalarEuclideanToDynkin F r1, scalarEuclideanToDynkin F r2, scalarEuclideanToDynkin F r3, scalarEuclideanToDynkin F r4 with
    | some (R, pos), some d1, some d2, some d3, some d4 => match certifiedQuarticSingletMult R pos d1 d2 d3 d4 with | some m => if 0 < m then m.toNat else 0 | none => 0
    | _, _, _, _, _ => 0
def factorHasCertifiedQuarticSinglet (F : SimpleFactor) (r1 r2 r3 r4 : HighestWeight) : Bool := 0 < factorQuarticSingletMult F r1 r2 r3 r4

/-- Canonical scalar leg `(idx, isConj)` (`isConj = false` only for real scalars). -/
structure ScalarLeg where
  idx : ℕ
  isConj : Bool
  deriving DecidableEq, Repr
def ScalarLeg.le (a b : ScalarLeg) : Bool := a.idx < b.idx || (a.idx == b.idx && (!a.isConj || b.isConj))
def candidateScalarLegs {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) : List ScalarLeg :=
  (List.range scalars.length).flatMap fun s =>
    match scalars[s]? with | some φ => if φ.isReal then [⟨s, false⟩] else [⟨s, false⟩, ⟨s, true⟩] | none => []
def scalarLegRep {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (l : ScalarLeg) (f : Fin G.gauge.simpleFactors.length) : HighestWeight :=
  match scalars[l.idx]? with | none => hwTrivial | some φ => if l.isConj then conjHighestWeight G.gauge.simpleFactors[f] (φ.reps f) else φ.reps f
def scalarLegU1 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (l : ScalarLeg) (a : Fin G.gauge.numU1) : ℚ :=
  match scalars[l.idx]? with | none => 0 | some φ => if l.isConj then -(φ.u1Charges a) else φ.u1Charges a
def scalarLegZ2 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (l : ScalarLeg) (z : Fin G.numZ2) : Bool :=
  match scalars[l.idx]? with | none => false | some φ => φ.z2Charges z

private def su2SymSquare (d : ℕ) : List ℕ := (List.range (d / 2 + 1)).map fun k => 2 * d - 4 * k
private def su2TensorWeights (d1 d2 : ℕ) : List ℕ :=
  let lo := if d1 ≤ d2 then d2 - d1 else d1 - d2; (List.range (min d1 d2 + 1)).map fun k => lo + 2 * k
private def su2BoseQuarticMult (l1 l2 l3 l4 : ScalarLeg) (d1 d2 d3 d4 : ℕ) : ℕ :=
  if l1 == l2 && l2 == l3 && l3 == l4 then if d1 == 0 then 1 else if d1 == 1 then 0 else if d1 == 2 then 1 else (su2SymSquare d1).length
  else if l1 == l2 && l3 == l4 then ((su2SymSquare d1).filter fun w => (su2SymSquare d3).contains w).length
  else if l1 == l2 && l2 == l3 then if d1 == 0 then if d4 == 0 then 1 else 0 else if d1 == 1 then if d4 == 3 then 1 else 0 else 0
  else if l2 == l3 && l3 == l4 then if d2 == 0 then if d1 == 0 then 1 else 0 else if d2 == 1 then if d1 == 3 then 1 else 0 else 0
  else if l1 == l2 then ((su2SymSquare d1).filter fun w => (su2TensorWeights d3 d4).contains w).length
  else if l2 == l3 then ((su2SymSquare d2).filter fun w => (su2TensorWeights d1 d4).contains w).length
  else if l3 == l4 then ((su2SymSquare d3).filter fun w => (su2TensorWeights d1 d2).contains w).length
  else ((su2TensorWeights d1 d2).filter fun w => (su2TensorWeights d3 d4).contains w).length
private def su2BoseCubicMult (l1 l2 l3 : ScalarLeg) (t1 t2 t3 : ℕ) : ℕ :=
  if l1 == l2 && l2 == l3 then if t1 % 4 == 0 then 1 else 0
  else if l1 == l2 then if t3 ≤ 2 * t1 && (2 * t1 - t3) % 4 == 0 then 1 else 0
  else if l2 == l3 then if t1 ≤ 2 * t2 && (2 * t2 - t1) % 4 == 0 then 1 else 0
  else if (t1 + t2 + t3) % 2 == 0 && t1 ≤ t2 + t3 && t2 ≤ t1 + t3 && t3 ≤ t1 + t2 then 1 else 0
private def otherFactorsTrivial {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (i : Fin G.gauge.simpleFactors.length) (l : ScalarLeg) : Bool :=
  (List.finRange G.gauge.simpleFactors.length).all fun j => j == i || isTrivialRep G.gauge.simpleFactors[j] (scalarLegRep scalars l j)
/-- Bose-symmetrized cubic multiplicity for identical scalar legs; fires only when `SU(2)` is the sole
nontrivial simple factor (valid for color-singlet scalars; colored scalar cubics require full
tensor-product symmetrization before colored scalars enter the menu). -/
private def factorBoseCubicMult {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (i : Fin G.gauge.simpleFactors.length) (l1 l2 l3 : ScalarLeg) : ℕ :=
  let F := G.gauge.simpleFactors[i]; let r1 := scalarLegRep scalars l1 i; let r2 := scalarLegRep scalars l2 i; let r3 := scalarLegRep scalars l3 i
  match F with
  | .su 2 => if otherFactorsTrivial scalars i l1 && otherFactorsTrivial scalars i l2 && otherFactorsTrivial scalars i l3 then
      su2BoseCubicMult l1 l2 l3 ((suDynkinLabels 2 r1).getD 0 0) ((suDynkinLabels 2 r2).getD 0 0) ((suDynkinLabels 2 r3).getD 0 0)
    else factorTrilinearSingletMult F r1 r2 r3
  | _ => factorTrilinearSingletMult F r1 r2 r3
private def factorBoseQuarticMult {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (i : Fin G.gauge.simpleFactors.length) (l1 l2 l3 l4 : ScalarLeg) : ℕ :=
  let F := G.gauge.simpleFactors[i]; let r1 := scalarLegRep scalars l1 i; let r2 := scalarLegRep scalars l2 i
  let r3 := scalarLegRep scalars l3 i; let r4 := scalarLegRep scalars l4 i
  match F with
  | .su 2 => if otherFactorsTrivial scalars i l1 && otherFactorsTrivial scalars i l2 && otherFactorsTrivial scalars i l3 && otherFactorsTrivial scalars i l4 then
      su2BoseQuarticMult l1 l2 l3 l4 ((suDynkinLabels 2 r1).getD 0 0) ((suDynkinLabels 2 r2).getD 0 0) ((suDynkinLabels 2 r3).getD 0 0) ((suDynkinLabels 2 r4).getD 0 0)
    else factorQuarticSingletMult F r1 r2 r3 r4
  | _ => factorQuarticSingletMult F r1 r2 r3 r4
private def neutralU1 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (legs : List ScalarLeg) : Bool :=
  (List.finRange G.gauge.numU1).all fun a => (legs.map fun l => scalarLegU1 scalars l a).sum == 0
private def evenZ2 {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) (legs : List ScalarLeg) : Bool :=
  (List.finRange G.numZ2).all fun z => legs.foldl (fun acc l => xor acc (scalarLegZ2 scalars l z)) false == false
/-- Pure-data scalar potential operator records and summary (zero `Prop` fields). -/
abbrev ScalarQuadTerm := ScalarLeg × ScalarLeg
abbrev ScalarCubicTerm := ScalarLeg × ScalarLeg × ScalarLeg × ℕ
abbrev ScalarQuarticTerm := ScalarLeg × ScalarLeg × ScalarLeg × ScalarLeg × ℕ × ℕ
structure ScalarPotentialSummary where
  quadratics : List ScalarQuadTerm
  cubics : List ScalarCubicTerm
  quartics : List ScalarQuarticTerm
  quadRealCouplings : ℕ
  cubicRealCouplings : ℕ
  quarticRealCouplings : ℕ
  rawRealCouplings : ℕ
  deriving DecidableEq, Repr
/-- Executable 4D renormalizable scalar potential compiler enumerating all canonical unordered
quadratic, cubic, and quartic gauge-invariant, `U(1)^r`-neutral, `ℤ₂`-even scalar operators. -/
def compileScalarPotential {G : YukawaSymmetry} (scalars : List (ScalarSpecies G)) : ScalarPotentialSummary :=
  let legs := candidateScalarLegs scalars
  let quads := legs.flatMap fun l1 => legs.filterMap fun l2 =>
    if ScalarLeg.le l1 l2 && neutralU1 scalars [l1, l2] && evenZ2 scalars [l1, l2] &&
       (List.finRange G.gauge.simpleFactors.length).all fun i =>
         factorBilinearSinglet G.gauge.simpleFactors[i] (scalarLegRep scalars l1 i) (scalarLegRep scalars l2 i)
    then some (l1, l2) else none
  let cubics := legs.flatMap fun l1 => legs.flatMap fun l2 => if ScalarLeg.le l1 l2 then legs.filterMap fun l3 =>
    if ScalarLeg.le l2 l3 && neutralU1 scalars [l1, l2, l3] && evenZ2 scalars [l1, l2, l3] then
      let m := ((List.finRange G.gauge.simpleFactors.length).map fun i => factorBoseCubicMult scalars i l1 l2 l3).prod
      if 0 < m then some (l1, l2, l3, m) else none else none else []
  let quartics := legs.flatMap fun l1 => legs.flatMap fun l2 => if ScalarLeg.le l1 l2 then legs.flatMap fun l3 =>
    if ScalarLeg.le l2 l3 then legs.filterMap fun l4 =>
      if ScalarLeg.le l3 l4 && neutralU1 scalars [l1, l2, l3, l4] && evenZ2 scalars [l1, l2, l3, l4] then
        let tM := ((List.finRange G.gauge.simpleFactors.length).map fun i =>
          factorQuarticSingletMult G.gauge.simpleFactors[i] (scalarLegRep scalars l1 i) (scalarLegRep scalars l2 i) (scalarLegRep scalars l3 i) (scalarLegRep scalars l4 i)).prod
        let bM := ((List.finRange G.gauge.simpleFactors.length).map fun i => factorBoseQuarticMult scalars i l1 l2 l3 l4).prod
        if 0 < bM then some (l1, l2, l3, l4, tM, bM) else none else none else [] else []
  let qC := quads.length; let cC := (cubics.map fun t => t.2.2.2).sum; let q4C := (quartics.map fun t => t.2.2.2.2.2).sum
  ⟨quads, cubics, quartics, qC, cC, q4C, qC + cC + q4C⟩

theorem scalarEuclideanToDynkin_sanity_suite :
    scalarEuclideanToDynkin (.sp 2) [1, 0] = some [1, 0] ∧ scalarEuclideanToDynkin .g2 [0, -1, 1] = some [1, 0] ∧
    scalarEuclideanToDynkin (.so 7) [1, 0, 0] = some [1, 0, 0] ∧ scalarEuclideanToDynkin (.so 8) [1, 0, 0, 0] = some [1, 0, 0, 0] ∧
    scalarEuclideanToDynkin (.so 10) hwSO10Spinor = some [0, 0, 0, 0, 1] ∧ scalarEuclideanToDynkin .e6 hwE6_27 = some [1, 0, 0, 0, 0, 0] := by decide +kernel
/-! ## 2. Smooth Scalar Basis-Rotation Quotient Bounds on `Foundations.Parameters.paramsOn` -/
section ScalarOrbitBounds
noncomputable section
theorem scalar_tangent_orbit_stabilizer {V 𝔤 : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {d_raw d_rot : ℕ}
    (hRaw : Module.finrank ℝ V = d_raw) (hRot : Module.finrank ℝ 𝔤 = d_rot) (T : 𝔤 →ₗ[ℝ] V) :
    let d_stab := Module.finrank ℝ (LinearMap.ker T); let d_orb := Module.finrank ℝ (LinearMap.range T)
    d_orb = d_rot - d_stab ∧ d_raw - d_orb = d_raw - (d_rot - d_stab) ∧ (d_rot ≤ d_raw → d_raw - d_orb = d_raw - d_rot + d_stab) := by
  have hRN : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) = d_rot := by
    rw [← hRot]; exact LinearMap.finrank_range_add_finrank_ker T
  have hOrbLe : Module.finrank ℝ (LinearMap.range T) ≤ d_raw := by rw [← hRaw]; exact Submodule.finrank_le _
  exact ⟨by omega, by omega, fun hle => by omega⟩

/-- **Smooth Scalar Basis-Rotation Quotient Bound on `Foundations.Parameters.paramsOn`:** for any basis-invariant
differentiable observable readout `Φ : V → Obs obsDim` on a scalar coupling space `V` whose orbits
over `D ⊆ Ω` meet countably many differentiable `(d_raw - (d_rot - d_stab))`-dimensional charts,
`paramsOn Φ D ≤ d_raw - (d_rot - d_stab)` (and `volume (Φ '' D) = 0` when strictly fewer than `obsDim`). -/
theorem scalar_basis_orbit_paramsOn_le {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d_raw d_rot d_stab obsDim : ℕ} (act : G → V → V)
    {Φ : V → Obs obsDim} (hInv : ∀ g v, Φ (act g v) = Φ v)
    {Ω : Set V} (hΩInv : ∀ g v, v ∈ Ω → act g v ∈ Ω) (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set V} (hDΩ : D ⊆ Ω)
    {ι : Type} [Countable ι] (s : ι → Set (Fin (d_raw - (d_rot - d_stab)) → ℝ))
    (chart : ι → (Fin (d_raw - (d_rot - d_stab)) → ℝ) → V) (hChartDiff : ∀ idx, DifferentiableOn ℝ (chart idx) (s idx))
    (hOrbitCover : ∀ v ∈ D, ∃ idx x, x ∈ s idx ∧ ∃ g : G, act g v = chart idx x) :
    paramsOn Φ D ≤ d_raw - (d_rot - d_stab) ∧ obsDim - (d_raw - (d_rot - d_stab)) ≤ predictionsOn Φ D ∧
    (d_raw - (d_rot - d_stab) < obsDim → volume (Φ '' D) = 0) := by
  have hPar : paramsOn Φ D ≤ d_raw - (d_rot - d_stab) := by
    refine paramDim_le_of_sweptBy ⟨ι, inferInstance, fun idx => s idx ∩ chart idx ⁻¹' Ω, fun idx => Φ ∘ chart idx,
      fun idx => hDiff.comp ((hChartDiff idx).mono inter_subset_left) (fun _ h => h.2), ?_⟩
    rintro _ ⟨v, hvD, rfl⟩; obtain ⟨idx, x, hxs, g, hg⟩ := hOrbitCover v hvD
    exact mem_iUnion.2 ⟨idx, x, ⟨hxs, by show chart idx x ∈ Ω; rw [← hg]; exact hΩInv g v (hDΩ hvD)⟩,
      by simp only [Function.comp_apply, ← hg, hInv g v]⟩
  exact ⟨hPar, by unfold predictionsOn; omega, fun hlt => volume_eq_zero_of_paramDim_lt (lt_of_le_of_lt hPar hlt)⟩
/-- Linear-slice specialization of `scalar_basis_orbit_paramsOn_le` for any basis-invariant observable readout `Φ`. -/
theorem scalar_linear_slice_paramsOn_le {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d_raw d_rot d_stab obsDim : ℕ}
    (hDim : Module.finrank ℝ E = d_raw - (d_rot - d_stab)) (L : E →ₗ[ℝ] V) (act : G → V → V)
    {Φ : V → Obs obsDim} (hInv : ∀ g v, Φ (act g v) = Φ v) {Ω : Set V} (hΩInv : ∀ g v, v ∈ Ω → act g v ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set V} (hDΩ : D ⊆ Ω) (hOrbitCover : ∀ v ∈ D, ∃ e : E, ∃ g : G, act g v = L e) :
    paramsOn Φ D ≤ d_raw - (d_rot - d_stab) ∧ obsDim - (d_raw - (d_rot - d_stab)) ≤ predictionsOn Φ D ∧
    (d_raw - (d_rot - d_stab) < obsDim → volume (Φ '' D) = 0) := by
  let eDim : (Fin (d_raw - (d_rot - d_stab)) → ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hDim])
  let gCLM : (Fin (d_raw - (d_rot - d_stab)) → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap (L.comp eDim.toLinearMap)
  exact scalar_basis_orbit_paramsOn_le act hInv hΩInv hDiff hDΩ (fun _ : Unit => Set.univ) (fun _ => gCLM)
    (fun _ => gCLM.differentiableOn) fun v hvD => let ⟨e, g, hg⟩ := hOrbitCover v hvD; ⟨(), eDim.symm e, Set.mem_univ _, g, by simpa [gCLM] using hg⟩
/-- Direct output-side bound for any differentiable observable readout `Φ` on a `d_raw`-dimensional coupling space. -/
theorem scalar_raw_space_paramsOn_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {d_raw obsDim : ℕ} (hRaw : Module.finrank ℝ V = d_raw) {Φ : V → Obs obsDim} {Ω D : Set V}
    (hDiff : DifferentiableOn ℝ Φ Ω) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ d_raw ∧ obsDim - d_raw ≤ predictionsOn Φ D ∧ (d_raw < obsDim → volume (Φ '' D) = 0) :=
  scalar_linear_slice_paramsOn_le (G := Unit) (d_raw := d_raw) (d_rot := 0) (d_stab := 0)
    (by simpa using hRaw) LinearMap.id (fun _ v => v) (fun _ _ => rfl) (fun _ _ h => h) hDiff hDΩ fun v _ => ⟨v, (), rfl⟩
end
end ScalarOrbitBounds
/-! ## 3. Verified 4D Physical Benchmarks, Counterexample, and Concrete Observable Readouts -/
abbrev smZ2Sym : YukawaSymmetry := ⟨smGroup, 1⟩
def smZ2SingletScalars : List (ScalarSpecies smZ2Sym) :=
  [⟨"H", false, ![hwTrivial, hwSUFund], ![1 / 2], ![false]⟩, ⟨"S", true, ![hwTrivial, hwTrivial], ![0], ![true]⟩]
def smUnconstrainedSingletScalars : List (ScalarSpecies smYukSym) :=
  [⟨"H", false, ![hwTrivial, hwSUFund], ![1 / 2], Fin.elim0⟩, ⟨"S", true, ![hwTrivial, hwTrivial], ![0], Fin.elim0⟩]
/-- **Compiled 4D Scalar Potential Benchmark Suite:** SM (`2`), `ℤ₂` singlet portal (`5`),
unconstrained singlet counterexample (`7 > 5`, adding cubics `S|H|²`, `S³`), general 2HDM (`14`),
and exact `ℤ₂`-symmetric 2HDM (`8`). -/
theorem compiled_scalar_potential_benchmarks :
    let sm := compileScalarPotential smScalars; let portal := compileScalarPotential smZ2SingletScalars
    let unconst := compileScalarPotential smUnconstrainedSingletScalars
    let g2hdm := compileScalarPotential twoHDMGeneralScalars; let z2hdm := compileScalarPotential twoHDMZ2Scalars
    (sm.quadRealCouplings = 1 ∧ sm.cubicRealCouplings = 0 ∧ sm.quarticRealCouplings = 1 ∧ sm.rawRealCouplings = 2) ∧
    (portal.quadRealCouplings = 2 ∧ portal.cubicRealCouplings = 0 ∧ portal.quarticRealCouplings = 3 ∧ portal.rawRealCouplings = 5) ∧
    (unconst.quadRealCouplings = 2 ∧ unconst.cubicRealCouplings = 2 ∧ unconst.quarticRealCouplings = 3 ∧
      unconst.rawRealCouplings = 7 ∧ portal.cubicRealCouplings < unconst.cubicRealCouplings ∧ portal.rawRealCouplings < unconst.rawRealCouplings) ∧
    (g2hdm.quadRealCouplings = 4 ∧ g2hdm.cubicRealCouplings = 0 ∧ g2hdm.quarticRealCouplings = 10 ∧ g2hdm.rawRealCouplings = 14) ∧
    (z2hdm.quadRealCouplings = 2 ∧ z2hdm.cubicRealCouplings = 0 ∧ z2hdm.quarticRealCouplings = 6 ∧ z2hdm.rawRealCouplings = 8) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
section ConcreteScalarModels
noncomputable section
/-- Tree-level SM Higgs physical readout `(μ², λ) ↦ (v², m_H², λ_{hhhh}) = (μ²/λ, 2 μ², 6 λ)`. -/
def smHiggsObs (x : Fin 2 → ℝ) : Obs 3 := fun i => match i with | ⟨0, _⟩ => x 0 / x 1 | ⟨1, _⟩ => 2 * x 0 | ⟨2, _⟩ => 6 * x 1
private lemma differentiableOn_coord_div {n : ℕ} (i j : Fin n) :
    DifferentiableOn ℝ (fun x : Fin n → ℝ => x i / x j) {x | x j ≠ 0} := fun x hx => by
  have hinv : DifferentiableAt ℝ (fun y : Fin n → ℝ => (y j)⁻¹) x := (differentiableAt_inv hx).comp x (differentiable_apply j x)
  simpa only [div_eq_mul_inv] using ((differentiable_apply i x).fun_mul hinv).differentiableWithinAt
private lemma paramDim_pos_quadrant {n : ℕ} (i j : Fin n) :
    paramDim {w : Obs n | 0 < w i ∧ 0 < w j} = n :=
  paramDim_eq_of_mem_nhds (y := fun _ => (1 : ℝ))
    (((isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt continuous_const (continuous_apply j))).mem_nhds
      (show (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 from ⟨zero_lt_one, zero_lt_one⟩))

/-- **SM 1-Higgs Concrete Observable Theorem:** on `D = {μ² > 0, λ > 0}`, `(v², m_H², λ_{hhhh})`
satisfies exact `paramsOn = 2`, `predictionsOn = 1` (`3 m_H² = v² λ_{hhhh}`), and `volume = 0`. -/
theorem smHiggsObs_exact_paramsOn :
    let D : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
    paramsOn smHiggsObs D = 2 ∧ predictionsOn smHiggsObs D = 1 ∧ volume (smHiggsObs '' D) = 0 := by
  intro D
  have hDiff : DifferentiableOn ℝ smHiggsObs {x | x 1 ≠ 0} := differentiableOn_pi.mpr fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => differentiableOn_coord_div (0 : Fin 2) 1
    | 1, _ => ((differentiable_apply (0 : Fin 2)).const_mul 2).differentiableOn
    | 2, _ => ((differentiable_apply (1 : Fin 2)).const_mul 6).differentiableOn
  have hUp := (scalar_raw_space_paramsOn_le (Module.finrank_fin_fun ℝ) hDiff (fun x (hx : 0 < x 0 ∧ 0 < x 1) => hx.2.ne')).1
  let π : Obs 3 → Obs 2 := fun y i => y i.succ
  have hIm : π '' (smHiggsObs '' D) = {w : Obs 2 | 0 < w 0 ∧ 0 < w 1} := by
    ext w; constructor
    · rintro ⟨_, ⟨x, ⟨hx0, hx1⟩, rfl⟩, rfl⟩; exact ⟨by dsimp [π, smHiggsObs]; linarith, by dsimp [π, smHiggsObs]; linarith⟩
    · rintro ⟨hw0, hw1⟩; refine ⟨smHiggsObs ![w 0 / 2, w 1 / 6], ⟨![w 0 / 2, w 1 / 6], ⟨by simp; linarith, by simp; linarith⟩, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [π, smHiggsObs] <;> ring
  have hLow : 2 ≤ paramsOn smHiggsObs D :=
    calc 2 = paramDim (π '' (smHiggsObs '' D)) := by rw [hIm, paramDim_pos_quadrant (0 : Fin 2) 1]
      _ ≤ paramsOn smHiggsObs D := paramDim_image_le _ (differentiable_pi.mpr fun i => differentiable_apply i.succ)
  have hEq : paramsOn smHiggsObs D = 2 := le_antisymm hUp hLow
  exact ⟨hEq, by unfold predictionsOn; omega, volume_eq_zero_of_paramDim_lt (by rw [← paramsOn, hEq]; omega)⟩
/-- Tree-level SM + `ℤ₂`-odd real singlet portal readout in the unbroken `ℤ₂` phase `⟨S⟩ = 0`:
`(μ_H², λ_H, μ_S², λ_S, λ_{HS}) ↦ (v², m_H², λ_{hhhh}, m_S², λ_{SShh}, λ_{SSSS})`. -/
def smZ2SingletObs (x : Fin 5 → ℝ) : Obs 6 := fun i => match i with
  | ⟨0, _⟩ => x 0 / x 1 | ⟨1, _⟩ => 2 * x 0 | ⟨2, _⟩ => 6 * x 1
  | ⟨3, _⟩ => x 2 + x 4 * (x 0 / x 1) | ⟨4, _⟩ => 2 * x 4 | ⟨5, _⟩ => 6 * x 3
/-- **SM + `ℤ₂` Real Singlet Portal Concrete Observable Theorem:** on `D = {μ_H² > 0, λ_H > 0}`,
the 6-observable readout has exact `paramsOn = 5`, `predictionsOn = 1`, and `volume = 0`. -/
theorem smZ2SingletObs_exact_paramsOn :
    let D : Set (Fin 5 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
    paramsOn smZ2SingletObs D = 5 ∧ predictionsOn smZ2SingletObs D = 1 ∧ volume (smZ2SingletObs '' D) = 0 := by
  intro D
  have hDiv := differentiableOn_coord_div (0 : Fin 5) 1
  have hDiff : DifferentiableOn ℝ smZ2SingletObs {x | x 1 ≠ 0} := differentiableOn_pi.mpr fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => hDiv
    | 1, _ => ((differentiable_apply (0 : Fin 5)).const_mul 2).differentiableOn
    | 2, _ => ((differentiable_apply (1 : Fin 5)).const_mul 6).differentiableOn
    | 3, _ => ((differentiable_apply (2 : Fin 5)).differentiableOn).add (((differentiable_apply (4 : Fin 5)).differentiableOn).mul hDiv)
    | 4, _ => ((differentiable_apply (4 : Fin 5)).const_mul 2).differentiableOn
    | 5, _ => ((differentiable_apply (3 : Fin 5)).const_mul 6).differentiableOn
  have hUp := (scalar_raw_space_paramsOn_le (Module.finrank_fin_fun ℝ) hDiff (fun x (hx : 0 < x 0 ∧ 0 < x 1) => hx.2.ne')).1
  let π : Obs 6 → Obs 5 := fun y i => y i.succ
  have hIm : π '' (smZ2SingletObs '' D) = {w : Obs 5 | 0 < w 0 ∧ 0 < w 1} := by
    ext w; constructor
    · rintro ⟨_, ⟨x, ⟨hx0, hx1⟩, rfl⟩, rfl⟩; exact ⟨by dsimp [π, smZ2SingletObs]; linarith, by dsimp [π, smZ2SingletObs]; linarith⟩
    · rintro ⟨hw0, hw1⟩
      let x : Fin 5 → ℝ := ![w 0 / 2, w 1 / 6, w 2 - (w 3 / 2) * (3 * w 0 / w 1), w 4 / 6, w 3 / 2]
      refine ⟨smZ2SingletObs x, ⟨x, ⟨by simp [x]; linarith, by simp [x]; linarith⟩, rfl⟩, ?_⟩
      ext i; fin_cases i <;> dsimp [π, smZ2SingletObs, x] <;> ring
  have hLow : 5 ≤ paramsOn smZ2SingletObs D :=
    calc 5 = paramDim (π '' (smZ2SingletObs '' D)) := by rw [hIm, paramDim_pos_quadrant (0 : Fin 5) 1]
      _ ≤ paramsOn smZ2SingletObs D := paramDim_image_le _ (differentiable_pi.mpr fun i => differentiable_apply i.succ)
  have hEq : paramsOn smZ2SingletObs D = 5 := le_antisymm hUp hLow
  exact ⟨hEq, by unfold predictionsOn; omega, volume_eq_zero_of_paramDim_lt (by rw [← paramsOn, hEq]; omega)⟩
/-- Real symmetric (`Aᵀ = A`) and skew-symmetric (`Aᵀ = -A`) `n × n` matrices, and `SO(n)`. -/
def SymRealMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' ha hb := by show (_ + _)ᵀ = _; rw [Matrix.transpose_add, ha, hb]
  zero_mem' := Matrix.transpose_zero
  smul_mem' _ _ hx := by show (_ • _)ᵀ = _; rw [Matrix.transpose_smul, hx]
def SkewRealMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' ha hb := by show (_ + _)ᵀ = -(_ + _); rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by show (0 : Matrix (Fin n) (Fin n) ℝ)ᵀ = -0; simp
  smul_mem' _ _ hx := by show (_ • _)ᵀ = -(_ • _); rw [Matrix.transpose_smul, hx, smul_neg]
abbrev SOGroup (n : ℕ) : Type := {R : Matrix (Fin n) (Fin n) ℝ // R * Rᵀ = 1 ∧ R.det = 1}

private def skewCommSym {n : ℕ} (S : SymRealMat n) : SkewRealMat n →ₗ[ℝ] SymRealMat n where
  toFun A := ⟨A.1 * S.1 - S.1 * A.1, by
    show (A.1 * S.1 - S.1 * A.1)ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, S.2, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub]⟩
  map_add' A B := Subtype.ext (by show (A.1 + B.1) * S.1 - S.1 * (A.1 + B.1) = (A.1 * S.1 - S.1 * A.1) + (B.1 * S.1 - S.1 * B.1); simp only [Matrix.add_mul, Matrix.mul_add]; abel)
  map_smul' c A := Subtype.ext (by show (c • A.1) * S.1 - S.1 * (c • A.1) = c • (A.1 * S.1 - S.1 * A.1); simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub])

theorem finrank_symRealMat_3 : Module.finrank ℝ (SymRealMat 3) = 6 := by
  let e : SymRealMat 3 ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun A => ![A.1 0 0, A.1 1 1, A.1 2 2, A.1 0 1, A.1 0 2, A.1 1 2],
      invFun := fun v => ⟨!![v 0, v 3, v 4; v 3, v 1, v 5; v 4, v 5, v 2], by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩,
      map_add' := fun _ _ => by ext k; fin_cases k <;> rfl, map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl,
      left_inv := fun A => Subtype.ext (by
        have h10 := congrFun (congrFun A.2 0) 1; have h20 := congrFun (congrFun A.2 0) 2; have h21 := congrFun (congrFun A.2 1) 2
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] at h10 h20 h21 ⊢ <;> simp [h10, h20, h21]),
      right_inv := fun _ => by ext k; fin_cases k <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]
theorem finrank_symRealMat_2 : Module.finrank ℝ (SymRealMat 2) = 3 := by
  let e : SymRealMat 2 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun A => ![A.1 0 0, A.1 1 1, A.1 0 1], invFun := fun v => ⟨!![v 0, v 2; v 2, v 1], by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩,
      map_add' := fun _ _ => by ext k; fin_cases k <;> rfl, map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl,
      left_inv := fun A => Subtype.ext (by have h10 : A.1 1 0 = A.1 0 1 := congrFun (congrFun A.2 0) 1; ext i j; fin_cases i <;> fin_cases j <;> simp [h10]),
      right_inv := fun _ => by ext k; fin_cases k <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]
theorem finrank_skewRealMat_3 : Module.finrank ℝ (SkewRealMat 3) = 3 := by
  let e : SkewRealMat 3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun A => ![A.1 0 1, A.1 0 2, A.1 1 2], invFun := fun v => ⟨!![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      map_add' := fun _ _ => by ext k; fin_cases k <;> rfl, map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl,
      left_inv := fun A => Subtype.ext (by
        have h : ∀ i j : Fin 3, A.1 j i = -A.1 i j := fun i j => by simpa [Matrix.transpose_apply] using congrFun (congrFun A.2 i) j
        have hd : ∀ i : Fin 3, A.1 i i = 0 := fun i => by linarith [h i i]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd, h 0 1, h 0 2, h 1 2]),
      right_inv := fun _ => by ext k; fin_cases k <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]
theorem finrank_skewRealMat_2 : Module.finrank ℝ (SkewRealMat 2) = 1 := by
  let e : SkewRealMat 2 ≃ₗ[ℝ] ℝ :=
    { toFun := fun A => A.1 0 1, invFun := fun t => ⟨!![0, t; -t, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun A => Subtype.ext (by
        have h : ∀ i j : Fin 2, A.1 j i = -A.1 i j := fun i j => by simpa [Matrix.transpose_apply] using congrFun (congrFun A.2 i) j
        have hd : ∀ i : Fin 2, A.1 i i = 0 := fun i => by linarith [h i i]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hd, h 0 1]),
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]
private lemma so_transpose_mul {n : ℕ} (R : SOGroup n) : R.1ᵀ * R.1 = 1 := mul_eq_one_comm.mp R.2.1
private lemma so_dot_mulVec {n : ℕ} (R : SOGroup n) (u v : Fin n → ℝ) : (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, so_transpose_mul R, Matrix.vecMul_one]
private lemma so_conj_mul {n : ℕ} (R : SOGroup n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (R.1 * A * R.1ᵀ) * (R.1 * B * R.1ᵀ) = R.1 * (A * B) * R.1ᵀ := by
  calc (R.1 * A * R.1ᵀ) * (R.1 * B * R.1ᵀ) = R.1 * A * (R.1ᵀ * R.1) * B * R.1ᵀ := by simp only [Matrix.mul_assoc]
    _ = R.1 * (A * B) * R.1ᵀ := by rw [so_transpose_mul R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma so_conj_trace {n : ℕ} (R : SOGroup n) (A : Matrix (Fin n) (Fin n) ℝ) : (R.1 * A * R.1ᵀ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, so_transpose_mul R, Matrix.one_mul]
private lemma so_quadForm {n : ℕ} (R : SOGroup n) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (R.1 *ᵥ u) ⬝ᵥ ((R.1 * A * R.1ᵀ) *ᵥ (R.1 *ᵥ v)) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc R.1 A, Matrix.mul_assoc R.1, Matrix.mul_assoc A,
    so_transpose_mul R, Matrix.mul_one, ← Matrix.mulVec_mulVec, so_dot_mulVec R]

private lemma exists_orth_diag {n : ℕ} (A : SymRealMat n) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Q * Qᵀ = 1 ∧ (Q.det = 1 ∨ Q.det = -1) ∧ Q * A.1 * Qᵀ = Matrix.diagonal d := by
  have hH : A.1.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact A.2
  let Q : Matrix (Fin n) (Fin n) ℝ := (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQt : Qᵀ = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    change ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ)ᵀ = _; rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hQQ : Q * Qᵀ = 1 := by rw [hQt]; exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdetSq : Q.det * Q.det = 1 := by have := congrArg Matrix.det hQQ; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; exact this
  exact ⟨Q, hH.eigenvalues, hQQ, mul_self_eq_one_iff.mp hdetSq, by rw [hQt]; simpa [Unitary.conjStarAlgAut_apply, Q] using hH.conjStarAlgAut_star_eigenvectorUnitary⟩

private lemma exists_so3_diag (A : SymRealMat 3) : ∃ (R : SOGroup 3) (d : Fin 3 → ℝ), R.1 * A.1 * R.1ᵀ = Matrix.diagonal d := by
  obtain ⟨Q, d, hQQ, h1 | hm1, hdiag⟩ := exists_orth_diag A
  · exact ⟨⟨Q, hQQ, h1⟩, d, hdiag⟩
  · exact ⟨⟨-Q, by simp [hQQ], by rw [Matrix.det_neg, Fintype.card_fin]; norm_num [hm1]⟩, d, by simpa [Matrix.transpose_neg] using hdiag⟩
private lemma exists_so2_diag (B : SymRealMat 2) : ∃ (R : SOGroup 2) (d : Fin 2 → ℝ), R.1 * B.1 * R.1ᵀ = Matrix.diagonal d := by
  obtain ⟨Q, d, hQQ, h1 | hm1, hdiag⟩ := exists_orth_diag B
  · exact ⟨⟨Q, hQQ, h1⟩, d, hdiag⟩
  · let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    have hJt : Jᵀ = J := Matrix.diagonal_transpose _; have hJJ : J * J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    refine ⟨⟨J * Q, by rw [Matrix.transpose_mul, hJt, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul, hJJ],
      by rw [Matrix.det_mul, Matrix.det_diagonal]; simp [Fin.prod_univ_two, hm1]⟩, d, ?_⟩
    change (J * Q) * B.1 * (J * Q)ᵀ = _
    calc (J * Q) * B.1 * (J * Q)ᵀ = J * (Q * B.1 * Qᵀ) * J := by rw [Matrix.transpose_mul, hJt]; simp only [Matrix.mul_assoc]
      _ = J * Matrix.diagonal d * J := by rw [hdiag]
      _ = Matrix.diagonal d := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]

/-- **General 2HDM 14-dimensional real scalar potential space** `((M₀, Λ₀₀), M⃗, Λ⃗, Λ)` with `SO(3)` Higgs-basis action. -/
abbrev TwoHDMPotential : Type := (Fin 2 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × SymRealMat 3
theorem finrank_twoHDMPotential : Module.finrank ℝ TwoHDMPotential = 14 := by simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_symRealMat_3]
def twoHDMBasisAct (R : SOGroup 3) (V : TwoHDMPotential) : TwoHDMPotential :=
  (V.1, R.1 *ᵥ V.2.1, R.1 *ᵥ V.2.2.1,
    ⟨R.1 * V.2.2.2.1 * R.1ᵀ, by show (R.1 * V.2.2.2.1 * R.1ᵀ)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, V.2.2.2.2, Matrix.mul_assoc]⟩)
def twoHDMTangentAct (V : TwoHDMPotential) : SkewRealMat 3 →ₗ[ℝ] TwoHDMPotential where
  toFun A := (0, A.1 *ᵥ V.2.1, A.1 *ᵥ V.2.2.1, skewCommSym V.2.2.2 A)
  map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp [Matrix.add_mulVec]) (Prod.ext (by simp [Matrix.add_mulVec]) (map_add _ _ _)))
  map_smul' _ _ := Prod.ext (by simp) (Prod.ext (by simp [Matrix.smul_mulVec]) (Prod.ext (by simp [Matrix.smul_mulVec]) (map_smul _ _ _)))
def twoHDMGenericPoint : TwoHDMPotential := (![1, 1], ![1, 0, 0], ![0, 1, 0], ⟨Matrix.diagonal ![1, 2, 3], Matrix.diagonal_transpose _⟩)
theorem twoHDMGenericPoint_stabilizer_zero :
    Module.finrank ℝ (LinearMap.ker (twoHDMTangentAct twoHDMGenericPoint)) = 0 ∧
    Module.finrank ℝ (LinearMap.range (twoHDMTangentAct twoHDMGenericPoint)) = 3 := by
  have hker : Module.finrank ℝ (LinearMap.ker (twoHDMTangentAct twoHDMGenericPoint)) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro A hA; rw [LinearMap.mem_ker] at hA
    have hcomm : A.1 * Matrix.diagonal ![1, 2, 3] - Matrix.diagonal ![1, 2, 3] * A.1 = 0 := congrArg (fun p : TwoHDMPotential => p.2.2.2.1) hA
    apply Subtype.ext; ext i j; have hij := congrFun (congrFun hcomm i) j
    have hd : ∀ k : Fin 3, A.1 k k = 0 := fun k => by have := congrFun (congrFun A.2 k) k; simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linarith
    fin_cases i <;> fin_cases j <;> simp [hd] at hij ⊢ <;> linarith
  exact ⟨hker, by have hRN := (scalar_tangent_orbit_stabilizer finrank_twoHDMPotential finrank_skewRealMat_3 (twoHDMTangentAct twoHDMGenericPoint)).1; omega⟩
def twoHDMLinearSlice : ((Fin 2 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] TwoHDMPotential where
  toFun p := (p.1, p.2.1, p.2.2.1, ⟨Matrix.diagonal p.2.2.2, Matrix.diagonal_transpose _⟩)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext (Matrix.diagonal_add _ _).symm)))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext (Matrix.diagonal_smul _ _))))
/-- **General 2HDM Output-Side Parameter Bound (`paramsOn ≤ 14 - 3 = 11`):** for ANY smooth
`SO(3)`-Higgs-basis-invariant observable readout `Φ : TwoHDMPotential → Obs obsDim`,
`paramsOn Φ D ≤ 11` (and `volume (Φ '' D) = 0` for `11 < obsDim`). -/
theorem twoHDM_general_paramsOn_le {obsDim : ℕ} {Φ : TwoHDMPotential → Obs obsDim}
    (hInv : ∀ R V, Φ (twoHDMBasisAct R V) = Φ V) {Ω : Set TwoHDMPotential} (hΩInv : ∀ R V, V ∈ Ω → twoHDMBasisAct R V ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set TwoHDMPotential} (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 11 ∧ obsDim - 11 ≤ predictionsOn Φ D ∧ (11 < obsDim → volume (Φ '' D) = 0) :=
  scalar_linear_slice_paramsOn_le (d_raw := 14) (d_rot := 3) (d_stab := 0) (by simp [Module.finrank_prod])
    twoHDMLinearSlice twoHDMBasisAct hInv hΩInv hDiff hDΩ fun V _ => by
      obtain ⟨R, d, hd⟩ := exists_so3_diag V.2.2.2
      exact ⟨(V.1, R.1 *ᵥ V.2.1, R.1 *ᵥ V.2.2.1, d), R, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subtype.ext hd)))⟩
/-- Concrete 12-observable `SO(3)`-basis-invariant readout on `TwoHDMPotential`. -/
def twoHDMInvariantObs (V : TwoHDMPotential) : Obs 12 := fun i =>
  let M := V.2.1; let L := V.2.2.1; let Λ := V.2.2.2.1
  match i with
  | ⟨0, _⟩ => V.1 0 | ⟨1, _⟩ => M ⬝ᵥ M | ⟨2, _⟩ => V.1 1 | ⟨3, _⟩ => L ⬝ᵥ L | ⟨4, _⟩ => M ⬝ᵥ L
  | ⟨5, _⟩ => Λ.trace | ⟨6, _⟩ => (Λ * Λ).trace | ⟨7, _⟩ => (Λ * Λ * Λ).trace
  | ⟨8, _⟩ => M ⬝ᵥ (Λ *ᵥ M) | ⟨9, _⟩ => L ⬝ᵥ (Λ *ᵥ L) | ⟨10, _⟩ => M ⬝ᵥ (Λ *ᵥ L) | ⟨11, _⟩ => M ⬝ᵥ ((Λ * Λ) *ᵥ M)

/-- **Concrete General-2HDM Observable Readout Corollary:** `twoHDMInvariantObs` is `SO(3)`-invariant
and smooth, giving `paramsOn ≤ 11`, `predictionsOn ≥ 1`, and `volume = 0` in `Obs 12`. -/
theorem twoHDMInvariantObs_paramsOn_le :
    (∀ R V, twoHDMInvariantObs (twoHDMBasisAct R V) = twoHDMInvariantObs V) ∧
    paramsOn twoHDMInvariantObs Set.univ ≤ 11 ∧ 1 ≤ predictionsOn twoHDMInvariantObs Set.univ ∧
    volume (twoHDMInvariantObs '' Set.univ) = 0 := by
  have hInv : ∀ R V, twoHDMInvariantObs (twoHDMBasisAct R V) = twoHDMInvariantObs V := fun R V => funext fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => rfl | 1, _ => so_dot_mulVec R _ _ | 2, _ => rfl | 3, _ => so_dot_mulVec R _ _ | 4, _ => so_dot_mulVec R _ _
    | 5, _ => so_conj_trace R _ | 6, _ => (congrArg Matrix.trace (so_conj_mul R _ _)).trans (so_conj_trace R _)
    | 7, _ => (congrArg Matrix.trace ((congrArg (· * _) (so_conj_mul R _ _)).trans (so_conj_mul R _ _))).trans (so_conj_trace R _)
    | 8, _ => so_quadForm R _ _ _ | 9, _ => so_quadForm R _ _ _ | 10, _ => so_quadForm R _ _ _
    | 11, _ => (congrArg (fun A => (R.1 *ᵥ V.2.1) ⬝ᵥ (A *ᵥ (R.1 *ᵥ V.2.1))) (so_conj_mul R _ _)).trans (so_quadForm R _ _ _)
  have hS : ∀ k : Fin 2, Differentiable ℝ (fun V : TwoHDMPotential => V.1 k) := fun k => (differentiable_apply k).fun_comp (differentiable_fst : Differentiable ℝ (fun V : TwoHDMPotential => V.1))
  have h2 : Differentiable ℝ (fun V : TwoHDMPotential => V.2) := differentiable_snd
  have hM : ∀ k : Fin 3, Differentiable ℝ (fun V : TwoHDMPotential => V.2.1 k) := fun k => (differentiable_apply k).fun_comp ((differentiable_fst : Differentiable ℝ (fun x : _ × _ => x.1)).fun_comp h2)
  have h22 : Differentiable ℝ (fun V : TwoHDMPotential => V.2.2) := (differentiable_snd : Differentiable ℝ (fun x : _ × _ => x.2)).fun_comp h2
  have hL : ∀ k : Fin 3, Differentiable ℝ (fun V : TwoHDMPotential => V.2.2.1 k) := fun k => (differentiable_apply k).fun_comp ((differentiable_fst : Differentiable ℝ (fun x : _ × _ => x.1)).fun_comp h22)
  have hΛ : ∀ a b : Fin 3, Differentiable ℝ (fun V : TwoHDMPotential => V.2.2.2.1 a b) := fun a b => (differentiable_apply b).fun_comp ((differentiable_apply a).fun_comp ((Submodule.subtypeL (SymRealMat 3)).differentiable.fun_comp ((differentiable_snd : Differentiable ℝ (fun x : _ × _ => x.2)).fun_comp h22)))
  have hDiff : Differentiable ℝ twoHDMInvariantObs := differentiable_pi.mpr fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => hS 0 | 2, _ => hS 1
    | 1, _ => by dsimp [twoHDMInvariantObs, dotProduct]; exact Differentiable.fun_sum fun k _ => (hM k).fun_mul (hM k)
    | 3, _ => by dsimp [twoHDMInvariantObs, dotProduct]; exact Differentiable.fun_sum fun k _ => (hL k).fun_mul (hL k)
    | 4, _ => by dsimp [twoHDMInvariantObs, dotProduct]; exact Differentiable.fun_sum fun k _ => (hM k).fun_mul (hL k)
    | 5, _ => by dsimp [twoHDMInvariantObs, Matrix.trace, Matrix.diag]; exact Differentiable.fun_sum fun k _ => hΛ k k
    | 6, _ => by dsimp [twoHDMInvariantObs, Matrix.trace, Matrix.diag, Matrix.mul_apply]; exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hΛ b a)
    | 7, _ => by dsimp [twoHDMInvariantObs, Matrix.trace, Matrix.diag, Matrix.mul_apply]; exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun c _ => (Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hΛ b c)).fun_mul (hΛ c a)
    | 8, _ => by dsimp [twoHDMInvariantObs, dotProduct, Matrix.mulVec]; exact Differentiable.fun_sum fun a _ => (hM a).fun_mul (Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hM b))
    | 9, _ => by dsimp [twoHDMInvariantObs, dotProduct, Matrix.mulVec]; exact Differentiable.fun_sum fun a _ => (hL a).fun_mul (Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hL b))
    | 10, _ => by dsimp [twoHDMInvariantObs, dotProduct, Matrix.mulVec]; exact Differentiable.fun_sum fun a _ => (hM a).fun_mul (Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hL b))
    | 11, _ => by dsimp [twoHDMInvariantObs, dotProduct, Matrix.mulVec, Matrix.mul_apply]; exact Differentiable.fun_sum fun a _ => (hM a).fun_mul (Differentiable.fun_sum fun c _ => (Differentiable.fun_sum fun b _ => (hΛ a b).fun_mul (hΛ b c)).fun_mul (hM c))
  have hB := twoHDM_general_paramsOn_le hInv (fun _ _ _ => Set.mem_univ _) hDiff.differentiableOn Subset.rfl
  exact ⟨hInv, hB.1, hB.2.1, hB.2.2 (by omega)⟩

/-- **Exact `ℤ₂`-symmetric 2HDM 8-dimensional real scalar potential space** `((M₀, M₃, Λ₀₀, Λ₃, Λ₃₃), B)`
with `SO(2) ≅ U(1)` relative-phase action (`H₂ ↦ e^{iθ/2} H₂`). -/
abbrev TwoHDMZ2Potential : Type := (Fin 5 → ℝ) × SymRealMat 2
theorem finrank_twoHDMZ2Potential : Module.finrank ℝ TwoHDMZ2Potential = 8 := by
  simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_symRealMat_2]
def twoHDMZ2PhaseAct (R : SOGroup 2) (V : TwoHDMZ2Potential) : TwoHDMZ2Potential :=
  (V.1, ⟨R.1 * V.2.1 * R.1ᵀ, by show (R.1 * V.2.1 * R.1ᵀ)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, V.2.2, Matrix.mul_assoc]⟩)
def twoHDMZ2TangentAct (V : TwoHDMZ2Potential) : SkewRealMat 2 →ₗ[ℝ] TwoHDMZ2Potential where
  toFun A := (0, skewCommSym V.2 A); map_add' _ _ := Prod.ext (by simp) (map_add _ _ _); map_smul' _ _ := Prod.ext (by simp) (map_smul _ _ _)
def twoHDMZ2GenericPoint : TwoHDMZ2Potential := (fun _ => 1, ⟨Matrix.diagonal ![1, 2], Matrix.diagonal_transpose _⟩)
theorem twoHDMZ2GenericPoint_stabilizer_zero :
    Module.finrank ℝ (LinearMap.ker (twoHDMZ2TangentAct twoHDMZ2GenericPoint)) = 0 ∧
    Module.finrank ℝ (LinearMap.range (twoHDMZ2TangentAct twoHDMZ2GenericPoint)) = 1 := by
  have hker : Module.finrank ℝ (LinearMap.ker (twoHDMZ2TangentAct twoHDMZ2GenericPoint)) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro A hA; rw [LinearMap.mem_ker] at hA
    have hcomm : A.1 * Matrix.diagonal ![1, 2] - Matrix.diagonal ![1, 2] * A.1 = 0 := congrArg (fun p : TwoHDMZ2Potential => p.2.1) hA
    apply Subtype.ext; ext i j; have hij := congrFun (congrFun hcomm i) j
    have hd : ∀ k : Fin 2, A.1 k k = 0 := fun k => by have := congrFun (congrFun A.2 k) k; simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linarith
    fin_cases i <;> fin_cases j <;> simp [hd] at hij ⊢ <;> linarith
  exact ⟨hker, by have hRN := (scalar_tangent_orbit_stabilizer finrank_twoHDMZ2Potential finrank_skewRealMat_2 (twoHDMZ2TangentAct twoHDMZ2GenericPoint)).1; omega⟩
def twoHDMZ2LinearSlice : ((Fin 5 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] TwoHDMZ2Potential where
  toFun p := (p.1, ⟨Matrix.diagonal p.2, Matrix.diagonal_transpose _⟩)
  map_add' _ _ := Prod.ext rfl (Subtype.ext (Matrix.diagonal_add _ _).symm); map_smul' _ _ := Prod.ext rfl (Subtype.ext (Matrix.diagonal_smul _ _))
/-- **Exact `ℤ₂`-2HDM Output-Side Parameter Bound (`paramsOn ≤ 8 - 1 = 7`):** for ANY smooth
`SO(2)`-phase-invariant observable readout `Φ : TwoHDMZ2Potential → Obs obsDim`,
`paramsOn Φ D ≤ 7` (`7 < 11`, saving `4` physical scalar parameters relative to general 2HDM). -/
theorem twoHDM_z2_paramsOn_le {obsDim : ℕ} {Φ : TwoHDMZ2Potential → Obs obsDim}
    (hInv : ∀ R V, Φ (twoHDMZ2PhaseAct R V) = Φ V) {Ω : Set TwoHDMZ2Potential} (hΩInv : ∀ R V, V ∈ Ω → twoHDMZ2PhaseAct R V ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω) {D : Set TwoHDMZ2Potential} (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 7 ∧ obsDim - 7 ≤ predictionsOn Φ D ∧ (7 < obsDim → volume (Φ '' D) = 0) :=
  scalar_linear_slice_paramsOn_le (d_raw := 8) (d_rot := 1) (d_stab := 0) (by simp [Module.finrank_prod])
    twoHDMZ2LinearSlice twoHDMZ2PhaseAct hInv hΩInv hDiff hDΩ fun V _ => by
      obtain ⟨R, d, hd⟩ := exists_so2_diag V.2; exact ⟨(V.1, d), R, Prod.ext rfl (Subtype.ext hd)⟩
/-- Concrete 8-observable `SO(2)`-phase-invariant readout on `TwoHDMZ2Potential`. -/
def twoHDMZ2InvariantObs (V : TwoHDMZ2Potential) : Obs 8 := fun i =>
  match i with
  | ⟨0, _⟩ => V.1 0 | ⟨1, _⟩ => V.1 1 | ⟨2, _⟩ => V.1 2 | ⟨3, _⟩ => V.1 3 | ⟨4, _⟩ => V.1 4
  | ⟨5, _⟩ => V.2.1.trace | ⟨6, _⟩ => V.2.1.det | ⟨7, _⟩ => (V.2.1 * V.2.1).trace
/-- **Concrete `ℤ₂`-2HDM Observable Readout Corollary:** `twoHDMZ2InvariantObs` is `SO(2)`-invariant
and smooth, giving `paramsOn ≤ 7`, `predictionsOn ≥ 1`, and `volume = 0` in `Obs 8`. -/
theorem twoHDMZ2InvariantObs_paramsOn_le :
    (∀ R V, twoHDMZ2InvariantObs (twoHDMZ2PhaseAct R V) = twoHDMZ2InvariantObs V) ∧
    paramsOn twoHDMZ2InvariantObs Set.univ ≤ 7 ∧ 1 ≤ predictionsOn twoHDMZ2InvariantObs Set.univ ∧
    volume (twoHDMZ2InvariantObs '' Set.univ) = 0 := by
  have hInv : ∀ R V, twoHDMZ2InvariantObs (twoHDMZ2PhaseAct R V) = twoHDMZ2InvariantObs V := fun R V => funext fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => so_conj_trace R _
    | 6, _ => by change (R.1 * V.2.1 * R.1ᵀ).det = V.2.1.det; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, R.2.2]; ring
    | 7, _ => (congrArg Matrix.trace (so_conj_mul R _ _)).trans (so_conj_trace R _)
  have hP : ∀ k : Fin 5, Differentiable ℝ (fun V : TwoHDMZ2Potential => V.1 k) := fun k => (differentiable_apply k).fun_comp (differentiable_fst : Differentiable ℝ (fun V : TwoHDMZ2Potential => V.1))
  have hB : ∀ a b : Fin 2, Differentiable ℝ (fun V : TwoHDMZ2Potential => V.2.1 a b) := fun a b => (differentiable_apply b).fun_comp ((differentiable_apply a).fun_comp ((Submodule.subtypeL (SymRealMat 2)).differentiable.fun_comp (differentiable_snd : Differentiable ℝ (fun V : TwoHDMZ2Potential => V.2))))
  have hDiff : Differentiable ℝ twoHDMZ2InvariantObs := differentiable_pi.mpr fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => hP 0 | 1, _ => hP 1 | 2, _ => hP 2 | 3, _ => hP 3 | 4, _ => hP 4
    | 5, _ => by dsimp [twoHDMZ2InvariantObs, Matrix.trace, Matrix.diag]; exact Differentiable.fun_sum fun k _ => hB k k
    | 6, _ => by dsimp [twoHDMZ2InvariantObs]; simp only [Matrix.det_fin_two]; exact ((hB 0 0).fun_mul (hB 1 1)).fun_sub ((hB 0 1).fun_mul (hB 1 0))
    | 7, _ => by dsimp [twoHDMZ2InvariantObs, Matrix.trace, Matrix.diag, Matrix.mul_apply]; exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ => (hB a b).fun_mul (hB b a)
  have hRes := twoHDM_z2_paramsOn_le hInv (fun _ _ _ => Set.mem_univ _) hDiff.differentiableOn Subset.rfl
  exact ⟨hInv, hRes.1, hRes.2.1, hRes.2.2 (by omega)⟩
/-- **Master Scalar Potential Compiler & Output-Side Quotient Theorem.** -/
theorem scalar_potential_compiler_master :
    (compileScalarPotential smScalars).rawRealCouplings = 2 ∧ (compileScalarPotential smZ2SingletScalars).rawRealCouplings = 5 ∧
    (compileScalarPotential smUnconstrainedSingletScalars).rawRealCouplings = 7 ∧ (compileScalarPotential twoHDMGeneralScalars).rawRealCouplings = 14 ∧
    (compileScalarPotential twoHDMZ2Scalars).rawRealCouplings = 8 ∧ paramsOn smHiggsObs {x | 0 < x 0 ∧ 0 < x 1} = 2 ∧
    paramsOn smZ2SingletObs {x | 0 < x 0 ∧ 0 < x 1} = 5 ∧ paramsOn twoHDMInvariantObs Set.univ ≤ 11 ∧
    paramsOn twoHDMZ2InvariantObs Set.univ ≤ 7 ∧ 11 - 7 = 4 :=
  let hb := compiled_scalar_potential_benchmarks
  ⟨hb.1.2.2.2, hb.2.1.2.2.2, hb.2.2.1.2.2.2.1, hb.2.2.2.1.2.2.2, hb.2.2.2.2.2.2.2,
   smHiggsObs_exact_paramsOn.1, smZ2SingletObs_exact_paramsOn.1,
   twoHDMInvariantObs_paramsOn_le.2.1, twoHDMZ2InvariantObs_paramsOn_le.2.1, rfl⟩
end
end ConcreteScalarModels
end EverythingIsALie.Foundations.Translators