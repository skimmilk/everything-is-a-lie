/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.GroupTheoryTranslator
import EverythingIsALie.Foundations.RGAndLikelihood.GUTRunningAndMassGates

/-!
# Algorithmic Lagrangian Inventory, Flavor-Orbit Budget, and Santamaria `paramsOn` Bounds

Base layer for `GeneralModelTranslator.lean` operating purely on `LieModelSpec` (no model-name
matching):
1. **Species Grouping & Generalized Yukawa Compilation (`fermionSpeciesGroups`,
   `generalCompiledYukawas`, `compiledSpeciesYukawas`)**: collapses repeated chiral multiplets in
   `m.fermions` (matched on `(ChiralMultiplet, normalized ℤ₂)`) into multiplicity-`n_s` species and
   compiles all renormalizable (`d ≤ 4`) Yukawa/Majorana contractions across
   `SU(3) × SU(2) × U(1)^r`, `SU(5)`, `SO(10)`, and Pati–Salam `SU(4) × SU(2)_L × SU(2)_R`.
2. **Algorithmic Flavor-Orbit & Lagrangian Budget (`flavorSymmetryDim`, `unbrokenGlobalDim`,
   `scalarBasisRotDim`, `compileLagrangianBudget`)**: computes gauge couplings, non-Abelian `θ`
   angles, raw and basis-reduced scalar potential couplings, raw Yukawa couplings, flavor-group
   dimension `∑ n_s²`, unbroken global stabilizer dimension per connected Yukawa component, and
   total non-`θ` continuous physical parameters (`8` for 1-gen SM, `18` for 3-gen SM).
3. **Santamaria Output-Side `Foundations.Parameters.paramsOn` Upper Bounds (`santamaria_orbit_paramsOn_le`,
   `full_lagrangian_santamaria_paramsOn_le`)**: bridges `GeneralYukawaFlavorCompiler` and
   `ScalarPotentialCompiler` to prove `paramsOn Φ D ≤ d_ops - (d_flav - d_stab)` for any smooth
   basis-invariant observable readout `Φ`, with concrete instantiations for 3-gen SM (`≤ 18`) and
   3-gen minimal `SU(5)` (`≤ 15`).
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

/-! ## 1. Algorithmic Lagrangian Inventory, Species Grouping, and Flavor-Orbit Budget -/

private def normZ2List (numZ2 : ℕ) (zs : List Bool) : List Bool :=
  (List.range numZ2).map fun k => zs.getD k false

private def insertSpeciesGroup {G : ReductiveGroup}
    (key : ChiralMultiplet G × List Bool) :
    List ((ChiralMultiplet G × List Bool) × ℕ) → List ((ChiralMultiplet G × List Bool) × ℕ)
  | [] => [(key, 1)]
  | (k', cnt) :: rest =>
      if key == k' then (k', cnt + 1) :: rest else (k', cnt) :: insertSpeciesGroup key rest

/-- Group identical `(ChiralMultiplet, normalized ℤ₂)` entries in `m.fermions` into distinct
chiral fermion species carrying their generation multiplicity `n_s`. -/
def fermionSpeciesGroups (m : LieModelSpec) : List (ChiralSpecies m.toYukawaSymmetry) :=
  let keys : List (ChiralMultiplet m.gauge × List Bool) :=
    (List.range m.fermions.length).filterMap fun idx =>
      match m.fermions[idx]? with
      | none => none
      | some f => some (f, normZ2List m.numZ2 (m.fermionZ2.getD idx []))
  let grouped := keys.foldl (fun acc k => insertSpeciesGroup k acc) []
  (List.range grouped.length).filterMap fun idx =>
    match grouped[idx]? with
    | none => none
    | some ((f, zs), cnt) =>
        some ⟨s!"sp{idx}", cnt, f.reps, fun a => (f.u1Charges a : ℚ), fun z => zs.getD z.1 false⟩

/-- Trilinear non-Abelian singlet test extending `factorHasTrilinearSinglet` with certified `SU(5)`
and `SO(10)` irreps (`GUTBreakingAndYukawa.gut_dims_and_trilinears_certified`). -/
def generalFactorHasTrilinearSinglet (F : SimpleFactor) (r1 r2 r3 : HighestWeight) : Bool :=
  if factorHasTrilinearSinglet F r1 r2 r3 then true
  else match F with
    | .su 5 => match classifySU5Rep r1, classifySU5Rep r2, classifySU5Rep r3 with
        | some a, some b, some c => su5HasTrilinearTag a b c | _, _, _ => false
    | .so 10 => match classifySO10Rep r1, classifySO10Rep r2, classifySO10Rep r3 with
        | some a, some b, some c => so10HasTrilinearTag a b c | _, _, _ => false
    | _ => false

/-- Check whether a same-species Weyl bilinear `ψ_i ψ_i φ` contracts antisymmetrically in gauge
indices (forcing an antisymmetric `n_i × n_i` flavor matrix of real dimension `n_i (n_i - 1)`,
which vanishes at `n_i = 1`). -/
def isAntisymmetricSameSpecies {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) (t : YukawaTerm) : Bool :=
  if t.leftIdx != t.rightIdx then false
  else match fermions[t.leftIdx]? with
    | none => false
    | some f =>
        (List.finRange G.gauge.simpleFactors.length).any fun i =>
          match G.gauge.simpleFactors[i] with
          | .su 2 =>
              ((List.finRange G.gauge.simpleFactors.length).all fun j => j == i ||
                (isTrivialRep G.gauge.simpleFactors[j] (f.reps j) &&
                 isTrivialRep G.gauge.simpleFactors[j] (scalarRefRep scalars t.scalarRef j))) &&
              let twoIf := (suDynkinLabels 2 (f.reps i)).getD 0 0
              let twoIs := match t.scalarRef with
                | .bare => 0 | _ => (suDynkinLabels 2 (scalarRefRep scalars t.scalarRef i)).getD 0 0
              !(decide (twoIs ≤ 2 * twoIf) && (2 * twoIf - twoIs) % 4 == 0)
          | .so 10 =>
              (classifySO10Rep (f.reps i) == some .r16 || classifySO10Rep (f.reps i) == some .r16bar) &&
              classifySO10Rep (scalarRefRep scalars t.scalarRef i) == some .r120
          | _ => false

/-- Compile all gauge-invariant renormalizable Yukawa and bare Majorana operators over a chiral
species list using `generalFactorHasTrilinearSinglet`. -/
def compileGeneralYukawaOps {G : YukawaSymmetry} (fermions : List (ChiralSpecies G))
    (scalars : List (ScalarSpecies G)) : List YukawaTerm :=
  let ok (i j : ℕ) (sr : ScalarRef) : Bool :=
    match fermions[i]?, fermions[j]? with
    | some f1, some f2 =>
        (List.finRange G.gauge.numU1).all (fun a => f1.u1Charges a + f2.u1Charges a + scalarRefU1 scalars sr a == 0) &&
        (List.finRange G.numZ2).all (fun z => xor (xor (f1.z2Charges z) (f2.z2Charges z)) (scalarRefZ2 scalars sr z) == false) &&
        (List.finRange G.gauge.simpleFactors.length).all (fun idx =>
          generalFactorHasTrilinearSinglet G.gauge.simpleFactors[idx] (f1.reps idx) (f2.reps idx) (scalarRefRep scalars sr idx))
    | _, _ => false
  ((List.range fermions.length).flatMap fun i => (List.range fermions.length).flatMap fun j =>
    if i ≤ j then (candidateScalarRefs scalars).filterMap fun sr =>
      if ok i j sr then some ⟨i, j, sr⟩ else none else []).filter fun t =>
    if t.leftIdx == t.rightIdx then
      match fermions[t.leftIdx]? with
      | some f => !(f.nGen ≤ 1 && isAntisymmetricSameSpecies fermions scalars t)
      | none => false
    else true

/-- Multiplet-level compiled Yukawa/Majorana operators of `m` (extends `m.compiledYukawas` to `SO(10)`). -/
def generalCompiledYukawas (m : LieModelSpec) : List YukawaTerm :=
  compileGeneralYukawaOps m.chiralSpecies m.scalarSpecies

/-- Species-level compiled Yukawa/Majorana operators on `fermionSpeciesGroups m`. -/
def compiledSpeciesYukawas (m : LieModelSpec) : List YukawaTerm :=
  compileGeneralYukawaOps (fermionSpeciesGroups m) m.scalarSpecies

/-- Real dimension of a single species-level Yukawa/Majorana coupling matrix. -/
def speciesYukawaRealDim {G : YukawaSymmetry} (sp : List (ChiralSpecies G))
    (sc : List (ScalarSpecies G)) (t : YukawaTerm) : ℕ :=
  match sp[t.leftIdx]?, sp[t.rightIdx]? with
  | some fi, some fj =>
      if t.leftIdx == t.rightIdx then
        if isAntisymmetricSameSpecies sp sc t then fi.nGen * (fi.nGen - 1) else fi.nGen * (fi.nGen + 1)
      else 2 * fi.nGen * fj.nGen
  | _, _ => 0

/-- Number of renormalizable gauge couplings (`simpleFactors.length + numU1`). -/
def gaugeCouplingCount (m : LieModelSpec) : ℕ := m.gauge.simpleFactors.length + m.gauge.numU1

/-- Number of non-Abelian CP-odd `θ`-angles (`simpleFactors.length`). -/
def thetaAngleCount (m : LieModelSpec) : ℕ := m.gauge.simpleFactors.length

/-- Real dimension of the chiral fermion flavor symmetry group `∏_s U(n_s)` (`∑_s n_s²`). -/
def flavorSymmetryDim (m : LieModelSpec) : ℕ :=
  ((fermionSpeciesGroups m).map fun s => s.nGen ^ 2).sum

/-- Total raw real Yukawa/Majorana coupling count of `m`. -/
def rawYukawaRealDim (m : LieModelSpec) : ℕ :=
  let sp := fermionSpeciesGroups m; let sc := m.scalarSpecies
  ((compiledSpeciesYukawas m).map (speciesYukawaRealDim sp sc)).sum

private def reachStep (edges : List (ℕ × ℕ)) (vis : List ℕ) : List ℕ :=
  let next := edges.flatMap fun e =>
    (if vis.contains e.1 && !vis.contains e.2 then [e.2] else []) ++
    (if vis.contains e.2 && !vis.contains e.1 then [e.1] else [])
  (vis ++ next).dedup

private def connectedComp (n : ℕ) (edges : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (List.range n).foldl (fun acc _ => reachStep edges acc) [v]

private def allConnectedComps (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  ((List.range n).foldl (fun (acc : List ℕ × List (List ℕ)) v =>
    if acc.1.contains v then acc
    else let c := connectedComp n edges v; (acc.1 ++ c, acc.2 ++ [c])) ([], [])).2

private def isBipartiteComp (comp : List ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  match comp with
  | [] => true
  | v0 :: _ =>
      if edges.any fun e => e.1 == e.2 then false
      else
        let step (col : List (ℕ × Bool)) : List (ℕ × Bool) :=
          edges.foldl (fun acc e =>
            match acc.find? (fun p => p.1 == e.1), acc.find? (fun p => p.1 == e.2) with
            | some (_, c1), none => (e.2, !c1) :: acc
            | none, some (_, c2) => (e.1, !c2) :: acc
            | _, _ => acc) col
        let finalCol := (List.range comp.length).foldl (fun acc _ => step acc) [(v0, true)]
        edges.all fun e =>
          match finalCol.find? (fun p => p.1 == e.1), finalCol.find? (fun p => p.1 == e.2) with
          | some (_, c1), some (_, c2) => c1 != c2 | _, _ => false

/-- Algorithmic unbroken global stabilizer dimension `d_stab` of generic Yukawa/Majorana couplings
inside `∏_s U(n_s)`, determined per connected component of the compiled Yukawa graph:
- Isolated decoupled species (`0` edges): full `U(n_s)` (`n_s²`),
- Single-vertex self-coupling: `0` for symmetric Majorana (or `3⌊n/2⌋ + (n mod 2)` for a single
  antisymmetric coupling),
- Single Dirac edge `(i, j)`: `min(n_i, n_j) + (max(n_i, n_j) - min(n_i, n_j))²` (`U(1)^r × U(|n_i-n_j|)`),
- Multi-edge connected component: `1` (`U(1)_B` / `U(1)_L` / `U(1)_F`) if bipartite, `0` otherwise,
floored by rank-nullity `d_flav(C) - d_raw(C)`. -/
def unbrokenGlobalDim (m : LieModelSpec) : ℕ :=
  let sp := fermionSpeciesGroups m; let sc := m.scalarSpecies
  let active := (compiledSpeciesYukawas m).filter fun t => 0 < speciesYukawaRealDim sp sc t
  let edges := active.map fun t => (t.leftIdx, t.rightIdx)
  let nOf (i : ℕ) : ℕ := match sp[i]? with | some f => f.nGen | none => 0
  let comps := allConnectedComps sp.length edges
  (comps.map fun comp =>
    let cYuks := active.filter fun t => comp.contains t.leftIdx
    let cEdges := cYuks.map fun t => (t.leftIdx, t.rightIdx)
    let cFlav := (comp.map fun i => (nOf i) ^ 2).sum
    let cRaw := (cYuks.map (speciesYukawaRealDim sp sc)).sum
    let baseStab : ℕ :=
      if cYuks.isEmpty then cFlav
      else if comp.length == 1 then
        if cYuks.length == 1 && cYuks.all (isAntisymmetricSameSpecies sp sc) then
          let n := nOf (comp.headD 0); 3 * (n / 2) + n % 2
        else 0
      else if comp.length == 2 && !(cEdges.any fun e => e.1 == e.2) && cYuks.length == 1 then
        let a := nOf (comp.getD 0 0); let b := nOf (comp.getD 1 0)
        min a b + (max a b - min a b) ^ 2
      else if isBipartiteComp comp cEdges then 1 else 0
    max baseStab (cFlav - cRaw)).sum

private def scalarGaugeKey (m : LieModelSpec) (s : ScalarMultipletSpec m.gauge m.numZ2) :
    Bool × List HighestWeight × List ℤ := (s.isReal, List.ofFn s.reps, List.ofFn s.u1Charges)

private def scalarZ2Key (m : LieModelSpec) (s : ScalarMultipletSpec m.gauge m.numZ2) : List Bool :=
  List.ofFn s.z2Charges

/-- Scalar basis-rotation group dimension removing unphysical scalar-potential basis rotations
(`SU(k)` of dim `k² - 1` for `k` identical complex scalars, `∑ k_i² - 1` when split by `ℤ₂` into
subgroups of sizes `k_i`, and `SO(k)` of dim `k(k-1)/2` for `k` identical real scalars). -/
def scalarBasisRotDim (m : LieModelSpec) : ℕ :=
  let gKeys := (m.scalars.map (scalarGaugeKey m)).dedup
  let rawRot := (gKeys.map fun gk =>
    let grp := m.scalars.filter fun s => scalarGaugeKey m s == gk
    let zKeys := (grp.map (scalarZ2Key m)).dedup
    let mults := zKeys.map fun zk => (grp.filter fun s => scalarZ2Key m s == zk).length
    if gk.1 then (mults.map fun k => k * (k - 1) / 2).sum
    else (mults.map fun k => k ^ 2).sum - 1).sum
  min rawRot m.compiledScalarOps.rawRealCouplings

/-- Complete pure-data tree-level renormalizable Lagrangian parameter budget compiled from `LieModelSpec`. -/
structure LagrangianBudget where
  gaugeCouplings       : ℕ
  thetaAngles          : ℕ
  rawScalarCouplings   : ℕ
  scalarBasisRot       : ℕ
  physScalarParams     : ℕ
  yukawaOperatorCount  : ℕ
  rawYukawaCouplings   : ℕ
  flavorSymmetry       : ℕ
  unbrokenGlobalStab   : ℕ
  physYukawaParams     : ℕ
  totalNonThetaParams  : ℕ
  totalWithThetaParams : ℕ
  deriving DecidableEq, Repr

/-- Compile the complete tree-level renormalizable Lagrangian parameter budget purely from `m`. -/
def compileLagrangianBudget (m : LieModelSpec) : LagrangianBudget :=
  let gC := gaugeCouplingCount m
  let th := thetaAngleCount m
  let scRaw := m.compiledScalarOps.rawRealCouplings
  let scRot := scalarBasisRotDim m
  let scPhys := scRaw - scRot
  let yOps := (compiledSpeciesYukawas m).length
  let yRaw := rawYukawaRealDim m
  let dFlav := flavorSymmetryDim m
  let dStab := unbrokenGlobalDim m
  let yPhys := yRaw - (dFlav - dStab)
  let tot := gC + scPhys + yPhys
  ⟨gC, th, scRaw, scRot, scPhys, yOps, yRaw, dFlav, dStab, yPhys, tot, tot + th⟩

/-! ## 2. Santamaria Output-Side `Foundations.Parameters.paramsOn` Upper Bound Theorems -/

section SantamariaOrbitBounds
noncomputable section

/-- **General Santamaria Output-Side `Foundations.Parameters.paramsOn` Upper Bound:** for any smooth
basis-invariant observable readout `Φ : V → Obs obsDim` on a coupling space whose symmetry orbits
over `D ⊆ Ω` meet countably many smooth charts of real dimension `d_ops - (d_flav - d_stab)`,
`paramsOn Φ D ≤ d_ops - (d_flav - d_stab)` and `volume (Φ '' D) = 0` whenever fewer than `obsDim`. -/
theorem santamaria_orbit_paramsOn_le {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d_ops d_flav d_stab obsDim : ℕ} (act : G → V → V)
    {Φ : V → Obs obsDim} (hInv : ∀ g v, Φ (act g v) = Φ v)
    {Ω : Set V} (hΩInv : ∀ g v, v ∈ Ω → act g v ∈ Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set V} (hDΩ : D ⊆ Ω)
    {ι : Type} [Countable ι] (s : ι → Set (Fin (d_ops - (d_flav - d_stab)) → ℝ))
    (chart : ι → (Fin (d_ops - (d_flav - d_stab)) → ℝ) → V)
    (hChartDiff : ∀ idx, DifferentiableOn ℝ (chart idx) (s idx))
    (hOrbitCover : ∀ v ∈ D, ∃ idx x, x ∈ s idx ∧ ∃ g : G, act g v = chart idx x) :
    paramsOn Φ D ≤ d_ops - (d_flav - d_stab) ∧
    obsDim - (d_ops - (d_flav - d_stab)) ≤ predictionsOn Φ D ∧
    (d_ops - (d_flav - d_stab) < obsDim → volume (Φ '' D) = 0) :=
  scalar_basis_orbit_paramsOn_le act hInv hΩInv hDiff hDΩ s chart hChartDiff hOrbitCover

/-- Combined basis action of scalar rotations `G_S` and fermion flavor rotations `FlavorGroup n`
on the full tree-level Lagrangian space `(Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs`. -/
def fullLagrangianAct {d_g k m : ℕ} {V_S G_S : Type*} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k}
    (actS : G_S → V_S → V_S) (g : G_S × FlavorGroup n)
    (p : (Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs) :
    (Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs :=
  (p.1, actS g.1 p.2.1, flavorGroupAct g.2 p.2.2)

/-- **Combined Full-Lagrangian Santamaria Output-Side Theorem** bridging gauge couplings,
`ScalarPotentialCompiler`, and `GeneralYukawaFlavorCompiler`: for any smooth `(G_S × FlavorGroup n)`-
invariant observable readout `Φ`, if scalar orbits meet smooth `d_S`-charts and Yukawa flavor
orbits meet smooth `d_Y`-charts, then `paramsOn Φ D ≤ d_g + d_S + d_Y = d_ops - (d_sym - d_stab)`. -/
theorem full_lagrangian_santamaria_paramsOn_le {d_g k m obsDim : ℕ}
    {V_S G_S : Type*} [NormedAddCommGroup V_S] [NormedSpace ℝ V_S]
    {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k}
    {d_S_raw d_S_rot d_S_stab d_Y_raw d_F_rot d_F_stab : ℕ}
    (hSLe : d_S_rot - d_S_stab ≤ d_S_raw) (hYLe : d_F_rot - d_F_stab ≤ d_Y_raw)
    (hSStab : d_S_stab ≤ d_S_rot) (hFStab : d_F_stab ≤ d_F_rot)
    (actS : G_S → V_S → V_S)
    {Φ : (Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs → Obs obsDim}
    (hInv : ∀ g p, Φ (fullLagrangianAct actS g p) = Φ p)
    {Ω : Set ((Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs)}
    (hΩInv : ∀ g p, p ∈ Ω → fullLagrangianAct actS g p ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set ((Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs)} (hDΩ : D ⊆ Ω)
    {ιS ιY : Type} [Countable ιS] [Countable ιY]
    (sS : ιS → Set (Fin (d_S_raw - (d_S_rot - d_S_stab)) → ℝ))
    (chartS : ιS → (Fin (d_S_raw - (d_S_rot - d_S_stab)) → ℝ) → V_S)
    (hDiffS : ∀ i, DifferentiableOn ℝ (chartS i) (sS i))
    (hCovS : ∀ p ∈ D, ∃ i x, x ∈ sS i ∧ ∃ gS : G_S, actS gS p.2.1 = chartS i x)
    (sY : ιY → Set (Fin (d_Y_raw - (d_F_rot - d_F_stab)) → ℝ))
    (chartY : ιY → (Fin (d_Y_raw - (d_F_rot - d_F_stab)) → ℝ) → YukawaCouplingSpace n specs)
    (hDiffY : ∀ j, DifferentiableOn ℝ (chartY j) (sY j))
    (hCovY : ∀ p ∈ D, ∃ j y, y ∈ sY j ∧ ∃ gF : FlavorGroup n, flavorGroupAct gF p.2.2 = chartY j y) :
    let d_ops := d_g + d_S_raw + d_Y_raw
    let d_sym := d_S_rot + d_F_rot
    let d_stab := d_S_stab + d_F_stab
    paramsOn Φ D ≤ d_ops - (d_sym - d_stab) ∧
    obsDim - (d_ops - (d_sym - d_stab)) ≤ predictionsOn Φ D ∧
    (d_ops - (d_sym - d_stab) < obsDim → volume (Φ '' D) = 0) := by
  intro d_ops d_sym d_stab
  have hDimEq : d_ops - (d_sym - d_stab) =
      d_g + ((d_S_raw - (d_S_rot - d_S_stab)) + (d_Y_raw - (d_F_rot - d_F_stab))) := by omega
  let eProd : (Fin (d_ops - (d_sym - d_stab)) → ℝ) ≃L[ℝ]
      ((Fin d_g → ℝ) × (Fin (d_S_raw - (d_S_rot - d_S_stab)) → ℝ) ×
        (Fin (d_Y_raw - (d_F_rot - d_F_stab)) → ℝ)) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod]; omega)).toContinuousLinearEquiv
  let sProd : ιS × ιY → Set (Fin (d_ops - (d_sym - d_stab)) → ℝ) := fun ij =>
    {u | (eProd u).2.1 ∈ sS ij.1 ∧ (eProd u).2.2 ∈ sY ij.2}
  let chartProd : ιS × ιY → (Fin (d_ops - (d_sym - d_stab)) → ℝ) →
      (Fin d_g → ℝ) × V_S × YukawaCouplingSpace n specs := fun ij u =>
    ((eProd u).1, chartS ij.1 (eProd u).2.1, chartY ij.2 (eProd u).2.2)
  have hChartDiff : ∀ ij, DifferentiableOn ℝ (chartProd ij) (sProd ij) := fun ij => by
    have he1 : Differentiable ℝ (fun u => (eProd u).1) := differentiable_fst.comp eProd.differentiable
    have he2 : Differentiable ℝ (fun u => (eProd u).2) := differentiable_snd.comp eProd.differentiable
    have he21 : Differentiable ℝ (fun u => (eProd u).2.1) := differentiable_fst.comp he2
    have he22 : Differentiable ℝ (fun u => (eProd u).2.2) := differentiable_snd.comp he2
    have hS : DifferentiableOn ℝ (fun u => chartS ij.1 (eProd u).2.1) (sProd ij) :=
      (hDiffS ij.1).comp he21.differentiableOn fun _ hu => hu.1
    have hY : DifferentiableOn ℝ (fun u => chartY ij.2 (eProd u).2.2) (sProd ij) :=
      (hDiffY ij.2).comp he22.differentiableOn fun _ hu => hu.2
    exact he1.differentiableOn.prodMk (hS.prodMk hY)
  exact santamaria_orbit_paramsOn_le (d_ops := d_ops) (d_flav := d_sym) (d_stab := d_stab)
    (fullLagrangianAct actS) hInv hΩInv hDiff hDΩ sProd chartProd hChartDiff fun p hpD => by
      obtain ⟨i, x, hxS, gS, hgS⟩ := hCovS p hpD
      obtain ⟨j, y, hyY, gF, hgY⟩ := hCovY p hpD
      refine ⟨(i, j), eProd.symm (p.1, x, y), ?_, (gS, gF), ?_⟩
      · show (eProd (eProd.symm (p.1, x, y))).2.1 ∈ sS i ∧ (eProd (eProd.symm (p.1, x, y))).2.2 ∈ sY j
        simpa using ⟨hxS, hyY⟩
      · simp [chartProd, fullLagrangianAct, hgS, hgY]

/-- 3-generation SM full Yukawa species multiplicities `(Q, u^c, d^c, L, e^c) = (3,3,3,3,3)` and
operator specs `(Y_u, Y_d, Y_e)`. -/
def sm3Gens : Fin 5 → ℕ := fun _ => 3
def sm3YukSpecs : Fin 3 → CouplingSpec 5 := ![.dirac 0 1, .dirac 0 2, .dirac 3 4]

/-- 13-dimensional canonical SM Yukawa linear slice `(D_u, H_d^red, D_e)`: diagonal `Y_u` (`3`),
rephased Hermitian `Y_d` with real `(0,1)` and `(0,2)` entries (`7`, giving `10` quark parameters),
and diagonal `Y_e` (`3`). -/
def sm3YukawaLinearSlice :
    ((Fin 3 → ℝ) × (Fin 7 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] YukawaCouplingSpace sm3Gens sm3YukSpecs where
  toFun p a := match a with
    | ⟨0, _⟩ => Matrix.diagonal fun i => (p.1 i : ℂ)
    | ⟨1, _⟩ =>
        let v := p.2.1
        !![(v 0 : ℂ), (v 3 : ℂ), (v 4 : ℂ);
           (v 3 : ℂ), (v 1 : ℂ), (v 5 : ℂ) + (v 6 : ℂ) * Complex.I;
           (v 4 : ℂ), (v 5 : ℂ) - (v 6 : ℂ) * Complex.I, (v 2 : ℂ)]
    | ⟨2, _⟩ => Matrix.diagonal fun i => (p.2.2 i : ℂ)
  map_add' p q := funext fun a => by
    fin_cases a
    · change Matrix.diagonal (fun i => ((p.1 i + q.1 i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (p.1 i : ℂ)) + Matrix.diagonal (fun i => (q.1 i : ℂ))
      ext i j; by_cases h : i = j <;> simp [h]
    · change (!![_, _, _; _, _, _; _, _, _] : Matrix (Fin 3) (Fin 3) ℂ) = _ + _
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · change Matrix.diagonal (fun i => ((p.2.2 i + q.2.2 i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (p.2.2 i : ℂ)) + Matrix.diagonal (fun i => (q.2.2 i : ℂ))
      ext i j; by_cases h : i = j <;> simp [h]
  map_smul' r p := funext fun a => by
    fin_cases a
    · change Matrix.diagonal (fun i => ((r * p.1 i : ℝ) : ℂ)) =
        r • Matrix.diagonal (fun i => (p.1 i : ℂ))
      ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    · change (!![_, _, _; _, _, _; _, _, _] : Matrix (Fin 3) (Fin 3) ℂ) = r • _
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
    · change Matrix.diagonal (fun i => ((r * p.2.2 i : ℝ) : ℂ)) =
        r • Matrix.diagonal (fun i => (p.2.2 i : ℂ))
      ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]

/-- Canonical flavor-orbit chart of 3-gen SM Yukawa couplings meeting `sm3YukawaLinearSlice`. -/
def SM3YukawaCanonicalChart : Set (YukawaCouplingSpace sm3Gens sm3YukSpecs) :=
  {Y | ∃ (g : FlavorGroup sm3Gens) (p : (Fin 3 → ℝ) × (Fin 7 → ℝ) × (Fin 3 → ℝ)),
    flavorGroupAct g Y = sm3YukawaLinearSlice p}

private lemma flavorGroupAct_one {k m : ℕ} {n : Fin k → ℕ} {specs : Fin m → CouplingSpec k}
    (Y : YukawaCouplingSpace n specs) : flavorGroupAct (fun _ => 1) Y = Y := funext fun a => by
  unfold flavorGroupAct
  generalize specs a = s, Y a = y
  cases s with
  | dirac i j =>
      change (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ) * y * (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ = y
      simp
  | majorana i =>
      apply Subtype.ext
      have h1 : (conjUnitary (1 : Matrix.unitaryGroup (Fin (n i)) ℂ)).1 = 1 := by
        ext p q; by_cases h : p = q <;> [ (subst h; simp [conjUnitary]); simp [conjUnitary, h] ]
      change (conjUnitary (1 : Matrix.unitaryGroup (Fin (n i)) ℂ)).1 * y.1 * (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ)ᴴ = y.1
      rw [h1]; simp

/-- Non-vacuity witness: a generic CP-violating 3-gen SM Yukawa point lies in `SM3YukawaCanonicalChart`. -/
theorem sm3YukawaCanonicalChart_nonempty :
    (sm3YukawaLinearSlice (![1, 2, 3], ![1, 2, 3, 1, 1, 1, 1], ![1, 2, 3])) ∈ SM3YukawaCanonicalChart :=
  ⟨fun _ => 1, (![1, 2, 3], ![1, 2, 3, 1, 1, 1, 1], ![1, 2, 3]), flavorGroupAct_one _⟩

/-- **Concrete 3-Generation SM Santamaria Bound (`paramsOn ≤ 18`):** for ANY smooth flavor-invariant
observable readout `Φ` on the full 59-dimensional tree-level SM parameter space
`((g₁, g₂, g₃), (μ², λ), (Y_u, Y_d, Y_e))`, `paramsOn Φ D ≤ 3 + 2 + (54 - (45 - 4)) = 18`
(and `volume (Φ '' D) = 0` whenever `18 < obsDim`). -/
theorem sm3Gen_santamaria_paramsOn_le {obsDim : ℕ}
    {Φ : (Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs → Obs obsDim}
    (hInv : ∀ g p, Φ (fullLagrangianAct (fun (_ : Unit) v => v) g p) = Φ p)
    {Ω : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs)}
    (hΩInv : ∀ g p, p ∈ Ω → fullLagrangianAct (fun (_ : Unit) v => v) g p ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace sm3Gens sm3YukSpecs)}
    (hD : ∀ p ∈ D, p.2.2 ∈ SM3YukawaCanonicalChart) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 18 ∧ obsDim - 18 ≤ predictionsOn Φ D ∧ (18 < obsDim → volume (Φ '' D) = 0) := by
  let eY : (Fin 13 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) × (Fin 7 → ℝ) × (Fin 3 → ℝ)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let chartY : Unit → (Fin (54 - (45 - 4)) → ℝ) → YukawaCouplingSpace sm3Gens sm3YukSpecs :=
    fun _ => LinearMap.toContinuousLinearMap (sm3YukawaLinearSlice.comp eY.toLinearMap)
  exact full_lagrangian_santamaria_paramsOn_le (d_g := 3)
    (d_S_raw := 2) (d_S_rot := 0) (d_S_stab := 0) (d_Y_raw := 54) (d_F_rot := 45) (d_F_stab := 4)
    (by omega) (by omega) (by omega) (by omega) (fun (_ : Unit) v => v) hInv hΩInv hDiff hDΩ
    (fun _ : Unit => Set.univ) (fun _ x => x) (fun _ => differentiableOn_id)
    (fun p _ => ⟨(), p.2.1, Set.mem_univ _, (), rfl⟩)
    (fun _ : Unit => Set.univ) chartY (fun _ => (LinearMap.toContinuousLinearMap _).differentiableOn)
    (fun p hpD => let ⟨g, q, hq⟩ := hD p hpD; ⟨(), eY.symm q, Set.mem_univ _, g, by simpa [chartY] using hq⟩)

/-- **Concrete 3-Generation Minimal `SU(5)` Santamaria Bound (`paramsOn ≤ 15`):** bridges gauge
(`1`), `5_H` scalar potential (`2`), and `su5LinearSlice 3` (`30 - 18 = 12`) to prove
`paramsOn Φ D ≤ 15` for any smooth flavor-invariant minimal `SU(5)` observable readout `Φ`. -/
theorem su5_3gen_santamaria_paramsOn_le {obsDim : ℕ}
    {Φ : (Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs → Obs obsDim}
    (hInv : ∀ g p, Φ (fullLagrangianAct (fun (_ : Unit) v => v) g p) = Φ p)
    {Ω : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs)}
    (hΩInv : ∀ g p, p ∈ Ω → fullLagrangianAct (fun (_ : Unit) v => v) g p ∈ Ω)
    (hDiff : DifferentiableOn ℝ Φ Ω)
    {D : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ) × YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs)}
    (hD : ∀ p ∈ D, p.2.2 ∈ SU5CanonicalChart 3) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 15 ∧ obsDim - 15 ≤ predictionsOn Φ D ∧ (15 < obsDim → volume (Φ '' D) = 0) := by
  let eY : (Fin 12 → ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) × HermComplexMat 3) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod, finrank_hermComplexMat])
  let chartY : Unit → (Fin (30 - (18 - 0)) → ℝ) → YukawaCouplingSpace (fun _ : Fin 2 => 3) su5Specs :=
    fun _ => LinearMap.toContinuousLinearMap ((su5LinearSlice 3).comp eY.toLinearMap)
  exact full_lagrangian_santamaria_paramsOn_le (d_g := 1)
    (d_S_raw := 2) (d_S_rot := 0) (d_S_stab := 0) (d_Y_raw := 30) (d_F_rot := 18) (d_F_stab := 0)
    (by omega) (by omega) (by omega) (by omega) (fun (_ : Unit) v => v) hInv hΩInv hDiff hDΩ
    (fun _ : Unit => Set.univ) (fun _ x => x) (fun _ => differentiableOn_id)
    (fun p _ => ⟨(), p.2.1, Set.mem_univ _, (), rfl⟩)
    (fun _ : Unit => Set.univ) chartY (fun _ => (LinearMap.toContinuousLinearMap _).differentiableOn)
    (fun p hpD => let ⟨g, q, hq⟩ := hD p hpD; ⟨(), eY.symm q, Set.mem_univ _, g, by simpa [chartY] using hq⟩)

end
end SantamariaOrbitBounds

end EverythingIsALie.Foundations.Translators