/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.LeptonNumberSolver
import EverythingIsALie.Foundations.Translators.CertifiedYukawaSingletBridge
import EverythingIsALie.Lie.Representations.BranchingTables

/-!
# Branching-Derived GUT Symmetry Breaking, Certified Yukawas, and Cartan Integer-Row Solver

Derives `SU(5)` and `SO(10)` electroweak/GUT symmetry-breaking gates and neutrino-mass verdicts
algorithmically from subgroup branching (`BranchingTables`) and certified Freudenthal–Racah–Speiser
trilinear invariants (`CertifiedYukawaSingletBridge`), backed by `IntegerRowDuality`:
1. Canonical `SU(5)` and `SO(10)` highest weights, classifiers, and branching predicates.
2. **Vacuum assumption caveat:** passing the branching gate proves a Standard-Model-preserving
   breaking direction exists in the scalar representation, not that the scalar potential's global
   minimum selects it; GUT models are scored **assuming the Standard-Model-preserving vacuum**,
   with every heavy breaking scale (`M_GUT`; and `M_{B-L}` for `SO(10)`) counted as a free dial.
3. **GUT-gauge-linked Cartan parametrization:** heavy GUT gauge bosons connect every SM component
   inside a GUT multiplet `R`, so component charges must NOT float independently: any global
   Abelian charge difference between components of `R` lies in the broken Cartan generators
   (`q(R, 2Y) = q(R) + 2Y · q_{2Y}` for `SU(5)`;
   `q(R, 2Y, B-L) = q(R) + 2Y · q_{2Y} + (B-L) · q_{B-L}` for `SO(10)`).
4. Two-sided `IntegerRowDuality` solver (`analyzeSU5LeptonNumber`, `analyzeSO10LeptonNumber`),
   universal Abelian soundness (`gutIntRowComb_rules_out_all_abelian_symmetries`), automatic
   discovery of Witten's 1980 two-loop `SO(10)` mechanism (`16 + 10_H + 16_H + 45_H`), and the
   floating-components counterexample (`witten_floating_components_counterexample`).
-/

open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Lie.WeylDimension (toRatVec)

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ## 1. Canonical `SU(5)` and `SO(10)` Highest Weights & Branching Predicates -/

abbrev hwSU5_10bar  : HighestWeight := [1, 1, 1]
abbrev hwSU5_15bar  : HighestWeight := [2, 2, 2, 2, 0]
abbrev hwSU5_75     : HighestWeight := [2, 2, 1, 0, 0]
abbrev hwSO10_1     : HighestWeight := [0, 0, 0, 0, 0]
abbrev hwSO10_16bar : HighestWeight := toRatVec 2 [1, 1, 1, 1, -1]
abbrev hwSO10_45    : HighestWeight := [1, 1, 0, 0, 0]
abbrev hwSO10_54    : HighestWeight := [2, 0, 0, 0, 0]
abbrev hwSO10_210   : HighestWeight := [1, 1, 1, 1, 0]

inductive SU5RepTag where
  | r1 | r5 | r5bar | r10 | r10bar | r15 | r15bar | r24 | r45 | r45bar | r75
  deriving DecidableEq, Repr

inductive SO10RepTag where
  | r1 | r10 | r16 | r16bar | r45 | r54 | r120 | r126 | r126bar | r210
  deriving DecidableEq, Repr

/-- Classify a Euclidean `SU(5)` highest weight via its normalized partition `suNormPart 5`. -/
def classifySU5Rep (lam : HighestWeight) : Option SU5RepTag :=
  match suNormPart 5 lam with
  | [0, 0, 0, 0, 0] => some .r1    | [1, 0, 0, 0, 0] => some .r5
  | [1, 1, 1, 1, 0] => some .r5bar | [1, 1, 0, 0, 0] => some .r10
  | [1, 1, 1, 0, 0] => some .r10bar | [2, 0, 0, 0, 0] => some .r15
  | [2, 2, 2, 2, 0] => some .r15bar | [2, 1, 1, 1, 0] => some .r24
  | [2, 2, 1, 1, 0] => some .r45   | [2, 1, 1, 0, 0] => some .r45bar
  | [2, 2, 1, 0, 0] => some .r75   | _ => none

/-- Classify a Euclidean `SO(10)` highest weight via its dominant Weyl representative. -/
def classifySO10Rep (lam : HighestWeight) : Option SO10RepTag :=
  let w := normWeight (posRootsOf (.so 10)) lam
  if w == [0, 0, 0, 0, 0] then some .r1 else if w == [1, 0, 0, 0, 0] then some .r10
  else if w == hwSO10Spinor then some .r16 else if w == hwSO10_16bar then some .r16bar
  else if w == hwSO10_45 then some .r45 else if w == hwSO10_54 then some .r54
  else if w == hwSO10_120 then some .r120 else if w == hwSO10_126 then some .r126
  else if w == hwSO10_126bar then some .r126bar else if w == hwSO10_210 then some .r210 else none

def SU5RepTag.conj : SU5RepTag → SU5RepTag
  | .r5 => .r5bar | .r5bar => .r5 | .r10 => .r10bar | .r10bar => .r10
  | .r15 => .r15bar | .r15bar => .r15 | .r45 => .r45bar | .r45bar => .r45 | t => t

def SO10RepTag.conj : SO10RepTag → SO10RepTag
  | .r16 => .r16bar | .r16bar => .r16 | .r126 => .r126bar | .r126bar => .r126 | t => t

/-- `SU(5)` branching predicates (`SU(5) ⊃ G_SM` in `BranchingTables`). -/
def SU5RepTag.hasSMSinglet : SU5RepTag → Bool | .r24 | .r75 => true | _ => false
def SU5RepTag.hasEWDoublet : SU5RepTag → Bool | .r5 | .r5bar | .r45 | .r45bar => true | _ => false
def SU5RepTag.hasNonCustodialTriplet : SU5RepTag → Bool | .r15 | .r15bar | .r24 => true | _ => false
def SU5RepTag.neutralVevTwoYs : SU5RepTag → List ℤ
  | .r1 => [0] | .r5 => [1] | .r5bar => [-1] | .r15 => [2] | .r15bar => [-2]
  | .r24 => [0] | .r45 => [1] | .r45bar => [-1] | .r75 => [0] | .r10 | .r10bar => []

/-- `SO(10)` branching predicates (`SO(10) ⊃ SU(5) × U(1)_X ⊃ G_SM` in `BranchingTables`). -/
def SO10RepTag.hasGUTSinglet : SO10RepTag → Bool | .r45 | .r54 | .r210 => true | _ => false
def SO10RepTag.hasBmLSinglet : SO10RepTag → Bool | .r16 | .r16bar | .r126 | .r126bar => true | _ => false
def SO10RepTag.hasEWDoublet : SO10RepTag → Bool | .r10 | .r120 | .r16 | .r16bar | .r126 | .r126bar => true | _ => false
def SO10RepTag.hasNonCustodialTriplet : SO10RepTag → Bool | .r45 | .r54 | .r126 | .r126bar | .r210 => true | _ => false

/-- `(twoY, B-L)` charges of SM-preserving / EW-breaking neutral components in `SO(10)` irreps
(`B - L = (2 · twoY - X) / 5` from `BranchingTables.so10ToSU5_*`). -/
def SO10RepTag.smPreservingVevs : SO10RepTag → List (ℤ × ℤ)
  | .r1 | .r45 | .r210 => [(0, 0)]
  | .r10 | .r120 => [(1, 0), (-1, 0)]
  | .r16 => [(0, 1), (-1, -1)] | .r16bar => [(0, -1), (1, 1)]
  | .r54 => [(0, 0), (2, 0), (-2, 0)]
  | .r126 => [(0, 2), (1, 0), (-1, 0), (-2, -2)]
  | .r126bar => [(0, -2), (1, 0), (-1, 0), (2, 2)]

def su5ScalarHasSMSinglet (lam : HighestWeight) : Bool := (classifySU5Rep lam).any SU5RepTag.hasSMSinglet
def su5ScalarHasEWDoublet (lam : HighestWeight) : Bool := (classifySU5Rep lam).any SU5RepTag.hasEWDoublet
def su5ScalarHasNonCustodialTriplet (lam : HighestWeight) : Bool := (classifySU5Rep lam).any SU5RepTag.hasNonCustodialTriplet
def so10ScalarHasGUTSinglet (lam : HighestWeight) : Bool := (classifySO10Rep lam).any SO10RepTag.hasGUTSinglet
def so10ScalarHasBmLSinglet (lam : HighestWeight) : Bool := (classifySO10Rep lam).any SO10RepTag.hasBmLSinglet
def so10ScalarHasEWDoublet (lam : HighestWeight) : Bool := (classifySO10Rep lam).any SO10RepTag.hasEWDoublet
def so10ScalarHasNonCustodialTriplet (lam : HighestWeight) : Bool := (classifySO10Rep lam).any SO10RepTag.hasNonCustodialTriplet

/-! ## 2. Fast Classified Trilinear Singlets & Kernel Certification Against Freudenthal–Racah–Speiser -/

private def matchUnordered3 {α : Type*} [BEq α] (a b c x y z : α) : Bool :=
  (a == x && ((b == y && c == z) || (b == z && c == y))) ||
  (a == y && ((b == x && c == z) || (b == z && c == x))) ||
  (a == z && ((b == x && c == y) || (b == y && c == x)))

def su5HasTrilinearTag (a b c : SU5RepTag) : Bool :=
  if a == .r1 then b == c.conj else if b == .r1 then a == c.conj else if c == .r1 then a == b.conj
  else let m := matchUnordered3 a b c
    m .r5bar .r10 .r5bar || m .r5 .r10bar .r5 || m .r10 .r10 .r5 || m .r10bar .r10bar .r5bar ||
    m .r5bar .r5bar .r15 || m .r5 .r5 .r15bar || m .r5bar .r24 .r5 ||
    m .r10 .r10 .r45 || m .r10bar .r10bar .r45bar || m .r5bar .r10 .r45bar || m .r5 .r10bar .r45 ||
    m .r5 .r45bar .r24 || m .r5bar .r45 .r24 || m .r5 .r45bar .r75 || m .r5bar .r45 .r75 ||
    m .r24 .r24 .r24 || m .r24 .r24 .r75 || m .r75 .r75 .r75 || m .r15 .r15bar .r24 ||
    m .r10 .r10bar .r24 || m .r10 .r10bar .r75

def so10HasTrilinearTag (a b c : SO10RepTag) : Bool :=
  if a == .r1 then b == c.conj else if b == .r1 then a == c.conj else if c == .r1 then a == b.conj
  else let m := matchUnordered3 a b c
    m .r16 .r16 .r10 || m .r16 .r16 .r120 || m .r16 .r16 .r126bar ||
    m .r16bar .r16bar .r10 || m .r16bar .r16bar .r120 || m .r16bar .r16bar .r126 ||
    m .r16 .r16bar .r45 || m .r16 .r16bar .r210 ||
    m .r10 .r10 .r54 || m .r10 .r45 .r120 || m .r10 .r120 .r210 ||
    m .r10 .r126 .r210 || m .r10 .r126bar .r210 ||
    m .r45 .r45 .r54 || m .r45 .r45 .r210 || m .r45 .r126 .r126bar || m .r210 .r126 .r126bar ||
    m .r54 .r54 .r54 || m .r210 .r210 .r210

/-- Kernel certification of `repDim` and `factorHasCertifiedTrilinearSinglet` on all canonical `SU(5)`
and `SO(10)` irreps and Yukawa/scalar-cubic invariants. -/
theorem gut_dims_and_trilinears_certified :
    (repDim (.su 5) hwTrivial = 1 ∧ repDim (.su 5) hwSUFund = 5 ∧ repDim (.su 5) (hwSUAntifund 5) = 5 ∧
     repDim (.su 5) hwSUAntisym2 = 10 ∧ repDim (.su 5) hwSU5_10bar = 10 ∧ repDim (.su 5) hwSUSym2 = 15 ∧
     repDim (.su 5) hwSU5_15bar = 15 ∧ repDim (.su 5) (hwSUAdjoint 5) = 24 ∧ repDim (.su 5) hwSU5_45 = 45 ∧
     repDim (.su 5) hwSU5_45bar = 45 ∧ repDim (.su 5) hwSU5_75 = 75) ∧
    (repDim (.so 10) hwSO10_1 = 1 ∧ repDim (.so 10) hwSO10_10 = 10 ∧ repDim (.so 10) hwSO10Spinor = 16 ∧
     repDim (.so 10) hwSO10_16bar = 16 ∧ repDim (.so 10) hwSO10_45 = 45 ∧ repDim (.so 10) hwSO10_54 = 54 ∧
     repDim (.so 10) hwSO10_120 = 120 ∧ repDim (.so 10) hwSO10_126 = 126 ∧
     repDim (.so 10) hwSO10_126bar = 126 ∧ repDim (.so 10) hwSO10_210 = 210) ∧
    (factorHasCertifiedTrilinearSinglet (.su 5) (hwSUAntifund 5) hwSUAntisym2 (hwSUAntifund 5) = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) hwSUAntisym2 hwSUAntisym2 hwSUFund = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) (hwSUAntifund 5) hwTrivial hwSUFund = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) (hwSUAntifund 5) (hwSUAntifund 5) hwSUSym2 = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) (hwSUAntifund 5) (hwSUAdjoint 5) hwSUFund = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) hwSUFund hwSUFund hwSU5_15bar = true ∧
     factorHasCertifiedTrilinearSinglet (.su 5) (hwSUAntifund 5) (hwSUAntifund 5) hwSUFund = false) ∧
    (factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_10 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_120 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_126bar = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10_16bar hwSO10_16bar hwSO10_10 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10_16bar hwSO10_16bar hwSO10_126 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10_16bar hwSO10_45 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10_16bar hwSO10_210 = true ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10Spinor = false ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_16bar = false ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_45 = false ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_54 = false ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_126 = false ∧
     factorHasCertifiedTrilinearSinglet (.so 10) hwSO10Spinor hwSO10Spinor hwSO10_210 = false) := by
  decide +kernel

/-! ## 3. GUT-Gauge-Linked Cartan Constraint Rows and Two-Sided Integer-Row Solver -/

private def gutScalarLegs {α : Type*} (conjTag : α → α) (scTags : List (Bool × α)) : List (ℕ × Bool × α) :=
  (List.range scTags.length).flatMap fun j => match scTags[j]? with
    | none => [] | some (isR, tag) => if isR then [(j, false, tag)] else [(j, false, tag), (j, true, conjTag tag)]

private def legTerm (nF : ℕ) (l : ℕ × Bool × α) : ℕ × ℤ := (nF + l.1, if l.2.1 then -1 else 1)

private def gutOperatorRows {α : Type*} [BEq α] (conjTag : α → α) (hasTri : α → α → α → Bool)
    (isAntisymSame : α → α → Bool) (fTags : List α) (scTags : List (Bool × α)) (nCols : ℕ) : List (List ℤ) :=
  let nF := fTags.length; let legs := gutScalarLegs conjTag scTags
  let yukRows := (List.range nF).flatMap fun i => (List.range nF).flatMap fun j =>
    if i ≤ j then match fTags[i]?, fTags[j]? with
      | some t1, some t2 =>
          (if t1 == conjTag t2 && !(i == j && isAntisymSame t1 t1) then [buildIntRow nCols [(i, 1), (j, 1)]] else []) ++
          legs.filterMap fun l => if hasTri t1 t2 l.2.2 && !(i == j && isAntisymSame t1 l.2.2)
            then some (buildIntRow nCols [(i, 1), (j, 1), legTerm nF l]) else none
      | _, _ => [] else []
  let quadRows := (List.range legs.length).flatMap fun a => (List.range legs.length).flatMap fun b =>
    if a ≤ b then match legs[a]?, legs[b]? with
      | some la, some lb => if la.2.2 == conjTag lb.2.2 then [buildIntRow nCols [legTerm nF la, legTerm nF lb]] else []
      | _, _ => [] else []
  let cubRows := (List.range legs.length).flatMap fun a => (List.range legs.length).flatMap fun b =>
    if a ≤ b then (List.range legs.length).flatMap fun c =>
      if b ≤ c then match legs[a]?, legs[b]?, legs[c]? with
        | some la, some lb, some lc =>
            if hasTri la.2.2 lb.2.2 lc.2.2 && !(la == lb && isAntisymSame la.2.2 lc.2.2) &&
               !(lb == lc && isAntisymSame lb.2.2 la.2.2) then [buildIntRow nCols [legTerm nF la, legTerm nF lb, legTerm nF lc]]
            else []
        | _, _, _ => [] else [] else []
  yukRows ++ quadRows ++ cubRows

/-- Exact `SU(5)` Cartan-linked integer constraint rows over `[qF_0..qF_{nF-1}, qS_0..qS_{nS-1}, q_{2Y}]`. -/
def su5ConstraintRows (m : LieModelSpec) (hG : m.gauge = su5Group) : Option (List (List ℤ)) :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  match m.fermions.mapM (fun f => classifySU5Rep (f.reps i0)),
        m.scalars.mapM (fun s => (classifySU5Rep (s.reps i0)).map fun t => (s.isReal, t)) with
  | some fTags, some scTags =>
      let nF := fTags.length; let nS := scTags.length; let nCols := nF + nS + 1
      let opRows := gutOperatorRows SU5RepTag.conj su5HasTrilinearTag (fun _ _ => false) fTags scTags nCols
      let vevRows := (List.range nS).flatMap fun j => match scTags[j]? with
        | none => [] | some (_, tag) => tag.neutralVevTwoYs.map fun twoY => buildIntRow nCols [(nF + j, 1), (nF + nS, twoY)]
      some (opRows ++ vevRows)
  | _, _ => none

/-- Exact `SO(10)` Cartan-linked integer constraint rows over `[qF_0..qF_{nF-1}, qS_0..qS_{nS-1}, q_{2Y}, q_{B-L}]`. -/
def so10ConstraintRows (m : LieModelSpec) (hG : m.gauge = so10Group) : Option (List (List ℤ)) :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  match m.fermions.mapM (fun f => classifySO10Rep (f.reps i0)),
        m.scalars.mapM (fun s => (classifySO10Rep (s.reps i0)).map fun t => (s.isReal, t)) with
  | some fTags, some scTags =>
      let nF := fTags.length; let nS := scTags.length; let nCols := nF + nS + 2
      let isAntisym (a c : SO10RepTag) : Bool := (a == .r16 || a == .r16bar) && c == .r120
      let opRows := gutOperatorRows SO10RepTag.conj so10HasTrilinearTag isAntisym fTags scTags nCols
      let vevRows := (List.range nS).flatMap fun j => match scTags[j]? with
        | none => [] | some (_, tag) => tag.smPreservingVevs.map fun p => buildIntRow nCols [(nF + j, 1), (nF + nS, p.1), (nF + nS + 1, p.2)]
      some (opRows ++ vevRows)
  | _, _ => none

/-- Majorana target `2 q(L) = 2 q(5̄) - 2 q_{2Y}` for `5̄` at fermion index `i5` in `SU(5)`. -/
def su5MajoranaTarget (nF nS i5 : ℕ) : List ℤ := buildIntRow (nF + nS + 1) [(i5, 2), (nF + nS, -2)]
/-- Majorana target `2 q(L) = 2 q(16) - 2 q_{2Y} - 2 q_{B-L}` for `16` at fermion index `i16` in `SO(10)`. -/
def so10MajoranaTarget (nF nS i16 : ℕ) : List ℤ := buildIntRow (nF + nS + 2) [(i16, 2), (nF + nS, -2), (nF + nS + 1, -2)]

inductive GUTAbelianAnalysis where
  | majoranaForbiddenU1 (qVec : List ℤ)
  | majoranaForbiddenZd (d : ℕ) (qVec : List ℤ)
  | majoranaExplicitCert (lIdx : ℕ) (y : List ℤ)
  | undecided
  deriving DecidableEq, Repr

def GUTAbelianAnalysis.isU1Forbidden : GUTAbelianAnalysis → Bool | .majoranaForbiddenU1 _ => true | _ => false
def GUTAbelianAnalysis.isExplicitCert : GUTAbelianAnalysis → Bool | .majoranaExplicitCert _ _ => true | _ => false

private def gutDotInt (u v : List ℤ) : ℤ := (List.zipWith (· * ·) u v).sum

/-- Two-sided `IntegerRowDuality` solver over GUT Cartan-linked constraint rows. -/
def solveGUTMajoranaAbelian (rows : List (List ℤ)) (targets : List (ℕ × List ℤ)) (nCols : ℕ) : GUTAbelianAnalysis :=
  if targets.isEmpty then .undecided
  else
    let hnf := hnfWithTransform (compressIntRows rows) nCols
    let basis := nullspaceBasisFromHnf hnf nCols
    let checkU1 (v : List ℤ) : Bool := rows.all (fun r => gutDotInt r v == 0) && targets.all (fun p => gutDotInt p.2 v != 0)
    match basis.find? checkU1 with
    | some qVec => .majoranaForbiddenU1 qVec
    | none =>
        let sumPos := basis.foldl (fun acc v =>
          let v' := match targets.head? with | some p => if gutDotInt p.2 v < 0 then v.map (- ·) else v | none => v
          List.zipWith (· + ·) acc v') (List.replicate nCols 0)
        if checkU1 sumPos then .majoranaForbiddenU1 sumPos
        else match targets.findSome? (fun p => match solveFromHnf rows hnf p.2 with | .inIntSpan y => some (p.1, y) | _ => none) with
          | some (lIdx, y) => .majoranaExplicitCert lIdx y
          | none =>
              match targets.findSome? (fun p => match solveFromHnf rows hnf p.2 with
                | .inRatNotIntSpan d qVec =>
                    let dz : ℤ := (d : ℤ)
                    if decide (2 ≤ d) && rows.all (fun r => Int.emod (gutDotInt r qVec) dz == 0) &&
                       targets.all (fun t => Int.emod (gutDotInt t.2 qVec) dz != 0) then some (d, qVec) else none
                | _ => none) with
              | some (d, qVec) => .majoranaForbiddenZd d qVec | none => .undecided

def analyzeSU5LeptonNumber (m : LieModelSpec) (hG : m.gauge = su5Group) : GUTAbelianAnalysis :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let i5s := (List.range m.fermions.length).filter fun i => match m.fermions[i]? with | some f => classifySU5Rep (f.reps i0) == some .r5bar | none => false
  match su5ConstraintRows m hG with
  | none => .undecided
  | some rows => solveGUTMajoranaAbelian rows (i5s.map fun i5 => (i5, su5MajoranaTarget m.fermions.length m.scalars.length i5)) (m.fermions.length + m.scalars.length + 1)

def analyzeSO10LeptonNumber (m : LieModelSpec) (hG : m.gauge = so10Group) : GUTAbelianAnalysis :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let i16s := (List.range m.fermions.length).filter fun i => match m.fermions[i]? with | some f => classifySO10Rep (f.reps i0) == some .r16 | none => false
  match so10ConstraintRows m hG with
  | none => .undecided
  | some rows => solveGUTMajoranaAbelian rows (i16s.map fun i16 => (i16, so10MajoranaTarget m.fermions.length m.scalars.length i16)) (m.fermions.length + m.scalars.length + 2)

/-! ## 4. Universal GUT Abelian Soundness Theorem & Witten 1980 Counterexample -/

private lemma rowEvalG_su5Target {G : Type*} [AddCommGroup G] (nF nS i5 : ℕ) (hi5 : i5 < nF) (q : ℕ → G) :
    rowEvalG (su5MajoranaTarget nF nS i5) q = (2 : ℤ) • (q i5 - q (nF + nS)) := by
  have hlen : (su5MajoranaTarget nF nS i5).length = nF + nS + 1 := by simp [su5MajoranaTarget, buildIntRow]
  unfold rowEvalG; rw [hlen]
  have hget : ∀ k ∈ Finset.range (nF + nS + 1), (su5MajoranaTarget nF nS i5).getD k 0 • q k =
      (if k = i5 then (2 : ℤ) • q i5 else 0) + (if k = nF + nS then (-2 : ℤ) • q (nF + nS) else 0) := by
    intro k hk; have hk' : k < nF + nS + 1 := Finset.mem_range.mp hk
    simp only [su5MajoranaTarget, buildIntRow, List.getD, List.getElem?_map, List.getElem?_range hk',
      Option.map_some, Option.getD_some, List.foldl_cons, List.foldl_nil, beq_iff_eq]
    split_ifs <;> first | omega | (try subst_vars; simp)
  rw [Finset.sum_congr rfl hget, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, show i5 < nF + nS + 1 by omega, show nF + nS < nF + nS + 1 by omega, ↓reduceIte]
  rw [smul_sub, neg_zsmul, sub_eq_add_neg]

private lemma rowEvalG_so10Target {G : Type*} [AddCommGroup G] (nF nS i16 : ℕ) (hi16 : i16 < nF) (q : ℕ → G) :
    rowEvalG (so10MajoranaTarget nF nS i16) q = (2 : ℤ) • (q i16 - q (nF + nS) - q (nF + nS + 1)) := by
  have hlen : (so10MajoranaTarget nF nS i16).length = nF + nS + 2 := by simp [so10MajoranaTarget, buildIntRow]
  unfold rowEvalG; rw [hlen]
  have hget : ∀ k ∈ Finset.range (nF + nS + 2), (so10MajoranaTarget nF nS i16).getD k 0 • q k =
      (if k = i16 then (2 : ℤ) • q i16 else 0) +
      ((if k = nF + nS then (-2 : ℤ) • q (nF + nS) else 0) + (if k = nF + nS + 1 then (-2 : ℤ) • q (nF + nS + 1) else 0)) := by
    intro k hk; have hk' : k < nF + nS + 2 := Finset.mem_range.mp hk
    simp only [so10MajoranaTarget, buildIntRow, List.getD, List.getElem?_map, List.getElem?_range hk',
      Option.map_some, Option.getD_some, List.foldl_cons, List.foldl_nil, beq_iff_eq]
    split_ifs <;> first | omega | (try subst_vars; simp)
  rw [Finset.sum_congr rfl hget, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, show i16 < nF + nS + 2 by omega, show nF + nS < nF + nS + 2 by omega,
    show nF + nS + 1 < nF + nS + 2 by omega, ↓reduceIte]
  rw [smul_sub, smul_sub, neg_zsmul, neg_zsmul]; abel

/-- **Master GUT Abelian Soundness Theorem:** any verified `checkIntRowComb` certificate over
Cartan-linked `SU(5)` or `SO(10)` constraint rows forces `2 • q_L = 0` in EVERY `[AddCommGroup G]`
(ruling out all `U(1)` and discrete `ℤ_n` symmetries). -/
theorem gutIntRowComb_rules_out_all_abelian_symmetries {G : Type*} [AddCommGroup G] :
    (∀ (rows : List (List ℤ)) (y : List ℤ) (nF nS i5 : ℕ) (q : ℕ → G),
      i5 < nF → (∀ r ∈ rows, r.length = nF + nS + 1) → (∀ r ∈ rows, rowEvalG r q = 0) →
      checkIntRowComb rows y (su5MajoranaTarget nF nS i5) = true → (2 : ℤ) • (q i5 - q (nF + nS)) = 0) ∧
    (∀ (rows : List (List ℤ)) (y : List ℤ) (nF nS i16 : ℕ) (q : ℕ → G),
      i16 < nF → (∀ r ∈ rows, r.length = nF + nS + 2) → (∀ r ∈ rows, rowEvalG r q = 0) →
      checkIntRowComb rows y (so10MajoranaTarget nF nS i16) = true →
      (2 : ℤ) • (q i16 - q (nF + nS) - q (nF + nS + 1)) = 0) := by
  constructor
  · intro rows y nF nS i5 q hi5 hlen hrows hchk
    have h0 := rowEvalG_eq_zero_of_checkIntRowComb rows y (su5MajoranaTarget nF nS i5) q
      (fun r hr => by simp [su5MajoranaTarget, buildIntRow, hlen r hr]) hrows hchk
    rwa [rowEvalG_su5Target nF nS i5 hi5 q] at h0
  · intro rows y nF nS i16 q hi16 hlen hrows hchk
    have h0 := rowEvalG_eq_zero_of_checkIntRowComb rows y (so10MajoranaTarget nF nS i16) q
      (fun r hr => by simp [so10MajoranaTarget, buildIntRow, hlen r hr]) hrows hchk
    rwa [rowEvalG_so10Target nF nS i16 hi16 q] at h0

/-! ## 5. Concrete Broken `SU(5)` / `SO(10)` Models, Witten 1980 Discovery, & Counterexample -/

def su5BrokenModel : LieModelSpec :=
  ⟨su5Group, 0, su5Spec, [], [⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩]⟩
def su5BrokenNuRModel : LieModelSpec :=
  ⟨su5Group, 0, su5Spec ++ [⟨![hwTrivial], Fin.elim0⟩], [],
   [⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩]⟩
def su5Broken15HModel : LieModelSpec :=
  ⟨su5Group, 0, su5Spec, [],
   [⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩, ⟨false, ![hwSUSym2], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩]⟩
def su5Broken24FModel : LieModelSpec :=
  ⟨su5Group, 0, su5Spec ++ [⟨![hwSUAdjoint 5], Fin.elim0⟩], [],
   [⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩]⟩
/-- Broken 1-gen `SO(10)` (`16 + 10_H + 126̄_H + 45_H`). Note: the `SO(10)` `10_H + 126̄_H + 45_H`
path to `G_{3221}` has a tachyonic vacuum at tree level and requires one-loop corrections to
stabilize (Bertolini, Di Luzio, and Malinský 2010); this is covered by the Standard-Model-preserving
vacuum assumption. -/
def so10Realistic1Gen : LieModelSpec :=
  ⟨so10Group, 0, so10Spec, [],
   [⟨true, ![hwSO10_10], Fin.elim0, Fin.elim0⟩, ⟨false, ![hwSO10_126bar], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSO10_45], Fin.elim0, Fin.elim0⟩]⟩
/-- Witten 1980 broken 1-gen `SO(10)` (`16 + 10_H + 16_H + 45_H`). Note: the `SO(10)`
`10_H + 16_H + 45_H` path to `G_{3221}` has a tachyonic vacuum at tree level and requires one-loop
corrections to stabilize (Bertolini, Di Luzio, and Malinský 2010); this is covered by the
Standard-Model-preserving vacuum assumption. -/
def so10Witten1Gen : LieModelSpec :=
  ⟨so10Group, 0, so10Spec, [],
   [⟨true, ![hwSO10_10], Fin.elim0, Fin.elim0⟩, ⟨false, ![hwSO10Spinor], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSO10_45], Fin.elim0, Fin.elim0⟩]⟩
def so10NoYukawa1Gen : LieModelSpec :=
  ⟨so10Group, 0, so10Spec, [], [⟨false, ![hwSO10Spinor], Fin.elim0, Fin.elim0⟩, ⟨true, ![hwSO10_45], Fin.elim0, Fin.elim0⟩]⟩

private lemma exists_u1_of_isU1 {a : GUTAbelianAnalysis} (h : a.isU1Forbidden = true) : ∃ q, a = .majoranaForbiddenU1 q := by
  cases a with | majoranaForbiddenU1 q => exact ⟨q, rfl⟩ | _ => simp [GUTAbelianAnalysis.isU1Forbidden] at h
private lemma exists_cert_of_isCert {a : GUTAbelianAnalysis} (h : a.isExplicitCert = true) : ∃ i y, a = .majoranaExplicitCert i y := by
  cases a with | majoranaExplicitCert i y => exact ⟨i, y, rfl⟩ | _ => simp [GUTAbelianAnalysis.isExplicitCert] at h

/-- **Kernel-Verified Two-Sided GUT Solver Suite:** verifies `SU(5)` (`24_H`-broken `U(1)_{B-L}`
witness, `1_F`, `15_H`, `24_F` Majorana certs) and `SO(10)` (`10_H + 126̄_H + 45_H`, Witten 1980
`10_H + 16_H + 45_H` two-loop mechanism discovered automatically, and `16_H + 45_H` `U(1)` witness). -/
theorem gut_abelian_solver_suite :
    (∃ q, analyzeSU5LeptonNumber su5BrokenModel rfl = .majoranaForbiddenU1 q) ∧ (∃ i y, analyzeSU5LeptonNumber su5BrokenNuRModel rfl = .majoranaExplicitCert i y) ∧
    (∃ i y, analyzeSU5LeptonNumber su5Broken15HModel rfl = .majoranaExplicitCert i y) ∧ (∃ i y, analyzeSU5LeptonNumber su5Broken24FModel rfl = .majoranaExplicitCert i y) ∧
    (∃ i y, analyzeSO10LeptonNumber so10Realistic1Gen rfl = .majoranaExplicitCert i y) ∧ (∃ i y, analyzeSO10LeptonNumber so10Witten1Gen rfl = .majoranaExplicitCert i y) ∧
    (∃ q, analyzeSO10LeptonNumber so10NoYukawa1Gen rfl = .majoranaForbiddenU1 q) :=
  ⟨exists_u1_of_isU1 (by decide +kernel), exists_cert_of_isCert (by decide +kernel), exists_cert_of_isCert (by decide +kernel),
   exists_cert_of_isCert (by decide +kernel), exists_cert_of_isCert (by decide +kernel), exists_cert_of_isCert (by decide +kernel), exists_u1_of_isU1 (by decide +kernel)⟩

/-- **Witten 1980 Floating-Components Counterexample:**
1. Under the true GUT-gauge-linked Cartan parametrization (`so10ConstraintRows so10Witten1Gen`),
   an explicit integer row combination certifies `2 • (q(16) - q_{2Y} - q_{B-L}) = 0` in every
   `[AddCommGroup G]`, proving no `U(1)` or `ℤ_n` symmetry forbids Majorana mass (Witten 1980).
2. If instead the SM components `(L, ν^c, H_u, H_d, S_{16}, H_{16})` float independently (ignoring
   heavy `SO(10)` gauge-boson linkage), the SM-level operator/VEV rows admit `[1, -1, 0, 0, 0, 0]`
   (`2 q(L) = 2 ≠ 0`), which would falsely forbid Majorana neutrino mass. -/
theorem witten_floating_components_counterexample :
    (∃ rows y, so10ConstraintRows so10Witten1Gen rfl = some rows ∧
      checkIntRowComb rows y (so10MajoranaTarget 1 3 0) = true ∧
      ∀ (G : Type) [AddCommGroup G] (q : ℕ → G),
        (∀ r ∈ rows, rowEvalG r q = 0) → (2 : ℤ) • (q 0 - q 4 - q 5) = 0) ∧
    (let smFloatRows : List (List ℤ) :=
       [[1, 1, 1, 0, 0, 0], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
     let fakeU1 : List ℤ := [1, -1, 0, 0, 0, 0]
     smFloatRows.all (fun r => gutDotInt r fakeU1 == 0) = true ∧
     gutDotInt [2, 0, 0, 0, 0, 0] fakeU1 = 2) := by
  constructor
  · have hok : (match so10ConstraintRows so10Witten1Gen rfl with
        | none => false
        | some rows => rows.all (fun r => r.length == 6) &&
            match solveIntRowSpan rows (so10MajoranaTarget 1 3 0) with | .inIntSpan _ => true | _ => false) = true := by
      decide +kernel
    cases hrows : so10ConstraintRows so10Witten1Gen rfl with
    | none => simp [hrows] at hok
    | some rows =>
        rw [hrows] at hok; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
        cases hsol : solveIntRowSpan rows (so10MajoranaTarget 1 3 0) with
        | inIntSpan y =>
            have hy : checkIntRowComb rows y (so10MajoranaTarget 1 3 0) = true :=
              solveFromHnf_inIntSpan_sound rows _ _ y hsol
            exact ⟨rows, y, rfl, hy, fun G _ q hq =>
              gutIntRowComb_rules_out_all_abelian_symmetries.2 rows y 1 3 0 q (by decide) hok.1 hq hy⟩
        | inRatNotIntSpan _ _ => simp [hsol] at hok
        | notInRatSpan => simp [hsol] at hok
  · decide +kernel

end EverythingIsALie.Foundations.Translators