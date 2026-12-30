/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Lie.Representations.BranchingTables
import EverythingIsALie.Translators.Models.GUTThresholdUnification.OneStepFailureAndParams

/-!
# First-Principles SM-Fragment Branchings and `SO(10)` Intermediate Gauge Beta Functions

Derives the exact Standard Model `SU(3)_c × SU(2)_L × U(1)_Y` decompositions and 1-loop gauge
beta-function shifts `(Δb₁, Δb₂, Δb₃)` (GUT normalization `k_Y = 3/5`) for EVERY scalar
representation appearing in `su5FamilyModels` (`5_H, 15_H, 24_H, 45_H`) and `so10FamilyModels`
(`10_H, 16_H, 126̄_H, 45_H, 54_H, 120_H, 210_H`):

1. **Extended `SU(5)` and `SO(10)` Branching Tables (`1, 5, 10, 15, 24, 40, 45, 50, 75` and
   `10, 16, 45, 54, 120, 126̄, 210`):** extends `BranchingTables` and proves by kernel reduction
   that EVERY multiplet satisfies exact dimension conservation, hypercharge tracelessness
   `Tr(Y) = 0`, and exact GUT Dynkin equality `T₁^{GUT} = T₂ = T₃ = T_G(R)` (ruling out any
   hand-entered table error).
2. **Pure-Data Scalar Fragment Specifications (`SMFragmentSpec`, zero `Prop` fields):**
   records real vs. complex reality (`r_S = 1/2` vs. `1`), Goldstone status, SM Higgs doublet
   status, and tree-level proton-decay mediation (`(3, 1, -1/3)` and `(3, 3, -1/3)`), assigning
   each fragment an explicit three-tier lower mass floor:
   - uncolored singly- or neutrally-charged scalars (`dimSU3 = 1`, `max |Q| < 2`): formal lower bound
     `M ≥ M_Z` (`τ_min = 0`);
   - colored non-mediating scalars (`dimSU3 > 1`) and uncolored doubly-charged scalars
     (`max |Q| = |Y| + (dimSU2 − 1)/2 ≥ 2`, such as `D3(1, 3, 1)`): LHC collider floor `M ≥ 1 TeV`
     (`τ_min = 39/100`);
   - colored proton-decay mediators (`(3, 1, -1/3)` and `(3, 3, -1/3)`): `M_T ≥ 10^{12} GeV`
     (`τ_min = 92/25 = 3.68`).
   Verifies exact real-dof conservation and exact `Δb₁ = Δb₂ = Δb₃` summation across every
   complete `SU(5)` scalar multiplet.
3. **First-Principles `SO(10)` Intermediate Gauge Chains (`G_{422D}`, `G_{422}`, `G_{3221D}`,
   `G_{3221}`, `G_{421}`):** follows `arXiv:0903.4049` Table I for D-parity (`54_H` preserves
   D-parity in `G_{422D}`; `45_H` breaks D-parity in `G_{3221}` and `G_{421}`; `210_H` preserves
   D-parity in `G_{3221D}`, breaks D-parity in `G_{422}`, and has no direction breaking to
   `G_{421}` alone). Computes EVERY intermediate-regime scalar `(Δb)` shift directly from explicit
   intermediate-group scalar multiplet lists (`G422ScalarSpec`, `G3221ScalarSpec`,
   `G421ScalarSpec`) via `SimpleIrrepData` Dynkin indices, proving exact 1-loop `nGen`-independence
   of `Δb_eff = b_eff − b_SM`.
-/

namespace EverythingIsALie.Translators.GUTThresholdUnification
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Algebras

/-! ## 1. Extended `SU(5)` & `SO(10)` Irrep Data and Branching Tables -/

def su3_6bar : SimpleIrrepData := ⟨6, 5 / 2⟩
def su5_40 : SimpleIrrepData := ⟨40, 11⟩
def su5_40bar : SimpleIrrepData := ⟨40, 11⟩
def su5_75 : SimpleIrrepData := ⟨75, 25⟩

/-- `1 = (1, 1)_0`. -/
def su5ToSM_1 : List SMBranchTerm := [⟨su3_1, su2_1, 0⟩]

/-- `40 = (1, 2)_{-3/2} ⊕ (3, 2)_{+1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (3̄, 3)_{-2/3} ⊕ (6̄, 2)_{+1/6} ⊕ (8, 1)_{+1}`. -/
def su5ToSM_40 : List SMBranchTerm :=
  [ ⟨su3_1, su2_2, -(3 / 2)⟩, ⟨su3_3, su2_2, 1 / 6⟩, ⟨su3_3bar, su2_1, -(2 / 3)⟩,
    ⟨su3_3bar, su2_3, -(2 / 3)⟩, ⟨su3_6bar, su2_2, 1 / 6⟩, ⟨su3_8, su2_1, 1⟩ ]

/-- `45 = (8, 2)_{+1/2} ⊕ (6̄, 1)_{-1/3} ⊕ (3, 3)_{-1/3} ⊕ (3̄, 2)_{-7/6} ⊕ (3, 1)_{-1/3} ⊕ (3̄, 1)_{+4/3} ⊕ (1, 2)_{+1/2}`. -/
def su5ToSM_45 : List SMBranchTerm :=
  [ ⟨su3_8, su2_2, 1 / 2⟩, ⟨su3_6bar, su2_1, -(1 / 3)⟩, ⟨su3_3, su2_3, -(1 / 3)⟩,
    ⟨su3_3bar, su2_2, -(7 / 6)⟩, ⟨su3_3, su2_1, -(1 / 3)⟩, ⟨su3_3bar, su2_1, 4 / 3⟩,
    ⟨su3_1, su2_2, 1 / 2⟩ ]

/-- `50 = (1, 1)_{-2} ⊕ (3, 1)_{-1/3} ⊕ (3̄, 2)_{-7/6} ⊕ (6, 1)_{+4/3} ⊕ (6̄, 3)_{-1/3} ⊕ (8, 2)_{+1/2}`. -/
def su5ToSM_50 : List SMBranchTerm :=
  [ ⟨su3_1, su2_1, -2⟩, ⟨su3_3, su2_1, -(1 / 3)⟩, ⟨su3_3bar, su2_2, -(7 / 6)⟩,
    ⟨su3_6, su2_1, 4 / 3⟩, ⟨su3_6bar, su2_3, -(1 / 3)⟩, ⟨su3_8, su2_2, 1 / 2⟩ ]

/-- `75 = (1, 1)_0 ⊕ (3, 1)_{+5/3} ⊕ (3̄, 1)_{-5/3} ⊕ (3, 2)_{-5/6} ⊕ (3̄, 2)_{+5/6} ⊕ (6̄, 2)_{-5/6} ⊕ (6, 2)_{+5/6} ⊕ (8, 1)_0 ⊕ (8, 3)_0`. -/
def su5ToSM_75 : List SMBranchTerm :=
  [ ⟨su3_1, su2_1, 0⟩, ⟨su3_3, su2_1, 5 / 3⟩, ⟨su3_3bar, su2_1, -(5 / 3)⟩,
    ⟨su3_3, su2_2, -(5 / 6)⟩, ⟨su3_3bar, su2_2, 5 / 6⟩, ⟨su3_6bar, su2_2, -(5 / 6)⟩,
    ⟨su3_6, su2_2, 5 / 6⟩, ⟨su3_8, su2_1, 0⟩, ⟨su3_8, su2_3, 0⟩ ]

/-- Conjugate an `SU(3) × SU(2) × U(1)_Y` branching term (preserving dimension and Dynkin indices,
negating hypercharge). -/
def conjSMTerm (t : SMBranchTerm) : SMBranchTerm :=
  ⟨t.rep3, t.rep2, -t.hypercharge⟩

/-- `SO(10) 210 → SU(5) × U(1)_X`: `1_0 ⊕ 5_{-8} ⊕ 5̄_{+8} ⊕ 10_{+4} ⊕ 10̄_{-4} ⊕ 24_0 ⊕ 40_{-4} ⊕ 40̄_{+4} ⊕ 75_0`. -/
def so10ToSU5_210 : List SimpleU1BranchTerm :=
  [ ⟨su5_1, 0⟩, ⟨su5_5, -8⟩, ⟨su5_5bar, 8⟩, ⟨su5_10, 4⟩, ⟨su5_10bar, -4⟩,
    ⟨su5_24, 0⟩, ⟨su5_40, -4⟩, ⟨su5_40bar, 4⟩, ⟨su5_75, 0⟩ ]

/-- `SO(10) 126̄ → SU(5) × U(1)_X` (exact conjugate of `so10ToSU5_126`). -/
def so10ToSU5_126bar : List SimpleU1BranchTerm :=
  [ ⟨su5_1, 10⟩, ⟨su5_5, 2⟩, ⟨su5_10bar, 6⟩, ⟨su5_15, -6⟩, ⟨su5_45bar, -2⟩, ⟨su5_50bar, 2⟩ ]

/-- Map an `SU(5)` irrep (`SimpleIrrepData`) occurring in `so10ToSU5_*` to its complete SM branching. -/
def su5IrrepToSM (r : SimpleIrrepData) (conjSign : Bool := false) : List SMBranchTerm :=
  let base :=
    if r == su5_1 then su5ToSM_1
    else if r == su5_5 then su5ToSM_5
    else if r == su5_10 then su5ToSM_10
    else if r == su5_15 then su5ToSM_15
    else if r == su5_24 then su5ToSM_24
    else if r == su5_40 then su5ToSM_40
    else if r == su5_45 then su5ToSM_45
    else if r == su5_50 then su5ToSM_50
    else if r == su5_75 then su5ToSM_75
    else []
  if conjSign then base.map conjSMTerm else base

/-- Complete SM branching of every `SO(10)` scalar irrep appearing in `so10FamilyModels`,
obtained algorithmically by flattening `SO(10) → SU(5) × U(1)_X → G_SM`. -/
def so10ToSM_10 : List SMBranchTerm := su5ToSM_5 ++ su5ToSM_5.map conjSMTerm
def so10ToSM_16 : List SMBranchTerm := su5ToSM_10 ++ su5ToSM_5.map conjSMTerm ++ su5ToSM_1
def so10ToSM_45 : List SMBranchTerm := su5ToSM_24 ++ su5ToSM_10 ++ su5ToSM_10.map conjSMTerm ++ su5ToSM_1
def so10ToSM_54 : List SMBranchTerm := su5ToSM_24 ++ su5ToSM_15 ++ su5ToSM_15.map conjSMTerm
def so10ToSM_120 : List SMBranchTerm :=
  su5ToSM_5 ++ su5ToSM_5.map conjSMTerm ++ su5ToSM_10 ++ su5ToSM_10.map conjSMTerm ++
  su5ToSM_45 ++ su5ToSM_45.map conjSMTerm
def so10ToSM_126bar : List SMBranchTerm :=
  su5ToSM_1 ++ su5ToSM_5 ++ su5ToSM_10.map conjSMTerm ++ su5ToSM_15 ++
  su5ToSM_45.map conjSMTerm ++ su5ToSM_50.map conjSMTerm
def so10ToSM_210 : List SMBranchTerm :=
  su5ToSM_1 ++ su5ToSM_5 ++ su5ToSM_5.map conjSMTerm ++ su5ToSM_10 ++ su5ToSM_10.map conjSMTerm ++
  su5ToSM_24 ++ su5ToSM_40 ++ su5ToSM_40.map conjSMTerm ++ su5ToSM_75

/-- Helper predicate checking exact dimension, `Tr(Y) = 0`, and `T₃ = T₂ = T₁^{GUT} = T_G` for a
complete GUT multiplet decomposed into SM fragments. -/
def isCompleteSMBranching (terms : List SMBranchTerm) (parent : SimpleIrrepData) : Bool :=
  smBranchDim terms == parent.dim &&
  smBranchTrY terms == 0 &&
  smBranchT3 terms == parent.dynkin &&
  smBranchT2 terms == parent.dynkin &&
  smBranchT1GUT terms == parent.dynkin

/-- **Kernel-Verified GUT Completeness Theorem for ALL `SU(5)` and `SO(10)` Representations:**
Proves by kernel reduction that every `SU(5)` representation (`1, 5, 10, 15, 24, 40, 45, 50, 75`)
and every `SO(10)` representation in `so10FamilyModels` (`10, 16, 45, 54, 120, 126̄, 210`)
preserves exact dimension, exact `Tr(Y) = 0`, and exact `T₃ = T₂ = T₁^{GUT} = T_G(R)`, and that
`so10ToSU5_210` and `so10ToSU5_126bar` preserve `dim`, `T_{SU(5)} = T_X = T_{SO(10)}`, and `Tr(X) = 0`. -/
theorem all_su5_and_so10_branchings_complete :
    (isCompleteSMBranching su5ToSM_1 su5_1 = true ∧
     isCompleteSMBranching su5ToSM_5 su5_5 = true ∧
     isCompleteSMBranching su5ToSM_10 su5_10 = true ∧
     isCompleteSMBranching su5ToSM_15 su5_15 = true ∧
     isCompleteSMBranching su5ToSM_24 su5_24 = true ∧
     isCompleteSMBranching su5ToSM_40 su5_40 = true ∧
     isCompleteSMBranching su5ToSM_45 su5_45 = true ∧
     isCompleteSMBranching su5ToSM_50 su5_50 = true ∧
     isCompleteSMBranching su5ToSM_75 su5_75 = true) ∧
    (simpleU1BranchDim so10ToSU5_210 = so10_210.dim ∧
     simpleU1BranchDynkin so10ToSU5_210 = so10_210.dynkin ∧
     simpleU1BranchU1Dynkin u1XNorm so10ToSU5_210 = so10_210.dynkin ∧
     simpleU1BranchTrace so10ToSU5_210 = 0 ∧
     simpleU1BranchDim so10ToSU5_126bar = so10_126.dim ∧
     simpleU1BranchDynkin so10ToSU5_126bar = so10_126.dynkin ∧
     simpleU1BranchU1Dynkin u1XNorm so10ToSU5_126bar = so10_126.dynkin ∧
     simpleU1BranchTrace so10ToSU5_126bar = 0) ∧
    (isCompleteSMBranching so10ToSM_10 so10_10 = true ∧
     isCompleteSMBranching so10ToSM_16 so10_16 = true ∧
     isCompleteSMBranching so10ToSM_45 so10_45 = true ∧
     isCompleteSMBranching so10ToSM_54 so10_54 = true ∧
     isCompleteSMBranching so10ToSM_120 so10_120 = true ∧
     isCompleteSMBranching so10ToSM_126bar so10_126 = true ∧
     isCompleteSMBranching so10ToSM_210 so10_210 = true) := by
  decide +kernel

/-! ## 2. Pure-Data Scalar Fragment Specifications and 1-Loop Beta Shifts -/

/-- Explicit lower mass floor `τ_{12} = 92/25 = 3.68 ≈ ln(10^{12} GeV / M_Z) / (2π)` enforced on
colored scalar proton-decay mediators (`(3, 1, -1/3)` and `(3, 3, -1/3)`). -/
def scalarProtonMediatorTauMin : ℚ := 92 / 25

/-- Explicit LHC collider lower mass floor `τ_{1TeV} = 39/100 = 0.39` (`massOfTau (39/100) > 1000 GeV`,
i.e., `M > 1 TeV`) enforced on every colored non-mediating scalar (`rep3.dim > 1`) and every
scalar multiplet containing a doubly-charged component (`|Y| + (rep2.dim − 1)/2 ≥ 2`, such as
`D3(1, 3, 1)` from `15_H`). -/
def coloredColliderTauMin : ℚ := 39 / 100

/-- Pure-data specification of a single SM scalar fragment arising from a GUT scalar multiplet
(zero `Prop` fields). -/
structure SMFragmentSpec where
  label : String
  rep3 : SimpleIrrepData
  rep2 : SimpleIrrepData
  hypercharge : ℚ
  isReal : Bool
  isGoldstone : Bool
  isSMHiggs : Bool
  mediatesProtonDecay : Bool
  deriving DecidableEq, Repr

/-- Real scalar degrees of freedom carried by `f`. -/
def SMFragmentSpec.realDofs (f : SMFragmentSpec) : ℕ :=
  let d := f.rep3.dim * f.rep2.dim
  if f.isReal then d else 2 * d

/-- Exact 1-loop gauge beta-function shift `(Δb₁^{GUT}, Δb₂, Δb₃)` of a scalar fragment `f`,
computed from first principles (`c = 1/6` for a real scalar, `c = 1/3` for a complex scalar,
with GUT hypercharge normalization `k_Y = 3/5`). -/
def SMFragmentSpec.deltaBeta1 (f : SMFragmentSpec) : ℚ × ℚ × ℚ :=
  let c : ℚ := if f.isReal then 1 / 6 else 1 / 3
  let db1 := c * (3 / 5 : ℚ) * (f.rep3.dim : ℚ) * (f.rep2.dim : ℚ) * f.hypercharge ^ 2
  let db2 := c * (f.rep3.dim : ℚ) * f.rep2.dynkin
  let db3 := c * (f.rep2.dim : ℚ) * f.rep3.dynkin
  (db1, db2, db3)

/-- Exact beta-difference pair `(Δb₁ − Δb₂, Δb₂ − Δb₃)` of `f`. -/
def SMFragmentSpec.deltaBetaDiffs (f : SMFragmentSpec) : ℚ × ℚ :=
  let db := f.deltaBeta1
  (db.1 - db.2.1, db.2.1 - db.2.2)

/-- Whether the scalar multiplet `f` contains a component with electric charge `|Q| ≥ 2`
(`max |Q| = |Y| + (dimSU2 − 1) / 2 ≥ 2`, e.g., the doubly-charged scalar in `D3(1, 3, 1)`). -/
def SMFragmentSpec.hasDoublyCharged (f : SMFragmentSpec) : Bool :=
  decide ((2 : ℚ) ≤ |f.hypercharge| + ((f.rep2.dim : ℚ) - 1) / 2)

/-- Explicit three-tier lower mass bound `τ_min = ln(M_min / M_Z) / (2π)` on fragment `f`:
- `92/25` (`M ≥ 10^{12} GeV`) for proton-decay-mediating colored scalars;
- `39/100` (`M > 1 TeV` LHC collider floor) for all other colored scalars (`1 < f.rep3.dim`) and
  any scalar multiplet carrying a doubly-charged component (`f.hasDoublyCharged`, such as
  `D3(1, 3, 1)` from `15_H`);
- `0` (`M ≥ M_Z`, formal lower bound only) for uncolored singly- or neutrally-charged electroweak
  scalars (`(1, 3, 0)_R`, `(1, 1, 0)_R`, `(1, 2, 1/2)_C`). -/
def SMFragmentSpec.tauMin (f : SMFragmentSpec) : ℚ :=
  if f.mediatesProtonDecay then scalarProtonMediatorTauMin
  else if 1 < f.rep3.dim || f.hasDoublyCharged then coloredColliderTauMin
  else 0

/-- Whether a fragment is a physical non-Goldstone, non-SM-Higgs scalar eligible to be split
below `M_X`. -/
def SMFragmentSpec.isSplittable (f : SMFragmentSpec) : Bool :=
  !f.isGoldstone && !f.isSMHiggs

/-- Sum of `(Δb₁, Δb₂, Δb₃)` across a list of scalar fragments. -/
def sumDeltaBeta1 (fs : List SMFragmentSpec) : ℚ × ℚ × ℚ :=
  fs.foldl (fun acc f =>
    let db := f.deltaBeta1
    (acc.1 + db.1, acc.2.1 + db.2.1, acc.2.2 + db.2.2)) (0, 0, 0)

/-- Sum of real scalar degrees of freedom across a list of scalar fragments. -/
def sumRealDofs (fs : List SMFragmentSpec) : ℕ :=
  (fs.map SMFragmentSpec.realDofs).sum

/-- Complete SM scalar fragment list for complex `5_H` of `SU(5)` (`10` real dofs).
The doublet `(1, 2, 1/2)_C` supplies the SM Higgs; `(3, 1, -1/3)_C` mediates proton decay. -/
def su5Frags_5 : List SMFragmentSpec :=
  [ ⟨"T(3,1,-1/3)_C", su3_3, su2_1, -(1 / 3), false, false, false, true⟩,
    ⟨"H(1,2,1/2)_C",  su3_1, su2_2, 1 / 2,    false, false, true,  false⟩ ]

/-- Complete SM scalar fragment list for complex `15_H` of `SU(5)` (`30` real dofs).
`15_H` couples only to `5̄ × 5̄` (no direct diquark coupling); note however that `(3, 2, 1/6)`
can still contribute to proton decay via scalar mixing with the color triplet `(3, 1, -1/3)`
(`arXiv:hep-ph/0504276`). All three fragments carry the explicit `M ≥ 1 TeV` LHC collider floor
(`coloredColliderTauMin = 39/100`): `S6` and `S32` are colored, and `D3(1, 3, 1)` contains a
doubly-charged scalar (`Q = +2`), excluded at `M_Z` by collider searches. -/
def su5Frags_15 : List SMFragmentSpec :=
  [ ⟨"S6(6,1,-2/3)_C", su3_6, su2_1, -(2 / 3), false, false, false, false⟩,
    ⟨"S32(3,2,1/6)_C", su3_3, su2_2, 1 / 6,    false, false, false, false⟩,
    ⟨"D3(1,3,1)_C",    su3_1, su2_3, 1,        false, false, false, false⟩ ]

/-- Complete SM scalar fragment list for real `24_H` of `SU(5)` (`24` real dofs).
The `12` real dofs in `(3, 2, -5/6)_C = (3, 2, -5/6) ⊕ (3̄, 2, +5/6)` are eaten as Goldstone
bosons by the heavy `X, Y` gauge bosons when `SU(5) → G_SM`. -/
def su5Frags_24 : List SMFragmentSpec :=
  [ ⟨"Sig8(8,1,0)_R",     su3_8, su2_1, 0,        true,  false, false, false⟩,
    ⟨"Sig3(1,3,0)_R",     su3_1, su2_3, 0,        true,  false, false, false⟩,
    ⟨"Sig1(1,1,0)_R",     su3_1, su2_1, 0,        true,  false, false, false⟩,
    ⟨"G_XY(3,2,-5/6)_C",  su3_3, su2_2, -(5 / 6), false, true,  false, false⟩ ]

/-- Complete SM scalar fragment list for complex `45_H` of `SU(5)` (`90` real dofs).
Both `(3, 1, -1/3)_C` and `(3, 3, -1/3)_C` couple to `q q` and `q̄ ℓ` via `10·10·45_H` and
`5̄·10·45̄_H`, mediating tree-level proton decay; `(1, 2, 1/2)_C` is marked `isSMHiggs` only when
`5_H` is absent from the model. -/
def su5Frags_45 (suppliesSMHiggs : Bool) : List SMFragmentSpec :=
  [ ⟨"F82(8,2,1/2)_C",   su3_8,    su2_2, 1 / 2,    false, false, false,           false⟩,
    ⟨"F6b1(6b,1,-1/3)_C",su3_6bar, su2_1, -(1 / 3), false, false, false,           false⟩,
    ⟨"F33(3,3,-1/3)_C",  su3_3,    su2_3, -(1 / 3), false, false, false,           true⟩,
    ⟨"F3b2(3b,2,-7/6)_C",su3_3bar, su2_2, -(7 / 6), false, false, false,           false⟩,
    ⟨"F31(3,1,-1/3)_C",  su3_3,    su2_1, -(1 / 3), false, false, false,           true⟩,
    ⟨"F3b1(3b,1,4/3)_C", su3_3bar, su2_1, 4 / 3,    false, false, false,           false⟩,
    ⟨"F12(1,2,1/2)_C",   su3_1,    su2_2, 1 / 2,    false, false, suppliesSMHiggs, false⟩ ]

/-- **Kernel-Verified `SU(5)` Scalar Multiplet Completeness Theorem:**
Summing `SMFragmentSpec.deltaBeta1` across every fragment of `5_H, 15_H, 24_H, 45_H` gives
exact `Δb₁ = Δb₂ = Δb₃` equal to `(1/3) T_{SU(5)}(R)` (complex) or `(1/6) T_{SU(5)}(R)` (real),
together with exact real-dof conservation (`10, 30, 24, 90`). -/
theorem su5_scalar_fragment_completeness :
    (sumRealDofs su5Frags_5 = 10 ∧ sumDeltaBeta1 su5Frags_5 = (1 / 6, 1 / 6, 1 / 6)) ∧
    (sumRealDofs su5Frags_15 = 30 ∧ sumDeltaBeta1 su5Frags_15 = (7 / 6, 7 / 6, 7 / 6)) ∧
    (sumRealDofs su5Frags_24 = 24 ∧ sumDeltaBeta1 su5Frags_24 = (5 / 6, 5 / 6, 5 / 6)) ∧
    (sumRealDofs (su5Frags_45 false) = 90 ∧ sumDeltaBeta1 (su5Frags_45 false) = (4, 4, 4)) ∧
    (sumRealDofs (su5Frags_45 true) = 90 ∧ sumDeltaBeta1 (su5Frags_45 true) = (4, 4, 4)) ∧
    (su5Frags_15.all (fun f => f.tauMin == coloredColliderTauMin) = true) := by
  decide +kernel

/-- Exact splittable (non-Goldstone, non-SM-Higgs) scalar fragments of an `SU(5)` scalar sector
specified by Boolean flags `(has5, has15, has24, has45)`. -/
def su5SplittableFragments (has5 has15 has24 has45 : Bool) : List SMFragmentSpec :=
  let all :=
    (if has5 then su5Frags_5 else []) ++
    (if has15 then su5Frags_15 else []) ++
    (if has24 then su5Frags_24 else []) ++
    (if has45 then su5Frags_45 (!has5) else [])
  all.filter SMFragmentSpec.isSplittable

/-! ## 3. First-Principles `SO(10)` Intermediate Gauge Chains (`G_{422D}`, `G_{422}`, `G_{3221D}`, `G_{3221}`, `G_{421}`) -/

/-- Pure-data Pati–Salam `G_{422} = SU(4)_c × SU(2)_L × SU(2)_R` scalar multiplet specification
(zero `Prop` fields), computing `(Δb₄, Δb_{2L}, Δb_{2R})` directly from `SimpleIrrepData`. -/
structure G422ScalarSpec where
  rep4 : SimpleIrrepData
  rep2L : SimpleIrrepData
  rep2R : SimpleIrrepData
  isReal : Bool
  deriving DecidableEq, Repr

def G422ScalarSpec.deltaBeta1 (s : G422ScalarSpec) : ℚ × ℚ × ℚ :=
  let c : ℚ := if s.isReal then 1 / 6 else 1 / 3
  (c * (s.rep2L.dim : ℚ) * (s.rep2R.dim : ℚ) * s.rep4.dynkin,
   c * (s.rep4.dim : ℚ) * (s.rep2R.dim : ℚ) * s.rep2L.dynkin,
   c * (s.rep4.dim : ℚ) * (s.rep2L.dim : ℚ) * s.rep2R.dynkin)

def sumG422Scalars (ss : List G422ScalarSpec) : ℚ × ℚ × ℚ :=
  ss.foldl (fun acc s =>
    let db := s.deltaBeta1
    (acc.1 + db.1, acc.2.1 + db.2.1, acc.2.2 + db.2.2)) (0, 0, 0)

/-- Pure-data Left–Right `G_{3221} = SU(3)_c × SU(2)_L × SU(2)_R × U(1)_{B-L}` scalar multiplet
specification (zero `Prop` fields), computing `(Δb₃, Δb_{2L}, Δb_{2R}, Δb_{B-L})` directly from
`SimpleIrrepData` and `B − L` charge with GUT normalization `k_{B-L} = 3/8`. -/
structure G3221ScalarSpec where
  rep3 : SimpleIrrepData
  rep2L : SimpleIrrepData
  rep2R : SimpleIrrepData
  qBL : ℚ
  isReal : Bool
  deriving DecidableEq, Repr

def G3221ScalarSpec.deltaBeta1 (s : G3221ScalarSpec) : ℚ × ℚ × ℚ × ℚ :=
  let c : ℚ := if s.isReal then 1 / 6 else 1 / 3
  (c * (s.rep2L.dim : ℚ) * (s.rep2R.dim : ℚ) * s.rep3.dynkin,
   c * (s.rep3.dim : ℚ) * (s.rep2R.dim : ℚ) * s.rep2L.dynkin,
   c * (s.rep3.dim : ℚ) * (s.rep2L.dim : ℚ) * s.rep2R.dynkin,
   c * (3 / 8 : ℚ) * (s.rep3.dim : ℚ) * (s.rep2L.dim : ℚ) * (s.rep2R.dim : ℚ) * s.qBL ^ 2)

def sumG3221Scalars (ss : List G3221ScalarSpec) : ℚ × ℚ × ℚ × ℚ :=
  ss.foldl (fun acc s =>
    let db := s.deltaBeta1
    (acc.1 + db.1, acc.2.1 + db.2.1, acc.2.2.1 + db.2.2.1, acc.2.2.2 + db.2.2.2)) (0, 0, 0, 0)

/-- Pure-data `G_{421} = SU(4)_c × SU(2)_L × U(1)_R` scalar multiplet specification (zero `Prop`
fields), computing `(Δb₄, Δb_{2L}, Δb_R)` directly from `SimpleIrrepData` and `T_{3R}` charge
(GUT normalization `k_R = 1`). -/
structure G421ScalarSpec where
  rep4 : SimpleIrrepData
  rep2L : SimpleIrrepData
  qR : ℚ
  isReal : Bool
  deriving DecidableEq, Repr

def G421ScalarSpec.deltaBeta1 (s : G421ScalarSpec) : ℚ × ℚ × ℚ :=
  let c : ℚ := if s.isReal then 1 / 6 else 1 / 3
  (c * (s.rep2L.dim : ℚ) * s.rep4.dynkin,
   c * (s.rep4.dim : ℚ) * s.rep2L.dynkin,
   c * (s.rep4.dim : ℚ) * (s.rep2L.dim : ℚ) * s.qR ^ 2)

def sumG421Scalars (ss : List G421ScalarSpec) : ℚ × ℚ × ℚ :=
  ss.foldl (fun acc s =>
    let db := s.deltaBeta1
    (acc.1 + db.1, acc.2.1 + db.2.1, acc.2.2 + db.2.2)) (0, 0, 0)

/-- Canonical two-step `SO(10) → G_I → G_SM` intermediate gauge-symmetry breaking chains under
the Extended Survival Hypothesis (ESH), following `arXiv:0903.4049` Table I for D-parity:
- `54_H`: D-parity **preserved** in `G_{422D}`;
- `45_H`: D-parity **broken** in `G_{3221}` and `G_{421}` (`45_H → G_{3221}` has a tree-level
  tachyonic vacuum requiring 1-loop stabilization);
- `210_H`: D-parity **preserved** in `G_{3221D}`, D-parity **broken** in `G_{422}`, and no
  direction breaking to `G_{421}` alone.
Every chain with `M_I < M_X` is a **two-step** model (NOT a one-step desert model), raising
`paramsOn` to `3` on `Obs 3`. -/
inductive SO10IntermediateChain where
  | g422D_126_real10   -- `54_H` (D-parity intact) + `126̄_H` + real `10_H` or `120_H`
  | g422D_126_no10     -- `54_H` (D-parity intact) + `126̄_H` only (`(15,2,2)_C` EWSB)
  | g422D_16_real10    -- `54_H` (D-parity intact) + `16_H` + real `10_H` or `120_H`
  | g422D_16_no10      -- `54_H` (D-parity intact) + `16_H` only (`(4,2,1)+(4̄,1,2)`)
  | g422_126_real10    -- `210_H` (D-parity broken) + `126̄_H` + real `10_H`/`120_H`
  | g422_126_cx10      -- `210_H` (D-parity broken) + `126̄_H` (complex bidoublet)
  | g422_16_real10     -- `210_H` (D-parity broken) + `16_H` + real `10_H`/`120_H`
  | g3221D_126_real10  -- `210_H` (D-parity intact) + `126̄_H` + real `10_H`/`120_H`
  | g3221D_126_cx10    -- `210_H` (D-parity intact) + `126̄_H` (complex bidoublet)
  | g3221D_16_real10   -- `210_H` (D-parity intact) + `16_H` + real `10_H`/`120_H`
  | g3221D_16_no10     -- `210_H` (D-parity intact) + `16_H` only (`χ_R + χ_L`)
  | g3221_126_real10   -- `45_H` (D-parity broken) + `126̄_H` + real `10_H`/`120_H`
  | g3221_126_cx10     -- `45_H` (D-parity broken) + `126̄_H` (complex bidoublet)
  | g3221_16_real10    -- `45_H` (D-parity broken) + `16_H` + real `10_H`/`120_H`
  | g3221_16_no10      -- `45_H` (D-parity broken) + `16_H` only (`χ_L` for EWSB + `χ_R` for `B-L`)
  | g421_126           -- `45_H` → `SU(4)_c × SU(2)_L × U(1)_R` + `126̄_H`
  | g421_16            -- `45_H` → `SU(4)_c × SU(2)_L × U(1)_R` + `16_H`
  deriving DecidableEq, Repr

/-- Explicit ESH surviving intermediate-group scalar multiplet lists for `SO(10)` chains, from
which every intermediate 1-loop beta shift is computed directly via `SimpleIrrepData`. -/
def g422BidoubR : G422ScalarSpec := ⟨su4_1, su2_2, su2_2, true⟩
def g422BidoubC : G422ScalarSpec := ⟨su4_1, su2_2, su2_2, false⟩
def g422_15_22  : G422ScalarSpec := ⟨su4_15, su2_2, su2_2, false⟩
def g422_10b_13 : G422ScalarSpec := ⟨su4_10, su2_1, su2_3, false⟩
def g422_10_31  : G422ScalarSpec := ⟨su4_10, su2_3, su2_1, false⟩
def g422_4b_12  : G422ScalarSpec := ⟨su4_4bar, su2_1, su2_2, false⟩
def g422_4_21   : G422ScalarSpec := ⟨su4_4, su2_2, su2_1, false⟩

def g3221BidoubR : G3221ScalarSpec := ⟨su3_1, su2_2, su2_2, 0, true⟩
def g3221BidoubC : G3221ScalarSpec := ⟨su3_1, su2_2, su2_2, 0, false⟩
def g3221DeltaR  : G3221ScalarSpec := ⟨su3_1, su2_1, su2_3, -2, false⟩
def g3221DeltaL  : G3221ScalarSpec := ⟨su3_1, su2_3, su2_1, -2, false⟩
def g3221ChiR    : G3221ScalarSpec := ⟨su3_1, su2_1, su2_2, -1, false⟩
def g3221ChiL    : G3221ScalarSpec := ⟨su3_1, su2_2, su2_1, -1, false⟩

def g421Higgs    : G421ScalarSpec := ⟨su4_1, su2_2, 1 / 2, false⟩
def g421_10b_1_1 : G421ScalarSpec := ⟨su4_10, su2_1, 1, false⟩
def g421_4b_1_h  : G421ScalarSpec := ⟨su4_4bar, su2_1, 1 / 2, false⟩

/-- Effective SM-matched 1-loop intermediate beta triple `(b₁^{eff}, b₂^{eff}, b₃^{eff})` for
each `SO(10) → G_I → G_SM` chain, computed directly from gauge Casimirs (`-(11/3) C₂(G)`),
`nGen` chiral generations (`+(4/3) nGen`), and the explicit ESH scalar multiplet lists above. -/
def SO10IntermediateChain.bEff (c : SO10IntermediateChain) (nGen : ℕ) : ℚ × ℚ × ℚ :=
  let f : ℚ := (4 / 3 : ℚ) * (nGen : ℚ)
  let mk422 (ss : List G422ScalarSpec) : ℚ × ℚ × ℚ :=
    let s := sumG422Scalars ss
    let b4 := -(44 / 3 : ℚ) + f + s.1
    let b2L := -(22 / 3 : ℚ) + f + s.2.1
    let b2R := -(22 / 3 : ℚ) + f + s.2.2
    ((3 / 5 : ℚ) * b2R + (2 / 5 : ℚ) * b4, b2L, b4)
  let mk3221 (ss : List G3221ScalarSpec) : ℚ × ℚ × ℚ :=
    let s := sumG3221Scalars ss
    let b3 := -(11 : ℚ) + f + s.1
    let b2L := -(22 / 3 : ℚ) + f + s.2.1
    let b2R := -(22 / 3 : ℚ) + f + s.2.2.1
    let bBL := f + s.2.2.2
    ((3 / 5 : ℚ) * b2R + (2 / 5 : ℚ) * bBL, b2L, b3)
  let mk421 (ss : List G421ScalarSpec) : ℚ × ℚ × ℚ :=
    let s := sumG421Scalars ss
    let b4 := -(44 / 3 : ℚ) + f + s.1
    let b2L := -(22 / 3 : ℚ) + f + s.2.1
    let bR := f + s.2.2
    ((3 / 5 : ℚ) * bR + (2 / 5 : ℚ) * b4, b2L, b4)
  match c with
  | .g422D_126_real10  => mk422 [g422BidoubR, g422_10b_13, g422_10_31]
  | .g422D_126_no10    => mk422 [g422_15_22, g422_10b_13, g422_10_31]
  | .g422D_16_real10   => mk422 [g422BidoubR, g422_4b_12, g422_4_21]
  | .g422D_16_no10     => mk422 [g422_4b_12, g422_4_21]
  | .g422_126_real10   => mk422 [g422BidoubR, g422_10b_13]
  | .g422_126_cx10     => mk422 [g422BidoubC, g422_10b_13]
  | .g422_16_real10    => mk422 [g422BidoubR, g422_4b_12]
  | .g3221D_126_real10 => mk3221 [g3221BidoubR, g3221DeltaR, g3221DeltaL]
  | .g3221D_126_cx10   => mk3221 [g3221BidoubC, g3221DeltaR, g3221DeltaL]
  | .g3221D_16_real10  => mk3221 [g3221BidoubR, g3221ChiR, g3221ChiL]
  | .g3221D_16_no10    => mk3221 [g3221ChiR, g3221ChiL]
  | .g3221_126_real10  => mk3221 [g3221BidoubR, g3221DeltaR]
  | .g3221_126_cx10    => mk3221 [g3221BidoubC, g3221DeltaR]
  | .g3221_16_real10   => mk3221 [g3221BidoubR, g3221ChiR]
  | .g3221_16_no10     => mk3221 [g3221ChiL, g3221ChiR]
  | .g421_126          => mk421 [g421Higgs, g421_10b_1_1]
  | .g421_16           => mk421 [g421Higgs, g421_4b_1_h]

/-- Effective 1-loop threshold shift `Δb_eff = b_eff(nGen) − b_SM(nGen)` entering the two-scale
unification linear system `α_i⁻¹(M_Z) = α_GUT⁻¹ + b_SM,i · τ_X + Δb_eff,i · (τ_X − τ_I)`. -/
def SO10IntermediateChain.deltaBetaEff (c : SO10IntermediateChain) (nGen : ℕ) : ℚ × ℚ × ℚ :=
  let be := c.bEff nGen
  (be.1 - smBeta1OfGen nGen 0, be.2.1 - smBeta1OfGen nGen 1, be.2.2 - smBeta1OfGen nGen 2)

/-- **One-Loop Generation Independence of `SO(10)` Intermediate Matching Shifts:**
Because every complete `16` generation shifts every intermediate gauge factor by `+(4/3)` and
`(3/5) + (2/5) = 1`, `c.deltaBetaEff nGen = c.deltaBetaEff 3` for EVERY chain `c` and EVERY
`nGen : ℕ` (at one loop only). -/
theorem so10_intermediate_deltaBeta_independent_of_nGen (c : SO10IntermediateChain) (nGen : ℕ) :
    c.deltaBetaEff nGen = c.deltaBetaEff 3 := by
  cases c <;>
    (simp only [SO10IntermediateChain.deltaBetaEff, SO10IntermediateChain.bEff, smBeta1OfGen,
       sumG422Scalars, sumG3221Scalars, sumG421Scalars, G422ScalarSpec.deltaBeta1,
       G3221ScalarSpec.deltaBeta1, G421ScalarSpec.deltaBeta1,
       g422BidoubR, g422BidoubC, g422_15_22, g422_10b_13, g422_10_31, g422_4b_12, g422_4_21,
       g3221BidoubR, g3221BidoubC, g3221DeltaR, g3221DeltaL, g3221ChiR, g3221ChiL,
       g421Higgs, g421_10b_1_1, g421_4b_1_h,
       su4_1, su4_4, su4_4bar, su4_10, su4_15, su3_1, su2_1, su2_2, su2_3,
       List.foldl_cons, List.foldl_nil, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)

end EverythingIsALie.Translators.GUTThresholdUnification
