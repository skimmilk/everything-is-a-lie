/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Exact Lie Representation Invariants & Kernel-Checked GUT Branching Tables

Provides exact rational representation invariants `(dim, T(R), C₂(R))` for canonical
irreducible representations of `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`, `SO(10)`, and `E₆`,
together with kernel-checked branching rules preserving **both exact dimension**
(`dim R = ∑ dim R_i`) **and exact index-1 Dynkin index** (`T_G(R) = ∑ T_H(R_i)`, plus
exact `U(1)` trace-squared normalization and tracelessness `Tr(Q) = 0` where applicable):

1. `SU(5) ⊃ SU(3)_c × SU(2)_L × U(1)_Y` (`5, 10, 15, 24`)
2. `SO(10) ⊃ SU(5) × U(1)_X` (`10, 16, 45, 54, 120, 126`)
3. `SO(10) ⊃ SU(4)_c × SU(2)_L × SU(2)_R` — Pati–Salam (`10, 16, 45, 54`)
4. `E₆ ⊃ SO(10) × U(1)_ψ` (`27, 78, 351, 351'`)
5. `E₆ ⊃ SU(3)_c × SU(3)_L × SU(3)_R` — Trinification (`27, 78`)

Normalization convention (standard physics / Slansky):
- `T(N) = 1/2` for the fundamental of `SU(N)` (`A_{N-1}`), so `T(Adj) = C₂(Adj) = h^∨ = N`.
- `T(10) = 1`, `T(16) = 2`, `T(45) = h^∨ = 8` for `SO(10)` (`D_5`).
- `T(27) = 3`, `T(78) = h^∨ = 12` for `E₆`.
- Every embedding above has Dynkin embedding index `j = 1`, so every non-Abelian subgroup
  factor and properly normalized Abelian generator reproduces `T_G(R)` identically.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
/-! ### 1. Exact Irreducible Representation Data & Casimir–Dynkin Identity -/

/-- Exact rational representation invariants `(dim R, T(R))` of an irreducible representation
of a compact simple Lie algebra in standard normalization (`T(Adj) = h^∨`). -/
structure SimpleIrrepData where
  dim : ℕ
  dynkin : ℚ
  deriving DecidableEq, Repr

namespace SimpleIrrepData

/-- Quadratic Casimir invariant `C₂(R) = T(R) · dim(G) / dim(R)`. -/
def casimir (g : SimpleLieType) (r : SimpleIrrepData) : ℚ :=
  r.dynkin * (g.dim : ℚ) / (r.dim : ℚ)

/-- Exact Casimir–Dynkin trace identity `T(R) · dim(G) = C₂(R) · dim(R)` for any
nonzero-dimensional representation. -/
theorem casimir_dynkin_identity (g : SimpleLieType) (r : SimpleIrrepData)
    (hdim : r.dim ≠ 0) :
    r.dynkin * (g.dim : ℚ) = r.casimir g * (r.dim : ℚ) := by
  unfold casimir
  have hq : (r.dim : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdim
  field_simp [hq]

/-- For the adjoint representation (`dim R = dim G` and `T(Adj) = h^∨`), the quadratic
Casimir equals the dual Coxeter number `C₂(Adj) = h^∨`. -/
theorem casimir_adjoint_eq_dualCoxeter (g : SimpleLieType) (r : SimpleIrrepData)
    (hdim : r.dim = g.dim) (hdyn : r.dynkin = (g.dualCoxeter : ℚ)) :
    r.casimir g = (g.dualCoxeter : ℚ) := by
  unfold casimir
  rw [hdim, hdyn]
  have hpos : 0 < g.dim := lt_of_lt_of_le (by decide : 0 < 3) (SimpleLieType.dim_ge_three g)
  have hne : (g.dim : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp [hne]

end SimpleIrrepData

/-! ### 2. Canonical Irrep Tables for `SU(2), SU(3), SU(4), SU(5), SO(10), E₆` -/

-- `SU(2)` (`A_1`, `dim = 3`, `h^∨ = 2`)
def su2_1 : SimpleIrrepData := ⟨1, 0⟩
def su2_2 : SimpleIrrepData := ⟨2, 1 / 2⟩
def su2_3 : SimpleIrrepData := ⟨3, 2⟩
def su2_4 : SimpleIrrepData := ⟨4, 5⟩

-- `SU(3)` (`A_2`, `dim = 8`, `h^∨ = 3`)
def su3_1    : SimpleIrrepData := ⟨1, 0⟩
def su3_3    : SimpleIrrepData := ⟨3, 1 / 2⟩
def su3_3bar : SimpleIrrepData := ⟨3, 1 / 2⟩
def su3_6    : SimpleIrrepData := ⟨6, 5 / 2⟩
def su3_8    : SimpleIrrepData := ⟨8, 3⟩

-- `SU(4)` (`A_3`, `dim = 15`, `h^∨ = 4`)
def su4_1    : SimpleIrrepData := ⟨1, 0⟩
def su4_4    : SimpleIrrepData := ⟨4, 1 / 2⟩
def su4_4bar : SimpleIrrepData := ⟨4, 1 / 2⟩
def su4_6    : SimpleIrrepData := ⟨6, 1⟩
def su4_10   : SimpleIrrepData := ⟨10, 3⟩
def su4_15   : SimpleIrrepData := ⟨15, 4⟩
/-- Symmetric traceless rank-2 tensor `20'` of `SO(6) ≅ SU(4)` (Dynkin label `(0,2,0)`). -/
def su4_20p  : SimpleIrrepData := ⟨20, 8⟩

-- `SU(5)` (`A_4`, `dim = 24`, `h^∨ = 5`)
def su5_1     : SimpleIrrepData := ⟨1, 0⟩
def su5_5     : SimpleIrrepData := ⟨5, 1 / 2⟩
def su5_5bar  : SimpleIrrepData := ⟨5, 1 / 2⟩
def su5_10    : SimpleIrrepData := ⟨10, 3 / 2⟩
def su5_10bar : SimpleIrrepData := ⟨10, 3 / 2⟩
def su5_15    : SimpleIrrepData := ⟨15, 7 / 2⟩
def su5_15bar : SimpleIrrepData := ⟨15, 7 / 2⟩
def su5_24    : SimpleIrrepData := ⟨24, 5⟩
def su5_45    : SimpleIrrepData := ⟨45, 12⟩
def su5_45bar : SimpleIrrepData := ⟨45, 12⟩
/-- Symmetric-antisymmetric tensor `50` of `SU(5)` (Dynkin label `(0,2,0,0)`). -/
def su5_50    : SimpleIrrepData := ⟨50, 35 / 2⟩
def su5_50bar : SimpleIrrepData := ⟨50, 35 / 2⟩

-- `SO(10)` (`D_5`, `dim = 45`, `h^∨ = 8`)
def so10_1     : SimpleIrrepData := ⟨1, 0⟩
def so10_10    : SimpleIrrepData := ⟨10, 1⟩
def so10_16    : SimpleIrrepData := ⟨16, 2⟩
def so10_16bar : SimpleIrrepData := ⟨16, 2⟩
def so10_45    : SimpleIrrepData := ⟨45, 8⟩
def so10_54    : SimpleIrrepData := ⟨54, 12⟩
def so10_120   : SimpleIrrepData := ⟨120, 28⟩
def so10_126   : SimpleIrrepData := ⟨126, 35⟩
def so10_144   : SimpleIrrepData := ⟨144, 34⟩
def so10_210   : SimpleIrrepData := ⟨210, 56⟩

-- `E₆` (`dim = 78`, `h^∨ = 12`)
def e6_1     : SimpleIrrepData := ⟨1, 0⟩
def e6_27    : SimpleIrrepData := ⟨27, 3⟩
def e6_27bar : SimpleIrrepData := ⟨27, 3⟩
def e6_78    : SimpleIrrepData := ⟨78, 12⟩
def e6_351   : SimpleIrrepData := ⟨351, 75⟩
def e6_351p  : SimpleIrrepData := ⟨351, 84⟩

/-- Exact verification that `T(Adj) = C₂(Adj) = h^∨` and `dim(Adj) = dim(G)` across all six
canonical simple gauge algebras `SU(2), SU(3), SU(4), SU(5), SO(10), E₆`. -/
theorem canonical_adjoint_dynkin_eq_dualCoxeter :
    (su2_3.dim = SimpleLieType.su2.dim ∧ su2_3.dynkin = SimpleLieType.su2.dualCoxeter ∧
      su2_3.casimir SimpleLieType.su2 = SimpleLieType.su2.dualCoxeter) ∧
    (su3_8.dim = SimpleLieType.su3.dim ∧ su3_8.dynkin = SimpleLieType.su3.dualCoxeter ∧
      su3_8.casimir SimpleLieType.su3 = SimpleLieType.su3.dualCoxeter) ∧
    (su4_15.dim = SimpleLieType.su4.dim ∧ su4_15.dynkin = SimpleLieType.su4.dualCoxeter ∧
      su4_15.casimir SimpleLieType.su4 = SimpleLieType.su4.dualCoxeter) ∧
    (su5_24.dim = SimpleLieType.su5.dim ∧ su5_24.dynkin = SimpleLieType.su5.dualCoxeter ∧
      su5_24.casimir SimpleLieType.su5 = SimpleLieType.su5.dualCoxeter) ∧
    (so10_45.dim = SimpleLieType.so10.dim ∧ so10_45.dynkin = SimpleLieType.so10.dualCoxeter ∧
      so10_45.casimir SimpleLieType.so10 = SimpleLieType.so10.dualCoxeter) ∧
    (e6_78.dim = SimpleLieType.E6.dim ∧ e6_78.dynkin = SimpleLieType.E6.dualCoxeter ∧
      e6_78.casimir SimpleLieType.E6 = SimpleLieType.E6.dualCoxeter) := by
  simp only [SimpleIrrepData.casimir, SimpleLieType.su2, SimpleLieType.su3, SimpleLieType.su4,
    SimpleLieType.su5, SimpleLieType.so10, SimpleLieType.dim, SimpleLieType.dualCoxeter,
    su2_3, su3_8, su4_15, su5_24, so10_45, e6_78]
  norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `SU(2)` irreps. -/
theorem su2_casimir_table :
    let g := SimpleLieType.su2
    (su2_1.casimir g = 0 ∧ su2_1.dynkin * g.dim = su2_1.casimir g * su2_1.dim) ∧
    (su2_2.casimir g = 3 / 4 ∧ su2_2.dynkin * g.dim = su2_2.casimir g * su2_2.dim) ∧
    (su2_3.casimir g = 2 ∧ su2_3.dynkin * g.dim = su2_3.casimir g * su2_3.dim) ∧
    (su2_4.casimir g = 15 / 4 ∧ su2_4.dynkin * g.dim = su2_4.casimir g * su2_4.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.su2, SimpleLieType.dim, su2_1, su2_2, su2_3, su2_4]; norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `SU(3)` irreps. -/
theorem su3_casimir_table :
    let g := SimpleLieType.su3
    (su3_1.casimir g = 0 ∧ su3_1.dynkin * g.dim = su3_1.casimir g * su3_1.dim) ∧
    (su3_3.casimir g = 4 / 3 ∧ su3_3.dynkin * g.dim = su3_3.casimir g * su3_3.dim) ∧
    (su3_3bar.casimir g = 4 / 3 ∧ su3_3bar.dynkin * g.dim = su3_3bar.casimir g * su3_3bar.dim) ∧
    (su3_6.casimir g = 10 / 3 ∧ su3_6.dynkin * g.dim = su3_6.casimir g * su3_6.dim) ∧
    (su3_8.casimir g = 3 ∧ su3_8.dynkin * g.dim = su3_8.casimir g * su3_8.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.su3, SimpleLieType.dim, su3_1, su3_3, su3_3bar, su3_6, su3_8]; norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `SU(4)` irreps. -/
theorem su4_casimir_table :
    let g := SimpleLieType.su4
    (su4_1.casimir g = 0 ∧ su4_1.dynkin * g.dim = su4_1.casimir g * su4_1.dim) ∧
    (su4_4.casimir g = 15 / 8 ∧ su4_4.dynkin * g.dim = su4_4.casimir g * su4_4.dim) ∧
    (su4_4bar.casimir g = 15 / 8 ∧ su4_4bar.dynkin * g.dim = su4_4bar.casimir g * su4_4bar.dim) ∧
    (su4_6.casimir g = 5 / 2 ∧ su4_6.dynkin * g.dim = su4_6.casimir g * su4_6.dim) ∧
    (su4_10.casimir g = 9 / 2 ∧ su4_10.dynkin * g.dim = su4_10.casimir g * su4_10.dim) ∧
    (su4_15.casimir g = 4 ∧ su4_15.dynkin * g.dim = su4_15.casimir g * su4_15.dim) ∧
    (su4_20p.casimir g = 6 ∧ su4_20p.dynkin * g.dim = su4_20p.casimir g * su4_20p.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.su4, SimpleLieType.dim, su4_1, su4_4, su4_4bar, su4_6, su4_10, su4_15, su4_20p]; norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `SU(5)` irreps. -/
theorem su5_casimir_table :
    let g := SimpleLieType.su5
    (su5_1.casimir g = 0 ∧ su5_1.dynkin * g.dim = su5_1.casimir g * su5_1.dim) ∧
    (su5_5.casimir g = 12 / 5 ∧ su5_5.dynkin * g.dim = su5_5.casimir g * su5_5.dim) ∧
    (su5_5bar.casimir g = 12 / 5 ∧ su5_5bar.dynkin * g.dim = su5_5bar.casimir g * su5_5bar.dim) ∧
    (su5_10.casimir g = 18 / 5 ∧ su5_10.dynkin * g.dim = su5_10.casimir g * su5_10.dim) ∧
    (su5_15.casimir g = 28 / 5 ∧ su5_15.dynkin * g.dim = su5_15.casimir g * su5_15.dim) ∧
    (su5_24.casimir g = 5 ∧ su5_24.dynkin * g.dim = su5_24.casimir g * su5_24.dim) ∧
    (su5_45.casimir g = 32 / 5 ∧ su5_45.dynkin * g.dim = su5_45.casimir g * su5_45.dim) ∧
    (su5_50.casimir g = 42 / 5 ∧ su5_50.dynkin * g.dim = su5_50.casimir g * su5_50.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.su5, SimpleLieType.dim, su5_1, su5_5, su5_5bar, su5_10, su5_15, su5_24, su5_45, su5_50]; norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `SO(10)` irreps. -/
theorem so10_casimir_table :
    let g := SimpleLieType.so10
    (so10_1.casimir g = 0 ∧ so10_1.dynkin * g.dim = so10_1.casimir g * so10_1.dim) ∧
    (so10_10.casimir g = 9 / 2 ∧ so10_10.dynkin * g.dim = so10_10.casimir g * so10_10.dim) ∧
    (so10_16.casimir g = 45 / 8 ∧ so10_16.dynkin * g.dim = so10_16.casimir g * so10_16.dim) ∧
    (so10_16bar.casimir g = 45 / 8 ∧ so10_16bar.dynkin * g.dim = so10_16bar.casimir g * so10_16bar.dim) ∧
    (so10_45.casimir g = 8 ∧ so10_45.dynkin * g.dim = so10_45.casimir g * so10_45.dim) ∧
    (so10_54.casimir g = 10 ∧ so10_54.dynkin * g.dim = so10_54.casimir g * so10_54.dim) ∧
    (so10_120.casimir g = 21 / 2 ∧ so10_120.dynkin * g.dim = so10_120.casimir g * so10_120.dim) ∧
    (so10_126.casimir g = 25 / 2 ∧ so10_126.dynkin * g.dim = so10_126.casimir g * so10_126.dim) ∧
    (so10_144.casimir g = 85 / 8 ∧ so10_144.dynkin * g.dim = so10_144.casimir g * so10_144.dim) ∧
    (so10_210.casimir g = 12 ∧ so10_210.dynkin * g.dim = so10_210.casimir g * so10_210.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.so10, SimpleLieType.dim,
    so10_1, so10_10, so10_16, so10_16bar, so10_45, so10_54, so10_120, so10_126, so10_144, so10_210]; norm_num

/-- Exact quadratic Casimirs and Casimir–Dynkin identities for all tabulated `E₆` irreps. -/
theorem e6_casimir_table :
    let g := SimpleLieType.E6
    (e6_1.casimir g = 0 ∧ e6_1.dynkin * g.dim = e6_1.casimir g * e6_1.dim) ∧
    (e6_27.casimir g = 26 / 3 ∧ e6_27.dynkin * g.dim = e6_27.casimir g * e6_27.dim) ∧
    (e6_27bar.casimir g = 26 / 3 ∧ e6_27bar.dynkin * g.dim = e6_27bar.casimir g * e6_27bar.dim) ∧
    (e6_78.casimir g = 12 ∧ e6_78.dynkin * g.dim = e6_78.casimir g * e6_78.dim) ∧
    (e6_351.casimir g = 50 / 3 ∧ e6_351.dynkin * g.dim = e6_351.casimir g * e6_351.dim) ∧
    (e6_351p.casimir g = 56 / 3 ∧ e6_351p.dynkin * g.dim = e6_351p.casimir g * e6_351p.dim) := by
  dsimp only; simp only [SimpleIrrepData.casimir, SimpleLieType.dim, e6_1, e6_27, e6_27bar, e6_78, e6_351, e6_351p]; norm_num

/-! ### 3. Branching-Rule Aggregators -/

/-- A single `SU(3)_c × SU(2)_L × U(1)_Y` summand in a Standard Model branching decomposition. -/
structure SMBranchTerm where
  rep3 : SimpleIrrepData
  rep2 : SimpleIrrepData
  hypercharge : ℚ
  deriving DecidableEq, Repr

/-- Total dimension `∑ dim(R₃) · dim(R₂)` of a list of SM multiplets. -/
def smBranchDim (terms : List SMBranchTerm) : ℕ :=
  (terms.map fun t => t.rep3.dim * t.rep2.dim).sum

/-- Total `SU(3)_c` Dynkin index `∑ dim(R₂) · T₃(R₃)`. -/
def smBranchT3 (terms : List SMBranchTerm) : ℚ :=
  (terms.map fun t => (t.rep2.dim : ℚ) * t.rep3.dynkin).sum

/-- Total `SU(2)_L` Dynkin index `∑ dim(R₃) · T₂(R₂)`. -/
def smBranchT2 (terms : List SMBranchTerm) : ℚ :=
  (terms.map fun t => (t.rep3.dim : ℚ) * t.rep2.dynkin).sum

/-- Total GUT-normalized `U(1)_Y` Dynkin index `(3/5) ∑ dim(R₃) · dim(R₂) · Y²`. -/
def smBranchT1GUT (terms : List SMBranchTerm) : ℚ :=
  (3 / 5 : ℚ) * (terms.map fun t => (t.rep3.dim : ℚ) * (t.rep2.dim : ℚ) * t.hypercharge ^ 2).sum

/-- Total `U(1)_Y` charge trace `∑ dim(R₃) · dim(R₂) · Y` (vanishes for every complete `SU(5)` irrep). -/
def smBranchTrY (terms : List SMBranchTerm) : ℚ :=
  (terms.map fun t => (t.rep3.dim : ℚ) * (t.rep2.dim : ℚ) * t.hypercharge).sum

/-- A single `H × U(1)_Q` summand in a maximal rank-preserving subgroup branching (`SO(10) ⊃ SU(5) × U(1)_X`
or `E₆ ⊃ SO(10) × U(1)_ψ`). -/
structure SimpleU1BranchTerm where
  rep : SimpleIrrepData
  charge : ℚ
  deriving DecidableEq, Repr

def simpleU1BranchDim (terms : List SimpleU1BranchTerm) : ℕ :=
  (terms.map fun t => t.rep.dim).sum

def simpleU1BranchDynkin (terms : List SimpleU1BranchTerm) : ℚ :=
  (terms.map fun t => t.rep.dynkin).sum

/-- Normalized Abelian Dynkin index `k_Q ∑ dim(R_i) · Q_i²`. -/
def simpleU1BranchU1Dynkin (kU1 : ℚ) (terms : List SimpleU1BranchTerm) : ℚ :=
  kU1 * (terms.map fun t => (t.rep.dim : ℚ) * t.charge ^ 2).sum

/-- Total Abelian charge trace `∑ dim(R_i) · Q_i` (vanishes for every irrep of a simple parent). -/
def simpleU1BranchTrace (terms : List SimpleU1BranchTerm) : ℚ :=
  (terms.map fun t => (t.rep.dim : ℚ) * t.charge).sum

/-- A single `H_A × H_B × H_C` summand in a 3-factor semisimple branching
(Pati–Salam `SU(4)_c × SU(2)_L × SU(2)_R` or Trinification `SU(3)_c × SU(3)_L × SU(3)_R`). -/
structure TripleSimpleBranchTerm where
  repA : SimpleIrrepData
  repB : SimpleIrrepData
  repC : SimpleIrrepData
  deriving DecidableEq, Repr

def tripleBranchDim (terms : List TripleSimpleBranchTerm) : ℕ :=
  (terms.map fun t => t.repA.dim * t.repB.dim * t.repC.dim).sum

def tripleBranchTA (terms : List TripleSimpleBranchTerm) : ℚ :=
  (terms.map fun t => (t.repB.dim : ℚ) * (t.repC.dim : ℚ) * t.repA.dynkin).sum

def tripleBranchTB (terms : List TripleSimpleBranchTerm) : ℚ :=
  (terms.map fun t => (t.repA.dim : ℚ) * (t.repC.dim : ℚ) * t.repB.dynkin).sum

def tripleBranchTC (terms : List TripleSimpleBranchTerm) : ℚ :=
  (terms.map fun t => (t.repA.dim : ℚ) * (t.repB.dim : ℚ) * t.repC.dynkin).sum

/-! ### 4. Branching Table 1: `SU(5) ⊃ SU(3)_c × SU(2)_L × U(1)_Y` -/

/-- `5 = (3, 1)_{-1/3} ⊕ (1, 2)_{+1/2}`. -/
def su5ToSM_5 : List SMBranchTerm :=
  [ ⟨su3_3, su2_1, -(1 / 3)⟩, ⟨su3_1, su2_2, 1 / 2⟩ ]

/-- `10 = (3, 2)_{+1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (1, 1)_{+1}`. -/
def su5ToSM_10 : List SMBranchTerm :=
  [ ⟨su3_3, su2_2, 1 / 6⟩, ⟨su3_3bar, su2_1, -(2 / 3)⟩, ⟨su3_1, su2_1, 1⟩ ]

/-- `15 = (6, 1)_{-2/3} ⊕ (3, 2)_{+1/6} ⊕ (1, 3)_{+1}`. -/
def su5ToSM_15 : List SMBranchTerm :=
  [ ⟨su3_6, su2_1, -(2 / 3)⟩, ⟨su3_3, su2_2, 1 / 6⟩, ⟨su3_1, su2_3, 1⟩ ]

/-- `24 = (8, 1)_0 ⊕ (1, 3)_0 ⊕ (1, 1)_0 ⊕ (3, 2)_{-5/6} ⊕ (3̄, 2)_{+5/6}`. -/
def su5ToSM_24 : List SMBranchTerm :=
  [ ⟨su3_8, su2_1, 0⟩, ⟨su3_1, su2_3, 0⟩, ⟨su3_1, su2_1, 0⟩,
    ⟨su3_3, su2_2, -(5 / 6)⟩, ⟨su3_3bar, su2_2, 5 / 6⟩ ]

/-- Exact dimension, index-1 Dynkin-index (`T₃ = T₂ = T₁^{GUT} = T_{SU(5)}`), and
hypercharge-tracelessness (`Tr(Y) = 0`) preservation for `SU(5) ⊃ G_SM` on `5, 10, 15, 24`. -/
theorem su5_to_sm_branching_preservation :
    (smBranchDim su5ToSM_5 = su5_5.dim ∧ smBranchT3 su5ToSM_5 = su5_5.dynkin ∧
      smBranchT2 su5ToSM_5 = su5_5.dynkin ∧ smBranchT1GUT su5ToSM_5 = su5_5.dynkin ∧
      smBranchTrY su5ToSM_5 = 0) ∧
    (smBranchDim su5ToSM_10 = su5_10.dim ∧ smBranchT3 su5ToSM_10 = su5_10.dynkin ∧
      smBranchT2 su5ToSM_10 = su5_10.dynkin ∧ smBranchT1GUT su5ToSM_10 = su5_10.dynkin ∧
      smBranchTrY su5ToSM_10 = 0) ∧
    (smBranchDim su5ToSM_15 = su5_15.dim ∧ smBranchT3 su5ToSM_15 = su5_15.dynkin ∧
      smBranchT2 su5ToSM_15 = su5_15.dynkin ∧ smBranchT1GUT su5ToSM_15 = su5_15.dynkin ∧
      smBranchTrY su5ToSM_15 = 0) ∧
    (smBranchDim su5ToSM_24 = su5_24.dim ∧ smBranchT3 su5ToSM_24 = su5_24.dynkin ∧
      smBranchT2 su5ToSM_24 = su5_24.dynkin ∧ smBranchT1GUT su5ToSM_24 = su5_24.dynkin ∧
      smBranchTrY su5ToSM_24 = 0) := by
  simp only [smBranchDim, smBranchT3, smBranchT2, smBranchT1GUT, smBranchTrY,
    su5ToSM_5, su5ToSM_10, su5ToSM_15, su5ToSM_24,
    su5_5, su5_10, su5_15, su5_24,
    su3_1, su3_3, su3_3bar, su3_6, su3_8, su2_1, su2_2, su2_3,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Every complete `SU(5)` multiplet (`5, 10, 15, 24`) contributes identically to the
three SM gauge Dynkin indices `T₃ = T₂ = T₁^{GUT}` (explaining `B`-ratio invariance). -/
theorem su5_complete_multiplet_equal_sm_dynkin :
    (smBranchT3 su5ToSM_5 = smBranchT2 su5ToSM_5 ∧ smBranchT2 su5ToSM_5 = smBranchT1GUT su5ToSM_5) ∧
    (smBranchT3 su5ToSM_10 = smBranchT2 su5ToSM_10 ∧ smBranchT2 su5ToSM_10 = smBranchT1GUT su5ToSM_10) ∧
    (smBranchT3 su5ToSM_15 = smBranchT2 su5ToSM_15 ∧ smBranchT2 su5ToSM_15 = smBranchT1GUT su5ToSM_15) ∧
    (smBranchT3 su5ToSM_24 = smBranchT2 su5ToSM_24 ∧ smBranchT2 su5ToSM_24 = smBranchT1GUT su5ToSM_24) := by
  have h := su5_to_sm_branching_preservation
  exact ⟨⟨h.1.2.1.trans h.1.2.2.1.symm, h.1.2.2.1.trans h.1.2.2.2.1.symm⟩,
    ⟨h.2.1.2.1.trans h.2.1.2.2.1.symm, h.2.1.2.2.1.trans h.2.1.2.2.2.1.symm⟩,
    ⟨h.2.2.1.2.1.trans h.2.2.1.2.2.1.symm, h.2.2.1.2.2.1.trans h.2.2.1.2.2.2.1.symm⟩,
    ⟨h.2.2.2.2.1.trans h.2.2.2.2.2.1.symm, h.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1.symm⟩⟩

/-! ### 5. Branching Table 2: `SO(10) ⊃ SU(5) × U(1)_X` -/

/-- Canonical GUT normalization factor `k_X = 1/40` for `U(1)_X ⊂ SO(10)` in the integer-charge
convention `10 = 5_{+2} ⊕ 5̄_{-2}`, `16 = 10_{-1} ⊕ 5̄_{+3} ⊕ 1_{-5}`. -/
def u1XNorm : ℚ := 1 / 40

/-- `10 = 5_{+2} ⊕ 5̄_{-2}`. -/
def so10ToSU5_10 : List SimpleU1BranchTerm :=
  [ ⟨su5_5, 2⟩, ⟨su5_5bar, -2⟩ ]

/-- `16 = 10_{-1} ⊕ 5̄_{+3} ⊕ 1_{-5}`. -/
def so10ToSU5_16 : List SimpleU1BranchTerm :=
  [ ⟨su5_10, -1⟩, ⟨su5_5bar, 3⟩, ⟨su5_1, -5⟩ ]

/-- `45 = 24_0 ⊕ 10_{+4} ⊕ 10̄_{-4} ⊕ 1_0`. -/
def so10ToSU5_45 : List SimpleU1BranchTerm :=
  [ ⟨su5_24, 0⟩, ⟨su5_10, 4⟩, ⟨su5_10bar, -4⟩, ⟨su5_1, 0⟩ ]

/-- `54 = 24_0 ⊕ 15_{+4} ⊕ 15̄_{-4}`. -/
def so10ToSU5_54 : List SimpleU1BranchTerm :=
  [ ⟨su5_24, 0⟩, ⟨su5_15, 4⟩, ⟨su5_15bar, -4⟩ ]

/-- `120 = 5_{+2} ⊕ 5̄_{-2} ⊕ 10_{-6} ⊕ 10̄_{+6} ⊕ 45_{+2} ⊕ 45̄_{-2}`. -/
def so10ToSU5_120 : List SimpleU1BranchTerm :=
  [ ⟨su5_5, 2⟩, ⟨su5_5bar, -2⟩, ⟨su5_10, -6⟩, ⟨su5_10bar, 6⟩, ⟨su5_45, 2⟩, ⟨su5_45bar, -2⟩ ]

/-- `126 = 1_{-10} ⊕ 5̄_{-2} ⊕ 10_{-6} ⊕ 15̄_{+6} ⊕ 45_{+2} ⊕ 50_{-2}`
(equivalently `126̄ = 1_{+10} ⊕ 5_{+2} ⊕ 10̄_{+6} ⊕ 15_{-6} ⊕ 45̄_{-2} ⊕ 50̄_{+2}`). -/
def so10ToSU5_126 : List SimpleU1BranchTerm :=
  [ ⟨su5_1, -10⟩, ⟨su5_5bar, -2⟩, ⟨su5_10, -6⟩, ⟨su5_15bar, 6⟩, ⟨su5_45, 2⟩, ⟨su5_50, -2⟩ ]

/-- Exact dimension, `SU(5)` Dynkin-index, `U(1)_X` normalized Dynkin-index, and
`Tr(X) = 0` preservation for `SO(10) ⊃ SU(5) × U(1)_X` on `10, 16, 45, 54, 120, 126`. -/
theorem so10_to_su5_branching_preservation :
    (simpleU1BranchDim so10ToSU5_10 = so10_10.dim ∧
      simpleU1BranchDynkin so10ToSU5_10 = so10_10.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_10 = so10_10.dynkin ∧
      simpleU1BranchTrace so10ToSU5_10 = 0) ∧
    (simpleU1BranchDim so10ToSU5_16 = so10_16.dim ∧
      simpleU1BranchDynkin so10ToSU5_16 = so10_16.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_16 = so10_16.dynkin ∧
      simpleU1BranchTrace so10ToSU5_16 = 0) ∧
    (simpleU1BranchDim so10ToSU5_45 = so10_45.dim ∧
      simpleU1BranchDynkin so10ToSU5_45 = so10_45.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_45 = so10_45.dynkin ∧
      simpleU1BranchTrace so10ToSU5_45 = 0) ∧
    (simpleU1BranchDim so10ToSU5_54 = so10_54.dim ∧
      simpleU1BranchDynkin so10ToSU5_54 = so10_54.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_54 = so10_54.dynkin ∧
      simpleU1BranchTrace so10ToSU5_54 = 0) ∧
    (simpleU1BranchDim so10ToSU5_120 = so10_120.dim ∧
      simpleU1BranchDynkin so10ToSU5_120 = so10_120.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_120 = so10_120.dynkin ∧
      simpleU1BranchTrace so10ToSU5_120 = 0) ∧
    (simpleU1BranchDim so10ToSU5_126 = so10_126.dim ∧
      simpleU1BranchDynkin so10ToSU5_126 = so10_126.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_126 = so10_126.dynkin ∧
      simpleU1BranchTrace so10ToSU5_126 = 0) := by
  simp only [simpleU1BranchDim, simpleU1BranchDynkin, simpleU1BranchU1Dynkin, simpleU1BranchTrace,
    u1XNorm, so10ToSU5_10, so10ToSU5_16, so10ToSU5_45, so10ToSU5_54, so10ToSU5_120, so10ToSU5_126,
    so10_10, so10_16, so10_45, so10_54, so10_120, so10_126,
    su5_1, su5_5, su5_5bar, su5_10, su5_10bar, su5_15, su5_15bar, su5_24,
    su5_45, su5_45bar, su5_50,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-! ### 6. Branching Table 3: `SO(10) ⊃ SU(4)_c × SU(2)_L × SU(2)_R` (Pati–Salam) -/

/-- `10 = (6, 1, 1) ⊕ (1, 2, 2)`. -/
def so10ToPS_10 : List TripleSimpleBranchTerm :=
  [ ⟨su4_6, su2_1, su2_1⟩, ⟨su4_1, su2_2, su2_2⟩ ]

/-- `16 = (4, 2, 1) ⊕ (4̄, 1, 2)`. -/
def so10ToPS_16 : List TripleSimpleBranchTerm :=
  [ ⟨su4_4, su2_2, su2_1⟩, ⟨su4_4bar, su2_1, su2_2⟩ ]

/-- `45 = (15, 1, 1) ⊕ (1, 3, 1) ⊕ (1, 1, 3) ⊕ (6, 2, 2)`. -/
def so10ToPS_45 : List TripleSimpleBranchTerm :=
  [ ⟨su4_15, su2_1, su2_1⟩, ⟨su4_1, su2_3, su2_1⟩,
    ⟨su4_1, su2_1, su2_3⟩, ⟨su4_6, su2_2, su2_2⟩ ]

/-- `54 = (1, 1, 1) ⊕ (20', 1, 1) ⊕ (1, 3, 3) ⊕ (6, 2, 2)`. -/
def so10ToPS_54 : List TripleSimpleBranchTerm :=
  [ ⟨su4_1, su2_1, su2_1⟩, ⟨su4_20p, su2_1, su2_1⟩,
    ⟨su4_1, su2_3, su2_3⟩, ⟨su4_6, su2_2, su2_2⟩ ]

/-- Exact dimension and index-1 Dynkin-index preservation (`T_{SU(4)} = T_{SU(2)_L} = T_{SU(2)_R} = T_{SO(10)}`)
for Pati–Salam `SO(10) ⊃ SU(4)_c × SU(2)_L × SU(2)_R` on `10, 16, 45, 54`. -/
theorem so10_to_pati_salam_branching_preservation :
    (tripleBranchDim so10ToPS_10 = so10_10.dim ∧
      tripleBranchTA so10ToPS_10 = so10_10.dynkin ∧
      tripleBranchTB so10ToPS_10 = so10_10.dynkin ∧
      tripleBranchTC so10ToPS_10 = so10_10.dynkin) ∧
    (tripleBranchDim so10ToPS_16 = so10_16.dim ∧
      tripleBranchTA so10ToPS_16 = so10_16.dynkin ∧
      tripleBranchTB so10ToPS_16 = so10_16.dynkin ∧
      tripleBranchTC so10ToPS_16 = so10_16.dynkin) ∧
    (tripleBranchDim so10ToPS_45 = so10_45.dim ∧
      tripleBranchTA so10ToPS_45 = so10_45.dynkin ∧
      tripleBranchTB so10ToPS_45 = so10_45.dynkin ∧
      tripleBranchTC so10ToPS_45 = so10_45.dynkin) ∧
    (tripleBranchDim so10ToPS_54 = so10_54.dim ∧
      tripleBranchTA so10ToPS_54 = so10_54.dynkin ∧
      tripleBranchTB so10ToPS_54 = so10_54.dynkin ∧
      tripleBranchTC so10ToPS_54 = so10_54.dynkin) := by
  simp only [tripleBranchDim, tripleBranchTA, tripleBranchTB, tripleBranchTC,
    so10ToPS_10, so10ToPS_16, so10ToPS_45, so10ToPS_54,
    so10_10, so10_16, so10_45, so10_54,
    su4_1, su4_4, su4_4bar, su4_6, su4_15, su4_20p, su2_1, su2_2, su2_3,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-! ### 7. Branching Table 4: `E₆ ⊃ SO(10) × U(1)_ψ` -/

/-- Canonical GUT normalization factor `k_ψ = 1/24` for `U(1)_ψ ⊂ E₆` in the integer-charge
convention `27 = 16_{+1} ⊕ 10_{-2} ⊕ 1_{+4}`. -/
def u1PsiNorm : ℚ := 1 / 24

/-- `27 = 16_{+1} ⊕ 10_{-2} ⊕ 1_{+4}`. -/
def e6ToSO10_27 : List SimpleU1BranchTerm :=
  [ ⟨so10_16, 1⟩, ⟨so10_10, -2⟩, ⟨so10_1, 4⟩ ]

/-- `78 = 45_0 ⊕ 16_{-3} ⊕ 16̄_{+3} ⊕ 1_0`. -/
def e6ToSO10_78 : List SimpleU1BranchTerm :=
  [ ⟨so10_45, 0⟩, ⟨so10_16, -3⟩, ⟨so10_16bar, 3⟩, ⟨so10_1, 0⟩ ]

/-- `351 = 144_{-1} ⊕ 120_{+2} ⊕ 45_{-4} ⊕ 16̄_{-1} ⊕ 16_{+5} ⊕ 10_{+2}` (`Λ²(27)`). -/
def e6ToSO10_351 : List SimpleU1BranchTerm :=
  [ ⟨so10_144, -1⟩, ⟨so10_120, 2⟩, ⟨so10_45, -4⟩, ⟨so10_16bar, -1⟩, ⟨so10_16, 5⟩, ⟨so10_10, 2⟩ ]

/-- `351' = 126_{+2} ⊕ 144_{-1} ⊕ 54_{-4} ⊕ 16_{+5} ⊕ 10_{+2} ⊕ 1_{+8}` (`Sym²(27) ⊖ 27̄`). -/
def e6ToSO10_351p : List SimpleU1BranchTerm :=
  [ ⟨so10_126, 2⟩, ⟨so10_144, -1⟩, ⟨so10_54, -4⟩, ⟨so10_16, 5⟩, ⟨so10_10, 2⟩, ⟨so10_1, 8⟩ ]

/-- Exact dimension, `SO(10)` Dynkin-index, `U(1)_ψ` normalized Dynkin-index, and
`Tr(Q_ψ) = 0` preservation for `E₆ ⊃ SO(10) × U(1)_ψ` on `27, 78, 351, 351'`. -/
theorem e6_to_so10_branching_preservation :
    (simpleU1BranchDim e6ToSO10_27 = e6_27.dim ∧
      simpleU1BranchDynkin e6ToSO10_27 = e6_27.dynkin ∧
      simpleU1BranchU1Dynkin u1PsiNorm e6ToSO10_27 = e6_27.dynkin ∧
      simpleU1BranchTrace e6ToSO10_27 = 0) ∧
    (simpleU1BranchDim e6ToSO10_78 = e6_78.dim ∧
      simpleU1BranchDynkin e6ToSO10_78 = e6_78.dynkin ∧
      simpleU1BranchU1Dynkin u1PsiNorm e6ToSO10_78 = e6_78.dynkin ∧
      simpleU1BranchTrace e6ToSO10_78 = 0) ∧
    (simpleU1BranchDim e6ToSO10_351 = e6_351.dim ∧
      simpleU1BranchDynkin e6ToSO10_351 = e6_351.dynkin ∧
      simpleU1BranchU1Dynkin u1PsiNorm e6ToSO10_351 = e6_351.dynkin ∧
      simpleU1BranchTrace e6ToSO10_351 = 0) ∧
    (simpleU1BranchDim e6ToSO10_351p = e6_351p.dim ∧
      simpleU1BranchDynkin e6ToSO10_351p = e6_351p.dynkin ∧
      simpleU1BranchU1Dynkin u1PsiNorm e6ToSO10_351p = e6_351p.dynkin ∧
      simpleU1BranchTrace e6ToSO10_351p = 0) := by
  simp only [simpleU1BranchDim, simpleU1BranchDynkin, simpleU1BranchU1Dynkin, simpleU1BranchTrace,
    u1PsiNorm, e6ToSO10_27, e6ToSO10_78, e6ToSO10_351, e6ToSO10_351p,
    e6_27, e6_78, e6_351, e6_351p,
    so10_1, so10_10, so10_16, so10_16bar, so10_45, so10_54, so10_120, so10_126, so10_144,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-! ### 8. Branching Table 5: `E₆ ⊃ SU(3)_c × SU(3)_L × SU(3)_R` (Trinification) -/

/-- `27 = (3, 3, 1) ⊕ (3̄, 1, 3̄) ⊕ (1, 3̄, 3)`. -/
def e6ToTrinif_27 : List TripleSimpleBranchTerm :=
  [ ⟨su3_3, su3_3, su3_1⟩,
    ⟨su3_3bar, su3_1, su3_3bar⟩,
    ⟨su3_1, su3_3bar, su3_3⟩ ]

/-- `78 = (8, 1, 1) ⊕ (1, 8, 1) ⊕ (1, 1, 8) ⊕ (3, 3̄, 3̄) ⊕ (3̄, 3, 3)`. -/
def e6ToTrinif_78 : List TripleSimpleBranchTerm :=
  [ ⟨su3_8, su3_1, su3_1⟩,
    ⟨su3_1, su3_8, su3_1⟩,
    ⟨su3_1, su3_1, su3_8⟩,
    ⟨su3_3, su3_3bar, su3_3bar⟩,
    ⟨su3_3bar, su3_3, su3_3⟩ ]

/-- Exact dimension and index-1 Dynkin-index preservation (`T_{SU(3)_c} = T_{SU(3)_L} = T_{SU(3)_R} = T_{E₆}`)
for Trinification `E₆ ⊃ SU(3)_c × SU(3)_L × SU(3)_R` on `27` and `78`. -/
theorem e6_to_trinification_branching_preservation :
    (tripleBranchDim e6ToTrinif_27 = e6_27.dim ∧
      tripleBranchTA e6ToTrinif_27 = e6_27.dynkin ∧
      tripleBranchTB e6ToTrinif_27 = e6_27.dynkin ∧
      tripleBranchTC e6ToTrinif_27 = e6_27.dynkin) ∧
    (tripleBranchDim e6ToTrinif_78 = e6_78.dim ∧
      tripleBranchTA e6ToTrinif_78 = e6_78.dynkin ∧
      tripleBranchTB e6ToTrinif_78 = e6_78.dynkin ∧
      tripleBranchTC e6ToTrinif_78 = e6_78.dynkin) := by
  simp only [tripleBranchDim, tripleBranchTA, tripleBranchTB, tripleBranchTC,
    e6ToTrinif_27, e6ToTrinif_78, e6_27, e6_78, su3_1, su3_3, su3_3bar, su3_8,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-! ### 9. Master Branching Conservation Bundle -/

/-- Master kernel-checked conservation bundle certifying exact dimension preservation and
exact index-1 Dynkin-index preservation across all five canonical GUT subgroup embeddings:
`SU(5) ⊃ G_SM`, `SO(10) ⊃ SU(5) × U(1)_X`, `SO(10) ⊃ SU(4)_c × SU(2)_L × SU(2)_R`,
`E₆ ⊃ SO(10) × U(1)_ψ`, and `E₆ ⊃ SU(3)_c × SU(3)_L × SU(3)_R`. -/
theorem gut_branching_master_conservation :
    (smBranchDim su5ToSM_5 = su5_5.dim ∧ smBranchT3 su5ToSM_5 = su5_5.dynkin ∧
      smBranchT2 su5ToSM_5 = su5_5.dynkin ∧ smBranchT1GUT su5ToSM_5 = su5_5.dynkin) ∧
    (smBranchDim su5ToSM_10 = su5_10.dim ∧ smBranchT3 su5ToSM_10 = su5_10.dynkin ∧
      smBranchT2 su5ToSM_10 = su5_10.dynkin ∧ smBranchT1GUT su5ToSM_10 = su5_10.dynkin) ∧
    (simpleU1BranchDim so10ToSU5_16 = so10_16.dim ∧
      simpleU1BranchDynkin so10ToSU5_16 = so10_16.dynkin ∧
      simpleU1BranchU1Dynkin u1XNorm so10ToSU5_16 = so10_16.dynkin) ∧
    (tripleBranchDim so10ToPS_16 = so10_16.dim ∧
      tripleBranchTA so10ToPS_16 = so10_16.dynkin ∧
      tripleBranchTB so10ToPS_16 = so10_16.dynkin ∧
      tripleBranchTC so10ToPS_16 = so10_16.dynkin) ∧
    (simpleU1BranchDim e6ToSO10_27 = e6_27.dim ∧
      simpleU1BranchDynkin e6ToSO10_27 = e6_27.dynkin ∧
      simpleU1BranchU1Dynkin u1PsiNorm e6ToSO10_27 = e6_27.dynkin) ∧
    (tripleBranchDim e6ToTrinif_27 = e6_27.dim ∧
      tripleBranchTA e6ToTrinif_27 = e6_27.dynkin ∧
      tripleBranchTB e6ToTrinif_27 = e6_27.dynkin ∧
      tripleBranchTC e6ToTrinif_27 = e6_27.dynkin) := by
  have h1 := su5_to_sm_branching_preservation
  have h2 := so10_to_su5_branching_preservation
  have h3 := so10_to_pati_salam_branching_preservation
  have h4 := e6_to_so10_branching_preservation
  have h5 := e6_to_trinification_branching_preservation
  exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.1⟩,
    ⟨h1.2.1.1, h1.2.1.2.1, h1.2.1.2.2.1, h1.2.1.2.2.2.1⟩,
    ⟨h2.2.1.1, h2.2.1.2.1, h2.2.1.2.2.1⟩,
    ⟨h3.2.1.1, h3.2.1.2.1, h3.2.1.2.2.1, h3.2.1.2.2.2⟩,
    ⟨h4.1.1, h4.1.2.1, h4.1.2.2.1⟩,
    ⟨h5.1.1, h5.1.2.1, h5.1.2.2.1, h5.1.2.2.2⟩⟩

end EverythingIsALie.Lie.Representations