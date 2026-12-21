/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.ConstrainedSeesawPredictivity

/-!
# Complete Two-Zero Majorana Texture Classification & FGY `2 ν_R` Seesaw Predictivity

Extends `ConstrainedSeesawPredictivity.lean` with two algebraically derived
analyses based directly on matrix rank and `U(1)_L³` phase-weight orbits:

1. **Complete `C(6, 2) = 15` Classification (Frampton–Glashow–Marfatia 2002):**
   Exact bijection between the 15 named classes `TwoZeroClass` (`A1, A2, B1, B2, B3, B4, C`,
   `D1, D2`, `E1, E2, E3`, `F1, F2, F3`) and all ordered pairs `p < q` in `SymEntry := Fin 6`
   indexing the 6 upper-triangular positions of a symmetric `3 × 3` complex Majorana matrix.
2. **Exact Algebraic Decoupling Obstruction (`E1, E2, E3`):**
   Every symmetric matrix in `E1`, `E2`, or `E3` decouples an exact flavor generation
   (`e`, `μ`, or `τ` respectively) as a mass eigenstate `M *ᵥ e_i = (M i i) • e_i`, forcing
   two PMNS elements in that row to vanish.
3. **All 7 FGM-Viable Textures (`A1, A2, B1, B2, B3, B4, C`):**
   Every class has a faithful `U(1)_L³` rephasing action on its 4 nonzero entries
   (proved via an explicit `3 × 3` invertible phase-weight submatrix, zero continuous
   stabilizer), giving the equation-side bookkeeping count `dim(M_ν) - #phase_redefinitions =
   8 - 3 = 5` real parameters; every class admits an explicit symmetric, invertible
   (`det ≠ 0`, `rank = 3`), **non-decoupling** witness with equation-side count `9 - 5 = 4`,
   together with sharp algebraic predictions (`M_{ee} = 0` for `A1, A2`; `Tr M = M_{ee}` for `C`).
   (Scope: this file proves algebraic rank-3 non-decoupling existence and equation-side parameter
   bookkeeping. Numerical fitting of oscillation splittings and mixing angles is separate; genuine
   output-side `Foundations.Parameters.paramsOn = 5`, `predictionsOn = 4`, `volume = 0` proofs measuring
   observable-space dimension without counting equation constants are proved for `A₁` in
   `Foundations/CorePhysicsParameters.lean` (`a1_physical_locus_exact_params_and_volume`) and for
   `A₂` in `Foundations/TwoZeroA2Parameters.lean` (`a2_physical_locus_exact_params_and_volume`).)
4. **Frampton–Glashow–Yanagida (FGY 2002) Minimal Two-Zero `2 ν_R` Seesaw:**
   Explicit `Y = !![0, a2; a1, 0; b1, b2]` and `invMR = diag(r1, r2)` produce `M_ν = Y * invMR * Yᵀ`
   with `M_{eμ} = 0`, `det M_ν = 0`, `rank M_ν ≤ 2`, exact column-rescaling invariance absorbing
   `(r1, r2)` into `Y`, an explicit rank-2 non-decoupling witness, and equation-side bookkeeping
   counts (`7 - 5 = 2` at low energy vs. `7 - 7 = 0` in the UV count, which includes 2 heavy-sector
   scales unobservable in low-energy `M_ν` alone).
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix

private lemma tz_rank_eq_three_of_det_ne_zero (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet : M.det ≠ 0) : M.rank = 3 := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have h1 : (M * M⁻¹).rank = 3 := by rw [hmul, Matrix.rank_one]; simp
  have h2 : (M * M⁻¹).rank ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
  have h3 : M.rank ≤ 3 := by simpa using Matrix.rank_le_card_height M
  omega

/-! ### 1. Complete `C(6, 2) = 15` Classification of Two-Zero Symmetric Majorana Textures -/

/-- Index of the 6 independent upper-triangular entries of a symmetric `3 × 3` Majorana mass
matrix: `0 ↦ ee`, `1 ↦ eμ`, `2 ↦ eτ`, `3 ↦ μμ`, `4 ↦ μτ`, `5 ↦ ττ`. -/
abbrev SymEntry := Fin 6

/-- Coordinates `(i, j)` with `i ≤ j` corresponding to each upper-triangular entry. -/
def symEntryCoords : SymEntry → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)

/-- Evaluation of a `3 × 3` matrix at upper-triangular entry `e : SymEntry`. -/
def symEntryVal (M : Matrix (Fin 3) (Fin 3) ℂ) (e : SymEntry) : ℂ :=
  M (symEntryCoords e).1 (symEntryCoords e).2

/-- `U(1)_L³` rephasing charge vector `(φ_e, φ_μ, φ_τ) ↦ φ_i + φ_j` on `M_{ij}` derived directly
from `symEntryCoords e`. -/
def symEntryPhaseWeight (e : SymEntry) (k : Fin 3) : ℚ :=
  (if k = (symEntryCoords e).1 then 1 else 0) + (if k = (symEntryCoords e).2 then 1 else 0)

theorem symEntryCoords_upper_and_injective :
    (∀ e : SymEntry, (symEntryCoords e).1 ≤ (symEntryCoords e).2) ∧
    Function.Injective symEntryCoords := by
  refine ⟨by decide, ?_⟩
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | cases h

/-- All 15 two-zero texture classes of a symmetric `3 × 3` Majorana neutrino mass matrix
(Frampton–Glashow–Marfatia 2002 nomenclature). -/
inductive TwoZeroClass where
  | A1 | A2 | B1 | B2 | B3 | B4 | C
  | D1 | D2
  | E1 | E2 | E3
  | F1 | F2 | F3
  deriving DecidableEq, Repr

/-- The canonical ordered pair `(p, q)` with `p < q` of vanishing upper-triangular entries. -/
def TwoZeroClass.zeroPair : TwoZeroClass → SymEntry × SymEntry
  | .A1 => (0, 1)  -- {ee, eμ}
  | .A2 => (0, 2)  -- {ee, eτ}
  | .B1 => (2, 3)  -- {eτ, μμ}
  | .B2 => (1, 5)  -- {eμ, ττ}
  | .B3 => (1, 3)  -- {eμ, μμ}
  | .B4 => (2, 5)  -- {eτ, ττ}
  | .C  => (3, 5)  -- {μμ, ττ}
  | .D1 => (3, 4)  -- {μμ, μτ}
  | .D2 => (4, 5)  -- {μτ, ττ}
  | .E1 => (1, 2)  -- {eμ, eτ}
  | .E2 => (1, 4)  -- {eμ, μτ}
  | .E3 => (2, 4)  -- {eτ, μτ}
  | .F1 => (0, 3)  -- {ee, μμ}
  | .F2 => (0, 5)  -- {ee, ττ}
  | .F3 => (0, 4)  -- {ee, μτ}

theorem TwoZeroClass.zeroPair_lt (c : TwoZeroClass) : c.zeroPair.1 < c.zeroPair.2 := by
  cases c <;> decide

/-- Inverse map from ordered pairs `p < q` in `SymEntry` to `TwoZeroClass`. -/
def TwoZeroClass.ofOrderedPair (p : { q : SymEntry × SymEntry // q.1 < q.2 }) : TwoZeroClass :=
  match p.1.1.val, p.1.2.val with
  | 0, 1 => .A1
  | 0, 2 => .A2
  | 0, 3 => .F1
  | 0, 4 => .F3
  | 0, 5 => .F2
  | 1, 2 => .E1
  | 1, 3 => .B3
  | 1, 4 => .E2
  | 1, 5 => .B2
  | 2, 3 => .B1
  | 2, 4 => .E3
  | 2, 5 => .B4
  | 3, 4 => .D1
  | 3, 5 => .C
  | 4, 5 => .D2
  | _, _ => .A1

/-- Explicit bijection between `TwoZeroClass` and `{ (p, q) : Fin 6 × Fin 6 | p < q }`. -/
def TwoZeroClass.toOrderedPair : TwoZeroClass ≃ { q : SymEntry × SymEntry // q.1 < q.2 } where
  toFun c := ⟨c.zeroPair, c.zeroPair_lt⟩
  invFun := TwoZeroClass.ofOrderedPair
  left_inv c := by cases c <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl

instance : Fintype TwoZeroClass := Fintype.ofEquiv _ TwoZeroClass.toOrderedPair.symm

/-- **Exact `C(6, 2) = 15` Completeness Theorem:** `TwoZeroClass` is in bijection with all
`15` ordered pairs `p < q` of upper-triangular entries of a symmetric `3 × 3` matrix. -/
theorem twoZeroClass_card_eq_fifteen :
    Fintype.card TwoZeroClass = 15 ∧
    Fintype.card { q : SymEntry × SymEntry // q.1 < q.2 } = 15 ∧
    Nat.choose 6 2 = 15 := by
  have hPair : Fintype.card { q : SymEntry × SymEntry // q.1 < q.2 } = 15 := by decide
  have hCls : Fintype.card TwoZeroClass = 15 := by
    rw [Fintype.card_congr TwoZeroClass.toOrderedPair, hPair]
  exact ⟨hCls, hPair, by decide⟩

/-- The 7 Frampton–Glashow–Marfatia (2002) texture classes (`A1, A2, B1, B2, B3, B4, C`). -/
def TwoZeroClass.isFGMViable : TwoZeroClass → Bool
  | .A1 | .A2 | .B1 | .B2 | .B3 | .B4 | .C => true
  | _ => false

/-- The 3 block-decoupling off-diagonal pairs (`E1, E2, E3`). -/
def TwoZeroClass.isEClass : TwoZeroClass → Bool
  | .E1 | .E2 | .E3 => true
  | _ => false

/-- The remaining 5 classes (`D1, D2, F1, F2, F3`). -/
def TwoZeroClass.isDFClass : TwoZeroClass → Bool
  | .D1 | .D2 | .F1 | .F2 | .F3 => true
  | _ => false

theorem twoZeroClass_partition_counts :
    Fintype.card { c : TwoZeroClass // c.isFGMViable = true } = 7 ∧
    Fintype.card { c : TwoZeroClass // c.isEClass = true } = 3 ∧
    Fintype.card { c : TwoZeroClass // c.isDFClass = true } = 5 := by
  decide

/-- A symmetric `3 × 3` complex matrix `M` realizes two-zero texture class `c` iff `Mᵀ = M`
and both designated upper-triangular entries vanish. -/
def SatisfiesTwoZero (c : TwoZeroClass) (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M.transpose = M ∧ symEntryVal M c.zeroPair.1 = 0 ∧ symEntryVal M c.zeroPair.2 = 0

/-- Compatibility bridge with `ConstrainedSeesawPredictivity.TwoZeroTextureA1`. -/
theorem twoZeroTextureA1_satisfies_class_A1 (t : TwoZeroTextureA1) :
    SatisfiesTwoZero .A1 t.toMatrix :=
  ⟨t.toMatrix_symm, (twoZeroA1_predicts_zero_mbb t).1, (twoZeroA1_predicts_zero_mbb t).2.1⟩

/-! ### 2. Exact Algebraic Decoupling Obstruction for All 3 `E`-Class Textures (`E1, E2, E3`) -/

/-- A `3 × 3` mass matrix decouples generation `i` iff all off-diagonal couplings to `i` vanish,
making the flavor basis vector `e_i` an exact mass eigenstate (forcing two PMNS mixing elements
in row `i` to vanish, contradicting 3-flavor neutrino oscillations). -/
def DecouplesGeneration (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → M i j = 0 ∧ M j i = 0

/-- Any decoupled generation `i` has standard basis vector `e_i = Pi.single i 1` as an exact
eigenvector of `M` with eigenvalue `M i i`. -/
theorem decouplesGeneration_implies_stdBasis_eigenvector (M : Matrix (Fin 3) (Fin 3) ℂ)
    (i : Fin 3) (h : ∀ j : Fin 3, j ≠ i → M i j = 0 ∧ M j i = 0) :
    M *ᵥ Pi.single i (1 : ℂ) = (M i i) • Pi.single i (1 : ℂ) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hki, (h k hki).2]

/-- Flavor generation decoupled by each `E`-class texture: `E1 ↦ e (0)`, `E2 ↦ μ (1)`,
`E3 ↦ τ (2)`. -/
def eClassDecoupledGen : TwoZeroClass → Fin 3
  | .E1 => 0
  | .E2 => 1
  | .E3 => 2
  | _ => 0

/-- **Exact Algebraic Decoupling Obstruction (`E1, E2, E3`):**
Every symmetric matrix realizing `E1`, `E2`, or `E3` decouples flavor generation
`i = eClassDecoupledGen c` (`0, 1, 2` respectively) and has `Pi.single i 1` as an exact
eigenvector `M *ᵥ e_i = (M i i) • e_i`. -/
theorem eClass_textures_decouple_generation (c : TwoZeroClass) (hE : c.isEClass = true)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hSat : SatisfiesTwoZero c M) :
    DecouplesGeneration M ∧
    M *ᵥ Pi.single (eClassDecoupledGen c) (1 : ℂ) =
      (M (eClassDecoupledGen c) (eClassDecoupledGen c)) • Pi.single (eClassDecoupledGen c) (1 : ℂ) := by
  rcases hSat with ⟨hSym, hZ1, hZ2⟩
  have hEntry : ∀ a b : Fin 3, M b a = M a b := fun a b => by
    have := congrFun (congrFun hSym a) b
    simpa [Matrix.transpose_apply] using this
  have hDec : ∀ j : Fin 3, j ≠ eClassDecoupledGen c →
      M (eClassDecoupledGen c) j = 0 ∧ M j (eClassDecoupledGen c) = 0 := by
    cases c with
    | E1 =>
      simp only [TwoZeroClass.zeroPair, symEntryVal, symEntryCoords] at hZ1 hZ2
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨hZ1, by simpa [eClassDecoupledGen, hEntry 0 1] using hZ1⟩
      · exact ⟨hZ2, by simpa [eClassDecoupledGen, hEntry 0 2] using hZ2⟩
    | E2 =>
      simp only [TwoZeroClass.zeroPair, symEntryVal, symEntryCoords] at hZ1 hZ2
      intro j hj
      fin_cases j
      · exact ⟨by simpa [eClassDecoupledGen, hEntry 0 1] using hZ1, hZ1⟩
      · exact absurd rfl hj
      · exact ⟨hZ2, by simpa [eClassDecoupledGen, hEntry 1 2] using hZ2⟩
    | E3 =>
      simp only [TwoZeroClass.zeroPair, symEntryVal, symEntryCoords] at hZ1 hZ2
      intro j hj
      fin_cases j
      · exact ⟨by simpa [eClassDecoupledGen, hEntry 0 2] using hZ1, hZ1⟩
      · exact ⟨by simpa [eClassDecoupledGen, hEntry 1 2] using hZ2, hZ2⟩
      · exact absurd rfl hj
    | _ => simp [TwoZeroClass.isEClass] at hE
  exact ⟨⟨eClassDecoupledGen c, hDec⟩,
    decouplesGeneration_implies_stdBasis_eigenvector M (eClassDecoupledGen c) hDec⟩

/-! ### 3. All 7 FGM-Viable Textures: Faithful `U(1)_L³`, Rank-3 Witnesses & Equation-Side Bookkeeping -/

/-- Three selected nonzero upper-triangular entries for each of the 7 FGM textures whose
`U(1)_L³` phase weights span `ℚ³`. -/
def fgmPhaseTriple : TwoZeroClass → Fin 3 → SymEntry
  | .A1 => ![2, 3, 5]  -- {eτ, μμ, ττ}, det = 4
  | .A2 => ![1, 3, 5]  -- {eμ, μμ, ττ}, det = 4
  | .B1 => ![0, 1, 5]  -- {ee, eμ, ττ}, det = 4
  | .B2 => ![0, 2, 3]  -- {ee, eτ, μμ}, det = -4
  | .B3 => ![0, 4, 5]  -- {ee, μτ, ττ}, det = 4
  | .B4 => ![0, 3, 4]  -- {ee, μμ, μτ}, det = 4
  | .C  => ![0, 1, 2]  -- {ee, eμ, eτ}, det = 2
  | _   => ![0, 3, 5]

/-- `3 × 3` phase-weight submatrix of `U(1)_e × U(1)_μ × U(1)_τ` acting on `fgmPhaseTriple c`. -/
def fgmPhaseSubmatrix (c : TwoZeroClass) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun r k => symEntryPhaseWeight (fgmPhaseTriple c r) k

/-- **Faithful `U(1)_L³` Phase Action Across All 7 FGM Textures:**
For every `c ∈ {A1, A2, B1, B2, B3, B4, C}`, the 3 chosen entries avoid both zeros of `c`,
`det (fgmPhaseSubmatrix c) ≠ 0`, and the continuous phase-stabilizer kernel is `{0}`. -/
theorem fgm_phase_action_faithful (c : TwoZeroClass) (hFGM : c.isFGMViable = true) :
    (∀ r : Fin 3, fgmPhaseTriple c r ≠ c.zeroPair.1 ∧ fgmPhaseTriple c r ≠ c.zeroPair.2) ∧
    (fgmPhaseSubmatrix c).det ≠ 0 ∧
    (∀ φ : Fin 3 → ℚ,
      (∀ e : SymEntry, e ≠ c.zeroPair.1 → e ≠ c.zeroPair.2 →
        (∑ k : Fin 3, symEntryPhaseWeight e k * φ k) = 0) →
      φ = 0) := by
  have hAvoid : ∀ r : Fin 3, fgmPhaseTriple c r ≠ c.zeroPair.1 ∧
      fgmPhaseTriple c r ≠ c.zeroPair.2 := by
    cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM <;> decide
  have hDet : (fgmPhaseSubmatrix c).det ≠ 0 := by
    cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM
    all_goals
      rw [Matrix.det_fin_three]
      simp [fgmPhaseSubmatrix, fgmPhaseTriple, symEntryPhaseWeight, symEntryCoords]
  refine ⟨hAvoid, hDet, ?_⟩
  intro φ hKern
  have hMulZero : fgmPhaseSubmatrix c *ᵥ φ = 0 := by
    ext r
    exact hKern (fgmPhaseTriple c r) (hAvoid r).1 (hAvoid r).2
  have hInv : (fgmPhaseSubmatrix c)⁻¹ * fgmPhaseSubmatrix c = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)
  calc
    φ = (1 : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ φ := (Matrix.one_mulVec φ).symm
    _ = ((fgmPhaseSubmatrix c)⁻¹ * fgmPhaseSubmatrix c) *ᵥ φ := by rw [hInv]
    _ = (fgmPhaseSubmatrix c)⁻¹ *ᵥ (fgmPhaseSubmatrix c *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (fgmPhaseSubmatrix c)⁻¹ *ᵥ 0 := by rw [hMulZero]
    _ = 0 := Matrix.mulVec_zero _

/-- Equation-side (naive) real parameter-counting bookkeeping for an FGM two-zero texture:
`dim(M_ν) - #phase_redefinitions = 8 - 3 = 5` (`4` complex entries minus `3` faithfully absorbed
`U(1)_L³` charged-lepton phases). For genuine output-side `Foundations.Parameters.paramsOn = 5` proofs
(measuring observable-space dimension without counting equation constants), see
`Foundations/CorePhysicsParameters.lean` (`a1_physical_locus_exact_params_and_volume`) and
`Foundations/TwoZeroA2Parameters.lean` (`a2_physical_locus_exact_params_and_volume`). -/
def fgmDerivedParams : ℕ := dimComplexMat 1 4 - 3

theorem fgmDerivedParams_eq_five :
    fgmDerivedParams = 5 ∧ (dimSymComplexMat 3 - 4) - 3 = 5 := by
  decide

/-- Explicit symmetric, full-rank (`det ≠ 0`), **non-decoupling** `3 × 3` complex Majorana
witness matrix for each of the 7 FGM-viable two-zero textures. -/
def fgmWitnessMatrix : TwoZeroClass → Matrix (Fin 3) (Fin 3) ℂ
  | .A1 => !![0, 0, 1; 0, 1, 1; 1, 1, 1]  -- det = -1
  | .A2 => !![0, 1, 0; 1, 1, 1; 0, 1, 1]  -- det = -1
  | .B1 => !![1, 1, 0; 1, 0, 1; 0, 1, 1]  -- det = -2
  | .B2 => !![1, 0, 1; 0, 1, 1; 1, 1, 0]  -- det = -2
  | .B3 => !![1, 0, 1; 0, 0, 1; 1, 1, 1]  -- det = -1
  | .B4 => !![1, 1, 0; 1, 1, 1; 0, 1, 0]  -- det = -1
  | .C  => !![1, 1, 1; 1, 0, 1; 1, 1, 0]  -- det = 1
  | _   => 0

private def fgmPartner : TwoZeroClass → Fin 3 → Fin 3
  | .A1 | .B2 | .B3 => ![2, 2, 0]
  | .A2 | .B1 | .B4 => ![1, 0, 1]
  | .C              => ![1, 0, 0]
  | _               => ![1, 0, 0]

private lemma fgmWitnessMatrix_nondecoupling (c : TwoZeroClass) (hFGM : c.isFGMViable = true) :
    ¬ DecouplesGeneration (fgmWitnessMatrix c) := by
  intro ⟨i, hi⟩
  have hne : fgmPartner c i ≠ i := by
    cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM <;> fin_cases i <;> decide
  have hz := (hi (fgmPartner c i) hne).1
  cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM <;>
    fin_cases i <;> simp [fgmPartner, fgmWitnessMatrix] at hz

/-- **All 7 FGM Textures Admit Rank-3 Non-Decoupling Witnesses (with Equation-Side Bookkeeping):**
For every `c ∈ {A1, A2, B1, B2, B3, B4, C}`, `fgmWitnessMatrix c` satisfies `SatisfiesTwoZero c`,
does not decouple any generation, and has `det ≠ 0` and `rank = 3`. The final conjunct records
the equation-side parameter-counting bookkeeping `lowEnergyNeutrinoObsOfRank 3 - fgmDerivedParams =
9 - 5 = 4` (`dim(M_ν) - #phase_redefinitions = 8 - 3 = 5`); genuine output-side
`Foundations.Parameters.paramsOn = 5` (`predictionsOn = 4`, `volume = 0`) proofs live in
`Foundations/CorePhysicsParameters.lean` (`A₁`) and `Foundations/TwoZeroA2Parameters.lean` (`A₂`). -/
theorem fgm_all_seven_positive_prediction_margin (c : TwoZeroClass)
    (hFGM : c.isFGMViable = true) :
    SatisfiesTwoZero c (fgmWitnessMatrix c) ∧
    ¬ DecouplesGeneration (fgmWitnessMatrix c) ∧
    (fgmWitnessMatrix c).det ≠ 0 ∧
    (fgmWitnessMatrix c).rank = 3 ∧
    (lowEnergyNeutrinoObsOfRank (fgmWitnessMatrix c).rank : ℤ) - (fgmDerivedParams : ℤ) = 4 := by
  have hSat : SatisfiesTwoZero c (fgmWitnessMatrix c) := by
    cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM
    all_goals
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [fgmWitnessMatrix],
        by simp [symEntryVal, symEntryCoords, TwoZeroClass.zeroPair, fgmWitnessMatrix],
        by simp [symEntryVal, symEntryCoords, TwoZeroClass.zeroPair, fgmWitnessMatrix]⟩
  have hDet : (fgmWitnessMatrix c).det ≠ 0 := by
    cases c <;> simp [TwoZeroClass.isFGMViable] at hFGM
    all_goals
      rw [Matrix.det_fin_three]
      simp [fgmWitnessMatrix]
      try norm_num
  have hRk : (fgmWitnessMatrix c).rank = 3 := tz_rank_eq_three_of_det_ne_zero _ hDet
  have hDiff : (lowEnergyNeutrinoObsOfRank (fgmWitnessMatrix c).rank : ℤ) -
      (fgmDerivedParams : ℤ) = 4 := by
    rw [hRk, fgmDerivedParams_eq_five.1]
    simp [lowEnergyNeutrinoObsOfRank]
  exact ⟨hSat, fgmWitnessMatrix_nondecoupling c hFGM, hDet, hRk, hDiff⟩

/-- **Sharp Algebraic Predictions of FGM Classes `A1`, `A2`, and `C`:**
- Every matrix in `A1` or `A2` predicts vanishing neutrinoless double-beta decay amplitude
  `M 0 0 = 0` (`m_{ββ} = |M_{ee}| = 0`).
- Every matrix in `C` satisfies `M 1 1 = 0 ∧ M 2 2 = 0` and exact trace identity
  `Matrix.trace M = M 0 0`. -/
theorem fgm_sharp_algebraic_predictions (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (SatisfiesTwoZero .A1 M → M 0 0 = 0) ∧
    (SatisfiesTwoZero .A2 M → M 0 0 = 0) ∧
    (SatisfiesTwoZero .C M → M 1 1 = 0 ∧ M 2 2 = 0 ∧ Matrix.trace M = M 0 0) := by
  refine ⟨fun h => h.2.1, fun h => h.2.1, fun h => ?_⟩
  have h11 : M 1 1 = 0 := h.2.1
  have h22 : M 2 2 = 0 := h.2.2
  refine ⟨h11, h22, ?_⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h11, h22]

/-! ### 4. Frampton–Glashow–Yanagida (FGY 2002) Minimal Two-Zero `2 ν_R` Seesaw -/

/-- Frampton–Glashow–Yanagida (2002) minimal two-zero `2 ν_R` Type-I seesaw data:
Dirac Yukawa `Y = !![0, a2; a1, 0; b1, b2]` (`Y_{e1} = Y_{μ2} = 0`) and diagonal inverse
heavy Majorana mass matrix `invMR = diag(r1, r2)`. -/
structure FGYSeesawA1 where
  a1 : ℂ
  b1 : ℂ
  a2 : ℂ
  b2 : ℂ
  r1 : ℂ
  r2 : ℂ

def FGYSeesawA1.diracYukawa (s : FGYSeesawA1) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![0, s.a2; s.a1, 0; s.b1, s.b2]

def FGYSeesawA1.invMR (s : FGYSeesawA1) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s.r1, 0; 0, s.r2]

/-- Seesaw light Majorana mass matrix `M_ν = Y * invMR * Yᵀ` (up to `-v²`). -/
def FGYSeesawA1.massMatrix (s : FGYSeesawA1) : Matrix (Fin 3) (Fin 3) ℂ :=
  s.diracYukawa * s.invMR * s.diracYukawa.transpose

/-- **Explicit Seesaw Evaluation for `FGYSeesawA1`:**
Yields an exact symmetric mass matrix with vanishing `(e, μ)` entry `M 0 1 = M 1 0 = 0`,
`M 0 0 = r2 * a2^2`, `M 1 1 = r1 * a1^2`, etc. -/
theorem fgyA1_massMatrix_explicit (s : FGYSeesawA1) :
    s.massMatrix =
      !![s.r2 * s.a2 ^ 2,    0,                  s.r2 * s.a2 * s.b2;
         0,                  s.r1 * s.a1 ^ 2,    s.r1 * s.a1 * s.b1;
         s.r2 * s.a2 * s.b2, s.r1 * s.a1 * s.b1, s.r1 * s.b1 ^ 2 + s.r2 * s.b2 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FGYSeesawA1.massMatrix, FGYSeesawA1.diracYukawa, FGYSeesawA1.invMR,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring

theorem fgyA1_massMatrix_symm_and_zero_emu (s : FGYSeesawA1) :
    s.massMatrix.transpose = s.massMatrix ∧ s.massMatrix 0 1 = 0 ∧ s.massMatrix 1 0 = 0 := by
  rw [fgyA1_massMatrix_explicit]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp, by simp⟩

/-- **Exact Simultaneous Prediction (`m_{lightest} = 0` and `M_{eμ} = 0`):**
Every `FGYSeesawA1` mass matrix satisfies `det M_ν = 0` and `rank M_ν ≤ 2`. -/
theorem fgyA1_det_zero_and_rank_le_two (s : FGYSeesawA1) :
    s.massMatrix.det = 0 ∧ s.massMatrix.rank ≤ 2 ∧ s.massMatrix 0 1 = 0 := by
  have hDet : s.massMatrix.det = 0 := by
    rw [fgyA1_massMatrix_explicit, Matrix.det_fin_three]
    simp
    ring
  have hRk : s.massMatrix.rank ≤ 2 :=
    (seesaw_massMatrix_rank_le 2 s.diracYukawa s.invMR).1
  exact ⟨hDet, hRk, (fgyA1_massMatrix_symm_and_zero_emu s).2.1⟩

/-- **Exact Column-Rescaling Invariance (Heavy-Scale Absorption into `Y`):**
Rescaling `(a1, b1)` by `λ1` and `(a2, b2)` by `λ2` is algebraically identical to rescaling
`(r1, r2)` by `(λ1^2, λ2^2)`, proving why `(r1, r2)` drop out of low-energy `M_ν` into the
4 effective complex couplings `(√r1·a1, √r1·b1, √r2·a2, √r2·b2)`. -/
theorem fgyA1_massMatrix_scale_invariance (a1 b1 a2 b2 r1 r2 c1 c2 : ℂ) :
    (FGYSeesawA1.mk (c1 * a1) (c1 * b1) (c2 * a2) (c2 * b2) r1 r2).massMatrix =
      (FGYSeesawA1.mk a1 b1 a2 b2 (c1 ^ 2 * r1) (c2 ^ 2 * r2)).massMatrix := by
  rw [fgyA1_massMatrix_explicit, fgyA1_massMatrix_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring

/-- `U(1)_L³` phase-weight submatrix on the 3 Yukawa entries `(Y_{0,1}=a2, Y_{1,0}=a1, Y_{2,0}=b1)`
is the `3 × 3` identity (`det = 1 ≠ 0`), so all 3 charged-lepton phases are faithfully removed. -/
def fgyA1PhaseChargeMatrix : Matrix (Fin 3) (Fin 3) ℚ := 1

theorem fgyA1_phase_action_faithful :
    fgyA1PhaseChargeMatrix.det = 1 ∧ fgyA1PhaseChargeMatrix.det ≠ 0 := by
  simp [fgyA1PhaseChargeMatrix]

/-- **Equation-Side (Naive) Parameter Bookkeeping for `FGYSeesawA1`:**
- Low-energy bookkeeping count: `4` rescaled complex entries (`8` real) minus `3` `U(1)_L³` phases
  = `5` real constants in `M_ν`.
- UV bookkeeping count: `2` real heavy Majorana masses `(M₁, M₂)` plus `5` Yukawa constants
  = `7` real UV constants (`11 - 4` vs. unconstrained `2 ν_R` seesaw; the 2 heavy scales enter
  UV physics but do not appear in low-energy `M_ν` alone).
These are equation-side algebraic counts, distinct from output-side `Foundations.Parameters.paramsOn`. -/
def fgyA1EffectiveLowEnergyParams : ℕ := dimComplexMat 1 4 - 3
def fgyA1UVParams : ℕ := 2 + fgyA1EffectiveLowEnergyParams

theorem fgyA1_param_counts_exact :
    fgyA1EffectiveLowEnergyParams = 5 ∧
    fgyA1UVParams = 7 ∧
    seesawOrbitStabilizerExtraParams 3 2 - 4 = fgyA1UVParams := by
  decide

/-- Explicit non-decoupling rank-2 `FGYSeesawA1` witness (`a1=b1=a2=b2=r1=r2=1`), giving
`M_ν = !![1, 0, 1; 0, 1, 1; 1, 1, 2]`. -/
def fgyA1Witness : FGYSeesawA1 := ⟨1, 1, 1, 1, 1, 1⟩

/-- **Rank-2 Non-Decoupling Witness and Equation-Side Bookkeeping for `FGYSeesawA1`:**
1. `fgyA1Witness.massMatrix` has exact `rank = 2`, `det = 0`, `M 0 1 = 0`, and does not
   decouple any generation (`¬ DecouplesGeneration`).
2. Equation-side bookkeeping compares `lowEnergyNeutrinoObsOfRank 2 = 7` against
   `fgyA1EffectiveLowEnergyParams = 5` (`7 - 5 = 2`) and against the UV count
   `fgyA1UVParams = 7` (`7 - 7 = 0`, counting the 2 unobservable heavy-sector scales `M₁, M₂`).
   These arithmetic differences are equation-side bookkeeping rather than output-side
   `Foundations.Parameters.paramsOn` proofs. -/
theorem fgyA1_effective_prediction_margin :
    fgyA1Witness.massMatrix.rank = 2 ∧
    fgyA1Witness.massMatrix.det = 0 ∧
    fgyA1Witness.massMatrix 0 1 = 0 ∧
    ¬ DecouplesGeneration fgyA1Witness.massMatrix ∧
    lowEnergyNeutrinoObsOfRank fgyA1Witness.massMatrix.rank = 7 ∧
    (lowEnergyNeutrinoObsOfRank fgyA1Witness.massMatrix.rank : ℤ) -
      (fgyA1EffectiveLowEnergyParams : ℤ) = 2 ∧
    (lowEnergyNeutrinoObsOfRank fgyA1Witness.massMatrix.rank : ℤ) -
      (fgyA1UVParams : ℤ) = 0 := by
  have hDetRk := fgyA1_det_zero_and_rank_le_two fgyA1Witness
  let P : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0]
  let Q : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]
  have hPMQ : P * fgyA1Witness.massMatrix * Q = 1 := by
    rw [fgyA1_massMatrix_explicit]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, fgyA1Witness, Matrix.mul_apply, Fin.sum_univ_three]
  have hRkGe : 2 ≤ fgyA1Witness.massMatrix.rank := by
    have h1 : (P * fgyA1Witness.massMatrix * Q).rank = 2 := by
      rw [hPMQ, Matrix.rank_one]; simp
    have h2 : (P * fgyA1Witness.massMatrix * Q).rank ≤ (P * fgyA1Witness.massMatrix).rank :=
      Matrix.rank_mul_le_left _ _
    have h3 : (P * fgyA1Witness.massMatrix).rank ≤ fgyA1Witness.massMatrix.rank :=
      Matrix.rank_mul_le_right _ _
    omega
  have hRk : fgyA1Witness.massMatrix.rank = 2 := by omega
  have hNoDec : ¬ DecouplesGeneration fgyA1Witness.massMatrix := by
    intro ⟨i, hi⟩
    rw [fgyA1_massMatrix_explicit] at hi
    fin_cases i
    · have := (hi 2 (by decide)).1; simp [fgyA1Witness] at this
    · have := (hi 2 (by decide)).1; simp [fgyA1Witness] at this
    · have := (hi 0 (by decide)).1; simp [fgyA1Witness] at this
  have hObs : lowEnergyNeutrinoObsOfRank fgyA1Witness.massMatrix.rank = 7 := by
    rw [hRk]; rfl
  refine ⟨hRk, hDetRk.1, hDetRk.2.2, hNoDec, hObs, ?_, ?_⟩
  · rw [hObs, fgyA1_param_counts_exact.1]; norm_num
  · rw [hObs, fgyA1_param_counts_exact.2.1]; norm_num

end EverythingIsALie.Gauge.Predictivity