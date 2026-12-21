/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Explicit Mathlib-Native `A₃ ≅ D₃` Lie Isomorphism (`sl(4, ℚ) ≃ₗ⁅ℚ⁆ so(J₆)`)

Constructs the exceptional Lie algebra isomorphism `A₃ ≅ D₃` (the split rational form of the
Pati–Salam isomorphism `su(4) ≅ so(6)`) directly on Mathlib's `LieAlgebra.SpecialLinear.sl` and
`skewAdjointMatricesLieSubalgebra` / `LieAlgebra.Orthogonal.typeD` / `LieAlgebra.Orthogonal.so'`
via the exterior-square representation `Λ²(ℚ⁴) ≅ ℚ⁶`.

## Main results

1. **Pfaffian wedge form `pfaffJ6` (`Section 1`):**
   - `pfaffJ6_symm`, `pfaffJ6_mul_self`, and `pfaffJ6_dotProduct_wedge2Vec`: the symmetric
     involutive form `pfaffJ6` represents the exterior wedge pairing
     `(u₁ ∧ v₁) ∧ (u₂ ∧ v₂) = det ![u₁, v₁, u₂, v₂]` on `Λ²(ℚ⁴) ≅ ℚ⁶`.
2. **Exterior-square representation `wedge2Mat` (`Section 2`):**
   - `wedge2Mat_mulVec_wedge2Vec`: exact derivation action `(Au) ∧ v + u ∧ (Av)` on `Λ²(ℚ⁴)`.
   - `wedge2Mat_bracket`: full commutator homomorphism for all `4×4` matrices.
   - `wedge2Mat_preserves_pfaffJ6`: every traceless `A` maps into `skewAdjointMatricesLieSubalgebra pfaffJ6`.
   - `wedge2Mat_trace_mul_general`, `wedge2Mat_trace_mul`, `wedge2Mat_sl4_dynkin_index`:
     `Tr(wedge2Mat A * wedge2Mat B) = 2 * Tr(A * B)` for traceless `A, B` (Pati–Salam Dynkin
     index ratio `T(6) / T(4) = 2`).
3. **Explicit inverse & Mathlib `LieEquiv`s (`Section 3`):**
   - `a3_iso_d3_lieEquiv : SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ skewAdjointMatricesLieSubalgebra pfaffJ6`
   - `a3_iso_mathlib_typeD : SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 3) ℚ`
   - `a3_iso_mathlib_so33 : SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.so' (Fin 3) (Fin 3) ℚ`
4. **Matrix cubic-anomaly contrast (`Section 4`):**
   - `wedge2Mat_cubic_anomaly_zero`: the `6 = Λ²(4)` representation is identically cubic-anomaly-free.
   - `sl4DiagH_cubic_anomaly_eq` (`= -48`) and `sl4_fundamental_anomalous_vs_wedge2_anomaly_free`:
     explicit contrast between the anomalous fundamental `4` and the real anomaly-free `6 = Λ²(4)`.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Pfaffian Wedge Form `J₆` on `Λ²(ℚ⁴) ≅ ℚ⁶` -/

/-- Ordered basis of `Λ²(ℚ⁴)`:
`0 ↦ (0,1)`, `1 ↦ (0,2)`, `2 ↦ (0,3)`, `3 ↦ (1,2)`, `4 ↦ (1,3)`, `5 ↦ (2,3)`. -/
def pairOf : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Plücker coordinates of the decomposable 2-vector `u ∧ v ∈ Λ²(ℚ⁴)` in the `pairOf` basis. -/
def wedge2Vec (u v : Fin 4 → ℚ) : Fin 6 → ℚ := fun p =>
  let (i, j) := pairOf p
  u i * v j - u j * v i

/-- Symmetric invertible bilinear form `J₆` on `Λ²(ℚ⁴) ≅ ℚ⁶` representing the wedge product
`ω ∧ η ∈ Λ⁴(ℚ⁴) ≅ ℚ`: nonzero entries `(0,5) = (5,0) = 1`, `(1,4) = (4,1) = -1`,
`(2,3) = (3,2) = 1`. -/
def pfaffJ6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,  0,  0,  0,  0,  1;
     0,  0,  0,  0, -1,  0;
     0,  0,  0,  1,  0,  0;
     0,  0,  1,  0,  0,  0;
     0, -1,  0,  0,  0,  0;
     1,  0,  0,  0,  0,  0]

theorem pfaffJ6_symm : pfaffJ6ᵀ = pfaffJ6 := by
  ext p q
  fin_cases p <;> fin_cases q <;> rfl

theorem pfaffJ6_mul_self : pfaffJ6 * pfaffJ6 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [pfaffJ6, Matrix.mul_apply, Fin.sum_univ_six]

/-- Geometric certification of `pfaffJ6`: the pairing `(u₁ ∧ v₁)ᵀ J₆ (u₂ ∧ v₂)` equals the
`4×4` determinant `det (Matrix.of ![u₁, v₁, u₂, v₂])` (the `Λ⁴(ℚ⁴)` volume form). -/
theorem pfaffJ6_dotProduct_wedge2Vec (u₁ v₁ u₂ v₂ : Fin 4 → ℚ) :
    dotProduct (wedge2Vec u₁ v₁) (pfaffJ6 *ᵥ wedge2Vec u₂ v₂) =
      Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂]) := by
  rw [Matrix.det_succ_row_zero]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_six, Fin.sum_univ_four,
    Matrix.det_fin_three, pfaffJ6, wedge2Vec, pairOf, Fin.succAbove]
  ring

/-- The `15`-dimensional split orthogonal Lie algebra `so(J₆)` as Mathlib's
`skewAdjointMatricesLieSubalgebra pfaffJ6`. -/
abbrev soPfaff6 : LieSubalgebra ℚ (Matrix (Fin 6) (Fin 6) ℚ) :=
  skewAdjointMatricesLieSubalgebra pfaffJ6

theorem mem_soPfaff6_iff (M : Matrix (Fin 6) (Fin 6) ℚ) :
    M ∈ soPfaff6 ↔ Mᵀ * pfaffJ6 + pfaffJ6 * M = 0 := by
  rw [soPfaff6, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

/-! ### 2. Explicit Exterior-Square Representation `wedge2Mat` -/

/-- Explicit `6×6` matrix of the exterior-square action `A ↦ (A ·) ∧ id + id ∧ (A ·)` on
`Λ²(ℚ⁴)` in the `pairOf` basis. -/
def wedge2Mat (A : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun p q =>
    let (i, j) := pairOf p
    let (a, b) := pairOf q
    (if j = b then A i a else 0) - (if j = a then A i b else 0) +
    (if i = a then A j b else 0) - (if i = b then A j a else 0)

theorem wedge2Mat_one :
    wedge2Mat (1 : Matrix (Fin 4) (Fin 4) ℚ) = (2 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [wedge2Mat, pairOf, Matrix.one_apply] <;> norm_num

theorem wedge2Mat_add (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    wedge2Mat (A + B) = wedge2Mat A + wedge2Mat B := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [wedge2Mat, pairOf] <;> ring

theorem wedge2Mat_smul (c : ℚ) (A : Matrix (Fin 4) (Fin 4) ℚ) :
    wedge2Mat (c • A) = c • wedge2Mat A := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [wedge2Mat, pairOf] <;> ring

/-- Derivation identity on decomposable 2-vectors:
`wedge2Mat A *ᵥ (u ∧ v) = (A *ᵥ u) ∧ v + u ∧ (A *ᵥ v)`. -/
theorem wedge2Mat_mulVec_wedge2Vec (A : Matrix (Fin 4) (Fin 4) ℚ) (u v : Fin 4 → ℚ) :
    wedge2Mat A *ᵥ wedge2Vec u v = wedge2Vec (A *ᵥ u) v + wedge2Vec u (A *ᵥ v) := by
  funext p
  fin_cases p <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four,
      wedge2Mat, wedge2Vec, pairOf] <;>
    ring

private lemma wedge2Vec_single (q : Fin 6) :
    wedge2Vec (Pi.single (pairOf q).1 (1 : ℚ)) (Pi.single (pairOf q).2 (1 : ℚ)) =
      Pi.single q (1 : ℚ) := by
  funext p
  fin_cases q <;> fin_cases p <;> simp [wedge2Vec, pairOf]

private lemma wedge2Vec_sub_left (u₁ u₂ v : Fin 4 → ℚ) :
    wedge2Vec (u₁ - u₂) v = wedge2Vec u₁ v - wedge2Vec u₂ v := by
  funext p
  simp [wedge2Vec]
  ring

private lemma wedge2Vec_sub_right (u v₁ v₂ : Fin 4 → ℚ) :
    wedge2Vec u (v₁ - v₂) = wedge2Vec u v₁ - wedge2Vec u v₂ := by
  funext p
  simp [wedge2Vec]
  ring

private lemma wedge2Mat_bracket_mulVec (A B : Matrix (Fin 4) (Fin 4) ℚ) (u v : Fin 4 → ℚ) :
    wedge2Mat (A * B - B * A) *ᵥ wedge2Vec u v =
      (wedge2Mat A * wedge2Mat B - wedge2Mat B * wedge2Mat A) *ᵥ wedge2Vec u v := by
  rw [wedge2Mat_mulVec_wedge2Vec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    wedge2Vec_sub_left, wedge2Vec_sub_right,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    wedge2Mat_mulVec_wedge2Vec B u v, wedge2Mat_mulVec_wedge2Vec A u v,
    Matrix.mulVec_add, Matrix.mulVec_add,
    wedge2Mat_mulVec_wedge2Vec A (B *ᵥ u) v, wedge2Mat_mulVec_wedge2Vec A u (B *ᵥ v),
    wedge2Mat_mulVec_wedge2Vec B (A *ᵥ u) v, wedge2Mat_mulVec_wedge2Vec B u (A *ᵥ v)]
  abel

/-- Lie-bracket homomorphism for ALL `4×4` matrices over `ℚ`. -/
theorem wedge2Mat_bracket (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    wedge2Mat (A * B - B * A) = wedge2Mat A * wedge2Mat B - wedge2Mat B * wedge2Mat A := by
  ext p q
  have hq :
      (wedge2Mat (A * B - B * A) *ᵥ Pi.single q (1 : ℚ)) p =
        ((wedge2Mat A * wedge2Mat B - wedge2Mat B * wedge2Mat A) *ᵥ Pi.single q (1 : ℚ)) p := by
    rw [← wedge2Vec_single q, wedge2Mat_bracket_mulVec]
  simpa [Matrix.mulVec_single_one] using hq

private lemma pfaffJ6_skew_apply (M : Matrix (Fin 6) (Fin 6) ℚ) (p q : Fin 6) :
    (Mᵀ * pfaffJ6 + pfaffJ6 * M) p q =
      ∑ k : Fin 6, M k p * pfaffJ6 k q + ∑ k : Fin 6, pfaffJ6 p k * M k q := rfl

/-- Every traceless `4×4` matrix maps into `so(J₆)`:
`(wedge2Mat A)ᵀ * pfaffJ6 + pfaffJ6 * wedge2Mat A = 0`. -/
theorem wedge2Mat_preserves_pfaffJ6 (A : Matrix (Fin 4) (Fin 4) ℚ) (hTr : Matrix.trace A = 0) :
    (wedge2Mat A)ᵀ * pfaffJ6 + pfaffJ6 * wedge2Mat A = 0 := by
  have hTr' : A 0 0 + A 1 1 + A 2 2 + A 3 3 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_four] using hTr
  ext p q
  rw [pfaffJ6_skew_apply]
  fin_cases p <;> fin_cases q <;>
    simp [wedge2Mat, pairOf, pfaffJ6, Fin.sum_univ_six] <;>
    linarith

/-- General trace-product identity on `Λ²(ℚ⁴)`:
`Tr(wedge2Mat A * wedge2Mat B) = 2 * Tr(A * B) + Tr(A) * Tr(B)`. -/
theorem wedge2Mat_trace_mul_general (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    Matrix.trace (wedge2Mat A * wedge2Mat B) =
      2 * Matrix.trace (A * B) + Matrix.trace A * Matrix.trace B := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, wedge2Mat, pairOf]
  ring

/-- Exact Pati–Salam Dynkin index ratio `T(6) / T(4) = 2` for all traceless `4×4` matrices. -/
theorem wedge2Mat_trace_mul (A B : Matrix (Fin 4) (Fin 4) ℚ)
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) :
    Matrix.trace (wedge2Mat A * wedge2Mat B) = 2 * Matrix.trace (A * B) := by
  rw [wedge2Mat_trace_mul_general, hA, hB]
  ring

/-- Dynkin index ratio `T(6) / T(4) = 2` stated directly on `LieAlgebra.SpecialLinear.sl (Fin 4) ℚ`. -/
theorem wedge2Mat_sl4_dynkin_index (A B : SpecialLinear.sl (Fin 4) ℚ) :
    Matrix.trace (wedge2Mat A.val * wedge2Mat B.val) = 2 * Matrix.trace (A.val * B.val) :=
  wedge2Mat_trace_mul A.val B.val (LinearMap.mem_ker.mp A.property) (LinearMap.mem_ker.mp B.property)

/-! ### 3. Explicit Inverse & Full Mathlib `LieEquiv`s (`A₃ ≅ D₃ ≅ so(3, 3)`) -/

/-- Explicit linear inverse `so(J₆) → sl(4, ℚ)` recovering every off-diagonal and diagonal entry
of `A` from `M = wedge2Mat A`. -/
def invWedge2Mat (M : Matrix (Fin 6) (Fin 6) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(M 0 0 + M 1 1 - M 3 3) / 2,  M 1 3,                         M 2 5,                          -M 0 4;
     M 3 1,                        (M 0 0 - M 1 1 + M 3 3) / 2,   M 0 1,                          M 0 2;
     M 5 2,                        M 1 0,                         (-M 0 0 + M 1 1 + M 3 3) / 2,   M 1 2;
     -M 4 0,                       M 2 0,                         M 2 1,                          -(M 0 0 + M 1 1 + M 3 3) / 2]

theorem invWedge2Mat_trace_zero (M : Matrix (Fin 6) (Fin 6) ℚ) :
    Matrix.trace (invWedge2Mat M) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, invWedge2Mat]
  ring

theorem invWedge2Mat_wedge2Mat (A : Matrix (Fin 4) (Fin 4) ℚ) (hTr : Matrix.trace A = 0) :
    invWedge2Mat (wedge2Mat A) = A := by
  have hTr' : A 0 0 + A 1 1 + A 2 2 + A 3 3 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_four] using hTr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invWedge2Mat, wedge2Mat, pairOf] <;> linarith

private lemma pfaffJ6_skew_entry {M : Matrix (Fin 6) (Fin 6) ℚ}
    (hM : Mᵀ * pfaffJ6 + pfaffJ6 * M = 0) (p q : Fin 6) :
    ∑ k : Fin 6, M k p * pfaffJ6 k q + ∑ k : Fin 6, pfaffJ6 p k * M k q = 0 := by
  rw [← pfaffJ6_skew_apply, hM]; rfl

theorem wedge2Mat_invWedge2Mat (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : Mᵀ * pfaffJ6 + pfaffJ6 * M = 0) :
    wedge2Mat (invWedge2Mat M) = M := by
  have h50 : M 5 0 = 0 := by
    have h := pfaffJ6_skew_entry hM 0 0; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h41 : M 4 1 = 0 := by
    have h := pfaffJ6_skew_entry hM 1 1; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h32 : M 3 2 = 0 := by
    have h := pfaffJ6_skew_entry hM 2 2; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h23 : M 2 3 = 0 := by
    have h := pfaffJ6_skew_entry hM 3 3; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h14 : M 1 4 = 0 := by
    have h := pfaffJ6_skew_entry hM 4 4; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h05 : M 0 5 = 0 := by
    have h := pfaffJ6_skew_entry hM 5 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h55 : M 5 5 = -M 0 0 := by
    have h := pfaffJ6_skew_entry hM 0 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h44 : M 4 4 = -M 1 1 := by
    have h := pfaffJ6_skew_entry hM 1 4; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h22 : M 2 2 = -M 3 3 := by
    have h := pfaffJ6_skew_entry hM 2 3; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h51 : M 5 1 = M 4 0 := by
    have h := pfaffJ6_skew_entry hM 0 1; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h30 : M 3 0 = -M 5 2 := by
    have h := pfaffJ6_skew_entry hM 0 2; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h53 : M 5 3 = -M 2 0 := by
    have h := pfaffJ6_skew_entry hM 0 3; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h54 : M 5 4 = M 1 0 := by
    have h := pfaffJ6_skew_entry hM 0 4; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h42 : M 4 2 = M 3 1 := by
    have h := pfaffJ6_skew_entry hM 1 2; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h43 : M 4 3 = M 2 1 := by
    have h := pfaffJ6_skew_entry hM 1 3; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h45 : M 4 5 = M 0 1 := by
    have h := pfaffJ6_skew_entry hM 1 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h34 : M 3 4 = M 1 2 := by
    have h := pfaffJ6_skew_entry hM 2 4; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h35 : M 3 5 = -M 0 2 := by
    have h := pfaffJ6_skew_entry hM 2 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h24 : M 2 4 = M 1 3 := by
    have h := pfaffJ6_skew_entry hM 3 4; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h03 : M 0 3 = -M 2 5 := by
    have h := pfaffJ6_skew_entry hM 3 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  have h15 : M 1 5 = M 0 4 := by
    have h := pfaffJ6_skew_entry hM 4 5; simp [pfaffJ6, Fin.sum_univ_six] at h; linarith
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [wedge2Mat, pairOf, invWedge2Mat, h50, h41, h32, h23, h14, h05, h55, h44, h22,
      h51, h30, h53, h54, h42, h43, h45, h34, h35, h24, h03, h15] <;>
    ring

/-- **Mathlib Lie-Algebra Isomorphism `A₃ ≅ D₃` (`sl(4, ℚ) ≃ₗ⁅ℚ⁆ so(J₆)`):**
Explicit exterior-square equivalence between Mathlib's `LieAlgebra.SpecialLinear.sl (Fin 4) ℚ`
and `skewAdjointMatricesLieSubalgebra pfaffJ6`. -/
def a3_iso_d3_lieEquiv :
    SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ skewAdjointMatricesLieSubalgebra pfaffJ6 where
  toFun A :=
    ⟨wedge2Mat A.val,
      (mem_soPfaff6_iff _).mpr
        (wedge2Mat_preserves_pfaffJ6 A.val (LinearMap.mem_ker.mp A.property))⟩
  invFun M := ⟨invWedge2Mat M.val, LinearMap.mem_ker.mpr (invWedge2Mat_trace_zero M.val)⟩
  map_add' A B := Subtype.ext (wedge2Mat_add A.val B.val)
  map_smul' c A := Subtype.ext (wedge2Mat_smul c A.val)
  map_lie' {A B} := Subtype.ext (wedge2Mat_bracket A.val B.val)
  left_inv A := Subtype.ext (invWedge2Mat_wedge2Mat A.val (LinearMap.mem_ker.mp A.property))
  right_inv M :=
    Subtype.ext (wedge2Mat_invWedge2Mat M.val ((mem_soPfaff6_iff M.val).mp M.property))

@[simp] theorem a3_iso_d3_lieEquiv_val (A : SpecialLinear.sl (Fin 4) ℚ) :
    (a3_iso_d3_lieEquiv A).val = wedge2Mat A.val := rfl

@[simp] theorem a3_iso_d3_lieEquiv_symm_val (M : skewAdjointMatricesLieSubalgebra pfaffJ6) :
    (a3_iso_d3_lieEquiv.symm M).val = invWedge2Mat M.val := rfl

/-! #### Bridge to Mathlib's `Orthogonal.typeD (Fin 3) ℚ` and `Orthogonal.so' (Fin 3) (Fin 3) ℚ` -/

private def pfaffSignP : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal ![1, 1, 1, 1, -1, 1]

private lemma pfaffSignP_mul_self : pfaffSignP * pfaffSignP = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [pfaffSignP, Matrix.mul_apply, Fin.sum_univ_six]

@[instance_reducible]
private def invertiblePfaffSignP : Invertible pfaffSignP :=
  invertibleOfRightInverse _ _ pfaffSignP_mul_self

/-- Basis permutation identifying the `Λ²(ℚ⁴)` Pfaffian pairing with Mathlib's `JD (Fin 3) ℚ`
hyperbolic block form `[[0, I₃], [I₃, 0]]`. -/
def fin6EquivSum3 : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inr 2
    | 4 => Sum.inr 1
    | 5 => Sum.inr 0
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inr 0 => 5
    | Sum.inr 1 => 4
    | Sum.inr 2 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private lemma reindex_pfaffJ6_eq_JD :
    Matrix.reindexAlgEquiv ℚ ℚ fin6EquivSum3 (pfaffSignPᵀ * pfaffJ6 * pfaffSignP) =
      Orthogonal.JD (Fin 3) ℚ := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, fin6EquivSum3,
      pfaffSignP, pfaffJ6, Orthogonal.JD, Matrix.mul_apply, Fin.sum_univ_six, Matrix.fromBlocks]

/-- Explicit Lie isomorphism `so(J₆) ≃ₗ⁅ℚ⁆ LieAlgebra.Orthogonal.typeD (Fin 3) ℚ`. -/
noncomputable def soPfaff6EquivTypeD :
    skewAdjointMatricesLieSubalgebra pfaffJ6 ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 3) ℚ :=
  (skewAdjointMatricesLieSubalgebraEquiv pfaffJ6 pfaffSignP invertiblePfaffSignP).trans <|
  (skewAdjointMatricesLieSubalgebraEquivTranspose (pfaffSignPᵀ * pfaffJ6 * pfaffSignP)
    (Matrix.reindexAlgEquiv ℚ ℚ fin6EquivSum3) (Matrix.transpose_reindex _ _)).trans <|
  LieEquiv.ofEq _ _ (by rw [reindex_pfaffJ6_eq_JD]; rfl)

/-- **Mathlib `A₃ ≅ D₃` onto `Orthogonal.typeD (Fin 3) ℚ`:**
`LieAlgebra.SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ LieAlgebra.Orthogonal.typeD (Fin 3) ℚ`. -/
noncomputable def a3_iso_mathlib_typeD :
    SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 3) ℚ :=
  a3_iso_d3_lieEquiv.trans soPfaff6EquivTypeD

/-- **Mathlib `A₃ ≅ so(3, 3; ℚ)` onto `Orthogonal.so' (Fin 3) (Fin 3) ℚ`:**
`LieAlgebra.SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℚ`. -/
noncomputable def a3_iso_mathlib_so33 :
    SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.so' (Fin 3) (Fin 3) ℚ :=
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  a3_iso_mathlib_typeD.trans (Orthogonal.typeDEquivSo' (Fin 3) ℚ)

/-! ### 4. Concrete Matrix Cubic-Anomaly Contrast (`6 = Λ²(4)` Anomaly-Free vs. `4` Anomalous) -/

/-- Symmetrized matrix cubic anomaly trace `Tr(A (B C + C B))`. -/
def cubicAnomalyTrace {d : ℕ} {K : Type*} [CommRing K]
    (A B C : Matrix (Fin d) (Fin d) K) : K :=
  Matrix.trace (A * (B * C + C * B))

private lemma cubicAnomalyTrace_zero_of_invariant_form {d : ℕ}
    (J Jinv A B C : Matrix (Fin d) (Fin d) ℚ) (hJR : J * Jinv = 1) (hJL : Jinv * J = 1)
    (hA : Aᵀ * J + J * A = 0) (hB : Bᵀ * J + J * B = 0) (hC : Cᵀ * J + J * C = 0) :
    cubicAnomalyTrace A B C = 0 := by
  have toS : ∀ X : Matrix (Fin d) (Fin d) ℚ, Xᵀ * J + J * X = 0 → J * X = -Xᵀ * J :=
    fun X hX => by simpa [Matrix.neg_mul] using eq_neg_of_add_eq_zero_right hX
  have hJ3 : J * (A * B * C) = -(C * B * A)ᵀ * J := by
    calc J * (A * B * C) = (J * A) * B * C := by simp [Matrix.mul_assoc]
      _ = -Aᵀ * (J * B) * C := by rw [toS A hA]; simp [Matrix.mul_assoc]
      _ = Aᵀ * Bᵀ * (J * C) := by rw [toS B hB]; simp [Matrix.mul_assoc]
      _ = -(Aᵀ * Bᵀ * Cᵀ) * J := by rw [toS C hC]; simp [Matrix.mul_assoc]
      _ = -(C * B * A)ᵀ * J := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have htr : Matrix.trace (A * B * C) = -Matrix.trace (A * C * B) := by
    calc Matrix.trace (A * B * C)
        = Matrix.trace ((Jinv * J) * (A * B * C)) := by rw [hJL, Matrix.one_mul]
      _ = Matrix.trace ((J * (A * B * C)) * Jinv) := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (-((C * B * A)ᵀ * (J * Jinv))) := by rw [hJ3, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -Matrix.trace (C * B * A) := by rw [hJR, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_transpose]
      _ = -Matrix.trace (A * C * B) := by rw [Matrix.trace_mul_cycle]
  unfold cubicAnomalyTrace
  rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, htr, neg_add_cancel]

/-- The `6 = Λ²(4)` exterior-square representation of `sl(4, ℚ)` is identically cubic-anomaly-free
because every image preserves the invertible symmetric Pfaffian form `pfaffJ6`. -/
theorem wedge2Mat_cubic_anomaly_zero (A B C : SpecialLinear.sl (Fin 4) ℚ) :
    cubicAnomalyTrace (wedge2Mat A.val) (wedge2Mat B.val) (wedge2Mat C.val) = 0 :=
  cubicAnomalyTrace_zero_of_invariant_form pfaffJ6 pfaffJ6
    (wedge2Mat A.val) (wedge2Mat B.val) (wedge2Mat C.val)
    pfaffJ6_mul_self pfaffJ6_mul_self
    (wedge2Mat_preserves_pfaffJ6 A.val (LinearMap.mem_ker.mp A.property))
    (wedge2Mat_preserves_pfaffJ6 B.val (LinearMap.mem_ker.mp B.property))
    (wedge2Mat_preserves_pfaffJ6 C.val (LinearMap.mem_ker.mp C.property))

/-- Pati–Salam `B - L` Cartan generator `H = diag(1, 1, 1, -3) ∈ sl(4, ℚ)`. -/
def sl4DiagH : SpecialLinear.sl (Fin 4) ℚ :=
  ⟨Matrix.diagonal ![1, 1, 1, -3], LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.diagonal ![1, 1, 1, -3]) = 0
    simp [Matrix.trace, Fin.sum_univ_four]
    norm_num⟩

theorem wedge2Mat_sl4DiagH :
    wedge2Mat sl4DiagH.val = Matrix.diagonal ![2, 2, -2, 2, -2, -2] := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [wedge2Mat, pairOf, sl4DiagH] <;> norm_num

/-- In the fundamental `4` of `sl(4, ℚ)`, `cubicAnomalyTrace H H H = -48 ≠ 0`. -/
theorem sl4DiagH_cubic_anomaly_eq :
    cubicAnomalyTrace sl4DiagH.val sl4DiagH.val sl4DiagH.val = -48 := by
  simp [cubicAnomalyTrace, sl4DiagH, Matrix.trace, Fin.sum_univ_four]
  norm_num

/-- **Matrix Cubic-Anomaly Contrast (`4` vs. `6 = Λ²(4)`):**
The fundamental `4` of `sl(4, ℚ)` is anomalous (`cubicAnomalyTrace H H H = -48 ≠ 0` on
`H = diag(1, 1, 1, -3)`), whereas its exterior-square `6 = Λ²(4) ≅ so(J₆)` vector representation
has vanishing `cubicAnomalyTrace` on all triples of `sl(4, ℚ)` generators. -/
theorem sl4_fundamental_anomalous_vs_wedge2_anomaly_free :
    cubicAnomalyTrace sl4DiagH.val sl4DiagH.val sl4DiagH.val ≠ 0 ∧
    cubicAnomalyTrace (wedge2Mat sl4DiagH.val) (wedge2Mat sl4DiagH.val) (wedge2Mat sl4DiagH.val) = 0 ∧
    ∀ A B C : SpecialLinear.sl (Fin 4) ℚ,
      cubicAnomalyTrace (wedge2Mat A.val) (wedge2Mat B.val) (wedge2Mat C.val) = 0 :=
  ⟨by rw [sl4DiagH_cubic_anomaly_eq]; norm_num,
   wedge2Mat_cubic_anomaly_zero sl4DiagH sl4DiagH sl4DiagH,
   wedge2Mat_cubic_anomaly_zero⟩

end EverythingIsALie.Lie.Algebras