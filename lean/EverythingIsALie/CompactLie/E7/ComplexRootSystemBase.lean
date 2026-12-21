/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.KillingForm
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Exceptional Lie Algebra `𝔢₇(ℂ)`: Killing Form and Rank-7 Cartan Subalgebra

Complexifies the concrete 133-dimensional compact Lie algebra `E7LieAlg ⊂ usp(56)` into
`E7C : LieSubalgebra ℂ Mat56C` and establishes:
1. `E7C` with `finrank ℂ E7C = 133`, conjugate-transpose involution `e7ConjTranspose`, orthonormal
   coordinate equivalence `e7ToVec133C : E7C ≃ₗ[ℂ] Vec133C`, exact complex Killing form
   `killingForm ℂ E7C Z W = -36 * (e7ToVec133C Z ⬝ᵥ e7ToVec133C W)`, and
   `[LieAlgebra.IsKilling ℂ E7C]`.
2. Concrete 7-dimensional Cartan subalgebra `e7CartanC : LieSubalgebra ℂ E7C` spanned by
   `e7CartanH (v : Fin 7 → ℂ)` with
   `killingForm ℂ E7C (e7CartanH v) (e7CartanH w) = 36 * (v ⬝ᵥ (e7CartanCMat *ᵥ w))`
   and `[e7CartanC.IsCartanSubalgebra]`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E6GUT EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat133R := Matrix (Fin 133) (Fin 133) ℝ
abbrev Mat133C := Matrix (Fin 133) (Fin 133) ℂ
abbrev Vec133R := Fin 133 → ℝ
abbrev Vec133C := Fin 133 → ℂ

/-! ### 1. Complexification `E7C`, Conjugate Transpose, `e7ToVec133C`, and `[IsKilling ℂ E7C]` -/

/-- Skew-Hermitian real and imaginary parts `Z = matSkewPart56 Z + i • matImPart56 Z` on `Mat56C`. -/
def matSkewPart56 (Z : Mat56C) : Mat56C := ((1 / 2 : ℂ)) • (Z - Zᴴ)
def matImPart56 (Z : Mat56C) : Mat56C := (-(Complex.I / 2)) • (Z + Zᴴ)

lemma matSkewPart56_add (Z W : Mat56C) : matSkewPart56 (Z + W) = matSkewPart56 Z + matSkewPart56 W := by
  ext i j; simp [matSkewPart56, Matrix.conjTranspose_apply]; ring
lemma matImPart56_add (Z W : Mat56C) : matImPart56 (Z + W) = matImPart56 Z + matImPart56 W := by
  ext i j; simp [matImPart56, Matrix.conjTranspose_apply]; ring
lemma matSkewPart56_smul (c : ℂ) (Z : Mat56C) :
    matSkewPart56 (c • Z) = (c.re : ℂ) • matSkewPart56 Z - (c.im : ℂ) • matImPart56 Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart56, matImPart56] <;> ring
lemma matImPart56_smul (c : ℂ) (Z : Mat56C) :
    matImPart56 (c • Z) = (c.re : ℂ) • matImPart56 Z + (c.im : ℂ) • matSkewPart56 Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart56, matImPart56] <;> ring
lemma mat56_eq_skew_add_I_im (Z : Mat56C) : Z = matSkewPart56 Z + Complex.I • matImPart56 Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart56, matImPart56] <;> ring
lemma matSkewPart56_skew (Z : Mat56C) : (matSkewPart56 Z)ᴴ = -matSkewPart56 Z := by
  ext i j; simp [matSkewPart56, Matrix.conjTranspose_apply]; ring
lemma matImPart56_skew (Z : Mat56C) : (matImPart56 Z)ᴴ = -matImPart56 Z := by
  ext i j; simp [matImPart56, Matrix.conjTranspose_apply, Complex.conj_I]; ring
lemma matSkewPart56_of_skew {X : Mat56C} (h : Xᴴ = -X) : matSkewPart56 X = X := by
  ext i j; simp only [matSkewPart56, Matrix.smul_apply, Matrix.sub_apply, h, Matrix.neg_apply, smul_eq_mul]; ring
lemma matImPart56_of_skew {X : Mat56C} (h : Xᴴ = -X) : matImPart56 X = 0 := by
  ext i j; simp only [matImPart56, Matrix.smul_apply, Matrix.add_apply, h, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]; ring
lemma matSkewPart56_conjTranspose (Z : Mat56C) : matSkewPart56 Zᴴ = -matSkewPart56 Z := by
  ext i j; simp [matSkewPart56, Matrix.conjTranspose_apply]; ring
lemma matImPart56_conjTranspose (Z : Mat56C) : matImPart56 Zᴴ = matImPart56 Z := by
  ext i j; simp [matImPart56, Matrix.conjTranspose_apply]; ring

private lemma mat56_comm_parts (Z W : Mat56C) :
    matSkewPart56 (Z * W - W * Z) =
      (matSkewPart56 Z * matSkewPart56 W - matSkewPart56 W * matSkewPart56 Z) -
      (matImPart56 Z * matImPart56 W - matImPart56 W * matImPart56 Z) ∧
    matImPart56 (Z * W - W * Z) =
      (matSkewPart56 Z * matImPart56 W - matImPart56 W * matSkewPart56 Z) +
      (matImPart56 Z * matSkewPart56 W - matSkewPart56 W * matImPart56 Z) := by
  set X₁ := matSkewPart56 Z; set Y₁ := matImPart56 Z; set X₂ := matSkewPart56 W; set Y₂ := matImPart56 W
  have hX1 : X₁ᴴ = -X₁ := matSkewPart56_skew Z; have hY1 : Y₁ᴴ = -Y₁ := matImPart56_skew Z
  have hX2 : X₂ᴴ = -X₂ := matSkewPart56_skew W; have hY2 : Y₂ᴴ = -Y₂ := matImPart56_skew W
  have hcomm : Z * W - W * Z =
      ((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁)) + Complex.I • ((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁)) := by
    conv_lhs => rw [mat56_eq_skew_add_I_im Z, mat56_eq_skew_add_I_im W]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  have hsk1 : ((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁))ᴴ = -((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁)) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX1, hX2, hY1, hY2, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  have hsk2 : ((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁))ᴴ = -((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁)) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX1, hX2, hY1, hY2, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  exact ⟨by rw [hcomm, matSkewPart56_add, matSkewPart56_of_skew hsk1, matSkewPart56_smul, Complex.I_re, Complex.I_im, matImPart56_of_skew hsk2]; simp,
    by rw [hcomm, matImPart56_add, matImPart56_of_skew hsk1, matImPart56_smul, Complex.I_re, Complex.I_im, matSkewPart56_of_skew hsk2]; simp⟩

private lemma e7LieAlg_bracket_mem {X Y : Mat56C} (hX : X ∈ E7LieAlg) (hY : Y ∈ E7LieAlg) :
    X * Y - Y * X ∈ E7LieAlg := (e7Bracket ⟨X, hX⟩ ⟨Y, hY⟩).2

/-- Complexified exceptional Lie algebra `E7C = 𝔢₇(ℂ) ⊂ 𝔤𝔩₅₆(ℂ)`. -/
def E7C : LieSubalgebra ℂ Mat56C where
  carrier := { Z : Mat56C | matSkewPart56 Z ∈ E7LieAlg ∧ matImPart56 Z ∈ E7LieAlg }
  zero_mem' := ⟨by simp [matSkewPart56, E7LieAlg.zero_mem], by simp [matImPart56, E7LieAlg.zero_mem]⟩
  add_mem' {X Y} hX hY := ⟨by rw [matSkewPart56_add]; exact E7LieAlg.add_mem hX.1 hY.1,
    by rw [matImPart56_add]; exact E7LieAlg.add_mem hX.2 hY.2⟩
  smul_mem' c {X} hX :=
    ⟨by rw [matSkewPart56_smul]; exact E7LieAlg.sub_mem (E7LieAlg.smul_mem c.re hX.1) (E7LieAlg.smul_mem c.im hX.2),
     by rw [matImPart56_smul]; exact E7LieAlg.add_mem (E7LieAlg.smul_mem c.re hX.2) (E7LieAlg.smul_mem c.im hX.1)⟩
  lie_mem' {X Y} hX hY := by
    change matSkewPart56 (X * Y - Y * X) ∈ E7LieAlg ∧ matImPart56 (X * Y - Y * X) ∈ E7LieAlg
    rw [(mat56_comm_parts X Y).1, (mat56_comm_parts X Y).2]
    exact ⟨E7LieAlg.sub_mem (e7LieAlg_bracket_mem hX.1 hY.1) (e7LieAlg_bracket_mem hX.2 hY.2),
      E7LieAlg.add_mem (e7LieAlg_bracket_mem hX.1 hY.2) (e7LieAlg_bracket_mem hX.2 hY.1)⟩

def e7Re (Z : E7C) : E7LieAlg := ⟨matSkewPart56 Z.1, Z.2.1⟩
def e7Im (Z : E7C) : E7LieAlg := ⟨matImPart56 Z.1, Z.2.2⟩
def e7OfReal (X : E7LieAlg) : E7C :=
  ⟨X.1, by rw [matSkewPart56_of_skew X.2.1]; exact X.2, by rw [matImPart56_of_skew X.2.1]; exact E7LieAlg.zero_mem⟩

@[simp] lemma e7OfReal_val (X : E7LieAlg) : (e7OfReal X).1 = X.1 := rfl
@[simp] lemma e7Re_ofReal (X : E7LieAlg) : e7Re (e7OfReal X) = X := Subtype.ext (matSkewPart56_of_skew X.2.1)
@[simp] lemma e7Im_ofReal (X : E7LieAlg) : e7Im (e7OfReal X) = 0 := Subtype.ext (matImPart56_of_skew X.2.1)
lemma e7OfReal_zero : e7OfReal 0 = 0 := Subtype.ext rfl
lemma e7OfReal_add (X Y : E7LieAlg) : e7OfReal (X + Y) = e7OfReal X + e7OfReal Y := Subtype.ext rfl
lemma e7OfReal_smul (c : ℝ) (X : E7LieAlg) : e7OfReal (c • X) = (c : ℂ) • e7OfReal X := Subtype.ext rfl
lemma e7OfReal_bracket (X Y : E7LieAlg) : e7OfReal (e7Bracket X Y) = ⁅e7OfReal X, e7OfReal Y⁆ := Subtype.ext rfl
lemma e7C_eq_re_add_im (Z : E7C) : Z = e7OfReal (e7Re Z) + Complex.I • e7OfReal (e7Im Z) :=
  Subtype.ext (mat56_eq_skew_add_I_im Z.1)
lemma e7Re_lie (Z W : E7C) : e7Re ⁅Z, W⁆ = e7Bracket (e7Re Z) (e7Re W) - e7Bracket (e7Im Z) (e7Im W) :=
  Subtype.ext (mat56_comm_parts Z.1 W.1).1
lemma e7Im_lie (Z W : E7C) : e7Im ⁅Z, W⁆ = e7Bracket (e7Re Z) (e7Im W) + e7Bracket (e7Im Z) (e7Re W) :=
  Subtype.ext (mat56_comm_parts Z.1 W.1).2

/-- Conjugate transpose preserves `E7C`: `(X + i Y)ᴴ = -X + i Y` for skew-Hermitian `X, Y ∈ E7LieAlg`. -/
def e7ConjTranspose (Z : E7C) : E7C :=
  ⟨Z.1ᴴ, by rw [matSkewPart56_conjTranspose]; exact E7LieAlg.neg_mem Z.2.1,
    by rw [matImPart56_conjTranspose]; exact Z.2.2⟩
@[simp] lemma e7ConjTranspose_val (Z : E7C) : (e7ConjTranspose Z).1 = Z.1ᴴ := rfl
@[simp] lemma e7Re_conjTranspose (Z : E7C) : e7Re (e7ConjTranspose Z) = -e7Re Z :=
  Subtype.ext (matSkewPart56_conjTranspose Z.1)
@[simp] lemma e7Im_conjTranspose (Z : E7C) : e7Im (e7ConjTranspose Z) = e7Im Z :=
  Subtype.ext (matImPart56_conjTranspose Z.1)

/-- Orthonormal complex coordinate equivalence `e7ToVec133C : E7C ≃ₗ[ℂ] ℂ¹³³`. -/
def e7ToVec133C : E7C ≃ₗ[ℂ] Vec133C where
  toFun Z i := ⟨e7Coord (e7Re Z) i, e7Coord (e7Im Z) i⟩
  map_add' Z W := funext fun i => by
    have hr : e7Re (Z + W) = e7Re Z + e7Re W := Subtype.ext (matSkewPart56_add Z.1 W.1)
    have hi : e7Im (Z + W) = e7Im Z + e7Im W := Subtype.ext (matImPart56_add Z.1 W.1)
    apply Complex.ext <;> simp [hr, hi, map_add]
  map_smul' c Z := funext fun i => by
    have hr : e7Re (c • Z) = c.re • e7Re Z - c.im • e7Im Z := Subtype.ext (matSkewPart56_smul c Z.1)
    have hi : e7Im (c • Z) = c.re • e7Im Z + c.im • e7Re Z := Subtype.ext (matImPart56_smul c Z.1)
    apply Complex.ext <;> simp [hr, hi, map_sub, map_add, map_smul]
  invFun v := e7OfReal (e7Coord.symm (fun i => (v i).re)) + Complex.I • e7OfReal (e7Coord.symm (fun i => (v i).im))
  left_inv Z := by
    have hre : (fun i => (⟨e7Coord (e7Re Z) i, e7Coord (e7Im Z) i⟩ : ℂ).re) = e7Coord (e7Re Z) := rfl
    have him : (fun i => (⟨e7Coord (e7Re Z) i, e7Coord (e7Im Z) i⟩ : ℂ).im) = e7Coord (e7Im Z) := rfl
    dsimp only; rw [hre, him, e7Coord.symm_apply_apply, e7Coord.symm_apply_apply, ← e7C_eq_re_add_im Z]
  right_inv v := funext fun i => by
    have hr : e7Re (e7OfReal (e7Coord.symm fun j => (v j).re) + Complex.I • e7OfReal (e7Coord.symm fun j => (v j).im)) =
        e7Coord.symm (fun j => (v j).re) := Subtype.ext <| by
      change matSkewPart56 ((e7Coord.symm fun j => (v j).re).1 + Complex.I • (e7Coord.symm fun j => (v j).im).1) = _
      rw [matSkewPart56_add, matSkewPart56_smul, matSkewPart56_of_skew (e7Coord.symm _).2.1, matImPart56_of_skew (e7Coord.symm _).2.1]; simp
    have hi : e7Im (e7OfReal (e7Coord.symm fun j => (v j).re) + Complex.I • e7OfReal (e7Coord.symm fun j => (v j).im)) =
        e7Coord.symm (fun j => (v j).im) := Subtype.ext <| by
      change matImPart56 ((e7Coord.symm fun j => (v j).re).1 + Complex.I • (e7Coord.symm fun j => (v j).im).1) = _
      rw [matImPart56_add, matImPart56_smul, matImPart56_of_skew (e7Coord.symm _).2.1, matSkewPart56_of_skew (e7Coord.symm _).2.1]; simp
    dsimp only; rw [hr, hi, e7Coord.apply_symm_apply, e7Coord.apply_symm_apply]

theorem finrank_E7C : Module.finrank ℂ E7C = 133 := by
  rw [e7ToVec133C.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Concrete `133 × 133` complex adjoint matrix `e7AdMatC Z` on `ℂ¹³³`. -/
def e7AdMatC (Z : E7C) : Mat133C :=
  (e7AdMat (e7Re Z)).map Complex.ofReal + Complex.I • (e7AdMat (e7Im Z)).map Complex.ofReal

lemma e7AdMat_add (X Y : E7LieAlg) : e7AdMat (X + Y) = e7AdMat X + e7AdMat Y :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [Matrix.add_mulVec, e7AdMat_mulVec, e7AdMat_mulVec, e7AdMat_mulVec, ← map_add]
    congr 1; apply Subtype.ext
    change (X.1 + Y.1) * _ - _ * (X.1 + Y.1) = (X.1 * _ - _ * X.1) + (Y.1 * _ - _ * Y.1)
    rw [Matrix.add_mul, Matrix.mul_add]; abel

lemma e7AdMat_smul (c : ℝ) (X : E7LieAlg) : e7AdMat (c • X) = c • e7AdMat X :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [Matrix.smul_mulVec, e7AdMat_mulVec, e7AdMat_mulVec, ← map_smul]
    congr 1; apply Subtype.ext
    change ((c : ℂ) • X.1) * _ - _ * ((c : ℂ) • X.1) = (c : ℂ) • (X.1 * _ - _ * X.1)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma e7AdMatC_mulVec (Z W : E7C) : e7AdMatC Z *ᵥ e7ToVec133C W = e7ToVec133C ⁅Z, W⁆ := by
  have hm (A : Mat133R) (u : Vec133R) (i : Fin 133) : (A.map Complex.ofReal *ᵥ fun j => (u j : ℂ)) i = ((A *ᵥ u) i : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  have hW : e7ToVec133C W = (fun j => (e7Coord (e7Re W) j : ℂ)) + Complex.I • (fun j => (e7Coord (e7Im W) j : ℂ)) :=
    funext fun j => by apply Complex.ext <;> simp [e7ToVec133C]
  funext i; rw [e7AdMatC, hW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, e7AdMat_mulVec, LinearEquiv.symm_apply_apply]
  apply Complex.ext <;> (simp [e7ToVec133C, e7Re_lie, e7Im_lie, map_sub, map_add]; try ring)

lemma e7AdMatC_add (Z W : E7C) : e7AdMatC (Z + W) = e7AdMatC Z + e7AdMatC W := by
  have hr : e7Re (Z + W) = e7Re Z + e7Re W := Subtype.ext (matSkewPart56_add Z.1 W.1)
  have hi : e7Im (Z + W) = e7Im Z + e7Im W := Subtype.ext (matImPart56_add Z.1 W.1)
  ext i j; simp [e7AdMatC, hr, hi, e7AdMat_add]; ring

lemma e7AdMatC_smul (c : ℂ) (Z : E7C) : e7AdMatC (c • Z) = c • e7AdMatC Z := by
  have hr : e7Re (c • Z) = c.re • e7Re Z - c.im • e7Im Z := Subtype.ext (matSkewPart56_smul c Z.1)
  have hi : e7Im (c • Z) = c.re • e7Im Z + c.im • e7Re Z := Subtype.ext (matImPart56_smul c Z.1)
  have hsub (A B : E7LieAlg) : e7AdMat (A - B) = e7AdMat A - e7AdMat B := by
    rw [sub_eq_add_neg, e7AdMat_add, show -B = (-1 : ℝ) • B from (neg_one_smul ℝ B).symm, e7AdMat_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  ext i j; simp only [e7AdMatC, hr, hi, hsub, e7AdMat_add, e7AdMat_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Complex.ext <;> simp

lemma e7AdMatC_bracket (Z W : E7C) : e7AdMatC ⁅Z, W⁆ = e7AdMatC Z * e7AdMatC W - e7AdMatC W * e7AdMatC Z :=
  Matrix.ext_of_mulVec_single fun j => by
    let u := e7ToVec133C.symm (Pi.single j 1)
    have hu : e7ToVec133C u = Pi.single j 1 := e7ToVec133C.apply_symm_apply _
    rw [← hu, e7AdMatC_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      e7AdMatC_mulVec, e7AdMatC_mulVec, e7AdMatC_mulVec, e7AdMatC_mulVec, ← map_sub, lie_lie]

lemma e7AdMatC_conjTranspose (Z : E7C) : (e7AdMatC Z)ᴴ = e7AdMatC (e7ConjTranspose Z) := by
  have hneg (A : E7LieAlg) : e7AdMat (-A) = -e7AdMat A := by
    rw [show -A = (-1 : ℝ) • A from (neg_one_smul ℝ A).symm, e7AdMat_smul]
    ext a b; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  ext i j; simp only [e7AdMatC, e7Re_conjTranspose, e7Im_conjTranspose, hneg, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
  have h1 : e7AdMat (e7Re Z) j i = -e7AdMat (e7Re Z) i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (e7AdMat_skew (e7Re Z)) i) j
  have h2 : e7AdMat (e7Im Z) j i = -e7AdMat (e7Im Z) i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (e7AdMat_skew (e7Im Z)) i) j
  rw [h1, h2]; simp

/-- **Exact Complex Killing Form on `E7C`:** `B(Z, W) = -36 * ⟨e7ToVec133C Z, e7ToVec133C W⟩`. -/
theorem killingForm_E7C (Z W : E7C) :
    killingForm ℂ E7C Z W = (-36 : ℂ) * dotProduct (e7ToVec133C Z) (e7ToVec133C W) := by
  rw [killingForm_apply_apply]
  have hconj : e7ToVec133C.conj (LieAlgebra.ad ℂ E7C Z ∘ₗ LieAlgebra.ad ℂ E7C W) = Matrix.mulVecLin (e7AdMatC Z * e7AdMatC W) :=
    LinearMap.ext fun v => by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      change e7ToVec133C ⁅Z, ⁅W, e7ToVec133C.symm v⁆⁆ = _
      rw [← e7AdMatC_mulVec, ← e7AdMatC_mulVec, e7ToVec133C.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ e7ToVec133C, hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 133))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 133)) (Pi.basisFun ℂ (Fin 133)) (Matrix.mulVecLin (e7AdMatC Z * e7AdMatC W)) = e7AdMatC Z * e7AdMatC W := by
    ext i j; change ((e7AdMatC Z * e7AdMatC W) *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; rfl
  rw [hmat]
  have htr (A B : E7LieAlg) : ((e7AdMat A).map Complex.ofReal * (e7AdMat B).map Complex.ofReal).trace =
      (-36 : ℂ) * ∑ i : Fin 133, (e7Coord A i : ℂ) * (e7Coord B i : ℂ) := by
    have hmul : (e7AdMat A).map Complex.ofReal * (e7AdMat B).map Complex.ofReal = (e7AdMat A * e7AdMat B).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul]; change ∑ i : Fin 133, ((e7AdMat A * e7AdMat B) i i : ℂ) = _
    rw [← Complex.ofReal_sum]; change (((e7AdMat A * e7AdMat B).trace : ℝ) : ℂ) = _
    have hk : (e7AdMat A * e7AdMat B).trace = -36 * dotProduct (e7Coord A) (e7Coord B) := by
      rw [e7_killing_form_eq_three_trace56 A B, dotProduct_e7Coord]; unfold e7Inner; ring
    rw [hk]; simp [dotProduct]
  rw [e7AdMatC, e7AdMatC, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    htr, htr, htr, htr]
  simp only [dotProduct, e7ToVec133C, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; apply Complex.ext <;> simp <;> ring

/-- **`E7C = 𝔢₇(ℂ)` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ E7C]`.** -/
instance e7C_isKilling : LieAlgebra.IsKilling ℂ E7C := by
  constructor; ext Z; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hZ => ?_, fun h0 W => by rw [h0, map_zero]⟩
  apply e7ToVec133C.injective; rw [map_zero]; funext i
  have hi := hZ (e7ToVec133C.symm (Pi.single i 1))
  rw [killingForm_E7C, e7ToVec133C.apply_symm_apply, single_dotProduct, one_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-! ### 2. Concrete 7D Cartan Subalgebra `e7CartanC` and `[e7CartanC.IsCartanSubalgebra]` -/

/-- Complex `E₇` Cartan matrix and inverse Gram matrix (`e7CartanCMat * e7GramCMat = 2 • 1`). -/
def e7CartanCMat : Matrix (Fin 7) (Fin 7) ℂ := CompactE7.e7Cartan.map (Int.cast : ℤ → ℂ)
def e7GramCMat : Matrix (Fin 7) (Fin 7) ℂ := CompactE7.e7Gram.map (Int.cast : ℤ → ℂ)

lemma e7CartanCMat_mul_gram : e7CartanCMat * e7GramCMat = (2 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
  ext i j
  have h := congrFun (congrFun CompactE7.e7Cartan_mul_e7Gram i) j
  simp only [e7CartanCMat, e7GramCMat, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  have hc : ∑ k : Fin 7, (CompactE7.e7Cartan i k : ℂ) * (CompactE7.e7Gram k j : ℂ) =
      (((∑ k : Fin 7, CompactE7.e7Cartan i k * CompactE7.e7Gram k j : ℤ) : ℂ)) := by simp
  rw [hc, h]; by_cases hij : i = j <;> simp [hij]

lemma e7GramCMat_mul_cartan : e7GramCMat * e7CartanCMat = (2 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
  ext i j
  have h := congrFun (congrFun CompactE7.e7Gram_mul_e7Cartan i) j
  simp only [e7CartanCMat, e7GramCMat, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  have hc : ∑ k : Fin 7, (CompactE7.e7Gram i k : ℂ) * (CompactE7.e7Cartan k j : ℂ) =
      (((∑ k : Fin 7, CompactE7.e7Gram i k * CompactE7.e7Cartan k j : ℤ) : ℂ)) := by simp
  rw [hc, h]; by_cases hij : i = j <;> simp [hij]

lemma e7CartanCMat_symm (i j : Fin 7) : e7CartanCMat i j = e7CartanCMat j i := by
  simp only [e7CartanCMat, Matrix.map_apply]
  have h : CompactE7.e7Cartan i j = CompactE7.e7Cartan j i := by fin_cases i <;> fin_cases j <;> decide
  rw [h]

lemma e7GramCMat_symm (i j : Fin 7) : e7GramCMat i j = e7GramCMat j i := by
  simp only [e7GramCMat, Matrix.map_apply]
  have h : CompactE7.e7Gram i j = CompactE7.e7Gram j i := by fin_cases i <;> fin_cases j <;> decide
  rw [h]

lemma e7OfCartan_bracket_zero (φ ψ : Fin 7 → ℝ) : e7Bracket (e7OfCartan φ) (e7OfCartan ψ) = 0 := by
  have h := e7Bracket_ofCartan_param φ ((su3DiagAlg (e7CartanA ψ) (e6TriA_sum _),
    su3DiagAlg (e7CartanB ψ) (e6TriB_sum _), su3DiagAlg (e7CartanC ψ) (e6TriC_sum _), 0), e7AngleToU1 ψ, 0)
  have h0 : e7CartanBracketParam φ ((su3DiagAlg (e7CartanA ψ) (e6TriA_sum _),
      su3DiagAlg (e7CartanB ψ) (e6TriB_sum _), su3DiagAlg (e7CartanC ψ) (e6TriC_sum _), 0), e7AngleToU1 ψ, 0) = 0 :=
    Prod.ext (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
      (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
        (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij]) (by funext i j k; simp [e7CartanBracketParam]))))
      (Prod.ext rfl (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (by ext i j; simp [e7CartanBracketParam]))))
  simpa [h0, e7OfCartan] using h

/-- Complex Cartan element `e7CartanH v = (-i) • e7OfCartanC v` whose root eigenvalues are `α ⬝ᵥ v`. -/
def e7OfCartanC (v : Fin 7 → ℂ) : E7C :=
  e7OfReal (e7OfCartan fun k => (v k).re) + Complex.I • e7OfReal (e7OfCartan fun k => (v k).im)
def e7CartanH (v : Fin 7 → ℂ) : E7C := (-Complex.I) • e7OfCartanC v

lemma e7OfCartanC_add (v w : Fin 7 → ℂ) : e7OfCartanC (v + w) = e7OfCartanC v + e7OfCartanC w := by
  simp only [e7OfCartanC, Pi.add_apply, Complex.add_re, Complex.add_im]
  change e7OfReal (e7OfCartan ((fun k => (v k).re) + (fun k => (w k).re))) +
    Complex.I • e7OfReal (e7OfCartan ((fun k => (v k).im) + (fun k => (w k).im))) = _
  rw [map_add, map_add, e7OfReal_add, e7OfReal_add, smul_add]; abel

lemma e7OfCartanC_smul (c : ℂ) (v : Fin 7 → ℂ) : e7OfCartanC (c • v) = c • e7OfCartanC v := by
  have hre : (fun k => ((c • v) k).re) = c.re • (fun k => (v k).re) + (-c.im) • (fun k => (v k).im) :=
    funext fun k => by simp; ring
  have him : (fun k => ((c • v) k).im) = c.re • (fun k => (v k).im) + c.im • (fun k => (v k).re) :=
    funext fun k => by simp
  rw [e7OfCartanC, hre, him, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    e7OfReal_add, e7OfReal_add, e7OfReal_smul, e7OfReal_smul, e7OfReal_smul, e7OfReal_smul]
  apply e7ToVec133C.injective; funext i
  simp only [e7OfCartanC, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
  apply Complex.ext <;> simp <;> ring

lemma e7CartanH_add (v w : Fin 7 → ℂ) : e7CartanH (v + w) = e7CartanH v + e7CartanH w := by
  rw [e7CartanH, e7OfCartanC_add, smul_add]; rfl
lemma e7CartanH_smul (c : ℂ) (v : Fin 7 → ℂ) : e7CartanH (c • v) = c • e7CartanH v := by
  rw [e7CartanH, e7OfCartanC_smul, smul_comm]; rfl
lemma e7OfReal_e7OfCartan (φ : Fin 7 → ℝ) : e7OfReal (e7OfCartan φ) = Complex.I • e7CartanH (fun k => (φ k : ℂ)) := by
  have h0 : e7OfCartanC (fun k => (φ k : ℂ)) = e7OfReal (e7OfCartan φ) := by
    simp only [e7OfCartanC, Complex.ofReal_re, Complex.ofReal_im]
    change e7OfReal (e7OfCartan φ) + Complex.I • e7OfReal (e7OfCartan 0) = _
    rw [map_zero, e7OfReal_zero, smul_zero, add_zero]
  rw [e7CartanH, h0, smul_smul]; simp

lemma e7CartanH_bracket (v w : Fin 7 → ℂ) : ⁅e7CartanH v, e7CartanH w⁆ = 0 := by
  simp only [e7CartanH, e7OfCartanC, smul_lie, lie_smul, add_lie, lie_add, ← e7OfReal_bracket,
    e7OfCartan_bracket_zero, e7OfReal_zero, smul_zero, add_zero]

/-- Exact complex Killing form on `e7CartanC`: `B(H_v, H_w) = 36 · vᵀ A_{E₇} w`. -/
theorem killingForm_e7CartanH (v w : Fin 7 → ℂ) :
    killingForm ℂ E7C (e7CartanH v) (e7CartanH w) = (36 : ℂ) * (v ⬝ᵥ (e7CartanCMat *ᵥ w)) := by
  have hd (a b : Fin 7 → ℝ) :
      dotProduct (e7ToVec133C (e7OfReal (e7OfCartan a))) (e7ToVec133C (e7OfReal (e7OfCartan b))) =
        (((a ⬝ᵥ (e7CartanR *ᵥ b)) : ℝ) : ℂ) := by
    have h1 (x : Fin 7 → ℝ) (i : Fin 133) : e7ToVec133C (e7OfReal (e7OfCartan x)) i = (e7Coord (e7OfCartan x) i : ℂ) := by
      apply Complex.ext <;> simp [e7ToVec133C]
    simp_rw [dotProduct, h1, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (show dotProduct (e7Coord (e7OfCartan a)) (e7Coord (e7OfCartan b)) = a ⬝ᵥ (e7CartanR *ᵥ b) by
      rw [dotProduct_e7Coord, e7Inner_ofCartan])
  rw [killingForm_E7C, e7CartanH, e7CartanH, e7OfCartanC, e7OfCartanC, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    hd, hd, hd, hd]
  simp only [dotProduct, Matrix.mulVec, e7CartanR, e7CartanCMat, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;> simp <;> ring

/-- Concrete 7-dimensional Cartan subalgebra `e7CartanC ⊂ E7C`. -/
def e7CartanC : LieSubalgebra ℂ E7C where
  carrier := Set.range e7CartanH
  zero_mem' := ⟨0, by rw [show (0 : E7C) = (0 : ℂ) • e7CartanH 0 by simp, ← e7CartanH_smul, zero_smul]⟩
  add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, e7CartanH_add v w⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, e7CartanH_smul c v⟩
  lie_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; rw [e7CartanH_bracket]; exact ⟨0, by rw [show (0 : E7C) = (0 : ℂ) • e7CartanH 0 by simp, ← e7CartanH_smul, zero_smul]⟩

def e7CartanH' (v : Fin 7 → ℂ) : e7CartanC := ⟨e7CartanH v, v, rfl⟩
@[simp] lemma e7CartanH'_coe (v : Fin 7 → ℂ) : (e7CartanH' v : E7C) = e7CartanH v := rfl

lemma e7CartanH_injective : Function.Injective e7CartanH := fun v w h => funext fun k => by
  have hk := congrArg (fun X => killingForm ℂ E7C X (e7CartanH (e7GramCMat *ᵥ Pi.single k 1))) h
  rw [killingForm_e7CartanH, killingForm_e7CartanH, Matrix.mulVec_mulVec, e7CartanCMat_mul_gram,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single,
    mul_one, mul_one, smul_eq_mul, smul_eq_mul] at hk
  exact mul_left_cancel₀ (by norm_num : (36 : ℂ) * 2 ≠ 0) (by linear_combination hk)

def e7CartanEquiv : (Fin 7 → ℂ) ≃ₗ[ℂ] e7CartanC :=
  LinearEquiv.ofBijective
    ({ toFun := e7CartanH', map_add' := fun v w => Subtype.ext (e7CartanH_add v w),
       map_smul' := fun c v => Subtype.ext (e7CartanH_smul c v) } : (Fin 7 → ℂ) →ₗ[ℂ] e7CartanC)
    ⟨fun _ _ h => e7CartanH_injective (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩

instance e7CartanC_isLieAbelian : IsLieAbelian e7CartanC :=
  ⟨fun x y => Subtype.ext <| by rcases x with ⟨x, v, rfl⟩; rcases y with ⟨y, w, rfl⟩; exact e7CartanH_bracket v w⟩

/-- **`e7CartanC` is a Cartan subalgebra of `E7C = 𝔢₇(ℂ)`.** -/
instance e7CartanC_isCartanSubalgebra : e7CartanC.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro Z hZ
    let Hreg : e7CartanC := e7CartanH' (fun k => (e7RhoAngle k : ℂ))
    have hmem : ⁅(Hreg : E7C), Z⁆ ∈ e7CartanC := by
      rw [← lie_skew]; exact e7CartanC.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hZ Hreg.1 Hreg.2)
    have h2 : ⁅e7OfReal e7RegCartan, ⁅e7OfReal e7RegCartan, Z⁆⁆ = 0 := by
      obtain ⟨w, hw⟩ := hmem
      rw [e7RegCartan, e7OfReal_e7OfCartan, smul_lie, smul_lie, ← e7CartanH'_coe, ← hw, lie_smul, e7CartanH'_coe, e7CartanH_bracket, smul_zero, smul_zero]
    have h0b (X : E7LieAlg) : e7Bracket 0 X = 0 := Subtype.ext <| by change (0 : Mat56C) * X.1 - X.1 * 0 = 0; simp
    have hre2 : e7Bracket e7RegCartan (e7Bracket e7RegCartan (e7Re Z)) = 0 := by
      have h := congrArg e7Re h2; rw [e7Re_lie, e7Re_lie, e7Re_ofReal, e7Im_ofReal, h0b, sub_zero, h0b, sub_zero] at h
      exact h.trans (Subtype.ext <| by simp [e7Re, matSkewPart56])
    have him2 : e7Bracket e7RegCartan (e7Bracket e7RegCartan (e7Im Z)) = 0 := by
      have h := congrArg e7Im h2; rw [e7Im_lie, e7Im_lie, e7Re_ofReal, e7Im_ofReal, h0b, add_zero, h0b, add_zero] at h
      exact h.trans (Subtype.ext <| by simp [e7Im, matImPart56])
    have hkill (X : E7LieAlg) (h : e7Bracket e7RegCartan (e7Bracket e7RegCartan X) = 0) : ∃ φ : Fin 7 → ℝ, X = e7OfCartan φ := by
      have h1 : e7Bracket e7RegCartan X = 0 := e7Coord.injective <| by
        have hdot : dotProduct (e7Coord (e7Bracket e7RegCartan X)) (e7Coord (e7Bracket e7RegCartan X)) = 0 := by
          have hsk := dotProduct_e7CoordBracket_skew (e7Coord e7RegCartan) (e7Coord X) (e7Coord (e7Bracket e7RegCartan X))
          simp only [e7CoordBracket, LinearEquiv.symm_apply_apply] at hsk; rw [hsk, h, map_zero, dotProduct_zero, neg_zero]
        rw [map_zero]; funext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hdot i (Finset.mem_univ i))
      refine (e7_bracket_reg_eq_zero_iff X).mp ?_
      have hs : e7Bracket X e7RegCartan = -e7Bracket e7RegCartan X := Subtype.ext <| by
        change X.1 * e7RegCartan.1 - e7RegCartan.1 * X.1 = -(e7RegCartan.1 * X.1 - X.1 * e7RegCartan.1); abel
      rw [hs, h1, neg_zero]
    obtain ⟨φ₁, hφ₁⟩ := hkill (e7Re Z) hre2; obtain ⟨φ₂, hφ₂⟩ := hkill (e7Im Z) him2
    refine ⟨Complex.I • (fun k => ⟨φ₁ k, φ₂ k⟩), ?_⟩
    rw [e7CartanH, e7OfCartanC_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, e7C_eq_re_add_im Z, hφ₁, hφ₂]; rfl

end
end EverythingIsALie.CompactLie.E7Haar
