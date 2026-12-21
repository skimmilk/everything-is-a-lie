/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.DominantUniqueness
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Exceptional Lie Algebra `𝔢₆(ℂ)`: Killing Form, Cartan Subalgebra, and 27D Trinification Basis

Complexifies the concrete 78-dimensional compact Lie algebra `E6LieAlg ⊂ u(27)` into
`E6C : LieSubalgebra ℂ Mat27C` and establishes:
1. `E6C` with `finrank ℂ E6C = 78`, conjugate-transpose involution `e6ConjTranspose`, orthonormal
   coordinate equivalence `e6ToVec78C : E6C ≃ₗ[ℂ] Vec78C`, exact complex Killing form
   `killingForm ℂ E6C Z W = -24 * (e6ToVec78C Z ⬝ᵥ e6ToVec78C W)`, and `[LieAlgebra.IsKilling ℂ E6C]`.
2. Concrete 6-dimensional Cartan subalgebra `e6CartanC : LieSubalgebra ℂ E6C` spanned by
   `e6CartanH (v : Fin 6 → ℂ)` with `killingForm ℂ E6C (e6CartanH v) (e6CartanH w) = 24 * (v ⬝ᵥ w)`
   and `[e6CartanC.IsCartanSubalgebra]`.
3. Unitary trinification change-of-basis matrix `e6TriU27` on `ℂ²⁷`, Euclidean lattice embedding
   `e6LatVecR`/`e6LatVec`, and exact `27`-plet lattice weights `e6Wt27Int`/`e6Wt27`.
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat78R := Matrix (Fin 78) (Fin 78) ℝ
abbrev Mat78C := Matrix (Fin 78) (Fin 78) ℂ
abbrev Vec78R := Fin 78 → ℝ
abbrev Vec78C := Fin 78 → ℂ

/-! ### 1. Complexification `E6C`, Conjugate Transpose, `e6ToVec78C`, and `[IsKilling ℂ E6C]` -/

/-- Skew-Hermitian real and imaginary parts `Z = matSkewPart Z + i • matImPart Z` on `Mat27C`. -/
def matSkewPart (Z : Mat27C) : Mat27C := ((1 / 2 : ℂ)) • (Z - Zᴴ)
def matImPart (Z : Mat27C) : Mat27C := (-(Complex.I / 2)) • (Z + Zᴴ)

lemma matSkewPart_add (Z W : Mat27C) : matSkewPart (Z + W) = matSkewPart Z + matSkewPart W := by
  ext i j; simp [matSkewPart, Matrix.conjTranspose_apply]; ring
lemma matImPart_add (Z W : Mat27C) : matImPart (Z + W) = matImPart Z + matImPart W := by
  ext i j; simp [matImPart, Matrix.conjTranspose_apply]; ring
lemma matSkewPart_smul (c : ℂ) (Z : Mat27C) :
    matSkewPart (c • Z) = (c.re : ℂ) • matSkewPart Z - (c.im : ℂ) • matImPart Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart, matImPart] <;> ring
lemma matImPart_smul (c : ℂ) (Z : Mat27C) :
    matImPart (c • Z) = (c.re : ℂ) • matImPart Z + (c.im : ℂ) • matSkewPart Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart, matImPart] <;> ring
lemma mat_eq_skew_add_I_im (Z : Mat27C) : Z = matSkewPart Z + Complex.I • matImPart Z := by
  ext i j; apply Complex.ext <;> simp [matSkewPart, matImPart] <;> ring
lemma matSkewPart_skew (Z : Mat27C) : (matSkewPart Z)ᴴ = -matSkewPart Z := by
  ext i j; simp [matSkewPart, Matrix.conjTranspose_apply]; ring
lemma matImPart_skew (Z : Mat27C) : (matImPart Z)ᴴ = -matImPart Z := by
  ext i j; simp [matImPart, Matrix.conjTranspose_apply, Complex.conj_I]; ring
lemma matSkewPart_of_skew {X : Mat27C} (h : Xᴴ = -X) : matSkewPart X = X := by
  ext i j; simp only [matSkewPart, Matrix.smul_apply, Matrix.sub_apply, h, Matrix.neg_apply, smul_eq_mul]; ring
lemma matImPart_of_skew {X : Mat27C} (h : Xᴴ = -X) : matImPart X = 0 := by
  ext i j; simp only [matImPart, Matrix.smul_apply, Matrix.add_apply, h, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]; ring
lemma matSkewPart_conjTranspose (Z : Mat27C) : matSkewPart Zᴴ = -matSkewPart Z := by
  ext i j; simp [matSkewPart, Matrix.conjTranspose_apply]; ring
lemma matImPart_conjTranspose (Z : Mat27C) : matImPart Zᴴ = matImPart Z := by
  ext i j; simp [matImPart, Matrix.conjTranspose_apply]; ring

private lemma mat_comm_parts (Z W : Mat27C) :
    matSkewPart (Z * W - W * Z) =
      (matSkewPart Z * matSkewPart W - matSkewPart W * matSkewPart Z) -
      (matImPart Z * matImPart W - matImPart W * matImPart Z) ∧
    matImPart (Z * W - W * Z) =
      (matSkewPart Z * matImPart W - matImPart W * matSkewPart Z) +
      (matImPart Z * matSkewPart W - matSkewPart W * matImPart Z) := by
  set X₁ := matSkewPart Z; set Y₁ := matImPart Z; set X₂ := matSkewPart W; set Y₂ := matImPart W
  have hX1 : X₁ᴴ = -X₁ := matSkewPart_skew Z; have hY1 : Y₁ᴴ = -Y₁ := matImPart_skew Z
  have hX2 : X₂ᴴ = -X₂ := matSkewPart_skew W; have hY2 : Y₂ᴴ = -Y₂ := matImPart_skew W
  have hcomm : Z * W - W * Z =
      ((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁)) + Complex.I • ((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁)) := by
    conv_lhs => rw [mat_eq_skew_add_I_im Z, mat_eq_skew_add_I_im W]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  have hsk1 : ((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁))ᴴ = -((X₁ * X₂ - X₂ * X₁) - (Y₁ * Y₂ - Y₂ * Y₁)) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX1, hX2, hY1, hY2, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  have hsk2 : ((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁))ᴴ = -((X₁ * Y₂ - Y₂ * X₁) + (Y₁ * X₂ - X₂ * Y₁)) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX1, hX2, hY1, hY2, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  exact ⟨by rw [hcomm, matSkewPart_add, matSkewPart_of_skew hsk1, matSkewPart_smul, Complex.I_re, Complex.I_im, matImPart_of_skew hsk2]; simp,
    by rw [hcomm, matImPart_add, matImPart_of_skew hsk1, matImPart_smul, Complex.I_re, Complex.I_im, matSkewPart_of_skew hsk2]; simp⟩

/-- Complexified exceptional Lie algebra `E6C = 𝔢₆(ℂ) ⊂ 𝔤𝔩₂₇(ℂ)`. -/
def E6C : LieSubalgebra ℂ Mat27C where
  carrier := { Z : Mat27C | matSkewPart Z ∈ E6LieAlg ∧ matImPart Z ∈ E6LieAlg }
  zero_mem' := ⟨by simp [matSkewPart, E6LieAlg.zero_mem], by simp [matImPart, E6LieAlg.zero_mem]⟩
  add_mem' {X Y} hX hY := ⟨by rw [matSkewPart_add]; exact E6LieAlg.add_mem hX.1 hY.1,
    by rw [matImPart_add]; exact E6LieAlg.add_mem hX.2 hY.2⟩
  smul_mem' c {X} hX :=
    ⟨by rw [matSkewPart_smul]; exact E6LieAlg.sub_mem (E6LieAlg.smul_mem c.re hX.1) (E6LieAlg.smul_mem c.im hX.2),
     by rw [matImPart_smul]; exact E6LieAlg.add_mem (E6LieAlg.smul_mem c.re hX.2) (E6LieAlg.smul_mem c.im hX.1)⟩
  lie_mem' {X Y} hX hY := by
    change matSkewPart (X * Y - Y * X) ∈ E6LieAlg ∧ matImPart (X * Y - Y * X) ∈ E6LieAlg
    rw [(mat_comm_parts X Y).1, (mat_comm_parts X Y).2]
    exact ⟨E6LieAlg.sub_mem (e6LieAlg_bracket_mem hX.1 hY.1) (e6LieAlg_bracket_mem hX.2 hY.2),
      E6LieAlg.add_mem (e6LieAlg_bracket_mem hX.1 hY.2) (e6LieAlg_bracket_mem hX.2 hY.1)⟩

def e6Re (Z : E6C) : E6LieAlg := ⟨matSkewPart Z.1, Z.2.1⟩
def e6Im (Z : E6C) : E6LieAlg := ⟨matImPart Z.1, Z.2.2⟩
def e6OfReal (X : E6LieAlg) : E6C :=
  ⟨X.1, by rw [matSkewPart_of_skew X.2.1]; exact X.2, by rw [matImPart_of_skew X.2.1]; exact E6LieAlg.zero_mem⟩

@[simp] lemma e6OfReal_val (X : E6LieAlg) : (e6OfReal X).1 = X.1 := rfl
@[simp] lemma e6Re_ofReal (X : E6LieAlg) : e6Re (e6OfReal X) = X := Subtype.ext (matSkewPart_of_skew X.2.1)
@[simp] lemma e6Im_ofReal (X : E6LieAlg) : e6Im (e6OfReal X) = 0 := Subtype.ext (matImPart_of_skew X.2.1)
lemma e6OfReal_zero : e6OfReal 0 = 0 := Subtype.ext rfl
lemma e6OfReal_add (X Y : E6LieAlg) : e6OfReal (X + Y) = e6OfReal X + e6OfReal Y := Subtype.ext rfl
lemma e6OfReal_smul (c : ℝ) (X : E6LieAlg) : e6OfReal (c • X) = (c : ℂ) • e6OfReal X := Subtype.ext rfl
lemma e6OfReal_bracket (X Y : E6LieAlg) : e6OfReal (e6Bracket X Y) = ⁅e6OfReal X, e6OfReal Y⁆ := Subtype.ext rfl
lemma e6C_eq_re_add_im (Z : E6C) : Z = e6OfReal (e6Re Z) + Complex.I • e6OfReal (e6Im Z) :=
  Subtype.ext (mat_eq_skew_add_I_im Z.1)
lemma e6Re_lie (Z W : E6C) : e6Re ⁅Z, W⁆ = e6Bracket (e6Re Z) (e6Re W) - e6Bracket (e6Im Z) (e6Im W) :=
  Subtype.ext (mat_comm_parts Z.1 W.1).1
lemma e6Im_lie (Z W : E6C) : e6Im ⁅Z, W⁆ = e6Bracket (e6Re Z) (e6Im W) + e6Bracket (e6Im Z) (e6Re W) :=
  Subtype.ext (mat_comm_parts Z.1 W.1).2

/-- Conjugate transpose preserves `E6C`: `(X + i Y)ᴴ = -X + i Y` for skew-Hermitian `X, Y ∈ E6LieAlg`. -/
def e6ConjTranspose (Z : E6C) : E6C :=
  ⟨Z.1ᴴ, by rw [matSkewPart_conjTranspose]; exact E6LieAlg.neg_mem Z.2.1,
    by rw [matImPart_conjTranspose]; exact Z.2.2⟩
@[simp] lemma e6ConjTranspose_val (Z : E6C) : (e6ConjTranspose Z).1 = Z.1ᴴ := rfl
@[simp] lemma e6Re_conjTranspose (Z : E6C) : e6Re (e6ConjTranspose Z) = -e6Re Z :=
  Subtype.ext (matSkewPart_conjTranspose Z.1)
@[simp] lemma e6Im_conjTranspose (Z : E6C) : e6Im (e6ConjTranspose Z) = e6Im Z :=
  Subtype.ext (matImPart_conjTranspose Z.1)

/-- Orthonormal complex coordinate equivalence `e6ToVec78C : E6C ≃ₗ[ℂ] ℂ⁷⁸`. -/
def e6ToVec78C : E6C ≃ₗ[ℂ] Vec78C where
  toFun Z i := ⟨e6CoordEquiv (e6Re Z) i, e6CoordEquiv (e6Im Z) i⟩
  map_add' Z W := funext fun i => by
    have hr : e6Re (Z + W) = e6Re Z + e6Re W := Subtype.ext (matSkewPart_add Z.1 W.1)
    have hi : e6Im (Z + W) = e6Im Z + e6Im W := Subtype.ext (matImPart_add Z.1 W.1)
    apply Complex.ext <;> simp [hr, hi, map_add]
  map_smul' c Z := funext fun i => by
    have hr : e6Re (c • Z) = c.re • e6Re Z - c.im • e6Im Z := Subtype.ext (matSkewPart_smul c Z.1)
    have hi : e6Im (c • Z) = c.re • e6Im Z + c.im • e6Re Z := Subtype.ext (matImPart_smul c Z.1)
    apply Complex.ext <;> simp [hr, hi, map_sub, map_add, map_smul]
  invFun v := e6OfReal (e6CoordEquiv.symm (fun i => (v i).re)) + Complex.I • e6OfReal (e6CoordEquiv.symm (fun i => (v i).im))
  left_inv Z := by
    have hre : (fun i => (⟨e6CoordEquiv (e6Re Z) i, e6CoordEquiv (e6Im Z) i⟩ : ℂ).re) = e6CoordEquiv (e6Re Z) := rfl
    have him : (fun i => (⟨e6CoordEquiv (e6Re Z) i, e6CoordEquiv (e6Im Z) i⟩ : ℂ).im) = e6CoordEquiv (e6Im Z) := rfl
    dsimp only; rw [hre, him, e6CoordEquiv.symm_apply_apply, e6CoordEquiv.symm_apply_apply, ← e6C_eq_re_add_im Z]
  right_inv v := funext fun i => by
    have hr : e6Re (e6OfReal (e6CoordEquiv.symm fun j => (v j).re) + Complex.I • e6OfReal (e6CoordEquiv.symm fun j => (v j).im)) =
        e6CoordEquiv.symm (fun j => (v j).re) := Subtype.ext <| by
      change matSkewPart ((e6CoordEquiv.symm fun j => (v j).re).1 + Complex.I • (e6CoordEquiv.symm fun j => (v j).im).1) = _
      rw [matSkewPart_add, matSkewPart_smul, matSkewPart_of_skew (e6CoordEquiv.symm _).2.1, matImPart_of_skew (e6CoordEquiv.symm _).2.1]; simp
    have hi : e6Im (e6OfReal (e6CoordEquiv.symm fun j => (v j).re) + Complex.I • e6OfReal (e6CoordEquiv.symm fun j => (v j).im)) =
        e6CoordEquiv.symm (fun j => (v j).im) := Subtype.ext <| by
      change matImPart ((e6CoordEquiv.symm fun j => (v j).re).1 + Complex.I • (e6CoordEquiv.symm fun j => (v j).im).1) = _
      rw [matImPart_add, matImPart_smul, matImPart_of_skew (e6CoordEquiv.symm _).2.1, matSkewPart_of_skew (e6CoordEquiv.symm _).2.1]; simp
    dsimp only; rw [hr, hi, e6CoordEquiv.apply_symm_apply, e6CoordEquiv.apply_symm_apply]

theorem finrank_E6C : Module.finrank ℂ E6C = 78 := by
  rw [e6ToVec78C.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Concrete `78 × 78` complex adjoint matrix `e6AdMatC Z` on `ℂ⁷⁸`. -/
def e6AdMatC (Z : E6C) : Mat78C :=
  (e6AdOpMat (e6Re Z)).map Complex.ofReal + Complex.I • (e6AdOpMat (e6Im Z)).map Complex.ofReal

lemma e6AdOpMat_smul (c : ℝ) (X : E6LieAlg) : e6AdOpMat (c • X) = c • e6AdOpMat X :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [e6AdOpMat_mulVec, Matrix.smul_mulVec, e6AdOpMat_mulVec, map_smul,
      e6Bracket78_skew (c • e6CoordEquiv X), e6Bracket78_smul_right, ← smul_neg, ← e6Bracket78_skew]

lemma e6AdOpMat_skew (X : E6LieAlg) : (e6AdOpMat X)ᵀ = -e6AdOpMat X := by
  ext i j; have h := e6Bracket78_ad_skew (e6CoordEquiv X) (Pi.single j 1) (Pi.single i 1)
  rw [← e6AdOpMat_mulVec, ← e6AdOpMat_mulVec] at h
  simp only [Matrix.mulVec_single_one, dotProduct_single, single_dotProduct, mul_one, one_mul, Matrix.col_apply] at h
  simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith

lemma e6AdMatC_mulVec (Z W : E6C) : e6AdMatC Z *ᵥ e6ToVec78C W = e6ToVec78C ⁅Z, W⁆ := by
  have hm (A : Mat78R) (u : Vec78R) (i : Fin 78) : (A.map Complex.ofReal *ᵥ fun j => (u j : ℂ)) i = ((A *ᵥ u) i : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  have hW : e6ToVec78C W = (fun j => (e6CoordEquiv (e6Re W) j : ℂ)) + Complex.I • (fun j => (e6CoordEquiv (e6Im W) j : ℂ)) :=
    funext fun j => by apply Complex.ext <;> simp [e6ToVec78C]
  funext i; rw [e6AdMatC, hW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, e6AdOpMat_mulVec, e6Bracket78, LinearEquiv.symm_apply_apply]
  apply Complex.ext <;> (simp [e6ToVec78C, e6Re_lie, e6Im_lie, map_sub, map_add]; try ring)

lemma e6AdMatC_add (Z W : E6C) : e6AdMatC (Z + W) = e6AdMatC Z + e6AdMatC W := by
  have hr : e6Re (Z + W) = e6Re Z + e6Re W := Subtype.ext (matSkewPart_add Z.1 W.1)
  have hi : e6Im (Z + W) = e6Im Z + e6Im W := Subtype.ext (matImPart_add Z.1 W.1)
  ext i j; simp [e6AdMatC, hr, hi, e6AdOpMat_add]; ring

lemma e6AdMatC_smul (c : ℂ) (Z : E6C) : e6AdMatC (c • Z) = c • e6AdMatC Z := by
  have hr : e6Re (c • Z) = c.re • e6Re Z - c.im • e6Im Z := Subtype.ext (matSkewPart_smul c Z.1)
  have hi : e6Im (c • Z) = c.re • e6Im Z + c.im • e6Re Z := Subtype.ext (matImPart_smul c Z.1)
  have hsub (A B : E6LieAlg) : e6AdOpMat (A - B) = e6AdOpMat A - e6AdOpMat B := by
    rw [sub_eq_add_neg, e6AdOpMat_add, show -B = (-1 : ℝ) • B from (neg_one_smul ℝ B).symm, e6AdOpMat_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  ext i j; simp only [e6AdMatC, hr, hi, hsub, e6AdOpMat_add, e6AdOpMat_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Complex.ext <;> simp

lemma e6AdMatC_bracket (Z W : E6C) : e6AdMatC ⁅Z, W⁆ = e6AdMatC Z * e6AdMatC W - e6AdMatC W * e6AdMatC Z :=
  Matrix.ext_of_mulVec_single fun j => by
    let u := e6ToVec78C.symm (Pi.single j 1)
    have hu : e6ToVec78C u = Pi.single j 1 := e6ToVec78C.apply_symm_apply _
    rw [← hu, e6AdMatC_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      e6AdMatC_mulVec, e6AdMatC_mulVec, e6AdMatC_mulVec, e6AdMatC_mulVec, ← map_sub, lie_lie]

lemma e6AdMatC_conjTranspose (Z : E6C) : (e6AdMatC Z)ᴴ = e6AdMatC (e6ConjTranspose Z) := by
  have hneg (A : E6LieAlg) : e6AdOpMat (-A) = -e6AdOpMat A := by
    rw [show -A = (-1 : ℝ) • A from (neg_one_smul ℝ A).symm, e6AdOpMat_smul]
    ext a b; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  ext i j; simp only [e6AdMatC, e6Re_conjTranspose, e6Im_conjTranspose, hneg, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
  have h1 : e6AdOpMat (e6Re Z) j i = -e6AdOpMat (e6Re Z) i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (e6AdOpMat_skew (e6Re Z)) i) j
  have h2 : e6AdOpMat (e6Im Z) j i = -e6AdOpMat (e6Im Z) i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (e6AdOpMat_skew (e6Im Z)) i) j
  rw [h1, h2]; simp

/-- **Exact Complex Killing Form on `E6C`:** `B(Z, W) = -24 * ⟨e6ToVec78C Z, e6ToVec78C W⟩`. -/
theorem killingForm_E6C (Z W : E6C) :
    killingForm ℂ E6C Z W = (-24 : ℂ) * dotProduct (e6ToVec78C Z) (e6ToVec78C W) := by
  rw [killingForm_apply_apply]
  have hconj : e6ToVec78C.conj (LieAlgebra.ad ℂ E6C Z ∘ₗ LieAlgebra.ad ℂ E6C W) = Matrix.mulVecLin (e6AdMatC Z * e6AdMatC W) :=
    LinearMap.ext fun v => by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      change e6ToVec78C ⁅Z, ⁅W, e6ToVec78C.symm v⁆⁆ = _
      rw [← e6AdMatC_mulVec, ← e6AdMatC_mulVec, e6ToVec78C.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ e6ToVec78C, hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 78))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 78)) (Pi.basisFun ℂ (Fin 78)) (Matrix.mulVecLin (e6AdMatC Z * e6AdMatC W)) = e6AdMatC Z * e6AdMatC W := by
    ext i j; change ((e6AdMatC Z * e6AdMatC W) *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; rfl
  rw [hmat]
  have htr (A B : E6LieAlg) : ((e6AdOpMat A).map Complex.ofReal * (e6AdOpMat B).map Complex.ofReal).trace =
      (-24 : ℂ) * ∑ i : Fin 78, (e6CoordEquiv A i : ℂ) * (e6CoordEquiv B i : ℂ) := by
    have hmul : (e6AdOpMat A).map Complex.ofReal * (e6AdOpMat B).map Complex.ofReal = (e6AdOpMat A * e6AdOpMat B).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul]; change ∑ i : Fin 78, ((e6AdOpMat A * e6AdOpMat B) i i : ℂ) = _
    rw [← Complex.ofReal_sum]; change (((e6AdOpMat A * e6AdOpMat B).trace : ℝ) : ℂ) = _
    rw [e6_killing_form_eq_neg_24_inner A B, e6Inner_eq_dotProduct_coord]; simp [dotProduct]
  rw [e6AdMatC, e6AdMatC, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    htr, htr, htr, htr]
  simp only [dotProduct, e6ToVec78C, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; apply Complex.ext <;> simp <;> ring

/-- **`E6C = 𝔢₆(ℂ)` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ E6C]`.** -/
instance e6C_isKilling : LieAlgebra.IsKilling ℂ E6C := by
  constructor; ext Z; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hZ => ?_, fun h0 W => by rw [h0, map_zero]⟩
  apply e6ToVec78C.injective; rw [map_zero]; funext i
  have hi := hZ (e6ToVec78C.symm (Pi.single i 1))
  rw [killingForm_E6C, e6ToVec78C.apply_symm_apply, single_dotProduct, one_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-! ### 2. Concrete 6D Cartan Subalgebra `e6CartanC` and `[e6CartanC.IsCartanSubalgebra]` -/

lemma e6OfCartan_add (φ ψ : Fin 6 → ℝ) : e6OfCartan (φ + ψ) = e6OfCartan φ + e6OfCartan ψ :=
  e6CoordEquiv.injective <| by
    rw [map_add, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan]
    funext i; rcases he : e6Idx78.symm i with k | k | k | k | p <;> simp [e6CartanEmbed, he]

lemma e6OfCartan_smul (r : ℝ) (φ : Fin 6 → ℝ) : e6OfCartan (r • φ) = r • e6OfCartan φ :=
  e6CoordEquiv.injective <| by
    rw [map_smul, e6CoordEquiv_ofCartan, e6CoordEquiv_ofCartan]
    funext i; rcases he : e6Idx78.symm i with k | k | k | k | p <;> simp [e6CartanEmbed, he]

lemma e6OfCartan_bracket_zero (φ ψ : Fin 6 → ℝ) : e6Bracket (e6OfCartan φ) (e6OfCartan ψ) = 0 := by
  apply e6CoordEquiv.injective; rw [map_zero]
  rw [← e6CoordEquiv.symm_apply_apply (e6OfCartan φ), ← e6CoordEquiv.symm_apply_apply (e6OfCartan ψ)]
  change e6Bracket78 (e6CoordEquiv (e6OfCartan φ)) (e6CoordEquiv (e6OfCartan ψ)) = 0
  rw [e6Bracket78_ofCartan, e6CoordEquiv_ofCartan]; funext idx
  rcases he : e6Idx78.symm idx with k | k | k | k | ⟨j, k, l, m⟩ <;>
    (simp [e6CartanAdVec, e6CartanEmbed, e6CoordU1, e6CoordU2, e6CoordU3, he]; try (fin_cases k <;> simp))

/-- Complex Cartan element `e6CartanH v = (-i) • e6OfCartanC v` with real eigenvalues `w ⬝ᵥ v`. -/
def e6OfCartanC (v : Fin 6 → ℂ) : E6C :=
  e6OfReal (e6OfCartan fun k => (v k).re) + Complex.I • e6OfReal (e6OfCartan fun k => (v k).im)
def e6CartanH (v : Fin 6 → ℂ) : E6C := (-Complex.I) • e6OfCartanC v

lemma e6OfCartanC_add (v w : Fin 6 → ℂ) : e6OfCartanC (v + w) = e6OfCartanC v + e6OfCartanC w := by
  simp only [e6OfCartanC, Pi.add_apply, Complex.add_re, Complex.add_im]
  change e6OfReal (e6OfCartan ((fun k => (v k).re) + (fun k => (w k).re))) +
    Complex.I • e6OfReal (e6OfCartan ((fun k => (v k).im) + (fun k => (w k).im))) = _
  rw [e6OfCartan_add, e6OfCartan_add, e6OfReal_add, e6OfReal_add, smul_add]; abel

lemma e6OfCartanC_smul (c : ℂ) (v : Fin 6 → ℂ) : e6OfCartanC (c • v) = c • e6OfCartanC v := by
  have hre : (fun k => ((c • v) k).re) = c.re • (fun k => (v k).re) + (-c.im) • (fun k => (v k).im) :=
    funext fun k => by simp; ring
  have him : (fun k => ((c • v) k).im) = c.re • (fun k => (v k).im) + c.im • (fun k => (v k).re) :=
    funext fun k => by simp
  rw [e6OfCartanC, hre, him, e6OfCartan_add, e6OfCartan_add, e6OfCartan_smul, e6OfCartan_smul, e6OfCartan_smul, e6OfCartan_smul,
    e6OfReal_add, e6OfReal_add, e6OfReal_smul, e6OfReal_smul, e6OfReal_smul, e6OfReal_smul]
  apply e6ToVec78C.injective; funext i
  simp only [e6OfCartanC, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
  apply Complex.ext <;> simp <;> ring

lemma e6CartanH_add (v w : Fin 6 → ℂ) : e6CartanH (v + w) = e6CartanH v + e6CartanH w := by
  rw [e6CartanH, e6OfCartanC_add, smul_add]; rfl
lemma e6CartanH_smul (c : ℂ) (v : Fin 6 → ℂ) : e6CartanH (c • v) = c • e6CartanH v := by
  rw [e6CartanH, e6OfCartanC_smul, smul_comm]; rfl
lemma e6OfReal_e6OfCartan (φ : Fin 6 → ℝ) : e6OfReal (e6OfCartan φ) = Complex.I • e6CartanH (fun k => (φ k : ℂ)) := by
  have h0 : e6OfCartanC (fun k => (φ k : ℂ)) = e6OfReal (e6OfCartan φ) := by
    simp only [e6OfCartanC, Complex.ofReal_re, Complex.ofReal_im]
    change e6OfReal (e6OfCartan φ) + Complex.I • e6OfReal (e6OfCartan 0) = _
    rw [show e6OfCartan 0 = 0 by simpa using e6OfCartan_smul 0 0, e6OfReal_zero, smul_zero, add_zero]
  rw [e6CartanH, h0, smul_smul]; simp

lemma e6CartanH_bracket (v w : Fin 6 → ℂ) : ⁅e6CartanH v, e6CartanH w⁆ = 0 := by
  simp only [e6CartanH, e6OfCartanC, smul_lie, lie_smul, add_lie, lie_add, ← e6OfReal_bracket,
    e6OfCartan_bracket_zero, e6OfReal_zero, smul_zero, add_zero]

lemma killingForm_e6CartanH (v w : Fin 6 → ℂ) :
    killingForm ℂ E6C (e6CartanH v) (e6CartanH w) = (24 : ℂ) * dotProduct v w := by
  have hd (a b : Fin 6 → ℝ) :
      dotProduct (e6ToVec78C (e6OfReal (e6OfCartan a))) (e6ToVec78C (e6OfReal (e6OfCartan b))) = ((dotProduct a b : ℝ) : ℂ) := by
    have h1 (x : Fin 6 → ℝ) (i : Fin 78) : e6ToVec78C (e6OfReal (e6OfCartan x)) i = (e6CoordEquiv (e6OfCartan x) i : ℂ) := by
      apply Complex.ext <;> simp [e6ToVec78C]
    simp_rw [dotProduct, h1, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (show dotProduct (e6CoordEquiv (e6OfCartan a)) (e6CoordEquiv (e6OfCartan b)) = dotProduct a b by
      rw [← e6Inner_eq_dotProduct_coord, e6Inner_ofCartan])
  rw [killingForm_E6C, e6CartanH, e6CartanH, e6OfCartanC, e6OfCartanC, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    hd, hd, hd, hd]
  simp only [dotProduct, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp <;> ring

/-- Concrete 6-dimensional Cartan subalgebra `e6CartanC ⊂ E6C`. -/
def e6CartanC : LieSubalgebra ℂ E6C where
  carrier := Set.range e6CartanH
  zero_mem' := ⟨0, by rw [show (0 : E6C) = (0 : ℂ) • e6CartanH 0 by simp, ← e6CartanH_smul, zero_smul]⟩
  add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, e6CartanH_add v w⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, e6CartanH_smul c v⟩
  lie_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; rw [e6CartanH_bracket]; exact ⟨0, by rw [show (0 : E6C) = (0 : ℂ) • e6CartanH 0 by simp, ← e6CartanH_smul, zero_smul]⟩

def e6CartanH' (v : Fin 6 → ℂ) : e6CartanC := ⟨e6CartanH v, v, rfl⟩
@[simp] lemma e6CartanH'_coe (v : Fin 6 → ℂ) : (e6CartanH' v : E6C) = e6CartanH v := rfl
lemma e6CartanH_injective : Function.Injective e6CartanH := fun v w h => funext fun k => by
  have hk := congrArg (fun X => killingForm ℂ E6C X (e6CartanH (Pi.single k 1))) h
  rw [killingForm_e6CartanH, killingForm_e6CartanH, dotProduct_single, dotProduct_single, mul_one, mul_one] at hk
  exact mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0) hk
def e6CartanEquiv : (Fin 6 → ℂ) ≃ₗ[ℂ] e6CartanC :=
  LinearEquiv.ofBijective
    ({ toFun := e6CartanH', map_add' := fun v w => Subtype.ext (e6CartanH_add v w),
       map_smul' := fun c v => Subtype.ext (e6CartanH_smul c v) } : (Fin 6 → ℂ) →ₗ[ℂ] e6CartanC)
    ⟨fun _ _ h => e6CartanH_injective (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
instance e6CartanC_isLieAbelian : IsLieAbelian e6CartanC :=
  ⟨fun x y => Subtype.ext <| by rcases x with ⟨x, v, rfl⟩; rcases y with ⟨y, w, rfl⟩; exact e6CartanH_bracket v w⟩

/-- **`e6CartanC` is a Cartan subalgebra of `E6C = 𝔢₆(ℂ)`.** -/
instance e6CartanC_isCartanSubalgebra : e6CartanC.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro Z hZ
    let Hreg : e6CartanC := e6CartanH' (fun k => (e6RhoVec k : ℂ))
    have hmem : ⁅(Hreg : E6C), Z⁆ ∈ e6CartanC := by
      rw [← lie_skew]; exact e6CartanC.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hZ Hreg.1 Hreg.2)
    have h2 : ⁅e6OfReal e6RegCartan, ⁅e6OfReal e6RegCartan, Z⁆⁆ = 0 := by
      obtain ⟨w, hw⟩ := hmem
      rw [e6RegCartan, e6OfReal_e6OfCartan, smul_lie, smul_lie, ← e6CartanH'_coe, ← hw, lie_smul, e6CartanH'_coe, e6CartanH_bracket, smul_zero, smul_zero]
    have h0b (X : E6LieAlg) : e6Bracket 0 X = 0 := Subtype.ext <| by change (0 : Mat27C) * X.1 - X.1 * 0 = 0; simp
    have hre2 : e6Bracket e6RegCartan (e6Bracket e6RegCartan (e6Re Z)) = 0 := by
      have h := congrArg e6Re h2; rw [e6Re_lie, e6Re_lie, e6Re_ofReal, e6Im_ofReal, h0b, sub_zero, h0b, sub_zero] at h
      exact h.trans (Subtype.ext <| by simp [e6Re, matSkewPart])
    have him2 : e6Bracket e6RegCartan (e6Bracket e6RegCartan (e6Im Z)) = 0 := by
      have h := congrArg e6Im h2; rw [e6Im_lie, e6Im_lie, e6Re_ofReal, e6Im_ofReal, h0b, add_zero, h0b, add_zero] at h
      exact h.trans (Subtype.ext <| by simp [e6Im, matImPart])
    have hkill (X : E6LieAlg) (h : e6Bracket e6RegCartan (e6Bracket e6RegCartan X) = 0) : ∃ φ : Fin 6 → ℝ, X = e6OfCartan φ := by
      have h1 : e6Bracket e6RegCartan X = 0 := e6CoordEquiv.injective <| by
        have hdot : dotProduct (e6CoordEquiv (e6Bracket e6RegCartan X)) (e6CoordEquiv (e6Bracket e6RegCartan X)) = 0 := by
          have hsk := e6Bracket78_ad_skew (e6CoordEquiv e6RegCartan) (e6CoordEquiv X) (e6CoordEquiv (e6Bracket e6RegCartan X))
          simp only [e6Bracket78, LinearEquiv.symm_apply_apply] at hsk; rw [hsk, h, map_zero, dotProduct_zero, neg_zero]
        rw [map_zero]; funext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hdot i (Finset.mem_univ i))
      refine (e6_bracket_reg_eq_zero_iff X).mp ?_
      have hs : e6Bracket X e6RegCartan = -e6Bracket e6RegCartan X := Subtype.ext <| by
        change X.1 * e6RegCartan.1 - e6RegCartan.1 * X.1 = -(e6RegCartan.1 * X.1 - X.1 * e6RegCartan.1); abel
      rw [hs, h1, neg_zero]
    obtain ⟨φ₁, hφ₁⟩ := hkill (e6Re Z) hre2; obtain ⟨φ₂, hφ₂⟩ := hkill (e6Im Z) him2
    refine ⟨Complex.I • (fun k => ⟨φ₁ k, φ₂ k⟩), ?_⟩
    rw [e6CartanH, e6OfCartanC_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, e6C_eq_re_add_im Z, hφ₁, hφ₂]; rfl

/-! ### 3. Euclidean Lattice Embedding, Unitary Trinification Basis `e6TriU27`, and `27` / `27̄` Diagonalization -/

/-- Real and complex Euclidean Cartan weight vector `e6LatVecR c` matching `torusChar 6 c (e6CartanToAngle φ)`. -/
def e6LatVecR (c : Fin 6 → ℤ) : Fin 6 → ℝ :=
  let u := e6ToU c
  ![(u 0 : ℝ) / 2, (u 1 : ℝ) / 2, (u 2 : ℝ) / 2, (u 3 : ℝ) / 2, (u 4 : ℝ) / 2, (u 5 : ℝ) / (2 * Real.sqrt 3)]
def e6LatVec (c : Fin 6 → ℤ) : Fin 6 → ℂ := fun k => (e6LatVecR c k : ℂ)

lemma dotProduct_e6LatVecR_eq_half_u (c : Fin 6 → ℤ) (φ : Fin 6 → ℝ) :
    dotProduct (e6LatVecR c) φ = (1 / 2 : ℝ) * ∑ k : Fin 6, (e6ToU c k : ℝ) * e6CartanToV φ k := by
  simp only [e6LatVecR, e6CartanToV, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dotProduct_e6LatVecR_eq_angle (c : Fin 6 → ℤ) (φ : Fin 6 → ℝ) :
    dotProduct (e6LatVecR c) φ = ∑ i : Fin 6, (c i : ℝ) * e6CartanToAngle φ i := by
  rw [dotProduct_e6LatVecR_eq_half_u]
  have hv : e6AngleToV (e6CartanToAngle φ) = e6CartanToV φ := by rw [e6CartanToAngle, e6AngleToV_e6VToAngle]
  have h1 : ∑ k : Fin 6, (e6ToU c k : ℝ) * e6AngleToV (e6CartanToAngle φ) k = 2 * ∑ i : Fin 6, (c i : ℝ) * e6CartanToAngle φ i := by
    simp only [Fin.sum_univ_six, e6ToU, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  rw [hv] at h1; linarith

lemma dotProduct_e6LatVec (x y : Fin 6 → ℤ) :
    dotProduct (e6LatVec x) (e6LatVec y) = ((x ⬝ᵥ (e6Gram *ᵥ y) : ℤ) : ℂ) / 3 := by
  have hR : dotProduct (e6LatVecR x) (e6LatVecR y) = ((x ⬝ᵥ (e6Gram *ᵥ y) : ℤ) : ℝ) / 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu := congrArg (Int.cast : ℤ → ℝ) (e6UDot_e6ToU x y)
    simp only [e6UDot, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hu
    have h5 : ((e6ToU x 5 : ℝ) / (2 * Real.sqrt 3)) * ((e6ToU y 5 : ℝ) / (2 * Real.sqrt 3)) =
        (e6ToU x 5 : ℝ) * (e6ToU y 5 : ℝ) / 12 := by
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hne]; rw [show (Real.sqrt 3) ^ 2 = 3 from hsq]; ring
    conv_lhs => simp only [e6LatVecR, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h5]; linarith
  have hC : dotProduct (e6LatVec x) (e6LatVec y) = ((dotProduct (e6LatVecR x) (e6LatVecR y) : ℝ) : ℂ) := by
    simp [e6LatVec, dotProduct]
  rw [hC, hR]; push_cast; rfl

/-- Integer `6 · e6TriA/B/C` tables in `v`-coordinates (`u = diff / 3` is always integral). -/
def e6TriA6 : Fin 3 → Fin 6 → ℤ := ![![0, 2, 2, 2, 0, 6], ![-3, -1, -1, -1, -3, -3], ![3, -1, -1, -1, 3, -3]]
def e6TriB6 : Fin 3 → Fin 6 → ℤ := ![![0, 2, 2, 2, 0, -6], ![-3, -1, -1, -1, 3, 3], ![3, -1, -1, -1, -3, 3]]
def e6TriC6 : Fin 3 → Fin 6 → ℤ := ![![0, -4, 2, 2, 0, 0], ![0, 2, -4, 2, 0, 0], ![0, 2, 2, -4, 0, 0]]

lemma e6TriA_eq_sum6 (v : Fin 6 → ℝ) (a : Fin 3) : e6TriA v a = (∑ m : Fin 6, (e6TriA6 a m : ℝ) * v m) / 6 := by
  fin_cases a <;> (simp [e6TriA, e6TriA6, Fin.sum_univ_six]; ring)
lemma e6TriB_eq_sum6 (v : Fin 6 → ℝ) (a : Fin 3) : e6TriB v a = (∑ m : Fin 6, (e6TriB6 a m : ℝ) * v m) / 6 := by
  fin_cases a <;> (simp [e6TriB, e6TriA, e6TriB6, Fin.sum_univ_six]; ring)
lemma e6TriC_eq_sum6 (v : Fin 6 → ℝ) (a : Fin 3) : e6TriC v a = (∑ m : Fin 6, (e6TriC6 a m : ℝ) * v m) / 6 := by
  fin_cases a <;> (simp [e6TriC, e6TriB, e6TriA, e6TriC6, Fin.sum_univ_six]; ring)

/-- Trinification index equivalence `(Fin 3 × Fin 3 × Fin 3) ≃ Fin 27` and unitary basis `e6TriU27`. -/
def e6TriEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ Fin 27 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def e6TriBasis (p : Fin 3 × Fin 3 × Fin 3) : TriC :=
  match p.1 with
  | 0 => (Matrix.single p.2.1 p.2.2 1, 0, 0)
  | 1 => (0, Matrix.single p.2.1 p.2.2 1, 0)
  | 2 => (0, 0, Matrix.single p.2.1 p.2.2 1)

def e6TriU27 : Mat27C := Matrix.of fun i j => triToAlbert (e6TriBasis (e6TriEquiv.symm j)) i

private lemma triHerm_e6TriBasis (p q : Fin 3 × Fin 3 × Fin 3) :
    triHerm (e6TriBasis p) (e6TriBasis q) = if p = q then 1 else 0 := by
  have hsingle (a b c d : Fin 3) :
      ((Matrix.single b a (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single c d (1 : ℂ)).trace =
        if a = c ∧ b = d then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_three]
  rcases p with ⟨bp, ap, cp⟩; rcases q with ⟨bq, aq, cq⟩
  fin_cases bp <;> fin_cases bq <;> simp [e6TriBasis, triHerm, hsingle]

lemma e6TriU27_conjTranspose_mul : e6TriU27ᴴ * e6TriU27 = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∑ k : Fin 27, e6TriU27ᴴ i k * e6TriU27 k j =
      dotProduct (vecConj (triToAlbert (e6TriBasis (e6TriEquiv.symm i)))) (triToAlbert (e6TriBasis (e6TriEquiv.symm j))) := rfl
  rw [h1, dot_vecConj_eq_triHerm, albertToTri_triToAlbert, albertToTri_triToAlbert, triHerm_e6TriBasis]
  simp [e6TriEquiv.symm.injective.eq_iff]

lemma e6TriU27_mul_conjTranspose : e6TriU27 * e6TriU27ᴴ = 1 := mul_eq_one_comm.mp e6TriU27_conjTranspose_mul

/-- Exact integer fundamental-weight coordinates of the 27 trinification basis vectors (`e6Weights27`). -/
def e6TriDiff6 (p : Fin 3 × Fin 3 × Fin 3) (m : Fin 6) : ℤ :=
  match p.1 with
  | 0 => e6TriA6 p.2.1 m - e6TriB6 p.2.2 m
  | 1 => e6TriB6 p.2.1 m - e6TriC6 p.2.2 m
  | 2 => e6TriC6 p.2.1 m - e6TriA6 p.2.2 m

def e6Wt27Int (idx : Fin 27) : Fin 6 → ℤ :=
  e6ToC fun m => e6TriDiff6 (e6TriEquiv.symm idx) m / 3

def e6Wt27 (idx : Fin 27) : Fin 6 → ℝ := e6LatVecR (e6Wt27Int idx)

private lemma e6TriDiff6_toU (p : Fin 3 × Fin 3 × Fin 3) (m : Fin 6) :
    3 * e6ToU (e6ToC fun k => e6TriDiff6 p k / 3) m = e6TriDiff6 p m := by
  rcases p with ⟨b, a, c⟩; fin_cases b <;> fin_cases a <;> fin_cases c <;> fin_cases m <;> decide

lemma e6Wt27_dot_eq_triPhase (idx : Fin 27) (φ : Fin 6 → ℝ) :
    dotProduct (e6Wt27 idx) φ =
      match (e6TriEquiv.symm idx).1 with
      | 0 => e6TriA (e6CartanToV φ) (e6TriEquiv.symm idx).2.1 - e6TriB (e6CartanToV φ) (e6TriEquiv.symm idx).2.2
      | 1 => e6TriB (e6CartanToV φ) (e6TriEquiv.symm idx).2.1 - e6TriC (e6CartanToV φ) (e6TriEquiv.symm idx).2.2
      | 2 => e6TriC (e6CartanToV φ) (e6TriEquiv.symm idx).2.1 - e6TriA (e6CartanToV φ) (e6TriEquiv.symm idx).2.2 := by
  set p := e6TriEquiv.symm idx
  rw [e6Wt27, dotProduct_e6LatVecR_eq_half_u]
  have hu (m : Fin 6) : (e6ToU (e6Wt27Int idx) m : ℝ) = (e6TriDiff6 p m : ℝ) / 3 := by
    have hR : (3 : ℝ) * (e6ToU (e6Wt27Int idx) m : ℝ) = (e6TriDiff6 p m : ℝ) := by exact_mod_cast e6TriDiff6_toU p m
    linarith
  simp_rw [hu]; rcases p with ⟨b, a, c⟩; fin_cases b <;>
    (simp [e6TriA_eq_sum6, e6TriB_eq_sum6, e6TriC_eq_sum6, e6TriDiff6, Fin.sum_univ_six]; ring)

end
end EverythingIsALie.CompactLie.E6Haar
