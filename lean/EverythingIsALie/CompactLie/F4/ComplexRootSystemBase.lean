/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.DominantUniqueness
import EverythingIsALie.CompactLie.F4.WeylDenom
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Exceptional Lie Algebra `𝔣₄(ℂ)`: Killing Form, Cartan Subalgebra, and 27D Witt Basis

Complexifies the concrete 52-dimensional compact Lie algebra `F4LieAlg = Der(J₃(𝕆)) ⊂ so(27)` into
`F4C : LieSubalgebra ℂ Mat27C` and establishes:
1. `F4C` with `finrank ℂ F4C = 52`, conjugate-transpose involution `f4ConjTranspose`, orthonormal
   coordinate equivalence `f4ToVec52C : F4C ≃ₗ[ℂ] Vec52C`, exact complex Killing form
   `killingForm ℂ F4C Z W = -18 * (f4ToVec52C Z ⬝ᵥ f4ToVec52C W)`, and `[LieAlgebra.IsKilling ℂ F4C]`.
2. Concrete 4-dimensional Cartan subalgebra `f4CartanC : LieSubalgebra ℂ F4C` spanned by
   `f4CartanH (v : Fin 4 → ℂ)` with `killingForm ℂ F4C (f4CartanH v) (f4CartanH w) = 18 * (v ⬝ᵥ w)`
   and `[f4CartanC.IsCartanSubalgebra]`.
3. Explicit unitary Witt change-of-basis matrices `f4WittU8` on `ℂ⁸` and `f4WittU27` on `ℂ²⁷`
   simultaneously diagonalizing `f4CartanC` and `f4TorusSO8 ψ` with exact 27 weights `f4Wt27`.
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.CompactLie.F4Weyl EverythingIsALie.CompactLie.F4Chars
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat8C := Matrix (Fin 8) (Fin 8) ℂ
abbrev Mat27C := Matrix (Fin 27) (Fin 27) ℂ
abbrev Mat52C := Matrix (Fin 52) (Fin 52) ℂ
abbrev Vec27C := Fin 27 → ℂ
abbrev Vec52C := Fin 52 → ℂ

/-! ### 1. Complexification `F4C`, Conjugate Transpose, `f4ToVec52C`, and `[IsKilling ℂ F4C]` -/

lemma mat_map_re_add {n : Type*} (A B : Matrix n n ℂ) : (A + B).map Complex.re = A.map Complex.re + B.map Complex.re := by ext i j; simp
lemma mat_map_im_add {n : Type*} (A B : Matrix n n ℂ) : (A + B).map Complex.im = A.map Complex.im + B.map Complex.im := by ext i j; simp
lemma mat_map_re_smul {n : Type*} (c : ℂ) (A : Matrix n n ℂ) : (c • A).map Complex.re = c.re • A.map Complex.re - c.im • A.map Complex.im := by ext i j; simp
lemma mat_map_im_smul {n : Type*} (c : ℂ) (A : Matrix n n ℂ) : (c • A).map Complex.im = c.re • A.map Complex.im + c.im • A.map Complex.re := by ext i j; simp

private lemma mat_comm_re (X Y : Mat27C) :
    (X * Y - Y * X).map Complex.re =
      (X.map Complex.re * Y.map Complex.re - Y.map Complex.re * X.map Complex.re) -
      (X.map Complex.im * Y.map Complex.im - Y.map Complex.im * X.map Complex.im) := by
  ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Complex.sub_re, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]; ring

private lemma mat_comm_im (X Y : Mat27C) :
    (X * Y - Y * X).map Complex.im =
      (X.map Complex.re * Y.map Complex.im - Y.map Complex.im * X.map Complex.re) +
      (X.map Complex.im * Y.map Complex.re - Y.map Complex.re * X.map Complex.im) := by
  ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]; ring

/-- Complexified exceptional Lie algebra `F4C = 𝔣₄(ℂ) ⊂ 𝔤𝔩₂₇(ℂ)`. -/
def F4C : LieSubalgebra ℂ Mat27C where
  carrier := { Z : Mat27C | Z.map Complex.re ∈ F4LieAlg ∧ Z.map Complex.im ∈ F4LieAlg }
  zero_mem' := ⟨by convert F4LieAlg.zero_mem; ext i j; simp, by convert F4LieAlg.zero_mem; ext i j; simp⟩
  add_mem' {X Y} hX hY := ⟨by rw [mat_map_re_add]; exact F4LieAlg.add_mem hX.1 hY.1, by rw [mat_map_im_add]; exact F4LieAlg.add_mem hX.2 hY.2⟩
  smul_mem' c {X} hX := ⟨by rw [mat_map_re_smul]; exact F4LieAlg.sub_mem (F4LieAlg.smul_mem _ hX.1) (F4LieAlg.smul_mem _ hX.2),
    by rw [mat_map_im_smul]; exact F4LieAlg.add_mem (F4LieAlg.smul_mem _ hX.2) (F4LieAlg.smul_mem _ hX.1)⟩
  lie_mem' {X Y} hX hY := by
    change (X * Y - Y * X).map Complex.re ∈ F4LieAlg ∧ (X * Y - Y * X).map Complex.im ∈ F4LieAlg
    rw [mat_comm_re, mat_comm_im]
    exact ⟨F4LieAlg.sub_mem (f4Bracket ⟨_, hX.1⟩ ⟨_, hY.1⟩).2 (f4Bracket ⟨_, hX.2⟩ ⟨_, hY.2⟩).2,
      F4LieAlg.add_mem (f4Bracket ⟨_, hX.1⟩ ⟨_, hY.2⟩).2 (f4Bracket ⟨_, hX.2⟩ ⟨_, hY.1⟩).2⟩

def f4Re (Z : F4C) : F4LieAlg := ⟨Z.1.map Complex.re, Z.2.1⟩
def f4Im (Z : F4C) : F4LieAlg := ⟨Z.1.map Complex.im, Z.2.2⟩
def f4OfReal (X : F4LieAlg) : F4C :=
  ⟨X.1.map Complex.ofReal, by convert X.2; ext i j; simp, by convert F4LieAlg.zero_mem; ext i j; simp⟩

@[simp] lemma f4Re_ofReal (X : F4LieAlg) : f4Re (f4OfReal X) = X := Subtype.ext <| by ext i j; simp [f4Re, f4OfReal]
@[simp] lemma f4Im_ofReal (X : F4LieAlg) : f4Im (f4OfReal X) = 0 := Subtype.ext <| by ext i j; simp [f4Im, f4OfReal]
lemma f4OfReal_zero : f4OfReal 0 = 0 := Subtype.ext <| by ext i j; simp [f4OfReal]
lemma f4OfReal_add (X Y : F4LieAlg) : f4OfReal (X + Y) = f4OfReal X + f4OfReal Y := Subtype.ext <| by ext i j; simp [f4OfReal]
lemma f4OfReal_smul (c : ℝ) (X : F4LieAlg) : f4OfReal (c • X) = (c : ℂ) • f4OfReal X := Subtype.ext <| by ext i j; simp [f4OfReal]
lemma f4OfReal_bracket (X Y : F4LieAlg) : f4OfReal (f4Bracket X Y) = ⁅f4OfReal X, f4OfReal Y⁆ := Subtype.ext <| by
  ext i j; change ((X.1 * Y.1 - Y.1 * X.1) i j : ℂ) = (X.1.map Complex.ofReal * Y.1.map Complex.ofReal - Y.1.map Complex.ofReal * X.1.map Complex.ofReal) i j
  simp [Matrix.mul_apply]
lemma f4C_eq_re_add_im (Z : F4C) : Z = f4OfReal (f4Re Z) + Complex.I • f4OfReal (f4Im Z) := Subtype.ext <| by
  ext i j; apply Complex.ext <;> simp [f4OfReal, f4Re, f4Im]
lemma f4Re_lie (Z W : F4C) : f4Re ⁅Z, W⁆ = f4Bracket (f4Re Z) (f4Re W) - f4Bracket (f4Im Z) (f4Im W) := Subtype.ext (mat_comm_re Z.1 W.1)
lemma f4Im_lie (Z W : F4C) : f4Im ⁅Z, W⁆ = f4Bracket (f4Re Z) (f4Im W) + f4Bracket (f4Im Z) (f4Re W) := Subtype.ext (mat_comm_im Z.1 W.1)

/-- Conjugate transpose preserves `F4C`: `(X + i Y)ᴴ = -X + i Y` for skew-symmetric `X, Y ∈ F4LieAlg`. -/
def f4ConjTranspose (Z : F4C) : F4C :=
  ⟨Z.1ᴴ,
    by have h : Z.1ᴴ.map Complex.re = -(f4Re Z).1 := by ext i j; simpa [f4Re, Matrix.transpose_apply] using congrFun (congrFun (f4LieAlg_skew (f4Re Z)) i) j
       rw [h]; exact F4LieAlg.neg_mem (f4Re Z).2,
    by have h : Z.1ᴴ.map Complex.im = (f4Im Z).1 := by
         ext i j; have hs := congrFun (congrFun (f4LieAlg_skew (f4Im Z)) i) j
         simp only [Matrix.transpose_apply, Matrix.neg_apply, f4Im, Matrix.map_apply] at hs
         simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hs, neg_neg]; rfl
       rw [h]; exact (f4Im Z).2⟩
@[simp] lemma f4ConjTranspose_val (Z : F4C) : (f4ConjTranspose Z).1 = Z.1ᴴ := rfl
@[simp] lemma f4Re_conjTranspose (Z : F4C) : f4Re (f4ConjTranspose Z) = -f4Re Z := Subtype.ext <| by
  ext i j; simpa [f4ConjTranspose, f4Re, Matrix.transpose_apply] using congrFun (congrFun (f4LieAlg_skew (f4Re Z)) i) j
@[simp] lemma f4Im_conjTranspose (Z : F4C) : f4Im (f4ConjTranspose Z) = f4Im Z := Subtype.ext <| by
  ext i j; have hs := congrFun (congrFun (f4LieAlg_skew (f4Im Z)) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, f4Im, Matrix.map_apply] at hs
  change (star (Z.1 j i)).im = (Z.1 i j).im; simp [hs]

/-- Orthonormal complex coordinate equivalence `f4ToVec52C : F4C ≃ₗ[ℂ] ℂ⁵²`. -/
def f4ToVec52C : F4C ≃ₗ[ℂ] Vec52C where
  toFun Z i := ⟨f4ToVec52 (f4Re Z) i, f4ToVec52 (f4Im Z) i⟩
  map_add' Z W := funext fun i => by
    have hr : f4Re (Z + W) = f4Re Z + f4Re W := Subtype.ext (mat_map_re_add Z.1 W.1)
    have hi : f4Im (Z + W) = f4Im Z + f4Im W := Subtype.ext (mat_map_im_add Z.1 W.1)
    apply Complex.ext <;> simp [hr, hi, map_add]
  map_smul' c Z := funext fun i => by
    have hr : f4Re (c • Z) = c.re • f4Re Z - c.im • f4Im Z := Subtype.ext (mat_map_re_smul c Z.1)
    have hi : f4Im (c • Z) = c.re • f4Im Z + c.im • f4Re Z := Subtype.ext (mat_map_im_smul c Z.1)
    apply Complex.ext <;> simp [hr, hi, map_sub, map_add, map_smul]
  invFun v := f4OfReal (f4ToVec52.symm (fun i => (v i).re)) + Complex.I • f4OfReal (f4ToVec52.symm (fun i => (v i).im))
  left_inv Z := by
    have hre : (fun i => (⟨f4ToVec52 (f4Re Z) i, f4ToVec52 (f4Im Z) i⟩ : ℂ).re) = f4ToVec52 (f4Re Z) := rfl
    have him : (fun i => (⟨f4ToVec52 (f4Re Z) i, f4ToVec52 (f4Im Z) i⟩ : ℂ).im) = f4ToVec52 (f4Im Z) := rfl
    dsimp only; rw [hre, him, f4ToVec52.symm_apply_apply, f4ToVec52.symm_apply_apply, ← f4C_eq_re_add_im Z]
  right_inv v := funext fun i => by
    have hr : f4Re (f4OfReal (f4ToVec52.symm fun j => (v j).re) + Complex.I • f4OfReal (f4ToVec52.symm fun j => (v j).im)) = f4ToVec52.symm (fun j => (v j).re) :=
      Subtype.ext <| by ext a b; simp [f4Re, f4OfReal]
    have hi : f4Im (f4OfReal (f4ToVec52.symm fun j => (v j).re) + Complex.I • f4OfReal (f4ToVec52.symm fun j => (v j).im)) = f4ToVec52.symm (fun j => (v j).im) :=
      Subtype.ext <| by ext a b; simp [f4Im, f4OfReal]
    dsimp only; rw [hr, hi, f4ToVec52.apply_symm_apply, f4ToVec52.apply_symm_apply]

theorem finrank_F4C : Module.finrank ℂ F4C = 52 := by rw [f4ToVec52C.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Concrete `52 × 52` complex adjoint matrix `f4AdMatC Z` on `ℂ⁵²`. -/
def f4AdMatC (Z : F4C) : Mat52C :=
  (f4AdMat (f4Re Z)).map Complex.ofReal + Complex.I • (f4AdMat (f4Im Z)).map Complex.ofReal

lemma f4AdMat_add (X Y : F4LieAlg) : f4AdMat (X + Y) = f4AdMat X + f4AdMat Y := Matrix.ext_of_mulVec_single fun j => by
  rw [f4AdMat_mulVec, Matrix.add_mulVec, f4AdMat_mulVec, f4AdMat_mulVec, map_add]
  rw [f4Bracket52_skew (f4ToVec52 X + f4ToVec52 Y), f4Bracket52_add_right, neg_add, ← f4Bracket52_skew, ← f4Bracket52_skew]
lemma f4AdMat_smul (c : ℝ) (X : F4LieAlg) : f4AdMat (c • X) = c • f4AdMat X := Matrix.ext_of_mulVec_single fun j => by
  rw [f4AdMat_mulVec, Matrix.smul_mulVec, f4AdMat_mulVec, map_smul, f4Bracket52_skew (c • f4ToVec52 X), f4Bracket52_smul_right, ← smul_neg, ← f4Bracket52_skew]
lemma f4AdMat_skew (X : F4LieAlg) : (f4AdMat X)ᵀ = -f4AdMat X := by
  ext i j; have h := dotProduct_f4Bracket52_skew (f4ToVec52 X) (Pi.single j 1) (Pi.single i 1)
  rw [← f4AdMat_mulVec, ← f4AdMat_mulVec] at h
  simp only [Matrix.mulVec_single_one, dotProduct_single, single_dotProduct, mul_one, one_mul, Matrix.col_apply] at h
  simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith

lemma f4AdMatC_mulVec (Z W : F4C) : f4AdMatC Z *ᵥ f4ToVec52C W = f4ToVec52C ⁅Z, W⁆ := by
  have hm (A : Mat52R) (u : Vec52R) (i : Fin 52) : (A.map Complex.ofReal *ᵥ fun j => (u j : ℂ)) i = ((A *ᵥ u) i : ℂ) := by simp [Matrix.mulVec, dotProduct]
  have hW : f4ToVec52C W = (fun j => (f4ToVec52 (f4Re W) j : ℂ)) + Complex.I • (fun j => (f4ToVec52 (f4Im W) j : ℂ)) :=
    funext fun j => by apply Complex.ext <;> simp [f4ToVec52C]
  funext i; rw [f4AdMatC, hW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, f4AdMat_mulVec, f4Bracket52, LinearEquiv.symm_apply_apply]
  apply Complex.ext <;> (simp [f4ToVec52C, f4Re_lie, f4Im_lie, map_sub, map_add]; try ring)

lemma f4AdMatC_add (Z W : F4C) : f4AdMatC (Z + W) = f4AdMatC Z + f4AdMatC W := by
  have hr : f4Re (Z + W) = f4Re Z + f4Re W := Subtype.ext (mat_map_re_add Z.1 W.1)
  have hi : f4Im (Z + W) = f4Im Z + f4Im W := Subtype.ext (mat_map_im_add Z.1 W.1)
  ext i j; simp [f4AdMatC, hr, hi, f4AdMat_add]; ring
lemma f4AdMatC_smul (c : ℂ) (Z : F4C) : f4AdMatC (c • Z) = c • f4AdMatC Z := by
  have hr : f4Re (c • Z) = c.re • f4Re Z - c.im • f4Im Z := Subtype.ext (mat_map_re_smul c Z.1)
  have hi : f4Im (c • Z) = c.re • f4Im Z + c.im • f4Re Z := Subtype.ext (mat_map_im_smul c Z.1)
  have hsub (A B : F4LieAlg) : f4AdMat (A - B) = f4AdMat A - f4AdMat B := by
    rw [sub_eq_add_neg, f4AdMat_add, show -B = (-1 : ℝ) • B from (neg_one_smul ℝ B).symm, f4AdMat_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  ext i j; simp only [f4AdMatC, hr, hi, hsub, f4AdMat_add, f4AdMat_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Complex.ext <;> simp

lemma f4AdMatC_bracket (Z W : F4C) : f4AdMatC ⁅Z, W⁆ = f4AdMatC Z * f4AdMatC W - f4AdMatC W * f4AdMatC Z :=
  Matrix.ext_of_mulVec_single fun j => by
    let u := f4ToVec52C.symm (Pi.single j 1)
    have hu : f4ToVec52C u = Pi.single j 1 := f4ToVec52C.apply_symm_apply _
    rw [← hu, f4AdMatC_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      f4AdMatC_mulVec, f4AdMatC_mulVec, f4AdMatC_mulVec, f4AdMatC_mulVec, ← map_sub, lie_lie]

lemma f4AdMatC_conjTranspose (Z : F4C) : (f4AdMatC Z)ᴴ = f4AdMatC (f4ConjTranspose Z) := by
  have hneg (A : F4LieAlg) : f4AdMat (-A) = -f4AdMat A := by
    rw [show -A = (-1 : ℝ) • A from (neg_one_smul ℝ A).symm, f4AdMat_smul]; ext a b; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  ext i j; simp only [f4AdMatC, f4Re_conjTranspose, f4Im_conjTranspose, hneg, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
  have h1 : f4AdMat (f4Re Z) j i = -f4AdMat (f4Re Z) i j := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (f4AdMat_skew (f4Re Z)) i) j
  have h2 : f4AdMat (f4Im Z) j i = -f4AdMat (f4Im Z) i j := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (f4AdMat_skew (f4Im Z)) i) j
  rw [h1, h2]; simp

/-- **Exact Complex Killing Form on `F4C`:** `B(Z, W) = -18 * ⟨f4ToVec52C Z, f4ToVec52C W⟩`. -/
theorem killingForm_F4C (Z W : F4C) :
    killingForm ℂ F4C Z W = (-18 : ℂ) * dotProduct (f4ToVec52C Z) (f4ToVec52C W) := by
  rw [killingForm_apply_apply]
  have hconj : f4ToVec52C.conj (LieAlgebra.ad ℂ F4C Z ∘ₗ LieAlgebra.ad ℂ F4C W) = Matrix.mulVecLin (f4AdMatC Z * f4AdMatC W) :=
    LinearMap.ext fun v => by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      change f4ToVec52C ⁅Z, ⁅W, f4ToVec52C.symm v⁆⁆ = _
      rw [← f4AdMatC_mulVec, ← f4AdMatC_mulVec, f4ToVec52C.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ f4ToVec52C, hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 52))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 52)) (Pi.basisFun ℂ (Fin 52)) (Matrix.mulVecLin (f4AdMatC Z * f4AdMatC W)) = f4AdMatC Z * f4AdMatC W := by
    ext i j; change ((f4AdMatC Z * f4AdMatC W) *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; rfl
  rw [hmat]
  have htr (A B : F4LieAlg) : ((f4AdMat A).map Complex.ofReal * (f4AdMat B).map Complex.ofReal).trace =
      (-18 : ℂ) * ∑ i : Fin 52, (f4ToVec52 A i : ℂ) * (f4ToVec52 B i : ℂ) := by
    have hmul : (f4AdMat A).map Complex.ofReal * (f4AdMat B).map Complex.ofReal = (f4AdMat A * f4AdMat B).map Complex.ofReal := by ext i j; simp [Matrix.mul_apply]
    rw [hmul]; change ∑ i : Fin 52, ((f4AdMat A * f4AdMat B) i i : ℂ) = _
    rw [← Complex.ofReal_sum]; change (((f4AdMat A * f4AdMat B).trace : ℝ) : ℂ) = _
    rw [(f4_killing_form_eq A B).2]; simp [dotProduct]
  rw [f4AdMatC, f4AdMatC, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    htr, htr, htr, htr]
  simp only [dotProduct, f4ToVec52C, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; apply Complex.ext <;> simp <;> ring

/-- **`F4C = 𝔣₄(ℂ)` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ F4C]`.** -/
instance f4C_isKilling : LieAlgebra.IsKilling ℂ F4C := by
  constructor; ext Z; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hZ => ?_, fun h0 W => by rw [h0, map_zero]⟩
  apply f4ToVec52C.injective; rw [map_zero]; funext i
  have hi := hZ (f4ToVec52C.symm (Pi.single i 1))
  rw [killingForm_F4C, f4ToVec52C.apply_symm_apply, single_dotProduct, one_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-! ### 2. Concrete 4D Cartan Subalgebra `f4CartanC` and `[f4CartanC.IsCartanSubalgebra]` -/

/-- Complex Cartan element `f4CartanH v = (-i) • f4OfCartanC v` with real eigenvalues `w ⬝ᵥ v`. -/
def f4OfCartanC (v : Fin 4 → ℂ) : F4C :=
  f4OfReal (f4OfCartan fun k => (v k).re) + Complex.I • f4OfReal (f4OfCartan fun k => (v k).im)
def f4CartanH (v : Fin 4 → ℂ) : F4C := (-Complex.I) • f4OfCartanC v

lemma f4OfCartanC_add (v w : Fin 4 → ℂ) : f4OfCartanC (v + w) = f4OfCartanC v + f4OfCartanC w := by
  simp only [f4OfCartanC, Pi.add_apply, Complex.add_re, Complex.add_im]
  change f4OfReal (f4OfCartan ((fun k => (v k).re) + (fun k => (w k).re))) + Complex.I • f4OfReal (f4OfCartan ((fun k => (v k).im) + (fun k => (w k).im))) = _
  rw [f4OfCartan_add, f4OfCartan_add, f4OfReal_add, f4OfReal_add, smul_add]; abel

lemma f4OfCartanC_smul (c : ℂ) (v : Fin 4 → ℂ) : f4OfCartanC (c • v) = c • f4OfCartanC v := by
  have hre : (fun k => ((c • v) k).re) = c.re • (fun k => (v k).re) + (-c.im) • (fun k => (v k).im) := funext fun k => by simp; ring
  have him : (fun k => ((c • v) k).im) = c.re • (fun k => (v k).im) + c.im • (fun k => (v k).re) := funext fun k => by simp
  rw [f4OfCartanC, hre, him, f4OfCartan_add, f4OfCartan_add, f4OfCartan_smul, f4OfCartan_smul, f4OfCartan_smul, f4OfCartan_smul,
    f4OfReal_add, f4OfReal_add, f4OfReal_smul, f4OfReal_smul, f4OfReal_smul, f4OfReal_smul]
  apply Subtype.ext; ext i j; simp [f4OfCartanC]; apply Complex.ext <;> simp <;> ring

lemma f4CartanH_add (v w : Fin 4 → ℂ) : f4CartanH (v + w) = f4CartanH v + f4CartanH w := by rw [f4CartanH, f4OfCartanC_add, smul_add]; rfl
lemma f4CartanH_smul (c : ℂ) (v : Fin 4 → ℂ) : f4CartanH (c • v) = c • f4CartanH v := by rw [f4CartanH, f4OfCartanC_smul, smul_comm]; rfl
lemma f4OfReal_f4OfCartan (ψ : Fin 4 → ℝ) : f4OfReal (f4OfCartan ψ) = Complex.I • f4CartanH (fun k => (ψ k : ℂ)) := by
  have h0 : f4OfCartanC (fun k => (ψ k : ℂ)) = f4OfReal (f4OfCartan ψ) := by
    simp only [f4OfCartanC, Complex.ofReal_re, Complex.ofReal_im]
    change f4OfReal (f4OfCartan ψ) + Complex.I • f4OfReal (f4OfCartan 0) = _
    rw [show f4OfCartan 0 = 0 by simpa using f4OfCartan_smul 0 0, f4OfReal_zero, smul_zero, add_zero]
  rw [f4CartanH, h0, smul_smul]; simp

lemma f4OfCartan_bracket_zero (ψ₁ ψ₂ : Fin 4 → ℝ) : f4Bracket (f4OfCartan ψ₁) (f4OfCartan ψ₂) = 0 := by
  rw [f4OfCartan, f4OfCartan, f4Bracket_d0_d0]
  have hc : ⁅jMat8 ψ₁, jMat8 ψ₂⁆ = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
    have hsub (x y : OctR) : toC4 (x - y) = toC4 x - toC4 y := funext fun r => by fin_cases r <;> exact Complex.ext rfl rfl
    change toC4 ((jMat8Raw ψ₁ * jMat8Raw ψ₂ - jMat8Raw ψ₂ * jMat8Raw ψ₁) *ᵥ Pi.single j 1) = toC4 ((0 : Mat8R) *ᵥ Pi.single j 1)
    rw [Matrix.sub_mulVec, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, Matrix.zero_mulVec]
    funext r; have hz : toC4 (0 : OctR) r = 0 := by fin_cases r <;> exact Complex.ext rfl rfl
    rw [hz]; simp only [Pi.sub_apply]; ring
  rw [hc, map_zero]

lemma f4CartanH_bracket (v w : Fin 4 → ℂ) : ⁅f4CartanH v, f4CartanH w⁆ = 0 := by
  simp only [f4CartanH, f4OfCartanC, smul_lie, lie_smul, add_lie, lie_add, ← f4OfReal_bracket, f4OfCartan_bracket_zero, f4OfReal_zero, smul_zero, add_zero]

lemma killingForm_f4CartanH (v w : Fin 4 → ℂ) :
    killingForm ℂ F4C (f4CartanH v) (f4CartanH w) = (18 : ℂ) * dotProduct v w := by
  have hd (a b : Fin 4 → ℝ) : dotProduct (f4ToVec52C (f4OfReal (f4OfCartan a))) (f4ToVec52C (f4OfReal (f4OfCartan b))) = ((dotProduct a b : ℝ) : ℂ) := by
    have h1 (x : Fin 4 → ℝ) (i : Fin 52) : f4ToVec52C (f4OfReal (f4OfCartan x)) i = (f4ToVec52 (f4OfCartan x) i : ℂ) := by apply Complex.ext <;> simp [f4ToVec52C]
    simp_rw [dotProduct, h1, ← Complex.ofReal_mul, ← Complex.ofReal_sum]; exact congrArg Complex.ofReal (dotProduct_f4ToVec52_cartan a b)
  rw [killingForm_F4C, f4CartanH, f4CartanH, f4OfCartanC, f4OfCartanC, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    hd, hd, hd, hd]
  simp only [dotProduct, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp <;> ring

/-- Concrete 4-dimensional Cartan subalgebra `f4CartanC ⊂ F4C`. -/
def f4CartanC : LieSubalgebra ℂ F4C where
  carrier := Set.range f4CartanH
  zero_mem' := ⟨0, by rw [show (0 : F4C) = (0 : ℂ) • f4CartanH 0 by simp, ← f4CartanH_smul, zero_smul]⟩
  add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, f4CartanH_add v w⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, f4CartanH_smul c v⟩
  lie_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; rw [f4CartanH_bracket]; exact ⟨0, by rw [show (0 : F4C) = (0 : ℂ) • f4CartanH 0 by simp, ← f4CartanH_smul, zero_smul]⟩

def f4CartanH' (v : Fin 4 → ℂ) : f4CartanC := ⟨f4CartanH v, v, rfl⟩
@[simp] lemma f4CartanH'_coe (v : Fin 4 → ℂ) : (f4CartanH' v : F4C) = f4CartanH v := rfl
lemma f4CartanH_injective : Function.Injective f4CartanH := fun v w h => funext fun k => by
  have hk := congrArg (fun X => killingForm ℂ F4C X (f4CartanH (Pi.single k 1))) h
  rw [killingForm_f4CartanH, killingForm_f4CartanH, dotProduct_single, dotProduct_single, mul_one, mul_one] at hk
  exact mul_left_cancel₀ (by norm_num : (18 : ℂ) ≠ 0) hk
def f4CartanEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] f4CartanC :=
  LinearEquiv.ofBijective
    ({ toFun := f4CartanH', map_add' := fun v w => Subtype.ext (f4CartanH_add v w), map_smul' := fun c v => Subtype.ext (f4CartanH_smul c v) } : (Fin 4 → ℂ) →ₗ[ℂ] f4CartanC)
    ⟨fun _ _ h => f4CartanH_injective (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
instance f4CartanC_isLieAbelian : IsLieAbelian f4CartanC :=
  ⟨fun x y => Subtype.ext <| by rcases x with ⟨x, v, rfl⟩; rcases y with ⟨y, w, rfl⟩; exact f4CartanH_bracket v w⟩

/-- **`f4CartanC` is a Cartan subalgebra of `F4C = 𝔣₄(ℂ)`.** -/
instance f4CartanC_isCartanSubalgebra : f4CartanC.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro Z hZ
    let Hreg : f4CartanC := f4CartanH' (fun k => (f4RhoVec k : ℂ))
    have hmem : ⁅(Hreg : F4C), Z⁆ ∈ f4CartanC := by
      rw [← lie_skew]; exact f4CartanC.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hZ Hreg.1 Hreg.2)
    have h2 : ⁅f4OfReal f4RegCartan, ⁅f4OfReal f4RegCartan, Z⁆⁆ = 0 := by
      obtain ⟨w, hw⟩ := hmem
      rw [f4RegCartan, f4OfReal_f4OfCartan, smul_lie, smul_lie, ← f4CartanH'_coe, ← hw, lie_smul, f4CartanH'_coe, f4CartanH_bracket, smul_zero, smul_zero]
    have h0b (X : F4LieAlg) : f4Bracket 0 X = 0 := Subtype.ext <| by change (0 : Mat27R) * X.1 - X.1 * 0 = 0; simp
    have hre2 : f4Bracket f4RegCartan (f4Bracket f4RegCartan (f4Re Z)) = 0 := by
      have h := congrArg f4Re h2; rw [f4Re_lie, f4Re_lie, f4Re_ofReal, f4Im_ofReal, h0b, sub_zero, h0b, sub_zero] at h
      exact h.trans (Subtype.ext <| by ext i j; simp [f4Re])
    have him2 : f4Bracket f4RegCartan (f4Bracket f4RegCartan (f4Im Z)) = 0 := by
      have h := congrArg f4Im h2; rw [f4Im_lie, f4Im_lie, f4Re_ofReal, f4Im_ofReal, h0b, add_zero, h0b, add_zero] at h
      exact h.trans (Subtype.ext <| by ext i j; simp [f4Im])
    have hkill (X : F4LieAlg) (h : f4Bracket f4RegCartan (f4Bracket f4RegCartan X) = 0) : ∃ ψ : Fin 4 → ℝ, X = f4OfCartan ψ := by
      have h1 : f4Bracket f4RegCartan X = 0 := f4ToVec52.injective <| by
        have hdot : dotProduct (f4ToVec52 (f4Bracket f4RegCartan X)) (f4ToVec52 (f4Bracket f4RegCartan X)) = 0 := by
          have hsk := dotProduct_f4Bracket52_skew (f4ToVec52 f4RegCartan) (f4ToVec52 X) (f4ToVec52 (f4Bracket f4RegCartan X))
          simp only [f4Bracket52, LinearEquiv.symm_apply_apply] at hsk; rw [hsk, h, map_zero, dotProduct_zero, neg_zero]
        rw [map_zero]; funext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hdot i (Finset.mem_univ i))
      refine (f4_bracket_reg_eq_zero_iff X).mp ?_
      have hs : f4Bracket X f4RegCartan = -f4Bracket f4RegCartan X := Subtype.ext <| by change X.1 * f4RegCartan.1 - f4RegCartan.1 * X.1 = -(f4RegCartan.1 * X.1 - X.1 * f4RegCartan.1); abel
      rw [hs, h1, neg_zero]
    obtain ⟨ψ₁, hψ₁⟩ := hkill (f4Re Z) hre2; obtain ⟨ψ₂, hψ₂⟩ := hkill (f4Im Z) him2
    refine ⟨Complex.I • (fun k => ⟨ψ₁ k, ψ₂ k⟩), ?_⟩
    rw [f4CartanH, f4OfCartanC_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, f4C_eq_re_add_im Z, hψ₁, hψ₂]; rfl

/-! ### 3. Unitary Witt Matrices `f4WittU8`, `f4WittU27` and Exact 27D Diagonalization -/

def f4S2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
def f4R2 : ℂ := f4S2⁻¹
private lemma sqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma f4R2_mul_f4R2 : f4R2 * f4R2 = (2 : ℂ)⁻¹ := by
  have hs : f4S2 * f4S2 = 2 := by rw [f4S2, ← Complex.ofReal_mul, sqrt2_mul]; norm_num
  rw [f4R2, ← mul_inv, hs]
lemma f4R2_sq : f4R2 ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, f4R2_mul_f4R2]
lemma star_f4R2 : star f4R2 = f4R2 := by simp [f4R2, f4S2, ← Complex.ofReal_inv]

/-- `8 × 8` unitary Witt change-of-basis matrix diagonalizing `jMat8 a` and `rot8Mat a`. -/
def f4WittU8 : Mat8C := Matrix.of fun i j =>
  if i.1 / 2 = j.1 / 2 then
    if i.1 % 2 = 0 then f4R2 else if j.1 % 2 = 0 then -Complex.I * f4R2 else Complex.I * f4R2
  else 0

lemma f4WittU8_conjTranspose_mul : f4WittU8ᴴ * f4WittU8 = 1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> (simp [f4WittU8, star_f4R2, f4R2_mul_f4R2]; try (ring_nf; simp [f4R2_sq, Complex.I_sq]; try norm_num))
lemma f4WittU8_mul_conjTranspose : f4WittU8 * f4WittU8ᴴ = 1 := mul_eq_one_comm.mp f4WittU8_conjTranspose_mul

def f4Sign8 (i : Fin 8) : ℝ := if i.1 % 2 = 0 then 1 else -1

private lemma jMat8Raw_apply (a : Fin 4 → ℝ) (i j : Fin 8) :
    jMat8Raw a i j =
      if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then -a ⟨i.1 / 2, by omega⟩
        else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ else 0
      else 0 := by
  have h1 := congrFun (toC4_jMat8Raw_mulVec a (Pi.single j 1)) ⟨i.1 / 2, by omega⟩; rw [Matrix.mulVec_single_one] at h1
  have hj (k : Fin 4) : toC4 (Pi.single j (1 : ℝ)) k = if j.1 / 2 = k.1 then (if j.1 % 2 = 0 then 1 else Complex.I) else 0 := by
    fin_cases j <;> fin_cases k <;> (apply Complex.ext <;> simp [toC4])
  rw [hj] at h1
  have hi : jMat8Raw a i j = if i.1 % 2 = 0 then (toC4 ((jMat8Raw a).col j) ⟨i.1 / 2, by omega⟩).re else (toC4 ((jMat8Raw a).col j) ⟨i.1 / 2, by omega⟩).im := by fin_cases i <;> rfl
  rw [hi, h1]; by_cases hdiv : i.1 / 2 = j.1 / 2
  · rw [if_pos hdiv, if_pos hdiv.symm]; by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0 <;> simp [hi0, hj0, show i.1 % 2 = 1 ↔ i.1 % 2 ≠ 0 by omega, show j.1 % 2 = 1 ↔ j.1 % 2 ≠ 0 by omega]
  · rw [if_neg hdiv, if_neg (Ne.symm hdiv)]; simp

private lemma rot8Mat_apply (a : Fin 4 → ℝ) (i j : Fin 8) :
    rot8Mat a i j =
      if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = j.1 % 2 then Real.cos (a ⟨i.1 / 2, by omega⟩)
        else if i.1 % 2 = 0 then -Real.sin (a ⟨i.1 / 2, by omega⟩) else Real.sin (a ⟨i.1 / 2, by omega⟩)
      else 0 := by
  have h1 := congrFun (toC4_rot8Mat_mulVec a (Pi.single j 1)) ⟨i.1 / 2, by omega⟩; rw [Matrix.mulVec_single_one] at h1
  have hj (k : Fin 4) : toC4 (Pi.single j (1 : ℝ)) k = if j.1 / 2 = k.1 then (if j.1 % 2 = 0 then 1 else Complex.I) else 0 := by
    fin_cases j <;> fin_cases k <;> (apply Complex.ext <;> simp [toC4])
  rw [hj] at h1
  have hi : rot8Mat a i j = if i.1 % 2 = 0 then (toC4 ((rot8Mat a).col j) ⟨i.1 / 2, by omega⟩).re else (toC4 ((rot8Mat a).col j) ⟨i.1 / 2, by omega⟩).im := by fin_cases i <;> rfl
  rw [hi, h1]; by_cases hdiv : i.1 / 2 = j.1 / 2
  · rw [if_pos hdiv, if_pos hdiv.symm]; by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0 <;>
      simp [hi0, hj0, show ∀ m : ℕ, m % 2 ≠ 0 → m % 2 = 1 by omega, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [if_neg hdiv, if_neg (Ne.symm hdiv)]; simp

lemma f4WittU8_jMat8 (a : Fin 4 → ℝ) :
    f4WittU8ᴴ * (jMat8 a).1.map Complex.ofReal * f4WittU8 =
      Matrix.diagonal fun i : Fin 8 => (f4Sign8 i : ℂ) * (a ⟨i.1 / 2, by omega⟩ : ℂ) * Complex.I := by
  have hmul : (jMat8 a).1.map Complex.ofReal * f4WittU8 =
      f4WittU8 * Matrix.diagonal fun i : Fin 8 => (f4Sign8 i : ℂ) * (a ⟨i.1 / 2, by omega⟩ : ℂ) * Complex.I := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · let p0 : Fin 8 := ⟨2 * (i.1 / 2), by omega⟩; let p1 : Fin 8 := ⟨2 * (i.1 / 2) + 1, by omega⟩
      have hsub : ∑ k : Fin 8, ((jMat8 a).1.map Complex.ofReal) i k * f4WittU8 k j = ((jMat8 a).1 i p0 : ℂ) * f4WittU8 p0 j + ((jMat8 a).1 i p1 : ℂ) * f4WittU8 p1 j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin 8))) (fun k _ hk => by
          have hk' : k.1 / 2 ≠ i.1 / 2 := fun heq => hk (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hm : k.1 % 2 = 0
            · exact Or.inl (Fin.ext (by dsimp [p0]; omega))
            · exact Or.inr (Fin.ext (by dsimp [p1]; omega)))
          simp [jMat8_val, jMat8Raw_apply, Ne.symm hk']), Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [p0, p1] at this)]; rfl
      rw [hsub]; have hp0 : p0.1 / 2 = i.1 / 2 ∧ p0.1 % 2 = 0 := ⟨by dsimp [p0]; omega, by dsimp [p0]; omega⟩
      have hp1 : p1.1 / 2 = i.1 / 2 ∧ p1.1 % 2 = 1 := ⟨by dsimp [p1]; omega, by dsimp [p1]; omega⟩
      by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0 <;>
        (simp [jMat8_val, jMat8Raw_apply, f4WittU8, f4Sign8, hdiv, hp0, hp1, hi0, hj0, show i.1 % 2 ≠ 0 → i.1 % 2 = 1 by omega]; ring_nf; try (simp only [Complex.I_sq]; ring))
    · rw [show f4WittU8 i j = 0 by simp [f4WittU8, hdiv], zero_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : i.1 / 2 = k.1 / 2
      · rw [show f4WittU8 k j = 0 by simp [f4WittU8, show k.1 / 2 ≠ j.1 / 2 by omega], mul_zero]
      · simp [jMat8_val, jMat8Raw_apply, hk]
  calc f4WittU8ᴴ * (jMat8 a).1.map Complex.ofReal * f4WittU8 = f4WittU8ᴴ * ((jMat8 a).1.map Complex.ofReal * f4WittU8) := Matrix.mul_assoc _ _ _
    _ = (f4WittU8ᴴ * f4WittU8) * Matrix.diagonal _ := by rw [hmul, Matrix.mul_assoc]
    _ = _ := by rw [f4WittU8_conjTranspose_mul, Matrix.one_mul]

lemma f4WittU8_rot8Mat (a : Fin 4 → ℝ) :
    f4WittU8ᴴ * (rot8Mat a).map Complex.ofReal * f4WittU8 =
      Matrix.diagonal fun i : Fin 8 => Complex.exp (((f4Sign8 i * a ⟨i.1 / 2, by omega⟩ : ℝ) : ℂ) * Complex.I) := by
  have he (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I := Complex.exp_mul_I _
  have hem (t : ℝ) : Complex.exp (-((t : ℂ) * Complex.I)) = Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I := by
    rw [show -((t : ℂ) * Complex.I) = (-(t : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hmul : (rot8Mat a).map Complex.ofReal * f4WittU8 =
      f4WittU8 * Matrix.diagonal fun i : Fin 8 => Complex.exp (((f4Sign8 i * a ⟨i.1 / 2, by omega⟩ : ℝ) : ℂ) * Complex.I) := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · let p0 : Fin 8 := ⟨2 * (i.1 / 2), by omega⟩; let p1 : Fin 8 := ⟨2 * (i.1 / 2) + 1, by omega⟩
      have hsub : ∑ k : Fin 8, ((rot8Mat a).map Complex.ofReal) i k * f4WittU8 k j = (rot8Mat a i p0 : ℂ) * f4WittU8 p0 j + (rot8Mat a i p1 : ℂ) * f4WittU8 p1 j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin 8))) (fun k _ hk => by
          have hk' : k.1 / 2 ≠ i.1 / 2 := fun heq => hk (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hm : k.1 % 2 = 0
            · exact Or.inl (Fin.ext (by dsimp [p0]; omega))
            · exact Or.inr (Fin.ext (by dsimp [p1]; omega)))
          simp [rot8Mat_apply, Ne.symm hk']), Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [p0, p1] at this)]; rfl
      rw [hsub]; have hp0 : p0.1 / 2 = i.1 / 2 ∧ p0.1 % 2 = 0 := ⟨by dsimp [p0]; omega, by dsimp [p0]; omega⟩
      have hp1 : p1.1 / 2 = i.1 / 2 ∧ p1.1 % 2 = 1 := ⟨by dsimp [p1]; omega, by dsimp [p1]; omega⟩
      by_cases hi0 : i.1 % 2 = 0 <;> by_cases hj0 : j.1 % 2 = 0 <;>
        (simp [rot8Mat_apply, f4WittU8, f4Sign8, hdiv, hp0, hp1, hi0, hj0, show i.1 % 2 ≠ 0 → i.1 % 2 = 1 by omega];
         try rw [hem]
         try rw [he]
         ring_nf; try (simp only [Complex.I_sq]; ring))
    · rw [show f4WittU8 i j = 0 by simp [f4WittU8, hdiv], zero_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : i.1 / 2 = k.1 / 2
      · rw [show f4WittU8 k j = 0 by simp [f4WittU8, show k.1 / 2 ≠ j.1 / 2 by omega], mul_zero]
      · simp [rot8Mat_apply, hk]
  calc f4WittU8ᴴ * (rot8Mat a).map Complex.ofReal * f4WittU8 = f4WittU8ᴴ * ((rot8Mat a).map Complex.ofReal * f4WittU8) := Matrix.mul_assoc _ _ _
    _ = (f4WittU8ᴴ * f4WittU8) * Matrix.diagonal _ := by rw [hmul, Matrix.mul_assoc]
    _ = _ := by rw [f4WittU8_conjTranspose_mul, Matrix.one_mul]

/-- Block-diagonal `27 × 27` complex matrix on `Fin 3 ⊕ Fin 8 ⊕ Fin 8 ⊕ Fin 8` and unitary `f4WittU27`. -/
def blockAlbertMatC (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) : Mat27C :=
  Matrix.reindex albertEquiv albertEquiv (Matrix.fromBlocks D 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃)))
def f4WittU27 : Mat27C := blockAlbertMatC 1 f4WittU8 f4WittU8 f4WittU8

lemma blockAlbertMatC_map_ofReal (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) :
    (blockAlbertMat D M₁ M₂ M₃).map Complex.ofReal = blockAlbertMatC (D.map Complex.ofReal) (M₁.map Complex.ofReal) (M₂.map Complex.ofReal) (M₃.map Complex.ofReal) := by
  ext i j; simp only [blockAlbertMat, blockAlbertMatC, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases albertEquiv.symm i with
  | inl _ => cases albertEquiv.symm j <;> simp
  | inr r => cases r with
    | inl _ => cases albertEquiv.symm j with | inl _ => simp | inr s => cases s <;> simp
    | inr r2 => cases r2 with
      | inl _ => cases albertEquiv.symm j with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp
      | inr _ => cases albertEquiv.symm j with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp

lemma blockAlbertMatC_mul (D D' : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ M₁' M₂' M₃' : Mat8C) :
    blockAlbertMatC D M₁ M₂ M₃ * blockAlbertMatC D' M₁' M₂' M₃' = blockAlbertMatC (D * D') (M₁ * M₁') (M₂ * M₂') (M₃ * M₃') := by
  simp only [blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ albertEquiv.symm]; congr 1; simp [Matrix.fromBlocks_multiply]

lemma blockAlbertMatC_conjTranspose (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) :
    (blockAlbertMatC D M₁ M₂ M₃)ᴴ = blockAlbertMatC Dᴴ M₁ᴴ M₂ᴴ M₃ᴴ := by
  ext i j; simp only [blockAlbertMatC, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases albertEquiv.symm j with
  | inl _ => cases albertEquiv.symm i <;> simp
  | inr r => cases r with
    | inl _ => cases albertEquiv.symm i with | inl _ => simp | inr s => cases s <;> simp
    | inr r2 => cases r2 with
      | inl _ => cases albertEquiv.symm i with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp
      | inr _ => cases albertEquiv.symm i with | inl _ => simp | inr s => cases s with | inl _ => simp | inr s2 => cases s2 <;> simp

lemma blockAlbertMatC_one : blockAlbertMatC 1 1 1 1 = 1 := by
  simp only [blockAlbertMatC, Matrix.fromBlocks_one, Matrix.reindex_apply]; ext i j; simp [Matrix.one_apply]
lemma f4WittU27_conjTranspose_mul : f4WittU27ᴴ * f4WittU27 = 1 := by
  rw [f4WittU27, blockAlbertMatC_conjTranspose, blockAlbertMatC_mul, Matrix.conjTranspose_one, one_mul, f4WittU8_conjTranspose_mul, blockAlbertMatC_one]
lemma f4WittU27_mul_conjTranspose : f4WittU27 * f4WittU27ᴴ = 1 := mul_eq_one_comm.mp f4WittU27_conjTranspose_mul

/-- Exact 27 weights of `ℂ²⁷` in `SO(8)` coordinates (`0` × 3, `±eᵢ` × 8, `(±e₀±e₁±e₂±e₃)/2` × 16). -/
def f4Ang2Weight : Fin 4 → (Fin 4 → ℝ)
  | 0 => ![-(1 / 2), 1 / 2, 1 / 2, 1 / 2] | 1 => ![-(1 / 2), 1 / 2, -(1 / 2), -(1 / 2)]
  | 2 => ![-(1 / 2), -(1 / 2), 1 / 2, -(1 / 2)] | 3 => ![-(1 / 2), -(1 / 2), -(1 / 2), 1 / 2]
def f4Ang3Weight : Fin 4 → (Fin 4 → ℝ)
  | 0 => ![-(1 / 2), -(1 / 2), -(1 / 2), -(1 / 2)] | 1 => ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
  | 2 => ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)] | 3 => ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]

def f4Wt27 (idx : Fin 27) : Fin 4 → ℝ :=
  match albertEquiv.symm idx with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => f4Sign8 i • Pi.single ⟨i.1 / 2, by omega⟩ 1
  | Sum.inr (Sum.inr (Sum.inl i)) => f4Sign8 i • f4Ang2Weight ⟨i.1 / 2, by omega⟩
  | Sum.inr (Sum.inr (Sum.inr i)) => f4Sign8 i • f4Ang3Weight ⟨i.1 / 2, by omega⟩

lemma f4Ang2SO8_eq_dot (k : Fin 4) (ψ : Fin 4 → ℝ) : f4Ang2SO8 ψ k = dotProduct (f4Ang2Weight k) ψ := by
  fin_cases k <;> (simp [f4Ang2SO8, f4Ang2, f4SO8ToTorus, f4Ang2Weight, dotProduct, Fin.sum_univ_four]; ring)
lemma f4Ang3SO8_eq_dot (k : Fin 4) (ψ : Fin 4 → ℝ) : f4Ang3SO8 ψ k = dotProduct (f4Ang3Weight k) ψ := by
  fin_cases k <;> (simp [f4Ang3SO8, f4Ang3, f4SO8ToTorus, f4Ang3Weight, dotProduct, Fin.sum_univ_four]; ring)

/-- Complexified `27 × 27` group and Lie-algebra actions in the unitary Witt basis `f4WittU27`. -/
def f4StdMat27 (g : CompactF4) : Mat27C := f4WittU27ᴴ * g.1.1.map Complex.ofReal * f4WittU27
def f4StdLie27 (Z : F4C) : Mat27C := f4WittU27ᴴ * Z.1 * f4WittU27

lemma f4StdMat27_one : f4StdMat27 1 = 1 := by
  change f4WittU27ᴴ * (1 : Mat27R).map Complex.ofReal * f4WittU27 = 1
  rw [show (1 : Mat27R).map Complex.ofReal = (1 : Mat27C) from Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h], Matrix.mul_one, f4WittU27_conjTranspose_mul]
lemma f4StdMat27_mul (g h : CompactF4) : f4StdMat27 (g * h) = f4StdMat27 g * f4StdMat27 h := by
  have hm : (g.1.1 * h.1.1).map Complex.ofReal = g.1.1.map Complex.ofReal * h.1.1.map Complex.ofReal := Matrix.ext fun i j => Complex.ofRealHom.map_matrix_mul _ _ i j
  calc f4StdMat27 (g * h) = f4WittU27ᴴ * (g.1.1.map Complex.ofReal * 1 * h.1.1.map Complex.ofReal) * f4WittU27 := by change f4WittU27ᴴ * (g.1.1 * h.1.1).map Complex.ofReal * f4WittU27 = _; rw [hm, Matrix.mul_one]
    _ = f4StdMat27 g * f4StdMat27 h := by rw [← f4WittU27_mul_conjTranspose]; simp only [f4StdMat27, Matrix.mul_assoc]
lemma f4StdMat27_conjTranspose_mul (g : CompactF4) : (f4StdMat27 g)ᴴ * f4StdMat27 g = 1 := by
  have hgt : (g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal = 1 := by
    rw [show (g.1.1.map Complex.ofReal)ᴴ = g.1.1ᵀ.map Complex.ofReal from Matrix.ext fun i j => by simp,
      show g.1.1ᵀ.map Complex.ofReal * g.1.1.map Complex.ofReal = (g.1.1ᵀ * g.1.1).map Complex.ofReal from Matrix.ext fun i j => (Complex.ofRealHom.map_matrix_mul _ _ i j).symm,
      orth_t_mul g.1]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc (f4StdMat27 g)ᴴ * f4StdMat27 g = f4WittU27ᴴ * (g.1.1.map Complex.ofReal)ᴴ * (f4WittU27 * f4WittU27ᴴ) * g.1.1.map Complex.ofReal * f4WittU27 := by simp only [f4StdMat27, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = f4WittU27ᴴ * ((g.1.1.map Complex.ofReal)ᴴ * g.1.1.map Complex.ofReal) * f4WittU27 := by rw [f4WittU27_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hgt, Matrix.mul_one, f4WittU27_conjTranspose_mul]
lemma f4StdLie27_conjTranspose (Z : F4C) : (f4StdLie27 Z)ᴴ = f4StdLie27 (f4ConjTranspose Z) := by
  simp only [f4StdLie27, f4ConjTranspose_val, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma f4StdLie27_bracket (Z W : F4C) : f4StdLie27 ⁅Z, W⁆ = f4StdLie27 Z * f4StdLie27 W - f4StdLie27 W * f4StdLie27 Z := by
  have hm (A B : Mat27C) : (f4WittU27ᴴ * A * f4WittU27) * (f4WittU27ᴴ * B * f4WittU27) = f4WittU27ᴴ * (A * B) * f4WittU27 := by
    calc _ = f4WittU27ᴴ * A * (f4WittU27 * f4WittU27ᴴ) * B * f4WittU27 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [f4WittU27_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  change f4WittU27ᴴ * (Z.1 * W.1 - W.1 * Z.1) * f4WittU27 = _; rw [Matrix.mul_sub, Matrix.sub_mul, ← hm, ← hm]; rfl

private lemma blockAlbertMatC_diagonal (d0 : Fin 3 → ℂ) (d1 d2 d3 : Fin 8 → ℂ) :
    blockAlbertMatC (Matrix.diagonal d0) (Matrix.diagonal d1) (Matrix.diagonal d2) (Matrix.diagonal d3) =
      Matrix.diagonal fun idx : Fin 27 =>
        match albertEquiv.symm idx with
        | Sum.inl k => d0 k | Sum.inr (Sum.inl i) => d1 i | Sum.inr (Sum.inr (Sum.inl i)) => d2 i | Sum.inr (Sum.inr (Sum.inr i)) => d3 i := by
  ext i j; simp only [blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  have hij : albertEquiv.symm i = albertEquiv.symm j ↔ i = j := albertEquiv.symm.injective.eq_iff
  cases hi : albertEquiv.symm i with
  | inl k => cases hj : albertEquiv.symm j with
    | inl l => simp [← hij, hi, hj, Matrix.diagonal_apply]
    | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
  | inr r => cases r with
    | inl a => cases hj : albertEquiv.symm j with
      | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
      | inr s => cases s with | inl b => simp [← hij, hi, hj, Matrix.diagonal_apply] | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
    | inr r2 => cases r2 with
      | inl a => cases hj : albertEquiv.symm j with
        | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
        | inr s => cases s with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr s2 => cases s2 with | inl b => simp [← hij, hi, hj, Matrix.diagonal_apply] | inr _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
      | inr a => cases hj : albertEquiv.symm j with
        | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj]
        | inr s => cases s with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr s2 => cases s2 with | inl _ => simp [show i ≠ j from fun h => by subst h; simp [hi] at hj] | inr b => simp [← hij, hi, hj, Matrix.diagonal_apply]

/-- Exact diagonalization of `f4OfCartan ψ`, `f4CartanH v`, and `f4TorusSO8 ψ` on `ℂ²⁷`. -/
theorem f4StdLie27_ofCartan (ψ : Fin 4 → ℝ) :
    f4StdLie27 (f4OfReal (f4OfCartan ψ)) = Matrix.diagonal fun idx : Fin 27 => ((dotProduct (f4Wt27 idx) ψ : ℝ) : ℂ) * Complex.I := by
  change f4WittU27ᴴ * (f4OfCartan ψ).1.map Complex.ofReal * f4WittU27 = _
  rw [f4OfCartan_val, blockAlbertMatC_map_ofReal, f4WittU27, blockAlbertMatC_conjTranspose, blockAlbertMatC_mul, blockAlbertMatC_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, f4WittU8_jMat8, f4WittU8_jMat8, f4WittU8_jMat8,
    show (0 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal * 1 = Matrix.diagonal (fun _ => (0 : ℂ)) by ext i j; simp, blockAlbertMatC_diagonal]
  congr 1; funext idx; unfold f4Wt27
  cases albertEquiv.symm idx with
  | inl _ => simp
  | inr r => cases r with | inl i => simp [smul_dotProduct, single_dotProduct] | inr r2 => cases r2 with | inl i => simp [f4Ang2SO8_eq_dot, smul_dotProduct] | inr i => simp [f4Ang3SO8_eq_dot, smul_dotProduct]

theorem f4StdLie27_cartanH (v : Fin 4 → ℂ) :
    f4StdLie27 (f4CartanH v) = Matrix.diagonal fun idx : Fin 27 => dotProduct (fun k => (f4Wt27 idx k : ℂ)) v := by
  have hlin : f4StdLie27 (f4CartanH v) = (-Complex.I) • (f4StdLie27 (f4OfReal (f4OfCartan fun k => (v k).re)) + Complex.I • f4StdLie27 (f4OfReal (f4OfCartan fun k => (v k).im))) := by
    simp only [f4StdLie27, f4CartanH, f4OfCartanC]; change f4WittU27ᴴ * _ * f4WittU27 = _; simp [Matrix.mul_add, Matrix.add_mul]
  rw [hlin, f4StdLie27_ofCartan, f4StdLie27_ofCartan]
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp
  · simp [h]
theorem f4StdMat27_torusSO8 (ψ : Fin 4 → ℝ) :
    f4StdMat27 (f4TorusSO8 ψ) = Matrix.diagonal fun idx : Fin 27 => Complex.exp (((dotProduct (f4Wt27 idx) ψ : ℝ) : ℂ) * Complex.I) := by
  have hblk : (f4TorusSO8 ψ).1.1 = blockAlbertMat 1 (rot8Mat ψ) (rot8Mat (f4Ang2SO8 ψ)) (rot8Mat (f4Ang3SO8 ψ)) := by
    have ha1 : f4Ang1 (f4SO8ToTorus ψ) = ψ := funext fun i => by fin_cases i <;> simp [f4Ang1, f4SO8ToTorus]; ring
    change blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang2SO8 ψ)) (rot8Mat (f4Ang3SO8 ψ)) = _; rw [ha1]
  rw [f4StdMat27, hblk, blockAlbertMatC_map_ofReal, f4WittU27, blockAlbertMatC_conjTranspose, blockAlbertMatC_mul, blockAlbertMatC_mul,
    Matrix.conjTranspose_one, show (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = (1 : Matrix (Fin 3) (Fin 3) ℂ) by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h],
    Matrix.one_mul, Matrix.one_mul, f4WittU8_rot8Mat, f4WittU8_rot8Mat, f4WittU8_rot8Mat,
    show (1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h], blockAlbertMatC_diagonal]
  congr 1; funext idx; unfold f4Wt27
  cases albertEquiv.symm idx with
  | inl _ => simp
  | inr r => cases r with | inl i => simp [smul_dotProduct, single_dotProduct] | inr r2 => cases r2 with | inl i => simp [f4Ang2SO8_eq_dot, smul_dotProduct] | inr i => simp [f4Ang3SO8_eq_dot, smul_dotProduct]

end
end EverythingIsALie.CompactLie.F4Haar
