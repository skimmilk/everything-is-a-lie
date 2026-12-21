/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.DominantUniqueness
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# Complex Exceptional Lie Algebra `𝔢₈(ℂ)`: Killing Form and 8D Cartan Subalgebra

Complexifies the concrete 248-dimensional compact real Lie algebra `E8LieAlg = e₈^{comp} ≅ ℝ²⁴⁸`
via its faithful adjoint representation `e8AdMat : E8LieAlg ↪ so(248)` into
`E8C : LieSubalgebra ℂ Mat248C` and establishes:
1. `e8AdLieAlg : Submodule ℝ Mat248R` (adjoint matrix realization of `E8LieAlg`, skew-symmetric and
   closed under matrix commutator) and its complexification `E8C : LieSubalgebra ℂ Mat248C`.
2. Conjugate-transpose involution `e8ConjTranspose`, orthonormal coordinate equivalence
   `e8ToVec248C : E8C ≃ₗ[ℂ] Vec248C`, `finrank ℂ E8C = 248`, exact complex Killing form
   `killingForm ℂ E8C Z W = -60 * (e8ToVec248C Z ⬝ᵥ e8ToVec248C W)`, and `[LieAlgebra.IsKilling ℂ E8C]`.
3. Concrete 8-dimensional Cartan subalgebra `e8CartanC : LieSubalgebra ℂ E8C` spanned by
   `e8CartanH (v : Fin 8 → ℂ)` with `killingForm ℂ E8C (e8CartanH v) (e8CartanH w) = 60 * (v ⬝ᵥ w)`
   and `[e8CartanC.IsCartanSubalgebra]`.
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie
open EverythingIsALie.CompactLie.E8Group hiding E8C
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- Concrete 248-dimensional compact real Lie algebra `e₈^{comp} ≅ ℝ²⁴⁸`. -/
abbrev E8LieAlg := Vec248R
abbrev Mat248C := Matrix (Fin 248) (Fin 248) ℂ
abbrev Vec248C := Fin 248 → ℂ

/-! ### 1. Real Adjoint Matrix Lie Algebra `e8AdLieAlg ⊂ so(248)` -/

lemma e8AdMat_add (X Y : E8LieAlg) : e8AdMat (X + Y) = e8AdMat X + e8AdMat Y :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [e8AdMat_mulVec, Matrix.add_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8Bracket_add_left]

lemma e8AdMat_smul (c : ℝ) (X : E8LieAlg) : e8AdMat (c • X) = c • e8AdMat X :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [e8AdMat_mulVec, Matrix.smul_mulVec, e8AdMat_mulVec, e8Bracket_smul_left]

lemma e8AdMat_zero : e8AdMat 0 = 0 := by simpa using e8AdMat_smul 0 0

lemma e8AdMat_neg (X : E8LieAlg) : e8AdMat (-X) = -e8AdMat X := by
  simpa using e8AdMat_smul (-1) X

lemma e8AdMat_sub (X Y : E8LieAlg) : e8AdMat (X - Y) = e8AdMat X - e8AdMat Y := by
  rw [sub_eq_add_neg, e8AdMat_add, e8AdMat_neg, ← sub_eq_add_neg]

lemma e8AdMat_injective : Function.Injective e8AdMat := fun X Y h =>
  sub_eq_zero.mp <| e8Bracket_centerless (X - Y) fun u => by
    rw [← e8AdMat_mulVec, e8AdMat_sub, h, sub_self, Matrix.zero_mulVec]

lemma e8AdMat_skew (X : E8LieAlg) : (e8AdMat X)ᵀ = -e8AdMat X := by
  ext i j
  have h := dotProduct_e8Bracket_skew X (Pi.single j 1) (Pi.single i 1)
  rw [← e8AdMat_mulVec, ← e8AdMat_mulVec] at h
  simp only [Matrix.mulVec_single_one, dotProduct_single, single_dotProduct, mul_one, one_mul,
    Matrix.col_apply] at h
  simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith

lemma e8AdMat_bracket (X Y : E8LieAlg) :
    e8AdMat (e8Bracket X Y) = e8AdMat X * e8AdMat Y - e8AdMat Y * e8AdMat X :=
  Matrix.ext_of_mulVec_single fun j => by
    let v : Vec248R := Pi.single j 1
    rw [e8AdMat_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec]
    have hj := e8Bracket_jacobi X Y v
    have h1 : e8Bracket Y (e8Bracket v X) = -e8Bracket Y (e8Bracket X v) := by
      rw [e8Bracket_skew v X, show e8Bracket Y (-e8Bracket X v) = -e8Bracket Y (e8Bracket X v) by
        simpa using e8Bracket_smul_right (-1) Y (e8Bracket X v)]
    have h2 : e8Bracket v (e8Bracket X Y) = -e8Bracket (e8Bracket X Y) v := e8Bracket_skew _ _
    rw [h1, h2] at hj
    symm; exact eq_of_sub_eq_zero (by rw [← hj]; dsimp only [v]; abel)

/-- Linear map `X ↦ e8AdMat X` realizing `E8LieAlg` inside `so(248)`. -/
def e8AdMatLM : E8LieAlg →ₗ[ℝ] Mat248R where
  toFun := e8AdMat
  map_add' := e8AdMat_add
  map_smul' := e8AdMat_smul

/-- Matrix realization `e8AdLieAlg = ad(e₈^{comp}) ⊂ so(248)` as a real subspace of `Mat248R`. -/
def e8AdLieAlg : Submodule ℝ Mat248R := LinearMap.range e8AdMatLM

lemma mem_e8AdLieAlg_iff (A : Mat248R) : A ∈ e8AdLieAlg ↔ ∃ X : E8LieAlg, e8AdMat X = A := Iff.rfl

lemma e8AdMat_mem_e8AdLieAlg (X : E8LieAlg) : e8AdMat X ∈ e8AdLieAlg := ⟨X, rfl⟩

lemma e8AdLieAlg_skew {A : Mat248R} (hA : A ∈ e8AdLieAlg) : Aᵀ = -A := by
  obtain ⟨X, rfl⟩ := hA; exact e8AdMat_skew X

lemma e8AdLieAlg_bracket_mem {A B : Mat248R} (hA : A ∈ e8AdLieAlg) (hB : B ∈ e8AdLieAlg) :
    A * B - B * A ∈ e8AdLieAlg := by
  obtain ⟨X, rfl⟩ := hA; obtain ⟨Y, rfl⟩ := hB
  exact ⟨e8Bracket X Y, e8AdMat_bracket X Y⟩

/-- Orthonormal linear equivalence `e8AdEquiv : e8AdLieAlg ≃ₗ[ℝ] E8LieAlg`. -/
def e8AdEquiv : e8AdLieAlg ≃ₗ[ℝ] E8LieAlg :=
  (LinearEquiv.ofInjective e8AdMatLM e8AdMat_injective).symm

@[simp] lemma e8AdEquiv_symm_apply (X : E8LieAlg) : (e8AdEquiv.symm X : Mat248R) = e8AdMat X := rfl
@[simp] lemma e8AdMat_e8AdEquiv (A : e8AdLieAlg) : e8AdMat (e8AdEquiv A) = A.1 :=
  congrArg Subtype.val (e8AdEquiv.symm_apply_apply A)
@[simp] lemma e8AdEquiv_e8AdMat (X : E8LieAlg) : e8AdEquiv ⟨e8AdMat X, ⟨X, rfl⟩⟩ = X :=
  e8AdMat_injective (by simp)

/-! ### 2. Complexification `E8C`, Conjugate Transpose, `e8ToVec248C`, and `[IsKilling ℂ E8C]` -/

private lemma mat_map_re_add (A B : Mat248C) : (A + B).map Complex.re = A.map Complex.re + B.map Complex.re := by ext i j; simp
private lemma mat_map_im_add (A B : Mat248C) : (A + B).map Complex.im = A.map Complex.im + B.map Complex.im := by ext i j; simp
private lemma mat_map_re_smul (c : ℂ) (A : Mat248C) : (c • A).map Complex.re = c.re • A.map Complex.re - c.im • A.map Complex.im := by ext i j; simp
private lemma mat_map_im_smul (c : ℂ) (A : Mat248C) : (c • A).map Complex.im = c.re • A.map Complex.im + c.im • A.map Complex.re := by ext i j; simp

private lemma mat_comm_re (X Y : Mat248C) :
    (X * Y - Y * X).map Complex.re =
      (X.map Complex.re * Y.map Complex.re - Y.map Complex.re * X.map Complex.re) -
      (X.map Complex.im * Y.map Complex.im - Y.map Complex.im * X.map Complex.im) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Complex.sub_re, Matrix.mul_apply, Complex.re_sum,
    Complex.mul_re, Finset.sum_sub_distrib]
  ring

private lemma mat_comm_im (X Y : Mat248C) :
    (X * Y - Y * X).map Complex.im =
      (X.map Complex.re * Y.map Complex.im - Y.map Complex.im * X.map Complex.re) +
      (X.map Complex.im * Y.map Complex.re - Y.map Complex.re * X.map Complex.im) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Matrix.mul_apply,
    Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
  ring

/-- Complexified exceptional Lie algebra `E8C = 𝔢₈(ℂ) ⊂ 𝔤𝔩₂₄₈(ℂ)`. -/
def E8C : LieSubalgebra ℂ Mat248C where
  carrier := { Z : Mat248C | Z.map Complex.re ∈ e8AdLieAlg ∧ Z.map Complex.im ∈ e8AdLieAlg }
  zero_mem' := ⟨by convert e8AdLieAlg.zero_mem; ext i j; simp, by convert e8AdLieAlg.zero_mem; ext i j; simp⟩
  add_mem' {X Y} hX hY := ⟨by rw [mat_map_re_add]; exact e8AdLieAlg.add_mem hX.1 hY.1,
    by rw [mat_map_im_add]; exact e8AdLieAlg.add_mem hX.2 hY.2⟩
  smul_mem' c {X} hX := ⟨by rw [mat_map_re_smul]; exact e8AdLieAlg.sub_mem (e8AdLieAlg.smul_mem _ hX.1) (e8AdLieAlg.smul_mem _ hX.2),
    by rw [mat_map_im_smul]; exact e8AdLieAlg.add_mem (e8AdLieAlg.smul_mem _ hX.2) (e8AdLieAlg.smul_mem _ hX.1)⟩
  lie_mem' {X Y} hX hY := by
    change (X * Y - Y * X).map Complex.re ∈ e8AdLieAlg ∧ (X * Y - Y * X).map Complex.im ∈ e8AdLieAlg
    rw [mat_comm_re, mat_comm_im]
    exact ⟨e8AdLieAlg.sub_mem (e8AdLieAlg_bracket_mem hX.1 hY.1) (e8AdLieAlg_bracket_mem hX.2 hY.2),
      e8AdLieAlg.add_mem (e8AdLieAlg_bracket_mem hX.1 hY.2) (e8AdLieAlg_bracket_mem hX.2 hY.1)⟩

def e8Re (Z : E8C) : E8LieAlg := e8AdEquiv ⟨Z.1.map Complex.re, Z.2.1⟩
def e8Im (Z : E8C) : E8LieAlg := e8AdEquiv ⟨Z.1.map Complex.im, Z.2.2⟩
def e8OfReal (X : E8LieAlg) : E8C :=
  ⟨(e8AdMat X).map Complex.ofReal,
    by convert e8AdMat_mem_e8AdLieAlg X; ext i j; simp,
    by convert e8AdLieAlg.zero_mem; ext i j; simp⟩

lemma e8Re_adMat (Z : E8C) : e8AdMat (e8Re Z) = Z.1.map Complex.re := e8AdMat_e8AdEquiv _
lemma e8Im_adMat (Z : E8C) : e8AdMat (e8Im Z) = Z.1.map Complex.im := e8AdMat_e8AdEquiv _
@[simp] lemma e8Re_ofReal (X : E8LieAlg) : e8Re (e8OfReal X) = X := e8AdMat_injective <| by rw [e8Re_adMat]; ext i j; simp [e8OfReal]
@[simp] lemma e8Im_ofReal (X : E8LieAlg) : e8Im (e8OfReal X) = 0 := e8AdMat_injective <| by rw [e8Im_adMat, e8AdMat_zero]; ext i j; simp [e8OfReal]
lemma e8OfReal_zero : e8OfReal 0 = 0 := Subtype.ext <| by ext i j; simp [e8OfReal, e8AdMat_zero]
lemma e8OfReal_add (X Y : E8LieAlg) : e8OfReal (X + Y) = e8OfReal X + e8OfReal Y := Subtype.ext <| by ext i j; simp [e8OfReal, e8AdMat_add]
lemma e8OfReal_smul (c : ℝ) (X : E8LieAlg) : e8OfReal (c • X) = (c : ℂ) • e8OfReal X := Subtype.ext <| by ext i j; simp [e8OfReal, e8AdMat_smul]
lemma e8OfReal_bracket (X Y : E8LieAlg) : e8OfReal (e8Bracket X Y) = ⁅e8OfReal X, e8OfReal Y⁆ := Subtype.ext <| by
  ext i j
  change ((e8AdMat (e8Bracket X Y)) i j : ℂ) = ((e8AdMat X).map Complex.ofReal * (e8AdMat Y).map Complex.ofReal - (e8AdMat Y).map Complex.ofReal * (e8AdMat X).map Complex.ofReal) i j
  rw [e8AdMat_bracket]; simp [Matrix.mul_apply]
lemma e8C_eq_re_add_im (Z : E8C) : Z = e8OfReal (e8Re Z) + Complex.I • e8OfReal (e8Im Z) := Subtype.ext <| by
  ext i j; apply Complex.ext
  · change (Z.1 i j).re = ((e8AdMat (e8Re Z)) i j : ℂ).re + (Complex.I * ((e8AdMat (e8Im Z)) i j : ℂ)).re
    rw [e8Re_adMat, e8Im_adMat]; simp
  · change (Z.1 i j).im = ((e8AdMat (e8Re Z)) i j : ℂ).im + (Complex.I * ((e8AdMat (e8Im Z)) i j : ℂ)).im
    rw [e8Re_adMat, e8Im_adMat]; simp
lemma e8C_val_eq (Z : E8C) : Z.1 = (e8AdMat (e8Re Z)).map Complex.ofReal + Complex.I • (e8AdMat (e8Im Z)).map Complex.ofReal :=
  congrArg Subtype.val (e8C_eq_re_add_im Z)
lemma e8Re_lie (Z W : E8C) : e8Re ⁅Z, W⁆ = e8Bracket (e8Re Z) (e8Re W) - e8Bracket (e8Im Z) (e8Im W) :=
  e8AdMat_injective <| by rw [e8Re_adMat, e8AdMat_sub, e8AdMat_bracket, e8AdMat_bracket, e8Re_adMat, e8Re_adMat, e8Im_adMat, e8Im_adMat]; exact mat_comm_re Z.1 W.1
lemma e8Im_lie (Z W : E8C) : e8Im ⁅Z, W⁆ = e8Bracket (e8Re Z) (e8Im W) + e8Bracket (e8Im Z) (e8Re W) :=
  e8AdMat_injective <| by rw [e8Im_adMat, e8AdMat_add, e8AdMat_bracket, e8AdMat_bracket, e8Re_adMat, e8Re_adMat, e8Im_adMat, e8Im_adMat]; exact mat_comm_im Z.1 W.1

/-- Conjugate transpose preserves `E8C`: `(X + i Y)ᴴ = -X + i Y` for skew-symmetric `X, Y ∈ e8AdLieAlg`. -/
def e8ConjTranspose (Z : E8C) : E8C :=
  ⟨Z.1ᴴ,
    by have h : Z.1ᴴ.map Complex.re = -(Z.1.map Complex.re) := by
         ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun (e8AdLieAlg_skew Z.2.1) i) j
       rw [h]; exact e8AdLieAlg.neg_mem Z.2.1,
    by have h : Z.1ᴴ.map Complex.im = Z.1.map Complex.im := by
         ext i j; have hs := congrFun (congrFun (e8AdLieAlg_skew Z.2.2) i) j
         simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at hs
         simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hs, neg_neg]
       rw [h]; exact Z.2.2⟩
@[simp] lemma e8ConjTranspose_val (Z : E8C) : (e8ConjTranspose Z).1 = Z.1ᴴ := rfl
@[simp] lemma e8Re_conjTranspose (Z : E8C) : e8Re (e8ConjTranspose Z) = -e8Re Z := e8AdMat_injective <| by
  rw [e8Re_adMat, e8AdMat_neg, e8Re_adMat]; ext i j
  simpa [e8ConjTranspose, Matrix.transpose_apply] using congrFun (congrFun (e8AdLieAlg_skew Z.2.1) i) j
@[simp] lemma e8Im_conjTranspose (Z : E8C) : e8Im (e8ConjTranspose Z) = e8Im Z := e8AdMat_injective <| by
  rw [e8Im_adMat, e8Im_adMat]; ext i j
  have hs := congrFun (congrFun (e8AdLieAlg_skew Z.2.2) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at hs
  change (star (Z.1 j i)).im = (Z.1 i j).im; simp [hs]

/-- Orthonormal complex coordinate equivalence `e8ToVec248C : E8C ≃ₗ[ℂ] ℂ²⁴⁸`. -/
def e8ToVec248C : E8C ≃ₗ[ℂ] Vec248C where
  toFun Z i := ⟨e8Re Z i, e8Im Z i⟩
  map_add' Z W := funext fun i => by
    have hr : e8Re (Z + W) = e8Re Z + e8Re W := e8AdMat_injective <| by
      rw [e8Re_adMat, e8AdMat_add, e8Re_adMat, e8Re_adMat]; exact mat_map_re_add Z.1 W.1
    have hi : e8Im (Z + W) = e8Im Z + e8Im W := e8AdMat_injective <| by
      rw [e8Im_adMat, e8AdMat_add, e8Im_adMat, e8Im_adMat]; exact mat_map_im_add Z.1 W.1
    apply Complex.ext <;> simp [hr, hi]
  map_smul' c Z := funext fun i => by
    have hr : e8Re (c • Z) = c.re • e8Re Z - c.im • e8Im Z := e8AdMat_injective <| by
      rw [e8Re_adMat, e8AdMat_sub, e8AdMat_smul, e8AdMat_smul, e8Re_adMat, e8Im_adMat]; exact mat_map_re_smul c Z.1
    have hi : e8Im (c • Z) = c.re • e8Im Z + c.im • e8Re Z := e8AdMat_injective <| by
      rw [e8Im_adMat, e8AdMat_add, e8AdMat_smul, e8AdMat_smul, e8Im_adMat, e8Re_adMat]; exact mat_map_im_smul c Z.1
    apply Complex.ext <;> simp [hr, hi]
  invFun v := e8OfReal (fun i => (v i).re) + Complex.I • e8OfReal (fun i => (v i).im)
  left_inv Z := by
    have hre : (fun i => (⟨e8Re Z i, e8Im Z i⟩ : ℂ).re) = e8Re Z := rfl
    have him : (fun i => (⟨e8Re Z i, e8Im Z i⟩ : ℂ).im) = e8Im Z := rfl
    dsimp only; rw [hre, him, ← e8C_eq_re_add_im Z]
  right_inv v := funext fun i => by
    have hr : e8Re (e8OfReal (fun j => (v j).re) + Complex.I • e8OfReal (fun j => (v j).im)) = fun j => (v j).re :=
      e8AdMat_injective <| by rw [e8Re_adMat]; ext a b; simp [e8OfReal]
    have hi : e8Im (e8OfReal (fun j => (v j).re) + Complex.I • e8OfReal (fun j => (v j).im)) = fun j => (v j).im :=
      e8AdMat_injective <| by rw [e8Im_adMat]; ext a b; simp [e8OfReal]
    dsimp only; rw [hr, hi]

theorem finrank_E8C : Module.finrank ℂ E8C = 248 := by
  rw [e8ToVec248C.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- In `e8ToVec248C` coordinates, the matrix `Z.1` literally IS the complex adjoint operator `ad Z`. -/
lemma e8C_mulVec_toVec248C (Z W : E8C) : Z.1 *ᵥ e8ToVec248C W = e8ToVec248C ⁅Z, W⁆ := by
  have hm (A : Mat248R) (u : Vec248R) (i : Fin 248) : (A.map Complex.ofReal *ᵥ fun j => (u j : ℂ)) i = ((A *ᵥ u) i : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  have hW : e8ToVec248C W = (fun j => (e8Re W j : ℂ)) + Complex.I • (fun j => (e8Im W j : ℂ)) :=
    funext fun j => by apply Complex.ext <;> simp [e8ToVec248C]
  funext i
  rw [e8C_val_eq Z, hW, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, e8AdMat_mulVec]
  apply Complex.ext <;> (simp [e8ToVec248C, e8Re_lie, e8Im_lie]; try ring)

/-- **Exact Complex Killing Form on `E8C` (`2 h∨(E₈) = 60`):**
`killingForm ℂ E8C Z W = -60 * ⟨e8ToVec248C Z, e8ToVec248C W⟩`. -/
theorem killingForm_E8C (Z W : E8C) :
    killingForm ℂ E8C Z W = (-60 : ℂ) * dotProduct (e8ToVec248C Z) (e8ToVec248C W) := by
  rw [killingForm_apply_apply]
  have hconj : e8ToVec248C.conj (LieAlgebra.ad ℂ E8C Z ∘ₗ LieAlgebra.ad ℂ E8C W) = Matrix.mulVecLin (Z.1 * W.1) :=
    LinearMap.ext fun v => by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      change e8ToVec248C ⁅Z, ⁅W, e8ToVec248C.symm v⁆⁆ = _
      rw [← e8C_mulVec_toVec248C, ← e8C_mulVec_toVec248C, e8ToVec248C.apply_symm_apply]
  rw [← LinearMap.trace_conj' _ e8ToVec248C, hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 248))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 248)) (Pi.basisFun ℂ (Fin 248)) (Matrix.mulVecLin (Z.1 * W.1)) = Z.1 * W.1 := by
    ext i j; change ((Z.1 * W.1) *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; rfl
  rw [hmat]
  have htr (A B : E8LieAlg) : ((e8AdMat A).map Complex.ofReal * (e8AdMat B).map Complex.ofReal).trace =
      (-60 : ℂ) * ∑ i : Fin 248, (A i : ℂ) * (B i : ℂ) := by
    have hmul : (e8AdMat A).map Complex.ofReal * (e8AdMat B).map Complex.ofReal = (e8AdMat A * e8AdMat B).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul]; change ∑ i : Fin 248, ((e8AdMat A * e8AdMat B) i i : ℂ) = _
    rw [← Complex.ofReal_sum]; change (((e8AdMat A * e8AdMat B).trace : ℝ) : ℂ) = _
    rw [e8_killing_form_eq_neg_sixty_dot A B]; simp [dotProduct]
  rw [e8C_val_eq Z, e8C_val_eq W, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    htr, htr, htr, htr]
  simp only [dotProduct, e8ToVec248C, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; apply Complex.ext <;> simp <;> ring

/-- **`E8C = 𝔢₈(ℂ)` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ E8C]`.** -/
instance e8C_isKilling : LieAlgebra.IsKilling ℂ E8C := by
  constructor; ext Z; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hZ => ?_, fun h0 W => by rw [h0, map_zero]⟩
  apply e8ToVec248C.injective; rw [map_zero]; funext i
  have hi := hZ (e8ToVec248C.symm (Pi.single i 1))
  rw [killingForm_E8C, e8ToVec248C.apply_symm_apply, single_dotProduct, one_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-! ### 3. Concrete 8D Cartan Subalgebra `e8CartanC` and `[e8CartanC.IsCartanSubalgebra]` -/

/-- Complex Cartan element `e8CartanH v = (-i) • e8OfCartanC v` with real eigenvalues `α · v`. -/
def e8OfCartanC (v : Fin 8 → ℂ) : E8C :=
  e8OfReal (e8OfCartan fun k => (v k).re) + Complex.I • e8OfReal (e8OfCartan fun k => (v k).im)
def e8CartanH (v : Fin 8 → ℂ) : E8C := (-Complex.I) • e8OfCartanC v

lemma e8OfCartanC_add (v w : Fin 8 → ℂ) : e8OfCartanC (v + w) = e8OfCartanC v + e8OfCartanC w := by
  simp only [e8OfCartanC, Pi.add_apply, Complex.add_re, Complex.add_im]
  change e8OfReal (e8OfCartan ((fun k => (v k).re) + (fun k => (w k).re))) +
    Complex.I • e8OfReal (e8OfCartan ((fun k => (v k).im) + (fun k => (w k).im))) = _
  rw [e8OfCartan_add, e8OfCartan_add, e8OfReal_add, e8OfReal_add, smul_add]; abel

lemma e8OfCartanC_smul (c : ℂ) (v : Fin 8 → ℂ) : e8OfCartanC (c • v) = c • e8OfCartanC v := by
  have hre : (fun k => ((c • v) k).re) = c.re • (fun k => (v k).re) + (-c.im) • (fun k => (v k).im) := funext fun k => by simp; ring
  have him : (fun k => ((c • v) k).im) = c.re • (fun k => (v k).im) + c.im • (fun k => (v k).re) := funext fun k => by simp
  rw [e8OfCartanC, hre, him, e8OfCartan_add, e8OfCartan_add, e8OfCartan_smul, e8OfCartan_smul,
    e8OfCartan_smul, e8OfCartan_smul, e8OfReal_add, e8OfReal_add, e8OfReal_smul, e8OfReal_smul,
    e8OfReal_smul, e8OfReal_smul]
  apply Subtype.ext; ext i j; simp [e8OfCartanC]; apply Complex.ext <;> simp <;> ring

lemma e8CartanH_add (v w : Fin 8 → ℂ) : e8CartanH (v + w) = e8CartanH v + e8CartanH w := by
  rw [e8CartanH, e8OfCartanC_add, smul_add]; rfl

lemma e8CartanH_smul (c : ℂ) (v : Fin 8 → ℂ) : e8CartanH (c • v) = c • e8CartanH v := by
  rw [e8CartanH, e8OfCartanC_smul, smul_comm]; rfl

lemma e8OfReal_e8OfCartan (φ : Fin 8 → ℝ) : e8OfReal (e8OfCartan φ) = Complex.I • e8CartanH (fun k => (φ k : ℂ)) := by
  have h0 : e8OfCartanC (fun k => (φ k : ℂ)) = e8OfReal (e8OfCartan φ) := by
    simp only [e8OfCartanC, Complex.ofReal_re, Complex.ofReal_im]
    change e8OfReal (e8OfCartan φ) + Complex.I • e8OfReal (e8OfCartan 0) = _
    rw [show e8OfCartan 0 = 0 by simpa using e8OfCartan_smul 0 0, e8OfReal_zero, smul_zero, add_zero]
  rw [e8CartanH, h0, smul_smul]; simp

lemma e8CartanH_bracket (v w : Fin 8 → ℂ) : ⁅e8CartanH v, e8CartanH w⁆ = 0 := by
  simp only [e8CartanH, e8OfCartanC, smul_lie, lie_smul, add_lie, lie_add, ← e8OfReal_bracket,
    e8Bracket_ofCartan_ofCartan, e8OfReal_zero, smul_zero, add_zero]

/-- Exact Killing form on the 8D Cartan subalgebra: `B(H(v), H(w)) = 60 · (v ⬝ᵥ w)`. -/
theorem killingForm_e8CartanH (v w : Fin 8 → ℂ) :
    killingForm ℂ E8C (e8CartanH v) (e8CartanH w) = (60 : ℂ) * dotProduct v w := by
  have hd (a b : Fin 8 → ℝ) : dotProduct (e8ToVec248C (e8OfReal (e8OfCartan a))) (e8ToVec248C (e8OfReal (e8OfCartan b))) = ((dotProduct a b : ℝ) : ℂ) := by
    have h1 (x : Fin 8 → ℝ) (i : Fin 248) : e8ToVec248C (e8OfReal (e8OfCartan x)) i = (e8OfCartan x i : ℂ) := by
      apply Complex.ext <;> simp [e8ToVec248C]
    simp_rw [dotProduct, h1, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (dotProduct_ofCartan a b)
  rw [killingForm_E8C, e8CartanH, e8CartanH, e8OfCartanC, e8OfCartanC,
    map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    hd, hd, hd, hd]
  simp only [dotProduct, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; apply Complex.ext <;> simp <;> ring

/-- Concrete 8-dimensional Cartan subalgebra `e8CartanC ⊂ E8C`. -/
def e8CartanC : LieSubalgebra ℂ E8C where
  carrier := Set.range e8CartanH
  zero_mem' := ⟨0, by rw [show (0 : E8C) = (0 : ℂ) • e8CartanH 0 by simp, ← e8CartanH_smul, zero_smul]⟩
  add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, e8CartanH_add v w⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, e8CartanH_smul c v⟩
  lie_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; rw [e8CartanH_bracket]; exact ⟨0, by rw [show (0 : E8C) = (0 : ℂ) • e8CartanH 0 by simp, ← e8CartanH_smul, zero_smul]⟩

def e8CartanH' (v : Fin 8 → ℂ) : e8CartanC := ⟨e8CartanH v, v, rfl⟩
@[simp] lemma e8CartanH'_coe (v : Fin 8 → ℂ) : (e8CartanH' v : E8C) = e8CartanH v := rfl
lemma e8CartanH_injective : Function.Injective e8CartanH := fun v w h => funext fun k => by
  have hk := congrArg (fun X => killingForm ℂ E8C X (e8CartanH (Pi.single k 1))) h
  rw [killingForm_e8CartanH, killingForm_e8CartanH, dotProduct_single, dotProduct_single, mul_one, mul_one] at hk
  exact mul_left_cancel₀ (by norm_num : (60 : ℂ) ≠ 0) hk
def e8CartanEquiv : (Fin 8 → ℂ) ≃ₗ[ℂ] e8CartanC :=
  LinearEquiv.ofBijective
    ({ toFun := e8CartanH', map_add' := fun v w => Subtype.ext (e8CartanH_add v w),
       map_smul' := fun c v => Subtype.ext (e8CartanH_smul c v) } : (Fin 8 → ℂ) →ₗ[ℂ] e8CartanC)
    ⟨fun _ _ h => e8CartanH_injective (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
instance e8CartanC_isLieAbelian : IsLieAbelian e8CartanC :=
  ⟨fun x y => Subtype.ext <| by rcases x with ⟨x, v, rfl⟩; rcases y with ⟨y, w, rfl⟩; exact e8CartanH_bracket v w⟩

/-- **`e8CartanC` is a Cartan subalgebra of `E8C = 𝔢₈(ℂ)`.** -/
instance e8CartanC_isCartanSubalgebra : e8CartanC.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro Z hZ
    let Hreg : e8CartanC := e8CartanH' (fun k => (e8RhoVec k : ℂ))
    have hmem : ⁅(Hreg : E8C), Z⁆ ∈ e8CartanC := by
      rw [← lie_skew]; exact e8CartanC.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hZ Hreg.1 Hreg.2)
    have h2 : ⁅e8OfReal e8RegCartan, ⁅e8OfReal e8RegCartan, Z⁆⁆ = 0 := by
      obtain ⟨w, hw⟩ := hmem
      rw [e8RegCartan, e8OfReal_e8OfCartan, smul_lie, smul_lie, ← e8CartanH'_coe, ← hw, lie_smul,
        e8CartanH'_coe, e8CartanH_bracket, smul_zero, smul_zero]
    have hre2 : e8Bracket e8RegCartan (e8Bracket e8RegCartan (e8Re Z)) = 0 := by
      have h := congrArg e8Re h2
      rw [e8Re_lie, e8Re_lie, e8Re_ofReal, e8Im_ofReal, e8Bracket_zero_left, sub_zero,
        e8Bracket_zero_left, sub_zero] at h
      exact h.trans (e8AdMat_injective <| by rw [e8Re_adMat, e8AdMat_zero]; ext i j; simp)
    have him2 : e8Bracket e8RegCartan (e8Bracket e8RegCartan (e8Im Z)) = 0 := by
      have h := congrArg e8Im h2
      rw [e8Im_lie, e8Im_lie, e8Re_ofReal, e8Im_ofReal, e8Bracket_zero_left, add_zero,
        e8Bracket_zero_left, add_zero] at h
      exact h.trans (e8AdMat_injective <| by rw [e8Im_adMat, e8AdMat_zero]; ext i j; simp)
    have hkill (X : E8LieAlg) (h : e8Bracket e8RegCartan (e8Bracket e8RegCartan X) = 0) : ∃ φ : Fin 8 → ℝ, X = e8OfCartan φ := by
      have h1 : e8Bracket e8RegCartan X = 0 := by
        have hdot : dotProduct (e8Bracket e8RegCartan X) (e8Bracket e8RegCartan X) = 0 := by
          rw [dotProduct_e8Bracket_skew, h, dotProduct_zero, neg_zero]
        funext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hdot i (Finset.mem_univ i))
      exact (e8Bracket_e8RegCartan_eq_zero_iff X).mp (by rw [e8Bracket_skew, h1, neg_zero])
    obtain ⟨φ₁, hφ₁⟩ := hkill (e8Re Z) hre2; obtain ⟨φ₂, hφ₂⟩ := hkill (e8Im Z) him2
    refine ⟨Complex.I • (fun k => ⟨φ₁ k, φ₂ k⟩), ?_⟩
    rw [e8CartanH, e8OfCartanC_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul,
      e8C_eq_re_add_im Z, hφ₁, hφ₂]; rfl

end
end EverythingIsALie.CompactLie.E8Haar
